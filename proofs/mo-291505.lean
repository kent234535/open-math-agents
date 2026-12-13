import OMAStatements.S_mo_291505

namespace OMA.P_mo_291505

open OMA.S_mo_291505

universe u

/-!
# Proof of `mo-291505`: Commutativity Hierarchy of Čech Cochains

Purely constructive proof (zero `Classical.choice`) of all four parts of `OMA.S_mo_291505.main`:
1. Strict DGA structure (`δ² = 0`, associativity, left/right unit, graded Leibniz rule).
2. Strict graded non-commutativity witness on the 2-open cover `ULift Bool`.
3. Steenrod `⌣₁` coboundary identity via exact 3-piece / 4-piece / 3-piece termwise bijection.
4. Hirsch formula via `finSum` splitting at `p + 1`.
-/

-- ============================================================================
-- Section 1: Commutative Ring, Alternating Sign, and Finite Sum Lemmas
-- ============================================================================

section RingLemmas

variable (A : CommRingObj.{u})

private theorem add_zero (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem add_right_neg (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem neg_eq_of_add_eq_zero {a b : A.Carrier} (h : A.add a b = A.zero) :
    A.neg a = b := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) A.zero := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, add_zero] at h1
  exact h1.symm

private theorem neg_zero : A.neg A.zero = A.zero :=
  neg_eq_of_add_eq_zero A (A.zero_add A.zero)

private theorem neg_neg (a : A.Carrier) : A.neg (A.neg a) = a :=
  neg_eq_of_add_eq_zero A (A.add_left_neg a)

private theorem neg_add (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
      A.add_assoc (A.neg a) b (A.neg b), add_right_neg, add_zero, add_right_neg]

private theorem mul_one (a : A.Carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private theorem right_distrib (a b c : A.Carrier) :
    A.mul (A.add a b) c = A.add (A.mul a c) (A.mul b c) := by
  rw [A.mul_comm, A.left_distrib, A.mul_comm c a, A.mul_comm c b]

private theorem mul_zero (a : A.Carrier) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.mul a A.zero := by
    rw [← A.left_distrib, A.zero_add]
  have h2 := congrArg (fun x => A.add (A.neg (A.mul a A.zero)) x) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h2
  exact h2

private theorem zero_mul (a : A.Carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, mul_zero]

private theorem mul_neg (a b : A.Carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← A.left_distrib, add_right_neg, mul_zero]

private theorem neg_mul (a b : A.Carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) := by
  rw [A.mul_comm, mul_neg, A.mul_comm]

private theorem add_four (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem sub_sub_eq_of_add {x y z w : A.Carrier}
    (h : A.add y z = A.add x (A.neg w)) :
    A.add (A.add x (A.neg y)) (A.neg z) = w := by
  rw [A.add_assoc, ← neg_add, h, neg_add, neg_neg, ← A.add_assoc, add_right_neg, A.zero_add]

-- `altSign` lemmas

private theorem altSign_congr {m n : Nat} (h : m % 2 = n % 2) (x : A.Carrier) :
    altSign A m x = altSign A n x := by
  unfold altSign
  rw [h]

private theorem altSign_zero (x : A.Carrier) : altSign A 0 x = x := rfl

private theorem altSign_succ (m : Nat) (x : A.Carrier) :
    altSign A (m + 1) x = A.neg (altSign A m x) := by
  unfold altSign
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg]

private theorem altSign_add (m n : Nat) (x : A.Carrier) :
    altSign A (m + n) x = altSign A m (altSign A n x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, altSign_zero]
  | succ m ih =>
    rw [Nat.succ_add, altSign_succ, altSign_succ, ih]

private theorem altSign_zero_val (m : Nat) : altSign A m A.zero = A.zero := by
  unfold altSign
  by_cases h : m % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h, neg_zero]

private theorem altSign_neg (m : Nat) (x : A.Carrier) :
    altSign A m (A.neg x) = A.neg (altSign A m x) := by
  unfold altSign
  by_cases h : m % 2 = 0 <;> simp [h]

private theorem altSign_add_val (m : Nat) (x y : A.Carrier) :
    altSign A m (A.add x y) = A.add (altSign A m x) (altSign A m y) := by
  unfold altSign
  by_cases h : m % 2 = 0 <;> simp [h, neg_add]

private theorem altSign_mul_left (m : Nat) (x y : A.Carrier) :
    altSign A m (A.mul x y) = A.mul (altSign A m x) y := by
  unfold altSign
  by_cases h : m % 2 = 0 <;> simp [h, neg_mul]

private theorem altSign_mul_right (m : Nat) (x y : A.Carrier) :
    altSign A m (A.mul x y) = A.mul x (altSign A m y) := by
  unfold altSign
  by_cases h : m % 2 = 0 <;> simp [h, mul_neg]

-- `finSum` lemmas

private theorem finSum_congr {f g : Nat → A.Carrier} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : finSum A f n = finSum A g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem finSum_zero {f : Nat → A.Carrier} {n : Nat}
    (h : ∀ k, k < n → f k = A.zero) : finSum A f n = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), A.zero_add]

private theorem finSum_add (f g : Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => A.add (f k) (g k)) n = A.add (finSum A f n) (finSum A g n) := by
  induction n with
  | zero =>
    simp only [finSum, A.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih, add_four]

private theorem finSum_neg (f : Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => A.neg (f k)) n = A.neg (finSum A f n) := by
  induction n with
  | zero =>
    simp only [finSum, neg_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, neg_add]

private theorem finSum_altSign (m : Nat) (f : Nat → A.Carrier) (n : Nat) :
    finSum A (fun k => altSign A m (f k)) n = altSign A m (finSum A f n) := by
  induction n with
  | zero =>
    simp only [finSum, altSign_zero_val]
  | succ n ih =>
    simp only [finSum]
    rw [ih, altSign_add_val]

private theorem finSum_mul_left (c : A.Carrier) (f : Nat → A.Carrier) (n : Nat) :
    A.mul c (finSum A f n) = finSum A (fun k => A.mul c (f k)) n := by
  induction n with
  | zero =>
    simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [A.left_distrib, ih]

private theorem finSum_mul_right (f : Nat → A.Carrier) (c : A.Carrier) (n : Nat) :
    A.mul (finSum A f n) c = finSum A (fun k => A.mul (f k) c) n := by
  induction n with
  | zero =>
    simp only [finSum, zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [right_distrib, ih]

private theorem finSum_split (f : Nat → A.Carrier) (a b : Nat) :
    finSum A f (a + b) = A.add (finSum A f a) (finSum A (fun k => f (a + k)) b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, finSum, add_zero]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [finSum]
    rw [ih, A.add_assoc]

private theorem finSum_succ_first (f : Nat → A.Carrier) (n : Nat) :
    finSum A f (n + 1) = A.add (f 0) (finSum A (fun k => f (k + 1)) n) := by
  have h := finSum_split A f 1 n
  rw [Nat.add_comm 1 n] at h
  rw [h]
  simp only [finSum, A.zero_add]
  congr 1
  apply finSum_congr
  intro k _
  rw [Nat.add_comm]

private theorem finSum_comm (f : Nat → Nat → A.Carrier) (m n : Nat) :
    finSum A (fun i => finSum A (fun j => f i j) n) m =
    finSum A (fun j => finSum A (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero A (fun _ _ => rfl)
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_antisym_rect (g : Nat → Nat → A.Carrier) :
    ∀ n, (∀ i j, i < j → j < n + 1 → g j i = A.neg (g i (j - 1))) →
      finSum A (fun j => finSum A (fun i => g j i) n) (n + 1) = A.zero
  | 0, _ => by
    simp only [finSum, A.zero_add]
  | n + 1, h => by
    have hsplit : finSum A (fun j => finSum A (fun i => g j i) (n + 1)) (n + 2) =
        A.add (finSum A (fun j => finSum A (fun i => g j i) (n + 1)) (n + 1))
              (finSum A (fun i => g (n + 1) i) (n + 1)) := rfl
    rw [hsplit]
    have hinner : finSum A (fun j => finSum A (fun i => g j i) (n + 1)) (n + 1) =
        A.add (finSum A (fun j => finSum A (fun i => g j i) n) (n + 1))
              (finSum A (fun j => g j n) (n + 1)) := by
      rw [← finSum_add]
      rfl
    rw [hinner]
    have hih : finSum A (fun j => finSum A (fun i => g j i) n) (n + 1) = A.zero :=
      finSum_antisym_rect g n (fun i j hij hjn => h i j hij (Nat.lt_succ_of_lt hjn))
    rw [hih, A.zero_add]
    have hlast : finSum A (fun i => g (n + 1) i) (n + 1) =
        A.neg (finSum A (fun j => g j n) (n + 1)) := by
      rw [← finSum_neg]
      apply finSum_congr
      intro i hi
      exact h i (n + 1) hi (Nat.lt_succ_self (n + 1))
    rw [hlast, add_right_neg]

end RingLemmas

-- ============================================================================
-- Section 2: Presheaf Restriction and Simplicial Index Lemmas
-- ============================================================================

section PresheafLemmas

variable {I : Type u} (F : CoverPresheaf I)

private theorem res_finSum {S T : I → Prop} (h : ∀ i, S i → T i)
    (f : Nat → (F.sec S).Carrier) (n : Nat) :
    F.res h (finSum (F.sec S) f n) = finSum (F.sec T) (fun k => F.res h (f k)) n := by
  induction n with
  | zero =>
    simp only [finSum, F.res_zero]
  | succ n ih =>
    simp only [finSum, F.res_add, ih]

private theorem res_altSign {S T : I → Prop} (h : ∀ i, S i → T i)
    (m : Nat) (x : (F.sec S).Carrier) :
    F.res h (altSign (F.sec S) m x) = altSign (F.sec T) m (F.res h x) := by
  unfold altSign
  by_cases hm : m % 2 = 0
  · rw [if_pos hm, if_pos hm]
  · rw [if_neg hm, if_neg hm, F.res_neg]

private theorem reindexRes_comp {l m n : Nat} (σ : Fin (n + 1) → I)
    (θ₂ : Fin (m + 1) → Fin (n + 1)) (θ₁ : Fin (l + 1) → Fin (m + 1))
    (x : (F.sec (coverSupp (fun r => σ (θ₂ (θ₁ r))))).Carrier) :
    reindexRes F σ θ₂ (reindexRes F (fun r => σ (θ₂ r)) θ₁ x) =
      reindexRes F σ (fun r => θ₂ (θ₁ r)) x := by
  unfold reindexRes
  exact F.res_comp _ _ x

private theorem reindexRes_congr {m n : Nat} (σ : Fin (n + 1) → I)
    {θ₁ θ₂ : Fin (m + 1) → Fin (n + 1)} (hθ : ∀ r, θ₁ r = θ₂ r)
    (α : CechCochain F m) :
    reindexRes F σ θ₁ (α (fun r => σ (θ₁ r))) =
      reindexRes F σ θ₂ (α (fun r => σ (θ₂ r))) := by
  have heq : θ₁ = θ₂ := funext hθ
  subst heq
  rfl

private theorem reindexRes_id {n : Nat} (σ : Fin (n + 1) → I)
    (x : (F.sec (coverSupp σ)).Carrier) :
    reindexRes F σ (fun r => r) x = x := by
  unfold reindexRes
  exact F.res_id x

private theorem reindexRes_mul {m n : Nat} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) (x y) :
    reindexRes F σ θ ((F.sec (coverSupp (fun r => σ (θ r)))).mul x y) =
      (F.sec (coverSupp σ)).mul (reindexRes F σ θ x) (reindexRes F σ θ y) :=
  F.res_mul _ x y

private theorem reindexRes_one {m n : Nat} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) :
    reindexRes F σ θ (F.sec (coverSupp (fun r => σ (θ r)))).one =
      (F.sec (coverSupp σ)).one :=
  F.res_one _

private theorem reindexRes_altSign {m n : Nat} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) (k : Nat) (x) :
    reindexRes F σ θ (altSign (F.sec (coverSupp (fun r => σ (θ r)))) k x) =
      altSign (F.sec (coverSupp σ)) k (reindexRes F σ θ x) :=
  res_altSign F _ k x

private theorem reindexRes_finSum {m n : Nat} (σ : Fin (n + 1) → I)
    (θ : Fin (m + 1) → Fin (n + 1)) (f) (N : Nat) :
    reindexRes F σ θ (finSum (F.sec (coverSupp (fun r => σ (θ r)))) f N) =
      finSum (F.sec (coverSupp σ)) (fun k => reindexRes F σ θ (f k)) N :=
  res_finSum F _ f N

private theorem faceIdx_comm {p : Nat} {i j : Nat} (hij : i < j) (hj : j < p + 3)
    (r : Fin (p + 1)) :
    faceIdx (p := p + 1) ⟨j, hj⟩ (faceIdx (p := p) ⟨i, by omega⟩ r) =
      faceIdx (p := p + 1) ⟨i, by omega⟩ (faceIdx (p := p) ⟨j - 1, by omega⟩ r) := by
  apply Fin.ext
  unfold faceIdx
  by_cases h1 : r.val < i
  · have h2 : r.val < j := by omega
    have h3 : r.val < j - 1 := by omega
    simp [h1, h2, h3]
  · by_cases h2 : r.val < j - 1
    · have h3 : r.val + 1 < j := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ r.val + 1 < j := by omega
      have h4 : ¬ r.val + 1 < i := by omega
      simp [h1, h2, h3, h4]

end PresheafLemmas

-- ============================================================================
-- Section 3: Part 1 — Strict DGA Structure
-- ============================================================================

section Part1

variable {I : Type u} (F : CoverPresheaf I)

private theorem cechDiff_sq (p : Nat) (α : CechCochain F p) (σ : Fin (p + 3) → I) :
    cechDiff F (p + 1) (cechDiff F p α) σ = (F.sec (coverSupp σ)).zero := by
  let A := F.sec (coverSupp σ)
  unfold cechDiff
  have h1 : finSum A (fun j =>
      if hj : j < p + 3 then
        altSign A j (reindexRes F σ (faceIdx ⟨j, hj⟩)
          (finSum (F.sec (coverSupp (fun r => σ (faceIdx ⟨j, hj⟩ r)))) (fun i =>
            if hi : i < p + 2 then
              altSign (F.sec (coverSupp (fun r => σ (faceIdx ⟨j, hj⟩ r)))) i
                (reindexRes F (fun r => σ (faceIdx ⟨j, hj⟩ r)) (faceIdx ⟨i, hi⟩)
                  (α (fun r => σ (faceIdx ⟨j, hj⟩ (faceIdx ⟨i, hi⟩ r)))))
            else (F.sec (coverSupp (fun r => σ (faceIdx ⟨j, hj⟩ r)))).zero) (p + 2)))
      else A.zero) (p + 3) =
    finSum A (fun j => finSum A (fun i =>
      if hj : j < p + 3 then
        if hi : i < p + 2 then
          altSign A (j + i)
            (reindexRes F σ (fun r => faceIdx ⟨j, hj⟩ (faceIdx ⟨i, hi⟩ r))
              (α (fun r => σ (faceIdx ⟨j, hj⟩ (faceIdx ⟨i, hi⟩ r)))))
        else A.zero
      else A.zero) (p + 2)) (p + 3) := by
    apply finSum_congr
    intro j hj
    rw [dif_pos hj, reindexRes_finSum, ← finSum_altSign]
    apply finSum_congr
    intro i hi
    rw [dif_pos hj, dif_pos hi, dif_pos hi, reindexRes_altSign, reindexRes_comp, ← altSign_add]
  rw [h1]
  apply finSum_antisym_rect A _ (p + 2)
  intro i j hij hj
  have hi : i < p + 2 := by omega
  have hi3 : i < p + 3 := by omega
  have hj1 : j - 1 < p + 2 := by omega
  rw [dif_pos hj, dif_pos hi, dif_pos hi3, dif_pos hj1]
  have hidx := reindexRes_congr F σ (faceIdx_comm hij hj) α
  rw [hidx]
  have hsgn : (j + i) % 2 = ((i + (j - 1)) + 1) % 2 := by omega
  rw [altSign_congr A hsgn, altSign_succ]

private theorem cechCup_assoc (p q r : Nat)
    (α : CechCochain F p) (β : CechCochain F q) (γ : CechCochain F r)
    (σ : Fin (p + q + r + 1) → I) :
    cechCup F (p + q) r (cechCup F p q α β) γ σ =
      reindexRes F σ (castIdx (Nat.add_assoc p q r).symm)
        (cechCup F p (q + r) α (cechCup F q r β γ)
          (fun k => σ (castIdx (Nat.add_assoc p q r).symm k))) := by
  unfold cechCup
  rw [reindexRes_mul, reindexRes_mul,
      reindexRes_comp, reindexRes_comp, reindexRes_comp, reindexRes_comp,
      reindexRes_mul, reindexRes_comp, reindexRes_comp,
      (F.sec (coverSupp σ)).mul_assoc]
  have hα : ∀ k : Fin (p + 1),
      frontIdx (p + q) r (frontIdx p q k) =
        castIdx (Nat.add_assoc p q r).symm (frontIdx p (q + r) k) := by
    intro k; apply Fin.ext; rfl
  have hβ : ∀ k : Fin (q + 1),
      frontIdx (p + q) r (backIdx p q k) =
        castIdx (Nat.add_assoc p q r).symm (backIdx p (q + r) (frontIdx q r k)) := by
    intro k; apply Fin.ext; rfl
  have hγ : ∀ k : Fin (r + 1),
      backIdx (p + q) r k =
        castIdx (Nat.add_assoc p q r).symm (backIdx p (q + r) (backIdx q r k)) := by
    intro k; apply Fin.ext; simp [backIdx, castIdx]; omega
  rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β, reindexRes_congr F σ hγ γ]

private theorem cechCup_one_left (p : Nat) (α : CechCochain F p)
    (σ : Fin (0 + p + 1) → I) :
    cechCup F 0 p (cechOne F) α σ =
      reindexRes F σ (castIdx (Nat.zero_add p).symm)
        (α (fun k => σ (castIdx (Nat.zero_add p).symm k))) := by
  unfold cechCup cechOne
  rw [reindexRes_one, (F.sec (coverSupp σ)).one_mul]
  apply reindexRes_congr
  intro k
  apply Fin.ext
  simp [backIdx, castIdx]

private theorem cechCup_one_right (p : Nat) (α : CechCochain F p)
    (σ : Fin (p + 0 + 1) → I) :
    cechCup F p 0 α (cechOne F) σ = α σ := by
  unfold cechCup cechOne
  rw [reindexRes_one, mul_one]
  have hfront : ∀ k : Fin (p + 1), frontIdx p 0 k = k := by
    intro k; apply Fin.ext; rfl
  rw [reindexRes_congr F σ hfront α, reindexRes_id]

private theorem cechDiff_cup (p q : Nat)
    (α : CechCochain F p) (β : CechCochain F q) (σ : Fin (p + q + 2) → I) :
    cechDiff F (p + q) (cechCup F p q α β) σ =
      (F.sec (coverSupp σ)).add
        (reindexRes F σ (castIdx (by omega : p + 1 + q = p + q + 1))
          (cechCup F (p + 1) q (cechDiff F p α) β
            (fun k => σ (castIdx (by omega : p + 1 + q = p + q + 1) k))))
        (altSign (F.sec (coverSupp σ)) p
          (cechCup F p (q + 1) α (cechDiff F q β) σ)) := by
  let A := F.sec (coverSupp σ)
  -- Express LHS as sum of p+1 terms (k = 0..p) and q+1 terms (k = p+1..p+q+1)
  let termL (k : Nat) : A.Carrier :=
    if hk : k < p + q + 2 then
      altSign A k (A.mul
        (reindexRes F σ (fun r => faceIdx ⟨k, hk⟩ (frontIdx p q r))
          (α (fun r => σ (faceIdx ⟨k, hk⟩ (frontIdx p q r)))))
        (reindexRes F σ (fun r => faceIdx ⟨k, hk⟩ (backIdx p q r))
          (β (fun r => σ (faceIdx ⟨k, hk⟩ (backIdx p q r))))))
    else A.zero
  have hLHS : cechDiff F (p + q) (cechCup F p q α β) σ = finSum A termL (p + q + 2) := by
    unfold cechDiff cechCup
    apply finSum_congr
    intro k hk
    dsimp only [termL]; rw [dif_pos hk, dif_pos hk, reindexRes_mul, reindexRes_comp, reindexRes_comp]
  -- Express RHS1 as sum of p+2 terms
  let termR1 (k : Nat) : A.Carrier :=
    if hk : k < p + 2 then
      altSign A k (A.mul
        (reindexRes F σ (fun r => castIdx (by omega : p + 1 + q = p + q + 1)
            (frontIdx (p + 1) q (faceIdx ⟨k, hk⟩ r)))
          (α (fun r => σ (castIdx (by omega : p + 1 + q = p + q + 1)
            (frontIdx (p + 1) q (faceIdx ⟨k, hk⟩ r))))))
        (reindexRes F σ (fun r => castIdx (by omega : p + 1 + q = p + q + 1)
            (backIdx (p + 1) q r))
          (β (fun r => σ (castIdx (by omega : p + 1 + q = p + q + 1)
            (backIdx (p + 1) q r))))))
    else A.zero
  have hRHS1 : reindexRes F σ (castIdx (by omega : p + 1 + q = p + q + 1))
      (cechCup F (p + 1) q (cechDiff F p α) β
        (fun k => σ (castIdx (by omega : p + 1 + q = p + q + 1) k))) =
      finSum A termR1 (p + 2) := by
    unfold cechCup cechDiff
    rw [reindexRes_mul, reindexRes_comp, reindexRes_comp,
        reindexRes_finSum, finSum_mul_right]
    apply finSum_congr
    intro k hk
    dsimp only [termR1]; rw [dif_pos hk, dif_pos hk, reindexRes_altSign, reindexRes_comp, altSign_mul_left]
  -- Express RHS2 as sum of q+2 terms
  let termR2 (j : Nat) : A.Carrier :=
    if hj : j < q + 2 then
      altSign A (p + j) (A.mul
        (reindexRes F σ (frontIdx p (q + 1))
          (α (fun r => σ (frontIdx p (q + 1) r))))
        (reindexRes F σ (fun r => backIdx p (q + 1) (faceIdx ⟨j, hj⟩ r))
          (β (fun r => σ (backIdx p (q + 1) (faceIdx ⟨j, hj⟩ r))))))
    else A.zero
  have hRHS2 : altSign A p (cechCup F p (q + 1) α (cechDiff F q β) σ) =
      finSum A termR2 (q + 2) := by
    unfold cechCup cechDiff
    rw [reindexRes_finSum, finSum_mul_left, ← finSum_altSign]
    apply finSum_congr
    intro j hj
    dsimp only [termR2]; rw [dif_pos hj, dif_pos hj, reindexRes_altSign, reindexRes_comp,
        ← altSign_mul_right, ← altSign_add]
  rw [hLHS, hRHS1, hRHS2]
  -- Split LHS at (p + 1) + (q + 1)
  have hlen : p + q + 2 = (p + 1) + (q + 1) := by omega
  rw [hlen, finSum_split]
  -- Split RHS1 at (p + 1) + 1 and RHS2 at 1 + (q + 1)
  have hR1split : finSum A termR1 (p + 2) = A.add (finSum A termR1 (p + 1)) (termR1 (p + 1)) := rfl
  rw [hR1split, finSum_succ_first A termR2 (q + 1)]
  -- Match first p + 1 terms
  have hfirst : finSum A termL (p + 1) = finSum A termR1 (p + 1) := by
    apply finSum_congr
    intro k hk
    have hk1 : k < p + q + 2 := by omega
    have hk2 : k < p + 2 := by omega
    simp only [termL, termR1, dif_pos hk1, dif_pos hk2]
    have hα : ∀ r : Fin (p + 1),
        faceIdx ⟨k, hk1⟩ (frontIdx p q r) =
          castIdx (by omega : p + 1 + q = p + q + 1) (frontIdx (p + 1) q (faceIdx ⟨k, hk2⟩ r)) := by
      intro r; apply Fin.ext; unfold faceIdx frontIdx castIdx
      by_cases h : r.val < k <;> simp [h]
    have hβ : ∀ r : Fin (q + 1),
        faceIdx ⟨k, hk1⟩ (backIdx p q r) =
          castIdx (by omega : p + 1 + q = p + q + 1) (backIdx (p + 1) q r) := by
      intro r; apply Fin.ext; unfold faceIdx backIdx castIdx
      have h : ¬ (p + r.val < k) := by omega
      simp [h]; omega
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
  -- Match last q + 1 terms
  have hlast : finSum A (fun j => termL (p + 1 + j)) (q + 1) =
      finSum A (fun j => termR2 (j + 1)) (q + 1) := by
    apply finSum_congr
    intro j hj
    have hk1 : p + 1 + j < p + q + 2 := by omega
    have hj2 : j + 1 < q + 2 := by omega
    simp only [termL, termR2, dif_pos hk1, dif_pos hj2]
    have hsgn : (p + 1 + j) % 2 = (p + (j + 1)) % 2 := by omega
    rw [altSign_congr A hsgn]
    have hα : ∀ r : Fin (p + 1),
        faceIdx ⟨p + 1 + j, hk1⟩ (frontIdx p q r) = frontIdx p (q + 1) r := by
      intro r; apply Fin.ext; unfold faceIdx frontIdx
      have h : r.val < p + 1 + j := by omega
      simp [h]
    have hβ : ∀ r : Fin (q + 1),
        faceIdx ⟨p + 1 + j, hk1⟩ (backIdx p q r) = backIdx p (q + 1) (faceIdx ⟨j + 1, hj2⟩ r) := by
      intro r; apply Fin.ext; unfold faceIdx backIdx
      by_cases h : r.val < j + 1
      · have h' : p + r.val < p + 1 + j := by omega
        simp [h, h']
      · have h' : ¬ (p + r.val < p + 1 + j) := by omega
        simp [h, h']; omega
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
  -- Middle terms cancel: termR1 (p + 1) + termR2 0 = 0
  have hmid : A.add (termR1 (p + 1)) (termR2 0) = A.zero := by
    have hp1 : p + 1 < p + 2 := by omega
    have h0 : 0 < q + 2 := by omega
    simp only [termR1, termR2, dif_pos hp1, dif_pos h0]
    have hα : ∀ r : Fin (p + 1),
        castIdx (by omega : p + 1 + q = p + q + 1) (frontIdx (p + 1) q (faceIdx ⟨p + 1, hp1⟩ r)) =
          frontIdx p (q + 1) r := by
      intro r; apply Fin.ext; unfold castIdx frontIdx faceIdx
      have h : r.val < p + 1 := r.isLt
      simp [h]
    have hβ : ∀ r : Fin (q + 1),
        castIdx (by omega : p + 1 + q = p + q + 1) (backIdx (p + 1) q r) =
          backIdx p (q + 1) (faceIdx ⟨0, h0⟩ r) := by
      intro r; apply Fin.ext; unfold castIdx backIdx faceIdx
      have h : ¬ (r.val < 0) := by omega
      simp [h]; omega
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
    rw [show p + 0 = p from Nat.add_zero p, altSign_succ, A.add_left_neg]
  rw [hfirst, hlast, A.add_assoc, ← A.add_assoc (termR1 (p + 1)) (termR2 0), hmid, A.zero_add]

end Part1

-- ============================================================================
-- Section 4: Part 2 — Failure of Strict Graded Commutativity
-- ============================================================================

section Part2

private theorem cechCup_not_strictly_graded_comm (R : CommRingObj.{u}) (h10 : R.one ≠ R.zero) :
    ∃ (α β : CechCochain (constPresheaf (ULift.{u} Bool) R) 1)
      (σ : Fin 3 → ULift.{u} Bool),
      cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 α β σ ≠
        R.neg (cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 β α σ) := by
  let α : CechCochain (constPresheaf (ULift.{u} Bool) R) 1 := fun τ =>
    if (τ 0).down = false ∧ (τ 1).down = true then R.one else R.zero
  let β : CechCochain (constPresheaf (ULift.{u} Bool) R) 1 := fun τ =>
    if (τ 0).down = true ∧ (τ 1).down = false then R.one else R.zero
  let σ : Fin 3 → ULift.{u} Bool := fun k =>
    match k.val with
    | 0 => ULift.up false
    | 1 => ULift.up true
    | _ => ULift.up false
  refine ⟨α, β, σ, ?_⟩
  have h1 : cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 α β σ = R.one := by
    change R.mul (if (σ ⟨0, by omega⟩).down = false ∧ (σ ⟨1, by omega⟩).down = true then R.one else R.zero)
                 (if (σ ⟨1, by omega⟩).down = true ∧ (σ ⟨2, by omega⟩).down = false then R.one else R.zero) = R.one
    simp [σ, R.one_mul]
  have h2 : cechCup (constPresheaf (ULift.{u} Bool) R) 1 1 β α σ = R.zero := by
    change R.mul (if (σ ⟨0, by omega⟩).down = true ∧ (σ ⟨1, by omega⟩).down = false then R.one else R.zero)
                 (if (σ ⟨1, by omega⟩).down = false ∧ (σ ⟨2, by omega⟩).down = true then R.one else R.zero) = R.zero
    simp [σ, mul_zero]
  rw [h1, h2, neg_zero]
  exact h10

end Part2

-- ============================================================================
-- Section 5: Part 3 — Steenrod `⌣₁` Coboundary Identity
-- ============================================================================

section Part3

variable {I : Type u} (F : CoverPresheaf I)

private theorem steenrod_cup1_coboundary (p q : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1))
    (σ : Fin (p + q + 3) → I) :
    let A := F.sec (coverSupp σ)
    let d_u1 := cechDiff F (p + q + 1) (cechCup1 F p q α β) σ
    let da_u1 := reindexRes F σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2))
      (cechCup1 F (p + 1) q (cechDiff F (p + 1) α) β
        (fun k => σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2) k)))
    let a_u1_db := cechCup1 F p (q + 1) α (cechDiff F (q + 1) β) σ
    let ab := reindexRes F σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
      (cechCup F (p + 1) (q + 1) α β
        (fun k => σ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k)))
    let ba := reindexRes F σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2))
      (cechCup F (q + 1) (p + 1) β α
        (fun k => σ (castIdx (by omega : (q + 1) + (p + 1) = p + q + 2) k)))
    A.add (A.add d_u1 (A.neg da_u1)) (A.neg (altSign A (p + 1) a_u1_db)) =
      altSign A (p + q + 1) (A.add ab (A.neg (altSign A ((p + 1) * (q + 1)) ba))) := by
  intro A d_u1 da_u1 a_u1_db ab ba
  apply sub_sub_eq_of_add
  -- Goal: da_u1 + (-1)^(p+1) a_u1_db = d_u1 + (- (-1)^(p+q+1) (ab - (-1)^((p+1)(q+1)) ba))
  -- Step 1: Expand d_u1 as double sum over s ∈ 0..p, k ∈ 0..p+q+2
  let D (s k : Nat) : A.Carrier :=
    if hs : s < p + 1 then
      if hk : k < p + q + 3 then
        altSign A (k + (p + 1 - s) * (q + 2))
          (A.mul
            (reindexRes F σ (fun r => faceIdx ⟨k, hk⟩ (cup1OuterIdx p q s r))
              (α (fun r => σ (faceIdx ⟨k, hk⟩ (cup1OuterIdx p q s r)))))
            (reindexRes F σ (fun r => faceIdx ⟨k, hk⟩ (cup1InnerIdx p q s hs r))
              (β (fun r => σ (faceIdx ⟨k, hk⟩ (cup1InnerIdx p q s hs r))))))
      else A.zero
    else A.zero
  have hd_u1 : d_u1 = finSum A (fun s => finSum A (fun k => D s k) (p + q + 3)) (p + 1) := by
    rw [finSum_comm]
    unfold d_u1 cechDiff cechCup1
    apply finSum_congr
    intro k hk
    rw [dif_pos hk, reindexRes_finSum, ← finSum_altSign]
    apply finSum_congr
    intro s hs
    simp only [D, dif_pos hs, dif_pos hk]
    rw [reindexRes_altSign, reindexRes_mul, reindexRes_comp, reindexRes_comp, ← altSign_add]
  -- Split inner k-sum of d_u1 into 3 pieces: (s + 1) + (q + 1) + (p + 1 - s)
  let dA : A.Carrier :=
    finSum A (fun s => finSum A (fun k => D s k) (s + 1)) (p + 1)
  let dB : A.Carrier :=
    finSum A (fun s => finSum A (fun j => D s (s + 1 + j)) (q + 1)) (p + 1)
  let dC : A.Carrier :=
    finSum A (fun s => finSum A (fun j => D s (s + q + 2 + j)) (p + 1 - s)) (p + 1)
  have hd_split : d_u1 = A.add (A.add dA dB) dC := by
    rw [hd_u1]
    dsimp only [dA, dB, dC]
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr
    intro s hs
    have hlen : p + q + 3 = ((s + 1) + (q + 1)) + (p + 1 - s) := by omega
    rw [hlen, finSum_split, finSum_split]
    congr 1
    apply finSum_congr
    intro j _
    have hj : (s + 1) + (q + 1) + j = s + q + 2 + j := by omega
    rw [hj]
  -- Step 2: Expand da_u1 as double sum over s ∈ 0..p+1, k ∈ 0..p+2
  let DA (s k : Nat) : A.Carrier :=
    if hs : s < p + 2 then
      if hk : k < p + 3 then
        altSign A (k + (p + 2 - s) * (q + 2))
          (A.mul
            (reindexRes F σ (fun r => castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
                (cup1OuterIdx (p + 1) q s (faceIdx ⟨k, hk⟩ r)))
              (α (fun r => σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
                (cup1OuterIdx (p + 1) q s (faceIdx ⟨k, hk⟩ r))))))
            (reindexRes F σ (fun r => castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
                (cup1InnerIdx (p + 1) q s hs r))
              (β (fun r => σ (castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
                (cup1InnerIdx (p + 1) q s hs r))))))
      else A.zero
    else A.zero
  have hda_u1 : da_u1 = finSum A (fun s => finSum A (fun k => DA s k) (p + 3)) (p + 2) := by
    unfold da_u1 cechCup1 cechDiff
    rw [reindexRes_finSum]
    apply finSum_congr
    intro s hs
    rw [dif_pos hs, reindexRes_altSign, reindexRes_mul, reindexRes_comp, reindexRes_comp,
        reindexRes_finSum, finSum_mul_right, ← finSum_altSign]
    apply finSum_congr
    intro k hk
    simp only [DA, dif_pos hs, dif_pos hk]
    rw [reindexRes_altSign, reindexRes_comp, ← altSign_mul_left, ← altSign_add,
        Nat.add_comm ((p + 1 + 1 - s) * (q + 2)) k]
  -- Split inner k-sum of da_u1 into 4 pieces: s + 1 + 1 + (p + 1 - s)
  let daA : A.Carrier :=
    finSum A (fun s => finSum A (fun k => DA s k) s) (p + 2)
  let daM0 : A.Carrier :=
    finSum A (fun s => DA s s) (p + 2)
  let daM1 : A.Carrier :=
    finSum A (fun s => DA s (s + 1)) (p + 2)
  let daC : A.Carrier :=
    finSum A (fun s => finSum A (fun j => DA s (s + 2 + j)) (p + 1 - s)) (p + 2)
  have hda_split : da_u1 = A.add (A.add daA daC) (A.add daM0 daM1) := by
    rw [hda_u1]
    dsimp only [daA, daC, daM0, daM1]
    rw [← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro s hs
    have hlen : p + 3 = ((s + 1) + 1) + (p + 1 - s) := by omega
    rw [hlen, finSum_split]
    have h1 : finSum A (fun k => DA s k) ((s + 1) + 1) =
        A.add (A.add (finSum A (fun k => DA s k) s) (DA s s)) (DA s (s + 1)) := rfl
    rw [h1]
    rw [A.add_assoc (finSum A (fun k => DA s k) s),
        A.add_assoc (finSum A (fun k => DA s k) s),
        A.add_comm (A.add (DA s s) (DA s (s + 1))),
        ← A.add_assoc (finSum A (fun k => DA s k) s)]
  -- Step 3: Expand (-1)^(p+1) a_u1_db as double sum over s ∈ 0..p, k ∈ 0..q+2
  let DB (s k : Nat) : A.Carrier :=
    if hs : s < p + 1 then
      if hk : k < q + 3 then
        altSign A ((p + 1) + (p + 1 - s) * (q + 3) + k)
          (A.mul
            (reindexRes F σ (cup1OuterIdx p (q + 1) s)
              (α (fun r => σ (cup1OuterIdx p (q + 1) s r))))
            (reindexRes F σ (fun r => cup1InnerIdx p (q + 1) s hs (faceIdx ⟨k, hk⟩ r))
              (β (fun r => σ (cup1InnerIdx p (q + 1) s hs (faceIdx ⟨k, hk⟩ r))))))
      else A.zero
    else A.zero
  have hdb : altSign A (p + 1) a_u1_db =
      finSum A (fun s => finSum A (fun k => DB s k) (q + 3)) (p + 1) := by
    unfold a_u1_db cechCup1 cechDiff
    rw [← finSum_altSign]
    apply finSum_congr
    intro s hs
    rw [dif_pos hs, reindexRes_finSum, finSum_mul_left, ← finSum_altSign, ← finSum_altSign]
    apply finSum_congr
    intro k hk
    simp only [DB, dif_pos hs, dif_pos hk]
    rw [reindexRes_altSign, reindexRes_comp, ← altSign_mul_right,
        ← altSign_add, ← altSign_add, Nat.add_assoc]
  -- Split inner k-sum of DB into 3 pieces: k = 0, k = 1..q+1, k = q+2
  let db0 : A.Carrier := finSum A (fun s => DB s 0) (p + 1)
  let dbMid : A.Carrier := finSum A (fun s => finSum A (fun j => DB s (j + 1)) (q + 1)) (p + 1)
  let dbLast : A.Carrier := finSum A (fun s => DB s (q + 2)) (p + 1)
  have hdb_split : altSign A (p + 1) a_u1_db = A.add dbMid (A.add db0 dbLast) := by
    rw [hdb]
    dsimp only [dbMid, db0, dbLast]
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr
    intro s _
    have h1 : finSum A (fun k => DB s k) (q + 3) =
        A.add (finSum A (fun k => DB s k) (q + 2)) (DB s (q + 2)) := rfl
    rw [h1, finSum_succ_first A (fun k => DB s k) (q + 1)]
    rw [A.add_comm (DB s 0), A.add_assoc]
  -- Step 4: Match the 3 interior/exterior sums: daA = dA, dbMid = dB, daC = dC
  have hA : daA = dA := by
    dsimp only [daA, dA]
    rw [finSum_succ_first A (fun s => finSum A (fun k => DA s k) s) (p + 1)]
    change A.add A.zero (finSum A (fun s => finSum A (fun k => DA (s + 1) k) (s + 1)) (p + 1)) = _
    rw [A.zero_add]
    apply finSum_congr
    intro s hs
    apply finSum_congr
    intro k hk
    have hs1 : s + 1 < p + 2 := by omega
    have hk1 : k < p + 3 := by omega
    have hk2 : k < p + q + 3 := by omega
    simp only [DA, D, dif_pos hs, dif_pos hs1, dif_pos hk1, dif_pos hk2]
    have hsgn : (k + (p + 2 - (s + 1)) * (q + 2)) % 2 = (k + (p + 1 - s) * (q + 2)) % 2 := by
      have : p + 2 - (s + 1) = p + 1 - s := by omega
      rw [this]
    rw [altSign_congr A hsgn]
    have hα : ∀ r : Fin (p + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1OuterIdx (p + 1) q (s + 1) (faceIdx ⟨k, hk1⟩ r)) =
        faceIdx ⟨k, hk2⟩ (cup1OuterIdx p q s r) := by
      intro r; apply Fin.ext; unfold castIdx cup1OuterIdx faceIdx
      by_cases h1 : r.val < k
      · have h2 : r.val ≤ s + 1 := by omega
        have h3 : r.val ≤ s := by omega
        simp [h1, h2, h3]
      · by_cases h2 : r.val ≤ s
        · have h3 : r.val + 1 ≤ s + 1 := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (r.val + 1 ≤ s + 1) := by omega
          have h4 : ¬ (r.val + q < k) := by omega
          simp [h1, h2, h3, h4]; omega
    have hβ : ∀ r : Fin (q + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1InnerIdx (p + 1) q (s + 1) hs1 r) =
        faceIdx ⟨k, hk2⟩ (cup1InnerIdx p q s hs r) := by
      intro r; apply Fin.ext; unfold castIdx cup1InnerIdx faceIdx
      have h : ¬ (s + r.val < k) := by omega
      simp [h]; omega
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
  have hB : dbMid = dB := by
    dsimp only [dbMid, dB]
    apply finSum_congr
    intro s hs
    apply finSum_congr
    intro j hj
    have hj1 : j + 1 < q + 3 := by omega
    have hk2 : s + 1 + j < p + q + 3 := by omega
    simp only [DB, D, dif_pos hs, dif_pos hj1, dif_pos hk2]
    have hsgn : ((p + 1) + (p + 1 - s) * (q + 3) + (j + 1)) % 2 =
        ((s + 1 + j) + (p + 1 - s) * (q + 2)) % 2 := by
      have hmul : (p + 1 - s) * (q + 3) = (p + 1 - s) * (q + 2) + (p + 1 - s) := by
        rw [Nat.mul_succ]
      omega
    rw [altSign_congr A hsgn]
    have hα : ∀ r : Fin (p + 2),
        cup1OuterIdx p (q + 1) s r =
        faceIdx ⟨s + 1 + j, hk2⟩ (cup1OuterIdx p q s r) := by
      intro r; apply Fin.ext; unfold cup1OuterIdx faceIdx
      by_cases h1 : r.val ≤ s
      · have h2 : r.val < s + 1 + j := by omega
        simp [h1, h2]
      · have h2 : ¬ (r.val + q < s + 1 + j) := by omega
        simp [h1, h2]; omega
    have hβ : ∀ r : Fin (q + 2),
        cup1InnerIdx p (q + 1) s hs (faceIdx ⟨j + 1, hj1⟩ r) =
        faceIdx ⟨s + 1 + j, hk2⟩ (cup1InnerIdx p q s hs r) := by
      intro r; apply Fin.ext; unfold cup1InnerIdx faceIdx
      by_cases h1 : r.val < j + 1
      · have h2 : s + r.val < s + 1 + j := by omega
        simp [h1, h2]
      · have h2 : ¬ (s + r.val < s + 1 + j) := by omega
        simp [h1, h2]; omega
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
  have hC : daC = dC := by
    dsimp only [daC, dC]
    have hlast0 : finSum A (fun j => DA (p + 1) (p + 1 + 2 + j)) (p + 1 - (p + 1)) = A.zero := by
      have : p + 1 - (p + 1) = 0 := by omega
      rw [this]; rfl
    have hsplit : finSum A (fun s => finSum A (fun j => DA s (s + 2 + j)) (p + 1 - s)) (p + 2) =
        A.add (finSum A (fun s => finSum A (fun j => DA s (s + 2 + j)) (p + 1 - s)) (p + 1))
              (finSum A (fun j => DA (p + 1) (p + 1 + 2 + j)) (p + 1 - (p + 1))) := rfl
    rw [hsplit, hlast0, add_zero]
    apply finSum_congr
    intro s hs
    apply finSum_congr
    intro j hj
    have hs1 : s < p + 2 := by omega
    have hk1 : s + 2 + j < p + 3 := by omega
    have hk2 : s + q + 2 + j < p + q + 3 := by omega
    simp only [DA, D, dif_pos hs, dif_pos hs1, dif_pos hk1, dif_pos hk2]
    have hsgn : ((s + 2 + j) + (p + 2 - s) * (q + 2)) % 2 =
        ((s + q + 2 + j) + (p + 1 - s) * (q + 2)) % 2 := by
      have hmul : (p + 2 - s) * (q + 2) = (p + 1 - s) * (q + 2) + (q + 2) := by
        have hsub : p + 2 - s = (p + 1 - s) + 1 := by omega
        rw [hsub, Nat.succ_mul]
      omega
    rw [altSign_congr A hsgn]
    have hα : ∀ r : Fin (p + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1OuterIdx (p + 1) q s (faceIdx ⟨s + 2 + j, hk1⟩ r)) =
        faceIdx ⟨s + q + 2 + j, hk2⟩ (cup1OuterIdx p q s r) := by
      intro r; apply Fin.ext; unfold castIdx cup1OuterIdx faceIdx
      by_cases h1 : r.val ≤ s
      · have h2 : r.val < s + 2 + j := by omega
        have h3 : r.val < s + q + 2 + j := by omega
        simp [h1, h2, h3]
      · by_cases h2 : r.val < s + 2 + j
        · have h3 : r.val + q < s + q + 2 + j := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (r.val + 1 ≤ s) := by omega
          have h4 : ¬ (r.val + q < s + q + 2 + j) := by omega
          simp [h1, h2, h3, h4]; omega
    have hβ : ∀ r : Fin (q + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1InnerIdx (p + 1) q s hs1 r) =
        faceIdx ⟨s + q + 2 + j, hk2⟩ (cup1InnerIdx p q s hs r) := by
      intro r; apply Fin.ext; unfold castIdx cup1InnerIdx faceIdx
      have h : s + r.val < s + q + 2 + j := by omega
      simp [h]
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
  -- Step 5: Cancel boundary sums daM0(s+1) + db0(s) = 0 and daM1(s) + dbLast(s) = 0
  have hM0_cancel : A.add daM0 db0 = DA 0 0 := by
    dsimp only [daM0, db0]
    rw [finSum_succ_first A (fun s => DA s s) (p + 1), A.add_assoc]
    have hsum0 : A.add (finSum A (fun s => DA (s + 1) (s + 1)) (p + 1))
                       (finSum A (fun s => DB s 0) (p + 1)) = A.zero := by
      rw [← finSum_add]
      apply finSum_zero
      intro s hs
      have hs1 : s + 1 < p + 2 := by omega
      have hk1 : s + 1 < p + 3 := by omega
      have h0 : 0 < q + 3 := by omega
      simp only [DA, DB, dif_pos hs, dif_pos hs1, dif_pos hk1, dif_pos h0]
      have hα : ∀ r : Fin (p + 2),
          castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
            (cup1OuterIdx (p + 1) q (s + 1) (faceIdx ⟨s + 1, hk1⟩ r)) =
          cup1OuterIdx p (q + 1) s r := by
        intro r; apply Fin.ext; unfold castIdx cup1OuterIdx faceIdx
        by_cases h1 : r.val ≤ s
        · have h2 : r.val < s + 1 := by omega
          have h3 : r.val ≤ s + 1 := by omega
          simp [h1, h2, h3]
        · have h2 : ¬ (r.val < s + 1) := by omega
          have h3 : ¬ (r.val + 1 ≤ s + 1) := by omega
          simp [h1, h2, h3]; omega
      have hβ : ∀ r : Fin (q + 2),
          castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
            (cup1InnerIdx (p + 1) q (s + 1) hs1 r) =
          cup1InnerIdx p (q + 1) s hs (faceIdx ⟨0, h0⟩ r) := by
        intro r; apply Fin.ext; unfold castIdx cup1InnerIdx faceIdx
        have h : ¬ (r.val < 0) := by omega
        simp [h]; omega
      rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
      have hsgn : ((s + 1) + (p + 2 - (s + 1)) * (q + 2)) % 2 =
          (((p + 1) + (p + 1 - s) * (q + 3) + 0) + 1) % 2 := by
        have hsub : p + 2 - (s + 1) = p + 1 - s := by omega
        have hmul : (p + 1 - s) * (q + 3) = (p + 1 - s) * (q + 2) + (p + 1 - s) := by
          rw [Nat.mul_succ]
        rw [hsub, hmul]; omega
      rw [altSign_congr A hsgn, altSign_succ]
      exact A.add_left_neg _
    rw [hsum0, add_zero]
  have hM1_cancel : A.add daM1 dbLast = DA (p + 1) (p + 2) := by
    dsimp only [daM1, dbLast]
    have hsplit : finSum A (fun s => DA s (s + 1)) (p + 2) =
        A.add (finSum A (fun s => DA s (s + 1)) (p + 1)) (DA (p + 1) (p + 2)) := rfl
    rw [hsplit, A.add_comm (finSum A (fun s => DA s (s + 1)) (p + 1)), A.add_assoc]
    have hsum0 : A.add (finSum A (fun s => DA s (s + 1)) (p + 1))
                       (finSum A (fun s => DB s (q + 2)) (p + 1)) = A.zero := by
      rw [← finSum_add]
      apply finSum_zero
      intro s hs
      have hs1 : s < p + 2 := by omega
      have hk1 : s + 1 < p + 3 := by omega
      have hq2 : q + 2 < q + 3 := by omega
      simp only [DA, DB, dif_pos hs, dif_pos hs1, dif_pos hk1, dif_pos hq2]
      have hα : ∀ r : Fin (p + 2),
          castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
            (cup1OuterIdx (p + 1) q s (faceIdx ⟨s + 1, hk1⟩ r)) =
          cup1OuterIdx p (q + 1) s r := by
        intro r; apply Fin.ext; unfold castIdx cup1OuterIdx faceIdx
        by_cases h1 : r.val ≤ s
        · have h2 : r.val < s + 1 := by omega
          simp [h1, h2]
        · have h2 : ¬ (r.val < s + 1) := by omega
          have h3 : ¬ (r.val + 1 ≤ s) := by omega
          simp [h1, h2, h3]; omega
      have hβ : ∀ r : Fin (q + 2),
          castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
            (cup1InnerIdx (p + 1) q s hs1 r) =
          cup1InnerIdx p (q + 1) s hs (faceIdx ⟨q + 2, hq2⟩ r) := by
        intro r; apply Fin.ext; unfold castIdx cup1InnerIdx faceIdx
        have h : r.val < q + 2 := r.isLt
        simp [h]
      rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
      have hsgn : ((s + 1) + (p + 2 - s) * (q + 2)) % 2 =
          (((p + 1) + (p + 1 - s) * (q + 3) + (q + 2)) + 1) % 2 := by
        have hsub : p + 2 - s = (p + 1 - s) + 1 := by omega
        have hmul1 : (p + 2 - s) * (q + 2) = (p + 1 - s) * (q + 2) + (q + 2) := by
          rw [hsub, Nat.succ_mul]
        have hmul2 : (p + 1 - s) * (q + 3) = (p + 1 - s) * (q + 2) + (p + 1 - s) := by
          rw [Nat.mul_succ]
        omega
      rw [altSign_congr A hsgn, altSign_succ, A.add_left_neg]
    rw [hsum0, add_zero]
  -- Step 6: Identify the two surviving boundary terms DA 0 0 and DA (p + 1) (p + 2)
  have hDA00 : DA 0 0 = altSign A ((p + q + 1) + (p + 1) * (q + 1)) ba := by
    have hs0 : 0 < p + 2 := by omega
    have hk0 : 0 < p + 3 := by omega
    simp only [DA, dif_pos hs0, dif_pos hk0]
    unfold ba cechCup
    rw [reindexRes_mul, reindexRes_comp, reindexRes_comp, A.mul_comm]
    have hα : ∀ r : Fin (p + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1OuterIdx (p + 1) q 0 (faceIdx ⟨0, hk0⟩ r)) =
        castIdx (by omega : (q + 1) + (p + 1) = p + q + 2) (backIdx (q + 1) (p + 1) r) := by
      intro r; apply Fin.ext; unfold castIdx cup1OuterIdx faceIdx backIdx
      have h1 : ¬ (r.val < 0) := by omega
      have h2 : ¬ (r.val + 1 ≤ 0) := by omega
      simp [h1, h2]; omega
    have hβ : ∀ r : Fin (q + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1InnerIdx (p + 1) q 0 hs0 r) =
        castIdx (by omega : (q + 1) + (p + 1) = p + q + 2) (frontIdx (q + 1) (p + 1) r) := by
      intro r; apply Fin.ext; unfold castIdx cup1InnerIdx frontIdx
      simp
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
    have hsgn : (0 + (p + 2 - 0) * (q + 2)) % 2 = ((p + q + 1) + (p + 1) * (q + 1)) % 2 := by
      have h1 : (p + 2) * (q + 2) = (p + 1) * (q + 1) + (p + 1) + (q + 1) + 1 := by
        rw [Nat.succ_mul, Nat.mul_succ]; omega
      rw [Nat.zero_add, Nat.sub_zero, h1]; omega
    exact altSign_congr A hsgn _
  have hDAlast : DA (p + 1) (p + 2) = A.neg (altSign A (p + q + 1) ab) := by
    have hsp : p + 1 < p + 2 := by omega
    have hkp : p + 2 < p + 3 := by omega
    simp only [DA, dif_pos hsp, dif_pos hkp]
    unfold ab cechCup
    rw [reindexRes_mul, reindexRes_comp, reindexRes_comp]
    have hα : ∀ r : Fin (p + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1OuterIdx (p + 1) q (p + 1) (faceIdx ⟨p + 2, hkp⟩ r)) =
        castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) (frontIdx (p + 1) (q + 1) r) := by
      intro r; apply Fin.ext; unfold castIdx cup1OuterIdx faceIdx frontIdx
      have h1 : r.val < p + 2 := r.isLt
      have h2 : r.val ≤ p + 1 := by omega
      simp [h1, h2]
    have hβ : ∀ r : Fin (q + 2),
        castIdx (by omega : (p + 1) + q + 1 = p + q + 2)
          (cup1InnerIdx (p + 1) q (p + 1) hsp r) =
        castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) (backIdx (p + 1) (q + 1) r) := by
      intro r; apply Fin.ext; unfold castIdx cup1InnerIdx backIdx
      simp
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β]
    have hsgn : ((p + 2) + (p + 2 - (p + 1)) * (q + 2)) % 2 = ((p + q + 1) + 1) % 2 := by
      have hsub : p + 2 - (p + 1) = 1 := by omega
      rw [hsub, Nat.one_mul]; omega
    rw [altSign_congr A hsgn, altSign_succ]
  -- Step 7: Combine everything
  rw [hda_split, hdb_split, hd_split, hA, hB, hC]
  rw [add_four A (A.add dA dC) (A.add daM0 daM1) dB (A.add db0 dbLast)]
  rw [add_four A daM0 daM1 db0 dbLast, hM0_cancel, hM1_cancel, hDA00, hDAlast]
  have hreorder : A.add (A.add dA dC) dB = A.add (A.add dA dB) dC := by
    rw [A.add_assoc, A.add_comm dC dB, ← A.add_assoc]
  rw [hreorder]
  congr 1
  rw [altSign_add_val, altSign_neg, neg_add, neg_neg, altSign_add, A.add_comm]

end Part3

-- ============================================================================
-- Section 6: Part 4 — Hirsch Formula
-- ============================================================================

section Part4

variable {I : Type u} (F : CoverPresheaf I)

private theorem hirsch_formula (p q r : Nat)
    (α : CechCochain F (p + 1)) (β : CechCochain F (q + 1)) (γ : CechCochain F (r + 1))
    (σ : Fin (p + q + r + 3) → I) :
    let A := F.sec (coverSupp σ)
    let lhs := reindexRes F σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2))
      (cechCup1 F (p + q + 1) r
        (fun τ => reindexRes F τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2))
          (cechCup F (p + 1) (q + 1) α β
            (fun k => τ (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) k))))
        γ
        (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2) k)))
    let rhs1 := reindexRes F σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2))
      (cechCup F (p + 1) (q + r + 1) α (cechCup1 F q r β γ)
        (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2) k)))
    let rhs2 := reindexRes F σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2))
      (cechCup F (p + r + 1) (q + 1) (cechCup1 F p r α γ) β
        (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2) k)))
    lhs = A.add rhs1 (altSign A ((q + 1) * (r + 2)) rhs2) := by
  intro A lhs rhs1 rhs2
  -- Expand lhs as a sum of (p + q + 2) terms
  let termL (s : Nat) : A.Carrier :=
    if hs : s < p + q + 2 then
      altSign A ((p + q + 2 - s) * (r + 2))
        (A.mul
          (A.mul
            (reindexRes F σ (fun k => castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
                (cup1OuterIdx (p + q + 1) r s (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
                  (frontIdx (p + 1) (q + 1) k))))
              (α (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
                (cup1OuterIdx (p + q + 1) r s (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
                  (frontIdx (p + 1) (q + 1) k)))))))
            (reindexRes F σ (fun k => castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
                (cup1OuterIdx (p + q + 1) r s (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
                  (backIdx (p + 1) (q + 1) k))))
              (β (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
                (cup1OuterIdx (p + q + 1) r s (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2)
                  (backIdx (p + 1) (q + 1) k))))))))
          (reindexRes F σ (fun k => castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
              (cup1InnerIdx (p + q + 1) r s hs k))
            (γ (fun k => σ (castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
              (cup1InnerIdx (p + q + 1) r s hs k))))))
    else A.zero
  have hlhs : lhs = finSum A termL (p + q + 2) := by
    unfold lhs cechCup1 cechCup
    rw [reindexRes_finSum]
    apply finSum_congr
    intro s hs
    simp only [termL, dif_pos hs]
    rw [reindexRes_altSign, reindexRes_mul, reindexRes_comp, reindexRes_comp,
        reindexRes_comp, reindexRes_mul, reindexRes_comp, reindexRes_comp]
  -- Expand rhs1 as a sum of (q + 1) terms
  let termR1 (t : Nat) : A.Carrier :=
    if ht : t < q + 1 then
      altSign A ((q + 1 - t) * (r + 2))
        (A.mul
          (reindexRes F σ (fun k => castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
              (frontIdx (p + 1) (q + r + 1) k))
            (α (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
              (frontIdx (p + 1) (q + r + 1) k)))))
          (A.mul
            (reindexRes F σ (fun k => castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
                (backIdx (p + 1) (q + r + 1) (cup1OuterIdx q r t k)))
              (β (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
                (backIdx (p + 1) (q + r + 1) (cup1OuterIdx q r t k))))))
            (reindexRes F σ (fun k => castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
                (backIdx (p + 1) (q + r + 1) (cup1InnerIdx q r t ht k)))
              (γ (fun k => σ (castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
                (backIdx (p + 1) (q + r + 1) (cup1InnerIdx q r t ht k))))))))
    else A.zero
  have hrhs1 : rhs1 = finSum A termR1 (q + 1) := by
    unfold rhs1 cechCup cechCup1
    rw [reindexRes_mul, reindexRes_comp, reindexRes_comp, reindexRes_finSum, finSum_mul_left]
    apply finSum_congr
    intro t ht
    simp only [termR1, dif_pos ht]
    rw [reindexRes_altSign, reindexRes_mul, reindexRes_comp, reindexRes_comp, ← altSign_mul_right]
  -- Expand altSign ((q+1)*(r+2)) rhs2 as a sum of (p + 1) terms
  let termR2 (s : Nat) : A.Carrier :=
    if hs : s < p + 1 then
      altSign A ((q + 1) * (r + 2) + (p + 1 - s) * (r + 2))
        (A.mul
          (A.mul
            (reindexRes F σ (fun k => castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
                (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s k)))
              (α (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
                (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s k))))))
            (reindexRes F σ (fun k => castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
                (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs k)))
              (γ (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
                (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs k)))))))
          (reindexRes F σ (fun k => castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
              (backIdx (p + r + 1) (q + 1) k))
            (β (fun k => σ (castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
              (backIdx (p + r + 1) (q + 1) k))))))
    else A.zero
  have hrhs2 : altSign A ((q + 1) * (r + 2)) rhs2 = finSum A termR2 (p + 1) := by
    unfold rhs2 cechCup cechCup1
    rw [reindexRes_mul, reindexRes_comp, reindexRes_comp, reindexRes_finSum,
        finSum_mul_right, ← finSum_altSign]
    apply finSum_congr
    intro s hs
    simp only [termR2, dif_pos hs]
    rw [reindexRes_altSign, reindexRes_mul, reindexRes_comp, reindexRes_comp,
        ← altSign_mul_left, ← altSign_add]
  rw [hlhs, hrhs1, hrhs2]
  have hlen : p + q + 2 = (p + 1) + (q + 1) := by omega
  rw [hlen, finSum_split, A.add_comm]
  congr 1
  · -- Second part: s = p + 1 + t (t ∈ 0..q) matches termR1 t
    apply finSum_congr
    intro t ht
    have hs : p + 1 + t < p + q + 2 := by omega
    simp only [termL, termR1, dif_pos hs, dif_pos ht]
    have hsgn : (p + q + 2 - (p + 1 + t)) * (r + 2) = (q + 1 - t) * (r + 2) := by
      have : p + q + 2 - (p + 1 + t) = q + 1 - t := by omega
      rw [this]
    rw [hsgn, A.mul_assoc]
    have hα : ∀ k : Fin (p + 2),
        castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
          (cup1OuterIdx (p + q + 1) r (p + 1 + t)
            (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) (frontIdx (p + 1) (q + 1) k))) =
        castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
          (frontIdx (p + 1) (q + r + 1) k) := by
      intro k; apply Fin.ext; unfold castIdx cup1OuterIdx frontIdx
      have h : k.val ≤ p + 1 + t := by omega
      simp [h]
    have hβ : ∀ k : Fin (q + 2),
        castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
          (cup1OuterIdx (p + q + 1) r (p + 1 + t)
            (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) (backIdx (p + 1) (q + 1) k))) =
        castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
          (backIdx (p + 1) (q + r + 1) (cup1OuterIdx q r t k)) := by
      intro k; apply Fin.ext; unfold castIdx cup1OuterIdx backIdx
      by_cases h : k.val ≤ t
      · have h' : p + 1 + k.val ≤ p + 1 + t := by omega
        simp [h, h']
      · have h' : ¬ (p + 1 + k.val ≤ p + 1 + t) := by omega
        simp [h, h']; omega
    have hγ : ∀ k : Fin (r + 2),
        castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
          (cup1InnerIdx (p + q + 1) r (p + 1 + t) hs k) =
        castIdx (by omega : (p + 1) + (q + r + 1) = p + q + r + 2)
          (backIdx (p + 1) (q + r + 1) (cup1InnerIdx q r t ht k)) := by
      intro k; apply Fin.ext; unfold castIdx cup1InnerIdx backIdx
      simp; omega
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β, reindexRes_congr F σ hγ γ]
  · -- First part: s ∈ 0..p matches termR2 s
    apply finSum_congr
    intro s hs
    have hs' : s < p + q + 2 := by omega
    simp only [termL, termR2, dif_pos hs, dif_pos hs']
    have hsgn : (p + q + 2 - s) * (r + 2) = (q + 1) * (r + 2) + (p + 1 - s) * (r + 2) := by
      have hsub : p + q + 2 - s = (q + 1) + (p + 1 - s) := by omega
      rw [hsub, Nat.add_mul]
    rw [hsgn]
    have hα : ∀ k : Fin (p + 2),
        castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
          (cup1OuterIdx (p + q + 1) r s
            (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) (frontIdx (p + 1) (q + 1) k))) =
        castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
          (frontIdx (p + r + 1) (q + 1) (cup1OuterIdx p r s k)) := by
      intro k; apply Fin.ext; unfold castIdx cup1OuterIdx frontIdx
      by_cases h : k.val ≤ s <;> simp [h]
    have hβ : ∀ k : Fin (q + 2),
        castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
          (cup1OuterIdx (p + q + 1) r s
            (castIdx (by omega : (p + 1) + (q + 1) = p + q + 2) (backIdx (p + 1) (q + 1) k))) =
        castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
          (backIdx (p + r + 1) (q + 1) k) := by
      intro k; apply Fin.ext; unfold castIdx cup1OuterIdx backIdx
      have h : ¬ (p + 1 + k.val ≤ s) := by omega
      simp [h]; omega
    have hγ : ∀ k : Fin (r + 2),
        castIdx (by omega : (p + q + 1) + r + 1 = p + q + r + 2)
          (cup1InnerIdx (p + q + 1) r s hs' k) =
        castIdx (by omega : (p + r + 1) + (q + 1) = p + q + r + 2)
          (frontIdx (p + r + 1) (q + 1) (cup1InnerIdx p r s hs k)) := by
      intro k; apply Fin.ext; unfold castIdx cup1InnerIdx frontIdx
      simp
    rw [reindexRes_congr F σ hα α, reindexRes_congr F σ hβ β, reindexRes_congr F σ hγ γ]
    -- Reorder (a * b) * c = (a * c) * b using associativity and commutativity
    congr 1
    rw [A.mul_assoc, A.mul_assoc]; congr 1; exact A.mul_comm _ _

end Part4

-- ============================================================================
-- Section 7: Final Assembly
-- ============================================================================

end OMA.P_mo_291505

open OMA.S_mo_291505 OMA.P_mo_291505 in
theorem OMA.solution : type_of% @OMA.S_mo_291505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I F
    exact ⟨cechDiff_sq F, cechCup_assoc F, cechCup_one_left F, cechCup_one_right F, cechDiff_cup F⟩
  · exact cechCup_not_strictly_graded_comm
  · intro I F p q α β σ
    exact steenrod_cup1_coboundary F p q α β σ
  · intro I F p q r α β γ σ
    exact hirsch_formula F p q r α β γ σ
