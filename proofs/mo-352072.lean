import OMAStatements.S_mo_352072

/-!
# Proof of `mo-352072`: Algorithmic Basis Construction for Symmetric Kac–Moody Root Spaces

Constructive, first-principles proof of `OMA.S_mo_352072.main`:
1. Length grading, adjointness, and recursive radical criterion `InRadical A x ↔ ∀ j, InRadical A (lower A j x)`.
2. Gram-matrix linear independence certificate.
3. Universal vanishing of antisymmetry (`replicate (r + 2) i`) and all Serre relations `serrePower (m + 1) i j`.
4. Explicit algorithmic basis extraction on `sl₃`, affine `A₁^(1)`, and hyperbolic `H₂(3)`.
-/

namespace OMA.P_mo_352072

open OMA.S_mo_352072

section CombAlgebra

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Pointwise equivalence of formal linear combinations in the free `k`-module on `Word n`. -/
private def CombEq (x y : FreeComb k n) : Prop :=
  ∀ φ : Word n → k, evalComb φ x = evalComb φ y

private lemma combEq_refl (x : FreeComb k n) : CombEq x x :=
  fun _ => rfl

private lemma combEq_trans {x y z : FreeComb k n} (hxy : CombEq x y) (hyz : CombEq y z) :
    CombEq x z :=
  fun φ => (hxy φ).trans (hyz φ)

private lemma evalComb_append (φ : Word n → k) (x y : FreeComb k n) :
    evalComb φ (x ++ y) = evalComb φ x + evalComb φ y := by
  induction x with
  | nil => simp [evalComb]
  | cons p xs ih =>
    rcases p with ⟨c, w⟩
    simp only [List.cons_append, evalComb, ih, add_assoc]

private lemma evalComb_scaleComb (φ : Word n → k) (c : k) (x : FreeComb k n) :
    evalComb φ (scaleComb c x) = c * evalComb φ x := by
  induction x with
  | nil => simp [scaleComb, evalComb]
  | cons p xs ih =>
    rcases p with ⟨a, w⟩
    change c * a * φ w + evalComb φ (scaleComb c xs) = c * (a * φ w + evalComb φ xs)
    rw [ih, mul_add, mul_assoc]

private lemma evalComb_consComb (φ : Word n → k) (i : Fin n) (x : FreeComb k n) :
    evalComb φ (consComb i x) = evalComb (fun w => φ (i :: w)) x := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨c, w⟩
    change c * φ (i :: w) + evalComb φ (consComb i xs) = c * φ (i :: w) + evalComb (fun w => φ (i :: w)) xs
    rw [ih]

private lemma combEq_append {x₁ x₂ y₁ y₂ : FreeComb k n}
    (hx : CombEq x₁ x₂) (hy : CombEq y₁ y₂) : CombEq (x₁ ++ y₁) (x₂ ++ y₂) := by
  intro φ
  rw [evalComb_append, evalComb_append, hx φ, hy φ]

private lemma combEq_consComb (i : Fin n) {x y : FreeComb k n} (h : CombEq x y) :
    CombEq (consComb i x) (consComb i y) := by
  intro φ
  rw [evalComb_consComb, evalComb_consComb, h]

private lemma combEq_pair_merge (a b : k) (w : Word n) :
    CombEq [(a, w), (b, w)] [(a + b, w)] := by
  intro φ
  simp only [evalComb, add_zero, add_mul]

private lemma combEq_zero_singleton (w : Word n) :
    CombEq [((0 : k), w)] [] := by
  intro φ
  simp only [evalComb, zero_mul, add_zero]

private lemma evalComb_eq_zero_of_forall {φ : Word n → k} {x : FreeComb k n}
    (h : ∀ p ∈ x, φ p.2 = 0) : evalComb φ x = 0 := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨c, w⟩
    have hw : φ w = 0 := h (c, w) (List.mem_cons_self ..)
    have hxs : evalComb φ xs = 0 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [evalComb, hw, mul_zero, hxs, add_zero]

private lemma evalComb_finComb {d : ℕ} (φ : Word n → k) (c : Fin d → k) (ws : Fin d → Word n) :
    evalComb φ (finComb c ws) = finSum (fun r => c r * φ (ws r)) := by
  unfold finComb finSum
  induction (List.finRange d) with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldr_cons, evalComb, ih]

end CombAlgebra

section Part1And2

variable {k : Type*} [CommRing k] {n : ℕ}

private lemma lowerWord_mem_length (A : Fin n → Fin n → k) (j : Fin n) :
    ∀ (w : Word n) (p : k × Word n), p ∈ lowerWord A j w → p.2.length + 1 = w.length
  | [], _, hp => by simp [lowerWord] at hp
  | [_], _, hp => by simp [lowerWord] at hp
  | [i, m], p, hp => by
    simp only [lowerWord, List.mem_append] at hp
    rcases hp with h1 | h2
    · split_ifs at h1 with hj
      · simp only [List.mem_singleton] at h1
        subst h1
        rfl
      · simp at h1
    · split_ifs at h2 with hj
      · simp only [List.mem_singleton] at h2
        subst h2
        rfl
      · simp at h2
  | i :: m :: a :: rest, p, hp => by
    simp only [lowerWord, List.mem_append] at hp
    rcases hp with h1 | h2
    · split_ifs at h1 with hj
      · simp only [List.mem_singleton] at h1
        subst h1
        rfl
      · simp at h1
    · simp only [consComb, List.mem_map] at h2
      rcases h2 with ⟨q, hq, rfl⟩
      have ih := lowerWord_mem_length A j (m :: a :: rest) q hq
      simp only [List.length_cons] at ih ⊢
      omega

private lemma shapWord_eq_zero_of_length_ne (A : Fin n → Fin n → k) :
    ∀ (u w : Word n), u.length ≠ w.length → shapWord A u w = 0
  | [], _, _ => rfl
  | [i], w, hlen => by
    cases w with
    | nil => rfl
    | cons j rest =>
      cases rest with
      | nil => simp at hlen
      | cons _ _ => rfl
  | i :: m :: u, w, hlen => by
    simp only [shapWord]
    apply evalComb_eq_zero_of_forall
    intro p hp
    have hplen := lowerWord_mem_length A i w p hp
    apply shapWord_eq_zero_of_length_ne A (m :: u) p.2
    simp only [List.length_cons] at hlen ⊢
    omega

private lemma shapComb_cons (A : Fin n → Fin n → k) (i m : Fin n) (u : Word n) :
    ∀ x : FreeComb k n, shapComb A (i :: m :: u) x = shapComb A (m :: u) (lower A i x)
  | [] => rfl
  | (c, w) :: xs => by
    change c * evalComb (shapWord A (m :: u)) (lowerWord A i w) + shapComb A (i :: m :: u) xs =
      shapComb A (m :: u) (scaleComb c (lowerWord A i w) ++ lower A i xs)
    rw [shapComb_cons A i m u xs]
    unfold shapComb
    rw [evalComb_append, evalComb_scaleComb]

private lemma inRadical_of_combEq {A : Fin n → Fin n → k} {x y : FreeComb k n}
    (hxy : CombEq x y) (hy : InRadical A y) : InRadical A x := by
  intro v
  unfold shapComb
  rw [hxy (shapWord A v)]
  exact hy v

private lemma inRadical_nil (A : Fin n → Fin n → k) : InRadical A ([] : FreeComb k n) :=
  fun _ => rfl

private lemma inRadical_scaleComb {A : Fin n → Fin n → k} (c : k) {x : FreeComb k n}
    (hx : InRadical A x) : InRadical A (scaleComb c x) := by
  intro v
  have h := hx v
  unfold shapComb at h ⊢
  rw [evalComb_scaleComb, h, mul_zero]

private lemma inRadical_iff_lower (A : Fin n → Fin n → k) (x : FreeComb k n)
    (hx : ∀ p ∈ x, 2 ≤ p.2.length) :
    InRadical A x ↔ ∀ j : Fin n, InRadical A (lower A j x) := by
  constructor
  · intro hrad j v
    cases v with
    | nil =>
      unfold shapComb
      exact evalComb_eq_zero_of_forall (fun _ _ => rfl)
    | cons m u =>
      rw [← shapComb_cons]
      exact hrad (j :: m :: u)
  · intro hlow v
    cases v with
    | nil =>
      unfold shapComb
      exact evalComb_eq_zero_of_forall (fun _ _ => rfl)
    | cons j rest =>
      cases rest with
      | nil =>
        unfold shapComb
        apply evalComb_eq_zero_of_forall
        intro p hp
        have h2 := hx p hp
        apply shapWord_eq_zero_of_length_ne
        simp only [List.length_singleton]
        omega
      | cons m u =>
        rw [shapComb_cons]
        exact hlow j (m :: u)

private lemma gram_linIndep {d : ℕ} (A : Fin n → Fin n → k) (ws : Fin d → Word n)
    (hgram : ∀ c : Fin d → k,
      (∀ s : Fin d, finSum (fun r => c r * shapWord A (ws s) (ws r)) = 0) →
      ∀ r : Fin d, c r = 0)
    (c : Fin d → k) (hrad : InRadical A (finComb c ws)) :
    ∀ r : Fin d, c r = 0 := by
  apply hgram c
  intro s
  rw [← evalComb_finComb]
  exact hrad (ws s)

end Part1And2

section Part3

variable {k : Type*} [CommRing k] {n : ℕ}

private lemma lowerWord_replicate_ne (A : Fin n → Fin n → k) (i j : Fin n) (hne : j ≠ i) :
    ∀ r : ℕ, lowerWord A j (List.replicate (r + 2) i) = []
  | 0 => by
    simp only [List.replicate, lowerWord, hne, ↓reduceIte, List.append_nil]
  | r + 1 => by
    have ih := lowerWord_replicate_ne A i j hne r
    change (if j = i then _ else []) ++ consComb i (lowerWord A j (List.replicate (r + 2) i)) = []
    rw [if_neg hne, ih]
    rfl

private lemma lowerWord_replicate_step (A : Fin n → Fin n → k) (j i : Fin n) (r : ℕ) :
    lowerWord A j (List.replicate (r + 3) i) =
      (if j = i then [(-rootPair A i (List.replicate (r + 2) i), List.replicate (r + 2) i)] else []) ++
      consComb i (lowerWord A j (List.replicate (r + 2) i)) := rfl

private lemma lowerWord_replicate_eq (A : Fin n → Fin n → k) (i : Fin n) :
    ∀ r : ℕ, ∃ c : k, CombEq (lowerWord A i (List.replicate (r + 2) i))
      (if r = 0 then [] else [(c, List.replicate (r + 1) i)])
  | 0 => by
    refine ⟨0, ?_⟩
    intro φ
    simp only [List.replicate, lowerWord, ↓reduceIte, List.cons_append, List.nil_append,
      evalComb, add_zero, ← add_mul, neg_add_cancel, zero_mul]
  | 1 => by
    refine ⟨-rootPair A i (List.replicate 2 i), ?_⟩
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [lowerWord_replicate_step A i i 0, if_pos rfl]
    have h0 : CombEq (lowerWord A i (List.replicate 2 i)) [] := by
      intro φ
      simp only [List.replicate, lowerWord, ↓reduceIte, List.cons_append, List.nil_append,
        evalComb, add_zero, ← add_mul, neg_add_cancel, zero_mul]
    have hcons : CombEq (consComb i (lowerWord A i (List.replicate 2 i))) [] := by
      intro φ
      rw [evalComb_consComb, h0]
      rfl
    intro φ
    rw [evalComb_append, hcons φ, evalComb, add_zero]
  | r + 2 => by
    obtain ⟨c, hc⟩ := lowerWord_replicate_eq A i (r + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hc
    refine ⟨-rootPair A i (List.replicate (r + 3) i) + c, ?_⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [lowerWord_replicate_step A i i (r + 1), if_pos rfl]
    have hcons : CombEq (consComb i (lowerWord A i (List.replicate (r + 3) i)))
        [(c, List.replicate (r + 3) i)] :=
      combEq_consComb i hc
    exact combEq_trans
      (combEq_append (combEq_refl _) hcons)
      (combEq_pair_merge _ _ _)

private lemma replicate_inRadical (A : Fin n → Fin n → k) (i : Fin n) :
    ∀ r : ℕ, InRadical A [(1, List.replicate (r + 2) i)]
  | r => by
    rw [inRadical_iff_lower]
    · intro j
      have hlow : CombEq (lower A j [(1, List.replicate (r + 2) i)])
          (lowerWord A j (List.replicate (r + 2) i)) := by
        intro φ
        simp only [lower, evalComb_append, evalComb_scaleComb, one_mul, evalComb, add_zero]
      apply inRadical_of_combEq hlow
      by_cases hji : j = i
      · subst hji
        obtain ⟨c, hc⟩ := lowerWord_replicate_eq A j r
        apply inRadical_of_combEq hc
        cases r with
        | zero => exact inRadical_nil A
        | succ r' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hsc : [(c, List.replicate (r' + 2) j)] =
              scaleComb c [(1, List.replicate (r' + 2) j)] := by
            simp [scaleComb]
          rw [hsc]
          exact inRadical_scaleComb c (replicate_inRadical A j r')
      · rw [lowerWord_replicate_ne A i j hji r]
        exact inRadical_nil A
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [List.length_replicate]
      omega

private lemma rootPair_serrePower (A : Fin n → Fin n → k) (i j : Fin n) (m : ℕ)
    (hii : A i i = 2) (hij : A i j = -(m : k)) :
    ∀ r : ℕ, rootPair A i (serrePower r i j) = 2 * (r : k) - (m : k)
  | 0 => by
    simp only [serrePower, List.replicate_zero, List.nil_append, rootPair, hij, add_zero,
      Nat.cast_zero, mul_zero, zero_sub]
  | r + 1 => by
    have ih := rootPair_serrePower A i j m hii hij r
    change A i i + rootPair A i (serrePower r i j) = 2 * ((r + 1 : ℕ) : k) - (m : k)
    rw [hii, ih, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      sub_eq_add_neg, sub_eq_add_neg, add_comm (2 : k), add_assoc, add_comm (-(m : k)) (2 : k),
      ← add_assoc]

private lemma lowerWord_serrePower_step (A : Fin n → Fin n → k) (q i j : Fin n) :
    ∀ r : ℕ, lowerWord A q (serrePower (r + 2) i j) =
      (if q = i then [(-rootPair A i (serrePower (r + 1) i j), serrePower (r + 1) i j)] else []) ++
      consComb i (lowerWord A q (serrePower (r + 1) i j))
  | 0 => rfl
  | _ + 1 => rfl

private lemma lowerWord_serrePower_i (A : Fin n → Fin n → k) (i j : Fin n) (m : ℕ)
    (hne : i ≠ j) (hii : A i i = 2) (hij : A i j = -(m : k)) :
    ∀ r : ℕ, CombEq (lowerWord A i (serrePower (r + 1) i j))
      [(((r + 1 : k) * ((m : k) - (r : k))), serrePower r i j)]
  | 0 => by
    have hne' : ¬ i = j := hne
    intro φ
    simp only [serrePower, List.replicate, List.cons_append, List.nil_append,
      lowerWord, ↓reduceIte, hne', List.append_nil, evalComb, hij, neg_neg,
      Nat.cast_zero, zero_add, sub_zero, one_mul]
  | r + 1 => by
    have ih := lowerWord_serrePower_i A i j m hne hii hij r
    have hcons : CombEq (consComb i (lowerWord A i (serrePower (r + 1) i j)))
        [(((r + 1 : k) * ((m : k) - (r : k))), serrePower (r + 1) i j)] :=
      combEq_consComb i ih
    rw [lowerWord_serrePower_step A i i j r, if_pos rfl]
    have hmerge := combEq_trans
      (combEq_append (combEq_refl [(-rootPair A i (serrePower (r + 1) i j), serrePower (r + 1) i j)]) hcons)
      (combEq_pair_merge _ _ _)
    have hcoeff : -rootPair A i (serrePower (r + 1) i j) +
        ((r + 1 : k) * ((m : k) - (r : k))) =
        (((r + 1 : ℕ) : k) + 1) * ((m : k) - ((r + 1 : ℕ) : k)) := by
      rw [rootPair_serrePower A i j m hii hij (r + 1)]
      simp only [Nat.cast_add, Nat.cast_one]
      have h2 : (2 : k) * ((r : k) + 1) = ((r : k) + 1) + ((r : k) + 1) := two_mul _
      rw [h2]
      simp only [sub_eq_add_neg, neg_add, neg_neg, mul_add, add_mul,
        mul_neg, one_mul, mul_one]
      ac_rfl
    rw [hcoeff] at hmerge
    exact hmerge

private lemma lowerWord_serrePower_j (A : Fin n → Fin n → k) (i j : Fin n)
    (hne : j ≠ i) :
    ∀ r : ℕ, CombEq (lowerWord A j (serrePower (r + 1) i j))
      [(A j i, List.replicate (r + 1) i)]
  | 0 => by
    intro φ
    simp only [serrePower, List.replicate, List.cons_append, List.nil_append,
      lowerWord, hne, ↓reduceIte, List.nil_append]
  | r + 1 => by
    have ih := lowerWord_serrePower_j A i j hne r
    rw [lowerWord_serrePower_step A j i j r, if_neg hne, List.nil_append]
    exact combEq_consComb i ih

private lemma lowerWord_serrePower_other (A : Fin n → Fin n → k) (i j q : Fin n)
    (hqi : q ≠ i) (hqj : q ≠ j) :
    ∀ r : ℕ, lowerWord A q (serrePower (r + 1) i j) = []
  | 0 => by
    simp only [serrePower, List.replicate, List.cons_append, List.nil_append,
      lowerWord, hqi, hqj, ↓reduceIte, List.append_nil]
  | r + 1 => by
    have ih := lowerWord_serrePower_other A i j q hqi hqj r
    rw [lowerWord_serrePower_step A q i j r, if_neg hqi, ih]
    rfl

private lemma serre_lowering_and_radical (A : Fin n → Fin n → k)
    (hsym : ∀ p q : Fin n, A p q = A q p)
    (i j : Fin n) (m : ℕ) (hne : i ≠ j) (hii : A i i = 2) (hij : A i j = -(m : k)) :
    (∀ (r : ℕ) (u : Word n),
      shapComb A u (lowerWord A i (serrePower (r + 1) i j)) =
        ((r + 1 : k) * ((m : k) - (r : k))) * shapWord A u (serrePower r i j)) ∧
    InRadical A [(1, serrePower (m + 1) i j)] := by
  constructor
  · intro r u
    unfold shapComb
    rw [lowerWord_serrePower_i A i j m hne hii hij r (shapWord A u)]
    simp only [evalComb, add_zero]
  · rw [inRadical_iff_lower]
    · intro q
      have hlow : CombEq (lower A q [(1, serrePower (m + 1) i j)])
          (lowerWord A q (serrePower (m + 1) i j)) := by
        intro φ
        simp only [lower, evalComb_append, evalComb_scaleComb, one_mul, evalComb, add_zero]
      apply inRadical_of_combEq hlow
      by_cases hqi : q = i
      · subst hqi
        have h0 := lowerWord_serrePower_i A q j m hne hii hij m
        rw [sub_self, mul_zero] at h0
        exact inRadical_of_combEq (combEq_trans h0 (combEq_zero_singleton _)) (inRadical_nil A)
      · by_cases hqj : q = j
        · subst hqj
          have hj := lowerWord_serrePower_j A i q (Ne.symm hne) m
          apply inRadical_of_combEq hj
          cases m with
          | zero =>
            have h0 : A q i = 0 := by
              rw [hsym q i, hij, Nat.cast_zero, neg_zero]
            rw [h0]
            exact inRadical_of_combEq (combEq_zero_singleton _) (inRadical_nil A)
          | succ m' =>
            have hsc : [(A q i, List.replicate (m' + 2) i)] =
                scaleComb (A q i) [(1, List.replicate (m' + 2) i)] := by
              simp [scaleComb]
            rw [hsc]
            exact inRadical_scaleComb (A q i) (replicate_inRadical A i m')
        · rw [lowerWord_serrePower_other A i j q hqi hqj m]
          exact inRadical_nil A
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [serrePower, List.length_append, List.length_replicate, List.length_singleton]
      omega

end Part3

section Part4

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => omega

private lemma cartan2_symm (a : ℤ) (p q : Fin 2) : cartan2 a p q = cartan2 a q p := by
  unfold cartan2
  by_cases h : p = q
  · rw [h]
  · have h' : q ≠ p := Ne.symm h
    rw [if_neg h, if_neg h']

private lemma h23_jacobi_inRadical :
    InRadical (cartan2 (-3)) [(1, [0, 1, 0, 1]), (-1, [1, 0, 0, 1])] := by
  intro v
  by_cases hlen : v.length = 4
  · match v with
    | [a, b, c, d] =>
      rcases fin2_cases a with rfl | rfl <;>
        rcases fin2_cases b with rfl | rfl <;>
        rcases fin2_cases c with rfl | rfl <;>
        rcases fin2_cases d with rfl | rfl <;>
        rfl
  · unfold shapComb
    apply evalComb_eq_zero_of_forall
    intro p hp
    apply shapWord_eq_zero_of_length_ne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact hlen

private lemma h23_basis_linIndep (c : Fin 2 → ℤ)
    (hrad : InRadical (cartan2 (-3))
      (finComb c (fun r => if r = 0 then [0, 0, 1, 0, 1] else [1, 0, 0, 0, 1]))) :
    c 0 = 0 ∧ c 1 = 0 := by
  have h := gram_linIndep (cartan2 (-3))
    (fun r : Fin 2 => if r = 0 then [0, 0, 1, 0, 1] else [1, 0, 0, 0, 1])
    ?_ c hrad
  · exact ⟨h 0, h 1⟩
  · intro d hd
    have h0 : 288 * d 0 + 144 * d 1 = 0 := by
      have e0 := hd 0
      change d 0 * 288 + (d 1 * 144 + 0) = 0 at e0
      omega
    have h1 : 144 * d 0 + 252 * d 1 = 0 := by
      have e1 := hd 1
      change d 0 * 144 + (d 1 * 252 + 0) = 0 at e1
      omega
    intro r
    rcases fin2_cases r with rfl | rfl <;> omega

end Part4

end OMA.P_mo_352072

/-- Complete proof of `OMA.S_mo_352072.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_352072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ n A
    exact ⟨OMA.P_mo_352072.shapWord_eq_zero_of_length_ne A,
      OMA.P_mo_352072.shapComb_cons A,
      OMA.P_mo_352072.inRadical_iff_lower A⟩
  · intro k _ n d A ws hgram c hrad
    exact OMA.P_mo_352072.gram_linIndep A ws hgram c hrad
  · intro k _ n A
    exact ⟨OMA.P_mo_352072.replicate_inRadical A,
      fun hsym i j m hne hii hij =>
        OMA.P_mo_352072.serre_lowering_and_radical A hsym i j m hne hii hij⟩
  · refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      OMA.P_mo_352072.h23_jacobi_inRadical, rfl, rfl, rfl, rfl,
      OMA.P_mo_352072.h23_basis_linIndep⟩
    · exact (OMA.P_mo_352072.serre_lowering_and_radical (OMA.S_mo_352072.cartan2 (-1))
        (OMA.P_mo_352072.cartan2_symm (-1)) (0 : Fin 2) (1 : Fin 2) 1 (by decide) rfl rfl).2
    · exact (OMA.P_mo_352072.serre_lowering_and_radical (OMA.S_mo_352072.cartan2 (-2))
        (OMA.P_mo_352072.cartan2_symm (-2)) (0 : Fin 2) (1 : Fin 2) 2 (by decide) rfl rfl).2
