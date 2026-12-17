import OMAStatements.S_mo_265240

namespace OMA.S_mo_265240

/-!
# Proof of mo-265240: Fundamental Class of Smooth Oriented Closed Orbifolds

Constructive, zero-`Classical.choice` proof structured into 5 sections matching `OMA.S_mo_265240.main`.
-/

/-! ## Section 1: Ring, Finite-Sum, and `d^2 = 0` Infrastructure -/

private lemma ring_sub_self {R : Type} [CommRing R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma ring_neg_sub {R : Type} [CommRing R] (a b : R) : -(a - b) = b - a := by
  have h : (a - b) + (b - a) = 0 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-a),
        neg_add_cancel, zero_add, add_neg_cancel]
  calc
    -(a - b) = -(a - b) + 0 := (add_zero _).symm
    _ = -(a - b) + ((a - b) + (b - a)) := by rw [h]
    _ = (-(a - b) + (a - b)) + (b - a) := (add_assoc _ _ _).symm
    _ = b - a := by rw [neg_add_cancel, zero_add]

private lemma ring_sub_add_sub {R : Type} [CommRing R] (a b c : R) :
    (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
      ← add_assoc (-b) b (-c), neg_add_cancel, zero_add]

private lemma ring_neg_mul {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  calc
    (-a) * b = -(a * b) + (a * b + (-a) * b) := by
      rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -(a * b) := by rw [h, add_zero]

private lemma ring_mul_neg {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, ring_neg_mul, mul_comm]

private lemma ring_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg_cancel, add_zero, add_neg_cancel]
  calc
    -(a + b) = -(a + b) + ((a + b) + (-a + -b)) := by rw [h, add_zero]
    _ = -a + -b := by rw [← add_assoc, neg_add_cancel, zero_add]

private lemma ring_neg_zero {R : Type} [CommRing R] : -(0 : R) = 0 := by
  calc
    -(0 : R) = -(0 : R) + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

private def sumR {R : Type} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

private lemma sumR_zero {R : Type} [CommRing R] (n : Nat) :
    sumR n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumR, ih]

private lemma sumR_congr {R : Type} [CommRing R] {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumR_add {R : Type} [CommRing R] (n : Nat) (f g : Nat → R) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR, ih]
    rw [add_assoc, ← add_assoc (sumR n g) (f n) (g n), add_comm (sumR n g) (f n),
        add_assoc (f n) (sumR n g) (g n), ← add_assoc]

private lemma sumR_neg {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    sumR n (fun i => -(f i)) = -(sumR n f) := by
  induction n with
  | zero => exact ring_neg_zero.symm
  | succ n ih => simp only [sumR, ih, ring_neg_add]

private lemma sumR_comm {R : Type} [CommRing R] (m n : Nat) (f : Nat → Nat → R) :
    sumR m (fun i => sumR n (fun j => f i j)) = sumR n (fun j => sumR m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumR, sumR_zero]
  | succ m ih =>
    simp only [sumR, ih, sumR_add]

private lemma sumR_delta {R : Type} [CommRing R] (n k : Nat) (hk : k < n) (c : R) :
    sumR n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumR]
    by_cases hkn : k = n
    · subst hkn
      have h0 : sumR k (fun i => if i = k then c else 0) = 0 := by
        rw [sumR_congr (g := fun _ => (0 : R)) (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne]), sumR_zero]
      rw [h0, zero_add, if_pos rfl]
    · have hk' : k < n := by omega
      have hne : n ≠ k := fun h => hkn h.symm
      rw [ih hk', if_neg hne, add_zero]

private lemma sumR_tri_cancel {R : Type} [CommRing R] :
    ∀ (m : Nat) (g : Nat → Nat → R),
      (∀ i j, j < i → i < m → g i j + g j (i - 1) = 0) →
      sumR m (fun i => sumR (m - 1) (fun j => g i j)) = 0 := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    cases m with
    | zero => intro _ _; simp [sumR]
    | succ k =>
      intro g hcancel
      have hsub : k + 1 + 1 - 1 = k + 1 := rfl
      rw [hsub]
      change sumR (k + 1) (fun i => sumR k (fun j => g i j) + g i k) +
          sumR (k + 1) (fun j => g (k + 1) j) = 0
      rw [sumR_add (k + 1) (fun i => sumR k (fun j => g i j)) (fun i => g i k)]
      have hih : sumR (k + 1) (fun i => sumR k (fun j => g i j)) = 0 :=
        ih g (fun i j hji hi => hcancel i j hji (by omega))
      rw [hih, zero_add, ← sumR_add]
      have hzero : sumR (k + 1) (fun j => g j k + g (k + 1) j) =
          sumR (k + 1) (fun _ => (0 : R)) := by
        refine sumR_congr (fun j hj => ?_)
        rw [add_comm]
        exact hcancel (k + 1) j hj (by omega)
      rw [hzero, sumR_zero]

private lemma chainEval_append {V R : Type} [DecidableEq V] [CommRing R]
    (P Q : SimpChain V R) (τ : List V) :
    chainEval (P ++ Q) τ = chainEval P τ + chainEval Q τ := by
  induction P with
  | nil => simp [chainEval]
  | cons p l ih =>
    rcases p with ⟨c, σ⟩
    simp only [List.cons_append, chainEval, ih, add_assoc]

private lemma chainEval_neg {V R : Type} [DecidableEq V] [CommRing R]
    (P : SimpChain V R) (τ : List V) :
    chainEval (chainNeg P) τ = -(chainEval P τ) := by
  induction P with
  | nil => exact ring_neg_zero.symm
  | cons p l ih =>
    rcases p with ⟨c, σ⟩
    change (if σ = τ then -c else 0) + chainEval (chainNeg l) τ =
        -((if σ = τ then c else 0) + chainEval l τ)
    rw [ih, ring_neg_add]
    by_cases h : σ = τ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, ring_neg_zero]

private lemma chainEval_scale {V R : Type} [DecidableEq V] [CommRing R]
    (r : R) (P : SimpChain V R) (τ : List V) :
    chainEval (chainScale r P) τ = r * chainEval P τ := by
  induction P with
  | nil => simp [chainScale, chainEval, mul_zero]
  | cons p l ih =>
    rcases p with ⟨c, σ⟩
    change (if σ = τ then r * c else 0) + chainEval (chainScale r l) τ =
        r * ((if σ = τ then c else 0) + chainEval l τ)
    rw [ih, mul_add]
    by_cases h : σ = τ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, mul_zero]

private lemma chainBdry_append {V R : Type} [CommRing R] (P Q : SimpChain V R) :
    chainBdry (P ++ Q) = chainBdry P ++ chainBdry Q := by
  induction P with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨c, σ⟩
    simp only [List.cons_append, chainBdry, ih, List.append_assoc]

private lemma removeAt_length {V : Type} (i : Nat) (σ : List V) (hi : i < σ.length) :
    (removeAt i σ).length = σ.length - 1 := by
  induction σ generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [removeAt]
    | succ i =>
      simp only [removeAt, List.length_cons] at hi ⊢
      have hi' : i < xs.length := by omega
      rw [ih i hi']
      omega

private lemma removeAt_removeAt {V : Type} (i j : Nat) (σ : List V) (hij : i ≤ j) :
    removeAt i (removeAt (j + 1) σ) = removeAt j (removeAt i σ) := by
  induction σ generalizing i j with
  | nil => cases i <;> cases j <;> simp [removeAt]
  | cons x xs ih =>
    cases i with
    | zero => simp [removeAt]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [removeAt]
        rw [ih i' j' (by omega)]

private lemma altSign_succ {R : Type} [CommRing R] (i : Nat) :
    altSign (R := R) (i + 1) = -(altSign (R := R) i) := by
  simp only [altSign]
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    have hnn : -(-(1 : R)) = 1 := by
      calc
        -(-(1 : R)) = -(-(1 : R)) + (-(1 : R) + 1) := by rw [neg_add_cancel, add_zero]
        _ = 1 := by rw [← add_assoc, neg_add_cancel, zero_add]
    exact hnn.symm

private lemma chainEval_simplexBdryAux {V R : Type} [DecidableEq V] [CommRing R]
    (c : R) (σ : List V) (k : Nat) (τ : List V) :
    chainEval (simplexBdryAux c σ k) τ =
      sumR k (fun i => if removeAt i σ = τ then c * altSign i else 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [simplexBdryAux, chainEval, sumR, ih, add_comm]

private lemma chainEval_chainBdry_simplexBdryAux {V R : Type} [DecidableEq V] [CommRing R]
    (c : R) (σ : List V) (h3 : 3 ≤ σ.length) (k : Nat) (hk : k ≤ σ.length) (τ : List V) :
    chainEval (chainBdry (simplexBdryAux c σ k)) τ =
      sumR k (fun i =>
        sumR (σ.length - 1) (fun j =>
          if removeAt j (removeAt i σ) = τ then c * altSign i * altSign j else 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [simplexBdryAux, chainBdry, chainEval_append, sumR]
    rw [ih (by omega), add_comm]
    congr 1
    have hlen : (removeAt k σ).length = σ.length - 1 := removeAt_length k σ (by omega)
    have hge2 : ¬ (removeAt k σ).length ≤ 1 := by omega
    simp only [simplexBdry]
    rw [if_neg hge2, hlen]
    exact chainEval_simplexBdryAux (c * altSign k) (removeAt k σ) (σ.length - 1) τ

private lemma simplexBdry_bdry_eq_zero {V R : Type} [DecidableEq V] [CommRing R]
    (c : R) (σ : List V) (τ : List V) :
    chainEval (chainBdry (simplexBdry c σ)) τ = 0 := by
  by_cases h1 : σ.length ≤ 1
  · simp [simplexBdry, h1, chainBdry, chainEval]
  · by_cases h2 : σ.length = 2
    · have hnot1 : ¬ σ.length ≤ 1 := by omega
      simp only [simplexBdry]
      rw [if_neg hnot1, h2]
      have hlen0 : (removeAt 0 σ).length = 1 := by
        have := removeAt_length 0 σ (by omega); omega
      have hlen1 : (removeAt 1 σ).length = 1 := by
        have := removeAt_length 1 σ (by omega); omega
      simp [simplexBdryAux, chainBdry, simplexBdry, hlen0, hlen1, chainEval]
    · have h3 : 3 ≤ σ.length := by omega
      have hnot1 : ¬ σ.length ≤ 1 := by omega
      simp only [simplexBdry, hnot1, ↓reduceIte]
      rw [chainEval_chainBdry_simplexBdryAux c σ h3 σ.length (Nat.le_refl _) τ]
      apply sumR_tri_cancel σ.length
      intro i j hji hi
      cases i with
      | zero => omega
      | succ i' =>
        have hij : j ≤ i' := by omega
        have hrem : removeAt j (removeAt (i' + 1) σ) = removeAt i' (removeAt j σ) :=
          removeAt_removeAt j i' σ hij
        have hsub : i' + 1 - 1 = i' := rfl
        rw [hsub, hrem]
        by_cases heq : removeAt i' (removeAt j σ) = τ
        · rw [if_pos heq, if_pos heq, altSign_succ i', ring_mul_neg, ring_neg_mul]
          rw [mul_assoc, mul_comm (altSign (R := R) i') (altSign (R := R) j), ← mul_assoc,
              neg_add_cancel]
        · rw [if_neg heq, if_neg heq, add_zero]

private lemma part1_proof :
    ∀ (V R : Type) [DecidableEq V] [CommRing R] (P : SimpChain V R),
      ChainEq (chainBdry (chainBdry P)) [] := by
  intro V R _ _ P τ
  induction P with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨c, σ⟩
    simp only [chainBdry, chainBdry_append, chainEval_append, ih]
    rw [simplexBdry_bdry_eq_zero c σ τ, zero_add]

/-! ## Section 2: Part 2 — Closed Oriented Pseudomanifold Fundamental Cycle -/

private lemma chainEval_eq_sumR {V R : Type} [DecidableEq V] [CommRing R]
    (l : SimpChain V R) (τ : List V) :
    chainEval l τ =
      sumR l.length (fun i =>
        if h : i < l.length then (if l[i].2 = τ then l[i].1 else 0) else 0) := by
  induction l with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨c, σ⟩
    simp only [chainEval, List.length_cons]
    have hshift : ∀ n (g : Nat → R), sumR (n + 1) g = g 0 + sumR n (fun i => g (i + 1)) := by
      intro n g
      induction n with
      | zero => simp [sumR]
      | succ n ihn =>
        change sumR (n + 1) g + g (n + 1) = g 0 + (sumR n (fun i => g (i + 1)) + g (n + 1))
        rw [ihn, add_assoc]
    rw [hshift xs.length]
    have h0 : (if h : 0 < xs.length + 1 then
        (if ((c, σ) :: xs)[0].2 = τ then ((c, σ) :: xs)[0].1 else 0) else 0) =
        (if σ = τ then c else 0) := by
      simp
    rw [h0, ih]
    congr 1
    refine sumR_congr (fun i hi => ?_)
    have hi' : i + 1 < xs.length + 1 := by omega
    simp [hi, hi']

private lemma sumR_involution_neg_zero {R : Type} [CommRing R] {N : Nat}
    (f : Fin N → R) (pair : Fin N → Fin N)
    (hinv : ∀ i, pair (pair i) = i) (hne : ∀ i, pair i ≠ i) (hneg : ∀ i, f (pair i) = -(f i)) :
    sumR N (fun i => if h : i < N then f ⟨i, h⟩ else 0) = 0 := by
  let g : Fin N → R := fun i => if i.val < (pair i).val then f i else 0
  have hsplit : ∀ i : Fin N, f i = g i + -(g (pair i)) := by
    intro i
    have hneq : i.val ≠ (pair i).val := fun h => hne i (Fin.ext h.symm)
    by_cases hlt : i.val < (pair i).val
    · have hnot : ¬ (pair i).val < (pair (pair i)).val := by rw [hinv i]; omega
      simp [g, hlt, hnot]
    · have hgt : (pair i).val < i.val := by omega
      have hlt2 : (pair i).val < (pair (pair i)).val := by rw [hinv i]; exact hgt
      simp only [g, hlt, ↓reduceIte, hlt2, zero_add, hneg i]
      calc
        f i = f i + (-(f i) + -(-(f i))) := by rw [add_neg_cancel, add_zero]
        _ = (f i + -(f i)) + -(-(f i)) := (add_assoc _ _ _).symm
        _ = -(-(f i)) := by rw [add_neg_cancel, zero_add]
  have h1 : sumR N (fun i => if h : i < N then f ⟨i, h⟩ else 0) =
      sumR N (fun i => if h : i < N then g ⟨i, h⟩ else 0) +
      -(sumR N (fun i => if h : i < N then g (pair ⟨i, h⟩) else 0)) := by
    rw [← sumR_neg, ← sumR_add]
    refine sumR_congr (fun i hi => ?_)
    simp only [hi, ↓reduceDIte]
    exact hsplit ⟨i, hi⟩
  have hperm : sumR N (fun i => if h : i < N then g (pair ⟨i, h⟩) else 0) =
      sumR N (fun j => if h : j < N then g ⟨j, h⟩ else 0) := by
    have hL : sumR N (fun i => if h : i < N then g (pair ⟨i, h⟩) else 0) =
        sumR N (fun i => sumR N (fun j =>
          if hi : i < N then
            if hj : j < N then
              if (pair ⟨i, hi⟩).val = j then g ⟨j, hj⟩ else 0
            else 0
          else 0)) := by
      refine sumR_congr (fun i hi => ?_)
      simp only [hi, ↓reduceDIte]
      have hcongr : sumR N (fun j => if hj : j < N then
            if (pair ⟨i, hi⟩).val = j then g ⟨j, hj⟩ else 0 else 0) =
          sumR N (fun j => if j = (pair ⟨i, hi⟩).val then g (pair ⟨i, hi⟩) else 0) := by
        refine sumR_congr (fun j hj => ?_)
        simp only [hj, ↓reduceDIte]
        by_cases heq : j = (pair ⟨i, hi⟩).val
        · have heq' : (pair ⟨i, hi⟩).val = j := heq.symm
          rw [if_pos heq', if_pos heq]
          congr 1
          exact Fin.ext heq
        · have heq' : (pair ⟨i, hi⟩).val ≠ j := fun h => heq h.symm
          rw [if_neg heq', if_neg heq]
      rw [hcongr, sumR_delta N (pair ⟨i, hi⟩).val (pair ⟨i, hi⟩).isLt]
    rw [hL, sumR_comm]
    refine sumR_congr (fun j hj => ?_)
    simp only [hj, ↓reduceDIte]
    have hcongr : sumR N (fun i => if hi : i < N then
          if (pair ⟨i, hi⟩).val = j then g ⟨j, hj⟩ else 0 else 0) =
        sumR N (fun i => if i = (pair ⟨j, hj⟩).val then g ⟨j, hj⟩ else 0) := by
      refine sumR_congr (fun i hi => ?_)
      simp only [hi, ↓reduceDIte]
      by_cases heq : i = (pair ⟨j, hj⟩).val
      · have hfin : (⟨i, hi⟩ : Fin N) = pair ⟨j, hj⟩ := Fin.ext heq
        have hval : (pair ⟨i, hi⟩).val = j := by rw [hfin, hinv]
        rw [if_pos hval, if_pos heq]
      · have hne' : (pair ⟨i, hi⟩).val ≠ j := by
          intro hval
          have hfin : pair ⟨i, hi⟩ = ⟨j, hj⟩ := Fin.ext hval
          have hfin2 := congrArg pair hfin
          rw [hinv] at hfin2
          exact heq (congrArg Fin.val hfin2)
        rw [if_neg hne', if_neg heq]
    rw [hcongr, sumR_delta N (pair ⟨j, hj⟩).val (pair ⟨j, hj⟩).isLt]
  rw [h1, hperm, add_neg_cancel]

private lemma part2_proof :
    ∀ (V R : Type) [DecidableEq V] [CommRing R] (K : List (List V)),
      (∃ pair : Fin (chainBdry (fundChain (R := R) K)).length →
                Fin (chainBdry (fundChain (R := R) K)).length,
         (∀ i, pair (pair i) = i) ∧
         (∀ i, pair i ≠ i) ∧
         (∀ i, (chainBdry (fundChain (R := R) K))[pair i].2 =
               (chainBdry (fundChain (R := R) K))[i].2) ∧
         (∀ i, (chainBdry (fundChain (R := R) K))[pair i].1 =
               -((chainBdry (fundChain (R := R) K))[i].1))) →
      ChainEq (chainBdry (fundChain (R := R) K)) [] := by
  intro V R _ _ K ⟨pair, hinv, hne, hface, horient⟩ τ
  rw [chainEval_eq_sumR]
  let l := chainBdry (fundChain (R := R) K)
  let f : Fin l.length → R := fun i => if l[i].2 = τ then l[i].1 else 0
  have hfneg : ∀ i : Fin l.length, f (pair i) = -(f i) := by
    intro i
    dsimp only [f]
    have hf : l[pair i].2 = l[i].2 := hface i
    have ho : l[pair i].1 = -(l[i].1) := horient i
    rw [hf, ho]
    by_cases h : l[i].2 = τ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, ring_neg_zero]
  exact sumR_involution_neg_zero f pair hinv hne hfneg

/-! ## Section 3: Part 3 — Explicit Stellar Subdivision Cobordism `P - Q = d C` -/

private lemma chainEval_simplexBdryAux_cons {V R : Type} [DecidableEq V] [CommRing R]
    (w : V) (c : R) (σ : List V) (k : Nat) (τ : List V) :
    chainEval (simplexBdryAux c (w :: σ) (k + 1)) τ =
      (if σ = τ then c else 0) + -(chainEval (stellarSubdivAux w c σ k) τ) := by
  induction k with
  | zero =>
    simp [simplexBdryAux, stellarSubdivAux, removeAt, altSign, chainEval, mul_one]
  | succ k ih =>
    change (if removeAt (k + 1) (w :: σ) = τ then c * altSign (k + 1) else 0) +
        chainEval (simplexBdryAux c (w :: σ) (k + 1)) τ =
      (if σ = τ then c else 0) +
        -((if w :: removeAt k σ = τ then c * altSign k else 0) +
          chainEval (stellarSubdivAux w c σ k) τ)
    rw [ih, removeAt, altSign_succ k, ring_mul_neg, ring_neg_add]
    have hneg_if : (if w :: removeAt k σ = τ then -(c * altSign k) else 0) =
        -(if w :: removeAt k σ = τ then c * altSign k else 0) := by
      by_cases h : w :: removeAt k σ = τ
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, ring_neg_zero]
    rw [hneg_if]
    rw [← add_assoc, add_comm (-(if w :: removeAt k σ = τ then c * altSign k else 0)), add_assoc]

private lemma part3_proof :
    ∀ (V R : Type) [DecidableEq V] [CommRing R] (L : List (V × R × List V)),
      (∀ t ∈ L, 1 ≤ t.2.2.length) →
      ChainEq (chainSub (L.map (fun t => t.2)) (chainStellarSubdiv L))
              (chainBdry (chainStellarCone L)) := by
  intro V R _ _ L hlen τ
  induction L with
  | nil => simp [chainSub, chainStellarSubdiv, chainStellarCone, chainNeg, chainBdry, chainEval]
  | cons t L ih =>
    rcases t with ⟨w, c, σ⟩
    have hσ : 1 ≤ σ.length := hlen (w, c, σ) (by simp)
    have hL : ∀ u ∈ L, 1 ≤ u.2.2.length := fun u hu => hlen u (List.mem_cons_of_mem _ hu)
    have hih := ih hL
    simp only [chainSub, List.map_cons, chainStellarSubdiv, chainStellarCone, chainBdry,
      chainEval_append, chainEval_neg, chainEval] at hih ⊢
    have hge2 : ¬ (w :: σ).length ≤ 1 := by simp only [List.length_cons]; omega
    have hcone : chainEval (simplexBdry c (w :: σ)) τ =
        (if σ = τ then c else 0) + -(chainEval (stellarSubdiv w c σ) τ) := by
      simp only [simplexBdry, stellarSubdiv]
      rw [if_neg hge2, List.length_cons]
      exact chainEval_simplexBdryAux_cons w c σ σ.length τ
    rw [hcone, ← hih, ring_neg_add]
    rw [add_assoc, ← add_assoc (chainEval (List.map (fun t => t.2) L) τ)
          (-(chainEval (stellarSubdiv w c σ) τ)),
        add_comm (chainEval (List.map (fun t => t.2) L) τ)
          (-(chainEval (stellarSubdiv w c σ) τ)),
        add_assoc (-(chainEval (stellarSubdiv w c σ) τ)), ← add_assoc]

/-! ## Section 4: Part 4 — Homological Canonicality & Chain Homotopy Invariance -/

private lemma part4_equiv :
    ∀ (A : ChainComplex) (n : Nat),
      (∀ P : A.C n, Homologous A n P P) ∧
      (∀ P Q : A.C n, Homologous A n P Q → Homologous A n Q P) ∧
      (∀ P Q S : A.C n, Homologous A n P Q → Homologous A n Q S → Homologous A n P S) := by
  intro A n
  let _ : CommRing (A.C n) := A.instC n
  let _ : CommRing (A.C (n + 1)) := A.instC (n + 1)
  refine ⟨?_, ?_, ?_⟩
  · intro P
    refine ⟨0, ?_⟩
    rw [A.d_zero n, ring_sub_self]
  · intro P Q ⟨C, hC⟩
    refine ⟨-C, ?_⟩
    rw [A.d_neg n C, ← hC, ring_neg_sub]
  · intro P Q S ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂, ?_⟩
    rw [A.d_add n C₁ C₂, ← hC₁, ← hC₂, ring_sub_add_sub]

private lemma part4_homotopy :
    ∀ (A B : ChainComplex) (f g : ∀ k : Nat, A.C k → B.C k)
      (h : ∀ k : Nat, A.C k → B.C (k + 1)) (n : Nat) (z : A.C (n + 1)),
      (let _ := A.instC n; A.d n z = 0) →
      (let _ := B.instC (n + 1);
       f (n + 1) z - g (n + 1) z = B.d (n + 1) (h (n + 1) z) + h n (A.d n z)) →
      (let _ := B.instC (n + 1); let _ := A.instC n; h n 0 = 0) →
      Homologous B (n + 1) (f (n + 1) z) (g (n + 1) z) := by
  intro A B f g h n z hz hhom h0
  let _ : CommRing (A.C n) := A.instC n
  let _ : CommRing (B.C (n + 1)) := B.instC (n + 1)
  refine ⟨h (n + 1) z, ?_⟩
  rw [hhom, hz, h0, add_zero]

/-! ## Section 5: Part 5 — Rational Orbifold Fundamental Class & Isotropy Weighting -/

private lemma chainEval_simplexBdryAux_scale {V R : Type} [DecidableEq V] [CommRing R]
    (r c : R) (σ : List V) (k : Nat) (τ : List V) :
    chainEval (simplexBdryAux (r * c) σ k) τ = r * chainEval (simplexBdryAux c σ k) τ := by
  induction k with
  | zero => simp [simplexBdryAux, chainEval, mul_zero]
  | succ k ih =>
    simp only [simplexBdryAux, chainEval, ih, mul_add]
    by_cases h : removeAt k σ = τ
    · simp [h, mul_assoc]
    · simp [h, mul_zero]

private lemma chainEval_chainBdry_scale {V R : Type} [DecidableEq V] [CommRing R]
    (r : R) (P : SimpChain V R) (τ : List V) :
    chainEval (chainBdry (chainScale r P)) τ = r * chainEval (chainBdry P) τ := by
  induction P with
  | nil => simp [chainScale, chainBdry, chainEval, mul_zero]
  | cons p l ih =>
    rcases p with ⟨c, σ⟩
    change chainEval (simplexBdry (r * c) σ ++ chainBdry (chainScale r l)) τ =
        r * chainEval (simplexBdry c σ ++ chainBdry l) τ
    rw [chainEval_append, chainEval_append, ih, mul_add]
    congr 1
    by_cases h : σ.length ≤ 1
    · simp [simplexBdry, h, chainEval, mul_zero]
    · simp only [simplexBdry, h, ↓reduceIte]
      exact chainEval_simplexBdryAux_scale r c σ σ.length τ

private lemma part5_scale :
    ∀ (V R : Type) [DecidableEq V] [CommRing R] (m_inv : R) (P Q C : SimpChain V R),
      ChainEq (chainBdry P) [] →
      ChainEq (chainSub P Q) (chainBdry C) →
      ChainEq (chainBdry (chainScale m_inv P)) [] ∧
      ChainEq (chainSub (chainScale m_inv P) (chainScale m_inv Q))
              (chainBdry (chainScale m_inv C)) := by
  intro V R _ _ m_inv P Q C hcyc hcob
  constructor
  · intro τ
    rw [chainEval_chainBdry_scale, hcyc τ]
    simp [chainEval, mul_zero]
  · intro τ
    simp only [chainSub, chainEval_append, chainEval_neg, chainEval_scale,
      chainEval_chainBdry_scale]
    have hc := hcob τ
    simp only [chainSub, chainEval_append, chainEval_neg] at hc
    rw [← hc, mul_add, ring_mul_neg]

private lemma part5_non_integral :
    ∀ m : Int, 2 ≤ m → ∀ k : Int, m * k ≠ 1 := by
  intro m hm k heq
  by_cases hk : 1 ≤ k
  · have hge : 2 * k ≤ m * k := Int.mul_le_mul_of_nonneg_right hm (by omega)
    omega
  · have hle : m * k ≤ 0 := by
      have h1 : m * k ≤ m * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_zero] at h1
      exact h1
    omega

private theorem main_proof : type_of% @OMA.S_mo_265240.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_equiv, part4_homotopy,
   part5_scale, part5_non_integral⟩

end OMA.S_mo_265240

theorem OMA.solution : type_of% @OMA.S_mo_265240.main :=
  OMA.S_mo_265240.main_proof
