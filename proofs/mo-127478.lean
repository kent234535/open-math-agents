import OMAStatements.S_mo_127478

namespace OMA.P_mo_127478

open OMA.S_mo_127478

/-!
# Proof of MO 127478 (Flag Varieties via Quiver Varieties)

Purely constructive proof (`[propext, Quot.sound]`, zero custom structures) of all
four parts of `OMA.S_mo_127478.main`.
-/

section FinSumAndMatrixHelpers

private lemma finSum_congr {M : Type*} [Zero M] [Add M] {m : ℕ} {f g : Fin m → M}
    (h : ∀ i : Fin m, f i = g i) : finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private lemma finSum_zero_int (m : ℕ) : finSum m (fun _ => (0 : ℤ)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, Int.add_zero]

private lemma finSum_add_int (m : ℕ) (f g : Fin m → ℤ) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_single_int (m : ℕ) (k : ℕ) (c : ℤ) :
    finSum m (fun j => if j.val = k then c else 0) = if k < m then c else 0 := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    rcases Decidable.em (k < m) with hkm | hkm
    · have hne : m ≠ k := by omega
      have hlt : k < m + 1 := by omega
      simp [hkm, hne, hlt]
    · rcases Decidable.em (m = k) with heq | heq
      · simp [heq]
      · have hlt : ¬ (k < m + 1) := by omega
        simp [hkm, heq, hlt]

private lemma finSum_zero_ring {K : Type*} [CommRing K] (m : ℕ) :
    finSum m (fun _ => (0 : K)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih, add_zero]

private lemma finSum_add_ring {K : Type*} [CommRing K] (m : ℕ) (f g : Fin m → K) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => simp only [finSum, add_zero]
  | succ m ih =>
    simp only [finSum, ih]
    let a := finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := finSum m (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := f ⟨m, Nat.lt_succ_self m⟩
    let d := g ⟨m, Nat.lt_succ_self m⟩
    change a + b + (c + d) = a + c + (b + d)
    rw [add_assoc a b (c + d), ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

private lemma finSum_mul_left {K : Type*} [CommRing K] (m : ℕ) (a : K) (f : Fin m → K) :
    a * finSum m f = finSum m (fun i => a * f i) := by
  induction m with
  | zero => simp only [finSum, mul_zero]
  | succ m ih => simp only [finSum, mul_add, ih]

private lemma finSum_mul_right {K : Type*} [CommRing K] (m : ℕ) (f : Fin m → K) (a : K) :
    finSum m f * a = finSum m (fun i => f i * a) := by
  induction m with
  | zero => simp only [finSum, zero_mul]
  | succ m ih => simp only [finSum, add_mul, ih]

private lemma finSum_swap_ring {K : Type*} [CommRing K] (m p : ℕ) (f : Fin m → Fin p → K) :
    finSum m (fun i => finSum p (fun j => f i j)) =
    finSum p (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero_ring p).symm
  | succ m ih =>
    simp only [finSum, ih]
    exact (finSum_add_ring p _ _).symm

private lemma finSum_single_ring {K : Type*} [CommRing K] (m : ℕ) (k : ℕ) (c : K) :
    finSum m (fun j => if j.val = k then c else 0) = if k < m then c else 0 := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum, ih]
    rcases Decidable.em (k < m) with hkm | hkm
    · have hne : m ≠ k := by omega
      have hlt : k < m + 1 := by omega
      simp [hkm, hne, hlt]
    · rcases Decidable.em (m = k) with heq | heq
      · simp [heq]
      · have hlt : ¬ (k < m + 1) := by omega
        simp [hkm, heq, hlt]

private lemma matMul_assoc {K : Type*} [CommRing K] {m p q r : ℕ}
    (A : Fin m → Fin p → K) (B : Fin p → Fin q → K) (C : Fin q → Fin r → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l
  simp only [matMul]
  calc finSum q (fun k => finSum p (fun j => A i j * B j k) * C k l)
      = finSum q (fun k => finSum p (fun j => (A i j * B j k) * C k l)) :=
        finSum_congr (fun k => finSum_mul_right p _ _)
    _ = finSum p (fun j => finSum q (fun k => (A i j * B j k) * C k l)) :=
        finSum_swap_ring q p _
    _ = finSum p (fun j => finSum q (fun k => A i j * (B j k * C k l))) :=
        finSum_congr (fun j => finSum_congr (fun k => mul_assoc _ _ _))
    _ = finSum p (fun j => A i j * finSum q (fun k => B j k * C k l)) :=
        finSum_congr (fun j => (finSum_mul_left q _ _).symm)

private lemma matMul_matVec {K : Type*} [CommRing K] {m p q : ℕ}
    (A : Fin m → Fin p → K) (B : Fin p → Fin q → K) (x : Fin q → K) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  simp only [matVec, matMul]
  calc finSum q (fun k => finSum p (fun j => A i j * B j k) * x k)
      = finSum q (fun k => finSum p (fun j => (A i j * B j k) * x k)) :=
        finSum_congr (fun k => finSum_mul_right p _ _)
    _ = finSum p (fun j => finSum q (fun k => (A i j * B j k) * x k)) :=
        finSum_swap_ring q p _
    _ = finSum p (fun j => finSum q (fun k => A i j * (B j k * x k))) :=
        finSum_congr (fun j => finSum_congr (fun k => mul_assoc _ _ _))
    _ = finSum p (fun j => A i j * finSum q (fun k => B j k * x k)) :=
        finSum_congr (fun j => (finSum_mul_left q _ _).symm)

private lemma matMul_one_right {K : Type*} [CommRing K] {m p : ℕ} (A : Fin m → Fin p → K) :
    matMul A (matOne p) = A := by
  funext i k
  simp only [matMul, matOne]
  have h : (fun j : Fin p => A i j * (if j.val = k.val then 1 else 0)) =
      (fun j : Fin p => if j.val = k.val then A i k else 0) := by
    funext j
    rcases Decidable.em (j.val = k.val) with hj | hj
    · have hjk : j = k := Fin.ext hj
      subst hjk; simp
    · simp [hj]
  rw [h, finSum_single_ring p k.val (A i k)]
  simp [k.isLt]

private lemma matMul_zero_left {K : Type*} [CommRing K] {m p q : ℕ} (B : Fin p → Fin q → K) :
    matMul (fun (_ : Fin m) (_ : Fin p) => (0 : K)) B = (fun _ _ => 0) := by
  funext i k
  simp only [matMul, zero_mul]
  exact finSum_zero_ring p

private lemma matMul_zero_right {K : Type*} [CommRing K] {m p q : ℕ} (A : Fin m → Fin p → K) :
    matMul A (fun (_ : Fin p) (_ : Fin q) => (0 : K)) = (fun _ _ => 0) := by
  funext i k
  simp only [matMul, mul_zero]
  exact finSum_zero_ring p

private lemma matVec_zero {K : Type*} [CommRing K] {m p : ℕ} (x : Fin p → K) :
    matVec (fun (_ : Fin m) (_ : Fin p) => (0 : K)) x = (fun _ => 0) := by
  funext i
  simp only [matVec, zero_mul]
  exact finSum_zero_ring p

end FinSumAndMatrixHelpers

section Part1_TypeA

private lemma part1a_typeA (n : ℕ) (hn : 2 ≤ n) :
    (∀ i : Fin (n - 1),
      finSum (n - 1) (fun j => cartanA (n - 1) i j * dimVecA n j) = frameVecA n i) ∧
    nakajimaDim (cartanA (n - 1)) (dimVecA n) (frameVecA n) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hzero : ∀ i : Fin (n - 1),
      finSum (n - 1) (fun j => cartanA (n - 1) i j * dimVecA n j) = frameVecA n i := by
    intro i
    have hsplit : (fun j : Fin (n - 1) => cartanA (n - 1) i j * dimVecA n j) =
        fun j =>
          ((if j.val = i.val then 2 * ((i.val : ℤ) + 1) else 0) +
           (if j.val = i.val - 1 ∧ 0 < i.val then -((i.val : ℤ)) else 0)) +
          (if j.val = i.val + 1 then -((i.val : ℤ) + 2) else 0) := by
      funext j
      simp only [cartanA, dimVecA]
      rcases Decidable.em (i.val = j.val) with h1 | h1
      · have hji : j.val = i.val := h1.symm
        have h2 : ¬ (j.val = i.val - 1 ∧ 0 < i.val) := by omega
        have h3 : ¬ (j.val = i.val + 1) := by omega
        rw [if_pos h1, if_pos hji, if_neg h2, if_neg h3]
        omega
      · rcases Decidable.em (j.val + 1 = i.val) with h2 | h2
        · have h2' : j.val = i.val - 1 ∧ 0 < i.val := by omega
          have h3 : ¬ (j.val = i.val + 1) := by omega
          have hji : j.val ≠ i.val := by omega
          rw [if_neg h1, if_pos (Or.inr h2), if_neg hji, if_pos h2', if_neg h3]
          omega
        · rcases Decidable.em (i.val + 1 = j.val) with h3 | h3
          · have h2' : ¬ (j.val = i.val - 1 ∧ 0 < i.val) := by omega
            have h3' : j.val = i.val + 1 := by omega
            have hji : j.val ≠ i.val := by omega
            rw [if_neg h1, if_pos (Or.inl h3), if_neg hji, if_neg h2', if_pos h3']
            omega
          · have h2' : ¬ (j.val = i.val - 1 ∧ 0 < i.val) := by omega
            have h3' : ¬ (j.val = i.val + 1) := by omega
            have hji : j.val ≠ i.val := by omega
            have h23 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
            rw [if_neg h1, if_neg h23, if_neg hji, if_neg h2', if_neg h3']
            omega
    rw [hsplit, finSum_add_int, finSum_add_int]
    rw [finSum_single_int (n - 1) i.val (2 * ((i.val : ℤ) + 1))]
    rw [finSum_single_int (n - 1) (i.val + 1) (-((i.val : ℤ) + 2))]
    have hmid : finSum (n - 1) (fun j => if j.val = i.val - 1 ∧ 0 < i.val then -(i.val : ℤ) else 0) =
        if 0 < i.val then -(i.val : ℤ) else 0 := by
      rcases Decidable.em (0 < i.val) with hi0 | hi0
      · have hcongr : (fun j : Fin (n - 1) =>
            if j.val = i.val - 1 ∧ 0 < i.val then -(i.val : ℤ) else 0) =
            (fun j : Fin (n - 1) => if j.val = i.val - 1 then -(i.val : ℤ) else 0) := by
          funext j; simp [hi0]
        rw [hcongr, finSum_single_int (n - 1) (i.val - 1) (-(i.val : ℤ))]
        have hlt : i.val - 1 < n - 1 := by omega
        simp [hi0, hlt]
      · have hcongr : (fun j : Fin (n - 1) =>
            if j.val = i.val - 1 ∧ 0 < i.val then -(i.val : ℤ) else 0) =
            (fun _ => (0 : ℤ)) := by
          funext j; simp [hi0]
        rw [hcongr, finSum_zero_int]
        simp [hi0]
    rw [hmid]
    have hi_lt : i.val < n - 1 := i.isLt
    simp only [hi_lt, ↓reduceIte, frameVecA]
    rcases Decidable.em (i.val + 2 = n) with hlast | hlast
    · have hnotlt : ¬ (i.val + 1 < n - 1) := by omega
      rcases Decidable.em (0 < i.val) with hi0 | hi0 <;> simp [hlast, hnotlt, hi0] <;> omega
    · have hlt : i.val + 1 < n - 1 := by omega
      rcases Decidable.em (0 < i.val) with hi0 | hi0 <;> simp [hlast, hlt, hi0] <;> omega
  refine ⟨hzero, ?_⟩
  unfold nakajimaDim
  have hcongr : (fun i : Fin (n - 1) =>
      dimVecA n i * (2 * frameVecA n i - finSum (n - 1) (fun j => cartanA (n - 1) i j * dimVecA n j))) =
      (fun i : Fin (n - 1) => if i.val = n - 2 then ((n : ℤ) - 1) * (n : ℤ) else 0) := by
    funext i
    rw [hzero i]
    simp only [dimVecA, frameVecA]
    rcases Decidable.em (i.val + 2 = n) with hlast | hlast
    · have heq : i.val = n - 2 := by omega
      rw [if_pos hlast, if_pos heq]
      have h1 : (i.val : ℤ) + 1 = (n : ℤ) - 1 := by omega
      have h2 : 2 * (n : ℤ) - (n : ℤ) = (n : ℤ) := by omega
      rw [h1, h2]
    · have hne : i.val ≠ n - 2 := by omega
      simp [hlast, hne]
  rw [hcongr, finSum_single_int (n - 1) (n - 2) (((n : ℤ) - 1) * (n : ℤ))]
  have hlt : n - 2 < n - 1 := by omega
  simp only [hlt, ↓reduceIte]
  exact Int.mul_comm _ _

private lemma part1b_nakajimaA2 (K : Type) [CommRing K]
    (B1 : Fin 2 → Fin 1 → K) (B1s : Fin 1 → Fin 2 → K)
    (j : Fin 3 → Fin 2 → K) (i : Fin 2 → Fin 3 → K)
    (hrep : isNakajimaA2Rep B1 B1s j i) :
    let X := springerEndo j i
    (∀ u : Fin 1 → K, matVec X (matVec (matMul j B1) u) = (fun _ => 0)) ∧
    (∀ v : Fin 2 → K, matVec X (matVec j v) = matVec (matMul j B1) (matVec B1s v)) ∧
    (∀ w : Fin 3 → K, matVec X w = matVec j (matVec i w)) ∧
    matMul X (matMul X X) = (fun _ _ => 0) ∧
    (∀ (g1 g1Inv : Fin 1 → Fin 1 → K) (g2 g2Inv : Fin 2 → Fin 2 → K),
      isMatInv g1 g1Inv → isMatInv g2 g2Inv →
      let B1' := matMul (matMul g2 B1) g1Inv
      let B1s' := matMul (matMul g1 B1s) g2Inv
      let j' := matMul j g2Inv
      let i' := matMul g2 i
      isNakajimaA2Rep B1' B1s' j' i' ∧ springerEndo j' i' = X) := by
  obtain ⟨hmu1, hmu2⟩ := hrep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [springerEndo]
    rw [← matMul_matVec, matMul_assoc j i (matMul j B1), ← matMul_assoc i j B1,
      hmu2, matMul_assoc B1 B1s B1, hmu1, matMul_zero_right, matMul_zero_right, matVec_zero]
  · intro v
    simp only [springerEndo]
    rw [← matMul_matVec, matMul_assoc j i j, hmu2, ← matMul_assoc j B1 B1s, matMul_matVec]
  · intro w
    simp only [springerEndo]
    exact matMul_matVec j i w
  · simp only [springerEndo]
    calc matMul (matMul j i) (matMul (matMul j i) (matMul j i))
        = matMul j (matMul i (matMul (matMul j i) (matMul j i))) := matMul_assoc j i _
      _ = matMul j (matMul (matMul (matMul i j) (matMul i j)) i) := by
          rw [← matMul_assoc i (matMul j i) (matMul j i),
            ← matMul_assoc i j i, matMul_assoc (matMul i j) i (matMul j i),
            ← matMul_assoc i j i, ← matMul_assoc (matMul i j) (matMul i j) i]
      _ = matMul j (matMul (matMul (matMul B1 B1s) (matMul B1 B1s)) i) := by rw [hmu2]
      _ = matMul j (matMul (matMul B1 (matMul (matMul B1s B1) B1s)) i) := by
          rw [matMul_assoc B1 B1s (matMul B1 B1s), ← matMul_assoc B1s B1 B1s]
      _ = (fun _ _ => 0) := by
          rw [hmu1, matMul_zero_left, matMul_zero_right, matMul_zero_left, matMul_zero_right]
  · intro g1 g1Inv g2 g2Inv hg1 hg2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc matMul (matMul (matMul g1 B1s) g2Inv) (matMul (matMul g2 B1) g1Inv)
          = matMul (matMul g1 B1s) (matMul g2Inv (matMul (matMul g2 B1) g1Inv)) :=
            matMul_assoc _ _ _
        _ = matMul (matMul g1 B1s) (matMul (matMul (matMul g2Inv g2) B1) g1Inv) := by
            rw [← matMul_assoc g2Inv (matMul g2 B1) g1Inv, ← matMul_assoc g2Inv g2 B1]
        _ = matMul (matMul g1 B1s) (matMul B1 g1Inv) := by
            rw [hg2.2]
            have h1 : matMul (matOne 2) B1 = B1 := by
              funext r c
              simp only [matMul, matOne, finSum]
              match r with
              | ⟨0, _⟩ | ⟨1, _⟩ => simp
            rw [h1]
        _ = matMul (matMul g1 (matMul B1s B1)) g1Inv := by
            rw [← matMul_assoc (matMul g1 B1s) B1 g1Inv, matMul_assoc g1 B1s B1]
        _ = (fun _ _ => 0) := by
            rw [hmu1, matMul_zero_right, matMul_zero_left]
    · calc matMul (matMul g2 i) (matMul j g2Inv)
          = matMul (matMul g2 (matMul i j)) g2Inv := by
            rw [← matMul_assoc (matMul g2 i) j g2Inv, matMul_assoc g2 i j]
        _ = matMul (matMul g2 (matMul B1 B1s)) g2Inv := by rw [hmu2]
        _ = matMul (matMul (matMul g2 B1) B1s) g2Inv := by rw [← matMul_assoc g2 B1 B1s]
        _ = matMul (matMul (matMul g2 B1) (matMul (matOne 1) B1s)) g2Inv := by
            have h1 : matMul (matOne 1) B1s = B1s := by
              funext r c
              simp only [matMul, matOne, finSum]
              match r with
              | ⟨0, _⟩ => simp
            rw [h1]
        _ = matMul (matMul (matMul g2 B1) (matMul (matMul g1Inv g1) B1s)) g2Inv := by
            rw [hg1.2]
        _ = matMul (matMul (matMul g2 B1) g1Inv) (matMul (matMul g1 B1s) g2Inv) := by
            rw [matMul_assoc g1Inv g1 B1s, ← matMul_assoc (matMul g2 B1) g1Inv (matMul g1 B1s),
              matMul_assoc (matMul (matMul g2 B1) g1Inv) (matMul g1 B1s) g2Inv]
    · simp only [springerEndo]
      rw [← matMul_assoc (matMul j g2Inv) g2 i, matMul_assoc j g2Inv g2, hg2.2, matMul_one_right]

private lemma part1c_lift (K : Type) [CommRing K] (x01 x02 x12 : K) :
    ∃ (B1 : Fin 2 → Fin 1 → K) (B1s : Fin 1 → Fin 2 → K)
      (j : Fin 3 → Fin 2 → K) (i : Fin 2 → Fin 3 → K),
      isNakajimaA2Rep B1 B1s j i ∧
      springerEndo j i = strictUpper3 x01 x02 x12 := by
  let B1 : Fin 2 → Fin 1 → K := fun r _ => if r.val = 0 then 1 else 0
  let B1s : Fin 1 → Fin 2 → K := fun _ c => if c.val = 1 then x01 else 0
  let j : Fin 3 → Fin 2 → K := fun r c => if r.val = c.val then 1 else 0
  let i : Fin 2 → Fin 3 → K := fun r c =>
    if r.val = 0 ∧ c.val = 1 then x01
    else if r.val = 0 ∧ c.val = 2 then x02
    else if r.val = 1 ∧ c.val = 2 then x12
    else 0
  refine ⟨B1, B1s, j, i, ⟨?_, ?_⟩, ?_⟩
  · funext r c
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [matMul, finSum, B1, B1s, ↓reduceIte, zero_mul, mul_zero, add_zero,
        Nat.zero_ne_one, Nat.one_ne_zero]
  · funext r c
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [matMul, finSum, B1, B1s, j, i]
  · funext r c
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
      simp [springerEndo, matMul, finSum, j, i, strictUpper3]

private lemma part1d_multA2 : tensorZeroWeightMultA2 = 6 := by
  rfl

end Part1_TypeA

section Part2And3_TypeD4

private lemma d4_cartan_inv (i k : Fin 4) :
    finSum 4 (fun j => cartanD4 i j * twoInvCartanD4 j k) =
    if i.val = k.val then 2 else 0 := by
  match i, k with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

private lemma d4_zero_weight_eqs (v : Fin 4 → ℕ) (w : Fin 4 → ℤ)
    (h : ∀ i : Fin 4, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = w i) :
    2 * (v ⟨0, by omega⟩ : ℤ) - (v ⟨1, by omega⟩ : ℤ) - (v ⟨2, by omega⟩ : ℤ) - (v ⟨3, by omega⟩ : ℤ) = w ⟨0, by omega⟩ ∧
    -(v ⟨0, by omega⟩ : ℤ) + 2 * (v ⟨1, by omega⟩ : ℤ) = w ⟨1, by omega⟩ ∧
    -(v ⟨0, by omega⟩ : ℤ) + 2 * (v ⟨2, by omega⟩ : ℤ) = w ⟨2, by omega⟩ ∧
    -(v ⟨0, by omega⟩ : ℤ) + 2 * (v ⟨3, by omega⟩ : ℤ) = w ⟨3, by omega⟩ ∧
    nakajimaDim cartanD4 (fun i => (v i : ℤ)) w =
      (v ⟨0, by omega⟩ : ℤ) * w ⟨0, by omega⟩ + (v ⟨1, by omega⟩ : ℤ) * w ⟨1, by omega⟩ +
      (v ⟨2, by omega⟩ : ℤ) * w ⟨2, by omega⟩ + (v ⟨3, by omega⟩ : ℤ) * w ⟨3, by omega⟩ := by
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  change 0 + 2 * (v ⟨0, by omega⟩ : ℤ) + (-1) * (v ⟨1, by omega⟩ : ℤ) +
    (-1) * (v ⟨2, by omega⟩ : ℤ) + (-1) * (v ⟨3, by omega⟩ : ℤ) = w ⟨0, by omega⟩ at h0
  change 0 + (-1) * (v ⟨0, by omega⟩ : ℤ) + 2 * (v ⟨1, by omega⟩ : ℤ) +
    0 * (v ⟨2, by omega⟩ : ℤ) + 0 * (v ⟨3, by omega⟩ : ℤ) = w ⟨1, by omega⟩ at h1
  change 0 + (-1) * (v ⟨0, by omega⟩ : ℤ) + 0 * (v ⟨1, by omega⟩ : ℤ) +
    2 * (v ⟨2, by omega⟩ : ℤ) + 0 * (v ⟨3, by omega⟩ : ℤ) = w ⟨2, by omega⟩ at h2
  change 0 + (-1) * (v ⟨0, by omega⟩ : ℤ) + 0 * (v ⟨1, by omega⟩ : ℤ) +
    0 * (v ⟨2, by omega⟩ : ℤ) + 2 * (v ⟨3, by omega⟩ : ℤ) = w ⟨3, by omega⟩ at h3
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  unfold nakajimaDim
  have hcongr : (fun i : Fin 4 => (v i : ℤ) * (2 * w i - finSum 4 (fun j => cartanD4 i j * (v j : ℤ)))) =
      (fun i : Fin 4 => (v i : ℤ) * w i) := by
    funext i
    rw [h i]
    have : 2 * w i - w i = w i := by omega
    rw [this]
  rw [hcongr]
  simp only [finSum, Int.zero_add]

private lemma not_sq_eq_12 (k : ℕ) : k * k ≠ 12 := by
  intro h
  have hcases : k ≤ 3 ∨ 4 ≤ k := by omega
  rcases hcases with hle | hge
  · have : k * k ≤ 3 * 3 := Nat.mul_le_mul hle hle
    omega
  · have : 4 * 4 ≤ k * k := Nat.mul_le_mul hge hge
    omega

private lemma not_sq_eq_24 (k : ℕ) : k * k ≠ 24 := by
  intro h
  have hcases : k ≤ 4 ∨ 5 ≤ k := by omega
  rcases hcases with hle | hge
  · have : k * k ≤ 4 * 4 := Nat.mul_le_mul hle hle
    omega
  · have : 5 * 5 ≤ k * k := Nat.mul_le_mul hge hge
    omega

private lemma part2_single_frame_obstruction (a : Fin 4) (k : ℕ) (v : Fin 4 → ℕ)
    (h : ∀ i : Fin 4, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = singleFrameD4 a k i) :
    nakajimaDim cartanD4 (fun i => (v i : ℤ)) (singleFrameD4 a k) ≠ 24 := by
  obtain ⟨e0, e1, e2, e3, hdim⟩ := d4_zero_weight_eqs v (singleFrameD4 a k) h
  intro h24
  rw [hdim] at h24
  match a with
  | ⟨0, _⟩ =>
    simp [singleFrameD4] at e0 e1 e2 e3 h24
    have hv0 : (v 0 : ℤ) = 2 * (k : ℤ) := by omega
    rw [hv0, Int.mul_assoc] at h24
    have hk : k * k = 12 := by
      have : ((k * k : ℕ) : ℤ) = (12 : ℕ) := by rw [Int.natCast_mul]; omega
      exact Int.ofNat.inj this
    exact not_sq_eq_12 k hk
  | ⟨1, _⟩ =>
    simp [singleFrameD4] at e0 e1 e2 e3 h24
    have hv1 : (v 1 : ℤ) = (k : ℤ) := by omega
    rw [hv1] at h24
    have hk : k * k = 24 := by
      have : ((k * k : ℕ) : ℤ) = (24 : ℕ) := by rw [Int.natCast_mul]; omega
      exact Int.ofNat.inj this
    exact not_sq_eq_24 k hk
  | ⟨2, _⟩ =>
    simp [singleFrameD4] at e0 e1 e2 e3 h24
    have hv2 : (v 2 : ℤ) = (k : ℤ) := by omega
    rw [hv2] at h24
    have hk : k * k = 24 := by
      have : ((k * k : ℕ) : ℤ) = (24 : ℕ) := by rw [Int.natCast_mul]; omega
      exact Int.ofNat.inj this
    exact not_sq_eq_24 k hk
  | ⟨3, _⟩ =>
    simp [singleFrameD4] at e0 e1 e2 e3 h24
    have hv3 : (v 3 : ℤ) = (k : ℤ) := by omega
    rw [hv3] at h24
    have hk : k * k = 24 := by
      have : ((k * k : ℕ) : ℤ) = (24 : ℕ) := by rw [Int.natCast_mul]; omega
      exact Int.ofNat.inj this
    exact not_sq_eq_24 k hk

private lemma d4_unique_finite :
    ∀ (w0 : Fin 4) (w1 w2 w3 : Fin 5),
      4 * w0.val * w0.val + 2 * (w1.val * w1.val + w2.val * w2.val + w3.val * w3.val) +
      4 * w0.val * (w1.val + w2.val + w3.val) +
      2 * (w1.val * w2.val + w1.val * w3.val + w2.val * w3.val) = 48 →
      (w2.val + w3.val) % 2 = 0 →
      (w1.val + w3.val) % 2 = 0 →
      (w1.val + w2.val) % 2 = 0 →
      w0.val = 0 ∧ w1.val = 2 ∧ w2.val = 2 ∧ w3.val = 2 := by
  decide

private lemma part3_D4_unique (v w : Fin 4 → ℕ)
    (hzero : ∀ i : Fin 4, finSum 4 (fun j => cartanD4 i j * (v j : ℤ)) = (w i : ℤ))
    (hdim24 : nakajimaDim cartanD4 (fun i => (v i : ℤ)) (fun i => (w i : ℤ)) = 24) :
    v ⟨0, by omega⟩ = 6 ∧ v ⟨1, by omega⟩ = 4 ∧ v ⟨2, by omega⟩ = 4 ∧ v ⟨3, by omega⟩ = 4 ∧
    w ⟨0, by omega⟩ = 0 ∧ w ⟨1, by omega⟩ = 2 ∧ w ⟨2, by omega⟩ = 2 ∧ w ⟨3, by omega⟩ = 2 := by
  obtain ⟨e0, e1, e2, e3, hdim⟩ := d4_zero_weight_eqs v (fun i => (w i : ℤ)) hzero
  rw [hdim] at hdim24
  let v0 := v ⟨0, by omega⟩
  let v1 := v ⟨1, by omega⟩
  let v2 := v ⟨2, by omega⟩
  let v3 := v ⟨3, by omega⟩
  let w0 := w ⟨0, by omega⟩
  let w1 := w ⟨1, by omega⟩
  let w2 := w ⟨2, by omega⟩
  let w3 := w ⟨3, by omega⟩
  have hv0 : v0 = 2 * w0 + w1 + w2 + w3 := by omega
  have hv1 : 2 * v1 = 2 * w0 + 2 * w1 + w2 + w3 := by omega
  have hv2 : 2 * v2 = 2 * w0 + w1 + 2 * w2 + w3 := by omega
  have hv3 : 2 * v3 = 2 * w0 + w1 + w2 + 2 * w3 := by omega
  have hdimNat : v0 * w0 + v1 * w1 + v2 * w2 + v3 * w3 = 24 := by
    have hZ : ((v0 * w0 + v1 * w1 + v2 * w2 + v3 * w3 : ℕ) : ℤ) = 24 := by
      push_cast
      exact hdim24
    exact Int.ofNat.inj hZ
  have hquad :
      4 * w0 * w0 + 2 * (w1 * w1 + w2 * w2 + w3 * w3) +
      4 * w0 * (w1 + w2 + w3) + 2 * (w1 * w2 + w1 * w3 + w2 * w3) = 48 := by
    have h2 : 2 * (v0 * w0 + v1 * w1 + v2 * w2 + v3 * w3) = 48 := by omega
    have hmul : 2 * (v0 * w0 + v1 * w1 + v2 * w2 + v3 * w3) =
        (2 * v0) * w0 + (2 * v1) * w1 + (2 * v2) * w2 + (2 * v3) * w3 := by
      simp only [Nat.mul_add, Nat.mul_assoc]
    rw [hmul, hv0, hv1, hv2, hv3] at h2
    have hexp :
        2 * (2 * w0 + w1 + w2 + w3) * w0 + (2 * w0 + 2 * w1 + w2 + w3) * w1 +
        (2 * w0 + w1 + 2 * w2 + w3) * w2 + (2 * w0 + w1 + w2 + 2 * w3) * w3 =
        4 * w0 * w0 + 2 * (w1 * w1 + w2 * w2 + w3 * w3) +
        4 * w0 * (w1 + w2 + w3) + 2 * (w1 * w2 + w1 * w3 + w2 * w3) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have c01 : w1 * w0 = w0 * w1 := Nat.mul_comm w1 w0
      have c02 : w2 * w0 = w0 * w2 := Nat.mul_comm w2 w0
      have c03 : w3 * w0 = w0 * w3 := Nat.mul_comm w3 w0
      have c12 : w2 * w1 = w1 * w2 := Nat.mul_comm w2 w1
      have c13 : w3 * w1 = w1 * w3 := Nat.mul_comm w3 w1
      have c23 : w3 * w2 = w2 * w3 := Nat.mul_comm w3 w2
      omega
    omega
  have hw0_lt : w0 < 4 := by
    rcases Nat.lt_or_ge w0 4 with hlt | hge
    · exact hlt
    · have hsq : 4 * 4 ≤ w0 * w0 := Nat.mul_le_mul hge hge
      have hassoc : 4 * (w0 * w0) = 4 * w0 * w0 := (Nat.mul_assoc 4 w0 w0).symm
      omega
  have hw1_lt : w1 < 5 := by
    rcases Nat.lt_or_ge w1 5 with hlt | hge
    · exact hlt
    · have hsq : 5 * 5 ≤ w1 * w1 := Nat.mul_le_mul hge hge
      omega
  have hw2_lt : w2 < 5 := by
    rcases Nat.lt_or_ge w2 5 with hlt | hge
    · exact hlt
    · have hsq : 5 * 5 ≤ w2 * w2 := Nat.mul_le_mul hge hge
      omega
  have hw3_lt : w3 < 5 := by
    rcases Nat.lt_or_ge w3 5 with hlt | hge
    · exact hlt
    · have hsq : 5 * 5 ≤ w3 * w3 := Nat.mul_le_mul hge hge
      omega
  have hw := d4_unique_finite ⟨w0, hw0_lt⟩ ⟨w1, hw1_lt⟩ ⟨w2, hw2_lt⟩ ⟨w3, hw3_lt⟩
    hquad (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨r0, r1, r2, r3⟩ := hw
  dsimp only at r0 r1 r2 r3
  exact ⟨by omega, by omega, by omega, by omega, r0, r1, r2, r3⟩

end Part2And3_TypeD4

section Part4_D4TensorObstruction

private lemma finSum_zero_nat (m : ℕ) : finSum m (fun _ => (0 : ℕ)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [finSum, ih]

private lemma finSum_add_nat (m : ℕ) (f g : Fin m → ℕ) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, ih]
    omega

private lemma finSum_swap_nat (m p : ℕ) (f : Fin m → Fin p → ℕ) :
    finSum m (fun i => finSum p (fun j => f i j)) =
    finSum p (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero_nat p).symm
  | succ m ih =>
    simp only [finSum, ih]
    exact (finSum_add_nat p _ _).symm

/-- Indicator of whether `(v0, v1, v2, v3)` belongs to the 8-element weight set of `V_8`. -/
private def isVec8 (v0 v1 v2 v3 : ℤ) : ℕ :=
  if ((v0 = 2 ∨ v0 = -2) ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0) ∨
     (v0 = 0 ∧ (v1 = 2 ∨ v1 = -2) ∧ v2 = 0 ∧ v3 = 0) ∨
     (v0 = 0 ∧ v1 = 0 ∧ (v2 = 2 ∨ v2 = -2) ∧ v3 = 0) ∨
     (v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ (v3 = 2 ∨ v3 = -2))
  then 1 else 0

private lemma singleCountV_eq_isVec8 (v0 v1 v2 v3 : ℤ) :
    (finSum 8 fun i =>
      if vec8Weight i ⟨0, by omega⟩ = v0 ∧ vec8Weight i ⟨1, by omega⟩ = v1 ∧
         vec8Weight i ⟨2, by omega⟩ = v2 ∧ vec8Weight i ⟨3, by omega⟩ = v3
      then 1 else 0) = isVec8 v0 v1 v2 v3 := by
  change 0 +
    (if (2 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ 0 = v3 then 1 else 0) +
    (if (-2 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ 0 = v3 then 1 else 0) +
    (if (0 : ℤ) = v0 ∧ 2 = v1 ∧ 0 = v2 ∧ 0 = v3 then 1 else 0) +
    (if (0 : ℤ) = v0 ∧ -2 = v1 ∧ 0 = v2 ∧ 0 = v3 then 1 else 0) +
    (if (0 : ℤ) = v0 ∧ 0 = v1 ∧ 2 = v2 ∧ 0 = v3 then 1 else 0) +
    (if (0 : ℤ) = v0 ∧ 0 = v1 ∧ -2 = v2 ∧ 0 = v3 then 1 else 0) +
    (if (0 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ 2 = v3 then 1 else 0) +
    (if (0 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ -2 = v3 then 1 else 0) = isVec8 v0 v1 v2 v3
  rcases Decidable.em (v0 = 2 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0) with ⟨rfl, rfl, rfl, rfl⟩ | h0
  · rfl
  rcases Decidable.em (v0 = -2 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0) with ⟨rfl, rfl, rfl, rfl⟩ | h1
  · rfl
  rcases Decidable.em (v0 = 0 ∧ v1 = 2 ∧ v2 = 0 ∧ v3 = 0) with ⟨rfl, rfl, rfl, rfl⟩ | h2
  · rfl
  rcases Decidable.em (v0 = 0 ∧ v1 = -2 ∧ v2 = 0 ∧ v3 = 0) with ⟨rfl, rfl, rfl, rfl⟩ | h3
  · rfl
  rcases Decidable.em (v0 = 0 ∧ v1 = 0 ∧ v2 = 2 ∧ v3 = 0) with ⟨rfl, rfl, rfl, rfl⟩ | h4
  · rfl
  rcases Decidable.em (v0 = 0 ∧ v1 = 0 ∧ v2 = -2 ∧ v3 = 0) with ⟨rfl, rfl, rfl, rfl⟩ | h5
  · rfl
  rcases Decidable.em (v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 2) with ⟨rfl, rfl, rfl, rfl⟩ | h6
  · rfl
  rcases Decidable.em (v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = -2) with ⟨rfl, rfl, rfl, rfl⟩ | h7
  · rfl
  have c0 : ¬((2 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ 0 = v3) := by omega
  have c1 : ¬((-2 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ 0 = v3) := by omega
  have c2 : ¬((0 : ℤ) = v0 ∧ 2 = v1 ∧ 0 = v2 ∧ 0 = v3) := by omega
  have c3 : ¬((0 : ℤ) = v0 ∧ -2 = v1 ∧ 0 = v2 ∧ 0 = v3) := by omega
  have c4 : ¬((0 : ℤ) = v0 ∧ 0 = v1 ∧ 2 = v2 ∧ 0 = v3) := by omega
  have c5 : ¬((0 : ℤ) = v0 ∧ 0 = v1 ∧ -2 = v2 ∧ 0 = v3) := by omega
  have c6 : ¬((0 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ 2 = v3) := by omega
  have c7 : ¬((0 : ℤ) = v0 ∧ 0 = v1 ∧ 0 = v2 ∧ -2 = v3) := by omega
  have cr : ¬(((v0 = 2 ∨ v0 = -2) ∧ v1 = 0 ∧ v2 = 0 ∧ v3 = 0) ∨
              (v0 = 0 ∧ (v1 = 2 ∨ v1 = -2) ∧ v2 = 0 ∧ v3 = 0) ∨
              (v0 = 0 ∧ v1 = 0 ∧ (v2 = 2 ∨ v2 = -2) ∧ v3 = 0) ∨
              (v0 = 0 ∧ v1 = 0 ∧ v2 = 0 ∧ (v3 = 2 ∨ v3 = -2))) := by omega
  simp only [isVec8, c0, c1, c2, c3, c4, c5, c6, c7, cr, ↓reduceIte, Nat.add_zero]

/-- Fast O(1) pair multiplicity of `(u0, u1, u2, u3)` in `V_8^{⊗ 2}`. -/
private def pairCountV8 (u0 u1 u2 u3 : ℤ) : ℕ :=
  isVec8 (u0 - 2) u1 u2 u3 + isVec8 (u0 + 2) u1 u2 u3 +
  isVec8 u0 (u1 - 2) u2 u3 + isVec8 u0 (u1 + 2) u2 u3 +
  isVec8 u0 u1 (u2 - 2) u3 + isVec8 u0 u1 (u2 + 2) u3 +
  isVec8 u0 u1 u2 (u3 - 2) + isVec8 u0 u1 u2 (u3 + 2)

private lemma pairCountV_eq_fast (u0 u1 u2 u3 : ℤ) :
    (finSum 8 fun i1 => finSum 8 fun i2 =>
      if vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ = u0 ∧
         vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ = u1 ∧
         vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ = u2 ∧
         vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ = u3
      then 1 else 0) = pairCountV8 u0 u1 u2 u3 := by
  have hshift : ∀ i1 : Fin 8,
      (finSum 8 fun i2 =>
        if vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ = u0 ∧
           vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ = u1 ∧
           vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ = u2 ∧
           vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ = u3
        then 1 else 0) =
      isVec8 (u0 - vec8Weight i1 ⟨0, by omega⟩) (u1 - vec8Weight i1 ⟨1, by omega⟩)
             (u2 - vec8Weight i1 ⟨2, by omega⟩) (u3 - vec8Weight i1 ⟨3, by omega⟩) := by
    intro i1
    rw [← singleCountV_eq_isVec8]
    refine finSum_congr (fun i2 => ?_)
    have hiff :
        (vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ = u0 ∧
         vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ = u1 ∧
         vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ = u2 ∧
         vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ = u3) ↔
        (vec8Weight i2 ⟨0, by omega⟩ = u0 - vec8Weight i1 ⟨0, by omega⟩ ∧
         vec8Weight i2 ⟨1, by omega⟩ = u1 - vec8Weight i1 ⟨1, by omega⟩ ∧
         vec8Weight i2 ⟨2, by omega⟩ = u2 - vec8Weight i1 ⟨2, by omega⟩ ∧
         vec8Weight i2 ⟨3, by omega⟩ = u3 - vec8Weight i1 ⟨3, by omega⟩) := by omega
    exact if_congr hiff rfl rfl
  rw [finSum_congr hshift]
  change 0 +
    isVec8 (u0 - 2) (u1 - 0) (u2 - 0) (u3 - 0) +
    isVec8 (u0 - (-2)) (u1 - 0) (u2 - 0) (u3 - 0) +
    isVec8 (u0 - 0) (u1 - 2) (u2 - 0) (u3 - 0) +
    isVec8 (u0 - 0) (u1 - (-2)) (u2 - 0) (u3 - 0) +
    isVec8 (u0 - 0) (u1 - 0) (u2 - 2) (u3 - 0) +
    isVec8 (u0 - 0) (u1 - 0) (u2 - (-2)) (u3 - 0) +
    isVec8 (u0 - 0) (u1 - 0) (u2 - 0) (u3 - 2) +
    isVec8 (u0 - 0) (u1 - 0) (u2 - 0) (u3 - (-2)) = pairCountV8 u0 u1 u2 u3
  have hsub : ∀ x : ℤ, x - (-2) = x + 2 := fun x => by omega
  simp only [pairCountV8, Int.sub_zero, Nat.zero_add, hsub]

/-- Inner sum `∑_{k1, k2 ∈ Fin 8} pairCountV8 (-(p + spin8Minus k1 + spin8Minus k2))`. -/
private def innerSumM (p0 p1 p2 p3 : ℤ) : ℕ :=
  finSum 8 fun k1 => finSum 8 fun k2 =>
    pairCountV8
      (-(p0 + spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩))
      (-(p1 + spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩))
      (-(p2 + spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩))
      (-(p3 + spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩))

private lemma finSum8_bij (f g : Fin 8 → ℕ) (π πInv : Fin 8 → Fin 8)
    (h1 : ∀ x : Fin 8, πInv (π x) = x) (h2 : ∀ y : Fin 8, π (πInv y) = y)
    (hfg : ∀ x : Fin 8, f x = g (π x)) :
    finSum 8 f = finSum 8 g := by
  have hpart : ∀ (m : ℕ) (F : Fin 8 → ℕ),
      finSum 8 F = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ + F ⟨3, by omega⟩ +
                   F ⟨4, by omega⟩ + F ⟨5, by omega⟩ + F ⟨6, by omega⟩ + F ⟨7, by omega⟩ := by
    intro _ F; simp [finSum]
  -- Count each element y : Fin 8 via indicator sum over x : Fin 8
  have hsingle : ∀ y : Fin 8, (finSum 8 fun x => if π x = y then 1 else 0) = 1 := by
    intro y
    have hcongr : (fun x : Fin 8 => if π x = y then 1 else 0) =
        (fun x : Fin 8 => if x = πInv y then 1 else 0) := by
      funext x
      have hiff : π x = y ↔ x = πInv y := ⟨fun h => by rw [← h, h1], fun h => by rw [h, h2]⟩
      simp [hiff]
    rw [hcongr, hpart 0]
    match πInv y with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  have hmul : ∀ y : Fin 8, (finSum 8 fun x => if π x = y then g y else 0) = g y := by
    intro y
    have h1y := hsingle y
    have hfac : ∀ (m : ℕ) (P : Fin m → Prop) [DecidablePred P] (c : ℕ),
        finSum m (fun x => if P x then c else 0) = (finSum m (fun x => if P x then 1 else 0)) * c := by
      intro m P _ c
      induction m with
      | zero => simp [finSum]
      | succ m ih =>
        simp only [finSum, ih, Nat.add_mul]
        rcases Decidable.em (P ⟨m, Nat.lt_succ_self m⟩) with hp | hp <;> simp [hp]
    rw [hfac 8 (fun x => π x = y) (g y), h1y, Nat.one_mul]
  calc finSum 8 f
      = finSum 8 (fun x => g (π x)) := finSum_congr hfg
    _ = finSum 8 (fun x => finSum 8 (fun y => if π x = y then g y else 0)) := by
        refine finSum_congr (fun x => ?_)
        rw [hpart 0]
        match π x with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => simp
    _ = finSum 8 (fun y => finSum 8 (fun x => if π x = y then g y else 0)) :=
        finSum_swap_nat 8 8 _
    _ = finSum 8 g := finSum_congr hmul

private lemma isVec8_symm_swap01 (a b c d : ℤ) : isVec8 b a c d = isVec8 a b c d :=
  if_congr (by omega) rfl rfl

private lemma isVec8_symm_swap12 (a b c d : ℤ) : isVec8 a c b d = isVec8 a b c d :=
  if_congr (by omega) rfl rfl

private lemma isVec8_symm_swap23 (a b c d : ℤ) : isVec8 a b d c = isVec8 a b c d :=
  if_congr (by omega) rfl rfl

private lemma isVec8_neg0 (a b c d : ℤ) : isVec8 (-a) b c d = isVec8 a b c d :=
  if_congr (by omega) rfl rfl

private lemma pairCountV8_swap01 (a b c d : ℤ) : pairCountV8 b a c d = pairCountV8 a b c d := by
  simp only [pairCountV8, isVec8_symm_swap01]; omega

private lemma pairCountV8_swap12 (a b c d : ℤ) : pairCountV8 a c b d = pairCountV8 a b c d := by
  simp only [pairCountV8, isVec8_symm_swap12]; omega

private lemma pairCountV8_swap23 (a b c d : ℤ) : pairCountV8 a b d c = pairCountV8 a b c d := by
  simp only [pairCountV8, isVec8_symm_swap23]; omega

private lemma pairCountV8_neg0 (a b c d : ℤ) : pairCountV8 (-a) b c d = pairCountV8 a b c d := by
  simp only [pairCountV8]
  have h1 : isVec8 (-a - 2) b c d = isVec8 (a + 2) b c d := by
    have : -a - 2 = -(a + 2) := by omega
    rw [this, isVec8_neg0]
  have h2 : isVec8 (-a + 2) b c d = isVec8 (a - 2) b c d := by
    have : -a + 2 = -(a - 2) := by omega
    rw [this, isVec8_neg0]
  rw [h1, h2, isVec8_neg0, isVec8_neg0, isVec8_neg0, isVec8_neg0, isVec8_neg0, isVec8_neg0]
  omega

private lemma pairCountV8_neg1 (a b c d : ℤ) : pairCountV8 a (-b) c d = pairCountV8 a b c d := by
  rw [← pairCountV8_swap01, pairCountV8_neg0, pairCountV8_swap01]

private lemma pairCountV8_neg2 (a b c d : ℤ) : pairCountV8 a b (-c) d = pairCountV8 a b c d := by
  rw [← pairCountV8_swap12, pairCountV8_neg1, pairCountV8_swap12]

private lemma pairCountV8_neg3 (a b c d : ℤ) : pairCountV8 a b c (-d) = pairCountV8 a b c d := by
  rw [← pairCountV8_swap23, pairCountV8_neg2, pairCountV8_swap23]

/-- Helper to transfer `innerSumM` invariance from any involution `π` on `Fin 8` acting on `S_8^-`. -/
private lemma innerSumM_of_involution (π : Fin 8 → Fin 8) (hπ : ∀ x, π (π x) = x)
    (p0 p1 p2 p3 q0 q1 q2 q3 : ℤ)
    (hstep : ∀ k1 k2 : Fin 8,
      pairCountV8
        (-(p0 + spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩))
        (-(p1 + spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩))
        (-(p2 + spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩))
        (-(p3 + spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩)) =
      pairCountV8
        (-(q0 + spin8MinusWeight (π k1) ⟨0, by omega⟩ + spin8MinusWeight (π k2) ⟨0, by omega⟩))
        (-(q1 + spin8MinusWeight (π k1) ⟨1, by omega⟩ + spin8MinusWeight (π k2) ⟨1, by omega⟩))
        (-(q2 + spin8MinusWeight (π k1) ⟨2, by omega⟩ + spin8MinusWeight (π k2) ⟨2, by omega⟩))
        (-(q3 + spin8MinusWeight (π k1) ⟨3, by omega⟩ + spin8MinusWeight (π k2) ⟨3, by omega⟩))) :
    innerSumM p0 p1 p2 p3 = innerSumM q0 q1 q2 q3 := by
  unfold innerSumM
  refine finSum8_bij _ _ π π hπ hπ (fun k1 => ?_)
  exact finSum8_bij _ _ π π hπ hπ (fun k2 => hstep k1 k2)

private def permSwap01 : Fin 8 → Fin 8 := fun x =>
  match x.val with | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩ | 5 => ⟨6, by omega⟩ | 6 => ⟨5, by omega⟩ | _ => x

private def permSwap12 : Fin 8 → Fin 8 := fun x =>
  match x.val with | 2 => ⟨4, by omega⟩ | 4 => ⟨2, by omega⟩ | 3 => ⟨5, by omega⟩ | 5 => ⟨3, by omega⟩ | _ => x

private def permSwap23 : Fin 8 → Fin 8 := fun x =>
  match x.val with | 0 => ⟨4, by omega⟩ | 4 => ⟨0, by omega⟩ | 3 => ⟨7, by omega⟩ | 7 => ⟨3, by omega⟩ | _ => x

private def permFlip01 : Fin 8 → Fin 8 := fun x =>
  match x.val with
  | 0 => ⟨3, by omega⟩ | 3 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩
  | 4 => ⟨7, by omega⟩ | 7 => ⟨4, by omega⟩ | 5 => ⟨6, by omega⟩ | _ => ⟨5, by omega⟩

private def permFlip12 : Fin 8 → Fin 8 := fun x =>
  match x.val with
  | 0 => ⟨6, by omega⟩ | 6 => ⟨0, by omega⟩ | 1 => ⟨7, by omega⟩ | 7 => ⟨1, by omega⟩
  | 2 => ⟨4, by omega⟩ | 4 => ⟨2, by omega⟩ | 3 => ⟨5, by omega⟩ | _ => ⟨3, by omega⟩

private def permFlip23 : Fin 8 → Fin 8 := fun x =>
  match x.val with
  | 0 => ⟨4, by omega⟩ | 4 => ⟨0, by omega⟩ | 1 => ⟨5, by omega⟩ | 5 => ⟨1, by omega⟩
  | 2 => ⟨6, by omega⟩ | 6 => ⟨2, by omega⟩ | 3 => ⟨7, by omega⟩ | _ => ⟨3, by omega⟩

private lemma innerSumM_swap01 (a b c d : ℤ) : innerSumM b a c d = innerSumM a b c d := by
  refine innerSumM_of_involution permSwap01 (by decide) b a c d a b c d (fun k1 k2 => ?_)
  have h1 : ∀ k : Fin 8,
      spin8MinusWeight (permSwap01 k) ⟨0, by omega⟩ = spin8MinusWeight k ⟨1, by omega⟩ ∧
      spin8MinusWeight (permSwap01 k) ⟨1, by omega⟩ = spin8MinusWeight k ⟨0, by omega⟩ ∧
      spin8MinusWeight (permSwap01 k) ⟨2, by omega⟩ = spin8MinusWeight k ⟨2, by omega⟩ ∧
      spin8MinusWeight (permSwap01 k) ⟨3, by omega⟩ = spin8MinusWeight k ⟨3, by omega⟩ := by decide
  obtain ⟨h10, h11, h12, h13⟩ := h1 k1
  obtain ⟨h20, h21, h22, h23⟩ := h1 k2
  rw [h10, h11, h12, h13, h20, h21, h22, h23, pairCountV8_swap01]

private lemma innerSumM_swap12 (a b c d : ℤ) : innerSumM a c b d = innerSumM a b c d := by
  refine innerSumM_of_involution permSwap12 (by decide) a c b d a b c d (fun k1 k2 => ?_)
  have h1 : ∀ k : Fin 8,
      spin8MinusWeight (permSwap12 k) ⟨0, by omega⟩ = spin8MinusWeight k ⟨0, by omega⟩ ∧
      spin8MinusWeight (permSwap12 k) ⟨1, by omega⟩ = spin8MinusWeight k ⟨2, by omega⟩ ∧
      spin8MinusWeight (permSwap12 k) ⟨2, by omega⟩ = spin8MinusWeight k ⟨1, by omega⟩ ∧
      spin8MinusWeight (permSwap12 k) ⟨3, by omega⟩ = spin8MinusWeight k ⟨3, by omega⟩ := by decide
  obtain ⟨h10, h11, h12, h13⟩ := h1 k1
  obtain ⟨h20, h21, h22, h23⟩ := h1 k2
  rw [h10, h11, h12, h13, h20, h21, h22, h23, pairCountV8_swap12]

private lemma innerSumM_swap23 (a b c d : ℤ) : innerSumM a b d c = innerSumM a b c d := by
  refine innerSumM_of_involution permSwap23 (by decide) a b d c a b c d (fun k1 k2 => ?_)
  have h1 : ∀ k : Fin 8,
      spin8MinusWeight (permSwap23 k) ⟨0, by omega⟩ = spin8MinusWeight k ⟨0, by omega⟩ ∧
      spin8MinusWeight (permSwap23 k) ⟨1, by omega⟩ = spin8MinusWeight k ⟨1, by omega⟩ ∧
      spin8MinusWeight (permSwap23 k) ⟨2, by omega⟩ = spin8MinusWeight k ⟨3, by omega⟩ ∧
      spin8MinusWeight (permSwap23 k) ⟨3, by omega⟩ = spin8MinusWeight k ⟨2, by omega⟩ := by decide
  obtain ⟨h10, h11, h12, h13⟩ := h1 k1
  obtain ⟨h20, h21, h22, h23⟩ := h1 k2
  rw [h10, h11, h12, h13, h20, h21, h22, h23, pairCountV8_swap23]

private lemma innerSumM_flip01 (a b c d : ℤ) : innerSumM (-a) (-b) c d = innerSumM a b c d := by
  refine innerSumM_of_involution permFlip01 (by decide) (-a) (-b) c d a b c d (fun k1 k2 => ?_)
  have h1 : ∀ k : Fin 8,
      spin8MinusWeight (permFlip01 k) ⟨0, by omega⟩ = -spin8MinusWeight k ⟨0, by omega⟩ ∧
      spin8MinusWeight (permFlip01 k) ⟨1, by omega⟩ = -spin8MinusWeight k ⟨1, by omega⟩ ∧
      spin8MinusWeight (permFlip01 k) ⟨2, by omega⟩ = spin8MinusWeight k ⟨2, by omega⟩ ∧
      spin8MinusWeight (permFlip01 k) ⟨3, by omega⟩ = spin8MinusWeight k ⟨3, by omega⟩ := by decide
  obtain ⟨h10, h11, h12, h13⟩ := h1 k1
  obtain ⟨h20, h21, h22, h23⟩ := h1 k2
  rw [h10, h11, h12, h13, h20, h21, h22, h23]
  have e0 : -(a + -spin8MinusWeight k1 ⟨0, by omega⟩ + -spin8MinusWeight k2 ⟨0, by omega⟩) =
      -a + spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩ := by omega
  have e1 : -(b + -spin8MinusWeight k1 ⟨1, by omega⟩ + -spin8MinusWeight k2 ⟨1, by omega⟩) =
      -b + spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩ := by omega
  rw [e0, e1, pairCountV8_neg0, pairCountV8_neg1]

private lemma innerSumM_flip12 (a b c d : ℤ) : innerSumM a (-b) (-c) d = innerSumM a b c d := by
  refine innerSumM_of_involution permFlip12 (by decide) a (-b) (-c) d a b c d (fun k1 k2 => ?_)
  have h1 : ∀ k : Fin 8,
      spin8MinusWeight (permFlip12 k) ⟨0, by omega⟩ = spin8MinusWeight k ⟨0, by omega⟩ ∧
      spin8MinusWeight (permFlip12 k) ⟨1, by omega⟩ = -spin8MinusWeight k ⟨1, by omega⟩ ∧
      spin8MinusWeight (permFlip12 k) ⟨2, by omega⟩ = -spin8MinusWeight k ⟨2, by omega⟩ ∧
      spin8MinusWeight (permFlip12 k) ⟨3, by omega⟩ = spin8MinusWeight k ⟨3, by omega⟩ := by decide
  obtain ⟨h10, h11, h12, h13⟩ := h1 k1
  obtain ⟨h20, h21, h22, h23⟩ := h1 k2
  rw [h10, h11, h12, h13, h20, h21, h22, h23]
  have e1 : -(b + -spin8MinusWeight k1 ⟨1, by omega⟩ + -spin8MinusWeight k2 ⟨1, by omega⟩) =
      -b + spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩ := by omega
  have e2 : -(c + -spin8MinusWeight k1 ⟨2, by omega⟩ + -spin8MinusWeight k2 ⟨2, by omega⟩) =
      -c + spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩ := by omega
  rw [e1, e2, pairCountV8_neg1, pairCountV8_neg2]

private lemma innerSumM_flip23 (a b c d : ℤ) : innerSumM a b (-c) (-d) = innerSumM a b c d := by
  refine innerSumM_of_involution permFlip23 (by decide) a b (-c) (-d) a b c d (fun k1 k2 => ?_)
  have h1 : ∀ k : Fin 8,
      spin8MinusWeight (permFlip23 k) ⟨0, by omega⟩ = spin8MinusWeight k ⟨0, by omega⟩ ∧
      spin8MinusWeight (permFlip23 k) ⟨1, by omega⟩ = spin8MinusWeight k ⟨1, by omega⟩ ∧
      spin8MinusWeight (permFlip23 k) ⟨2, by omega⟩ = -spin8MinusWeight k ⟨2, by omega⟩ ∧
      spin8MinusWeight (permFlip23 k) ⟨3, by omega⟩ = -spin8MinusWeight k ⟨3, by omega⟩ := by decide
  obtain ⟨h10, h11, h12, h13⟩ := h1 k1
  obtain ⟨h20, h21, h22, h23⟩ := h1 k2
  rw [h10, h11, h12, h13, h20, h21, h22, h23]
  have e2 : -(c + -spin8MinusWeight k1 ⟨2, by omega⟩ + -spin8MinusWeight k2 ⟨2, by omega⟩) =
      -c + spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩ := by omega
  have e3 : -(d + -spin8MinusWeight k1 ⟨3, by omega⟩ + -spin8MinusWeight k2 ⟨3, by omega⟩) =
      -d + spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩ := by omega
  rw [e2, e3, pairCountV8_neg2, pairCountV8_neg3]

private lemma innerSumM_orbit0 : innerSumM 0 0 0 0 = 160 := by rfl
private lemma innerSumM_orbit2 : innerSumM 2 2 0 0 = 72 := by rfl
private lemma innerSumM_orbit4 : innerSumM 2 2 2 2 = 28 := by rfl

/-- Orbit value of `innerSumM` on every pair sum `spin8PlusWeight j1 + spin8PlusWeight j2`. -/
private def innerOrbitVal (p0 p1 p2 p3 : ℤ) : ℕ :=
  if p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 then 160
  else if p0 ≠ 0 ∧ p1 ≠ 0 ∧ p2 ≠ 0 ∧ p3 ≠ 0 then 28
  else 72

private lemma innerSumM_eq_orbit (j1 j2 : Fin 8) :
    innerSumM
      (spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩)
      (spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩)
      (spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩)
      (spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩) =
    innerOrbitVal
      (spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩)
      (spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩)
      (spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩)
      (spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩) := by
  have hclass : ∀ (p0 p1 p2 p3 : ℤ),
      ((p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∨
       ((p0 = 2 ∨ p0 = -2) ∧ (p1 = 2 ∨ p1 = -2) ∧ p2 = 0 ∧ p3 = 0) ∨
       ((p0 = 2 ∨ p0 = -2) ∧ p1 = 0 ∧ (p2 = 2 ∨ p2 = -2) ∧ p3 = 0) ∨
       ((p0 = 2 ∨ p0 = -2) ∧ p1 = 0 ∧ p2 = 0 ∧ (p3 = 2 ∨ p3 = -2)) ∨
       (p0 = 0 ∧ (p1 = 2 ∨ p1 = -2) ∧ (p2 = 2 ∨ p2 = -2) ∧ p3 = 0) ∨
       (p0 = 0 ∧ (p1 = 2 ∨ p1 = -2) ∧ p2 = 0 ∧ (p3 = 2 ∨ p3 = -2)) ∨
       (p0 = 0 ∧ p1 = 0 ∧ (p2 = 2 ∨ p2 = -2) ∧ (p3 = 2 ∨ p3 = -2)) ∨
       ((p0 = 2 ∨ p0 = -2) ∧ (p1 = 2 ∨ p1 = -2) ∧ (p2 = 2 ∨ p2 = -2) ∧ (p3 = 2 ∨ p3 = -2) ∧
         p0 * p1 * p2 * p3 = 16)) →
      innerSumM p0 p1 p2 p3 = innerOrbitVal p0 p1 p2 p3 := by
    intro p0 p1 p2 p3 h
    have h2200 : ∀ s0 s1 : ℤ, (s0 = 2 ∨ s0 = -2) → (s1 = 2 ∨ s1 = -2) →
        innerSumM s0 s1 0 0 = 72 := by
      intro s0 s1 hs0 hs1
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
      · exact innerSumM_orbit2
      · rw [show innerSumM 2 (-2) 0 0 = innerSumM 2 (-2) (-0) 0 from rfl,
          innerSumM_flip12, innerSumM_orbit2]
      · rw [innerSumM_swap01, show innerSumM 2 (-2) 0 0 = innerSumM 2 (-2) (-0) 0 from rfl,
          innerSumM_flip12, innerSumM_orbit2]
      · rw [innerSumM_flip01, innerSumM_orbit2]
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, h1, rfl, rfl⟩ | ⟨h0, rfl, h2, rfl⟩ |
                  ⟨h0, rfl, rfl, h3⟩ | ⟨rfl, h1, h2, rfl⟩ | ⟨rfl, h1, rfl, h3⟩ |
                  ⟨rfl, rfl, h2, h3⟩ | ⟨h0, h1, h2, h3, hprod⟩
    · exact innerSumM_orbit0
    · rw [h2200 _ _ h0 h1]; rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rfl
    · rw [innerSumM_swap12, h2200 _ _ h0 h2]; rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
    · rw [innerSumM_swap23, innerSumM_swap12, h2200 _ _ h0 h3]
      rcases h0 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rfl
    · rw [innerSumM_swap01, innerSumM_swap12, h2200 _ _ h1 h2]
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
    · rw [innerSumM_swap23, innerSumM_swap01, innerSumM_swap12, h2200 _ _ h1 h3]
      rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rfl
    · rw [innerSumM_swap12, innerSumM_swap01, innerSumM_swap23, innerSumM_swap12, h2200 _ _ h2 h3]
      rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> rfl
    · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
        rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        (try simp at hprod)
      · exact innerSumM_orbit4
      · rw [innerSumM_flip23]; exact innerSumM_orbit4
      · rw [innerSumM_swap23, innerSumM_flip12]; exact innerSumM_orbit4
      · rw [innerSumM_flip12]; exact innerSumM_orbit4
      · rw [innerSumM_swap23, innerSumM_swap12, innerSumM_flip01]; exact innerSumM_orbit4
      · rw [innerSumM_swap12, innerSumM_flip01]; exact innerSumM_orbit4
      · rw [innerSumM_flip01]; exact innerSumM_orbit4
      · rw [innerSumM_flip01, innerSumM_flip23]; exact innerSumM_orbit4
  have hmem : ∀ a b : Fin 8,
      let p0 := spin8PlusWeight a ⟨0, by omega⟩ + spin8PlusWeight b ⟨0, by omega⟩
      let p1 := spin8PlusWeight a ⟨1, by omega⟩ + spin8PlusWeight b ⟨1, by omega⟩
      let p2 := spin8PlusWeight a ⟨2, by omega⟩ + spin8PlusWeight b ⟨2, by omega⟩
      let p3 := spin8PlusWeight a ⟨3, by omega⟩ + spin8PlusWeight b ⟨3, by omega⟩
      (p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0) ∨
      ((p0 = 2 ∨ p0 = -2) ∧ (p1 = 2 ∨ p1 = -2) ∧ p2 = 0 ∧ p3 = 0) ∨
      ((p0 = 2 ∨ p0 = -2) ∧ p1 = 0 ∧ (p2 = 2 ∨ p2 = -2) ∧ p3 = 0) ∨
      ((p0 = 2 ∨ p0 = -2) ∧ p1 = 0 ∧ p2 = 0 ∧ (p3 = 2 ∨ p3 = -2)) ∨
      (p0 = 0 ∧ (p1 = 2 ∨ p1 = -2) ∧ (p2 = 2 ∨ p2 = -2) ∧ p3 = 0) ∨
      (p0 = 0 ∧ (p1 = 2 ∨ p1 = -2) ∧ p2 = 0 ∧ (p3 = 2 ∨ p3 = -2)) ∨
      (p0 = 0 ∧ p1 = 0 ∧ (p2 = 2 ∨ p2 = -2) ∧ (p3 = 2 ∨ p3 = -2)) ∨
      ((p0 = 2 ∨ p0 = -2) ∧ (p1 = 2 ∨ p1 = -2) ∧ (p2 = 2 ∨ p2 = -2) ∧ (p3 = 2 ∨ p3 = -2) ∧
        p0 * p1 * p2 * p3 = 16) := by decide
  exact hclass _ _ _ _ (hmem j1 j2)

private lemma part4_multD4 : tensorZeroWeightMultD4 = 4960 ∧ tensorZeroWeightMultD4 ≠ 192 := by
  have hval : tensorZeroWeightMultD4 = 4960 := by
    unfold tensorZeroWeightMultD4
    -- Swap (i1, i2) inside (j1, j2, k1, k2)
    have hstep1 :
        (finSum 8 fun i1 => finSum 8 fun i2 =>
         finSum 8 fun j1 => finSum 8 fun j2 =>
         finSum 8 fun k1 => finSum 8 fun k2 =>
           if (vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ +
               spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩ +
               spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩ = 0) ∧
              (vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ +
               spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩ +
               spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩ = 0) ∧
              (vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ +
               spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩ +
               spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩ = 0) ∧
              (vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ +
               spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩ +
               spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩ = 0)
           then 1 else 0) =
        (finSum 8 fun j1 => finSum 8 fun j2 =>
         innerSumM
           (spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩)
           (spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩)
           (spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩)
           (spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩)) := by
      -- Pull j1, j2, k1, k2 outside i1, i2 via finSum_swap_nat
      have hswap2 : ∀ (F : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℕ),
          (finSum 8 fun i1 => finSum 8 fun i2 =>
           finSum 8 fun j1 => finSum 8 fun j2 =>
           finSum 8 fun k1 => finSum 8 fun k2 => F i1 i2 j1 j2 k1 k2) =
          (finSum 8 fun j1 => finSum 8 fun j2 =>
           finSum 8 fun k1 => finSum 8 fun k2 =>
           finSum 8 fun i1 => finSum 8 fun i2 => F i1 i2 j1 j2 k1 k2) := by
        intro F
        -- Move i2 past j1, j2, k1, k2
        have h1 : ∀ i1, (finSum 8 fun i2 => finSum 8 fun j1 => finSum 8 fun j2 =>
            finSum 8 fun k1 => finSum 8 fun k2 => F i1 i2 j1 j2 k1 k2) =
            (finSum 8 fun j1 => finSum 8 fun j2 => finSum 8 fun k1 =>
             finSum 8 fun k2 => finSum 8 fun i2 => F i1 i2 j1 j2 k1 k2) := by
          intro i1
          rw [finSum_swap_nat 8 8]
          refine finSum_congr (fun j1 => ?_)
          rw [finSum_swap_nat 8 8]
          refine finSum_congr (fun j2 => ?_)
          rw [finSum_swap_nat 8 8]
          refine finSum_congr (fun k1 => ?_)
          exact finSum_swap_nat 8 8 _
        rw [finSum_congr h1]
        -- Move i1 past j1, j2, k1, k2
        rw [finSum_swap_nat 8 8]
        refine finSum_congr (fun j1 => ?_)
        rw [finSum_swap_nat 8 8]
        refine finSum_congr (fun j2 => ?_)
        rw [finSum_swap_nat 8 8]
        refine finSum_congr (fun k1 => ?_)
        exact finSum_swap_nat 8 8 _
      rw [hswap2]
      refine finSum_congr (fun j1 => finSum_congr (fun j2 => ?_))
      unfold innerSumM
      refine finSum_congr (fun k1 => finSum_congr (fun k2 => ?_))
      rw [← pairCountV_eq_fast]
      refine finSum_congr (fun i1 => finSum_congr (fun i2 => ?_))
      have hiff :
          ((vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ +
            spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩ +
            spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩ = 0) ∧
           (vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ +
            spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩ +
            spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩ = 0) ∧
           (vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ +
            spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩ +
            spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩ = 0) ∧
           (vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ +
            spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩ +
            spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩ = 0)) ↔
          (vec8Weight i1 ⟨0, by omega⟩ + vec8Weight i2 ⟨0, by omega⟩ =
            -(spin8PlusWeight j1 ⟨0, by omega⟩ + spin8PlusWeight j2 ⟨0, by omega⟩ +
              spin8MinusWeight k1 ⟨0, by omega⟩ + spin8MinusWeight k2 ⟨0, by omega⟩) ∧
           vec8Weight i1 ⟨1, by omega⟩ + vec8Weight i2 ⟨1, by omega⟩ =
            -(spin8PlusWeight j1 ⟨1, by omega⟩ + spin8PlusWeight j2 ⟨1, by omega⟩ +
              spin8MinusWeight k1 ⟨1, by omega⟩ + spin8MinusWeight k2 ⟨1, by omega⟩) ∧
           vec8Weight i1 ⟨2, by omega⟩ + vec8Weight i2 ⟨2, by omega⟩ =
            -(spin8PlusWeight j1 ⟨2, by omega⟩ + spin8PlusWeight j2 ⟨2, by omega⟩ +
              spin8MinusWeight k1 ⟨2, by omega⟩ + spin8MinusWeight k2 ⟨2, by omega⟩) ∧
           vec8Weight i1 ⟨3, by omega⟩ + vec8Weight i2 ⟨3, by omega⟩ =
            -(spin8PlusWeight j1 ⟨3, by omega⟩ + spin8PlusWeight j2 ⟨3, by omega⟩ +
              spin8MinusWeight k1 ⟨3, by omega⟩ + spin8MinusWeight k2 ⟨3, by omega⟩)) := by omega
      exact if_congr hiff rfl rfl
    rw [hstep1]
    rw [finSum_congr (fun j1 => finSum_congr (fun j2 => innerSumM_eq_orbit j1 j2))]
    rfl
  exact ⟨hval, by omega⟩

end Part4_D4TensorObstruction

end OMA.P_mo_127478

theorem OMA.solution : type_of% @OMA.S_mo_127478.main :=
  ⟨OMA.P_mo_127478.part1a_typeA,
   OMA.P_mo_127478.part1b_nakajimaA2,
   OMA.P_mo_127478.part1c_lift,
   OMA.P_mo_127478.part1d_multA2,
   ⟨OMA.P_mo_127478.d4_cartan_inv, OMA.P_mo_127478.part2_single_frame_obstruction⟩,
   OMA.P_mo_127478.part3_D4_unique,
   OMA.P_mo_127478.part4_multD4⟩
