/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_101538

/-!
# Proof for `mo-101538`: Period Matrices for Real Riemann Surfaces

Purely constructive first-principles proof (zero `Classical.choice`, zero extra imports beyond
`OMAStatements.S_mo_101538`).
-/

namespace OMA.P_mo_101538

open OMA.S_mo_101538

/-! ## Section 1: Finite Sums and Integer Matrix Algebra -/

private theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt f = finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSumInt_zero (n : Nat) : finSumInt (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih, Int.add_zero]

private theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSumInt_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    finSumInt (fun i => a * f i) = a * finSumInt f := by
  induction n with
  | zero => exact (Int.mul_zero a).symm
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (a : Int) :
    finSumInt (fun i => f i * a) = finSumInt f * a := by
  induction n with
  | zero => exact (Int.zero_mul a).symm
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSumInt_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt (fun i => finSumInt fun j => f i j) =
      finSumInt (fun j => finSumInt fun i => f i j) := by
  induction m with
  | zero =>
    simp only [finSumInt]
    exact (finSumInt_zero n).symm
  | succ m ih =>
    simp only [finSumInt]
    rw [ih (fun i j => f i.castSucc j), ← finSumInt_add]

private theorem finSumInt_single {n : Nat} (k₀ : Fin n) (f : Fin n → Int)
    (h : ∀ k, k ≠ k₀ → f k = 0) :
    finSumInt f = f k₀ := by
  induction n with
  | zero => exact Fin.elim0 k₀
  | succ n ih =>
    simp only [finSumInt]
    by_cases hlast : k₀.1 = n
    · have hk : k₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [hk]
      have hprev : finSumInt (fun i : Fin n => f i.castSucc) = 0 := by
        rw [finSumInt_congr (fun i => h i.castSucc (by
          intro hEq
          have hv := congrArg Fin.val hEq
          simp only [Fin.val_castSucc] at hv
          have hi := i.2
          omega))]
        exact finSumInt_zero n
      rw [hprev, Int.zero_add]
    · have hklt : k₀.1 < n := by omega
      let k₀' : Fin n := ⟨k₀.1, hklt⟩
      have hk_eq : k₀ = k₀'.castSucc := Fin.ext rfl
      rw [hk_eq]
      have hlast0 : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply h
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp only [k₀', Fin.castSucc] at hv
        omega
      rw [hlast0, Int.add_zero]
      exact ih k₀' (fun i => f i.castSucc) (fun i hne => h i.castSucc (fun hEq =>
        hne (Fin.ext (by
          have hv := congrArg Fin.val hEq
          dsimp only [Fin.castSucc] at hv
          exact hv))))

private theorem finSumInt_split {p q : Nat} (f : Fin (p + q) → Int) :
    finSumInt f =
      finSumInt (fun a : Fin p => f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩) +
      finSumInt (fun b : Fin q => f ⟨p + b.1, Nat.add_lt_add_left b.2 p⟩) := by
  induction q with
  | zero =>
    simp only [finSumInt, Int.add_zero]
    rfl
  | succ q ih =>
    change finSumInt (fun i : Fin (p + q) => f i.castSucc) + f ⟨p + q, Nat.lt_succ_self (p + q)⟩ =
      finSumInt (fun a : Fin p => f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p (q + 1))⟩) +
        (finSumInt (fun b : Fin q => f ⟨p + b.1, Nat.add_lt_add_left b.castSucc.2 p⟩) +
          f ⟨p + q, Nat.lt_succ_self (p + q)⟩)
    rw [ih (fun i => f i.castSucc)]
    have h1 :
        finSumInt (fun a : Fin p => f (⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩ : Fin (p + q)).castSucc) =
        finSumInt (fun a : Fin p => f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p (q + 1))⟩) :=
      finSumInt_congr fun _ => rfl
    have h2 :
        finSumInt (fun b : Fin q => f (⟨p + b.1, Nat.add_lt_add_left b.2 p⟩ : Fin (p + q)).castSucc) =
        finSumInt (fun b : Fin q => f ⟨p + b.1, Nat.add_lt_add_left b.castSucc.2 p⟩) :=
      finSumInt_congr fun _ => rfl
    rw [h1, h2]
    omega

private theorem matMul_assoc {n : Nat} (A B C : Mat n Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 :
      finSumInt (fun k => (finSumInt fun l => A i l * B l k) * C k j) =
      finSumInt (fun k => finSumInt fun l => A i l * (B l k * C k j)) := by
    apply finSumInt_congr
    intro k
    rw [← finSumInt_mul_right]
    exact finSumInt_congr fun l => Int.mul_assoc (A i l) (B l k) (C k j)
  rw [h1, finSumInt_comm]
  apply finSumInt_congr
  intro l
  rw [finSumInt_mul_left]

private theorem matMul_id_left {n : Nat} (A : Mat n Int) : matMul (matId n) A = A := by
  funext i j
  simp only [matMul]
  rw [finSumInt_single i]
  · simp only [matId, ↓reduceIte, Int.one_mul]
  · intro k hne
    have hne' : i ≠ k := fun h => hne h.symm
    simp only [matId, if_neg hne', Int.zero_mul]

private theorem matMul_id_right {n : Nat} (A : Mat n Int) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul]
  rw [finSumInt_single j]
  · simp only [matId, ↓reduceIte, Int.mul_one]
  · intro k hne
    simp only [matId, if_neg hne, Int.mul_zero]

private theorem matTranspose_mul {n : Nat} (A B : Mat n Int) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  simp only [matTranspose, matMul]
  exact finSumInt_congr fun k => Int.mul_comm (A j k) (B k i)

private theorem matTranspose_id (n : Nat) : matTranspose (matId n) = matId n := by
  funext i j
  simp only [matTranspose, matId]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]
  · have h' : j ≠ i := fun hEq => h hEq.symm
    simp only [if_neg h, if_neg h']

/-! ## Section 2: Involution and Anti-Symplectic Characterization of `M_H` -/

private theorem realInvMat_sq {g : Nat} (H : Mat g Int) :
    matMul (realInvMat H) (realInvMat H) = matId (g + g) := by
  funext i j
  simp only [matMul, matId]
  by_cases hi : i.1 < g
  · by_cases hj : j.1 < g
    · rw [finSumInt_single i]
      · simp only [realInvMat, dif_pos hi, dif_pos hj, ↓reduceIte, Int.one_mul]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp only [if_neg hne, if_neg hij]
      · intro k hne
        by_cases hk : k.1 < g
        · have hne' : i.1 ≠ k.1 := fun h => hne (Fin.ext h.symm)
          simp only [realInvMat, dif_pos hi, dif_pos hk, if_neg hne', Int.zero_mul]
        · simp only [realInvMat, dif_neg hk, if_pos hj, Int.mul_zero]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hij, finSumInt_split]
      have hleft :
          finSumInt (fun a : Fin g =>
            realInvMat H i ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right g g)⟩ *
            realInvMat H ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right g g)⟩ j) =
          H ⟨i.1, hi⟩ ⟨j.1 - g, by omega⟩ := by
        rw [finSumInt_single ⟨i.1, hi⟩]
        · simp only [realInvMat, dif_pos hi, dif_neg hj, ↓reduceIte, Int.one_mul]
        · intro a hne
          have hne' : i.1 ≠ a.1 := fun h => hne (Fin.ext h.symm)
          simp only [realInvMat, dif_pos hi, dif_pos a.2, if_neg hne', Int.zero_mul]
      have hright :
          finSumInt (fun b : Fin g =>
            realInvMat H i ⟨g + b.1, Nat.add_lt_add_left b.2 g⟩ *
            realInvMat H ⟨g + b.1, Nat.add_lt_add_left b.2 g⟩ j) =
          -H ⟨i.1, hi⟩ ⟨j.1 - g, by omega⟩ := by
        have hjb : j.1 - g < g := by omega
        rw [finSumInt_single ⟨j.1 - g, hjb⟩]
        · have heq : g + (j.1 - g) = j.1 := by omega
          simp only [realInvMat, dif_pos hi, heq, dif_neg hj, if_neg hj, ↓reduceIte,
            Int.mul_neg, Int.mul_one]
        · intro b hne
          have hnot : ¬ g + b.1 < g := by omega
          have hne' : g + b.1 ≠ j.1 := by
            intro h
            apply hne
            apply Fin.ext
            dsimp only
            omega
          simp only [realInvMat, dif_neg hnot, if_neg hj, if_neg hne', Int.mul_zero]
      rw [hleft, hright]
      omega
  · by_cases hj : j.1 < g
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hij]
      have h0 :
          finSumInt (fun k : Fin (g + g) => realInvMat H i k * realInvMat H k j) =
          finSumInt (fun _ : Fin (g + g) => (0 : Int)) := by
        apply finSumInt_congr
        intro k
        by_cases hk : k.1 < g
        · simp only [realInvMat, dif_neg hi, if_pos hk, Int.zero_mul]
        · simp only [realInvMat, dif_neg hk, if_pos hj, Int.mul_zero]
      rw [h0]
      exact finSumInt_zero (g + g)
    · rw [finSumInt_single i]
      · simp only [realInvMat, dif_neg hi, if_neg hi, if_neg hj, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; decide
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp only [if_neg hne, if_neg hij, Int.mul_zero]
      · intro k hne
        by_cases hk : k.1 < g
        · simp only [realInvMat, dif_neg hi, if_pos hk, Int.zero_mul]
        · have hne' : i.1 ≠ k.1 := fun h => hne (Fin.ext h.symm)
          simp only [realInvMat, dif_neg hi, if_neg hk, if_neg hne', Int.zero_mul]

private theorem realInvMat_transpose_mul_sympJ {g : Nat} (H : Mat g Int) (i j : Fin (g + g)) :
    matMul (matTranspose (realInvMat H)) (sympJ g) i j =
      if hi : i.1 < g then
        if j.1 < g then 0 else if i.1 = j.1 - g then 1 else 0
      else
        if hj : j.1 < g then
          if i.1 - g = j.1 then 1 else 0
        else
          H ⟨j.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩ := by
  simp only [matMul, matTranspose]
  by_cases hi : i.1 < g
  · rw [dif_pos hi]
    by_cases hj : j.1 < g
    · rw [if_pos hj]
      have h0 :
          finSumInt (fun k : Fin (g + g) => realInvMat H k i * sympJ g k j) =
          finSumInt (fun _ : Fin (g + g) => (0 : Int)) := by
        apply finSumInt_congr
        intro k
        by_cases hk : k.1 < g
        · simp only [sympJ, if_pos hk, if_pos hj, Int.mul_zero]
        · simp only [realInvMat, dif_neg hk, if_pos hi, Int.zero_mul]
      rw [h0]
      exact finSumInt_zero (g + g)
    · rw [if_neg hj]
      rw [finSumInt_single i]
      · simp only [realInvMat, sympJ, dif_pos hi, if_pos hi, if_neg hj, ↓reduceIte, Int.one_mul]
      · intro k hne
        by_cases hk : k.1 < g
        · have hne' : k.1 ≠ i.1 := fun h => hne (Fin.ext h)
          simp only [realInvMat, dif_pos hk, dif_pos hi, if_neg hne', Int.zero_mul]
        · simp only [realInvMat, dif_neg hk, if_pos hi, Int.zero_mul]
  · rw [dif_neg hi]
    by_cases hj : j.1 < g
    · rw [dif_pos hj]
      rw [finSumInt_single i]
      · simp only [realInvMat, sympJ, dif_neg hi, if_neg hi, if_pos hj, ↓reduceIte]
        by_cases heq : i.1 - g = j.1
        · simp only [if_pos heq]; decide
        · simp only [if_neg heq, Int.mul_zero]
      · intro k hne
        by_cases hk : k.1 < g
        · simp only [sympJ, if_pos hk, if_pos hj, Int.mul_zero]
        · have hne' : k.1 ≠ i.1 := fun h => hne (Fin.ext h)
          simp only [realInvMat, dif_neg hk, if_neg hi, if_neg hne', Int.zero_mul]
    · rw [dif_neg hj]
      have hjl : j.1 - g < g := by omega
      let k₀ : Fin (g + g) := ⟨j.1 - g, Nat.lt_of_lt_of_le hjl (Nat.le_add_right g g)⟩
      rw [finSumInt_single k₀]
      · simp only [realInvMat, sympJ, k₀, dif_pos hjl, dif_neg hi, if_pos hjl, if_neg hj,
          ↓reduceIte, Int.mul_one]
      · intro k hne
        by_cases hk : k.1 < g
        · have hne' : k.1 ≠ j.1 - g := fun h => hne (Fin.ext h)
          simp only [sympJ, if_pos hk, if_neg hj, if_neg hne', Int.mul_zero]
        · simp only [sympJ, if_neg hk, if_neg hj, Int.mul_zero]

private theorem realInvMat_antiSymp_entry {g : Nat} (H : Mat g Int) (i j : Fin (g + g)) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) i j =
      if hi : i.1 < g then
        if j.1 < g then 0 else if i.1 = j.1 - g then -1 else 0
      else
        if hj : j.1 < g then
          if i.1 - g = j.1 then 1 else 0
        else
          H ⟨i.1 - g, by omega⟩ ⟨j.1 - g, by omega⟩ -
            H ⟨j.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩ := by
  change finSumInt (fun k =>
      matMul (matTranspose (realInvMat H)) (sympJ g) i k * realInvMat H k j) = _
  have hrew :
      finSumInt (fun k =>
        matMul (matTranspose (realInvMat H)) (sympJ g) i k * realInvMat H k j) =
      finSumInt (fun k =>
        (if hi : i.1 < g then
          if k.1 < g then 0 else if i.1 = k.1 - g then 1 else 0
        else
          if hk : k.1 < g then
            if i.1 - g = k.1 then 1 else 0
          else
            H ⟨k.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩) * realInvMat H k j) :=
    finSumInt_congr fun k => by rw [realInvMat_transpose_mul_sympJ]
  rw [hrew]
  by_cases hi : i.1 < g
  · rw [dif_pos hi]
    by_cases hj : j.1 < g
    · rw [if_pos hj]
      have h0 :
          finSumInt (fun k : Fin (g + g) =>
            (if hi' : i.1 < g then
              if k.1 < g then 0 else if i.1 = k.1 - g then 1 else 0
            else
              if hk : k.1 < g then
                if i.1 - g = k.1 then 1 else 0
              else
                H ⟨k.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩) * realInvMat H k j) =
          finSumInt (fun _ : Fin (g + g) => (0 : Int)) := by
        apply finSumInt_congr
        intro k
        rw [dif_pos hi]
        by_cases hk : k.1 < g
        · simp only [if_pos hk, Int.zero_mul]
        · simp only [realInvMat, dif_neg hk, if_pos hj, Int.mul_zero]
      rw [h0]
      exact finSumInt_zero (g + g)
    · rw [if_neg hj]
      let k₀ : Fin (g + g) := ⟨g + i.1, Nat.add_lt_add_left hi g⟩
      rw [finSumInt_single k₀]
      · have hnot : ¬ g + i.1 < g := by omega
        have hsub : g + i.1 - g = i.1 := by omega
        simp only [k₀, realInvMat, dif_pos hi, dif_neg hnot, if_neg hnot, if_neg hj, hsub,
          ↓reduceIte, Int.one_mul]
        by_cases heq : i.1 = j.1 - g
        · have heq' : g + i.1 = j.1 := by omega
          simp only [if_pos heq, if_pos heq']
        · have hne' : g + i.1 ≠ j.1 := by omega
          simp only [if_neg heq, if_neg hne']
      · intro k hne
        rw [dif_pos hi]
        by_cases hk : k.1 < g
        · simp only [if_pos hk, Int.zero_mul]
        · have hne' : i.1 ≠ k.1 - g := by
            intro h
            apply hne
            apply Fin.ext
            dsimp only [k₀]
            omega
          simp only [if_neg hk, if_neg hne', Int.zero_mul]
  · rw [dif_neg hi]
    by_cases hj : j.1 < g
    · rw [dif_pos hj]
      have hil : i.1 - g < g := by omega
      let k₀ : Fin (g + g) := ⟨i.1 - g, Nat.lt_of_lt_of_le hil (Nat.le_add_right g g)⟩
      rw [finSumInt_single k₀]
      · simp only [k₀, realInvMat, dif_neg hi, dif_pos hil, dif_pos hj, ↓reduceIte, Int.one_mul]
      · intro k hne
        rw [dif_neg hi]
        by_cases hk : k.1 < g
        · have hne' : i.1 - g ≠ k.1 := fun h => hne (Fin.ext h.symm)
          simp only [dif_pos hk, if_neg hne', Int.zero_mul]
        · simp only [realInvMat, dif_neg hk, if_pos hj, Int.mul_zero]
    · rw [dif_neg hj, finSumInt_split]
      have hleft :
          finSumInt (fun a : Fin g =>
            (if hi' : i.1 < g then
              if a.1 < g then 0 else if i.1 = a.1 - g then 1 else 0
            else
              if hk : a.1 < g then
                if i.1 - g = a.1 then 1 else 0
              else
                H ⟨a.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩) *
            realInvMat H ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right g g)⟩ j) =
          H ⟨i.1 - g, by omega⟩ ⟨j.1 - g, by omega⟩ := by
        have hil : i.1 - g < g := by omega
        rw [finSumInt_single ⟨i.1 - g, hil⟩]
        · simp only [realInvMat, dif_neg hi, dif_pos hil, dif_neg hj, ↓reduceIte, Int.one_mul]
        · intro a hne
          have hne' : i.1 - g ≠ a.1 := fun h => hne (Fin.ext h.symm)
          simp only [dif_neg hi, dif_pos a.2, if_neg hne', Int.zero_mul]
      have hright :
          finSumInt (fun b : Fin g =>
            (if hi' : i.1 < g then
              if g + b.1 < g then 0 else if i.1 = g + b.1 - g then 1 else 0
            else
              if hk : g + b.1 < g then
                if i.1 - g = g + b.1 then 1 else 0
              else
                H ⟨g + b.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩) *
            realInvMat H ⟨g + b.1, Nat.add_lt_add_left b.2 g⟩ j) =
          -H ⟨j.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩ := by
        have hjl : j.1 - g < g := by omega
        rw [finSumInt_single ⟨j.1 - g, hjl⟩]
        · have heq : g + (j.1 - g) = j.1 := by omega
          simp only [realInvMat, dif_neg hi, heq, dif_neg hj, if_neg hj, ↓reduceIte,
            Int.mul_neg, Int.mul_one]
        · intro b hne
          have hnot : ¬ g + b.1 < g := by omega
          have hne' : g + b.1 ≠ j.1 := by
            intro h
            apply hne
            apply Fin.ext
            dsimp only
            omega
          simp only [realInvMat, dif_neg hnot, if_neg hj, if_neg hne', Int.mul_zero]
      rw [hleft, hright]
      omega

private theorem realInvMat_antiSymp_iff {g : Nat} (H : Mat g Int) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) =
      matNeg (sympJ g) ↔ IsSymmetric H := by
  constructor
  · intro h a b
    have hfun := congrFun (congrFun h ⟨g + a.1, Nat.add_lt_add_left a.2 g⟩)
      ⟨g + b.1, Nat.add_lt_add_left b.2 g⟩
    rw [realInvMat_antiSymp_entry] at hfun
    have ha : ¬ g + a.1 < g := by omega
    have hb : ¬ g + b.1 < g := by omega
    have hsubA : g + a.1 - g = a.1 := by omega
    have hsubB : g + b.1 - g = b.1 := by omega
    simp only [dif_neg ha, dif_neg hb, matNeg, sympJ, if_neg ha, if_neg hb, hsubA, hsubB,
      Fin.eta] at hfun
    omega
  · intro hsym
    funext i j
    rw [realInvMat_antiSymp_entry]
    simp only [matNeg, sympJ]
    by_cases hi : i.1 < g
    · rw [dif_pos hi, if_pos hi]
      by_cases hj : j.1 < g
      · simp only [if_pos hj]; decide
      · rw [if_neg hj, if_neg hj]
        by_cases heq : i.1 = j.1 - g
        · simp only [if_pos heq]
        · simp only [if_neg heq]; decide
    · rw [dif_neg hi, if_neg hi]
      by_cases hj : j.1 < g
      · rw [dif_pos hj, if_pos hj]
        by_cases heq : i.1 - g = j.1
        · simp only [if_pos heq]; decide
        · simp only [if_neg heq]; decide
      · rw [dif_neg hj, if_neg hj]
        have hEq := hsym ⟨i.1 - g, by omega⟩ ⟨j.1 - g, by omega⟩
        omega

/-! ## Section 3: Real Period Matrix Equation Over Any Field with `2 ≠ 0` -/

private theorem two_cast_mul {k : Type} [Field k] (x : k) :
    ((2 : Int) : k) * x = x + x := by
  have h2 : ((2 : Int) : k) = 1 + 1 := by
    have h2a : ((2 : Int) : k) = ((2 : Nat) : k) := AddGroupWithOne.intCast_ofNat 2
    have h2b : ((2 : Nat) : k) = ((1 : Nat) : k) + 1 := AddMonoidWithOne.natCast_succ 1
    have h1b : ((1 : Nat) : k) = ((0 : Nat) : k) + 1 := AddMonoidWithOne.natCast_succ 0
    have h0b : ((0 : Nat) : k) = 0 := AddMonoidWithOne.natCast_zero
    rw [h2a, h2b, h1b, h0b, zero_add]
  rw [h2, add_mul, one_mul]

private theorem realPeriod_iff_two_mul {g : Nat} {k : Type} [Field k]
    (H : Mat g Int) (Z : ComplexMat g k) :
    IsRealPeriodFor H Z ↔ ∀ i j, ((2 : Int) : k) * Z.re i j = (H i j : k) := by
  constructor
  · intro h i j
    have hij := h i j
    rw [two_cast_mul]
    calc
      Z.re i j + Z.re i j = Z.re i j + (-Z.re i j + (H i j : k)) := by rw [← hij]
      _ = (Z.re i j + -Z.re i j) + (H i j : k) := (add_assoc _ _ _).symm
      _ = 0 + (H i j : k) := by rw [add_neg_cancel]
      _ = (H i j : k) := zero_add _
  · intro h i j
    have hij := h i j
    rw [two_cast_mul] at hij
    calc
      Z.re i j = 0 + Z.re i j := (zero_add _).symm
      _ = (-Z.re i j + Z.re i j) + Z.re i j := by rw [neg_add_cancel]
      _ = -Z.re i j + (Z.re i j + Z.re i j) := add_assoc _ _ _
      _ = -Z.re i j + (H i j : k) := by rw [hij]

private theorem realPeriod_zero_iff_purelyImag {g : Nat} {k : Type} [Field k]
    (h2 : ((2 : Int) : k) ≠ 0) (Z : ComplexMat g k) :
    IsRealPeriodFor (matZero g) Z ↔ IsPurelyImaginary Z := by
  rw [realPeriod_iff_two_mul]
  have h0 : ((0 : Int) : k) = 0 :=
    (AddGroupWithOne.intCast_ofNat 0).trans AddMonoidWithOne.natCast_zero
  constructor
  · intro h i j
    have hij := h i j
    simp only [matZero, h0] at hij
    have hmul := congrArg (fun t => t * ((2 : Int) : k)⁻¹) hij
    rw [mul_comm ((2 : Int) : k) (Z.re i j), mul_assoc, mul_inv_cancel₀ h2, mul_one,
      zero_mul] at hmul
    exact hmul
  · intro h i j
    simp only [matZero, h0, h i j, mul_zero]

/-! ## Section 4: Parity Invariance Under `GL_g(ℤ) × Sym_g(ℤ)` and Counterexamples -/

private theorem finSumInt_even {n : Nat} {f : Fin n → Int} (h : ∀ i, ∃ m : Int, f i = 2 * m) :
    ∃ m : Int, finSumInt f = 2 * m := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨m₁, hm₁⟩ := ih (fun i => h i.castSucc)
    obtain ⟨m₂, hm₂⟩ := h ⟨n, Nat.lt_succ_self n⟩
    refine ⟨m₁ + m₂, ?_⟩
    simp only [finSumInt]
    rw [hm₁, hm₂]
    omega

private theorem isEvenMat_mul_left {g : Nat} (A H : Mat g Int) (hH : IsEvenMat H) :
    IsEvenMat (matMul A H) := by
  intro i j
  apply finSumInt_even
  intro k
  obtain ⟨m, hm⟩ := hH k j
  refine ⟨A i k * m, ?_⟩
  rw [hm]
  have h1 : A i k * (2 * m) = (A i k * 2) * m := (Int.mul_assoc _ _ _).symm
  have h2 : A i k * 2 = 2 * A i k := Int.mul_comm _ _
  rw [h1, h2, Int.mul_assoc]

private theorem isEvenMat_mul_right {g : Nat} (H B : Mat g Int) (hH : IsEvenMat H) :
    IsEvenMat (matMul H B) := by
  intro i j
  apply finSumInt_even
  intro k
  obtain ⟨m, hm⟩ := hH i k
  refine ⟨m * B k j, ?_⟩
  rw [hm, Int.mul_assoc]

private theorem isEvenMat_sympAct_iff {g : Nat} (A B H : Mat g Int) (hA : IsGLInt A) :
    IsEvenMat (sympAct A B H) ↔ IsEvenMat H := by
  constructor
  · intro hAct
    have hAHA : IsEvenMat (matMul (matMul A H) (matTranspose A)) := by
      intro i j
      obtain ⟨m, hm⟩ := hAct i j
      refine ⟨m - B i j, ?_⟩
      simp only [sympAct, matAdd, matScale] at hm
      omega
    obtain ⟨Ainv, hL, _⟩ := hA
    have hrecover :
        matMul (matMul Ainv (matMul (matMul A H) (matTranspose A))) (matTranspose Ainv) = H := by
      have hT : matMul (matTranspose A) (matTranspose Ainv) = matId g := by
        rw [← matTranspose_mul, hL, matTranspose_id]
      rw [← matMul_assoc Ainv (matMul A H) (matTranspose A),
          ← matMul_assoc Ainv A H, hL, matMul_id_left,
          matMul_assoc H (matTranspose A) (matTranspose Ainv), hT, matMul_id_right]
    rw [← hrecover]
    exact isEvenMat_mul_right _ _ (isEvenMat_mul_left _ _ hAHA)
  · intro hH i j
    have h1 := isEvenMat_mul_right _ (matTranspose A) (isEvenMat_mul_left A H hH) i j
    obtain ⟨m, hm⟩ := h1
    refine ⟨m + B i j, ?_⟩
    simp only [sympAct, matAdd, matScale]
    rw [hm]
    omega

private theorem shift_to_zero_iff {g : Nat} (H : Mat g Int) :
    (∃ B : Mat g Int, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
      (IsSymmetric H ∧ IsEvenMat H) := by
  constructor
  · rintro ⟨B, hBsym, hzero⟩
    have hId : matMul (matMul (matId g) H) (matTranspose (matId g)) = H := by
      rw [matMul_id_left, matTranspose_id, matMul_id_right]
    have hrel : ∀ i j, H i j + 2 * B i j = 0 := by
      intro i j
      have hij := congrFun (congrFun hzero i) j
      simp only [sympAct, hId, matAdd, matScale, matZero] at hij
      exact hij
    refine ⟨?_, ?_⟩
    · intro i j
      have h1 := hrel i j
      have h2 := hrel j i
      have h3 := hBsym i j
      omega
    · intro i j
      refine ⟨-B i j, ?_⟩
      have h1 := hrel i j
      omega
  · rintro ⟨hHsym, hHeven⟩
    let B : Mat g Int := fun i j => -(H i j / 2)
    refine ⟨B, ?_, ?_⟩
    · intro i j
      simp only [B, hHsym i j]
    · have hId : matMul (matMul (matId g) H) (matTranspose (matId g)) = H := by
        rw [matMul_id_left, matTranspose_id, matMul_id_right]
      funext i j
      simp only [sympAct, hId, matAdd, matScale, matZero, B]
      obtain ⟨m, hm⟩ := hHeven i j
      omega

private theorem rhombicH1_counterexample :
    IsSymmetric rhombicH1 ∧
      ∀ A B : Mat 1 Int, IsGLInt A → sympAct A B rhombicH1 ≠ matZero 1 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro A B hA hEq
  have heven_zero : IsEvenMat (matZero 1) := fun _ _ => ⟨0, rfl⟩
  rw [← hEq] at heven_zero
  have heven1 : IsEvenMat rhombicH1 := (isEvenMat_sympAct_iff A B rhombicH1 hA).mp heven_zero
  obtain ⟨m, hm⟩ := heven1 ⟨0, Nat.lt_succ_self 0⟩ ⟨0, Nat.lt_succ_self 0⟩
  simp only [rhombicH1] at hm
  omega

private theorem nonDividingH2_counterexample :
    IsSymmetric nonDividingH2 ∧
      ∀ A B : Mat 2 Int, IsGLInt A → sympAct A B nonDividingH2 ≠ matZero 2 := by
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [nonDividingH2]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte]
    · have h' : j ≠ i := fun hEq => h hEq.symm
      simp only [if_neg h, if_neg h']
  · intro A B hA hEq
    have heven_zero : IsEvenMat (matZero 2) := fun _ _ => ⟨0, rfl⟩
    rw [← hEq] at heven_zero
    have heven2 : IsEvenMat nonDividingH2 :=
      (isEvenMat_sympAct_iff A B nonDividingH2 hA).mp heven_zero
    obtain ⟨m, hm⟩ := heven2 ⟨0, by decide⟩ ⟨1, by decide⟩
    simp only [nonDividingH2] at hm
    have hne : (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide
    rw [if_neg hne] at hm
    omega

end OMA.P_mo_101538

theorem OMA.solution : type_of% @OMA.S_mo_101538.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g H
    exact ⟨OMA.P_mo_101538.realInvMat_sq H, OMA.P_mo_101538.realInvMat_antiSymp_iff H⟩
  · intro g k _ h2
    exact ⟨OMA.P_mo_101538.realPeriod_iff_two_mul,
      OMA.P_mo_101538.realPeriod_zero_iff_purelyImag h2⟩
  · exact ⟨fun _ A B H hA => OMA.P_mo_101538.isEvenMat_sympAct_iff A B H hA,
      fun _ H => OMA.P_mo_101538.shift_to_zero_iff H⟩
  · exact ⟨OMA.P_mo_101538.rhombicH1_counterexample,
      OMA.P_mo_101538.nonDividingH2_counterexample⟩
