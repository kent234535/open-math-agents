/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_481967

/-!
# Proof for `mo-481967`: Signature vs. Commensurability with Non-Orientable Orbifolds

Purely constructive first-principles proof (zero `Classical.choice`, zero extra imports beyond
`OMAStatements.S_mo_481967`).
-/

namespace OMA.P_mo_481967

open OMA.S_mo_481967

/-! ## Section 1: Finite Sums over `Fin m` -/

private theorem finSum_congr {m : Nat} {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

private theorem finSum_zero (m : Nat) : finSum (fun _ : Fin m => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, Int.add_zero]

private theorem finSum_add {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSum_neg {m : Nat} (f : Fin m → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

private theorem finSum_mul_left {m : Nat} (a : Int) (f : Fin m → Int) :
    finSum (fun i => a * f i) = a * finSum f := by
  induction m with
  | zero => exact (Int.mul_zero a).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem finSum_mul_right {m : Nat} (f : Fin m → Int) (a : Int) :
    finSum (fun i => f i * a) = finSum f * a := by
  induction m with
  | zero => exact (Int.zero_mul a).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem finSum_nonneg {m : Nat} {f : Fin m → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

private theorem finSum_eq_zero_of_nonneg {m : Nat} {f : Fin m → Int}
    (h : ∀ i, 0 ≤ f i) (h0 : finSum f = 0) : ∀ i, f i = 0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum] at h0
    have h1 : 0 ≤ finSum (fun i : Fin m => f i.castSucc) := finSum_nonneg (fun i => h i.castSucc)
    have h2 : 0 ≤ f ⟨m, Nat.lt_succ_self m⟩ := h ⟨m, Nat.lt_succ_self m⟩
    have hsum0 : finSum (fun i : Fin m => f i.castSucc) = 0 := by omega
    have hlast0 : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
    intro i
    by_cases hi : i.1 < m
    · exact ih (fun j => h j.castSucc) hsum0 ⟨i.1, hi⟩
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
      rw [heq]
      exact hlast0

private def skipIdx {k : Nat} (j₀ : Fin (k + 1)) (t : Fin k) : Fin (k + 1) :=
  if t.1 < j₀.1 then
    ⟨t.1, Nat.lt_trans t.2 (Nat.lt_succ_self k)⟩
  else
    ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩

private theorem finSum_skipIdx {k : Nat} (j₀ : Fin (k + 1)) (f : Fin (k + 1) → Int) :
    finSum f = f j₀ + finSum (fun t : Fin k => f (skipIdx j₀ t)) := by
  induction k with
  | zero =>
    have hj : j₀ = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by dsimp only; omega)
    rw [hj]
    simp only [finSum]
    omega
  | succ k ih =>
    by_cases hlast : j₀.1 = k + 1
    · have hj : j₀ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
      rw [hj]
      have hcongr :
          finSum (fun t : Fin (k + 1) => f (skipIdx ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ t)) =
          finSum (fun t : Fin (k + 1) => f t.castSucc) := by
        apply finSum_congr
        intro t
        simp only [skipIdx, if_pos t.2]
        rfl
      rw [hcongr]
      change finSum (fun t : Fin (k + 1) => f t.castSucc) + f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
        f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + finSum (fun t : Fin (k + 1) => f t.castSucc)
      omega
    · have hjlt : j₀.1 < k + 1 := by omega
      let j₀' : Fin (k + 1) := ⟨j₀.1, hjlt⟩
      have hj_eq : j₀ = j₀'.castSucc := Fin.ext rfl
      rw [hj_eq]
      change finSum (fun t : Fin (k + 1) => f t.castSucc) + f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
        f j₀'.castSucc +
          (finSum (fun t : Fin k => f (skipIdx j₀'.castSucc t.castSucc)) +
            f (skipIdx j₀'.castSucc ⟨k, Nat.lt_succ_self k⟩))
      have hih := ih j₀' (fun t => f t.castSucc)
      have hskip_last :
          skipIdx j₀'.castSucc ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
        apply Fin.ext
        have hnot : ¬ k < j₀'.1 := by omega
        dsimp only [skipIdx]
        rw [Fin.val_castSucc, if_neg hnot]
      have hskip_prev :
          finSum (fun t : Fin k => f (skipIdx j₀'.castSucc t.castSucc)) =
          finSum (fun t : Fin k => f (skipIdx j₀' t).castSucc) := by
        apply finSum_congr
        intro t
        apply congrArg f
        apply Fin.ext
        dsimp only [skipIdx]
        by_cases h : t.1 < j₀'.1
        · simp only [Fin.val_castSucc, h, ↓reduceIte]
        · simp only [Fin.val_castSucc, h, ↓reduceIte]
      rw [hskip_last, hskip_prev, hih]
      omega

private theorem finSum_split_add {p q : Nat} (f : Fin (p + q) → Int) :
    finSum f =
      finSum (fun a : Fin p => f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩) +
      finSum (fun b : Fin q => f ⟨p + b.1, Nat.add_lt_add_left b.2 p⟩) := by
  induction q with
  | zero =>
    simp only [finSum, Int.add_zero]
    rfl
  | succ q ih =>
    change finSum (fun i : Fin (p + q) => f i.castSucc) + f ⟨p + q, Nat.lt_succ_self (p + q)⟩ =
      finSum (fun a : Fin p => f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p (q + 1))⟩) +
        (finSum (fun b : Fin q => f ⟨p + b.1, Nat.add_lt_add_left b.castSucc.2 p⟩) +
          f ⟨p + q, Nat.lt_succ_self (p + q)⟩)
    rw [ih (fun i => f i.castSucc)]
    have h1 :
        finSum (fun a : Fin p => f (⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩ : Fin (p + q)).castSucc) =
        finSum (fun a : Fin p => f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p (q + 1))⟩) :=
      finSum_congr fun _ => rfl
    have h2 :
        finSum (fun b : Fin q => f (⟨p + b.1, Nat.add_lt_add_left b.2 p⟩ : Fin (p + q)).castSucc) =
        finSum (fun b : Fin q => f ⟨p + b.1, Nat.add_lt_add_left b.castSucc.2 p⟩) :=
      finSum_congr fun _ => rfl
    rw [h1, h2]
    omega

/-! ## Section 2: Constructive Cross-Multiplied Gaussian Elimination over `Int` -/

private theorem exists_nonzero_or_all_zero {n : Nat} (f : Fin n → Int) :
    (∃ j, f j ≠ 0) ∨ (∀ j, f j = 0) := by
  induction n with
  | zero => exact Or.inr fun j => Fin.elim0 j
  | succ n ih =>
    by_cases hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0
    · rcases ih (fun i => f i.castSucc) with ⟨j, hj⟩ | hall
      · exact Or.inl ⟨j.castSucc, hj⟩
      · refine Or.inr fun j => ?_
        by_cases hj : j.1 < n
        · exact hall ⟨j.1, hj⟩
        · have heq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]
          exact hlast
    · exact Or.inl ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩

private theorem lin_dep_succ :
    ∀ (m : Nat) (v : Fin (m + 1) → Fin m → Int),
      ∃ c : Fin (m + 1) → Int,
        (∃ j, c j ≠ 0) ∧ ∀ i, finSum (fun j => c j * v j i) = 0 := by
  intro m
  induction m with
  | zero =>
    intro v
    exact ⟨fun _ => 1, ⟨⟨0, Nat.lt_succ_self 0⟩, by decide⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro v
    let lastI : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    rcases exists_nonzero_or_all_zero (fun j : Fin (m + 2) => v j lastI) with ⟨j₀, hj₀⟩ | hall
    · let a : Int := v j₀ lastI
      let w : Fin (m + 1) → Fin m → Int := fun t i =>
        a * v (skipIdx j₀ t) i.castSucc - v (skipIdx j₀ t) lastI * v j₀ i.castSucc
      obtain ⟨c', ⟨t₀, ht₀⟩, hw⟩ := ih w
      let c0 : Int := -finSum (fun t : Fin (m + 1) => c' t * v (skipIdx j₀ t) lastI)
      let c : Fin (m + 2) → Int := fun j =>
        if hlt : j.1 < j₀.1 then
          a * c' ⟨j.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₀.2)⟩
        else if heq : j.1 = j₀.1 then
          c0
        else
          a * c' ⟨j.1 - 1, by omega⟩
      have hc_j₀ : c j₀ = c0 := by
        simp only [c, Nat.lt_irrefl, ↓reduceDIte]
      have hc_skip : ∀ t : Fin (m + 1), c (skipIdx j₀ t) = a * c' t := by
        intro t
        simp only [skipIdx, c]
        by_cases hlt : t.1 < j₀.1
        · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        · have hnotlt : ¬ t.1 + 1 < j₀.1 := by omega
          have hne : t.1 + 1 ≠ j₀.1 := by omega
          simp only [hlt, ↓reduceIte, hnotlt, ↓reduceDIte, hne, Nat.add_sub_cancel]
      refine ⟨c, ⟨skipIdx j₀ t₀, ?_⟩, ?_⟩
      · rw [hc_skip t₀]
        exact Int.mul_ne_zero hj₀ ht₀
      · intro i
        rw [finSum_skipIdx j₀]
        rw [hc_j₀]
        have hrest :
            finSum (fun t : Fin (m + 1) => c (skipIdx j₀ t) * v (skipIdx j₀ t) i) =
            finSum (fun t : Fin (m + 1) => a * c' t * v (skipIdx j₀ t) i) :=
          finSum_congr fun t => by rw [hc_skip t]
        rw [hrest]
        by_cases hi : i.1 < m
        · let i' : Fin m := ⟨i.1, hi⟩
          have hi_eq : i = i'.castSucc := Fin.ext rfl
          rw [hi_eq]
          have h1 :
              c0 * v j₀ i'.castSucc =
              finSum (fun t : Fin (m + 1) => -(c' t * v (skipIdx j₀ t) lastI * v j₀ i'.castSucc)) := by
            simp only [c0]
            rw [Int.neg_mul, ← finSum_mul_right, ← finSum_neg]
          rw [h1, ← finSum_add]
          have hterm :
              finSum (fun t : Fin (m + 1) =>
                -(c' t * v (skipIdx j₀ t) lastI * v j₀ i'.castSucc) +
                a * c' t * v (skipIdx j₀ t) i'.castSucc) =
              finSum (fun t : Fin (m + 1) => c' t * w t i') := by
            apply finSum_congr
            intro t
            simp only [w]
            rw [Int.mul_sub]
            have h1' : a * c' t * v (skipIdx j₀ t) i'.castSucc =
                c' t * (a * v (skipIdx j₀ t) i'.castSucc) := by
              rw [Int.mul_comm a (c' t), Int.mul_assoc]
            have h2' : c' t * v (skipIdx j₀ t) lastI * v j₀ i'.castSucc =
                c' t * (v (skipIdx j₀ t) lastI * v j₀ i'.castSucc) :=
              Int.mul_assoc _ _ _
            rw [h1', h2']
            omega
          rw [hterm]
          exact hw i'
        · have hi_eq : i = lastI := Fin.ext (by dsimp only [lastI]; omega)
          rw [hi_eq]
          have h2 :
              finSum (fun t : Fin (m + 1) => a * c' t * v (skipIdx j₀ t) lastI) =
              a * finSum (fun t : Fin (m + 1) => c' t * v (skipIdx j₀ t) lastI) := by
            rw [← finSum_mul_left]
            exact finSum_congr fun t => Int.mul_assoc _ _ _
          rw [h2]
          simp only [c0, a]
          rw [Int.neg_mul, Int.mul_comm (finSum _)]
          omega
    · obtain ⟨c', ⟨j₀, hj₀⟩, hc'⟩ := ih (fun j i => v j.castSucc i.castSucc)
      let c : Fin (m + 2) → Int := fun j =>
        if h : j.1 < m + 1 then c' ⟨j.1, h⟩ else 0
      refine ⟨c, ⟨j₀.castSucc, ?_⟩, ?_⟩
      · dsimp only [c]
        rw [Fin.val_castSucc, dif_pos j₀.2]
        exact hj₀
      · intro i
        change finSum (fun j : Fin (m + 1) => c j.castSucc * v j.castSucc i) +
            c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ * v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ i = 0
        have hclast : c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = 0 := by
          dsimp only [c]
          rw [dif_neg (Nat.lt_irrefl (m + 1))]
        rw [hclast, Int.zero_mul, Int.add_zero]
        have hcongr :
            finSum (fun j : Fin (m + 1) => c j.castSucc * v j.castSucc i) =
            finSum (fun j : Fin (m + 1) => c' j * v j.castSucc i) :=
          finSum_congr fun j => by
            dsimp only [c]
            rw [Fin.val_castSucc, dif_pos j.2]
        rw [hcongr]
        by_cases hi : i.1 < m
        · exact hc' ⟨i.1, hi⟩
        · have hi_eq : i = lastI := Fin.ext (by dsimp only [lastI]; omega)
          rw [hi_eq]
          have h0 : finSum (fun j : Fin (m + 1) => c' j * v j.castSucc lastI) =
              finSum (fun _ : Fin (m + 1) => (0 : Int)) :=
            finSum_congr fun j => by rw [hall j.castSucc, Int.mul_zero]
          rw [h0]
          exact finSum_zero (m + 1)

private theorem lin_dep_gt {m k : Nat} (hmk : m < k) (v : Fin k → Fin m → Int) :
    ∃ c : Fin k → Int,
      (∃ j, c j ≠ 0) ∧ ∀ i, finSum (fun j => c j * v j i) = 0 := by
  have hm1 : m + 1 ≤ k := hmk
  obtain ⟨c', ⟨j₀, hj₀⟩, hc'⟩ :=
    lin_dep_succ m (fun j i => v ⟨j.1, Nat.lt_of_lt_of_le j.2 hm1⟩ i)
  let c : Fin k → Int := fun j =>
    if h : j.1 < m + 1 then c' ⟨j.1, h⟩ else 0
  refine ⟨c, ⟨⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 hm1⟩, ?_⟩, ?_⟩
  · simp only [c, dif_pos j₀.2]
    exact hj₀
  · intro i
    have hsplit : ∀ (r : Nat) (hr : m + 1 + r = k),
        finSum (fun j : Fin k => c j * v j i) =
        finSum (fun j : Fin (m + 1) => c' j * v ⟨j.1, Nat.lt_of_lt_of_le j.2 hm1⟩ i) := by
      intro r hr
      subst hr
      rw [finSum_split_add]
      have hleft :
          finSum (fun a : Fin (m + 1) =>
            c ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right (m + 1) r)⟩ *
              v ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right (m + 1) r)⟩ i) =
          finSum (fun a : Fin (m + 1) =>
            c' a * v ⟨a.1, Nat.lt_of_lt_of_le a.2 hm1⟩ i) :=
        finSum_congr fun a => by simp only [c, dif_pos a.2]
      have hright :
          finSum (fun b : Fin r =>
            c ⟨m + 1 + b.1, Nat.add_lt_add_left b.2 (m + 1)⟩ *
              v ⟨m + 1 + b.1, Nat.add_lt_add_left b.2 (m + 1)⟩ i) = 0 := by
        have h0 :
            finSum (fun b : Fin r =>
              c ⟨m + 1 + b.1, Nat.add_lt_add_left b.2 (m + 1)⟩ *
                v ⟨m + 1 + b.1, Nat.add_lt_add_left b.2 (m + 1)⟩ i) =
            finSum (fun _ : Fin r => (0 : Int)) :=
          finSum_congr fun b => by
            have hnot : ¬ m + 1 + b.1 < m + 1 := by omega
            simp only [c, dif_neg hnot, Int.zero_mul]
        rw [h0]
        exact finSum_zero r
      rw [hleft, hright, Int.add_zero]
    rw [hsplit (k - (m + 1)) (Nat.add_sub_cancel' hm1)]
    exact hc' i

/-! ## Section 3: Filtered Index Lists and Sylvester Inertia Obstruction -/

private def filterIdx : {m : Nat} → (Fin m → Bool) → List (Fin m)
  | 0, _ => []
  | _ + 1, P =>
    let rest := (filterIdx (fun i => P i.castSucc)).map Fin.castSucc
    if P ⟨_, Nat.lt_succ_self _⟩ then rest ++ [⟨_, Nat.lt_succ_self _⟩] else rest

private theorem filterIdx_length {m : Nat} (P : Fin m → Bool) :
    (filterIdx P).length = countFin P := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [filterIdx, countFin]
    split
    · rw [List.length_append, List.length_map, List.length_singleton, ih]
    · rw [List.length_map, ih, Nat.add_zero]

private theorem filterIdx_sat {m : Nat} (P : Fin m → Bool) :
    ∀ x ∈ filterIdx P, P x = true := by
  induction m with
  | zero => intro x hx; cases hx
  | succ m ih =>
    intro x hx
    simp only [filterIdx] at hx
    by_cases hlast : P ⟨m, Nat.lt_succ_self m⟩ = true
    · rw [if_pos hlast] at hx
      rcases List.mem_append.mp hx with hmem | hsing
      · rcases List.mem_map.mp hmem with ⟨y, hy, rfl⟩
        exact ih (fun i => P i.castSucc) y hy
      · rw [List.mem_singleton.mp hsing]
        exact hlast
    · rw [if_neg hlast] at hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact ih (fun i => P i.castSucc) y hy

private theorem filterIdx_lt_of_lt {m : Nat} (P : Fin m → Bool) :
    ∀ (a b : Nat) (ha : a < (filterIdx P).length) (hb : b < (filterIdx P).length),
      a < b → ((filterIdx P)[a]'ha).1 < ((filterIdx P)[b]'hb).1 := by
  induction m with
  | zero => intro a _ ha; cases ha
  | succ m ih =>
    intro a b ha hb hab
    simp only [filterIdx] at ha hb ⊢
    by_cases hlast : P ⟨m, Nat.lt_succ_self m⟩ = true
    · simp only [if_pos hlast] at ha hb ⊢
      rw [List.length_append, List.length_singleton] at ha hb
      have ha_lt : a < ((filterIdx (fun i : Fin m => P i.castSucc)).map Fin.castSucc).length := by
        omega
      rw [List.getElem_append_left ha_lt]
      by_cases hb_lt : b < ((filterIdx (fun i : Fin m => P i.castSucc)).map Fin.castSucc).length
      · rw [List.getElem_append_left hb_lt]
        have ha' : a < (filterIdx (fun i : Fin m => P i.castSucc)).length := by
          simpa using ha_lt
        have hb' : b < (filterIdx (fun i : Fin m => P i.castSucc)).length := by
          simpa using hb_lt
        simpa [Fin.castSucc] using ih (fun i => P i.castSucc) a b ha' hb' hab
      · have hb_eq : b = ((filterIdx (fun i : Fin m => P i.castSucc)).map Fin.castSucc).length := by
          omega
        rw [List.getElem_append_right (Nat.le_of_eq hb_eq.symm)]
        have hzero :
            b - ((filterIdx (fun i : Fin m => P i.castSucc)).map Fin.castSucc).length = 0 := by
          omega
        simp only [hzero, List.getElem_singleton]
        simp [Fin.castSucc]
    · simp only [if_neg hlast] at ha hb ⊢
      have ha' : a < (filterIdx (fun i : Fin m => P i.castSucc)).length := by simpa using ha
      have hb' : b < (filterIdx (fun i : Fin m => P i.castSucc)).length := by simpa using hb
      simpa [Fin.castSucc] using ih (fun i => P i.castSucc) a b ha' hb' hab

private theorem filterIdx_inj {m : Nat} (P : Fin m → Bool)
    (a b : Fin (countFin P)) :
    (filterIdx P)[a.1]'(by rw [filterIdx_length]; exact a.2) =
      (filterIdx P)[b.1]'(by rw [filterIdx_length]; exact b.2) → a = b := by
  intro heq
  apply Fin.ext
  rcases Nat.lt_trichotomy a.1 b.1 with hlt | hEq | hgt
  · have h := filterIdx_lt_of_lt P a.1 b.1
      (by rw [filterIdx_length]; exact a.2) (by rw [filterIdx_length]; exact b.2) hlt
    rw [heq] at h
    exact False.elim (Nat.lt_irrefl _ h)
  · exact hEq
  · have h := filterIdx_lt_of_lt P b.1 a.1
      (by rw [filterIdx_length]; exact b.2) (by rw [filterIdx_length]; exact a.2) hgt
    rw [heq] at h
    exact False.elim (Nat.lt_irrefl _ h)

private theorem countFin_compl {m : Nat} (P : Fin m → Bool) :
    countFin P + countFin (fun i => !P i) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [countFin]
    have hih := ih (fun i => P i.castSucc)
    by_cases h : P ⟨m, Nat.lt_succ_self m⟩ = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hf : P ⟨m, Nat.lt_succ_self m⟩ = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      omega

private def basisVec {m : Nat} (i : Fin m) : Fin m → Int :=
  fun j => if j = i then 1 else 0

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hx' : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hx' hx'

private theorem finSum_basis_eval {m k : Nat} (idx : Fin k → Fin m)
    (hinj : ∀ a b, idx a = idx b → a = b) (c : Fin k → Int) (a : Fin k) :
    finSum (fun t : Fin k => c t * basisVec (idx t) (idx a)) = c a := by
  cases k with
  | zero => exact Fin.elim0 a
  | succ k' =>
    rw [finSum_skipIdx a]
    have hself : c a * basisVec (idx a) (idx a) = c a := by
      simp only [basisVec, ↓reduceIte, Int.mul_one]
    have hrest0 :
        finSum (fun t : Fin k' => c (skipIdx a t) * basisVec (idx (skipIdx a t)) (idx a)) =
        finSum (fun _ : Fin k' => (0 : Int)) := by
      apply finSum_congr
      intro t
      have hne_idx : skipIdx a t ≠ a := by
        intro hEq
        have hval := congrArg Fin.val hEq
        simp only [skipIdx] at hval
        split at hval <;> dsimp only at hval <;> omega
      have hne_pos : idx a ≠ idx (skipIdx a t) := fun hEq =>
        hne_idx (hinj (skipIdx a t) a hEq.symm)
      simp only [basisVec, if_neg hne_pos, Int.mul_zero]
    rw [hself, hrest0, finSum_zero, Int.add_zero]

private theorem oriRev_map_finSum {m k : Nat} {d : Fin m → Int} (T : OriRevIsometry d)
    (c : Fin k → Int) (v : Fin k → Fin m → Int) (i : Fin m) :
    T.toFun (fun j => finSum (fun a : Fin k => c a * v a j)) i =
      finSum (fun a : Fin k => c a * T.toFun (v a) i) := by
  induction k with
  | zero =>
    simp only [finSum]
    exact congrFun T.map_zero i
  | succ k ih =>
    simp only [finSum]
    rw [T.map_add, T.map_smul, ih (fun a => c a.castSucc) (fun a => v a.castSucc)]

private theorem quadForm_neg_vec {m : Nat} (d : Fin m → Int) (w : Fin m → Int) :
    quadForm d (fun i => -w i) = quadForm d w := by
  apply finSum_congr
  intro i
  rw [Int.neg_mul_neg]

private theorem posCount_le_negCount {m : Nat} (d : Fin m → Int) (T : OriRevIsometry d) :
    posCount d ≤ negCount d := by
  by_cases hle : posCount d ≤ negCount d
  · exact hle
  · exfalso
    let Ppos : Fin m → Bool := fun i => decide (0 < d i)
    let Pnneg : Fin m → Bool := fun i => decide (0 ≤ d i)
    have hcompl : negCount d + countFin Pnneg = m := by
      have h1 := countFin_compl (fun i => decide (d i < 0))
      have h2 : countFin (fun i => !decide (d i < 0)) = countFin Pnneg := by
        have hfn : (fun i : Fin m => !decide (d i < 0)) = Pnneg := by
          funext i
          simp only [Pnneg]
          by_cases hlt : d i < 0
          · have hnot : ¬ 0 ≤ d i := by omega
            simp only [decide_eq_true hlt, decide_eq_false hnot, Bool.not_true]
          · have hge : 0 ≤ d i := by omega
            simp only [decide_eq_false hlt, decide_eq_true hge, Bool.not_false]
        rw [hfn]
      rw [h2] at h1
      exact h1
    let p : Nat := posCount d
    let q : Nat := countFin Pnneg
    have hmk : m < p + q := by
      change m < posCount d + countFin Pnneg
      omega
    let posIdx : Fin p → Fin m := fun a =>
      (filterIdx Ppos)[a.1]'(by rw [filterIdx_length]; exact a.2)
    let nnegIdx : Fin q → Fin m := fun b =>
      (filterIdx Pnneg)[b.1]'(by rw [filterIdx_length]; exact b.2)
    let vecs : Fin (p + q) → Fin m → Int := fun j =>
      if h : j.1 < p then
        T.toFun (basisVec (posIdx ⟨j.1, h⟩))
      else
        basisVec (nnegIdx ⟨j.1 - p, by omega⟩)
    obtain ⟨c, ⟨j₀, hj₀⟩, hlin⟩ := lin_dep_gt hmk vecs
    let cPos : Fin p → Int := fun a => c ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩
    let cNneg : Fin q → Int := fun b => c ⟨p + b.1, Nat.add_lt_add_left b.2 p⟩
    let u : Fin m → Int := fun i => finSum (fun a : Fin p => cPos a * basisVec (posIdx a) i)
    let w : Fin m → Int := fun i => finSum (fun b : Fin q => cNneg b * basisVec (nnegIdx b) i)
    have hTu_eq : ∀ i : Fin m, T.toFun u i = -w i := by
      intro i
      have hi := hlin i
      rw [finSum_split_add] at hi
      have hleft :
          finSum (fun a : Fin p =>
            c ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩ *
              vecs ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_add_right p q)⟩ i) =
          T.toFun u i := by
        rw [oriRev_map_finSum T cPos (fun a => basisVec (posIdx a)) i]
        apply finSum_congr
        intro a
        simp only [vecs, cPos, dif_pos a.2]
      have hright :
          finSum (fun b : Fin q =>
            c ⟨p + b.1, Nat.add_lt_add_left b.2 p⟩ *
              vecs ⟨p + b.1, Nat.add_lt_add_left b.2 p⟩ i) = w i := by
        apply finSum_congr
        intro b
        have hnot : ¬ p + b.1 < p := by omega
        simp only [vecs, cNneg, dif_neg hnot, Nat.add_sub_cancel_left]
      rw [hleft, hright] at hi
      omega
    have hTu_fn : T.toFun u = fun i => -w i := funext hTu_eq
    have hquad_sum : quadForm d u + quadForm d w = 0 := by
      have h1 := T.rev_quad u
      rw [hTu_fn, quadForm_neg_vec] at h1
      omega
    have hu_supp : ∀ i : Fin m, u i ≠ 0 → 0 < d i := by
      intro i hui
      by_cases hpos : 0 < d i
      · exact hpos
      · exfalso
        apply hui
        have h0 : u i = finSum (fun _ : Fin p => (0 : Int)) := by
          apply finSum_congr
          intro a
          have ha_pos : 0 < d (posIdx a) := by
            have hmem : posIdx a ∈ filterIdx Ppos := List.getElem_mem _
            exact of_decide_eq_true (filterIdx_sat Ppos (posIdx a) hmem)
          have hne : i ≠ posIdx a := fun heq => hpos (heq ▸ ha_pos)
          simp only [basisVec, if_neg hne, Int.mul_zero]
        rw [h0]
        exact finSum_zero p
    have hw_supp : ∀ i : Fin m, w i ≠ 0 → 0 ≤ d i := by
      intro i hwi
      by_cases hnneg : 0 ≤ d i
      · exact hnneg
      · exfalso
        apply hwi
        have h0 : w i = finSum (fun _ : Fin q => (0 : Int)) := by
          apply finSum_congr
          intro b
          have hb_nneg : 0 ≤ d (nnegIdx b) := by
            have hmem : nnegIdx b ∈ filterIdx Pnneg := List.getElem_mem _
            exact of_decide_eq_true (filterIdx_sat Pnneg (nnegIdx b) hmem)
          have hne : i ≠ nnegIdx b := fun heq => hnneg (heq ▸ hb_nneg)
          simp only [basisVec, if_neg hne, Int.mul_zero]
        rw [h0]
        exact finSum_zero q
    have hu_term_nonneg : ∀ i : Fin m, 0 ≤ d i * (u i * u i) := by
      intro i
      by_cases hui : u i = 0
      · rw [hui, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
      · exact Int.mul_nonneg (Int.le_of_lt (hu_supp i hui)) (int_sq_nonneg (u i))
    have hw_term_nonneg : ∀ i : Fin m, 0 ≤ d i * (w i * w i) := by
      intro i
      by_cases hwi : w i = 0
      · rw [hwi, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
      · exact Int.mul_nonneg (hw_supp i hwi) (int_sq_nonneg (w i))
    have hqu_nonneg : 0 ≤ quadForm d u := finSum_nonneg hu_term_nonneg
    have hqw_nonneg : 0 ≤ quadForm d w := finSum_nonneg hw_term_nonneg
    have hqu0 : quadForm d u = 0 := by omega
    have hu_zero : ∀ i : Fin m, u i = 0 := by
      intro i
      have hterm0 := finSum_eq_zero_of_nonneg hu_term_nonneg hqu0 i
      by_cases hui : u i = 0
      · exact hui
      · exfalso
        have hd_pos : 0 < d i := hu_supp i hui
        have hne_d : d i ≠ 0 := by omega
        have hsq_ne : u i * u i ≠ 0 := Int.mul_ne_zero hui hui
        exact Int.mul_ne_zero hne_d hsq_ne hterm0
    have hw_zero : ∀ i : Fin m, w i = 0 := by
      intro i
      have hu_fn : u = fun _ => 0 := funext hu_zero
      have hTu0 : T.toFun u i = 0 := by rw [hu_fn, T.map_zero]
      have hneg := hTu_eq i
      omega
    have hcPos_zero : ∀ a : Fin p, cPos a = 0 := by
      intro a
      rw [← finSum_basis_eval posIdx (filterIdx_inj Ppos) cPos a]
      exact hu_zero (posIdx a)
    have hcNneg_zero : ∀ b : Fin q, cNneg b = 0 := by
      intro b
      rw [← finSum_basis_eval nnegIdx (filterIdx_inj Pnneg) cNneg b]
      exact hw_zero (nnegIdx b)
    by_cases hjlt : j₀.1 < p
    · exact hj₀ (hcPos_zero ⟨j₀.1, hjlt⟩)
    · have hj_eq : j₀ = (⟨p + (j₀.1 - p), by omega⟩ : Fin (p + q)) :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hjlt)).symm
      rw [hj_eq] at hj₀
      exact hj₀ (hcNneg_zero ⟨j₀.1 - p, by omega⟩)

private theorem signature_zero_of_oriRev {m : Nat} (d : Fin m → Int) (T : OriRevIsometry d) :
    signature d = 0 := by
  have h1 : posCount d ≤ negCount d := posCount_le_negCount d T
  let d' : Fin m → Int := fun i => -d i
  let T' : OriRevIsometry d' := {
    toFun := T.toFun
    map_zero := T.map_zero
    map_add := T.map_add
    map_smul := T.map_smul
    inj := T.inj
    rev_quad := fun v => by
      have hneg : ∀ w : Fin m → Int, quadForm d' w = -quadForm d w := fun w => by
        simp only [quadForm, d']
        rw [← finSum_neg]
        exact finSum_congr fun i => Int.neg_mul (d i) (w i * w i)
      rw [hneg (T.toFun v), hneg v, T.rev_quad v]
  }
  have h2 : posCount d' ≤ negCount d' := posCount_le_negCount d' T'
  have hpos_d' : posCount d' = negCount d := by
    have hfn : (fun i : Fin m => decide (0 < -d i)) = (fun i : Fin m => decide (d i < 0)) := by
      funext i
      by_cases hlt : d i < 0
      · have hpos : 0 < -d i := by omega
        simp only [decide_eq_true hlt, decide_eq_true hpos]
      · have hnot : ¬ 0 < -d i := by omega
        simp only [decide_eq_false hlt, decide_eq_false hnot]
    simp only [posCount, negCount, d', hfn]
  have hneg_d' : negCount d' = posCount d := by
    have hfn : (fun i : Fin m => decide (-d i < 0)) = (fun i : Fin m => decide (0 < d i)) := by
      funext i
      by_cases hlt : 0 < d i
      · have hneg : -d i < 0 := by omega
        simp only [decide_eq_true hlt, decide_eq_true hneg]
      · have hnot : ¬ -d i < 0 := by omega
        simp only [decide_eq_false hlt, decide_eq_false hnot]
    simp only [posCount, negCount, d', hfn]
  rw [hpos_d', hneg_d'] at h2
  have heq : posCount d = negCount d := Nat.le_antisymm h1 h2
  simp only [signature, heq]
  omega

/-! ## Section 4: Commensurability and Explicit Counterexample in Dimension 8 -/

private theorem int_mul_eq_zero_iff_right {d : Nat} (hd : 0 < d) (x : Int) :
    (d : Int) * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hd0 | hx0
    · omega
    · exact hx0
  · intro h
    rw [h, Int.mul_zero]

private theorem commensurable_zero_iff (M₁ M₂ : Manifold8Data)
    (hcomm : IsCommensurable M₁ M₂) :
    (M₁.sig = 0 ↔ M₂.sig = 0) ∧
    (M₁.p1sq = 0 ↔ M₂.p1sq = 0) ∧
    (M₁.p2 = 0 ↔ M₂.p2 = 0) := by
  rcases hcomm with ⟨M', d₁, d₂, ⟨hd₁, hp1₁, hp2₁, hsig₁⟩, ⟨hd₂, hp1₂, hp2₂, hsig₂⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← int_mul_eq_zero_iff_right hd₁ M₁.sig, ← hsig₁, hsig₂,
        int_mul_eq_zero_iff_right hd₂ M₂.sig]
  · rw [← int_mul_eq_zero_iff_right hd₁ M₁.p1sq, ← hp1₁, hp1₂,
        int_mul_eq_zero_iff_right hd₂ M₂.p1sq]
  · rw [← int_mul_eq_zero_iff_right hd₁ M₁.p2, ← hp2₁, hp2₂,
        int_mul_eq_zero_iff_right hd₂ M₂.p2]

private theorem nonOrientable_commensurable_vanishes (M : Manifold8Data)
    (hno : IsCommensurableWithNonOrientable M) :
    M.sig = 0 ∧ M.p1sq = 0 ∧ M.p2 = 0 := by
  rcases hno with ⟨M', d, ⟨hd, hp1, hp2, hsig⟩, hrev⟩
  have hsig' : M'.sig = -M'.sig := congrArg Manifold8Data.sig hrev
  have hp1' : M'.p1sq = -M'.p1sq := congrArg Manifold8Data.p1sq hrev
  have hp2' : M'.p2 = -M'.p2 := congrArg Manifold8Data.p2 hrev
  have hsig0 : M'.sig = 0 := by omega
  have hp10 : M'.p1sq = 0 := by omega
  have hp20 : M'.p2 = 0 := by omega
  rw [hsig] at hsig0
  rw [hp1] at hp10
  rw [hp2] at hp20
  exact ⟨(int_mul_eq_zero_iff_right hd M.sig).mp hsig0,
    (int_mul_eq_zero_iff_right hd M.p1sq).mp hp10,
    (int_mul_eq_zero_iff_right hd M.p2).mp hp20⟩

end OMA.P_mo_481967

theorem OMA.solution : type_of% @OMA.S_mo_481967.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m d ⟨T⟩
    exact OMA.P_mo_481967.signature_zero_of_oriRev d T
  · exact ⟨OMA.P_mo_481967.commensurable_zero_iff,
      OMA.P_mo_481967.nonOrientable_commensurable_vanishes⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨by decide, by decide, by decide, ?_⟩
      intro hno
      have h := (OMA.P_mo_481967.nonOrientable_commensurable_vanishes _ hno).2.2
      exact absurd h (by decide)
    · intro M _ hp2 hno
      exact hp2 (OMA.P_mo_481967.nonOrientable_commensurable_vanishes M hno).2.2
