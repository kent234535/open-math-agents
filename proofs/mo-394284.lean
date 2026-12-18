import OMAStatements.S_mo_394284
import Mathlib.Init

/-!
# Formal Proof for mo-394284: Bialgebras from Mixed Bruhat Sheaves

Complete zero-`Classical.choice` (`[propext, Quot.sound]`) proof of `OMA.S_mo_394284.main`:
1. General characterization of anodyne horizontal and vertical contractions for all weights `n`
   via a 1D adjacent-merge identity and indicator-sum decomposition of `numPoints`.
2. Exact diagnosis of Hemelsoet's `n = 3` contradiction (`M1, M3, M4` lie in `{2, 1}` with
   2 distinct points, whereas `M2` lies in `{1, 1, 1}` with 3 distinct points).
3. Exact enumeration of the `{2, 1}` stratum in `CM_3` (precisely 8 pairwise distinct matrices).
4. Positive isomorphisms for all anodyne structure maps of `E_3(A)` in any preadditive braided
   monoidal category `V`, together with the explicit constructive counterexample `F_2[x]/(x^2)`
   in `FinVec(F_2)` proving `E_3(A)(M2)` is not isomorphic to `E_3(A)(M3)` or `E_3(A)(M4)`.
-/

open OMA.S_mo_394284

namespace OMA.P_mo_394284

/-! ## Section 1: General `finSum` Lemmas and Part (1) Anodyne Characterization -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [h 0, ih (fun i => h i.succ)]

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → Nat) (g : Fin n → Nat)
    (hfg : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) : finSum f = finSum g := by
  subst h
  exact finSum_congr hfg

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    omega

private theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih]
    omega

private theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    dsimp [finSum]
    have h0 := h 0
    have hrest := ih (fun i => h i.succ)
    omega

private theorem finSum_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (i0 : Fin n) (hlt : f i0 < g i0) :
    finSum f < finSum g := by
  induction n with
  | zero => exact i0.elim0
  | succ n ih =>
    dsimp [finSum]
    rcases i0 with ⟨i0, hi0⟩
    cases i0 with
    | zero =>
      have h0 : f 0 < g 0 := hlt
      have hrest := finSum_le (fun i : Fin n => hle i.succ)
      omega
    | succ i0' =>
      have h0 := hle 0
      have hlt' : f (Fin.succ ⟨i0', by omega⟩) < g (Fin.succ ⟨i0', by omega⟩) := hlt
      have hrest := ih (fun i => hle i.succ) ⟨i0', by omega⟩ hlt'
      omega

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [finSum]
    exact finSum_zero.symm
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i j => f i.succ j)]
    rw [← finSum_add]

private theorem finSum_ge_elem {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    f i ≤ finSum f := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    dsimp [finSum]
    rcases i with ⟨i, hi⟩
    cases i with
    | zero =>
      change f 0 ≤ f 0 + finSum (fun k : Fin n => f k.succ)
      omega
    | succ i' =>
      have h := ih (fun k => f k.succ) ⟨i', by omega⟩
      change f (Fin.succ ⟨i', by omega⟩) ≤ f 0 + finSum (fun k : Fin n => f k.succ)
      omega

private theorem finSum_const_one {n : Nat} :
    finSum (fun _ : Fin n => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    omega

private theorem finSum_ite_eq {m : Nat} (v : Nat) :
    finSum (fun k : Fin m => if v = k.val then 1 else 0) = if v < m then 1 else 0 := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    dsimp [finSum]
    cases v with
    | zero =>
      have hz : finSum (fun k : Fin m => if 0 = k.val + 1 then 1 else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun k => by simp)]
        exact finSum_zero
      rw [hz]
      rfl
    | succ v' =>
      have hsub :
          finSum (fun k : Fin m => if v' + 1 = k.val + 1 then 1 else 0) =
            finSum (fun k : Fin m => if v' = k.val then 1 else 0) :=
        finSum_congr (fun k => by
          by_cases h : v' = k.val
          · subst h; simp
          · simp [h])
      rw [hsub, ih v']
      by_cases hlt : v' < m
      · have hlt' : v' + 1 < m + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (v' + 1 < m + 1) := by omega
        simp [hlt, hlt']

private theorem entry_le_total {n : Nat} (M : ContingencyMatrix n)
    (i : Fin M.p) (j : Fin M.q) : M.entry i j ≤ n := by
  have h1 : M.entry i j ≤ finSum (fun j' => M.entry i j') :=
    finSum_ge_elem (fun j' => M.entry i j') j
  have h2 : finSum (fun j' => M.entry i j') ≤
      finSum (fun i' => finSum (fun j' => M.entry i' j')) :=
    finSum_ge_elem (fun i' => finSum (fun j' => M.entry i' j')) i
  rw [M.total_eq] at h2
  omega

private theorem sum_stratumCount_eq_numPoints {n : Nat} (M : ContingencyMatrix n) :
    finSum (fun k : Fin (n + 1) => stratumCount M k.val) = numPoints M := by
  have hstep : ∀ k : Fin (n + 1),
      stratumCount M k.val =
        finSum (fun i => finSum (fun j =>
          if k.val = 0 then 0 else if M.entry i j = k.val then 1 else 0)) := by
    intro k
    unfold stratumCount
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]
      symm
      rw [finSum_congr (g := fun _ => 0) (fun _ => finSum_zero)]
      exact finSum_zero
    · simp only [hk, ↓reduceIte]
  rw [finSum_congr hstep]
  rw [finSum_comm (fun (k : Fin (n + 1)) (i : Fin M.p) =>
    finSum (fun j => if k.val = 0 then 0 else if M.entry i j = k.val then 1 else 0))]
  unfold numPoints
  apply finSum_congr
  intro i
  rw [finSum_comm (fun (k : Fin (n + 1)) (j : Fin M.q) =>
    if k.val = 0 then 0 else if M.entry i j = k.val then 1 else 0)]
  apply finSum_congr
  intro j
  have hle : M.entry i j ≤ n := entry_le_total M i j
  by_cases hv : M.entry i j = 0
  · rw [hv]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [finSum_congr (g := fun _ => 0) (fun k => by
      by_cases hk : k.val = 0
      · simp [hk]
      · have hne : 0 ≠ k.val := by omega
        simp [hk, hne])]
    exact finSum_zero
  · have hpos : 0 < M.entry i j := by omega
    simp only [hpos, ↓reduceIte]
    have hcongr :
        finSum (fun k : Fin (n + 1) =>
          if k.val = 0 then 0 else if M.entry i j = k.val then 1 else 0) =
        finSum (fun k : Fin (n + 1) =>
          if M.entry i j = k.val then 1 else 0) :=
      finSum_congr (fun k => by
        by_cases hk : k.val = 0
        · simp [hk, hv]
        · simp [hk])
    rw [hcongr, finSum_ite_eq]
    have hlt : M.entry i j < n + 1 := by omega
    simp [hlt]

private theorem isAnodyne_imp_numPoints_eq {n : Nat} {M N : ContingencyMatrix n}
    (h : IsAnodyne M N) : numPoints M = numPoints N := by
  rw [← sum_stratumCount_eq_numPoints M, ← sum_stratumCount_eq_numPoints N]
  unfold IsAnodyne at h
  rw [h]

private def mergeVec {q : Nat} (a : Fin (q + 1) → Nat) (c : Fin q) (j : Fin q) : Nat :=
  if j.val < c.val then a ⟨j.val, by omega⟩
  else if j.val = c.val then a ⟨c.val, by omega⟩ + a ⟨c.val + 1, by omega⟩
  else a ⟨j.val + 1, by omega⟩

private theorem finSum_mergeVec {q : Nat} (w : Nat → Nat)
    (a : Fin (q + 1) → Nat) (c : Fin q) :
    finSum (fun j : Fin q => w (mergeVec a c j)) +
      w (a ⟨c.val, by omega⟩) + w (a ⟨c.val + 1, by omega⟩) =
    finSum (fun j : Fin (q + 1) => w (a j)) +
      w (a ⟨c.val, by omega⟩ + a ⟨c.val + 1, by omega⟩) := by
  induction q with
  | zero => exact c.elim0
  | succ q ih =>
    rcases c with ⟨c, hc⟩
    cases c with
    | zero =>
      dsimp [finSum, mergeVec]
      have htail :
          finSum (fun i : Fin q => w (a ⟨i.val + 1 + 1, by omega⟩)) =
          finSum (fun i : Fin q => w (a i.succ.succ)) :=
        finSum_congr (fun _ => rfl)
      rw [htail]
      omega
    | succ c' =>
      dsimp [finSum]
      have h0 : mergeVec a ⟨c' + 1, hc⟩ 0 = a 0 := by
        unfold mergeVec
        have hlt : 0 < c' + 1 := Nat.zero_lt_succ c'
        simp [hlt]
      rw [h0]
      have htail :
          finSum (fun j : Fin q => w (mergeVec a ⟨c' + 1, hc⟩ j.succ)) =
          finSum (fun j : Fin q => w (mergeVec (fun k => a k.succ) ⟨c', by omega⟩ j)) :=
        finSum_congr (fun j => by
          unfold mergeVec
          dsimp [Fin.succ]
          by_cases h1 : j.val < c'
          · have h1' : j.val + 1 < c' + 1 := by omega
            simp [h1, h1']
          · by_cases h2 : j.val = c'
            · simp [h2]
            · have h1' : ¬ (j.val + 1 < c' + 1) := by omega
              simp [h1, h2, h1'])
      rw [htail]
      have hih := ih (fun k => a k.succ) ⟨c', by omega⟩
      have hsplit : finSum (fun k : Fin (q + 1) => w (a k.succ)) =
          w (a 1) + finSum (fun i : Fin q => w (a i.succ.succ)) := rfl
      rw [hsplit] at hih
      dsimp [Fin.succ] at hih ⊢
      omega

private theorem forall_or_exists_not_fin {p : Nat} {P : Fin p → Prop}
    [∀ i, Decidable (P i)] : (∀ i, P i) ∨ ∃ i, ¬ P i := by
  induction p with
  | zero => exact Or.inl (fun i => i.elim0)
  | succ p ih =>
    by_cases h0 : P 0
    · rcases ih (P := fun i : Fin p => P i.succ) with hall | ⟨i', hi'⟩
      · refine Or.inl (fun i => ?_)
        rcases i with ⟨i, hi⟩
        cases i with
        | zero => exact h0
        | succ i' => exact hall ⟨i', by omega⟩
      · exact Or.inr ⟨i'.succ, hi'⟩
    · exact Or.inr ⟨0, h0⟩

private theorem horStep_anodyne_iff {n : Nat} (M N : ContingencyMatrix n)
    (hp : M.p = N.p) (hq : M.q = N.q + 1) (c : Fin N.q)
    (hstep : ∀ (i : Fin M.p) (j : Fin N.q),
      N.entry ⟨i.val, hp ▸ i.isLt⟩ j =
        if j.val < c.val then M.entry i ⟨j.val, by omega⟩
        else if j.val = c.val then M.entry i ⟨c.val, by omega⟩ + M.entry i ⟨c.val + 1, by omega⟩
        else M.entry i ⟨j.val + 1, by omega⟩) :
    (IsAnodyne M N ↔ HorNoCollision M c.val (by omega)) ∧
    (IsAnodyne M N ↔ numPoints M = numPoints N) := by
  have hrow_eq : ∀ (w : Nat → Nat) (i : Fin M.p),
      finSum (fun j : Fin N.q => w (N.entry ⟨i.val, hp ▸ i.isLt⟩ j)) +
        w (M.entry i ⟨c.val, by omega⟩) + w (M.entry i ⟨c.val + 1, by omega⟩) =
      finSum (fun j : Fin M.q => w (M.entry i j)) +
        w (M.entry i ⟨c.val, by omega⟩ + M.entry i ⟨c.val + 1, by omega⟩) := by
    intro w i
    let a : Fin (N.q + 1) → Nat := fun j => M.entry i ⟨j.val, hq.symm ▸ j.isLt⟩
    have hm : finSum (fun j : Fin N.q => w (N.entry ⟨i.val, hp ▸ i.isLt⟩ j)) =
        finSum (fun j : Fin N.q => w (mergeVec a c j)) :=
      finSum_congr (fun j => by
        rw [hstep i j]
        rfl)
    have ha : finSum (fun j : Fin (N.q + 1) => w (a j)) =
        finSum (fun j : Fin M.q => w (M.entry i j)) :=
      finSum_cast hq.symm (fun j => w (a j)) (fun j => w (M.entry i j)) (fun _ => rfl)
    have h1d := finSum_mergeVec w a c
    rw [← hm, ha] at h1d
    exact h1d
  have h1 : HorNoCollision M c.val (by omega) → IsAnodyne M N := by
    intro hnc
    funext k
    unfold stratumCount
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      apply finSum_cast hp
      intro i
      have hi := hrow_eq (fun x => if x = k then 1 else 0) i
      rcases hnc i with hz | hz
      · rw [hz] at hi
        have h0k : (if 0 = k then 1 else 0) = 0 := by simp [Ne.symm hk]
        simp only [h0k, Nat.zero_add] at hi
        omega
      · rw [hz] at hi
        have h0k : (if 0 = k then 1 else 0) = 0 := by simp [Ne.symm hk]
        simp only [h0k, Nat.add_zero] at hi
        omega
  have h2 : IsAnodyne M N → numPoints M = numPoints N := isAnodyne_imp_numPoints_eq
  have h3 : numPoints M = numPoints N → HorNoCollision M c.val (by omega) := by
    intro hnp
    rcases forall_or_exists_not_fin
        (P := fun i : Fin M.p => M.entry i ⟨c.val, by omega⟩ = 0 ∨ M.entry i ⟨c.val + 1, by omega⟩ = 0)
      with hnc | ⟨i0, hi0⟩
    · exact hnc
    · exfalso
      have hpos1 : 0 < M.entry i0 ⟨c.val, by omega⟩ := by omega
      have hpos2 : 0 < M.entry i0 ⟨c.val + 1, by omega⟩ := by omega
      let fN : Fin M.p → Nat := fun i => finSum (fun j : Fin N.q => if 0 < N.entry ⟨i.val, hp ▸ i.isLt⟩ j then 1 else 0)
      let fM : Fin M.p → Nat := fun i => finSum (fun j : Fin M.q => if 0 < M.entry i j then 1 else 0)
      have hle : ∀ i : Fin M.p, fN i ≤ fM i := by
        intro i
        have hi := hrow_eq (fun x => if 0 < x then 1 else 0) i
        dsimp [fN, fM]
        split at hi <;> split at hi <;> split at hi <;> omega
      have hlt0 : fN i0 < fM i0 := by
        have hi := hrow_eq (fun x => if 0 < x then 1 else 0) i0
        have hpos12 : 0 < M.entry i0 ⟨c.val, by omega⟩ + M.entry i0 ⟨c.val + 1, by omega⟩ := by omega
        dsimp [fN, fM]
        simp only [hpos1, hpos2, hpos12, ↓reduceIte] at hi
        omega
      have hsum_lt : finSum fN < finSum fM := finSum_lt hle i0 hlt0
      have hN_eq : finSum fN = numPoints N := by
        unfold numPoints
        exact finSum_cast hp fN (fun i => finSum (fun j => if 0 < N.entry i j then 1 else 0)) (fun _ => rfl)
      have hM_eq : finSum fM = numPoints M := rfl
      omega
  exact ⟨⟨fun h => h3 (h2 h), h1⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

private theorem verStep_anodyne_iff {n : Nat} (M N : ContingencyMatrix n)
    (hp : M.p = N.p + 1) (hq : M.q = N.q) (r : Fin N.p)
    (hstep : ∀ (i : Fin N.p) (j : Fin M.q),
      N.entry i ⟨j.val, hq ▸ j.isLt⟩ =
        if i.val < r.val then M.entry ⟨i.val, by omega⟩ j
        else if i.val = r.val then M.entry ⟨r.val, by omega⟩ j + M.entry ⟨r.val + 1, by omega⟩ j
        else M.entry ⟨i.val + 1, by omega⟩ j) :
    (IsAnodyne M N ↔ VerNoCollision M r.val (by omega)) ∧
    (IsAnodyne M N ↔ numPoints M = numPoints N) := by
  have hcol_eq : ∀ (w : Nat → Nat) (j : Fin M.q),
      finSum (fun i : Fin N.p => w (N.entry i ⟨j.val, hq ▸ j.isLt⟩)) +
        w (M.entry ⟨r.val, by omega⟩ j) + w (M.entry ⟨r.val + 1, by omega⟩ j) =
      finSum (fun i : Fin M.p => w (M.entry i j)) +
        w (M.entry ⟨r.val, by omega⟩ j + M.entry ⟨r.val + 1, by omega⟩ j) := by
    intro w j
    let a : Fin (N.p + 1) → Nat := fun i => M.entry ⟨i.val, hp.symm ▸ i.isLt⟩ j
    have hm : finSum (fun i : Fin N.p => w (N.entry i ⟨j.val, hq ▸ j.isLt⟩)) =
        finSum (fun i : Fin N.p => w (mergeVec a r i)) :=
      finSum_congr (fun i => by
        rw [hstep i j]
        rfl)
    have ha : finSum (fun i : Fin (N.p + 1) => w (a i)) =
        finSum (fun i : Fin M.p => w (M.entry i j)) :=
      finSum_cast hp.symm (fun i => w (a i)) (fun i => w (M.entry i j)) (fun _ => rfl)
    have h1d := finSum_mergeVec w a r
    rw [← hm, ha] at h1d
    exact h1d
  have h1 : VerNoCollision M r.val (by omega) → IsAnodyne M N := by
    intro hnc
    funext k
    unfold stratumCount
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [finSum_comm (fun i j => if M.entry i j = k then 1 else 0)]
      rw [finSum_comm (fun i j => if N.entry i j = k then 1 else 0)]
      apply finSum_cast hq
      intro j
      have hj := hcol_eq (fun x => if x = k then 1 else 0) j
      rcases hnc j with hz | hz
      · rw [hz] at hj
        have h0k : (if 0 = k then 1 else 0) = 0 := by simp [Ne.symm hk]
        simp only [h0k, Nat.zero_add] at hj
        omega
      · rw [hz] at hj
        have h0k : (if 0 = k then 1 else 0) = 0 := by simp [Ne.symm hk]
        simp only [h0k, Nat.add_zero] at hj
        omega
  have h2 : IsAnodyne M N → numPoints M = numPoints N := isAnodyne_imp_numPoints_eq
  have h3 : numPoints M = numPoints N → VerNoCollision M r.val (by omega) := by
    intro hnp
    rcases forall_or_exists_not_fin
        (P := fun j : Fin M.q => M.entry ⟨r.val, by omega⟩ j = 0 ∨ M.entry ⟨r.val + 1, by omega⟩ j = 0)
      with hnc | ⟨j0, hj0⟩
    · exact hnc
    · exfalso
      have hpos1 : 0 < M.entry ⟨r.val, by omega⟩ j0 := by omega
      have hpos2 : 0 < M.entry ⟨r.val + 1, by omega⟩ j0 := by omega
      let fN : Fin M.q → Nat := fun j => finSum (fun i : Fin N.p => if 0 < N.entry i ⟨j.val, hq ▸ j.isLt⟩ then 1 else 0)
      let fM : Fin M.q → Nat := fun j => finSum (fun i : Fin M.p => if 0 < M.entry i j then 1 else 0)
      have hle : ∀ j : Fin M.q, fN j ≤ fM j := by
        intro j
        have hj := hcol_eq (fun x => if 0 < x then 1 else 0) j
        dsimp [fN, fM]
        split at hj <;> split at hj <;> split at hj <;> omega
      have hlt0 : fN j0 < fM j0 := by
        have hj := hcol_eq (fun x => if 0 < x then 1 else 0) j0
        have hpos12 : 0 < M.entry ⟨r.val, by omega⟩ j0 + M.entry ⟨r.val + 1, by omega⟩ j0 := by omega
        dsimp [fN, fM]
        simp only [hpos1, hpos2, hpos12, ↓reduceIte] at hj
        omega
      have hsum_lt : finSum fN < finSum fM := finSum_lt hle j0 hlt0
      have hN_eq : finSum fN = numPoints N := by
        unfold numPoints
        rw [finSum_comm (fun i j => if 0 < N.entry i j then 1 else 0)]
        exact finSum_cast hq fN (fun j => finSum (fun i => if 0 < N.entry i j then 1 else 0)) (fun _ => rfl)
      have hM_eq : finSum fM = numPoints M := by
        unfold numPoints
        rw [finSum_comm (fun i j => if 0 < M.entry i j then 1 else 0)]
      omega
  exact ⟨⟨fun h => h3 (h2 h), h1⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

/-! ## Section 2: Part (2) Exact Diagnosis of the `n = 3` Fallacy -/

private theorem stratumCount_M1_eq_target (k : Nat) :
    stratumCount M1 k = if k = 1 ∨ k = 2 then 1 else 0 := by
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M1 mk2x2
    dsimp [finSum]

private theorem stratumCount_M1_swap_eq_M1 : stratumCount M1_swap = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M1_swap mk2x2
    dsimp [finSum]

private theorem stratumCount_M1_anti21_eq_M1 : stratumCount M1_anti21 = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M1_anti21 mk2x2
    dsimp [finSum]

private theorem stratumCount_M1_anti12_eq_M1 : stratumCount M1_anti12 = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M1_anti12 mk2x2
    dsimp [finSum]

private theorem stratumCount_M3_eq_M1 : stratumCount M3 = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M3 mk2x1
    dsimp [finSum]

private theorem stratumCount_M3_swap_eq_M1 : stratumCount M3_swap = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M3_swap mk2x1
    dsimp [finSum]

private theorem stratumCount_M4_eq_M1 : stratumCount M4 = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M4 mk1x2
    dsimp [finSum]

private theorem stratumCount_M4_swap_eq_M1 : stratumCount M4_swap = stratumCount M1 := by
  funext k
  rw [stratumCount_M1_eq_target]
  rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · unfold stratumCount M4_swap mk1x2
    dsimp [finSum]

private theorem part2_diagnosis :
    HorStep M1 M3 ∧ IsAnodyne M1 M3 ∧
    VerStep M1 M4 ∧ IsAnodyne M1 M4 ∧
    HorStep M2 M3 ∧ ¬ IsAnodyne M2 M3 ∧
    VerStep M2 M4 ∧ ¬ IsAnodyne M2 M4 ∧
    stratumCount M1 = stratumCount M3 ∧
    stratumCount M1 = stratumCount M4 ∧
    stratumCount M2 ≠ stratumCount M1 ∧
    numPoints M1 = 2 ∧ numPoints M3 = 2 ∧ numPoints M4 = 2 ∧ numPoints M2 = 3 := by
  have h13 : HorStep M1 M3 := by
    refine ⟨rfl, rfl, ⟨0, by decide⟩, fun i j => ?_⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp [M1, M3, mk2x2, mk2x1] at hi hj ⊢
    cases j with
    | zero =>
      cases i with
      | zero => rfl
      | succ i' => cases i' with | zero => rfl | succ _ => omega
    | succ _ => omega
  have h14 : VerStep M1 M4 := by
    refine ⟨rfl, rfl, ⟨0, by decide⟩, fun i j => ?_⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp [M1, M4, mk2x2, mk1x2] at hi hj ⊢
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' => cases j' with | zero => rfl | succ _ => omega
    | succ _ => omega
  have h23 : HorStep M2 M3 := by
    refine ⟨rfl, rfl, ⟨0, by decide⟩, fun i j => ?_⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp [M2, M3, mk2x2, mk2x1] at hi hj ⊢
    cases j with
    | zero =>
      cases i with
      | zero => rfl
      | succ i' => cases i' with | zero => rfl | succ _ => omega
    | succ _ => omega
  have h24 : VerStep M2 M4 := by
    refine ⟨rfl, rfl, ⟨0, by decide⟩, fun i j => ?_⟩
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    dsimp [M2, M4, mk2x2, mk1x2] at hi hj ⊢
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' => cases j' with | zero => rfl | succ _ => omega
    | succ _ => omega
  have ha13 : IsAnodyne M1 M3 := stratumCount_M3_eq_M1.symm
  have ha14 : IsAnodyne M1 M4 := stratumCount_M4_eq_M1.symm
  have hne21 : stratumCount M2 ≠ stratumCount M1 := by
    intro h
    have h1 := congrFun h 1
    exact absurd h1 (by decide)
  have hna23 : ¬ IsAnodyne M2 M3 := by
    intro h
    exact hne21 (h.trans stratumCount_M3_eq_M1)
  have hna24 : ¬ IsAnodyne M2 M4 := by
    intro h
    exact hne21 (h.trans stratumCount_M4_eq_M1)
  exact ⟨h13, ha13, h14, ha14, h23, hna23, h24, hna24,
    stratumCount_M3_eq_M1.symm, stratumCount_M4_eq_M1.symm, hne21,
    rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Part (3) Complete Enumeration of the `{2, 1}` Stratum in `CM_3` -/

private theorem cmEq_stratumCount {n : Nat} {M K : ContingencyMatrix n}
    (h : cmEq M K) : stratumCount M = stratumCount K := by
  rcases h with ⟨hp, hq, hent⟩
  funext k
  unfold stratumCount
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    apply finSum_cast hp
    intro i
    apply finSum_cast hq
    intro j
    rw [hent i j]

private theorem finSum_pos_indicator_ge_one {n : Nat} (f : Fin n → Nat)
    (hpos : 0 < finSum f) : 1 ≤ finSum (fun i => if 0 < f i then 1 else 0) := by
  induction n with
  | zero =>
    dsimp [finSum] at hpos
    omega
  | succ n ih =>
    dsimp [finSum] at hpos ⊢
    by_cases h0 : 0 < f 0
    · simp only [h0, ↓reduceIte]
      omega
    · have hf0 : f 0 = 0 := by omega
      have hrest : 0 < finSum (fun i : Fin n => f i.succ) := by omega
      have hih := ih (fun i => f i.succ) hrest
      omega

private theorem dim_le_numPoints {n : Nat} (M : ContingencyMatrix n) :
    M.p ≤ numPoints M ∧ M.q ≤ numPoints M := by
  constructor
  · unfold numPoints
    calc M.p = finSum (fun _ : Fin M.p => 1) := finSum_const_one.symm
      _ ≤ finSum (fun i : Fin M.p => finSum (fun j : Fin M.q => if 0 < M.entry i j then 1 else 0)) :=
        finSum_le (fun i => finSum_pos_indicator_ge_one (fun j => M.entry i j) (M.row_pos i))
  · unfold numPoints
    rw [finSum_comm (fun i j => if 0 < M.entry i j then 1 else 0)]
    calc M.q = finSum (fun _ : Fin M.q => 1) := finSum_const_one.symm
      _ ≤ finSum (fun j : Fin M.q => finSum (fun i : Fin M.p => if 0 < M.entry i j then 1 else 0)) :=
        finSum_le (fun j => finSum_pos_indicator_ge_one (fun i => M.entry i j) (M.col_pos j))

private def cmKey (M : ContingencyMatrix 3) : Nat × Nat × Nat × Nat :=
  (M.p, M.q,
   if h : 0 < M.p ∧ 0 < M.q then M.entry ⟨0, h.1⟩ ⟨0, h.2⟩ else 0,
   if h : 0 < M.p ∧ 1 < M.q then M.entry ⟨0, h.1⟩ ⟨1, h.2⟩ else 0)

private theorem cmEq_cmKey {M N : ContingencyMatrix 3} (h : cmEq M N) :
    cmKey M = cmKey N := by
  rcases h with ⟨hp, hq, hent⟩
  unfold cmKey
  refine Prod.ext hp (Prod.ext hq (Prod.ext ?_ ?_))
  · by_cases h0 : 0 < M.p ∧ 0 < M.q
    · have h0' : 0 < N.p ∧ 0 < N.q := ⟨hp ▸ h0.1, hq ▸ h0.2⟩
      simp only [h0, h0']
      exact hent ⟨0, h0.1⟩ ⟨0, h0.2⟩
    · have h0' : ¬ (0 < N.p ∧ 0 < N.q) := by omega
      simp [h0, h0']
  · by_cases h1 : 0 < M.p ∧ 1 < M.q
    · have h1' : 0 < N.p ∧ 1 < N.q := ⟨hp ▸ h1.1, hq ▸ h1.2⟩
      simp only [h1, h1']
      exact hent ⟨0, h1.1⟩ ⟨1, h1.2⟩
    · have h1' : ¬ (0 < N.p ∧ 1 < N.q) := by omega
      simp [h1, h1']

private theorem stratum21List_keys_inj :
    ∀ i j : Fin stratum21List.length,
      cmKey (stratum21List.get i) = cmKey (stratum21List.get j) → i = j := by
  decide

private theorem part3_enumeration :
    stratum21List.length = 8 ∧
    (∀ M : ContingencyMatrix 3,
      stratumCount M = stratumCount M1 ↔ ∃ K ∈ stratum21List, cmEq M K) ∧
    (∀ i j : Fin stratum21List.length,
      cmEq (stratum21List.get i) (stratum21List.get j) → i = j) := by
  refine ⟨rfl, ?_, fun i j h => stratum21List_keys_inj i j (cmEq_cmKey h)⟩
  intro M
  constructor
  · intro hsc
    have hnp : numPoints M = 2 := isAnodyne_imp_numPoints_eq hsc
    have hdim := dim_le_numPoints M
    have hp_le : M.p ≤ 2 := by omega
    have hq_le : M.q ≤ 2 := by omega
    have hp_pos : 0 < M.p := by
      by_cases hp0 : M.p = 0
      · exfalso
        rcases M with ⟨p, q, entry, rp, cp, tot⟩
        dsimp at hp0
        subst hp0
        dsimp [finSum] at tot
        omega
      · omega
    have hq_pos : 0 < M.q := by
      by_cases hq0 : M.q = 0
      · exfalso
        rcases M with ⟨p, q, entry, rp, cp, tot⟩
        dsimp at hq0
        subst hq0
        have hz : finSum (fun i : Fin p => finSum (fun j : Fin 0 => entry i j)) = 0 := by
          have h1 : finSum (fun i : Fin p => finSum (fun j : Fin 0 => entry i j)) =
              finSum (fun _ : Fin p => 0) :=
            finSum_congr (fun _ => rfl)
          rw [h1]
          exact finSum_zero
        omega
      · omega
    rcases M with ⟨p, q, entry, rp, cp, tot⟩
    dsimp at hp_le hq_le hp_pos hq_pos
    have hp_cases : p = 1 ∨ p = 2 := by omega
    have hq_cases : q = 1 ∨ q = 2 := by omega
    rcases hp_cases with hp1 | hp2 <;> rcases hq_cases with hq1 | hq2
    · subst hp1; subst hq1
      have htot : entry 0 0 = 3 := by
        have h := tot
        dsimp [finSum] at h
        omega
      have hnp' : (if 0 < entry 0 0 then 1 else 0) = 2 := by
        have h := hnp
        dsimp [numPoints, finSum] at h
        omega
      have hpos : 0 < entry 0 0 := by omega
      simp [hpos] at hnp'
    · subst hp1; subst hq2
      have htot : entry 0 0 + entry 0 1 = 3 := by
        have h := tot; dsimp [finSum] at h; omega
      have hc0 : 0 < entry 0 0 := by
        have h := cp 0; dsimp [finSum] at h; omega
      have hc1 : 0 < entry 0 1 := by
        have h := cp 1; dsimp [finSum] at h; omega
      have hab : (entry 0 0 = 2 ∧ entry 0 1 = 1) ∨ (entry 0 0 = 1 ∧ entry 0 1 = 2) := by omega
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨M4, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        dsimp at hi hj
        cases i with
        | zero =>
          cases j with
          | zero => exact ha
          | succ j' => cases j' with | zero => exact hb | succ _ => omega
        | succ _ => omega
      · refine ⟨M4_swap, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        dsimp at hi hj
        cases i with
        | zero =>
          cases j with
          | zero => exact ha
          | succ j' => cases j' with | zero => exact hb | succ _ => omega
        | succ _ => omega
    · subst hp2; subst hq1
      have htot : entry 0 0 + entry 1 0 = 3 := by
        have h := tot; dsimp [finSum] at h; omega
      have hr0 : 0 < entry 0 0 := by
        have h := rp 0; dsimp [finSum] at h; omega
      have hr1 : 0 < entry 1 0 := by
        have h := rp 1; dsimp [finSum] at h; omega
      have hab : (entry 0 0 = 2 ∧ entry 1 0 = 1) ∨ (entry 0 0 = 1 ∧ entry 1 0 = 2) := by omega
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨M3, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        dsimp at hi hj
        cases j with
        | zero =>
          cases i with
          | zero => exact ha
          | succ i' => cases i' with | zero => exact hb | succ _ => omega
        | succ _ => omega
      · refine ⟨M3_swap, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        dsimp at hi hj
        cases j with
        | zero =>
          cases i with
          | zero => exact ha
          | succ i' => cases i' with | zero => exact hb | succ _ => omega
        | succ _ => omega
    · subst hp2; subst hq2
      have htot : entry 0 0 + entry 0 1 + (entry 1 0 + entry 1 1) = 3 := by
        have h := tot; dsimp [finSum] at h; omega
      have hr0 : 0 < entry 0 0 + entry 0 1 := by
        have h := rp 0; dsimp [finSum] at h; omega
      have hr1 : 0 < entry 1 0 + entry 1 1 := by
        have h := rp 1; dsimp [finSum] at h; omega
      have hc0 : 0 < entry 0 0 + entry 1 0 := by
        have h := cp 0; dsimp [finSum] at h; omega
      have hc1 : 0 < entry 0 1 + entry 1 1 := by
        have h := cp 1; dsimp [finSum] at h; omega
      have hnp' : (if 0 < entry 0 0 then 1 else 0) + (if 0 < entry 0 1 then 1 else 0) +
          ((if 0 < entry 1 0 then 1 else 0) + (if 0 < entry 1 1 then 1 else 0)) = 2 := by
        have h := hnp; dsimp [numPoints, finSum] at h; omega
      have hcases :
          (entry 0 0 = 2 ∧ entry 0 1 = 0 ∧ entry 1 0 = 0 ∧ entry 1 1 = 1) ∨
          (entry 0 0 = 1 ∧ entry 0 1 = 0 ∧ entry 1 0 = 0 ∧ entry 1 1 = 2) ∨
          (entry 0 0 = 0 ∧ entry 0 1 = 2 ∧ entry 1 0 = 1 ∧ entry 1 1 = 0) ∨
          (entry 0 0 = 0 ∧ entry 0 1 = 1 ∧ entry 1 0 = 2 ∧ entry 1 1 = 0) := by
        by_cases ha : 0 < entry 0 0 <;> by_cases hb : 0 < entry 0 1 <;>
        by_cases hc : 0 < entry 1 0 <;> by_cases hd : 0 < entry 1 1 <;>
        · simp only [ha, hb, hc, hd, ↓reduceIte] at hnp'
          omega
      rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · refine ⟨M1, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact ha
          | succ j' => cases j' with | zero => exact hb | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => exact hc
            | succ j' => cases j' with | zero => exact hd | succ _ => omega
          | succ _ => omega
      · refine ⟨M1_swap, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact ha
          | succ j' => cases j' with | zero => exact hb | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => exact hc
            | succ j' => cases j' with | zero => exact hd | succ _ => omega
          | succ _ => omega
      · refine ⟨M1_anti21, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact ha
          | succ j' => cases j' with | zero => exact hb | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => exact hc
            | succ j' => cases j' with | zero => exact hd | succ _ => omega
          | succ _ => omega
      · refine ⟨M1_anti12, by simp [stratum21List], rfl, rfl, fun i j => ?_⟩
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact ha
          | succ j' => cases j' with | zero => exact hb | succ _ => omega
        | succ i' =>
          cases i' with
          | zero =>
            cases j with
            | zero => exact hc
            | succ j' => cases j' with | zero => exact hd | succ _ => omega
          | succ _ => omega
  · rintro ⟨K, hmem, hcm⟩
    rw [cmEq_stratumCount hcm]
    simp only [stratum21List, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact stratumCount_M1_swap_eq_M1
    · exact stratumCount_M1_anti21_eq_M1
    · exact stratumCount_M1_anti12_eq_M1
    · exact stratumCount_M3_eq_M1
    · exact stratumCount_M3_swap_eq_M1
    · exact stratumCount_M4_eq_M1
    · exact stratumCount_M4_swap_eq_M1

/-! ## Section 4: `FinVec(F_2)` and the Exterior Graded Bialgebra `F_2[x]/(x^2)` -/

private def finXorSum : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (finXorSum (fun i : Fin n => f i.succ))

private theorem finXorSum_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finXorSum f = finXorSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finXorSum]
    rw [h 0, ih (fun i => h i.succ)]

private theorem finXorSum_cast {m n : Nat} (h : m = n) (f : Fin m → Bool) (g : Fin n → Bool)
    (hfg : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) : finXorSum f = finXorSum g := by
  subst h
  exact finXorSum_congr hfg

private theorem finXorSum_false {n : Nat} : finXorSum (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finXorSum]
    rw [ih]
    rfl

private theorem finXorSum_xor {n : Nat} (f g : Fin n → Bool) :
    finXorSum (fun i => xor (f i) (g i)) = xor (finXorSum f) (finXorSum g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finXorSum]
    rw [ih]
    cases f 0 <;> cases g 0 <;>
    cases finXorSum (fun i : Fin n => f i.succ) <;>
    cases finXorSum (fun i : Fin n => g i.succ) <;> rfl

private theorem finXorSum_and_left {n : Nat} (b : Bool) (f : Fin n → Bool) :
    finXorSum (fun i => b && f i) = (b && finXorSum f) := by
  cases b with
  | false =>
    simp only [Bool.false_and]
    exact finXorSum_false
  | true =>
    simp only [Bool.true_and]

private theorem finXorSum_and_right {n : Nat} (f : Fin n → Bool) (b : Bool) :
    finXorSum (fun i => f i && b) = (finXorSum f && b) := by
  cases b with
  | false =>
    simp only [Bool.and_false]
    exact finXorSum_false
  | true =>
    simp only [Bool.and_true]

private theorem finXorSum_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    finXorSum (fun i => finXorSum (fun j => f i j)) =
      finXorSum (fun j => finXorSum (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [finXorSum]
    exact finXorSum_false.symm
  | succ m ih =>
    dsimp [finXorSum]
    rw [ih (fun i j => f i.succ j)]
    rw [← finXorSum_xor]

private theorem finXorSum_delta_left {n : Nat} (i0 : Fin n) (f : Fin n → Bool) :
    finXorSum (fun j : Fin n => (i0.val == j.val) && f j) = f i0 := by
  induction n with
  | zero => exact i0.elim0
  | succ n ih =>
    dsimp [finXorSum]
    rcases i0 with ⟨i0, hi0⟩
    cases i0 with
    | zero =>
      have htail : finXorSum (fun j : Fin n => (0 == j.val + 1) && f j.succ) = false := by
        rw [finXorSum_congr (g := fun _ => false) (fun j => by simp)]
        exact finXorSum_false
      change xor ((0 == 0) && f 0) (finXorSum (fun j : Fin n => (0 == j.val + 1) && f j.succ)) = f 0
      rw [htail]
      simp
    | succ i0' =>
      have htail :
          finXorSum (fun j : Fin n => (i0' + 1 == j.val + 1) && f j.succ) =
          finXorSum (fun j : Fin n => (i0' == j.val) && f j.succ) :=
        finXorSum_congr (fun j => by
          by_cases h : i0' = j.val
          · subst h; simp
          · have h1 : (i0' + 1 == j.val + 1) = false := beq_eq_false_iff_ne.mpr (by omega)
            have h2 : (i0' == j.val) = false := beq_eq_false_iff_ne.mpr h
            rw [h1, h2])
      change xor ((i0' + 1 == 0) && f 0) (finXorSum (fun j : Fin n => (i0' + 1 == j.val + 1) && f j.succ)) =
        f ⟨i0' + 1, hi0⟩
      have h0 : (i0' + 1 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [h0, htail, ih ⟨i0', by omega⟩ (fun j => f j.succ)]
      simp

private theorem finXorSum_delta_right {n : Nat} (i0 : Fin n) (f : Fin n → Bool) :
    finXorSum (fun j : Fin n => f j && (j.val == i0.val)) = f i0 := by
  have h : finXorSum (fun j : Fin n => f j && (j.val == i0.val)) =
      finXorSum (fun j : Fin n => (i0.val == j.val) && f j) :=
    finXorSum_congr (fun j => by
      by_cases heq : i0.val = j.val
      · simp [heq]
      · have h1 : (j.val == i0.val) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
        have h2 : (i0.val == j.val) = false := beq_eq_false_iff_ne.mpr heq
        rw [h1, h2]
        simp)
  rw [h]
  exact finXorSum_delta_left i0 f

private theorem finXorSum_add_split {a b : Nat} (f : Fin (a + b) → Bool) :
    finXorSum f =
      xor (finXorSum (fun i : Fin a => f ⟨i.val, by omega⟩))
          (finXorSum (fun j : Fin b => f ⟨a + j.val, by omega⟩)) := by
  induction a with
  | zero =>
    dsimp [finXorSum]
    rw [Bool.false_xor]
    exact finXorSum_cast (Nat.zero_add b) f (fun j => f ⟨0 + j.val, by omega⟩) (fun i => by
      congr 1; apply Fin.ext; dsimp; omega)
  | succ a ih =>
    have hEq : a + 1 + b = (a + b) + 1 := by omega
    rw [finXorSum_cast hEq f (fun i : Fin ((a + b) + 1) => f ⟨i.val, by omega⟩) (fun _ => rfl)]
    dsimp [finSum, finXorSum]
    rw [ih (fun i : Fin (a + b) => f ⟨i.val + 1, by omega⟩)]
    have htail :
        finXorSum (fun j : Fin b => f ⟨a + j.val + 1, by omega⟩) =
        finXorSum (fun j : Fin b => f ⟨a + 1 + j.val, by omega⟩) :=
      finXorSum_congr (fun j => by congr 1; apply Fin.ext; dsimp; omega)
    rw [htail]
    cases f ⟨0, by omega⟩ <;>
    cases finXorSum (fun i : Fin a => f ⟨i.val + 1, by omega⟩) <;>
    cases finXorSum (fun j : Fin b => f ⟨a + 1 + j.val, by omega⟩) <;> rfl

private theorem finXorSum_mul {m n : Nat} (f : Fin (m * n) → Bool) :
    finXorSum f =
      finXorSum (fun i : Fin m =>
        finXorSum (fun j : Fin n => f ⟨i.val * n + j.val, by
          have hi : i.val + 1 ≤ m := i.isLt
          have hmul : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega⟩)) := by
  induction m with
  | zero =>
    dsimp [finXorSum]
    exact finXorSum_cast (Nat.zero_mul n) f (fun i : Fin 0 => i.elim0) (fun i => by
      have hi : i.val < 0 := by simpa [Nat.zero_mul] using i.isLt
      omega)
  | succ m ih =>
    have hEq : (m + 1) * n = n + m * n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [finXorSum_cast hEq f (fun i : Fin (n + m * n) => f ⟨i.val, by omega⟩) (fun _ => rfl)]
    rw [finXorSum_add_split]
    dsimp [finXorSum]
    congr 1
    · apply finXorSum_congr
      intro j
      congr 1
      apply Fin.ext
      simp
    · rw [ih (fun k : Fin (m * n) => f ⟨n + k.val, by omega⟩)]
      apply finXorSum_congr
      intro i
      apply finXorSum_congr
      intro j
      congr 1
      apply Fin.ext
      dsimp [Fin.succ]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private def f2Id (m : Nat) : Fin m → Fin m → Bool :=
  fun i j => i.val == j.val

private def f2Comp {m n p : Nat} (f : Fin m → Fin n → Bool) (g : Fin n → Fin p → Bool) :
    Fin m → Fin p → Bool :=
  fun i k => finXorSum (fun j : Fin n => f i j && g j k)

private def f2Zero (m n : Nat) : Fin m → Fin n → Bool :=
  fun _ _ => false

private def f2Add {m n : Nat} (f g : Fin m → Fin n → Bool) : Fin m → Fin n → Bool :=
  fun i j => xor (f i j) (g i j)

private def f2PermMat {m n : Nat} (φ : Fin m → Fin n) : Fin m → Fin n → Bool :=
  fun i j => (φ i).val == j.val

private theorem f2PermMat_comp_inv {m n : Nat} (φ : Fin m → Fin n) (ψ : Fin n → Fin m)
    (h : ∀ i, ψ (φ i) = i) : f2Comp (f2PermMat φ) (f2PermMat ψ) = f2Id m := by
  funext i k
  unfold f2Comp f2PermMat f2Id
  rw [finXorSum_delta_left (φ i) (fun j => (ψ j).val == k.val), h i]

private theorem div_lt_of_lt_mul {x a b : Nat} (hx : x < a * b) : x / b < a := by
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)

private theorem mod_lt_of_lt_mul {x a b : Nat} (hx : x < a * b) : x % b < b := by
  have hb : 0 < b := by
    by_cases h0 : b = 0
    · subst h0; simp at hx
    · omega
  exact Nat.mod_lt x hb

private def f2TensorHom {m₁ n₁ m₂ n₂ : Nat}
    (f : Fin m₁ → Fin n₁ → Bool) (g : Fin m₂ → Fin n₂ → Bool) :
    Fin (m₁ * m₂) → Fin (n₁ * n₂) → Bool :=
  fun i j =>
    f ⟨i.val / m₂, div_lt_of_lt_mul i.isLt⟩ ⟨j.val / n₂, div_lt_of_lt_mul j.isLt⟩ &&
    g ⟨i.val % m₂, mod_lt_of_lt_mul i.isLt⟩ ⟨j.val % n₂, mod_lt_of_lt_mul j.isLt⟩

private def f2BraidFun (a b : Nat) (i : Fin (a * b)) : Fin (b * a) :=
  ⟨(i.val % b) * a + i.val / b, by
    have hq : i.val / b < a := div_lt_of_lt_mul i.isLt
    have hr : i.val % b < b := mod_lt_of_lt_mul i.isLt
    have hmul : (i.val % b + 1) * a ≤ b * a := Nat.mul_le_mul_right a hr
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

private theorem f2BraidFun_inv (a b : Nat) (i : Fin (a * b)) :
    f2BraidFun b a (f2BraidFun a b i) = i := by
  apply Fin.ext
  dsimp [f2BraidFun]
  have ha : 0 < a := by
    by_cases h0 : a = 0
    · subst h0; simp at i; exact i.elim0
    · omega
  have hq : i.val / b < a := div_lt_of_lt_mul i.isLt
  have hmod : ((i.val % b) * a + i.val / b) % a = i.val / b := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have hdiv : ((i.val % b) * a + i.val / b) / a = i.val % b := by
    rw [Nat.mul_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt hq, Nat.add_zero]
  rw [hmod, hdiv, Nat.mul_comm, Nat.div_add_mod]

private def FinVecF2 : PreaddBraidedMonCat where
  Obj := Nat
  Hom m n := Fin m → Fin n → Bool
  id := f2Id
  comp := f2Comp
  id_comp f := by
    funext i k
    exact finXorSum_delta_left i (fun j => f j k)
  comp_id f := by
    funext i k
    exact finXorSum_delta_right k (fun j => f i j)
  comp_assoc f g h := by
    funext i l
    unfold f2Comp
    have h1 : finXorSum (fun k => finXorSum (fun j => f i j && g j k) && h k l) =
        finXorSum (fun k => finXorSum (fun j => (f i j && g j k) && h k l)) :=
      finXorSum_congr (fun k => (finXorSum_and_right _ _).symm)
    rw [h1, finXorSum_comm]
    apply finXorSum_congr
    intro j
    rw [← finXorSum_and_left]
    apply finXorSum_congr
    intro k
    exact Bool.and_assoc (f i j) (g j k) (h k l)
  zero := f2Zero
  add := f2Add
  zero_add f := by funext i j; exact Bool.false_xor (f i j)
  add_zero f := by funext i j; exact Bool.xor_false (f i j)
  add_assoc f g h := by funext i j; exact Bool.xor_assoc (f i j) (g i j) (h i j)
  add_comm f g := by funext i j; exact Bool.xor_comm (f i j) (g i j)
  comp_zero f := by
    funext i k
    unfold f2Comp f2Zero
    simp only [Bool.and_false]
    exact finXorSum_false
  zero_comp g := by
    funext i k
    unfold f2Comp f2Zero
    simp only [Bool.false_and]
    exact finXorSum_false
  comp_add f g₁ g₂ := by
    funext i k
    unfold f2Comp f2Add
    rw [← finXorSum_xor]
    apply finXorSum_congr
    intro j
    cases f i j <;> cases g₁ j k <;> cases g₂ j k <;> rfl
  add_comp f₁ f₂ g := by
    funext i k
    unfold f2Comp f2Add
    rw [← finXorSum_xor]
    apply finXorSum_congr
    intro j
    cases f₁ i j <;> cases f₂ i j <;> cases g j k <;> rfl
  unitObj := 1
  tensorObj m n := m * n
  tensorHom := f2TensorHom
  tensor_id m n := by
    funext i j
    unfold f2TensorHom f2Id
    by_cases h : i.val = j.val
    · simp [h]
    · have hneq : ¬ (i.val / n = j.val / n ∧ i.val % n = j.val % n) := by
        intro ⟨hd, hm⟩
        apply h
        have hi := Nat.div_add_mod i.val n
        have hj := Nat.div_add_mod j.val n
        rw [hd, hm] at hi
        omega
      have hfalse : (i.val == j.val) = false := beq_eq_false_iff_ne.mpr h
      rw [hfalse]
      by_cases hd : i.val / n = j.val / n
      · have hm : i.val % n ≠ j.val % n := fun hm => hneq ⟨hd, hm⟩
        have hmf : (i.val % n == j.val % n) = false := beq_eq_false_iff_ne.mpr hm
        rw [hmf]
        simp
      · have hdf : (i.val / n == j.val / n) = false := beq_eq_false_iff_ne.mpr hd
        rw [hdf]
        rfl
  tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ g₁ f₂ g₂ := by
    funext i k
    unfold f2TensorHom f2Comp
    rw [finXorSum_mul]
    dsimp only
    rw [← finXorSum_and_right]
    apply finXorSum_congr
    intro j₁
    rw [← finXorSum_and_left]
    apply finXorSum_congr
    intro j₂
    have hpos : 0 < Y₂ := Nat.lt_of_le_of_lt (Nat.zero_le j₂.val) j₂.isLt
    have hdiv : (j₁.val * Y₂ + j₂.val) / Y₂ = j₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    have hmod : (j₁.val * Y₂ + j₂.val) % Y₂ = j₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.isLt]
    have hbound : j₁.val * Y₂ + j₂.val < Y₁ * Y₂ := by
      have hi : j₁.val + 1 ≤ Y₁ := j₁.isLt
      have hmul : (j₁.val + 1) * Y₂ ≤ Y₁ * Y₂ := Nat.mul_le_mul_right Y₂ hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    have hfj₁ : (⟨(j₁.val * Y₂ + j₂.val) / Y₂, div_lt_of_lt_mul hbound⟩ : Fin Y₁) = j₁ :=
      Fin.ext hdiv
    have hfj₂ : (⟨(j₁.val * Y₂ + j₂.val) % Y₂, mod_lt_of_lt_mul hbound⟩ : Fin Y₂) = j₂ :=
      Fin.ext hmod
    rw [hfj₁, hfj₂]
    cases f₁ ⟨i.val / X₂, div_lt_of_lt_mul i.isLt⟩ j₁ <;>
    cases f₂ ⟨i.val % X₂, mod_lt_of_lt_mul i.isLt⟩ j₂ <;>
    cases g₁ j₁ ⟨k.val / Z₂, div_lt_of_lt_mul k.isLt⟩ <;>
    cases g₂ j₂ ⟨k.val % Z₂, mod_lt_of_lt_mul k.isLt⟩ <;> rfl
  tensor_zero_l g := by
    funext i j
    unfold f2TensorHom f2Zero
    rfl
  tensor_zero_r f := by
    funext i j
    unfold f2TensorHom f2Zero
    simp
  tensor_add_l f₁ f₂ g := by
    funext i j
    dsimp [f2TensorHom, f2Add]
    cases f₁ _ _ <;> cases f₂ _ _ <;> cases g _ _ <;> rfl
  tensor_add_r f g₁ g₂ := by
    funext i j
    dsimp [f2TensorHom, f2Add]
    cases f _ _ <;> cases g₁ _ _ <;> cases g₂ _ _ <;> rfl
  assocHom a b c := f2PermMat (fun i => ⟨i.val, by rw [← Nat.mul_assoc]; exact i.isLt⟩)
  assocInv a b c := f2PermMat (fun i => ⟨i.val, by rw [Nat.mul_assoc]; exact i.isLt⟩)
  assoc_hom_inv a b c := f2PermMat_comp_inv _ _ (fun _ => rfl)
  assoc_inv_hom a b c := f2PermMat_comp_inv _ _ (fun _ => rfl)
  lunitHom m := f2PermMat (fun i => ⟨i.val, by simpa [Nat.one_mul] using i.isLt⟩)
  lunitInv m := f2PermMat (fun i => ⟨i.val, by rw [Nat.one_mul]; exact i.isLt⟩)
  lunit_hom_inv m := f2PermMat_comp_inv _ _ (fun _ => rfl)
  lunit_inv_hom m := f2PermMat_comp_inv _ _ (fun _ => rfl)
  runitHom m := f2PermMat (fun i => ⟨i.val, by simpa [Nat.mul_one] using i.isLt⟩)
  runitInv m := f2PermMat (fun i => ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩)
  runit_hom_inv m := f2PermMat_comp_inv _ _ (fun _ => rfl)
  runit_inv_hom m := f2PermMat_comp_inv _ _ (fun _ => rfl)
  braidHom a b := f2PermMat (f2BraidFun a b)
  braidInv a b := f2PermMat (f2BraidFun b a)
  braid_hom_inv a b := f2PermMat_comp_inv _ _ (f2BraidFun_inv a b)
  braid_inv_hom a b := f2PermMat_comp_inv _ _ (f2BraidFun_inv b a)

private def extObj : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

private def extMul : ∀ p q : Nat,
    FinVecF2.Hom (FinVecF2.tensorObj (extObj p) (extObj q)) (extObj (p + q))
  | 0, q => objCast rfl (congrArg extObj (Nat.zero_add q).symm) (FinVecF2.lunitHom (extObj q))
  | p + 1, 0 => FinVecF2.runitHom (extObj (p + 1))
  | _ + 1, _ + 1 => FinVecF2.zero _ _

private def extComul : ∀ p q : Nat,
    FinVecF2.Hom (extObj (p + q)) (FinVecF2.tensorObj (extObj p) (extObj q))
  | 0, q => objCast (congrArg extObj (Nat.zero_add q).symm) rfl (FinVecF2.lunitInv (extObj q))
  | p + 1, 0 => FinVecF2.runitInv (extObj (p + 1))
  | _ + 1, _ + 1 => FinVecF2.zero _ _

private theorem extObj_eq_zero_of_ge_two {n : Nat} (h : 2 ≤ n) : extObj n = 0 := by
  rcases n with _ | _ | n
  · omega
  · omega
  · rfl

private theorem f2Hom_eq_of_dom_zero {m n : Nat} (hm : m = 0) (f g : FinVecF2.Hom m n) : f = g := by
  subst hm
  funext i
  exact i.elim0

private theorem f2Hom_eq_of_cod_zero {m n : Nat} (hn : n = 0) (f g : FinVecF2.Hom m n) : f = g := by
  subst hn
  funext _ j
  exact j.elim0

private theorem f2Hom_eq_1x1 (f g : FinVecF2.Hom (1 : Nat) (1 : Nat))
    (h : f ⟨0, by decide⟩ ⟨0, by decide⟩ = g ⟨0, by decide⟩ ⟨0, by decide⟩) : f = g := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  cases i with
  | zero => cases j with | zero => exact h | succ _ => omega
  | succ _ => omega

private def extBialgF2 : GradedBialgebra FinVecF2 where
  obj := extObj
  obj_zero := rfl
  mul := extMul
  comul := extComul
  mul_assoc p q r := by
    rcases p with _ | _ | p
    · rcases q with _ | _ | q
      · rcases r with _ | _ | r
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · rcases r with _ | _ | r
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
        · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
    · rcases q with _ | _ | q
      · rcases r with _ | _ | r
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
        · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
    · exact f2Hom_eq_of_cod_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
  comul_coassoc p q r := by
    rcases p with _ | _ | p
    · rcases q with _ | _ | q
      · rcases r with _ | _ | r
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · rcases r with _ | _ | r
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
        · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
    · rcases q with _ | _ | q
      · rcases r with _ | _ | r
        · exact f2Hom_eq_1x1 _ _ rfl
        · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
        · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
      · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
    · exact f2Hom_eq_of_dom_zero (extObj_eq_zero_of_ge_two (by omega)) _ _
  mul_unit_l p := rfl
  mul_unit_r p := by
    cases p with
    | zero => exact f2Hom_eq_1x1 _ _ rfl
    | succ p' => rfl
  comul_counit_l p := rfl
  comul_counit_r p := by
    cases p with
    | zero => exact f2Hom_eq_1x1 _ _ rfl
    | succ p' => rfl
  bialg_compat p q r s h := by
    rcases p with _ | _ | p
    · rcases q with _ | _ | q
      · rcases r with _ | _ | r
        · rcases s with _ | _ | s
          · exact f2Hom_eq_1x1 _ _ rfl
          · omega
          · omega
        · omega
        · omega
      · rcases r with _ | _ | r
        · rcases s with _ | _ | s
          · omega
          · exact f2Hom_eq_1x1 _ _ rfl
          · omega
        · rcases s with _ | _ | s
          · exact f2Hom_eq_1x1 _ _ rfl
          · omega
          · omega
        · omega
      · exact f2Hom_eq_of_dom_zero (by dsimp [FinVecF2, extObj]) _ _
    · rcases q with _ | _ | q
      · rcases r with _ | _ | r
        · rcases s with _ | _ | s
          · omega
          · exact f2Hom_eq_1x1 _ _ rfl
          · omega
        · rcases s with _ | _ | s
          · exact f2Hom_eq_1x1 _ _ rfl
          · omega
          · omega
        · omega
      · rcases r with _ | _ | r
        · rcases s with _ | _ | s
          · omega
          · omega
          · exact f2Hom_eq_of_cod_zero (by simp [FinVecF2, extObj]) _ _
        · rcases s with _ | _ | s
          · omega
          · exact f2Hom_eq_1x1 _ _ rfl
          · omega
        · exact f2Hom_eq_of_cod_zero (by simp [FinVecF2, extObj]) _ _
      · exact f2Hom_eq_of_dom_zero (by simp [FinVecF2, extObj]) _ _
    · exact f2Hom_eq_of_dom_zero (by simp [FinVecF2, extObj]) _ _

private theorem not_iso_1_0 : ¬ ∃ f : FinVecF2.Hom (1 : Nat) (0 : Nat), IsIso FinVecF2 f := by
  rintro ⟨f, g, hfg, _⟩
  have h00 := congrFun (congrFun hfg ⟨0, by decide⟩) ⟨0, by decide⟩
  dsimp [FinVecF2, f2Comp, f2Id, finXorSum] at h00
  exact Bool.noConfusion h00

private theorem not_iso_0_1 : ¬ ∃ f : FinVecF2.Hom (0 : Nat) (1 : Nat), IsIso FinVecF2 f := by
  rintro ⟨f, g, _, hgf⟩
  have h00 := congrFun (congrFun hgf ⟨0, by decide⟩) ⟨0, by decide⟩
  dsimp [FinVecF2, f2Comp, f2Id, finXorSum] at h00
  exact Bool.noConfusion h00

private theorem part4_bruhat_sheaf :
    (∀ (V : PreaddBraidedMonCat) (A : GradedBialgebra V),
      IsIso V (bruhatHorMap_M1_M3 V A) ∧
      IsIso V (bruhatVerMap_M1_M4 V A) ∧
      IsIso V (bruhatVerMap_braid V A)) ∧
    (∃ (V : PreaddBraidedMonCat) (A : GradedBialgebra V),
      ¬ IsIso V (bruhatHorMap_M2_M3 V A) ∧
      ¬ IsIso V (bruhatVerMap_M2_M4 V A) ∧
      ¬ (∃ f : V.Hom (bruhatStalk V A M2) (bruhatStalk V A M3), IsIso V f) ∧
      ¬ (∃ f : V.Hom (bruhatStalk V A M4) (bruhatStalk V A M2), IsIso V f)) := by
  constructor
  · intro V A
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨V.id _, V.id_comp _, V.id_comp _⟩
    · exact ⟨V.id _, V.id_comp _, V.id_comp _⟩
    · exact ⟨V.braidInv (A.obj 1) (A.obj 2),
        V.braid_hom_inv (A.obj 1) (A.obj 2),
        V.braid_inv_hom (A.obj 1) (A.obj 2)⟩
  · refine ⟨FinVecF2, extBialgF2, ?_, ?_, ?_, ?_⟩
    · intro hiso
      exact not_iso_1_0 ⟨bruhatHorMap_M2_M3 FinVecF2 extBialgF2, hiso⟩
    · intro hiso
      exact not_iso_0_1 ⟨bruhatVerMap_M2_M4 FinVecF2 extBialgF2, hiso⟩
    · exact not_iso_1_0
    · exact not_iso_0_1

end OMA.P_mo_394284

theorem OMA.solution : type_of% @OMA.S_mo_394284.main :=
  ⟨fun _ M N hp hq c hstep => OMA.P_mo_394284.horStep_anodyne_iff M N hp hq c hstep,
   fun _ M N hp hq r hstep => OMA.P_mo_394284.verStep_anodyne_iff M N hp hq r hstep,
   OMA.P_mo_394284.part2_diagnosis,
   OMA.P_mo_394284.part3_enumeration,
   OMA.P_mo_394284.part4_bruhat_sheaf⟩
