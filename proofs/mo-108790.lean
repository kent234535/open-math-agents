import OMAStatements.S_mo_108790

namespace OMA.P_mo_108790

open OMA.S_mo_108790

/-! ## Section 1: Basic algebra of `KMod`, `LinEnd`, `altSign`, and `linSum` -/

section BasicAlg

private lemma mod_add_zero (K : CRing) (V : KMod K) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma mod_neg_add_cancel (K : CRing) (V : KMod K) (x : V.Carrier) :
    V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg_cancel]

private lemma mod_add_left_cancel (K : CRing) (V : KMod K) {x y z : V.Carrier}
    (h : V.add x y = V.add x z) : y = z := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, mod_neg_add_cancel, V.zero_add, V.zero_add] at h1
  exact h1

private lemma mod_neg_zero (K : CRing) (V : KMod K) :
    V.neg V.zero = V.zero := by
  apply mod_add_left_cancel K V (x := V.zero)
  rw [V.add_neg_cancel, V.zero_add]

private lemma mod_neg_neg (K : CRing) (V : KMod K) (x : V.Carrier) :
    V.neg (V.neg x) = x := by
  apply mod_add_left_cancel K V (x := V.neg x)
  rw [V.add_neg_cancel, mod_neg_add_cancel]

private lemma mod_neg_add (K : CRing) (V : KMod K) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  apply mod_add_left_cancel K V (x := V.add x y)
  rw [V.add_neg_cancel, V.add_assoc x, ← V.add_assoc y, V.add_comm y (V.neg x),
      V.add_assoc (V.neg x), V.add_neg_cancel, mod_add_zero, V.add_neg_cancel]

private lemma mod_add_four_swap (K : CRing) (V : KMod K) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc a, ← V.add_assoc b, V.add_comm b c, V.add_assoc c, ← V.add_assoc]

private lemma linEnd_ext {K : CRing} {V : KMod K} {f g : LinEnd K V}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [LinEnd.mk.injEq]
  exact funext h

private lemma linEnd_map_zero {K : CRing} {V : KMod K} (f : LinEnd K V) :
    f.toFun V.zero = V.zero := by
  have h0 : V.add (f.toFun V.zero) (f.toFun V.zero) = V.add (f.toFun V.zero) V.zero := by
    rw [← f.map_add, V.zero_add, mod_add_zero]
  exact mod_add_left_cancel K V h0

private lemma linEnd_map_neg {K : CRing} {V : KMod K} (f : LinEnd K V) (x : V.Carrier) :
    f.toFun (V.neg x) = V.neg (f.toFun x) := by
  apply mod_add_left_cancel K V (x := f.toFun x)
  rw [← f.map_add, V.add_neg_cancel, linEnd_map_zero, V.add_neg_cancel]

private lemma linAdd_assoc (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linAdd K V (linAdd K V f g) h = linAdd K V f (linAdd K V g h) :=
  linEnd_ext (fun x => V.add_assoc (f.toFun x) (g.toFun x) (h.toFun x))

private lemma linZero_add (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V (linZero K V) f = f :=
  linEnd_ext (fun x => V.zero_add (f.toFun x))

private lemma linAdd_zero (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V f (linZero K V) = f :=
  linEnd_ext (fun x => mod_add_zero K V (f.toFun x))

private lemma linAdd_comm (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linAdd K V f g = linAdd K V g f :=
  linEnd_ext (fun x => V.add_comm (f.toFun x) (g.toFun x))

private lemma linAdd_neg_cancel (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V f (linNeg K V f) = linZero K V :=
  linEnd_ext (fun x => V.add_neg_cancel (f.toFun x))

private lemma linNeg_add_cancel (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linAdd K V (linNeg K V f) f = linZero K V :=
  linEnd_ext (fun x => mod_neg_add_cancel K V (f.toFun x))

private lemma linNeg_zero (K : CRing) (V : KMod K) :
    linNeg K V (linZero K V) = linZero K V :=
  linEnd_ext (fun _ => mod_neg_zero K V)

private lemma linNeg_neg (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linNeg K V (linNeg K V f) = f :=
  linEnd_ext (fun x => mod_neg_neg K V (f.toFun x))

private lemma linNeg_add (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linNeg K V (linAdd K V f g) = linAdd K V (linNeg K V f) (linNeg K V g) :=
  linEnd_ext (fun x => mod_neg_add K V (f.toFun x) (g.toFun x))

private lemma linAdd_four_swap (K : CRing) (V : KMod K) (a b c d : LinEnd K V) :
    linAdd K V (linAdd K V a b) (linAdd K V c d) =
      linAdd K V (linAdd K V a c) (linAdd K V b d) :=
  linEnd_ext (fun x => mod_add_four_swap K V (a.toFun x) (b.toFun x) (c.toFun x) (d.toFun x))

private lemma linAdd_eq_zero_iff (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linAdd K V f (linNeg K V g) = linZero K V ↔ f = g := by
  constructor
  · intro h
    have h1 := congrArg (fun z => linAdd K V z g) h
    rw [linAdd_assoc, linNeg_add_cancel, linAdd_zero, linZero_add] at h1
    exact h1
  · intro h
    rw [h, linAdd_neg_cancel]

private lemma linComp_assoc (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linComp K V (linComp K V f g) h = linComp K V f (linComp K V g h) :=
  linEnd_ext (fun _ => rfl)

private lemma linId_comp (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V (linId K V) f = f :=
  linEnd_ext (fun _ => rfl)

private lemma linZero_comp (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V (linZero K V) f = linZero K V :=
  linEnd_ext (fun _ => rfl)

private lemma linComp_zero (K : CRing) (V : KMod K) (f : LinEnd K V) :
    linComp K V f (linZero K V) = linZero K V :=
  linEnd_ext (fun _ => linEnd_map_zero f)

private lemma linComp_add_left (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linComp K V (linAdd K V f g) h = linAdd K V (linComp K V f h) (linComp K V g h) :=
  linEnd_ext (fun _ => rfl)

private lemma linComp_add_right (K : CRing) (V : KMod K) (f g h : LinEnd K V) :
    linComp K V f (linAdd K V g h) = linAdd K V (linComp K V f g) (linComp K V f h) :=
  linEnd_ext (fun x => f.map_add (g.toFun x) (h.toFun x))

private lemma linComp_neg_left (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linComp K V (linNeg K V f) g = linNeg K V (linComp K V f g) :=
  linEnd_ext (fun _ => rfl)

private lemma linComp_neg_right (K : CRing) (V : KMod K) (f g : LinEnd K V) :
    linComp K V f (linNeg K V g) = linNeg K V (linComp K V f g) :=
  linEnd_ext (fun x => linEnd_map_neg f (g.toFun x))

private lemma altSign_add (K : CRing) (V : KMod K) (k : Nat) (f g : LinEnd K V) :
    altSign K V k (linAdd K V f g) = linAdd K V (altSign K V k f) (altSign K V k g) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [altSign, ih, linNeg_add]

private lemma altSign_add_nat (K : CRing) (V : KMod K) (a b : Nat) (f : LinEnd K V) :
    altSign K V (a + b) f = altSign K V a (altSign K V b f) := by
  induction a with
  | zero => simp only [Nat.zero_add, altSign]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [altSign, ih]

private lemma altSign_comp_left (K : CRing) (V : KMod K) (k : Nat) (f g : LinEnd K V) :
    linComp K V f (altSign K V k g) = altSign K V k (linComp K V f g) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [altSign, linComp_neg_right, ih]

private lemma altSign_comp_right (K : CRing) (V : KMod K) (k : Nat) (f g : LinEnd K V) :
    linComp K V (altSign K V k f) g = altSign K V k (linComp K V f g) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [altSign, linComp_neg_left, ih]

private lemma altSign_toFun (K : CRing) (V : KMod K) (k : Nat) (f : LinEnd K V) (v : V.Carrier) :
    (altSign K V k f).toFun v = altSignV K V k (f.toFun v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [altSign, altSignV, linNeg, ih]

private lemma altSignV_map (K : CRing) (V : KMod K) (g : LinEnd K V) (k : Nat) (v : V.Carrier) :
    g.toFun (altSignV K V k v) = altSignV K V k (g.toFun v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [altSignV, linEnd_map_neg, ih]

private lemma linSum_congr (K : CRing) (V : KMod K) {m : Nat}
    (f g : Fin m → LinEnd K V) (h : ∀ i, f i = g i) :
    linSum K V f = linSum K V g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last m)]

private lemma linSum_zero (K : CRing) (V : KMod K) (m : Nat) :
    linSum K V (fun _ : Fin m => linZero K V) = linZero K V := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [linSum, ih, linZero_add]

private lemma linSum_add (K : CRing) (V : KMod K) {m : Nat} (f g : Fin m → LinEnd K V) :
    linSum K V (fun i => linAdd K V (f i) (g i)) = linAdd K V (linSum K V f) (linSum K V g) := by
  induction m with
  | zero => exact (linZero_add K V (linZero K V)).symm
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), linAdd_four_swap]

private lemma linSum_neg (K : CRing) (V : KMod K) {m : Nat} (f : Fin m → LinEnd K V) :
    linSum K V (fun i => linNeg K V (f i)) = linNeg K V (linSum K V f) := by
  induction m with
  | zero => exact (linNeg_zero K V).symm
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i => f i.castSucc), linNeg_add]

private lemma linSum_altSign (K : CRing) (V : KMod K) {m : Nat} (k : Nat) (f : Fin m → LinEnd K V) :
    altSign K V k (linSum K V f) = linSum K V (fun i => altSign K V k (f i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSign, ih, linSum_neg]

private lemma linSum_comp_left (K : CRing) (V : KMod K) {m : Nat}
    (g : LinEnd K V) (f : Fin m → LinEnd K V) :
    linComp K V g (linSum K V f) = linSum K V (fun i => linComp K V g (f i)) := by
  induction m with
  | zero => exact linComp_zero K V g
  | succ m ih =>
    simp only [linSum, linComp_add_right, ih]

private lemma linSum_comp_right (K : CRing) (V : KMod K) {m : Nat}
    (f : Fin m → LinEnd K V) (g : LinEnd K V) :
    linComp K V (linSum K V f) g = linSum K V (fun i => linComp K V (f i) g) := by
  induction m with
  | zero => exact linZero_comp K V g
  | succ m ih =>
    simp only [linSum, linComp_add_left, ih]

private lemma linSum_toFun (K : CRing) (V : KMod K) {m : Nat}
    (f : Fin m → LinEnd K V) (v : V.Carrier) :
    (linSum K V f).toFun v = modSum K V (fun i => (f i).toFun v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [linSum, modSum, linAdd, ih]

private lemma modSum_map (K : CRing) (V : KMod K) {m : Nat}
    (g : LinEnd K V) (f : Fin m → V.Carrier) :
    g.toFun (modSum K V f) = modSum K V (fun i => g.toFun (f i)) := by
  induction m with
  | zero => exact linEnd_map_zero g
  | succ m ih =>
    simp only [modSum, g.map_add, ih]

private lemma linSum_succ_zero (K : CRing) (V : KMod K) {m : Nat}
    (f : Fin (m + 1) → LinEnd K V) :
    linSum K V f = linAdd K V (f 0) (linSum K V (fun i : Fin m => f i.succ)) := by
  induction m with
  | zero =>
    simp only [linSum, linZero_add, linAdd_zero]
    rfl
  | succ m ih =>
    change linAdd K V (linSum K V (fun i => f i.castSucc)) (f (Fin.last (m + 1))) = _
    rw [ih (fun i => f i.castSucc), linAdd_assoc]
    rfl

private lemma linSum_swap (K : CRing) (V : KMod K) {m n : Nat}
    (f : Fin m → Fin n → LinEnd K V) :
    linSum K V (fun i => linSum K V (fun j => f i j)) =
      linSum K V (fun j => linSum K V (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [linSum]
    exact (linSum_zero K V n).symm
  | succ m ih =>
    simp only [linSum]
    rw [ih (fun i j => f i.castSucc j), ← linSum_add]

private lemma cochain_map_zero_at (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f : HochCochain K A V n) (a : Fin n → A.Carrier) (i : Fin n) :
    f.fn (updAt a i A.zero) = linZero K V := by
  have h0 : linAdd K V (f.fn (updAt a i A.zero)) (f.fn (updAt a i A.zero)) =
      f.fn (updAt a i A.zero) := by
    rw [← f.map_add_at, A.zero_add]
  have h1 := congrArg (fun z => linAdd K V z (linNeg K V (f.fn (updAt a i A.zero)))) h0
  rw [linAdd_assoc, linAdd_neg_cancel, linAdd_zero] at h1
  exact h1

end BasicAlg

/-! ## Section 2: Part 1 — Hochschild cochain complex & Bar resolution isomorphism -/

section Part1

private lemma updAt_same {α : Type} {n : Nat} (a : Fin n → α) (i : Fin n) (x : α) :
    updAt a i x i = x := by
  simp only [updAt, ↓reduceIte]

private lemma updAt_ne {α : Type} {n : Nat} (a : Fin n → α) {i j : Fin n} (h : j ≠ i) (x : α) :
    updAt a i x j = a j := by
  simp only [updAt, h, ↓reduceIte]

private lemma tailVec_updAt_zero {α : Type} {n : Nat} (a : Fin (n + 1) → α) (x : α) :
    tailVec (updAt a 0 x) = tailVec a := by
  funext j
  exact updAt_ne a (Fin.succ_ne_zero j) x

private lemma fin_succ_inj {n : Nat} {i j : Fin n} (h : i.succ = j.succ) : i = j :=
  Fin.ext (Nat.succ.inj (congrArg Fin.val h))

private lemma fin_castSucc_inj {n : Nat} {i j : Fin n} (h : i.castSucc = j.castSucc) : i = j :=
  Fin.ext (by have hv := congrArg Fin.val h; exact hv)

private lemma linSum_cast (K : CRing) (V : KMod K) {m1 m2 : Nat} (h : m1 = m2) (G : Nat → LinEnd K V) :
    linSum K V (fun i : Fin m1 => G i.val) = linSum K V (fun i : Fin m2 => G i.val) := by
  subst h; rfl

private lemma fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n :=
  fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)

private lemma fin1_updAt_zero {α : Type} (a : Fin 1 → α) (x : α) :
    (fun _ : Fin 1 => x) = updAt a 0 x := by
  funext j
  cases j using Fin.cases with
  | zero => exact (updAt_same a 0 x).symm
  | succ j => exact Fin.elim0 j

private lemma tailVec_updAt_succ {α : Type} {n : Nat} (a : Fin (n + 1) → α) (k : Fin n) (x : α) :
    tailVec (updAt a k.succ x) = updAt (tailVec a) k x := by
  funext j
  simp only [tailVec, updAt]
  by_cases h : j = k
  · subst h; simp only [↓reduceIte]
  · have h' : j.succ ≠ k.succ := fun hs => h (fin_succ_inj hs)
    simp only [h, h', ↓reduceIte]

private lemma initVec_updAt_last {α : Type} {n : Nat} (a : Fin (n + 1) → α) (x : α) :
    initVec (updAt a (Fin.last n) x) = initVec a := by
  funext j
  exact updAt_ne a (fin_castSucc_ne_last j) x

private lemma initVec_updAt_castSucc {α : Type} {n : Nat} (a : Fin (n + 1) → α) (k : Fin n) (x : α) :
    initVec (updAt a k.castSucc x) = updAt (initVec a) k x := by
  funext j
  simp only [initVec, updAt]
  by_cases h : j = k
  · subst h; simp only [↓reduceIte]
  · have h' : j.castSucc ≠ k.castSucc := fun hs => h (fin_castSucc_inj hs)
    simp only [h, h', ↓reduceIte]

private lemma mulAt_updAt_lt {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 1) → A.Carrier) (k : Fin (n + 1)) (hlt : k.val < i.val) (x : A.Carrier) :
    mulAt i (updAt a k x) = updAt (mulAt i a) ⟨k.val, Nat.lt_trans hlt i.isLt⟩ x := by
  funext j
  simp only [mulAt, updAt]
  by_cases hjk : j.val = k.val
  · have hjeq : j = ⟨k.val, Nat.lt_trans hlt i.isLt⟩ := Fin.ext hjk
    have hjlt : j.val < i.val := by omega
    have hjc : j.castSucc = k := Fin.ext hjk
    rw [if_pos hjlt, if_pos hjc, if_pos hjeq]
  · have hjeq : j ≠ ⟨k.val, Nat.lt_trans hlt i.isLt⟩ := fun h => hjk (congrArg Fin.val h)
    have hjc : j.castSucc ≠ k := fun h => hjk (by have hv := congrArg Fin.val h; exact hv)
    rw [if_neg hjeq]
    by_cases h1 : j.val < i.val
    · rw [if_pos h1, if_pos h1, if_neg hjc]
    · have hjs : j.succ ≠ k := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega
      rw [if_neg h1, if_neg h1]
      by_cases h2 : j.val = i.val
      · rw [if_pos h2, if_pos h2, if_neg hjc, if_neg hjs]
      · rw [if_neg h2, if_neg h2, if_neg hjs]

private lemma mulAt_updAt_eq {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 1) → A.Carrier) (k : Fin (n + 1)) (heq : k.val = i.val) (x : A.Carrier) :
    mulAt i (updAt a k x) = updAt (mulAt i a) i (A.mul x (a i.succ)) := by
  funext j
  simp only [mulAt, updAt]
  by_cases hji : j = i
  · subst hji
    have hjc : j.castSucc = k := Fin.ext heq.symm
    have hjs : j.succ ≠ k := fun h => by
      have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega
    rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_pos hjc, if_neg hjs, if_pos rfl]
  · have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hjc : j.castSucc ≠ k := fun h => hjv (by have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; omega)
    rw [if_neg hji]
    by_cases h1 : j.val < i.val
    · rw [if_pos h1, if_pos h1, if_neg hjc]
    · have hjs : j.succ ≠ k := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega
      rw [if_neg h1, if_neg h1, if_neg hjv, if_neg hjv, if_neg hjs]

private lemma mulAt_updAt_eq_succ {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 1) → A.Carrier) (k : Fin (n + 1)) (heq1 : k.val = i.val + 1) (x : A.Carrier) :
    mulAt i (updAt a k x) = updAt (mulAt i a) i (A.mul (a i.castSucc) x) := by
  funext j
  simp only [mulAt, updAt]
  by_cases hji : j = i
  · subst hji
    have hjc : j.castSucc ≠ k := fun h => by
      have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; omega
    have hjs : j.succ = k := Fin.ext heq1.symm
    rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_neg hjc, if_pos hjs, if_pos rfl]
  · have hjv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hjs : j.succ ≠ k := fun h => hjv (by have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega)
    rw [if_neg hji]
    by_cases h1 : j.val < i.val
    · have hjc : j.castSucc ≠ k := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; omega
      rw [if_pos h1, if_pos h1, if_neg hjc]
    · rw [if_neg h1, if_neg h1, if_neg hjv, if_neg hjv, if_neg hjs]

private lemma mulAt_updAt_gt {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 1) → A.Carrier) (k : Fin (n + 1)) (hgt : i.val + 1 < k.val) (x : A.Carrier) :
    mulAt i (updAt a k x) = updAt (mulAt i a) ⟨k.val - 1, by omega⟩ x := by
  funext j
  simp only [mulAt, updAt]
  by_cases hjk : j.val = k.val - 1
  · have hji : ¬ (j.val < i.val) := by omega
    have hjeq : j.val ≠ i.val := by omega
    have hjs : j.succ = k := Fin.ext (by simp only [Fin.val_succ]; omega)
    have hjidx : j = ⟨k.val - 1, by omega⟩ := Fin.ext hjk
    rw [if_neg hji, if_neg hjeq, if_pos hjs, if_pos hjidx]
  · have hjidx : j ≠ ⟨k.val - 1, by omega⟩ := fun h => hjk (congrArg Fin.val h)
    have hjs : j.succ ≠ k := fun h => hjk (by have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega)
    rw [if_neg hjidx]
    by_cases h1 : j.val < i.val
    · have hjc : j.castSucc ≠ k := fun h => by
        have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; omega
      rw [if_pos h1, if_pos h1, if_neg hjc]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.val = i.val
      · have hjc : j.castSucc ≠ k := fun h => by
          have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; omega
        rw [if_pos h2, if_pos h2, if_neg hjc, if_neg hjs]
      · rw [if_neg h2, if_neg h2, if_neg hjs]

private lemma hochDiffFn_add_at (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 1) → A.Carrier)
    (k : Fin (n + 1)) (x y : A.Carrier) :
    hochDiffFn K A V ρ f (updAt a k (A.add x y)) =
      linAdd K V (hochDiffFn K A V ρ f (updAt a k x))
                 (hochDiffFn K A V ρ f (updAt a k y)) := by
  simp only [hochDiffFn]
  have hHead :
      linComp K V (ρ.act (updAt a k (A.add x y) 0)) (f.fn (tailVec (updAt a k (A.add x y)))) =
      linAdd K V
        (linComp K V (ρ.act (updAt a k x 0)) (f.fn (tailVec (updAt a k x))))
        (linComp K V (ρ.act (updAt a k y 0)) (f.fn (tailVec (updAt a k y)))) := by
    cases k using Fin.cases with
    | zero =>
      simp only [updAt_same, tailVec_updAt_zero, ρ.map_add, linComp_add_left]
    | succ k =>
      have hne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp only [updAt_ne _ hne, tailVec_updAt_succ, f.map_add_at, linComp_add_right]
  have hMid :
      linSum K V (fun i : Fin n => altSign K V (i.val + 1) (f.fn (mulAt i (updAt a k (A.add x y))))) =
      linAdd K V
        (linSum K V (fun i : Fin n => altSign K V (i.val + 1) (f.fn (mulAt i (updAt a k x)))))
        (linSum K V (fun i : Fin n => altSign K V (i.val + 1) (f.fn (mulAt i (updAt a k y))))) := by
    rw [← linSum_add]
    apply linSum_congr
    intro i
    rw [← altSign_add]
    apply congrArg (altSign K V (i.val + 1))
    by_cases h1 : k.val < i.val
    · rw [mulAt_updAt_lt i a k h1, mulAt_updAt_lt i a k h1, mulAt_updAt_lt i a k h1, f.map_add_at]
    · by_cases h2 : k.val = i.val
      · rw [mulAt_updAt_eq i a k h2, mulAt_updAt_eq i a k h2, mulAt_updAt_eq i a k h2,
            A.right_distrib, f.map_add_at]
      · by_cases h3 : k.val = i.val + 1
        · rw [mulAt_updAt_eq_succ i a k h3, mulAt_updAt_eq_succ i a k h3, mulAt_updAt_eq_succ i a k h3,
              A.left_distrib, f.map_add_at]
        · have h4 : i.val + 1 < k.val := by omega
          rw [mulAt_updAt_gt i a k h4, mulAt_updAt_gt i a k h4, mulAt_updAt_gt i a k h4, f.map_add_at]
  have hLast :
      altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a k (A.add x y)))) (ρ.act (updAt a k (A.add x y) (Fin.last n)))) =
      linAdd K V
        (altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a k x))) (ρ.act (updAt a k x (Fin.last n)))))
        (altSign K V (n + 1) (linComp K V (f.fn (initVec (updAt a k y))) (ρ.act (updAt a k y (Fin.last n))))) := by
    rw [← altSign_add]
    apply congrArg (altSign K V (n + 1))
    cases k using Fin.lastCases with
    | last =>
      simp only [updAt_same, initVec_updAt_last, ρ.map_add, linComp_add_right]
    | cast k =>
      have hne : Fin.last n ≠ k.castSucc := (fin_castSucc_ne_last k).symm
      simp only [updAt_ne _ hne, initVec_updAt_castSucc, f.map_add_at, linComp_add_left]
  rw [hHead, hMid, hLast]
  rw [linAdd_four_swap K V (linComp K V (ρ.act (updAt a k x 0)) (f.fn (tailVec (updAt a k x))))
                           (linComp K V (ρ.act (updAt a k y 0)) (f.fn (tailVec (updAt a k y)))),
      linAdd_four_swap]

private lemma altSignV_smul (K : CRing) (V : KMod K) (k : Nat) (c : K.Carrier) (v : V.Carrier) :
    altSignV K V k (V.smul c v) = V.smul c (altSignV K V k v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [altSignV, ih]
    have hsm : V.smul c (V.neg (altSignV K V k v)) = V.neg (V.smul c (altSignV K V k v)) := by
      apply mod_add_left_cancel K V (x := V.smul c (altSignV K V k v))
      rw [← V.smul_add, V.add_neg_cancel, V.add_neg_cancel]
      exact ((linZero K V).map_smul c V.zero).symm
    exact hsm.symm

private lemma modSum_smul (K : CRing) (V : KMod K) {m : Nat} (c : K.Carrier) (f : Fin m → V.Carrier) :
    modSum K V (fun i => V.smul c (f i)) = V.smul c (modSum K V f) := by
  induction m with
  | zero => exact (linZero K V).map_smul c V.zero
  | succ m ih => simp only [modSum, ih, V.smul_add]

private lemma hochDiffFn_smul_at (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 1) → A.Carrier)
    (k : Fin (n + 1)) (c : K.Carrier) (x : A.Carrier) (v : V.Carrier) :
    (hochDiffFn K A V ρ f (updAt a k (A.smul c x))).toFun v =
      V.smul c ((hochDiffFn K A V ρ f (updAt a k x)).toFun v) := by
  simp only [hochDiffFn, linAdd, linComp, linSum_toFun, altSign_toFun]
  have hHead :
      (ρ.act (updAt a k (A.smul c x) 0)).toFun ((f.fn (tailVec (updAt a k (A.smul c x)))).toFun v) =
      V.smul c ((ρ.act (updAt a k x 0)).toFun ((f.fn (tailVec (updAt a k x))).toFun v)) := by
    cases k using Fin.cases with
    | zero =>
      simp only [updAt_same, tailVec_updAt_zero, ρ.map_smul]
    | succ k =>
      have hne : (0 : Fin (n + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp only [updAt_ne _ hne, tailVec_updAt_succ, f.map_smul_at, (ρ.act (a 0)).map_smul]
  have hMid :
      modSum K V (fun i : Fin n => altSignV K V (i.val + 1) ((f.fn (mulAt i (updAt a k (A.smul c x)))).toFun v)) =
      V.smul c (modSum K V (fun i : Fin n => altSignV K V (i.val + 1) ((f.fn (mulAt i (updAt a k x))).toFun v))) := by
    rw [← modSum_smul]
    have hcongr : (fun i : Fin n => altSignV K V (i.val + 1) ((f.fn (mulAt i (updAt a k (A.smul c x)))).toFun v)) =
                  (fun i : Fin n => V.smul c (altSignV K V (i.val + 1) ((f.fn (mulAt i (updAt a k x))).toFun v))) := by
      funext i
      rw [← altSignV_smul]
      apply congrArg (altSignV K V (i.val + 1))
      by_cases h1 : k.val < i.val
      · rw [mulAt_updAt_lt i a k h1, mulAt_updAt_lt i a k h1, f.map_smul_at]
      · by_cases h2 : k.val = i.val
        · rw [mulAt_updAt_eq i a k h2, mulAt_updAt_eq i a k h2, ← A.smul_mul_assoc, f.map_smul_at]
        · by_cases h3 : k.val = i.val + 1
          · rw [mulAt_updAt_eq_succ i a k h3, mulAt_updAt_eq_succ i a k h3, ← A.mul_smul_comm, f.map_smul_at]
          · have h4 : i.val + 1 < k.val := by omega
            rw [mulAt_updAt_gt i a k h4, mulAt_updAt_gt i a k h4, f.map_smul_at]
    rw [hcongr]
  have hLast :
      altSignV K V (n + 1) ((f.fn (initVec (updAt a k (A.smul c x)))).toFun ((ρ.act (updAt a k (A.smul c x) (Fin.last n))).toFun v)) =
      V.smul c (altSignV K V (n + 1) ((f.fn (initVec (updAt a k x))).toFun ((ρ.act (updAt a k x (Fin.last n))).toFun v))) := by
    rw [← altSignV_smul]
    apply congrArg (altSignV K V (n + 1))
    cases k using Fin.lastCases with
    | last =>
      simp only [updAt_same, initVec_updAt_last, ρ.map_smul, (f.fn (initVec a)).map_smul]
    | cast k =>
      have hne : Fin.last n ≠ k.castSucc := (fin_castSucc_ne_last k).symm
      simp only [updAt_ne _ hne, initVec_updAt_castSucc, f.map_smul_at]
  rw [hHead, hMid, hLast, ← V.smul_add, ← V.smul_add]

/-- The Hochschild coboundary as a `HochCochain K A V (n + 1)`. -/
private def hochDiff (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) : HochCochain K A V (n + 1) where
  fn := hochDiffFn K A V ρ f
  map_add_at := hochDiffFn_add_at K A V ρ f
  map_smul_at := hochDiffFn_smul_at K A V ρ f

/-! Simplicial identities for `tailVec`, `initVec`, `mulAt` to prove `δ^{n+1} ∘ δ^n = 0`. -/

private lemma tailVec_mulAt_zero {K : CRing} {A : KAlg K} {n : Nat}
    (a : Fin (n + 2) → A.Carrier) :
    tailVec (mulAt (0 : Fin (n + 1)) a) = tailVec (tailVec a) := by
  funext j
  simp only [tailVec, mulAt, Fin.val_zero, Fin.val_succ]
  have h1 : ¬ (j.val + 1 < 0) := by omega
  have h2 : ¬ (j.val + 1 = 0) := by omega
  simp only [h1, h2, ↓reduceIte]

private lemma mulAt_zero_head {K : CRing} {A : KAlg K} {n : Nat}
    (a : Fin (n + 2) → A.Carrier) :
    mulAt (0 : Fin (n + 1)) a 0 = A.mul (a 0) (a 1) := by
  simp only [mulAt, Fin.val_zero, Nat.lt_irrefl, ↓reduceIte]
  rfl

private lemma tailVec_mulAt_succ {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 2) → A.Carrier) :
    tailVec (mulAt i.succ a) = mulAt i (tailVec a) := by
  funext j
  simp only [tailVec, mulAt, Fin.val_succ]
  by_cases h1 : j.val < i.val
  · rw [if_pos (by omega), if_pos h1]
    exact congrArg a (Fin.ext rfl)
  · rw [if_neg (by omega), if_neg h1]
    by_cases h2 : j.val = i.val
    · rw [if_pos (by omega), if_pos h2]
      exact congrArg (fun p => A.mul (a p) _) (Fin.ext rfl)
    · rw [if_neg (by omega), if_neg h2]

private lemma mulAt_succ_head {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 2) → A.Carrier) :
    mulAt i.succ a 0 = a 0 := by
  simp only [mulAt, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
  rfl

private lemma initVec_mulAt_last {K : CRing} {A : KAlg K} {n : Nat}
    (a : Fin (n + 2) → A.Carrier) :
    initVec (mulAt (Fin.last n) a) = initVec (initVec a) := by
  funext j
  simp only [initVec, mulAt, Fin.val_castSucc, Fin.val_last, j.isLt, ↓reduceIte]

private lemma mulAt_last_tail {K : CRing} {A : KAlg K} {n : Nat}
    (a : Fin (n + 2) → A.Carrier) :
    mulAt (Fin.last n) a (Fin.last n) = A.mul (a (Fin.last n).castSucc) (a (Fin.last (n + 1))) := by
  simp only [mulAt, Fin.val_last, Nat.lt_irrefl, ↓reduceIte]
  rfl

private lemma initVec_mulAt_castSucc {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 2) → A.Carrier) :
    initVec (mulAt i.castSucc a) = mulAt i (initVec a) := by
  funext j
  simp only [initVec, mulAt, Fin.val_castSucc]
  by_cases h1 : j.val < i.val
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j.val = i.val
    · rw [if_pos h2, if_pos h2]
      have hcs : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [hcs]
    · rw [if_neg h2, if_neg h2]
      exact congrArg a (Fin.ext rfl)

private lemma mulAt_castSucc_last {K : CRing} {A : KAlg K} {n : Nat}
    (i : Fin n) (a : Fin (n + 2) → A.Carrier) :
    mulAt i.castSucc a (Fin.last n) = a (Fin.last (n + 1)) := by
  simp only [mulAt, Fin.val_last, Fin.val_castSucc]
  have h1 : ¬ (n < i.val) := by omega
  have h2 : ¬ (n = i.val) := by omega
  simp only [h1, h2, ↓reduceIte]
  rfl

private lemma initVec_tailVec {α : Type} {n : Nat} (a : Fin (n + 2) → α) :
    initVec (tailVec a) = tailVec (initVec a) := by
  funext j
  simp only [initVec, tailVec]
  rfl

private lemma mulAt_comm_le {K : CRing} {A : KAlg K} {n : Nat}
    (i k : Fin n) (hik : i.val ≤ k.val) (a : Fin (n + 2) → A.Carrier) :
    mulAt i (mulAt k.succ a) = mulAt k (mulAt i.castSucc a) := by
  funext j
  simp only [mulAt, Fin.val_succ, Fin.val_castSucc]
  by_cases hji : j.val < i.val
  · rw [if_pos hji, if_pos (by omega : j.val < k.val),
        if_pos (by omega : j.val < k.val + 1), if_pos hji]
  · rw [if_neg hji]
    by_cases hjeqi : j.val = i.val
    · rw [if_pos hjeqi]
      by_cases hik_eq : i.val = k.val
      · rw [if_neg (by omega : ¬ (j.val < k.val)), if_pos (by omega : j.val = k.val),
            if_pos (by omega : j.val < k.val + 1),
            if_neg (by omega : ¬ (j.val + 1 < k.val + 1)), if_pos (by omega : j.val + 1 = k.val + 1),
            if_neg (by omega : ¬ (j.val < i.val)), if_pos hjeqi,
            if_neg (by omega : ¬ (j.val + 1 < i.val)), if_neg (by omega : ¬ (j.val + 1 = i.val))]
        have h1 : j.castSucc.castSucc = j.castSucc.castSucc := rfl
        have h2 : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
        have h3 : j.succ.succ = j.succ.succ := rfl
        rw [h2]
        exact (A.mul_assoc _ _ _).symm
      · rw [if_pos (by omega : j.val < k.val),
            if_pos (by omega : j.val < k.val + 1), if_pos (by omega : j.val + 1 < k.val + 1),
            if_neg (by omega : ¬ (j.val < i.val)), if_pos hjeqi]
        have h2 : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
        rw [h2]
    · rw [if_neg hjeqi]
      by_cases hjk : j.val < k.val
      · rw [if_pos hjk, if_pos (by omega : j.val + 1 < k.val + 1),
            if_neg (by omega : ¬ (j.val < i.val)), if_neg hjeqi]
        exact congrArg a (Fin.ext rfl)
      · rw [if_neg hjk]
        by_cases hjeqk : j.val = k.val
        · rw [if_pos hjeqk,
              if_neg (by omega : ¬ (j.val + 1 < k.val + 1)), if_pos (by omega : j.val + 1 = k.val + 1),
              if_neg (by omega : ¬ (j.val < i.val)), if_neg hjeqi,
              if_neg (by omega : ¬ (j.val + 1 < i.val)), if_neg (by omega : ¬ (j.val + 1 = i.val))]
          have h2 : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
          rw [h2]
        · rw [if_neg hjeqk,
              if_neg (by omega : ¬ (j.val + 1 < k.val + 1)), if_neg (by omega : ¬ (j.val + 1 = k.val + 1)),
              if_neg (by omega : ¬ (j.val + 1 < i.val)), if_neg (by omega : ¬ (j.val + 1 = i.val))]

private lemma hochDiff_sq_zero (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) :
    IsHochCocycle K A V ρ (hochDiff K A V ρ f) := by
  intro a
  simp only [hochDiffFn, hochDiff]
  -- Expand the 3 pieces of δ^{n+1}(δ^n f)(a):
  -- Piece 1: ρ(a 0) ∘ (δ^n f)(tailVec a) = T11 + T12 + T13
  rw [linComp_add_right, linComp_add_right, linSum_comp_left, altSign_comp_left]
  -- Piece 2: ∑_{j : Fin (n+1)} (-1)^{j+1} (δ^n f)(mulAt j a) = T21 + T22 + T23
  have hP2 :
      linSum K V (fun j : Fin (n + 1) =>
        altSign K V (j.val + 1)
          (linAdd K V
            (linAdd K V
              (linComp K V (ρ.act (mulAt j a 0)) (f.fn (tailVec (mulAt j a))))
              (linSum K V (fun i : Fin n => altSign K V (i.val + 1) (f.fn (mulAt i (mulAt j a))))))
            (altSign K V (n + 1) (linComp K V (f.fn (initVec (mulAt j a))) (ρ.act (mulAt j a (Fin.last n))))))) =
      linAdd K V
        (linAdd K V
          (linSum K V (fun j : Fin (n + 1) =>
            altSign K V (j.val + 1) (linComp K V (ρ.act (mulAt j a 0)) (f.fn (tailVec (mulAt j a))))))
          (linSum K V (fun j : Fin (n + 1) =>
            linSum K V (fun i : Fin n => altSign K V ((j.val + 1) + (i.val + 1)) (f.fn (mulAt i (mulAt j a)))))))
        (linSum K V (fun j : Fin (n + 1) =>
          altSign K V ((j.val + 1) + (n + 1)) (linComp K V (f.fn (initVec (mulAt j a))) (ρ.act (mulAt j a (Fin.last n)))))) := by
    rw [← linSum_add, ← linSum_add]
    apply linSum_congr
    intro j
    rw [altSign_add, altSign_add, linSum_altSign]
    congr 1
    · congr 1
      apply linSum_congr
      intro i
      exact (altSign_add_nat K V (j.val + 1) (i.val + 1) _).symm
    · exact (altSign_add_nat K V (j.val + 1) (n + 1) _).symm
  rw [hP2]
  -- Piece 3: (-1)^{n+2} ((δ^n f)(initVec a) ∘ ρ(a (last (n+1)))) = T31 + T32 + T33
  rw [linComp_add_left, linComp_add_left, altSign_add, altSign_add,
      linSum_comp_right, linSum_altSign, altSign_comp_right]
  -- Cancel T22 = 0 (double sum of mulAt i (mulAt j a))
  have hT22 :
      linSum K V (fun j : Fin (n + 1) =>
        linSum K V (fun i : Fin n =>
          altSign K V ((j.val + 1) + (i.val + 1)) (f.fn (mulAt i (mulAt j a))))) =
      linZero K V := by
    let P : Fin (n + 1) → Fin n → LinEnd K V :=
      fun j i => altSign K V ((j.val + 1) + (i.val + 1)) (f.fn (mulAt i (mulAt j a)))
    have hsplit : ∀ j i, P j i =
        linAdd K V (if i.val < j.val then P j i else linZero K V)
                   (if i.val < j.val then linZero K V else P j i) := by
      intro j i
      by_cases h : i.val < j.val
      · simp only [h, ↓reduceIte, linAdd_zero]
      · simp only [h, ↓reduceIte, linZero_add]
    have h1 : linSum K V (fun j => linSum K V (fun i => P j i)) =
        linAdd K V
          (linSum K V (fun j : Fin (n + 1) => linSum K V (fun i : Fin n => if i.val < j.val then P j i else linZero K V)))
          (linSum K V (fun j : Fin (n + 1) => linSum K V (fun i : Fin n => if i.val < j.val then linZero K V else P j i))) := by
      rw [← linSum_add]
      apply linSum_congr; intro j
      rw [← linSum_add]
      apply linSum_congr; intro i
      exact hsplit j i
    change linSum K V (fun j => linSum K V (fun i => P j i)) = linZero K V
    rw [h1]
    -- Rewrite first double sum by peeling j = 0
    have hA :
        linSum K V (fun j : Fin (n + 1) => linSum K V (fun i : Fin n => if i.val < j.val then P j i else linZero K V)) =
        linSum K V (fun k : Fin n => linSum K V (fun i : Fin n => if i.val ≤ k.val then P k.succ i else linZero K V)) := by
      rw [linSum_succ_zero]
      have h0 : linSum K V (fun i : Fin n => if i.val < (0 : Fin (n + 1)).val then P 0 i else linZero K V) = linZero K V := by
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, linSum_zero]
      rw [h0, linZero_add]
      apply linSum_congr; intro k
      apply linSum_congr; intro i
      simp only [Fin.val_succ, Nat.lt_succ_iff]
    -- Rewrite second double sum by peeling j = last n and swapping
    have hB :
        linSum K V (fun j : Fin (n + 1) => linSum K V (fun i : Fin n => if i.val < j.val then linZero K V else P j i)) =
        linSum K V (fun k : Fin n => linSum K V (fun i : Fin n => if i.val ≤ k.val then P i.castSucc k else linZero K V)) := by
      simp only [linSum]
      have hlast : linSum K V (fun i : Fin n => if i.val < (Fin.last n).val then linZero K V else P (Fin.last n) i) = linZero K V := by
        have hc : (fun i : Fin n => if i.val < (Fin.last n).val then linZero K V else P (Fin.last n) i) =
                  (fun _ : Fin n => linZero K V) := by
          funext i
          simp only [Fin.val_last, i.isLt, ↓reduceIte]
        rw [hc, linSum_zero]
      rw [hlast, linAdd_zero, linSum_swap]
      apply linSum_congr; intro k
      apply linSum_congr; intro i
      simp only [Fin.val_castSucc]
      by_cases h : k.val < i.val
      · have h' : ¬ (i.val ≤ k.val) := by omega
        simp only [h, h', ↓reduceIte]
      · have h' : i.val ≤ k.val := by omega
        simp only [h, h', ↓reduceIte]
    rw [hA, hB, ← linSum_add]
    have hzero : ∀ k : Fin n,
        linAdd K V
          (linSum K V (fun i : Fin n => if i.val ≤ k.val then P k.succ i else linZero K V))
          (linSum K V (fun i : Fin n => if i.val ≤ k.val then P i.castSucc k else linZero K V)) =
        linZero K V := by
      intro k
      rw [← linSum_add]
      have hterm : ∀ i : Fin n,
          linAdd K V
            (if i.val ≤ k.val then P k.succ i else linZero K V)
            (if i.val ≤ k.val then P i.castSucc k else linZero K V) =
          linZero K V := by
        intro i
        by_cases hik : i.val ≤ k.val
        · simp only [hik, ↓reduceIte, P, Fin.val_succ, Fin.val_castSucc]
          rw [mulAt_comm_le i k hik a]
          have hpow : (k.val + 1 + 1) + (i.val + 1) = ((i.val + 1) + (k.val + 1)) + 1 := by omega
          rw [hpow]
          simp only [altSign]
          exact linNeg_add_cancel K V _
        · simp only [hik, ↓reduceIte, linZero_add]
      rw [linSum_congr K V _ (fun _ => linZero K V) hterm, linSum_zero]
    rw [linSum_congr K V _ (fun _ => linZero K V) hzero, linSum_zero]
  rw [hT22, linAdd_zero]
  -- Simplify T21 = -T11 + (-T12)
  have hT21 :
      linSum K V (fun j : Fin (n + 1) =>
        altSign K V (j.val + 1) (linComp K V (ρ.act (mulAt j a 0)) (f.fn (tailVec (mulAt j a))))) =
      linAdd K V
        (linNeg K V (linComp K V (ρ.act (a 0)) (linComp K V (ρ.act (tailVec a 0)) (f.fn (tailVec (tailVec a))))))
        (linNeg K V (linSum K V (fun i : Fin n =>
          linComp K V (ρ.act (a 0)) (altSign K V (i.val + 1) (f.fn (mulAt i (tailVec a))))))) := by
    rw [linSum_succ_zero]
    congr 1
    · simp only [Fin.val_zero, altSign, mulAt_zero_head, tailVec_mulAt_zero,
                 ρ.map_mul, linComp_assoc]
      rfl
    · rw [← linSum_neg]
      apply linSum_congr; intro i
      simp only [Fin.val_succ, mulAt_succ_head, tailVec_mulAt_succ, altSign]
      rw [← altSign_comp_left, linComp_neg_right]
  -- Simplify T23 = -T32 + (-T33)
  have hT23 :
      linSum K V (fun j : Fin (n + 1) =>
        altSign K V ((j.val + 1) + (n + 1)) (linComp K V (f.fn (initVec (mulAt j a))) (ρ.act (mulAt j a (Fin.last n))))) =
      linAdd K V
        (linNeg K V (linSum K V (fun i : Fin n =>
          altSign K V (n + 2) (linComp K V (altSign K V (i.val + 1) (f.fn (mulAt i (initVec a)))) (ρ.act (a (Fin.last (n + 1))))))))
        (linNeg K V (altSign K V (n + 2)
          (altSign K V (n + 1) (linComp K V (linComp K V (f.fn (initVec (initVec a))) (ρ.act (initVec a (Fin.last n)))) (ρ.act (a (Fin.last (n + 1)))))))) := by
    simp only [linSum]
    congr 1
    · rw [← linSum_neg]
      apply linSum_congr; intro i
      simp only [Fin.val_castSucc, initVec_mulAt_castSucc, mulAt_castSucc_last]
      rw [altSign_comp_right, ← altSign_add_nat]
      have hpow : (n + 2) + (i.val + 1) = ((i.val + 1) + (n + 1)) + 1 := by omega
      rw [hpow]
      simp only [altSign, linNeg_neg]
    · simp only [Fin.val_last, initVec_mulAt_last, mulAt_last_tail, ρ.map_mul, ← linComp_assoc]
      rw [← altSign_add_nat]
      have hpow : (n + 2) + (n + 1) = ((n + 1) + (n + 1)) + 1 := by omega
      rw [hpow]
      simp only [altSign, linNeg_neg]
      rfl
  -- Simplify T31 = -T13
  have hT31 :
      altSign K V (n + 2) (linComp K V (linComp K V (ρ.act (initVec a 0)) (f.fn (tailVec (initVec a)))) (ρ.act (a (Fin.last (n + 1))))) =
      linNeg K V (altSign K V (n + 1) (linComp K V (ρ.act (a 0)) (linComp K V (f.fn (initVec (tailVec a))) (ρ.act (tailVec a (Fin.last n)))))) := by
    rw [initVec_tailVec, linComp_assoc]
    simp only [altSign]
    rfl
  rw [hT21, hT23, hT31]
  -- Now we have: ((A + B) + C) + ((-A + -B) + (-D + -E)) + ((-C + D) + E) = 0!
  let A1 := linComp K V (ρ.act (a 0)) (linComp K V (ρ.act (tailVec a 0)) (f.fn (tailVec (tailVec a))))
  let B1 := linSum K V (fun i : Fin n => linComp K V (ρ.act (a 0)) (altSign K V (i.val + 1) (f.fn (mulAt i (tailVec a)))))
  let C1 := altSign K V (n + 1) (linComp K V (ρ.act (a 0)) (linComp K V (f.fn (initVec (tailVec a))) (ρ.act (tailVec a (Fin.last n)))))
  let D1 := linSum K V (fun i : Fin n => altSign K V (n + 2) (linComp K V (altSign K V (i.val + 1) (f.fn (mulAt i (initVec a)))) (ρ.act (a (Fin.last (n + 1))))))
  let E1 := altSign K V (n + 2) (altSign K V (n + 1) (linComp K V (linComp K V (f.fn (initVec (initVec a))) (ρ.act (initVec a (Fin.last n)))) (ρ.act (a (Fin.last (n + 1))))))
  change linAdd K V
    (linAdd K V
      (linAdd K V (linAdd K V A1 B1) C1)
      (linAdd K V (linAdd K V (linNeg K V A1) (linNeg K V B1))
                  (linAdd K V (linNeg K V D1) (linNeg K V E1))))
    (linAdd K V (linAdd K V (linNeg K V C1) D1) E1) = linZero K V
  rw [linAdd_four_swap K V (linAdd K V A1 B1) C1 (linAdd K V (linNeg K V A1) (linNeg K V B1)),
      linAdd_four_swap K V A1 B1 (linNeg K V A1) (linNeg K V B1),
      linAdd_neg_cancel, linAdd_neg_cancel, linZero_add, linZero_add,
      linAdd_four_swap K V C1 (linAdd K V (linNeg K V D1) (linNeg K V E1)) (linAdd K V (linNeg K V C1) D1) E1,
      ← linAdd_assoc K V C1 (linNeg K V C1) D1, linAdd_neg_cancel, linZero_add,
      linAdd_assoc K V (linNeg K V D1) (linNeg K V E1) E1, linNeg_add_cancel, linAdd_zero,
      linAdd_neg_cancel]

private lemma barToHoch_hochToBar (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) :
    barToHoch K A V ρ (hochToBar K A V ρ f) = f := by
  cases f with
  | mk fn _ _ =>
    simp only [barToHoch, hochToBar, HochCochain.mk.injEq]
    funext t
    apply linEnd_ext
    intro v
    show (ρ.act A.one).toFun ((fn t).toFun v) = (fn t).toFun v
    rw [ρ.map_one]
    rfl

private lemma hochToBar_barToHoch (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (ψ : BarHom K A V ρ n) :
    hochToBar K A V ρ (barToHoch K A V ρ ψ) = ψ := by
  cases ψ with
  | mk eval left_equiv _ _ _ _ =>
    simp only [hochToBar, barToHoch, BarHom.mk.injEq]
    funext a0 t v
    rw [← left_equiv a0 A.one t v, A.mul_one]

private lemma barDiff_hochToBar (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    {n : Nat} (f : HochCochain K A V n) (a0 : A.Carrier)
    (a : Fin (n + 1) → A.Carrier) (v : V.Carrier) :
    barDiffEval K A V ρ (hochToBar K A V ρ f) a0 a v =
      (ρ.act a0).toFun ((hochDiffFn K A V ρ f a).toFun v) := by
  simp only [barDiffEval, hochToBar, hochDiffFn, linAdd, linComp, linSum_toFun, altSign_toFun]
  rw [(ρ.act a0).map_add, (ρ.act a0).map_add, ρ.map_mul,
      modSum_map, altSignV_map]
  have hmid : (fun i : Fin n => (ρ.act a0).toFun (altSignV K V (i.val + 1) ((f.fn (mulAt i a)).toFun v))) =
              (fun i : Fin n => altSignV K V (i.val + 1) ((ρ.act a0).toFun ((f.fn (mulAt i a)).toFun v))) := by
    funext i
    exact altSignV_map K V (ρ.act a0) (i.val + 1) ((f.fn (mulAt i a)).toFun v)
  rw [hmid]
  rfl

end Part1

/-! ## Section 3: Parts 2 & 3 — Degrees 0 and 1 -/

section Parts23

private lemma part2_deg0 (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (T : HochCochain K A V 0) :
    IsHochCocycle K A V ρ T ↔
      ∀ a : A.Carrier,
        linComp K V (ρ.act a) (T.fn Fin.elim0) = linComp K V (T.fn Fin.elim0) (ρ.act a) := by
  have helim : ∀ (x : Fin 0 → A.Carrier), x = Fin.elim0 := fun x => funext (fun i => Fin.elim0 i)
  constructor
  · intro h a
    have ha := h (fun _ => a)
    simp only [hochDiffFn, linSum, linAdd_zero, altSign] at ha
    rw [helim (tailVec (fun _ : Fin 1 => a)), helim (initVec (fun _ : Fin 1 => a))] at ha
    exact (linAdd_eq_zero_iff K V _ _).mp ha
  · intro h a
    simp only [hochDiffFn, linSum, linAdd_zero, altSign]
    rw [helim (tailVec a), helim (initVec a)]
    have h0 : a (Fin.last 0) = a 0 := rfl
    rw [h0]
    exact (linAdd_eq_zero_iff K V _ _).mpr (h (a 0))

private lemma fin1_eq_const {α : Type} (x : Fin 1 → α) : x = fun _ => x 0 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Fin.elim0 i

private lemma hochDiff_deg1_eval (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 : HochCochain K A V 1) (a : Fin 2 → A.Carrier) :
    hochDiffFn K A V ρ ρ1 a =
      linAdd K V
        (linAdd K V (linComp K V (ρ.act (a 0)) (ρ1.fn (fun _ => a 1)))
                    (linComp K V (ρ1.fn (fun _ => a 0)) (ρ.act (a 1))))
        (linNeg K V (ρ1.fn (fun _ => A.mul (a 0) (a 1)))) := by
  simp only [hochDiffFn, linSum, linZero_add, altSign, linNeg_neg]
  have ht : tailVec a = fun _ => a 1 := fin1_eq_const (tailVec a)
  have hi : initVec a = fun _ => a 0 := fin1_eq_const (initVec a)
  have hm : mulAt (Fin.last 0) a = fun _ => A.mul (a 0) (a 1) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [ht, hi, hm]
  have h1 : a (Fin.last 1) = a 1 := rfl
  rw [h1, linAdd_assoc, linAdd_comm K V (linNeg K V _), ← linAdd_assoc]
  simp only [Fin.val_last, altSign]

private lemma part3a_firstOrder (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 : HochCochain K A V 1) :
    IsHochCocycle K A V ρ ρ1 ↔ IsFirstOrderDef K A V ρ ρ1 := by
  constructor
  · intro h a b
    let ab : Fin 2 → A.Carrier := fun i => if i.val = 0 then a else b
    have hab := h ab
    rw [hochDiff_deg1_eval] at hab
    have h0 : ab 0 = a := rfl
    have h1 : ab 1 = b := rfl
    rw [h0, h1] at hab
    exact ((linAdd_eq_zero_iff K V _ _).mp hab).symm
  · intro h a
    rw [hochDiff_deg1_eval]
    exact (linAdd_eq_zero_iff K V _ _).mpr (h (a 0) (a 1)).symm

private def cochain0 (K : CRing) (A : KAlg K) (V : KMod K) (T : LinEnd K V) : HochCochain K A V 0 where
  fn := fun _ => T
  map_add_at := fun _ i => Fin.elim0 i
  map_smul_at := fun _ i => Fin.elim0 i

private def cochainSub (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f g : HochCochain K A V n) : HochCochain K A V n where
  fn := fun a => linAdd K V (f.fn a) (linNeg K V (g.fn a))
  map_add_at := fun a i x y => by
    rw [f.map_add_at, g.map_add_at, linNeg_add, linAdd_four_swap]
  map_smul_at := fun a i c x v => by
    simp only [linAdd, linNeg]
    rw [f.map_smul_at, g.map_smul_at]
    have hneg : V.neg (V.smul c ((g.fn (updAt a i x)).toFun v)) =
                V.smul c (V.neg ((g.fn (updAt a i x)).toFun v)) := by
      exact altSignV_smul K V 1 c ((g.fn (updAt a i x)).toFun v)
    rw [hneg, ← V.smul_add]

private lemma hochDiff_deg0_eval (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (T : HochCochain K A V 0) (a : Fin 1 → A.Carrier) :
    hochDiffFn K A V ρ T a =
      linAdd K V (linComp K V (ρ.act (a 0)) (T.fn Fin.elim0))
                 (linNeg K V (linComp K V (T.fn Fin.elim0) (ρ.act (a 0)))) := by
  simp only [hochDiffFn, linSum, linAdd_zero, altSign]
  have ht : tailVec a = Fin.elim0 := funext (fun i => Fin.elim0 i)
  have hi : initVec a = Fin.elim0 := funext (fun i => Fin.elim0 i)
  rw [ht, hi]
  rfl

private lemma part3b_gauge (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 ρ1' : HochCochain K A V 1) :
    IsGaugeEquiv K A V ρ ρ1 ρ1' ↔
      ∃ d : HochCochain K A V 1,
        (∀ a, d.fn a = linAdd K V (ρ1'.fn a) (linNeg K V (ρ1.fn a))) ∧
        IsHochCoboundary K A V ρ d := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨cochainSub K A V ρ1' ρ1, fun _ => rfl, cochain0 K A V T, ?_⟩
    intro a
    rw [hochDiff_deg0_eval]
    have ha := fin1_eq_const a
    rw [ha]
    exact (hT (a 0)).symm
  · rintro ⟨d, hd, T, hT⟩
    refine ⟨T.fn Fin.elim0, ?_⟩
    intro a
    have h1 := hT (fun _ => a)
    rw [hochDiff_deg0_eval, hd] at h1
    exact h1.symm

private lemma part3c_split (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 : HochCochain K A V 1) :
    IsSplitSelfExt K A V ρ ρ1 ↔ IsHochCoboundary K A V ρ ρ1 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨cochain0 K A V (linNeg K V s), ?_⟩
    intro a
    rw [hochDiff_deg0_eval]
    have ha := fin1_eq_const a
    rw [ha]
    apply linEnd_ext
    intro v
    have hsv := hs (a 0) v
    simp only [cochain0, linAdd, linComp, linNeg]
    rw [linEnd_map_neg, mod_neg_neg, V.add_comm]
    have h1 := congrArg (fun z => V.add z (V.neg ((ρ.act (a 0)).toFun (s.toFun v)))) hsv
    rw [V.add_comm ((ρ.act (a 0)).toFun (s.toFun v)), V.add_assoc, V.add_neg_cancel,
        mod_add_zero] at h1
    exact h1.symm
  · rintro ⟨T, hT⟩
    refine ⟨linNeg K V (T.fn Fin.elim0), ?_⟩
    intro a v
    have ha := hT (fun _ => a)
    rw [hochDiff_deg0_eval] at ha
    have hv := congrArg (fun f : LinEnd K V => f.toFun v) ha
    simp only [linAdd, linComp, linNeg] at hv
    simp only [linNeg]
    rw [linEnd_map_neg, ← hv, ← V.add_assoc, mod_neg_add_cancel, V.zero_add]

end Parts23

/-! ## Section 4: Part 4 — General `m`-th order deformation obstructions & gauge invariance -/

section Part4

private lemma obsFn_add_at (K : CRing) (A : KAlg K) (V : KMod K)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (a : Fin 2 → A.Carrier) (i : Fin 2) (x y : A.Carrier) :
    obsFn K A V m ρs (updAt a i (A.add x y)) =
      linAdd K V (obsFn K A V m ρs (updAt a i x))
                 (obsFn K A V m ρs (updAt a i y)) := by
  simp only [obsFn]
  rw [← linSum_add]
  apply linSum_congr; intro j
  cases i using Fin.cases with
  | zero =>
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [updAt_same, updAt_ne _ h1]
    rw [fin1_updAt_zero (fun _ => a 0) (A.add x y), fin1_updAt_zero (fun _ => a 0) x,
        fin1_updAt_zero (fun _ => a 0) y, (ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).map_add_at, linComp_add_left]
  | succ i =>
    have hi0 : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    subst hi0
    have h0 : (0 : Fin 2) ≠ (0 : Fin 1).succ := by decide
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    simp only [updAt_ne _ h0]; rw [h1, updAt_same, updAt_same, updAt_same,
        fin1_updAt_zero (fun _ => a 1) (A.add x y), fin1_updAt_zero (fun _ => a 1) x,
        fin1_updAt_zero (fun _ => a 1) y, (ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).map_add_at, linComp_add_right]

private lemma obsFn_smul_at (K : CRing) (A : KAlg K) (V : KMod K)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (a : Fin 2 → A.Carrier) (i : Fin 2) (c : K.Carrier) (x : A.Carrier) (v : V.Carrier) :
    (obsFn K A V m ρs (updAt a i (A.smul c x))).toFun v =
      V.smul c ((obsFn K A V m ρs (updAt a i x)).toFun v) := by
  simp only [obsFn, linSum_toFun]
  rw [← modSum_smul]
  have hcongr :
      (fun j : Fin m =>
        (linComp K V
          ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => updAt a i (A.smul c x) 0))
          ((ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).fn (fun _ => updAt a i (A.smul c x) 1))).toFun v) =
      (fun j : Fin m =>
        V.smul c
          ((linComp K V
            ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => updAt a i x 0))
            ((ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).fn (fun _ => updAt a i x 1))).toFun v)) := by
    funext j
    simp only [linComp]
    cases i using Fin.cases with
    | zero =>
      have h1 : (1 : Fin 2) ≠ 0 := by decide
      simp only [updAt_same, updAt_ne _ h1]
      have hcx : (fun _ : Fin 1 => A.smul c x) = updAt (fun _ : Fin 1 => a 0) 0 (A.smul c x) := fin1_updAt_zero _ _
      have hx : (fun _ : Fin 1 => x) = updAt (fun _ : Fin 1 => a 0) 0 x := fin1_updAt_zero _ _
      rw [hcx, hx, (ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).map_smul_at]
    | succ i =>
      have hi0 : i = 0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
      subst hi0
      have h0 : (0 : Fin 2) ≠ (0 : Fin 1).succ := by decide
      have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      simp only [updAt_ne _ h0]; rw [h1, updAt_same, updAt_same,
          fin1_updAt_zero (fun _ => a 1) (A.smul c x), fin1_updAt_zero (fun _ => a 1) x,
          (ρs ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩).map_smul_at,
          ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => a 0)).map_smul]
  rw [hcongr]

private def obsCochain (K : CRing) (A : KAlg K) (V : KMod K)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) : HochCochain K A V 2 where
  fn := obsFn K A V m ρs
  map_add_at := obsFn_add_at K A V m ρs
  map_smul_at := obsFn_smul_at K A V m ρs

/-- Double-sum reindexing: for any `F : Nat → Nat → Nat → LinEnd K V`,
    `∑_{j=0}^{m-1} ∑_{r=0}^{j} F (r+1) (j-r) (m-j)` equals
    `∑_{j=0}^{m-1} ∑_{s=0}^{m-1-j} F (j+1) s (m-j-s)`.
    Wait: for `obs_{m+1}` cocycle proof, we want the triple sum
    `∑_{p ≥ 1, q ≥ 1, r ≥ 1, p+q+r = m+1} ρ_p(a0) ρ_q(a1) ρ_r(a2)`
    expressed both ways! -/
private lemma triple_sum_reassoc (K : CRing) (V : KMod K) (m : Nat)
    (F : Nat → Nat → Nat → LinEnd K V) :
    linSum K V (fun j : Fin m =>
      linSum K V (fun r : Fin j.val =>
        F (r.val + 1) (j.val - r.val) (m - j.val))) =
    linSum K V (fun p : Fin m =>
      linSum K V (fun q : Fin (m - 1 - p.val) =>
        F (p.val + 1) (q.val + 1) (m - 1 - p.val - q.val))) := by
  have hLHS :
      linSum K V (fun j : Fin m =>
        linSum K V (fun r : Fin j.val =>
          F (r.val + 1) (j.val - r.val) (m - j.val))) =
      linSum K V (fun j : Fin m =>
        linSum K V (fun r : Fin m =>
          if r.val < j.val then F (r.val + 1) (j.val - r.val) (m - j.val) else linZero K V)) := by
    apply linSum_congr; intro j
    have haux : ∀ (M k : Nat) (hk : k ≤ M) (G : Nat → LinEnd K V),
        linSum K V (fun r : Fin k => G r.val) =
        linSum K V (fun r : Fin M => if r.val < k then G r.val else linZero K V) := by
      intro M
      induction M with
      | zero =>
        intro k hk G
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; rfl
      | succ M ih =>
        intro k hk G
        by_cases hkm : k ≤ M
        · change _ = linAdd K V (linSum K V (fun r : Fin M => if r.castSucc.val < k then G r.castSucc.val else linZero K V))
                                (if (Fin.last M).val < k then G (Fin.last M).val else linZero K V)
          have hlast : ¬ ((Fin.last M).val < k) := by simp only [Fin.val_last]; omega
          rw [if_neg hlast, linAdd_zero]
          exact ih k hkm G
        · have hkeq : k = M + 1 := by omega
          subst hkeq
          apply linSum_congr; intro r
          rw [if_pos r.isLt]
    exact haux m j.val (Nat.le_of_lt j.isLt) (fun r => F (r + 1) (j.val - r) (m - j.val))
  have hRHS :
      linSum K V (fun p : Fin m =>
        linSum K V (fun q : Fin (m - 1 - p.val) =>
          F (p.val + 1) (q.val + 1) (m - 1 - p.val - q.val))) =
      linSum K V (fun p : Fin m =>
        linSum K V (fun j : Fin m =>
          if p.val < j.val then F (p.val + 1) (j.val - p.val) (m - j.val) else linZero K V)) := by
    apply linSum_congr; intro p
    have hshift : ∀ (d : Nat) (G : Nat → LinEnd K V),
        linSum K V (fun q : Fin d => G (p.val + 1 + q.val)) =
        linSum K V (fun j : Fin (p.val + 1 + d) => if p.val < j.val then G j.val else linZero K V) := by
      intro d G
      induction d with
      | zero =>
        change linZero K V = linSum K V (fun j : Fin (p.val + 1) => if p.val < j.val then G j.val else linZero K V)
        symm
        have hz : ∀ j : Fin (p.val + 1), (if p.val < j.val then G j.val else linZero K V) = linZero K V := by
          intro j; exact if_neg (by omega)
        rw [linSum_congr K V _ (fun _ => linZero K V) hz, linSum_zero]
      | succ d ih =>
        change linAdd K V (linSum K V (fun q : Fin d => G (p.val + 1 + q.val))) (G (p.val + 1 + d)) =
               linAdd K V (linSum K V (fun j : Fin (p.val + 1 + d) => if p.val < j.val then G j.val else linZero K V))
                          (if p.val < (Fin.last (p.val + 1 + d)).val then G (Fin.last (p.val + 1 + d)).val else linZero K V)
        rw [ih, if_pos (by simp only [Fin.val_last]; omega)]
        rfl
    have hpeq : p.val + 1 + (m - 1 - p.val) = m := by omega
    have h0 := hshift (m - 1 - p.val) (fun j => F (p.val + 1) (j - p.val) (m - j))
    have hG : linSum K V (fun q : Fin (m - 1 - p.val) => F (p.val + 1) (q.val + 1) (m - 1 - p.val - q.val)) =
              linSum K V (fun q : Fin (m - 1 - p.val) => F (p.val + 1) (p.val + 1 + q.val - p.val) (m - (p.val + 1 + q.val))) := by
      apply linSum_congr; intro q
      have h1 : p.val + 1 + q.val - p.val = q.val + 1 := by omega
      have h2 : m - (p.val + 1 + q.val) = m - 1 - p.val - q.val := by omega
      rw [h1, h2]
    rw [hG, h0]
    exact linSum_cast K V hpeq (fun j => if p.val < j then F (p.val + 1) (j - p.val) (m - j) else linZero K V)
  rw [hLHS, hRHS, linSum_swap]

private lemma obs_is_cocycle (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (hdef : IsOrderMDef K A V ρ m ρs) :
    IsHochCocycle K A V ρ (obsCochain K A V m ρs) := by
  intro a
  rcases hdef with ⟨h0, hmul⟩
  -- Expand δ^2(obs)(a 0, a 1, a 2) = ρ(a 0) obs(a 1, a 2) - obs(a 0 a 1, a 2) + obs(a 0, a 1 a 2) - obs(a 0, a 1) ρ(a 2)
  simp only [hochDiffFn, obsCochain, linSum, linZero_add, altSign, linNeg_neg]
  have ht : tailVec a 0 = a 1 ∧ tailVec a 1 = a 2 := ⟨rfl, rfl⟩
  have hi : initVec a 0 = a 0 ∧ initVec a 1 = a 1 := ⟨rfl, rfl⟩
  have h0eq : (Fin.last 0).castSucc = (0 : Fin 2) := rfl
  have h1eq : Fin.last 1 = (1 : Fin 2) := rfl
  rw [h0eq, h1eq]
  have hm0 : mulAt (0 : Fin 2) a 0 = A.mul (a 0) (a 1) ∧ mulAt (0 : Fin 2) a 1 = a 2 := ⟨rfl, rfl⟩
  have hm1 : mulAt (1 : Fin 2) a 0 = a 0 ∧ mulAt (1 : Fin 2) a 1 = A.mul (a 1) (a 2) := ⟨rfl, rfl⟩
  have ha2 : a (Fin.last 2) = a 2 := rfl
  rw [ha2]
  -- Let F(p, q, r) = ρ_p(a 0) ∘ ρ_q(a 1) ∘ ρ_r(a 2) (using ρs with default 0 if out of range)
  let R : Nat → A.Carrier → LinEnd K V := fun k x =>
    if hk : k < m + 1 then (ρs ⟨k, hk⟩).fn (fun _ => x) else linZero K V
  have hR0 : ∀ x, R 0 x = ρ.act x := fun x => by
    simp only [R, Nat.zero_lt_succ, ↓reduceDIte]; exact h0 x
  have hR : ∀ (k : Nat) (hk : k < m + 1) (x : A.Carrier),
      (ρs ⟨k, hk⟩).fn (fun _ => x) = R k x := fun k hk x => by
    simp only [R, hk, ↓reduceDIte]
  let F : Nat → Nat → Nat → LinEnd K V :=
    fun p q r => linComp K V (R p (a 0)) (linComp K V (R q (a 1)) (R r (a 2)))
  -- Term 1: ρ(a 0) ∘ obs(a 1, a 2) = ∑_{j : Fin m} F 0 (j+1) (m-j)
  have hT1 :
      linComp K V (ρ.act (a 0)) (obsFn K A V m ρs (tailVec a)) =
      linSum K V (fun j : Fin m => F 0 (j.val + 1) (m - j.val)) := by
    simp only [obsFn, ht.1, ht.2, linSum_comp_left]
    apply linSum_congr; intro j
    simp only [F, hR0, hR]
  -- Term 4: obs(a 0, a 1) ∘ ρ(a 2) = ∑_{j : Fin m} F (j+1) (m-j) 0
  have hT4 :
      linComp K V (obsFn K A V m ρs (initVec a)) (ρ.act (a 2)) =
      linSum K V (fun j : Fin m => F (j.val + 1) (m - j.val) 0) := by
    simp only [obsFn, hi.1, hi.2, linSum_comp_right]
    apply linSum_congr; intro j
    simp only [F, hR0, hR, linComp_assoc]
  -- Term 2: obs(a 0 a 1, a 2) = T1 + ∑_{j : Fin m} ∑_{r : Fin j} F (r+1) (j-r) (m-j) + ∑_{j : Fin m} F (j+1) 0 (m-j)
  -- Wait: split r = 0, 1 ≤ r ≤ j, r = j+1!
  have hT2 :
      obsFn K A V m ρs (mulAt (0 : Fin 2) a) =
      linAdd K V
        (linAdd K V
          (linSum K V (fun j : Fin m => F 0 (j.val + 1) (m - j.val)))
          (linSum K V (fun j : Fin m => linSum K V (fun r : Fin j.val => F (r.val + 1) (j.val - r.val) (m - j.val)))))
        (linSum K V (fun j : Fin m => F (j.val + 1) 0 (m - j.val))) := by
    simp only [obsFn, hm0.1, hm0.2]
    rw [← linSum_add, ← linSum_add]
    apply linSum_congr; intro j
    rw [hmul ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (a 0) (a 1), linSum_comp_right]
    -- Peel off r = 0 and r = j + 1 from Fin (j.val + 2)
    change linAdd K V (linSum K V (fun r : Fin (j.val + 1) => _)) _ = _
    rw [linSum_succ_zero]
    congr 1
    · congr 1
      · simp only [F, hR, linComp_assoc, Fin.val_castSucc, Fin.val_zero, Nat.sub_zero]
      · apply linSum_congr; intro r
        simp only [F, hR, linComp_assoc, Fin.val_castSucc, Fin.val_succ]
        have hs : j.val + 1 - (r.val + 1) = j.val - r.val := by omega
        rw [hs]
    · simp only [F, hR, linComp_assoc, Fin.val_last, Nat.sub_self]
  -- Term 3: obs(a 0, a 1 a 2) = ∑_{j : Fin m} F (j+1) 0 (m-j) + ∑_{j : Fin m} ∑_{q : Fin (m-1-j)} F (j+1) (q+1) (m-1-j-q) + T4
  have hT3 :
      obsFn K A V m ρs (mulAt (1 : Fin 2) a) =
      linAdd K V
        (linAdd K V
          (linSum K V (fun j : Fin m => F (j.val + 1) 0 (m - j.val)))
          (linSum K V (fun j : Fin m => linSum K V (fun q : Fin (m - 1 - j.val) => F (j.val + 1) (q.val + 1) (m - 1 - j.val - q.val)))))
        (linSum K V (fun j : Fin m => F (j.val + 1) (m - j.val) 0)) := by
    simp only [obsFn, hm1.1, hm1.2]
    rw [← linSum_add, ← linSum_add]
    apply linSum_congr; intro j
    rw [hmul ⟨m - j.val, Nat.lt_succ_of_le (Nat.sub_le m j.val)⟩ (a 1) (a 2), linSum_comp_left]
    -- Note m - j.val ≥ 1 since j.val < m, so write m - j.val = (m - 1 - j.val) + 1
    have hmj : m - j.val = (m - 1 - j.val) + 1 := by omega
    have hsplit : ∀ (d : Nat) (hd : d + 1 = m - j.val),
        linSum K V (fun s : Fin (m - j.val + 1) =>
          linComp K V ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => a 0))
            (linComp K V
              ((ρs ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.lt_succ_of_le (Nat.sub_le m j.val))⟩).fn (fun _ => a 1))
              ((ρs ⟨m - j.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le (Nat.sub_le m j.val))⟩).fn (fun _ => a 2)))) =
        linAdd K V
          (linAdd K V
            (F (j.val + 1) 0 (m - j.val))
            (linSum K V (fun q : Fin d => F (j.val + 1) (q.val + 1) (d - q.val))))
          (F (j.val + 1) (m - j.val) 0) := by
      intro d hd
      have hre1 : linSum K V (fun s : Fin (m - j.val + 1) =>
          linComp K V ((ρs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).fn (fun _ => a 0))
            (linComp K V
              ((ρs ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.lt_succ_of_le (Nat.sub_le m j.val))⟩).fn (fun _ => a 1))
              ((ρs ⟨m - j.val - s.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le (Nat.sub_le m j.val))⟩).fn (fun _ => a 2)))) =
        linSum K V (fun s : Fin (m - j.val + 1) => F (j.val + 1) s.val ((d + 1) - s.val)) := by
        apply linSum_congr; intro s
        simp only [F, hR, hd]
      rw [hre1, linSum_cast K V (congrArg Nat.succ hd.symm) (fun s => F (j.val + 1) s ((d + 1) - s))]
      change linAdd K V (linSum K V (fun s : Fin (d + 1) => F (j.val + 1) s.castSucc.val ((d + 1) - s.castSucc.val))) _ = _
      rw [linSum_succ_zero]
      congr 1
      · congr 1
        · simp only [Fin.val_castSucc, Fin.val_zero, Nat.sub_zero, hd]
        · apply linSum_congr; intro q
          simp only [Fin.val_castSucc, Fin.val_succ]
          have hsub : d + 1 - (q.val + 1) = d - q.val := by omega
          rw [hsub]
      · simp only [Fin.val_last, Nat.sub_self, hd]
    exact hsplit (m - 1 - j.val) hmj.symm
  rw [hT1, hT2, hT3, hT4, ← triple_sum_reassoc K V m F]
  simp only [altSign, linNeg_neg]
  let S1 := linSum K V (fun j : Fin m => F 0 (j.val + 1) (m - j.val))
  let S2 := linSum K V (fun j : Fin m => linSum K V (fun r : Fin j.val => F (r.val + 1) (j.val - r.val) (m - j.val)))
  let S3 := linSum K V (fun j : Fin m => F (j.val + 1) 0 (m - j.val))
  let S4 := linSum K V (fun j : Fin m => F (j.val + 1) (m - j.val) 0)
  change linAdd K V
    (linAdd K V S1
      (linAdd K V (linNeg K V (linAdd K V (linAdd K V S1 S2) S3))
                  (linAdd K V (linAdd K V S3 S2) S4)))
    (linNeg K V S4) = linZero K V
  rw [linNeg_add, linNeg_add,
      linAdd_four_swap K V (linAdd K V (linNeg K V S1) (linNeg K V S2)) (linNeg K V S3)
                           (linAdd K V S3 S2) S4,
      linAdd_comm K V (linNeg K V S3) S4,
      linAdd_assoc K V (linAdd K V (linNeg K V S1) (linNeg K V S2)) (linAdd K V S3 S2),
      ← linAdd_assoc K V S1,
      ← linAdd_assoc K V S1 (linNeg K V S1) (linNeg K V S2), linAdd_neg_cancel, linZero_add,
      linAdd_comm K V S4 (linNeg K V S3),
      linAdd_four_swap K V S3 S2 (linNeg K V S3) S4,
      linAdd_neg_cancel, linZero_add,
      ← linAdd_assoc K V (linNeg K V S2) S2 S4, linNeg_add_cancel, linZero_add,
      linAdd_neg_cancel]

private def cochainNeg (K : CRing) (A : KAlg K) (V : KMod K) {n : Nat}
    (f : HochCochain K A V n) : HochCochain K A V n where
  fn := fun a => linNeg K V (f.fn a)
  map_add_at := fun a i x y => by rw [f.map_add_at, linNeg_add]
  map_smul_at := fun a i c x v => by
    simp only [linNeg]
    rw [f.map_smul_at]
    exact altSignV_smul K V 1 c ((f.fn (updAt a i x)).toFun v)

private lemma part4_lift_iff (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (hdef : IsOrderMDef K A V ρ m ρs) :
    (∃ ρs' : Fin (m + 2) → HochCochain K A V 1,
      IsOrderMDef K A V ρ (m + 1) ρs' ∧
      ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k) ↔
    IsHochCoboundary K A V ρ (obsCochain K A V m ρs) := by
  rcases hdef with ⟨h0, hmul⟩
  -- Helper: split Fin (m + 2) sum into j = 0, 1 ≤ j ≤ m, j = m + 1
  have hsum_split : ∀ (ρs' : Fin (m + 2) → HochCochain K A V 1)
      (hext : ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k) (a b : A.Carrier),
      linSum K V (fun j : Fin (m + 2) =>
        linComp K V
          ((ρs' j).fn (fun _ => a))
          ((ρs' ⟨m + 1 - j.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).fn (fun _ => b))) =
      linAdd K V
        (linAdd K V
          (linComp K V (ρ.act a) ((ρs' (Fin.last (m + 1))).fn (fun _ => b)))
          (linComp K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a)) (ρ.act b)))
        (obsFn K A V m ρs (fun i => if i.val = 0 then a else b)) := by
    intro ρs' hext a b
    change linAdd K V (linSum K V (fun j : Fin (m + 1) =>
      linComp K V ((ρs' j.castSucc).fn (fun _ => a))
        ((ρs' ⟨m + 1 - j.castSucc.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).fn (fun _ => b)))) _ = _
    rw [linSum_succ_zero]
    have hfirst :
        linComp K V ((ρs' 0).fn (fun _ => a))
          ((ρs' ⟨m + 1 - 0, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).fn (fun _ => b)) =
        linComp K V (ρ.act a) ((ρs' (Fin.last (m + 1))).fn (fun _ => b)) := by
      have hz : ρs' (0 : Fin (m + 1)).castSucc = ρs 0 := hext 0
      change linComp K V ((ρs' (0 : Fin (m + 1)).castSucc).fn (fun _ => a))
        ((ρs' (Fin.last (m + 1))).fn (fun _ => b)) = _
      rw [hz, h0]
    have hlast :
        linComp K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a))
          ((ρs' ⟨m + 1 - (m + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).fn (fun _ => b)) =
        linComp K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a)) (ρ.act b) := by
      have hz : ρs' (0 : Fin (m + 1)).castSucc = ρs 0 := hext 0
      have hidx : (⟨m + 1 - (m + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc :=
        Fin.ext (Nat.sub_self (m + 1))
      rw [hidx, hz, h0]
    have hmid :
        linSum K V (fun i : Fin m =>
          linComp K V ((ρs' i.succ.castSucc).fn (fun _ => a))
            ((ρs' ⟨m + 1 - i.succ.castSucc.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).fn (fun _ => b))) =
        obsFn K A V m ρs (fun i => if i.val = 0 then a else b) := by
      simp only [obsFn]
      apply linSum_congr; intro i
      have h1 : ρs' i.succ.castSucc = ρs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := hext ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have h2 : (⟨m + 1 - i.succ.castSucc.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (m + 2)) =
                (⟨m - i.val, Nat.lt_succ_of_le (Nat.sub_le m i.val)⟩ : Fin (m + 1)).castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      rw [h1, h2, hext]
      rfl
    dsimp only
    have h0c : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    rw [h0c, Fin.val_zero, Fin.val_last, hfirst, hlast, hmid, linAdd_assoc,
        linAdd_comm K V (obsFn K A V m ρs _), ← linAdd_assoc]
  constructor
  · rintro ⟨ρs', ⟨_, hmul'⟩, hext⟩
    refine ⟨cochainNeg K A V (ρs' (Fin.last (m + 1))), ?_⟩
    intro a
    rw [hochDiff_deg1_eval]
    simp only [cochainNeg, obsCochain, linComp_neg_right, linComp_neg_left, linNeg_neg, ← linNeg_add]
    have hlast := hmul' (Fin.last (m + 1)) (a 0) (a 1)
    have hsp := hsum_split ρs' hext (a 0) (a 1)
    have hsp2 : obsFn K A V m ρs (fun i => if i.val = 0 then a 0 else a 1) = obsFn K A V m ρs a := by
      apply congrArg (obsFn K A V m ρs)
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
    rw [hsp2] at hsp
    have heq : (ρs' (Fin.last (m + 1))).fn (fun _ => A.mul (a 0) (a 1)) =
        linAdd K V
          (linAdd K V
            (linComp K V (ρ.act (a 0)) ((ρs' (Fin.last (m + 1))).fn (fun _ => a 1)))
            (linComp K V ((ρs' (Fin.last (m + 1))).fn (fun _ => a 0)) (ρ.act (a 1))))
          (obsFn K A V m ρs a) := hlast.trans hsp
    rw [heq, linAdd_comm K V (linNeg K V _), linAdd_assoc, linAdd_comm K V (obsFn K A V m ρs a), ← linAdd_assoc, linAdd_neg_cancel, linZero_add]
  · rintro ⟨g, hg⟩
    let ρm1 : HochCochain K A V 1 := cochainNeg K A V g
    let ρs' : Fin (m + 2) → HochCochain K A V 1 := Fin.lastCases ρm1 ρs
    have hext : ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k := fun k => Fin.lastCases_castSucc k
    have hlast_eq : ρs' (Fin.last (m + 1)) = ρm1 := Fin.lastCases_last
    refine ⟨ρs', ⟨?_, ?_⟩, hext⟩
    · intro a
      have hz : ρs' 0 = ρs 0 := hext 0
      rw [hz, h0]
    · intro k a b
      cases k using Fin.lastCases with
      | last =>
        refine Eq.trans (b := linSum K V (fun j : Fin (m + 2) =>
          linComp K V ((ρs' j).fn (fun _ => a))
            ((ρs' ⟨m + 1 - j.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).fn (fun _ => b))))
          ?_ (linSum_congr K V _ _ (fun _ => rfl))
        rw [hsum_split ρs' hext a b, hlast_eq]
        let ab : Fin 2 → A.Carrier := fun i => if i.val = 0 then a else b
        have hab := hg ab
        rw [hochDiff_deg1_eval] at hab
        have h0ab : ab 0 = a := rfl
        have h1ab : ab 1 = b := rfl
        rw [h0ab, h1ab] at hab
        simp only [obsCochain] at hab
        -- hab : (ρ(a) g(b) + g(a) ρ(b)) - g(ab) = obs(a, b)
        -- we want: -g(ab) = (ρ(a)(-g(b)) + (-g(a))ρ(b)) + obs(a, b)
        simp only [ρm1, cochainNeg, linComp_neg_right, linComp_neg_left, ← linNeg_add]
        rw [← hab, ← linAdd_assoc, linNeg_add_cancel, linZero_add]
      | cast k =>
        rw [hext k, hmul k a b]
        apply linSum_congr; intro j
        have h1 : ρs' ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.castSucc.isLt⟩ =
                  ρs ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩ :=
          hext ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩
        have h2 : ρs' ⟨k.castSucc.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.castSucc.isLt⟩ =
                  ρs ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ :=
          hext ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
        rw [h1, h2]

private lemma part4c_gauge_obs (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (ρ1 ρ1' : HochCochain K A V 1)
    (h1 : IsFirstOrderDef K A V ρ ρ1)
    (h1' : IsFirstOrderDef K A V ρ ρ1')
    (hg : IsGaugeEquiv K A V ρ ρ1 ρ1') :
    ∃ dObs : HochCochain K A V 2,
      (∀ a, dObs.fn a =
        linAdd K V
          (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
          (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))))) ∧
      IsHochCoboundary K A V ρ dObs := by
  have _ := h1'
  rcases hg with ⟨T, hT⟩
  -- Build dObs as HochCochain 2
  let dObsFn : (Fin 2 → A.Carrier) → LinEnd K V := fun a =>
    linAdd K V
      (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
      (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))))
  let cup1 : HochCochain K A V 2 :=
    { fn := fun a => linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))
      map_add_at := fun a i x y => by
        cases i using Fin.cases with
        | zero =>
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [updAt_same, updAt_ne _ hne]
          have hc : (fun _ : Fin 1 => A.add x y) = updAt (fun _ : Fin 1 => a 0) 0 (A.add x y) := fin1_updAt_zero _ _
          have hcx : (fun _ : Fin 1 => x) = updAt (fun _ : Fin 1 => a 0) 0 x := fin1_updAt_zero _ _
          have hcy : (fun _ : Fin 1 => y) = updAt (fun _ : Fin 1 => a 0) 0 y := fin1_updAt_zero _ _
          rw [hc, hcx, hcy, ρ1.map_add_at, linComp_add_left]
        | succ i =>
          have hi0 : i = 0 := by
            cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
          subst hi0
          have hne : (0 : Fin 2) ≠ (0 : Fin 1).succ := by decide
          have h1e : (1 : Fin 2) = (0 : Fin 1).succ := rfl
          simp only [updAt_ne _ hne]; rw [h1e, updAt_same, updAt_same, updAt_same,
              fin1_updAt_zero (fun _ => a 1) (A.add x y), fin1_updAt_zero (fun _ => a 1) x,
              fin1_updAt_zero (fun _ => a 1) y, ρ1.map_add_at, linComp_add_right]
      map_smul_at := fun a i c x v => by
        simp only [linComp]
        cases i using Fin.cases with
        | zero =>
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [updAt_same, updAt_ne _ hne]
          have hcx : (fun _ : Fin 1 => A.smul c x) = updAt (fun _ : Fin 1 => a 0) 0 (A.smul c x) := fin1_updAt_zero _ _
          have hx : (fun _ : Fin 1 => x) = updAt (fun _ : Fin 1 => a 0) 0 x := fin1_updAt_zero _ _
          rw [hcx, hx, ρ1.map_smul_at]
        | succ i =>
          have hi0 : i = 0 := by
            cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
          subst hi0
          have hne : (0 : Fin 2) ≠ (0 : Fin 1).succ := by decide
          have h1e : (1 : Fin 2) = (0 : Fin 1).succ := rfl
          simp only [updAt_ne _ hne]; rw [h1e, updAt_same, updAt_same,
              fin1_updAt_zero (fun _ => a 1) (A.smul c x), fin1_updAt_zero (fun _ => a 1) x,
              ρ1.map_smul_at, (ρ1.fn (fun _ => a 0)).map_smul] }
  let cup1' : HochCochain K A V 2 :=
    { fn := fun a => linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1))
      map_add_at := fun a i x y => by
        cases i using Fin.cases with
        | zero =>
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [updAt_same, updAt_ne _ hne]
          have hc : (fun _ : Fin 1 => A.add x y) = updAt (fun _ : Fin 1 => a 0) 0 (A.add x y) := fin1_updAt_zero _ _
          have hcx : (fun _ : Fin 1 => x) = updAt (fun _ : Fin 1 => a 0) 0 x := fin1_updAt_zero _ _
          have hcy : (fun _ : Fin 1 => y) = updAt (fun _ : Fin 1 => a 0) 0 y := fin1_updAt_zero _ _
          rw [hc, hcx, hcy, ρ1'.map_add_at, linComp_add_left]
        | succ i =>
          have hi0 : i = 0 := by
            cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
          subst hi0
          have hne : (0 : Fin 2) ≠ (0 : Fin 1).succ := by decide
          have h1e : (1 : Fin 2) = (0 : Fin 1).succ := rfl
          simp only [updAt_ne _ hne]; rw [h1e, updAt_same, updAt_same, updAt_same,
              fin1_updAt_zero (fun _ => a 1) (A.add x y), fin1_updAt_zero (fun _ => a 1) x,
              fin1_updAt_zero (fun _ => a 1) y, ρ1'.map_add_at, linComp_add_right]
      map_smul_at := fun a i c x v => by
        simp only [linComp]
        cases i using Fin.cases with
        | zero =>
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [updAt_same, updAt_ne _ hne]
          have hcx : (fun _ : Fin 1 => A.smul c x) = updAt (fun _ : Fin 1 => a 0) 0 (A.smul c x) := fin1_updAt_zero _ _
          have hx : (fun _ : Fin 1 => x) = updAt (fun _ : Fin 1 => a 0) 0 x := fin1_updAt_zero _ _
          rw [hcx, hx, ρ1'.map_smul_at]
        | succ i =>
          have hi0 : i = 0 := by
            cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
          subst hi0
          have hne : (0 : Fin 2) ≠ (0 : Fin 1).succ := by decide
          have h1e : (1 : Fin 2) = (0 : Fin 1).succ := rfl
          simp only [updAt_ne _ hne]; rw [h1e, updAt_same, updAt_same,
              fin1_updAt_zero (fun _ => a 1) (A.smul c x), fin1_updAt_zero (fun _ => a 1) x,
              ρ1'.map_smul_at, (ρ1'.fn (fun _ => a 0)).map_smul] }
  let dObs : HochCochain K A V 2 := cochainSub K A V cup1' cup1
  -- Explicit 1-cochain η(a) = (T ∘ ρ1(a) - ρ1(a) ∘ T) + (T ∘ ρ(a) ∘ T - ρ(a) ∘ T^2)
  let η : HochCochain K A V 1 :=
    { fn := fun t =>
        linAdd K V
          (linAdd K V (linComp K V T (ρ1.fn t)) (linNeg K V (linComp K V (ρ1.fn t) T)))
          (linAdd K V (linComp K V T (linComp K V (ρ.act (t 0)) T))
                      (linNeg K V (linComp K V (ρ.act (t 0)) (linComp K V T T))))
      map_add_at := fun t i x y => by
        have hi0 : i = 0 := by
          cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
        subst hi0
        simp only [updAt_same, ρ1.map_add_at, ρ.map_add, linComp_add_left, linComp_add_right,
                   linNeg_add, linAdd_four_swap]
      map_smul_at := fun t i c x v => by
        have hi0 : i = 0 := by
          cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
        subst hi0
        simp only [updAt_same, linAdd, linComp, linNeg]
        have hneg : ∀ w, V.neg (V.smul c w) = V.smul c (V.neg w) :=
          fun w => altSignV_smul K V 1 c w
        rw [ρ1.map_smul_at, T.map_smul, ρ1.map_smul_at, hneg,
            ρ.map_smul, T.map_smul, ρ.map_smul, hneg,
            ← V.smul_add, ← V.smul_add, ← V.smul_add] }
  refine ⟨dObs, fun _ => rfl, η, ?_⟩
  intro a
  rw [hochDiff_deg1_eval]
  -- Extract ρ1'(x) = ρ1(x) + (ρ(x) T - T ρ(x))
  have hρ1' : ∀ x, ρ1'.fn (fun _ => x) =
      linAdd K V (ρ1.fn (fun _ => x))
                 (linAdd K V (linComp K V (ρ.act x) T) (linNeg K V (linComp K V T (ρ.act x)))) := by
    intro x
    have hx := hT x
    have h2 := congrArg (fun z => linAdd K V (ρ1.fn (fun _ => x)) z) hx
    rw [linAdd_comm K V (ρ1.fn (fun _ => x)), linAdd_assoc, linNeg_add_cancel, linAdd_zero] at h2
    exact h2
  -- Expand LHS = δ^1(η)(a 0, a 1) and RHS = dObs(a 0, a 1)
  -- Split δ^1(η) into 4 pieces corresponding to the 4 summands of η!
  let x := a 0
  let y := a 1
  let rx := ρ.act x
  let ry := ρ.act y
  let f1x := ρ1.fn (fun _ => x)
  let f1y := ρ1.fn (fun _ => y)
  have hδ1 :
      linAdd K V
        (linAdd K V (linComp K V rx (linComp K V T f1y))
                    (linComp K V (linComp K V T f1x) ry))
        (linNeg K V (linComp K V T (ρ1.fn (fun _ => A.mul x y)))) =
      linComp K V (linAdd K V (linComp K V rx T) (linNeg K V (linComp K V T rx))) f1y := by
    rw [h1 x y, linComp_add_right, linNeg_add, linComp_add_left, linComp_neg_left]
    simp only [linComp_assoc]
    rw [linAdd_comm K V (linNeg K V (linComp K V T (linComp K V rx f1y))),
        linAdd_assoc K V (linComp K V rx (linComp K V T f1y)),
        ← linAdd_assoc K V (linComp K V T (linComp K V f1x ry)),
        linAdd_neg_cancel, linZero_add]
  have hδ2 :
      linAdd K V
        (linAdd K V (linComp K V rx (linNeg K V (linComp K V f1y T)))
                    (linComp K V (linNeg K V (linComp K V f1x T)) ry))
        (linNeg K V (linNeg K V (linComp K V (ρ1.fn (fun _ => A.mul x y)) T))) =
      linComp K V f1x (linAdd K V (linComp K V ry T) (linNeg K V (linComp K V T ry))) := by
    rw [h1 x y, linNeg_neg, linComp_add_left, linComp_add_right, linComp_neg_right,
        linComp_neg_right, linComp_neg_left]
    simp only [linComp_assoc]
    rw [linAdd_assoc K V (linNeg K V (linComp K V rx (linComp K V f1y T))),
        linAdd_comm K V (linNeg K V (linComp K V f1x (linComp K V T ry))),
        ← linAdd_assoc K V (linNeg K V (linComp K V rx (linComp K V f1y T))),
        ← linAdd_assoc K V (linNeg K V (linComp K V rx (linComp K V f1y T))),
        linNeg_add_cancel, linZero_add]
  have hδ34 :
      linAdd K V
        (linAdd K V
          (linComp K V rx (linAdd K V (linComp K V T (linComp K V ry T)) (linNeg K V (linComp K V ry (linComp K V T T)))))
          (linComp K V (linAdd K V (linComp K V T (linComp K V rx T)) (linNeg K V (linComp K V rx (linComp K V T T)))) ry))
        (linNeg K V (linAdd K V (linComp K V T (linComp K V (ρ.act (A.mul x y)) T))
                                (linNeg K V (linComp K V (ρ.act (A.mul x y)) (linComp K V T T))))) =
      linComp K V
        (linAdd K V (linComp K V rx T) (linNeg K V (linComp K V T rx)))
        (linAdd K V (linComp K V ry T) (linNeg K V (linComp K V T ry))) := by
    rw [ρ.map_mul, linComp_add_right, linComp_add_left, linComp_neg_right, linComp_neg_left,
        linNeg_add, linNeg_neg, linComp_add_left, linComp_add_right, linComp_add_right,
        linComp_neg_left, linComp_neg_right, linComp_neg_right, linComp_neg_left, linNeg_neg]
    simp only [linComp_assoc]
    -- Cancel -(rx ry T T) + (rx ry T T)
    let U1 := linComp K V rx (linComp K V T (linComp K V ry T))
    let U2 := linComp K V rx (linComp K V ry (linComp K V T T))
    let U3 := linComp K V T (linComp K V rx (linComp K V T ry))
    let U4 := linComp K V rx (linComp K V T (linComp K V T ry))
    let U5 := linComp K V T (linComp K V rx (linComp K V ry T))
    change linAdd K V
      (linAdd K V (linAdd K V U1 (linNeg K V U2)) (linAdd K V U3 (linNeg K V U4)))
      (linAdd K V (linNeg K V U5) U2) =
      linAdd K V (linAdd K V U1 (linNeg K V U4)) (linAdd K V (linNeg K V U5) U3)
    rw [linAdd_four_swap K V U1 (linNeg K V U2) U3 (linNeg K V U4),
        linAdd_assoc K V (linAdd K V U1 U3) (linAdd K V (linNeg K V U2) (linNeg K V U4)),
        linAdd_comm K V (linNeg K V U5) U2,
        linAdd_four_swap K V (linNeg K V U2) (linNeg K V U4) U2 (linNeg K V U5),
        linNeg_add_cancel, linZero_add,
        linAdd_four_swap K V U1 U3 (linNeg K V U4) (linNeg K V U5),
        linAdd_comm K V U3 (linNeg K V U5)]
  -- Combine hδ1, hδ2, hδ34
  have hLHS :
      linAdd K V
        (linAdd K V (linComp K V (ρ.act (a 0)) (η.fn (fun _ => a 1)))
                    (linComp K V (η.fn (fun _ => a 0)) (ρ.act (a 1))))
        (linNeg K V (η.fn (fun _ => A.mul (a 0) (a 1)))) =
      linAdd K V
        (linAdd K V
          (linComp K V (linAdd K V (linComp K V rx T) (linNeg K V (linComp K V T rx))) f1y)
          (linComp K V f1x (linAdd K V (linComp K V ry T) (linNeg K V (linComp K V T ry)))))
        (linComp K V
          (linAdd K V (linComp K V rx T) (linNeg K V (linComp K V T rx)))
          (linAdd K V (linComp K V ry T) (linNeg K V (linComp K V T ry)))) := by
    rw [← hδ1, ← hδ2, ← hδ34]
    -- Pure abelian group rearrangement of 3-way sums
    let A1 := linComp K V rx (linComp K V T f1y)
    let A2 := linComp K V rx (linNeg K V (linComp K V f1y T))
    let A3 := linComp K V rx (linAdd K V (linComp K V T (linComp K V ry T)) (linNeg K V (linComp K V ry (linComp K V T T))))
    let B1 := linComp K V (linComp K V T f1x) ry
    let B2 := linComp K V (linNeg K V (linComp K V f1x T)) ry
    let B3 := linComp K V (linAdd K V (linComp K V T (linComp K V rx T)) (linNeg K V (linComp K V rx (linComp K V T T)))) ry
    let C1 := linNeg K V (linComp K V T (ρ1.fn (fun _ => A.mul x y)))
    let C2 := linNeg K V (linNeg K V (linComp K V (ρ1.fn (fun _ => A.mul x y)) T))
    let C3 := linNeg K V (linAdd K V (linComp K V T (linComp K V (ρ.act (A.mul x y)) T))
                                     (linNeg K V (linComp K V (ρ.act (A.mul x y)) (linComp K V T T))))
    -- Expand η once at the top level
    have hη_exp :
        linAdd K V
          (linAdd K V (linComp K V (ρ.act (a 0)) (η.fn (fun _ => a 1)))
                      (linComp K V (η.fn (fun _ => a 0)) (ρ.act (a 1))))
          (linNeg K V (η.fn (fun _ => A.mul (a 0) (a 1)))) =
        linAdd K V
          (linAdd K V (linAdd K V (linAdd K V A1 A2) A3) (linAdd K V (linAdd K V B1 B2) B3))
          (linAdd K V (linAdd K V C1 C2) C3) := by
      show linAdd K V
        (linAdd K V
          (linComp K V rx (linAdd K V (linAdd K V (linComp K V T f1y) (linNeg K V (linComp K V f1y T)))
                                      (linAdd K V (linComp K V T (linComp K V ry T)) (linNeg K V (linComp K V ry (linComp K V T T))))))
          (linComp K V (linAdd K V (linAdd K V (linComp K V T f1x) (linNeg K V (linComp K V f1x T)))
                                   (linAdd K V (linComp K V T (linComp K V rx T)) (linNeg K V (linComp K V rx (linComp K V T T))))) ry))
        (linNeg K V (linAdd K V (linAdd K V (linComp K V T (ρ1.fn (fun _ => A.mul x y))) (linNeg K V (linComp K V (ρ1.fn (fun _ => A.mul x y)) T)))
                                (linAdd K V (linComp K V T (linComp K V (ρ.act (A.mul x y)) T)) (linNeg K V (linComp K V (ρ.act (A.mul x y)) (linComp K V T T)))))) = _
      rw [linComp_add_right K V rx (linAdd K V (linComp K V T f1y) (linNeg K V (linComp K V f1y T))),
          linComp_add_right K V rx (linComp K V T f1y),
          linComp_add_left K V (linAdd K V (linComp K V T f1x) (linNeg K V (linComp K V f1x T))),
          linComp_add_left K V (linComp K V T f1x),
          linNeg_add K V (linAdd K V (linComp K V T (ρ1.fn (fun _ => A.mul x y))) (linNeg K V (linComp K V (ρ1.fn (fun _ => A.mul x y)) T))),
          linNeg_add K V (linComp K V T (ρ1.fn (fun _ => A.mul x y)))]
    rw [hη_exp,
        linAdd_four_swap K V (linAdd K V A1 A2) A3 (linAdd K V B1 B2) B3,
        linAdd_four_swap K V (linAdd K V (linAdd K V A1 A2) (linAdd K V B1 B2)) (linAdd K V A3 B3)
                             (linAdd K V C1 C2) C3,
        linAdd_four_swap K V A1 A2 B1 B2,
        linAdd_four_swap K V (linAdd K V A1 B1) (linAdd K V A2 B2) C1 C2]
  rw [hLHS]
  -- Simplify RHS = ρ1'(x) ρ1'(y) - ρ1(x) ρ1(y)
  change _ = linAdd K V (linComp K V (ρ1'.fn (fun _ => x)) (ρ1'.fn (fun _ => y)))
                        (linNeg K V (linComp K V f1x f1y))
  rw [hρ1' x, hρ1' y]
  let DX := linAdd K V (linComp K V rx T) (linNeg K V (linComp K V T rx))
  let DY := linAdd K V (linComp K V ry T) (linNeg K V (linComp K V T ry))
  change linAdd K V (linAdd K V (linComp K V DX f1y) (linComp K V f1x DY)) (linComp K V DX DY) =
         linAdd K V (linComp K V (linAdd K V f1x DX) (linAdd K V f1y DY))
                    (linNeg K V (linComp K V f1x f1y))
  rw [linComp_add_left K V f1x DX, linComp_add_right K V f1x f1y DY, linComp_add_right K V DX f1y DY,
      linAdd_assoc K V (linComp K V f1x f1y),
      linAdd_assoc K V (linComp K V f1x f1y),
      linAdd_comm K V (linComp K V f1x f1y),
      linAdd_assoc K V _ (linNeg K V (linComp K V f1x f1y)),
      linNeg_add_cancel, linAdd_zero,
      ← linAdd_assoc K V (linComp K V f1x DY),
      linAdd_comm K V (linComp K V f1x DY) (linComp K V DX f1y)]

end Part4

/-! ## Section 5: Part 5 — Separable / Semisimple Vanishing -/

section Part5

private def prependVec {α : Type} {n : Nat} (x : α) (a : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases x a

private lemma prependVec_zero {α : Type} {n : Nat} (x : α) (a : Fin n → α) :
    prependVec x a 0 = x := rfl

private lemma tailVec_prependVec {α : Type} {n : Nat} (x : α) (a : Fin n → α) :
    tailVec (prependVec x a) = a := by
  funext j; rfl

private lemma initVec_prependVec {α : Type} {n : Nat} (x : α) (a : Fin (n + 1) → α) :
    initVec (prependVec x a) = prependVec x (initVec a) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rfl

private lemma prependVec_last {α : Type} {n : Nat} (x : α) (a : Fin (n + 1) → α) :
    prependVec x a (Fin.last (n + 1)) = a (Fin.last n) := rfl

private lemma mulAt_zero_prependVec {K : CRing} {A : KAlg K} {n : Nat}
    (x : A.Carrier) (a : Fin (n + 1) → A.Carrier) :
    mulAt (0 : Fin (n + 1)) (prependVec x a) = prependVec (A.mul x (a 0)) (tailVec a) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [mulAt, Fin.val_zero, Nat.lt_irrefl, ↓reduceIte, prependVec]
    rfl
  | succ j =>
    simp only [mulAt, Fin.val_zero, Fin.val_succ, prependVec]
    have h1 : ¬ (j.val + 1 < 0) := by omega
    have h2 : ¬ (j.val + 1 = 0) := by omega
    simp only [h1, h2, ↓reduceIte]
    rfl

private lemma mulAt_succ_prependVec {K : CRing} {A : KAlg K} {n : Nat}
    (x : A.Carrier) (i : Fin n) (a : Fin (n + 1) → A.Carrier) :
    mulAt i.succ (prependVec x a) = prependVec x (mulAt i a) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [mulAt, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
    rfl
  | succ j =>
    simp only [mulAt, Fin.val_succ, prependVec, Fin.cases_succ]
    by_cases h1 : j.val < i.val
    · rw [if_pos (by omega), if_pos h1]
      have hcs : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      rw [hcs, Fin.cases_succ]
    · rw [if_neg (by omega), if_neg h1]
      by_cases h2 : j.val = i.val
      · rw [if_pos (by omega), if_pos h2]
        have hcs : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
        rw [hcs, Fin.cases_succ]
      · rw [if_neg (by omega), if_neg h2]

private lemma prependVec_updAt_succ {α : Type} {n : Nat} (x : α) (a : Fin n → α) (i : Fin n) (y : α) :
    prependVec x (updAt a i y) = updAt (prependVec x a) i.succ y := by
  funext j
  cases j using Fin.cases with
  | zero =>
    have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp only [prependVec, updAt, hne, ↓reduceIte, Fin.cases_zero]
  | succ j =>
    simp only [prependVec, updAt, Fin.cases_succ]
    by_cases h : j = i
    · subst h; simp only [↓reduceIte]
    · have h' : j.succ ≠ i.succ := fun hs => h (fin_succ_inj hs)
      simp only [h, h', ↓reduceIte]

private lemma prependVec_updAt_zero {α : Type} {n : Nat} (x y : α) (a : Fin n → α) :
    prependVec y a = updAt (prependVec x a) 0 y := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [prependVec, updAt, ↓reduceIte, Fin.cases_zero]
  | succ j =>
    have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
    simp only [prependVec, updAt, hne, ↓reduceIte, Fin.cases_succ]

/-- Contracting homotopy `s^n : C^{n+1}(A, End_K(V)) → C^n(A, End_K(V))` from a separability idempotent. -/
private def sepHomotopy (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (e : SepIdempotent K A) {n : Nat} (f : HochCochain K A V (n + 1)) : HochCochain K A V n where
  fn := fun a =>
    linSum K V (fun k : Fin e.len => linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) a)))
  map_add_at := fun a i x y => by
    rw [← linSum_add]
    apply linSum_congr; intro k
    rw [prependVec_updAt_succ, prependVec_updAt_succ, prependVec_updAt_succ,
        f.map_add_at, linComp_add_right]
  map_smul_at := fun a i c x v => by
    simp only [linSum_toFun]
    rw [← modSum_smul]
    have hc :
        (fun k : Fin e.len => (linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) (updAt a i (A.smul c x))))).toFun v) =
        (fun k : Fin e.len => V.smul c ((linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) (updAt a i x)))).toFun v)) := by
      funext k
      simp only [linComp]
      rw [prependVec_updAt_succ, prependVec_updAt_succ, f.map_smul_at, (ρ.act (e.u k)).map_smul]
    rw [hc]

private lemma part5_separable_vanish (K : CRing) (A : KAlg K) (V : KMod K) (ρ : AlgRep K A V)
    (e : SepIdempotent K A) (n : Nat) (f : HochCochain K A V (n + 1))
    (hf : IsHochCocycle K A V ρ f) :
    IsHochCoboundary K A V ρ f := by
  refine ⟨sepHomotopy K A V ρ e f, ?_⟩
  intro a
  -- Since δ^{n+1} f = 0, we have s^{n+1}(δ^{n+1} f)(a) = 0, and
  -- δ^n(s^n f)(a) + s^{n+1}(δ^{n+1} f)(a) = f(a)!
  have hzero : linSum K V (fun k : Fin e.len =>
      linComp K V (ρ.act (e.u k)) (hochDiffFn K A V ρ f (prependVec (e.v k) a))) = linZero K V := by
    rw [linSum_congr K V _ (fun _ => linZero K V) (fun k => by rw [hf (prependVec (e.v k) a), linComp_zero]),
        linSum_zero]
  -- Expand s^{n+1}(δ^{n+1} f)(a)
  have hexpand :
      linSum K V (fun k : Fin e.len =>
        linComp K V (ρ.act (e.u k)) (hochDiffFn K A V ρ f (prependVec (e.v k) a))) =
      linAdd K V (f.fn a) (linNeg K V (hochDiffFn K A V ρ (sepHomotopy K A V ρ e f) a)) := by
    -- Expand each term inside the sum
    have hterm : ∀ k : Fin e.len,
        linComp K V (ρ.act (e.u k)) (hochDiffFn K A V ρ f (prependVec (e.v k) a)) =
        linAdd K V
          (linAdd K V
            (linComp K V (linComp K V (ρ.act (e.u k)) (ρ.act (e.v k))) (f.fn a))
            (linAdd K V
              (linNeg K V (linComp K V (ρ.act (e.u k)) (f.fn (prependVec (A.mul (e.v k) (a 0)) (tailVec a)))))
              (linNeg K V (linSum K V (fun i : Fin n =>
                altSign K V (i.val + 1) (linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) (mulAt i a)))))))))
          (linNeg K V (altSign K V (n + 1)
            (linComp K V (linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) (initVec a)))) (ρ.act (a (Fin.last n)))))) := by
      intro k
      simp only [hochDiffFn, prependVec_zero, tailVec_prependVec, initVec_prependVec, prependVec_last,
                 linComp_add_right, linComp_assoc]
      congr 1
      · congr 1
        rw [linSum_succ_zero, linComp_add_right, linSum_comp_left]
        congr 1
        · simp only [Fin.val_zero, altSign, mulAt_zero_prependVec, linComp_neg_right]
        · rw [← linSum_neg]
          apply linSum_congr; intro i
          simp only [Fin.val_succ, altSign, mulAt_succ_prependVec, linComp_neg_right, altSign_comp_left]
      · simp only [altSign, linComp_neg_right, altSign_comp_left]
    rw [linSum_congr K V _ _ hterm, linSum_add, linSum_add, linSum_add,
        ← linSum_comp_right, e.mul_sum_one V ρ, linId_comp,
        linSum_neg, linSum_neg, linSum_neg]
    -- Apply separability centrality to the `a 0` term!
    let F : A.Carrier → A.Carrier → LinEnd K V :=
      fun x y => linComp K V (ρ.act x) (f.fn (prependVec y (tailVec a)))
    have hcent := e.central V (a 0) F
      (fun x y z => by simp only [F, ρ.map_add, linComp_add_left])
      (fun x y z => by
        simp only [F]
        rw [prependVec_updAt_zero (A.zero) (A.add y z), prependVec_updAt_zero (A.zero) y,
            prependVec_updAt_zero (A.zero) z, f.map_add_at, linComp_add_right])
      (fun c x y w => by simp only [F, linComp]; exact ρ.map_smul c x _)
      (fun c x y w => by
        simp only [F, linComp]
        rw [prependVec_updAt_zero (A.zero) (A.smul c y), prependVec_updAt_zero (A.zero) y,
            f.map_smul_at, (ρ.act x).map_smul])
    have hcent' :
        linSum K V (fun k : Fin e.len => linComp K V (ρ.act (e.u k)) (f.fn (prependVec (A.mul (e.v k) (a 0)) (tailVec a)))) =
        linComp K V (ρ.act (a 0)) ((sepHomotopy K A V ρ e f).fn (tailVec a)) := by
      rw [← hcent]
      simp only [F, sepHomotopy, linSum_comp_left]
      apply linSum_congr; intro k
      rw [ρ.map_mul, linComp_assoc]
    rw [hcent']
    -- Swap sum in middle term and pull out altSign in last term
    have hmid :
        linSum K V (fun k : Fin e.len =>
          linSum K V (fun i : Fin n =>
            altSign K V (i.val + 1) (linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) (mulAt i a)))))) =
        linSum K V (fun i : Fin n =>
          altSign K V (i.val + 1) ((sepHomotopy K A V ρ e f).fn (mulAt i a))) := by
      rw [linSum_swap]
      apply linSum_congr; intro i
      exact (linSum_altSign K V (i.val + 1) _).symm
    have hlast :
        linSum K V (fun k : Fin e.len =>
          altSign K V (n + 1)
            (linComp K V (linComp K V (ρ.act (e.u k)) (f.fn (prependVec (e.v k) (initVec a)))) (ρ.act (a (Fin.last n))))) =
        altSign K V (n + 1) (linComp K V ((sepHomotopy K A V ρ e f).fn (initVec a)) (ρ.act (a (Fin.last n)))) := by
      rw [← linSum_altSign, ← linSum_comp_right]
      rfl
    rw [hmid, hlast]
    simp only [hochDiffFn, linNeg_add, linAdd_assoc]
  rw [hexpand] at hzero
  exact ((linAdd_eq_zero_iff K V _ _).mp hzero).symm

end Part5

/-! ## Section 6: Part 6 — Non-semisimple sharpness witness `K[x]/(x^2)` -/

section Part6

private lemma ring_mul_zero (K : CRing) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h1 := congrArg (fun z => K.add z (K.neg (K.mul a K.zero))) h
  rw [K.add_assoc, K.add_neg_cancel, K.add_comm _ K.zero, K.zero_add] at h1
  exact h1

private lemma ring_neg_zero (K : CRing) : K.neg K.zero = K.zero :=
  mod_neg_zero K (selfMod K)

private lemma ring_zero_mul (K : CRing) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, ring_mul_zero]

private lemma ring_right_distrib (K : CRing) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private lemma part6_dualNum_witness (K : CRing) (hK : K.one ≠ K.zero) :
    ∃ ρ1 : HochCochain K (dualNumAlg K) (selfMod K) 1,
      IsFirstOrderDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
      ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
      ∃ obs : HochCochain K (dualNumAlg K) (selfMod K) 2,
        (∀ a, obs.fn a =
          linComp K (selfMod K) (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))) ∧
        IsHochCocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs ∧
        ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs := by
  let ρ1 : HochCochain K (dualNumAlg K) (selfMod K) 1 :=
    { fn := fun t =>
        { toFun := fun v => K.mul (t 0).2 v
          map_add := fun x y => K.left_distrib (t 0).2 x y
          map_smul := fun c x =>
            (K.mul_assoc (t 0).2 c x).symm.trans
              ((congrArg (fun z => K.mul z x) (K.mul_comm (t 0).2 c)).trans (K.mul_assoc c (t 0).2 x)) }
      map_add_at := fun t i x y => by
        have hi0 : i = 0 := by
          cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
        subst hi0
        apply linEnd_ext; intro v
        show K.mul (K.add x.2 y.2) v = K.add (K.mul x.2 v) (K.mul y.2 v)
        exact ring_right_distrib K x.2 y.2 v
      map_smul_at := fun t i c x v => by
        have hi0 : i = 0 := by
          cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
        subst hi0
        exact K.mul_assoc c x.2 v }
  -- 1. ρ1 is a first-order deformation
  have hdef1 : IsFirstOrderDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 := by
    intro a b
    apply linEnd_ext; intro v
    show K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) v =
         K.add (K.mul a.1 (K.mul b.2 v)) (K.mul a.2 (K.mul b.1 v))
    exact (ring_right_distrib K (K.mul a.1 b.2) (K.mul a.2 b.1) v).trans
      (congrArg₂ K.add (K.mul_assoc a.1 b.2 v) (K.mul_assoc a.2 b.1 v))
  -- 2. ρ1 is NOT a 1-coboundary
  have hnotB1 : ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 := by
    rintro ⟨T, hT⟩
    let eps : (dualNumAlg K).Carrier := (K.zero, K.one)
    have he := hT (fun _ => eps)
    rw [hochDiff_deg0_eval] at he
    have hv := congrArg (fun f : LinEnd K (selfMod K) => f.toFun K.one) he
    have hT0 : (T.fn Fin.elim0).toFun K.zero = K.zero := linEnd_map_zero (T.fn Fin.elim0)
    have hL1 : K.mul K.zero ((T.fn Fin.elim0).toFun K.one) = K.zero := ring_zero_mul K _
    have hL2 : (T.fn Fin.elim0).toFun (K.mul K.zero K.one) = K.zero := by
      rw [ring_zero_mul]; exact hT0
    have hL : K.add (K.mul K.zero ((T.fn Fin.elim0).toFun K.one))
                    (K.neg ((T.fn Fin.elim0).toFun (K.mul K.zero K.one))) = K.zero := by
      rw [hL1, hL2, ring_neg_zero K, K.zero_add]
    have hR : K.mul K.one K.one = K.one := K.one_mul K.one
    exact hK (hR.symm.trans (hv.symm.trans hL))
  -- 3. Build obs_2(ρ1) as HochCochain 2 via obsCochain at m = 1
  let ρ0 : HochCochain K (dualNumAlg K) (selfMod K) 1 :=
    { fn := fun t => (dualNumAugRep K).act (t 0)
      map_add_at := fun t i x y => by
        have hi0 : i = 0 := by
          cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
        subst hi0
        simp only [updAt_same, (dualNumAugRep K).map_add]
      map_smul_at := fun t i c x v => by
        have hi0 : i = 0 := by
          cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i
        subst hi0
        simp only [updAt_same]
        exact (dualNumAugRep K).map_smul c x v }
  let ρs : Fin 2 → HochCochain K (dualNumAlg K) (selfMod K) 1 := fun i => if i.val = 0 then ρ0 else ρ1
  have hOrder1 : IsOrderMDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) 1 ρs := by
    refine ⟨fun _ => rfl, ?_⟩
    intro k a b
    cases k using Fin.cases with
    | zero =>
      simp only [ρs, ρ0, Fin.val_zero, Fin.val_last, Nat.sub_zero, ↓reduceIte, linSum, linZero_add, (dualNumAugRep K).map_mul]
    | succ k =>
      have hk0 : k = 0 := by
        cases k using Fin.cases with | zero => rfl | succ k => exact Fin.elim0 k
      subst hk0
      simp only [ρs, ρ0, Fin.val_succ, linSum, linZero_add]
      exact hdef1 a b
  let obs := obsCochain K (dualNumAlg K) (selfMod K) 1 ρs
  have hobs_eq : ∀ a, obs.fn a =
      linComp K (selfMod K) (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1)) := by
    intro a
    simp only [obs, obsCochain, obsFn, linSum, linZero_add, ρs]
    rfl
  have hobs_cocyc : IsHochCocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs :=
    obs_is_cocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) 1 ρs hOrder1
  -- 4. obs is NOT a 2-coboundary
  have hnotB2 : ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs := by
    rintro ⟨η, hη⟩
    let eps : (dualNumAlg K).Carrier := (K.zero, K.one)
    have he := hη (fun _ => eps)
    rw [hochDiff_deg1_eval, hobs_eq] at he
    have hv := congrArg (fun f : LinEnd K (selfMod K) => f.toFun K.one) he
    have heps2 : (dualNumAlg K).mul eps eps = (dualNumAlg K).zero := by
      show (K.mul K.zero K.zero, K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = (K.zero, K.zero)
      rw [ring_zero_mul, ring_zero_mul, ring_mul_zero, K.zero_add]
    have hη0 : η.fn (fun _ => (dualNumAlg K).zero) = linZero K (selfMod K) := by
      rw [fin1_updAt_zero (fun _ => eps) (dualNumAlg K).zero]
      exact cochain_map_zero_at K (dualNumAlg K) (selfMod K) η _ 0
    have hL1 : K.mul K.zero ((η.fn (fun _ => eps)).toFun K.one) = K.zero := ring_zero_mul K _
    have hL2 : (η.fn (fun _ => eps)).toFun (K.mul K.zero K.one) = K.zero := by
      rw [ring_zero_mul]; exact linEnd_map_zero (η.fn (fun _ => eps))
    have hL3 : (η.fn (fun _ => (dualNumAlg K).mul eps eps)).toFun K.one = K.zero := by
      rw [heps2, hη0]; rfl
    have hL : K.add (K.add (K.mul K.zero ((η.fn (fun _ => eps)).toFun K.one))
                           ((η.fn (fun _ => eps)).toFun (K.mul K.zero K.one)))
                    (K.neg ((η.fn (fun _ => (dualNumAlg K).mul eps eps)).toFun K.one)) = K.zero := by
      rw [hL1, hL2, hL3, K.zero_add, ring_neg_zero K, K.zero_add]
    have hR : K.mul K.one (K.mul K.one K.one) = K.one := by
      rw [K.one_mul, K.one_mul]
    exact hK (hR.symm.trans (hv.symm.trans hL))
  exact ⟨ρ1, hdef1, hnotB1, obs, hobs_eq, hobs_cocyc, hnotB2⟩

end Part6

/-- Complete constructive proof of `OMA.S_mo_108790.main`. -/
theorem main_proof : type_of% @OMA.S_mo_108790.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro K A V ρ n
    exact ⟨fun f => ⟨hochDiff K A V ρ f, fun _ => rfl, hochDiff_sq_zero K A V ρ f⟩,
           barToHoch_hochToBar K A V ρ,
           hochToBar_barToHoch K A V ρ,
           barDiff_hochToBar K A V ρ⟩
  · -- Part 2
    exact part2_deg0
  · -- Part 3
    intro K A V ρ ρ1
    exact ⟨part3a_firstOrder K A V ρ ρ1,
           part3b_gauge K A V ρ ρ1,
           part3c_split K A V ρ ρ1⟩
  · -- Part 4a & 4b
    intro K A V ρ m ρs hdef
    exact ⟨obsCochain K A V m ρs, fun _ => rfl,
           obs_is_cocycle K A V ρ m ρs hdef,
           part4_lift_iff K A V ρ m ρs hdef⟩
  · -- Part 4c
    exact part4c_gauge_obs
  · -- Part 5
    exact part5_separable_vanish
  · -- Part 6
    exact part6_dualNum_witness

end OMA.P_mo_108790

theorem OMA.solution : type_of% @OMA.S_mo_108790.main :=
  OMA.P_mo_108790.main_proof
