import OMAStatements.S_mo_74589

/-!
# Proof of MO-74589: IP[poly] vs AM[poly] and PSPACE = AM[poly]

Purely constructive proof (zero `Classical.choice`, zero `structure`/`class`) of the MO-74589
main theorem.
-/

namespace OMA.P_mo_74589

open OMA.S_mo_74589

section FinSumHelpers

private theorem finSumNat_le_finSumNat {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i ≤ g i) :
    finSumNat m f ≤ finSumNat m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    change finSumNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ ≤
      finSumNat k (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    omega

private theorem finSumNat_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    finSumNat m f = finSumNat m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change finSumNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ =
      finSumNat k (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumNat_const (m c : Nat) : finSumNat m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [finSumNat]
  | succ k ih =>
    change finSumNat k (fun _ => c) + c = (k + 1) * c
    rw [ih, Nat.add_mul, Nat.one_mul]

private theorem finSumNat_zero {m : Nat} {f : Fin m → Nat} (h : ∀ i, f i = 0) :
    finSumNat m f = 0 := by
  rw [finSumNat_congr h, finSumNat_const, Nat.mul_zero]

private theorem finSumNat_add {m : Nat} (f g : Fin m → Nat) :
    finSumNat m (fun i => f i + g i) = finSumNat m f + finSumNat m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change finSumNat k (fun i => f i.castSucc + g i.castSucc) +
        (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) =
      (finSumNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) +
      (finSumNat k (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih]
    omega

private theorem finSumNat_mul_left {m : Nat} (c : Nat) (f : Fin m → Nat) :
    c * finSumNat m f = finSumNat m (fun i => c * f i) := by
  induction m with
  | zero => simp [finSumNat]
  | succ k ih =>
    change c * (finSumNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) =
      finSumNat k (fun i => c * f i.castSucc) + c * f ⟨k, Nat.lt_succ_self k⟩
    rw [Nat.mul_add, ih]

private theorem finSumNat_mul_right {m : Nat} (f : Fin m → Nat) (c : Nat) :
    finSumNat m f * c = finSumNat m (fun i => f i * c) := by
  induction m with
  | zero => simp [finSumNat]
  | succ k ih =>
    change (finSumNat k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) * c =
      finSumNat k (fun i => f i.castSucc * c) + f ⟨k, Nat.lt_succ_self k⟩ * c
    rw [Nat.add_mul, ih]

private theorem finSumNat_indicator_le_one (m : Nat) (a : Fin m) :
    finSumNat m (fun i => if i = a then 1 else 0) = 1 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    change finSumNat k (fun i => if i.castSucc = a then 1 else 0) +
        (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a then 1 else 0) = 1
    by_cases ha : a.val = k
    · have haeq : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a := Fin.ext ha.symm
      rw [if_pos haeq]
      have h0 : finSumNat k (fun i => if i.castSucc = a then 1 else 0) = 0 := by
        apply finSumNat_zero
        intro i
        have hne : i.castSucc ≠ a := fun h => by
          have := congrArg Fin.val h
          dsimp at this
          omega
        rw [if_neg hne]
      rw [h0]
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := fun h => ha (congrArg Fin.val h).symm
      rw [if_neg hne, Nat.add_zero]
      have hlt : a.val < k := by have := a.isLt; omega
      let a' : Fin k := ⟨a.val, hlt⟩
      have hcongr : ∀ i : Fin k, (if i.castSucc = a then 1 else 0) = (if i = a' then 1 else 0) := by
        intro i
        by_cases hi : i = a'
        · have hi2 : i.castSucc = a := Fin.ext (show i.val = a.val from congrArg Fin.val hi)
          rw [if_pos hi, if_pos hi2]
        · have hi2 : i.castSucc ≠ a := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          rw [if_neg hi, if_neg hi2]
      rw [finSumNat_congr hcongr, ih a']

private def findFin : (m : Nat) → (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, P =>
    if P ⟨m, Nat.lt_succ_self m⟩ then
      some ⟨m, Nat.lt_succ_self m⟩
    else
      match findFin m (fun i => P i.castSucc) with
      | none => none
      | some i => some i.castSucc

private theorem findFin_some {m : Nat} {P : Fin m → Bool} {a : Fin m}
    (h : findFin m P = some a) : P a = true := by
  induction m with
  | zero => simp [findFin] at h
  | succ k ih =>
    unfold findFin at h
    split at h
    · rename_i hp
      injection h with ha
      subst ha
      exact hp
    · cases hf : findFin k (fun i => P i.castSucc) with
      | none => rw [hf] at h; cases h
      | some i =>
        rw [hf] at h
        injection h with ha
        subst ha
        exact ih hf

private theorem findFin_none {m : Nat} {P : Fin m → Bool}
    (h : findFin m P = none) (i : Fin m) : P i = false := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    unfold findFin at h
    split at h
    · cases h
    · rename_i hlast
      cases hf : findFin k (fun j => P j.castSucc) with
      | none =>
        by_cases hi : i.val = k
        · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
          rw [hieq]
          cases hp : P ⟨k, Nat.lt_succ_self k⟩
          · rfl
          · exact absurd hp hlast
        · have hlt : i.val < k := by have := i.isLt; omega
          have := ih hf ⟨i.val, hlt⟩
          have hieq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
          rw [hieq] at this
          exact this
      | some j => rw [hf] at h; cases h

end FinSumHelpers

section Part1Poly

private def polyAddMod (p : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (· % p)
  | xs, [] => xs.map (· % p)
  | x :: xs, y :: ys => ((x + y) % p) :: polyAddMod p xs ys

private def polyScaleMod (p c : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun a => (c * a) % p)

private def polySubMod (p : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (fun b => (p - b % p) % p)
  | xs, [] => xs.map (· % p)
  | x :: xs, y :: ys => ((x + (p - y % p)) % p) :: polySubMod p xs ys

private def stripMod (p : Nat) : List Nat → List Nat
  | [] => []
  | c :: rest =>
    match stripMod p rest with
    | [] => if c % p = 0 then [] else [c % p]
    | r :: rs => (c % p) :: r :: rs

private def polyDivFactor (p a : Nat) : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: rest => polyAddMod p rest (polyScaleMod p a (polyDivFactor p a rest))

private theorem evalPolyMod_lt (p : Nat) (hp : 0 < p) (cs : List Nat) (x : Nat) :
    evalPolyMod p cs x < p := by
  cases cs with
  | nil => exact hp
  | cons c rest => exact Nat.mod_lt _ hp

private theorem evalPolyMod_map_mod (p : Nat) (cs : List Nat) (x : Nat) :
    evalPolyMod p (cs.map (· % p)) x = evalPolyMod p cs x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map, evalPolyMod, ih, Nat.mod_add_mod]

private theorem evalPolyMod_polyAddMod (p : Nat) (xs ys : List Nat) (x : Nat) :
    evalPolyMod p (polyAddMod p xs ys) x = (evalPolyMod p xs x + evalPolyMod p ys x) % p := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [polyAddMod, evalPolyMod]
    | cons y ys =>
      simp only [polyAddMod, evalPolyMod, Nat.zero_add]
      rw [evalPolyMod_map_mod]
      simp only [evalPolyMod, Nat.mod_mod]
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [polyAddMod, evalPolyMod, Nat.add_zero]
      rw [evalPolyMod_map_mod]
      simp only [evalPolyMod, Nat.mod_mod]
    | cons b ys =>
      simp only [polyAddMod, evalPolyMod, ih ys]
      rw [Nat.mod_add_mod]
      have hL : (a + b + x * ((evalPolyMod p xs x + evalPolyMod p ys x) % p)) % p =
          (a + b + x * (evalPolyMod p xs x + evalPolyMod p ys x)) % p := by
        rw [Nat.add_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hR : ((a + x * evalPolyMod p xs x) % p + (b + x * evalPolyMod p ys x) % p) % p =
          ((a + x * evalPolyMod p xs x) + (b + x * evalPolyMod p ys x)) % p := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hL, hR, Nat.mul_add]
      have hrearr : a + b + (x * evalPolyMod p xs x + x * evalPolyMod p ys x) =
          (a + x * evalPolyMod p xs x) + (b + x * evalPolyMod p ys x) := by omega
      rw [hrearr]

private theorem evalPolyMod_polyScaleMod (p c : Nat) (xs : List Nat) (x : Nat) :
    evalPolyMod p (polyScaleMod p c xs) x = (c * evalPolyMod p xs x) % p := by
  induction xs with
  | nil => simp [polyScaleMod, evalPolyMod]
  | cons a xs ih =>
    simp only [polyScaleMod, List.map, evalPolyMod] at ih ⊢
    rw [ih, Nat.mod_add_mod]
    have hL : (c * a + x * (c * evalPolyMod p xs x % p)) % p = (c * a + x * (c * evalPolyMod p xs x)) % p := by
      rw [Nat.add_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hR : (c * ((a + x * evalPolyMod p xs x) % p)) % p = (c * (a + x * evalPolyMod p xs x)) % p := by
      rw [Nat.mul_mod c, Nat.mod_mod, ← Nat.mul_mod]
    rw [hL, hR, Nat.mul_add]
    have hassoc : x * (c * evalPolyMod p xs x) = c * (x * evalPolyMod p xs x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x c, Nat.mul_assoc]
    rw [hassoc]

private theorem mod_sub_unique (p a b c : Nat) (_hp : 0 < p) (ha : a < p) (hb : b < p) (_hc : c < p)
    (h : (a + b) % p = c) : a = (c + (p - b)) % p := by
  by_cases h1 : a + b < p
  · rw [Nat.mod_eq_of_lt h1] at h
    have heq : c + (p - b) = a + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h2 : a + b - p < p := by omega
    have h3 : (a + b) % p = a + b - p := by
      have hre : a + b = (a + b - p) + p := by omega
      calc
        (a + b) % p = ((a + b - p) + p) % p := congrArg (· % p) hre
        _ = (a + b - p) % p := Nat.add_mod_right _ _
        _ = a + b - p := Nat.mod_eq_of_lt h2
    rw [h3] at h
    have heq : c + (p - b) = a := by omega
    rw [heq, Nat.mod_eq_of_lt ha]

private theorem mod_sub_zero_eq (p a b : Nat) (_hp : 0 < p) (ha : a < p) (hb : b < p)
    (h : (a + (p - b)) % p = 0) : a = b := by
  by_cases h1 : a + (p - b) < p
  · rw [Nat.mod_eq_of_lt h1] at h
    omega
  · have h2 : a + (p - b) - p < p := by omega
    have h3 : (a + (p - b)) % p = a + (p - b) - p := by
      have hre : a + (p - b) = (a + (p - b) - p) + p := by omega
      calc
        (a + (p - b)) % p = ((a + (p - b) - p) + p) % p := congrArg (· % p) hre
        _ = (a + (p - b) - p) % p := Nat.add_mod_right _ _
        _ = a + (p - b) - p := Nat.mod_eq_of_lt h2
    rw [h3] at h
    omega

private theorem evalPolyMod_polySubMod (p : Nat) (hp : 0 < p) (xs ys : List Nat) (x : Nat) :
    evalPolyMod p (polySubMod p xs ys) x =
      (evalPolyMod p xs x + (p - evalPolyMod p ys x % p)) % p := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil =>
      simp only [polySubMod, List.map, evalPolyMod, Nat.zero_mod, Nat.sub_zero, Nat.zero_add, Nat.mod_self]
    | cons b ys ihy =>
      simp only [polySubMod, List.map, evalPolyMod, Nat.zero_add] at ihy ⊢
      rw [ihy]
      have hle1 : b % p ≤ p := Nat.le_of_lt (Nat.mod_lt b hp)
      have hle2 : evalPolyMod p ys x % p ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp)
      have hltL := Nat.mod_lt ((p - b % p) % p + x * ((p - evalPolyMod p ys x % p) % p)) hp
      have hltB := Nat.mod_lt (b + x * evalPolyMod p ys x) hp
      rw [Nat.mod_mod, ← Nat.zero_add (p - (b + x * evalPolyMod p ys x) % p)]
      apply mod_sub_unique p _ ((b + x * evalPolyMod p ys x) % p) 0 hp hltL hltB hp
      have hsum : (((p - b % p) % p + x * ((p - evalPolyMod p ys x % p) % p)) % p +
          (b + x * evalPolyMod p ys x) % p) % p = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        have hstep1 : (((p - b % p) % p + x * ((p - evalPolyMod p ys x % p) % p)) +
            (b + x * evalPolyMod p ys x)) % p =
            ((p - b % p) + x * (p - evalPolyMod p ys x % p) + (b % p + x * (evalPolyMod p ys x % p))) % p := by
          have hA1 : ((p - b % p) % p + x * ((p - evalPolyMod p ys x % p) % p)) % p =
              ((p - b % p) + x * (p - evalPolyMod p ys x % p)) % p := by
            rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
          have hB1 : (b + x * evalPolyMod p ys x) % p = (b % p + x * (evalPolyMod p ys x % p)) % p := by
            rw [Nat.add_mod, Nat.mul_mod x, ← Nat.mod_mod (evalPolyMod p ys x) p,
                ← Nat.mul_mod x (evalPolyMod p ys x % p), ← Nat.add_mod, Nat.mod_add_mod, Nat.mod_mod]
          rw [Nat.add_mod, hA1, hB1, ← Nat.add_mod]
        rw [hstep1]
        have h1 : (p - b % p) + x * (p - evalPolyMod p ys x % p) + (b % p + x * (evalPolyMod p ys x % p)) =
            (1 + x) * p := by
          have hm1 := Nat.mul_add x (p - evalPolyMod p ys x % p) (evalPolyMod p ys x % p)
          rw [Nat.sub_add_cancel hle2] at hm1
          have hm2 := Nat.add_mul 1 x p
          rw [Nat.one_mul] at hm2
          omega
        rw [h1, Nat.mul_mod_left]
      exact hsum
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [polySubMod, evalPolyMod, Nat.zero_mod, Nat.sub_zero]
      rw [evalPolyMod_map_mod]
      simp only [evalPolyMod, Nat.add_mod_right, Nat.mod_mod]
    | cons b ys =>
      simp only [polySubMod, evalPolyMod, ih ys]
      have hle1 : b % p ≤ p := Nat.le_of_lt (Nat.mod_lt b hp)
      have hle2 : evalPolyMod p ys x % p ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp)
      have hltL := Nat.mod_lt ((a + (p - b % p)) % p +
        x * ((evalPolyMod p xs x + (p - evalPolyMod p ys x % p)) % p)) hp
      have hltA := Nat.mod_lt (a + x * evalPolyMod p xs x) hp
      have hltB := Nat.mod_lt (b + x * evalPolyMod p ys x) hp
      rw [Nat.mod_mod]
      apply mod_sub_unique p _ ((b + x * evalPolyMod p ys x) % p) ((a + x * evalPolyMod p xs x) % p) hp hltL hltB hltA
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep1 : (((a + (p - b % p)) % p + x * ((evalPolyMod p xs x + (p - evalPolyMod p ys x % p)) % p)) +
          (b + x * evalPolyMod p ys x)) % p =
          ((a + (p - b % p)) + x * (evalPolyMod p xs x + (p - evalPolyMod p ys x % p)) +
            (b % p + x * (evalPolyMod p ys x % p))) % p := by
        have hA1 : ((a + (p - b % p)) % p + x * ((evalPolyMod p xs x + (p - evalPolyMod p ys x % p)) % p)) % p =
            ((a + (p - b % p)) + x * (evalPolyMod p xs x + (p - evalPolyMod p ys x % p))) % p := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod x, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have hB1 : (b + x * evalPolyMod p ys x) % p = (b % p + x * (evalPolyMod p ys x % p)) % p := by
          rw [Nat.add_mod, Nat.mul_mod x, ← Nat.mod_mod (evalPolyMod p ys x) p,
              ← Nat.mul_mod x (evalPolyMod p ys x % p), ← Nat.add_mod, Nat.mod_add_mod, Nat.mod_mod]
        rw [Nat.add_mod, hA1, hB1, ← Nat.add_mod]
      rw [hstep1]
      have h1 : a + (p - b % p) + x * (evalPolyMod p xs x + (p - evalPolyMod p ys x % p)) +
          (b % p + x * (evalPolyMod p ys x % p)) =
          (a + x * evalPolyMod p xs x) + (1 + x) * p := by
        have hm1 := Nat.mul_add x (evalPolyMod p xs x) (p - evalPolyMod p ys x % p)
        have hm2 := Nat.mul_add x (p - evalPolyMod p ys x % p) (evalPolyMod p ys x % p)
        rw [Nat.sub_add_cancel hle2] at hm2
        have hm3 := Nat.add_mul 1 x p
        rw [Nat.one_mul] at hm3
        omega
      rw [h1, Nat.add_mul_mod_self_right]

private theorem polySubMod_length (p : Nat) (xs ys : List Nat) :
    (polySubMod p xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [polySubMod]
  | cons a xs ih =>
    cases ys with
    | nil => simp [polySubMod]
    | cons b ys =>
      simp only [polySubMod, List.length, ih ys]
      omega

private theorem evalPolyMod_polyDivFactor (p a : Nat) (hp : 0 < p) (ha : a < p) (cs : List Nat) (x : Nat) :
    ((x + p - a) * evalPolyMod p (polyDivFactor p a cs) x + evalPolyMod p cs a) % p =
      evalPolyMod p cs x := by
  induction cs with
  | nil => simp [polyDivFactor, evalPolyMod]
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [polyDivFactor, evalPolyMod, Nat.mul_zero, Nat.zero_add, Nat.mod_mod]
    | cons r rest' =>
      simp only [polyDivFactor, evalPolyMod_polyAddMod, evalPolyMod_polyScaleMod]
      change ((x + p - a) * ((evalPolyMod p (r :: rest') x +
          (a * evalPolyMod p (polyDivFactor p a (r :: rest')) x) % p) % p) +
          (c + a * evalPolyMod p (r :: rest') a) % p) % p =
        (c + x * evalPolyMod p (r :: rest') x) % p
      have hstep : ((x + p - a) * (evalPolyMod p (r :: rest') x +
          a * evalPolyMod p (polyDivFactor p a (r :: rest')) x) +
          (c + a * evalPolyMod p (r :: rest') a)) % p =
        (c + x * evalPolyMod p (r :: rest') x) % p := by
        have hre : (x + p - a) * (evalPolyMod p (r :: rest') x +
            a * evalPolyMod p (polyDivFactor p a (r :: rest')) x) +
            (c + a * evalPolyMod p (r :: rest') a) =
          (c + (x + p - a) * evalPolyMod p (r :: rest') x) +
            a * ((x + p - a) * evalPolyMod p (polyDivFactor p a (r :: rest')) x +
              evalPolyMod p (r :: rest') a) := by
          rw [Nat.mul_add, Nat.mul_add]
          have hm : (x + p - a) * (a * evalPolyMod p (polyDivFactor p a (r :: rest')) x) =
              a * ((x + p - a) * evalPolyMod p (polyDivFactor p a (r :: rest')) x) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (x + p - a) a, Nat.mul_assoc]
          omega
        have hm0 : (a * ((x + p - a) * evalPolyMod p (polyDivFactor p a (r :: rest')) x +
            evalPolyMod p (r :: rest') a)) % p = (a * evalPolyMod p (r :: rest') x) % p := by
          rw [Nat.mul_mod a, ih, Nat.mul_mod a (evalPolyMod p (r :: rest') x),
              Nat.mod_eq_of_lt (evalPolyMod_lt p hp (r :: rest') x)]
        rw [hre, Nat.add_mod, hm0, ← Nat.add_mod]
        have hre2 : c + (x + p - a) * evalPolyMod p (r :: rest') x + a * evalPolyMod p (r :: rest') x =
            (c + x * evalPolyMod p (r :: rest') x) + evalPolyMod p (r :: rest') x * p := by
          have hm1 : (x + p - a) * evalPolyMod p (r :: rest') x + a * evalPolyMod p (r :: rest') x =
              (x + p) * evalPolyMod p (r :: rest') x := by
            rw [← Nat.add_mul]
            have hxa : x + p - a + a = x + p := by omega
            rw [hxa]
          have hm2 : (x + p) * evalPolyMod p (r :: rest') x =
              x * evalPolyMod p (r :: rest') x + evalPolyMod p (r :: rest') x * p := by
            rw [Nat.add_mul, Nat.mul_comm p]
          omega
        rw [hre2, Nat.add_mul_mod_self_right]
      rw [← hstep]
      have h1 : ((x + p - a) * ((evalPolyMod p (r :: rest') x +
            (a * evalPolyMod p (polyDivFactor p a (r :: rest')) x) % p) % p)) % p =
          ((x + p - a) * (evalPolyMod p (r :: rest') x +
            a * evalPolyMod p (polyDivFactor p a (r :: rest')) x)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, Nat.add_mod (evalPolyMod p (r :: rest') x), Nat.mod_mod,
            ← Nat.add_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, h1, Nat.mod_mod, ← Nat.add_mod]

private theorem stripMod_eval (p : Nat) (cs : List Nat) (x : Nat) :
    evalPolyMod p (stripMod p cs) x = evalPolyMod p cs x := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold stripMod
    cases hs : stripMod p rest with
    | nil =>
      rw [hs] at ih
      by_cases hc : c % p = 0
      · rw [if_pos hc]
        simp only [evalPolyMod] at ih ⊢
        rw [← ih, Nat.mul_zero, Nat.add_zero, hc]
      · rw [if_neg hc]
        simp only [evalPolyMod] at ih ⊢
        rw [← ih, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.mod_mod]
    | cons r rs =>
      rw [hs] at ih
      simp only [evalPolyMod] at ih ⊢
      rw [ih, Nat.mod_add_mod]

private theorem stripMod_length_le (p : Nat) (cs : List Nat) :
    (stripMod p cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
    unfold stripMod
    cases hs : stripMod p rest with
    | nil =>
      by_cases hc : c % p = 0 <;> simp [hc]
    | cons r rs =>
      rw [hs] at ih
      simp only [List.length] at ih ⊢
      omega

private theorem stripMod_allZero (p : Nat) (cs : List Nat) :
    stripMod p cs = [] → allZeroMod p cs := by
  induction cs with
  | nil => intro _; trivial
  | cons c rest ih =>
    unfold stripMod
    cases hs : stripMod p rest with
    | nil =>
      by_cases hc : c % p = 0
      · intro _
        exact ⟨hc, ih hs⟩
      · rw [if_neg hc]
        intro h
        cases h
    | cons r rs =>
      intro h
      cases h

private theorem stripMod_last_ne (p : Nat) (cs : List Nat) :
    ∀ (h : stripMod p cs ≠ []), (stripMod p cs).getLast h % p ≠ 0 := by
  induction cs with
  | nil => intro h; exact absurd rfl h
  | cons c rest ih =>
    intro h
    have haux : ∀ (l : List Nat) (hl : l = stripMod p rest)
        (h' : (match l with | [] => if c % p = 0 then [] else [c % p] | r :: rs => c % p :: r :: rs) ≠ []),
        (match l with | [] => if c % p = 0 then [] else [c % p] | r :: rs => c % p :: r :: rs).getLast h' % p ≠ 0 := by
      intro l hl h'
      cases l with
      | nil =>
        by_cases hc : c % p = 0
        · simp only [hc, if_true] at h'
          exact absurd rfl h'
        · simp only [hc, if_false, List.getLast_singleton, Nat.mod_mod]
          exact hc
      | cons r rs =>
        have hne : stripMod p rest ≠ [] := by rw [← hl]; intro h0; cases h0
        have ih' := ih hne
        have hget : (c % p :: r :: rs).getLast h' = (r :: rs).getLast (by intro h0; cases h0) :=
          List.getLast_cons (by intro h0; cases h0)
        rw [hget]
        have hget2 : (r :: rs).getLast (by intro h0; cases h0) = (stripMod p rest).getLast hne := by
          simp only [← hl]
        rw [hget2]
        exact ih'
    exact haux (stripMod p rest) rfl h

private theorem polyAddMod_length (p : Nat) (xs ys : List Nat) :
    (polyAddMod p xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [polyAddMod]
  | cons a xs ih =>
    cases ys with
    | nil => simp [polyAddMod]
    | cons b ys =>
      simp only [polyAddMod, List.length, ih ys]
      omega

private theorem polyDivFactor_length (p a : Nat) (cs : List Nat) :
    (polyDivFactor p a cs).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons r rest' =>
      simp only [polyDivFactor, polyAddMod_length, polyScaleMod, List.length_map, ih]
      simp only [List.length]
      omega

private theorem not_allZero_of_last_ne (p : Nat) (xs : List Nat) (h : xs ≠ [])
    (hl : xs.getLast h % p ≠ 0) : ¬ allZeroMod p xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro haz
      exact hl haz.1
    | cons y ys =>
      intro haz
      exact ih (by intro h0; cases h0) hl haz.2

private theorem polyAddMod_last_of_gt (p : Nat) (xs ys : List Nat)
    (hgt : ys.length < xs.length) (hx : xs ≠ []) :
    (polyAddMod p xs ys).getLast (by
      intro h0
      have hlen := congrArg List.length h0
      rw [polyAddMod_length, Nat.max_eq_left (Nat.le_of_lt hgt)] at hlen
      simp at hlen
      exact hx hlen) = xs.getLast hx % p := by
  induction xs generalizing ys with
  | nil => exact absurd rfl hx
  | cons x rest ih =>
    cases ys with
    | nil =>
      cases rest with
      | nil => simp [polyAddMod]
      | cons r rs =>
        have hne : (r :: rs).map (· % p) ≠ [] := by intro h0; cases h0
        change (x % p :: (r :: rs).map (· % p)).getLast _ = (x :: r :: rs).getLast hx % p
        rw [List.getLast_cons hne, List.getLast_cons (by intro h0; cases h0), List.getLast_map]
    | cons y ys' =>
      cases rest with
      | nil => simp at hgt
      | cons r rs =>
        have hgt' : ys'.length < (r :: rs).length := by simp at hgt ⊢; omega
        have hne' : r :: rs ≠ [] := by intro h0; cases h0
        have ih' := ih ys' hgt' hne'
        simp only [polyAddMod]
        have hne2 : polyAddMod p (r :: rs) ys' ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [polyAddMod_length] at this
          simp at this
        rw [List.getLast_cons hne2, ih']
        rfl

private theorem roots_le_deg_mask (p : Nat) (hp : IsPrimeMod p) :
    ∀ (d : Nat) (cs : List Nat), cs.length ≤ d + 1 → ¬ allZeroMod p cs →
      ∀ (m : Nat), m ≤ p → ∀ (mask : Fin m → Bool),
        finSumNat m (fun i => if mask i && decide (evalPolyMod p cs i.val = 0) then 1 else 0) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro cs hlen hnz m _ mask
    cases cs with
    | nil => exact absurd trivial hnz
    | cons c rest =>
      cases rest with
      | nil =>
        have hc : c % p ≠ 0 := fun h0 => hnz ⟨h0, trivial⟩
        have hzero : ∀ i : Fin m,
            (if mask i && decide (evalPolyMod p [c] i.val = 0) then 1 else 0) = 0 := by
          intro i
          have hne : evalPolyMod p [c] i.val ≠ 0 := by
            simp only [evalPolyMod, Nat.mul_zero, Nat.add_zero]
            exact hc
          simp [hne]
        rw [finSumNat_zero hzero]
        exact Nat.le_refl 0
      | cons _ _ => simp at hlen
  | succ d' ih =>
    intro cs hlen hnz m hm mask
    let cs' := stripMod p cs
    have hcs'_ne : cs' ≠ [] := fun h0 => hnz (stripMod_allZero p cs h0)
    have hcs'_len : cs'.length ≤ d' + 2 := Nat.le_trans (stripMod_length_le p cs) hlen
    have hcs'_eval : ∀ x, evalPolyMod p cs' x = evalPolyMod p cs x := stripMod_eval p cs
    have hcongr : finSumNat m (fun i => if mask i && decide (evalPolyMod p cs i.val = 0) then 1 else 0) =
        finSumNat m (fun i => if mask i && decide (evalPolyMod p cs' i.val = 0) then 1 else 0) := by
      apply finSumNat_congr
      intro i
      rw [hcs'_eval]
    rw [hcongr]
    cases hf : findFin m (fun i => mask i && decide (evalPolyMod p cs' i.val = 0)) with
    | none =>
      have h0 : ∀ i : Fin m, (if mask i && decide (evalPolyMod p cs' i.val = 0) then 1 else 0) = 0 := by
        intro i
        rw [findFin_none hf i]
        rfl
      rw [finSumNat_zero h0]
      exact Nat.zero_le _
    | some a =>
      have haP := findFin_some hf
      have ha_mask : mask a = true := by
        cases hma : mask a
        · rw [hma] at haP; cases haP
        · rfl
      have ha_root : evalPolyMod p cs' a.val = 0 := by
        rw [ha_mask] at haP
        simpa using haP
      have ha_lt : a.val < p := Nat.lt_of_lt_of_le a.isLt hm
      have hcs'_last : cs'.getLast hcs'_ne % p ≠ 0 := stripMod_last_ne p cs hcs'_ne
      cases hcs'_eq : cs' with
      | nil => exact absurd hcs'_eq hcs'_ne
      | cons c rest =>
        cases hrest : rest with
        | nil =>
          exfalso
          have hc0 : c % p = 0 := by
            rw [hcs'_eq, hrest] at ha_root
            simpa [evalPolyMod] using ha_root
          have hcl : c % p ≠ 0 := by
            have := hcs'_last
            simp only [hcs'_eq, hrest, List.getLast_singleton] at this
            exact this
          exact hcl hc0
        | cons r rest' =>
          let qs := polyDivFactor p a.val cs'
          have hqs_len : qs.length ≤ d' + 1 := by
            change (polyDivFactor p a.val cs').length ≤ d' + 1
            rw [polyDivFactor_length]
            omega
          have hqs_nz : ¬ allZeroMod p qs := by
            have hrest_ne : r :: rest' ≠ [] := by intro h0; cases h0
            have hgt : (polyScaleMod p a.val (polyDivFactor p a.val (r :: rest'))).length < (r :: rest').length := by
              simp only [polyScaleMod, List.length_map, polyDivFactor_length, List.length]
              omega
            have hqs_eq : qs = polyAddMod p (r :: rest') (polyScaleMod p a.val (polyDivFactor p a.val (r :: rest'))) := by
              simp only [qs, hcs'_eq, hrest, polyDivFactor]
            have hqs_ne : qs ≠ [] := by
              intro h0
              have := congrArg List.length h0
              rw [hqs_eq, polyAddMod_length] at this
              simp at this
            have hlast_eq : qs.getLast hqs_ne = (r :: rest').getLast hrest_ne % p := by
              simp only [hqs_eq]
              exact polyAddMod_last_of_gt p (r :: rest') _ hgt hrest_ne
            have hrlast : (r :: rest').getLast hrest_ne % p ≠ 0 := by
              have := hcs'_last
              simp only [hcs'_eq, hrest, List.getLast_cons hrest_ne] at this
              exact this
            apply not_allZero_of_last_ne p qs hqs_ne
            rw [hlast_eq, Nat.mod_mod]
            exact hrlast
          let mask' : Fin m → Bool := fun i => mask i && decide (i ≠ a)
          have hle_sum :
              finSumNat m (fun i => if mask i && decide (evalPolyMod p cs' i.val = 0) then 1 else 0) ≤
              finSumNat m (fun i => (if i = a then 1 else 0) +
                (if mask' i && decide (evalPolyMod p qs i.val = 0) then 1 else 0)) := by
            apply finSumNat_le_finSumNat
            intro i
            by_cases hia : i = a
            · rw [if_pos hia]
              split <;> omega
            · rw [if_neg hia, Nat.zero_add]
              by_cases hmi : mask i = true
              · by_cases hri : evalPolyMod p cs' i.val = 0
                · have hfac := evalPolyMod_polyDivFactor p a.val (Nat.lt_trans Nat.zero_lt_one hp.1) ha_lt cs' i.val
                  rw [ha_root, Nat.add_zero, hri] at hfac
                  have hi_lt : i.val < p := Nat.lt_of_lt_of_le i.isLt hm
                  have hdiff_ne : (i.val + p - a.val) % p ≠ 0 := by
                    have hneval : i.val ≠ a.val := fun h => hia (Fin.ext h)
                    by_cases hlt : i.val < a.val
                    · have h1 : i.val + p - a.val < p := by omega
                      have h2 : 0 < i.val + p - a.val := by omega
                      rw [Nat.mod_eq_of_lt h1]
                      omega
                    · have h1 : i.val + p - a.val = (i.val - a.val) + p := by omega
                      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                      omega
                  rcases hp.2 (i.val + p - a.val) (evalPolyMod p qs i.val) hfac with hbad | hq0
                  · exact absurd hbad hdiff_ne
                  · have hq0' : evalPolyMod p qs i.val = 0 := by
                      rw [Nat.mod_eq_of_lt (evalPolyMod_lt p (Nat.lt_trans Nat.zero_lt_one hp.1) qs i.val)] at hq0
                      exact hq0
                    simp [mask', hmi, hia, hri, hq0']
                · simp [hmi, hri]
              · have hmf : mask i = false := by cases h : mask i <;> simp_all
                simp [mask', hmf]
          rw [finSumNat_add, finSumNat_indicator_le_one m a, hcs'_eq, hrest] at hle_sum
          have ih_bound := ih qs hqs_len hqs_nz m hm mask'
          omega

private theorem part1_proof (p d : Nat) (cs : List Nat) (hp : IsPrimeMod p)
    (hlen : cs.length ≤ d + 1) (hnz : ¬ allZeroMod p cs) :
    countFin p (fun r => decide (evalPolyMod p cs r.val = 0)) ≤ d := by
  unfold countFin
  have h := roots_le_deg_mask p hp d cs hlen hnz p (Nat.le_refl p) (fun _ => true)
  simpa using h

end Part1Poly

section Part2SumCheck

private theorem sumCheckCount_le_pow (p d : Nat) :
    ∀ (n : Nat) (g : CoinVec p n → Nat) (H : Nat) (P : SumCheckProver p n),
      sumCheckCount p d n g H P ≤ p ^ n
  | 0, g, H, _ => by
    dsimp only [sumCheckCount]
    split <;> simp
  | n + 1, g, H, (s, next) => by
    dsimp only [sumCheckCount]
    split
    · calc
        finSumNat p (fun r => sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r))
            ≤ finSumNat p (fun _ => p ^ n) :=
          finSumNat_le_finSumNat (fun r => sumCheckCount_le_pow p d n _ _ (next r))
        _ = p * p ^ n := finSumNat_const p (p ^ n)
        _ = p ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    · exact Nat.zero_le _

private theorem part2_completeness (p d : Nat) (hp : 1 < p) :
    ∀ (n : Nat) (g : CoinVec p n → Nat) (H : Nat),
      HasIndivDeg p d hp n g → boolSum p hp n g = H % p →
      ∃ P : SumCheckProver p n, sumCheckCount p d n g H P = p ^ n
  | 0, g, H, _, hsum => by
    refine ⟨(), ?_⟩
    dsimp only [sumCheckCount]
    unfold boolSum at hsum
    rw [if_pos hsum]
    rfl
  | n + 1, g, H, ⟨⟨s, hslen, hseval⟩, hsub⟩, hsum => by
    have hstep : ∀ r : Fin p,
        ∃ P_r : SumCheckProver p n,
          sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) P_r = p ^ n := by
      intro r
      have hr : boolSum p hp n (fun r' => g (r, r')) = evalPolyMod p s r.val % p := by
        rw [← hseval r, Nat.mod_eq_of_lt (evalPolyMod_lt p (Nat.lt_trans Nat.zero_lt_one hp) s r.val)]
      exact part2_completeness p d hp n (fun r' => g (r, r')) (evalPolyMod p s r.val) (hsub r) hr
    -- Construct next : Fin p → SumCheckProver p n constructively via recursion on m ≤ p!
    have hbuild : ∀ (m : Nat) (hm : m ≤ p),
        ∃ next : Fin m → SumCheckProver p n,
          ∀ r : Fin m,
            sumCheckCount p d n (fun r' => g (⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩, r'))
              (evalPolyMod p s r.val) (next r) = p ^ n := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
      | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_lt hk) with ⟨next0, hnext0⟩
        rcases hstep ⟨k, hk⟩ with ⟨Pk, hPk⟩
        refine ⟨fun r => if hlt : r.val < k then next0 ⟨r.val, hlt⟩ else Pk, ?_⟩
        intro r
        dsimp only
        by_cases hlt : r.val < k
        · rw [dif_pos hlt]
          exact hnext0 ⟨r.val, hlt⟩
        · rw [dif_neg hlt]
          have heq : r.val = k := by have := r.isLt; omega
          have hfin : (⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ : Fin p) = ⟨k, hk⟩ := Fin.ext heq
          rw [hfin, heq]
          exact hPk
    rcases hbuild p (Nat.le_refl p) with ⟨next, hnext⟩
    refine ⟨(s, next), ?_⟩
    dsimp only [sumCheckCount]
    have hcheck : (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p := by
      have h0 := hseval ⟨0, Nat.lt_trans Nat.zero_lt_one hp⟩
      have h1 := hseval ⟨1, hp⟩
      dsimp at h0 h1
      rw [h0, h1]
      exact hsum
    rw [if_pos ⟨hslen, hcheck⟩]
    have hcongr : ∀ r : Fin p,
        sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r) = p ^ n := by
      intro r
      exact hnext r
    rw [finSumNat_congr hcongr, finSumNat_const, Nat.pow_succ, Nat.mul_comm]

private theorem part2_soundness (p d : Nat) (hp : IsPrimeMod p) :
    ∀ (n : Nat) (g : CoinVec p n → Nat) (H : Nat),
      HasIndivDeg p d hp.1 n g → boolSum p hp.1 n g ≠ H % p →
      ∀ P : SumCheckProver p n, p * sumCheckCount p d n g H P ≤ n * d * p ^ n
  | 0, g, H, _, hne, _ => by
    dsimp only [sumCheckCount]
    unfold boolSum at hne
    rw [if_neg hne, Nat.mul_zero]
    exact Nat.zero_le _
  | n + 1, g, H, ⟨⟨s0, hs0len, hs0eval⟩, hsub⟩, hne, (s, next) => by
    dsimp only [sumCheckCount]
    by_cases hcond : s.length ≤ d + 1 ∧ (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p
    · rw [if_pos hcond]
      rcases hcond with ⟨hslen, hscheck⟩
      have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
      let diff := polySubMod p s s0
      have hdiff_len : diff.length ≤ d + 1 := by
        change (polySubMod p s s0).length ≤ d + 1
        rw [polySubMod_length]
        omega
      have hdiff_nz : ¬ allZeroMod p diff := by
        intro haz
        have hall0 : ∀ x, evalPolyMod p diff x = 0 := by
          intro x
          have haux : ∀ (l : List Nat), allZeroMod p l → evalPolyMod p l x = 0 := by
            intro l hl
            induction l with
            | nil => rfl
            | cons c rs ihl =>
              simp only [evalPolyMod, ihl hl.2, Nat.mul_zero, Nat.add_zero]
              exact hl.1
          exact haux diff haz
        have heq_eval : ∀ r : Fin p, evalPolyMod p s r.val = evalPolyMod p s0 r.val := by
          intro r
          have h0 := hall0 r.val
          change evalPolyMod p (polySubMod p s s0) r.val = 0 at h0
          rw [evalPolyMod_polySubMod p hp0 s s0 r.val] at h0
          have hlt1 := evalPolyMod_lt p hp0 s r.val
          have hlt2 := evalPolyMod_lt p hp0 s0 r.val
          rw [Nat.mod_eq_of_lt hlt2] at h0
          exact mod_sub_zero_eq p _ _ hp0 hlt1 hlt2 h0
        apply hne
        have h0 := heq_eval ⟨0, hp0⟩
        have h1 := heq_eval ⟨1, hp.1⟩
        dsimp at h0 h1
        have hs00 := hs0eval ⟨0, hp0⟩
        have hs01 := hs0eval ⟨1, hp.1⟩
        dsimp at hs00 hs01
        unfold boolSum
        rw [← hs00, ← hs01, ← h0, ← h1]
        exact hscheck
      have hroots : countFin p (fun r => decide (evalPolyMod p diff r.val = 0)) ≤ d :=
        part1_proof p d diff hp hdiff_len hdiff_nz
      rw [finSumNat_mul_left]
      have hterm : ∀ r : Fin p,
          p * sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r) ≤
            (if decide (evalPolyMod p diff r.val = 0) then 1 else 0) * (p * p ^ n) + n * d * p ^ n := by
        intro r
        by_cases heq : evalPolyMod p s r.val = evalPolyMod p s0 r.val
        · have hd0 : evalPolyMod p diff r.val = 0 := by
            change evalPolyMod p (polySubMod p s s0) r.val = 0
            rw [evalPolyMod_polySubMod p hp0 s s0 r.val, heq,
                Nat.mod_eq_of_lt (evalPolyMod_lt p hp0 s0 r.val),
                Nat.add_sub_cancel' (Nat.le_of_lt (evalPolyMod_lt p hp0 s0 r.val)), Nat.mod_self]
          simp only [hd0, decide_true, if_true, Nat.one_mul]
          have hle := sumCheckCount_le_pow p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r)
          have hmul := Nat.mul_le_mul_left p hle
          omega
        · have hne_r : boolSum p hp.1 n (fun r' => g (r, r')) ≠ evalPolyMod p s r.val % p := by
            rw [← hs0eval r, Nat.mod_eq_of_lt (evalPolyMod_lt p hp0 s r.val)]
            exact fun h => heq h.symm
          have ih_r := part2_soundness p d hp n (fun r' => g (r, r')) (evalPolyMod p s r.val)
            (hsub r) hne_r (next r)
          omega
      calc
        finSumNat p (fun r => p * sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r))
            ≤ finSumNat p (fun r =>
                (if decide (evalPolyMod p diff r.val = 0) then 1 else 0) * (p * p ^ n) + n * d * p ^ n) :=
          finSumNat_le_finSumNat hterm
        _ = finSumNat p (fun r => (if decide (evalPolyMod p diff r.val = 0) then 1 else 0) * (p * p ^ n)) +
            finSumNat p (fun _ => n * d * p ^ n) := finSumNat_add _ _
        _ = countFin p (fun r => decide (evalPolyMod p diff r.val = 0)) * (p * p ^ n) +
            p * (n * d * p ^ n) := by
          rw [← finSumNat_mul_right, finSumNat_const]
          rfl
        _ ≤ d * (p * p ^ n) + p * (n * d * p ^ n) := by
          have hm := Nat.mul_le_mul_right (p * p ^ n) hroots
          omega
        _ = (n + 1) * d * p ^ (n + 1) := by
          rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.add_mul]
          have h1 : d * (p * p ^ n) = d * (p ^ n * p) := by rw [Nat.mul_comm p (p ^ n)]
          have h2 : p * (n * d * p ^ n) = n * d * (p ^ n * p) := by
            rw [Nat.mul_comm p (n * d * p ^ n), Nat.mul_assoc]
          rw [h1, h2]
          omega
    · rw [if_neg hcond, Nat.mul_zero]
      exact Nat.zero_le _

end Part2SumCheck

section Part3QBF

private theorem envSet_bool_int (ρ : Nat → Bool) (v : Nat) (b : Bool) :
    (fun u => if envSet ρ v b u then (1 : Int) else 0) =
      envSet (fun u => if ρ u then (1 : Int) else 0) v (if b then 1 else 0) := by
  funext u
  unfold envSet
  by_cases h : u = v
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

private theorem part3_qbf (φ : QBF) :
    ∀ (ρ : Nat → Bool),
      arithQBF φ (fun v => if ρ v then 1 else 0) = if evalQBF φ ρ then 1 else 0 := by
  have hnot : ∀ b : Bool, (1 : Int) - (if b then 1 else 0) = if !b then 1 else 0 := by decide
  have hand : ∀ b₁ b₂ : Bool, (if b₁ then (1 : Int) else 0) * (if b₂ then 1 else 0) = if (b₁ && b₂) then 1 else 0 := by decide
  have hor : ∀ b₁ b₂ : Bool, (1 : Int) - (1 - if b₁ then 1 else 0) * (1 - if b₂ then 1 else 0) = if (b₁ || b₂) then 1 else 0 := by decide
  induction φ with
  | var v => intro ρ; rfl
  | not ψ ih =>
    intro ρ
    simp only [arithQBF, evalQBF, ih ρ]
    exact hnot (evalQBF ψ ρ)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro ρ
    simp only [arithQBF, evalQBF, ih₁ ρ, ih₂ ρ]
    exact hand (evalQBF ψ₁ ρ) (evalQBF ψ₂ ρ)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro ρ
    simp only [arithQBF, evalQBF, ih₁ ρ, ih₂ ρ]
    exact hor (evalQBF ψ₁ ρ) (evalQBF ψ₂ ρ)
  | all v ψ ih =>
    intro ρ
    simp only [arithQBF, evalQBF]
    have h0 := ih (envSet ρ v false)
    have h1 := ih (envSet ρ v true)
    rw [envSet_bool_int ρ v false] at h0
    rw [envSet_bool_int ρ v true] at h1
    simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
    rw [h0, h1]
    exact hand (evalQBF ψ (envSet ρ v false)) (evalQBF ψ (envSet ρ v true))
  | ex v ψ ih =>
    intro ρ
    simp only [arithQBF, evalQBF]
    have h0 := ih (envSet ρ v false)
    have h1 := ih (envSet ρ v true)
    rw [envSet_bool_int ρ v false] at h0
    rw [envSet_bool_int ρ v true] at h1
    simp only [Bool.false_eq_true, if_false, if_true] at h0 h1
    rw [h0, h1]
    exact hor (evalQBF ψ (envSet ρ v false)) (evalQBF ψ (envSet ρ v true))

private theorem part3_lin (f : Int → Int) :
    shamirLin f 0 = f 0 ∧ shamirLin f 1 = f 1 ∧
    ∃ a b : Int, ∀ x : Int, shamirLin f x = a + b * x := by
  refine ⟨?_, ?_, f 0, f 1 - f 0, ?_⟩
  · unfold shamirLin; omega
  · unfold shamirLin; omega
  · intro x
    unfold shamirLin
    have h1 := Int.sub_mul 1 x (f 0)
    have h2 := Int.sub_mul (f 1) (f 0) x
    have h3 := Int.mul_comm (f 1) x
    have h4 := Int.mul_comm (f 0) x
    omega

end Part3QBF

section Part4AM

private theorem le_finMaxNat {M : Nat} (f : Fin M → Nat) (i : Fin M) :
    f i ≤ finMaxNat M f := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    change f i ≤ Nat.max (finMaxNat k (fun j => f j.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)
    by_cases hi : i.val = k
    · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      rw [hieq]
      exact Nat.le_max_right _ _
    · have hlt : i.val < k := by have := i.isLt; omega
      have h1 := ih (fun j => f j.castSucc) ⟨i.val, hlt⟩
      have hieq : (⟨i.val, hlt⟩ : Fin k).castSucc = i := Fin.ext rfl
      rw [hieq] at h1
      exact Nat.le_trans h1 (Nat.le_max_left _ _)

private theorem exists_eq_finMaxNat :
    ∀ (M : Nat), 0 < M → ∀ (f : Fin M → Nat), ∃ m : Fin M, f m = finMaxNat M f
  | 0, hM, _ => absurd hM (Nat.lt_irrefl 0)
  | 1, _, f => ⟨⟨0, Nat.zero_lt_one⟩, by
      change f ⟨0, Nat.zero_lt_one⟩ = Nat.max 0 (f ⟨0, Nat.zero_lt_one⟩)
      exact (Nat.max_eq_right (Nat.zero_le _)).symm⟩
  | k + 2, _, f => by
    rcases exists_eq_finMaxNat (k + 1) (Nat.zero_lt_succ k) (fun j => f j.castSucc) with ⟨m0, hm0⟩
    change ∃ m : Fin (k + 2),
      f m = Nat.max (finMaxNat (k + 1) (fun j => f j.castSucc)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
    by_cases hcmp : finMaxNat (k + 1) (fun j => f j.castSucc) ≤ f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    · exact ⟨⟨k + 1, Nat.lt_succ_self (k + 1)⟩, (Nat.max_eq_right hcmp).symm⟩
    · refine ⟨m0.castSucc, ?_⟩
      rw [hm0]
      exact (Nat.max_eq_left (Nat.le_of_not_ge hcmp)).symm

private theorem part4_am_le (R M : Nat) :
    ∀ (k : Nat) (V : AMVerifier R M k) (P : AMProver R M k),
      amCount R M k V P ≤ amOptCount R M k V
  | 0, _, _ => Nat.le_refl _
  | k + 1, V, (m, next) => by
    change finSumNat R (fun r => amCount R M k (V m r) (next r)) ≤
      finMaxNat M (fun m' => finSumNat R (fun r => amOptCount R M k (V m' r)))
    calc
      finSumNat R (fun r => amCount R M k (V m r) (next r))
          ≤ finSumNat R (fun r => amOptCount R M k (V m r)) :=
        finSumNat_le_finSumNat (fun r => part4_am_le R M k (V m r) (next r))
      _ ≤ finMaxNat M (fun m' => finSumNat R (fun r => amOptCount R M k (V m' r))) :=
        le_finMaxNat (fun m' => finSumNat R (fun r => amOptCount R M k (V m' r))) m

private theorem part4_am_attains (R M : Nat) (hM : 0 < M) :
    ∀ (k : Nat) (V : AMVerifier R M k),
      ∃ P : AMProver R M k, amCount R M k V P = amOptCount R M k V
  | 0, _ => ⟨(), rfl⟩
  | k + 1, V => by
    rcases exists_eq_finMaxNat M hM (fun m => finSumNat R (fun r => amOptCount R M k (V m r))) with ⟨mOpt, hmOpt⟩
    have hbuild : ∀ (t : Nat) (ht : t ≤ R),
        ∃ next : Fin t → AMProver R M k,
          ∀ r : Fin t,
            amCount R M k (V mOpt ⟨r.val, Nat.lt_of_lt_of_le r.isLt ht⟩) (next r) =
              amOptCount R M k (V mOpt ⟨r.val, Nat.lt_of_lt_of_le r.isLt ht⟩) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
      | succ j ih =>
        intro hj
        rcases ih (Nat.le_of_lt hj) with ⟨next0, hnext0⟩
        rcases part4_am_attains R M hM k (V mOpt ⟨j, hj⟩) with ⟨Pj, hPj⟩
        refine ⟨fun r => if hlt : r.val < j then next0 ⟨r.val, hlt⟩ else Pj, ?_⟩
        intro r
        dsimp only
        by_cases hlt : r.val < j
        · rw [dif_pos hlt]
          exact hnext0 ⟨r.val, hlt⟩
        · rw [dif_neg hlt]
          have heq : r.val = j := by have := r.isLt; omega
          have hfin : (⟨r.val, Nat.lt_of_lt_of_le r.isLt hj⟩ : Fin R) = ⟨j, hj⟩ := Fin.ext heq
          rw [hfin]
          exact hPj
    rcases hbuild R (Nat.le_refl R) with ⟨next, hnext⟩
    refine ⟨(mOpt, next), ?_⟩
    change finSumNat R (fun r => amCount R M k (V mOpt r) (next r)) =
      finMaxNat M (fun m => finSumNat R (fun r => amOptCount R M k (V m r)))
    rw [finSumNat_congr hnext, hmOpt]

private theorem decodePoly_length (p : Nat) :
    ∀ (len code : Nat), (decodePoly p len code).length = len
  | 0, _ => rfl
  | len + 1, code => by
    unfold decodePoly
    simp [decodePoly_length p len (code / p)]

private theorem decodePoly_zero_eval (p : Nat) :
    ∀ (len x : Nat), evalPolyMod p (decodePoly p len 0) x = 0
  | 0, _ => rfl
  | len + 1, x => by
    unfold decodePoly
    simp only [Nat.zero_mod, Nat.zero_div]
    unfold evalPolyMod
    rw [decodePoly_zero_eval p len x]
    simp

private def encodePoly (p : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | len + 1, c :: rest => (c % p) + p * encodePoly p len rest

private theorem encodePoly_lt (p : Nat) (hp : 0 < p) :
    ∀ (len : Nat) (s : List Nat), encodePoly p len s < p ^ len
  | 0, _ => Nat.zero_lt_one
  | len + 1, [] => Nat.pow_pos hp
  | len + 1, c :: rest => by
    unfold encodePoly
    have hc : c % p < p := Nat.mod_lt c hp
    have hr : encodePoly p len rest < p ^ len := encodePoly_lt p hp len rest
    have hmul : p * (encodePoly p len rest + 1) ≤ p * p ^ len :=
      Nat.mul_le_mul_left p hr
    rw [Nat.pow_succ']
    have hdist : p * (encodePoly p len rest + 1) = p * encodePoly p len rest + p :=
      Nat.mul_succ p (encodePoly p len rest)
    omega

private theorem evalPolyMod_decode_encode (p : Nat) (hp : 0 < p) :
    ∀ (len : Nat) (s : List Nat), s.length ≤ len → ∀ x : Nat,
      evalPolyMod p (decodePoly p len (encodePoly p len s)) x = evalPolyMod p s x
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => absurd hlen (Nat.not_succ_le_zero _)
  | len + 1, [], _, x => decodePoly_zero_eval p (len + 1) x
  | len + 1, c :: rest, hlen, x => by
    have hrest : rest.length ≤ len := Nat.le_of_succ_le_succ hlen
    have hmod : (c % p + p * encodePoly p len rest) % p = c % p := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    have hdiv : (c % p + p * encodePoly p len rest) / p = encodePoly p len rest := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt c hp), Nat.zero_add]
    change evalPolyMod p
      (((c % p + p * encodePoly p len rest) % p) ::
        decodePoly p len ((c % p + p * encodePoly p len rest) / p)) x =
      (c + x * evalPolyMod p rest x) % p
    rw [hmod, hdiv]
    change (c % p + x * evalPolyMod p (decodePoly p len (encodePoly p len rest)) x) % p =
      (c + x * evalPolyMod p rest x) % p
    rw [evalPolyMod_decode_encode p hp len rest hrest x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem amCount_amReject (R M : Nat) :
    ∀ (k : Nat) (P : AMProver R M k), amCount R M k (amReject R M k) P = 0
  | 0, _ => rfl
  | k + 1, (_, next) => by
    change finSumNat R (fun r => amCount R M k (amReject R M k) (next r)) = 0
    exact finSumNat_zero (fun r => amCount_amReject R M k (next r))

private theorem finMaxNat_le (M B : Nat) (f : Fin M → Nat) (h : ∀ i, f i ≤ B) :
    finMaxNat M f ≤ B := by
  induction M with
  | zero => exact Nat.zero_le B
  | succ k ih =>
    change Nat.max (finMaxNat k (fun j => f j.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩) ≤ B
    exact Nat.max_le.mpr ⟨ih (fun j => f j.castSucc) (fun j => h j.castSucc), h ⟨k, Nat.lt_succ_self k⟩⟩

private theorem amOptCount_le_pow (R M : Nat) :
    ∀ (k : Nat) (V : AMVerifier R M k), amOptCount R M k V ≤ R ^ k
  | 0, v => by
    cases v <;> simp [amOptCount]
  | k + 1, V => by
    change finMaxNat M (fun m => finSumNat R (fun r => amOptCount R M k (V m r))) ≤ R ^ (k + 1)
    apply finMaxNat_le
    intro m
    calc
      finSumNat R (fun r => amOptCount R M k (V m r))
          ≤ finSumNat R (fun _ => R ^ k) :=
        finSumNat_le_finSumNat (fun r => amOptCount_le_pow R M k (V m r))
      _ = R * R ^ k := finSumNat_const R (R ^ k)
      _ = R ^ (k + 1) := Nat.pow_succ'.symm

private def amToSumCheckProver (p d : Nat) :
    (n : Nat) → AMProver p (p ^ (d + 1)) n → SumCheckProver p n
  | 0, () => ()
  | n + 1, (m, next) =>
    (decodePoly p (d + 1) m.val, fun r => amToSumCheckProver p d n (next r))

private theorem amCount_sumCheckAMVerifier (p d : Nat) :
    ∀ (n : Nat) (g : CoinVec p n → Nat) (H : Nat) (P : AMProver p (p ^ (d + 1)) n),
      amCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) P =
        sumCheckCount p d n g H (amToSumCheckProver p d n P)
  | 0, g, H, () => by
    change Bool.toNat (decide (g () % p = H % p)) = if g () % p = H % p then 1 else 0
    by_cases h : g () % p = H % p
    · simp [h]
    · simp [h]
  | n + 1, g, H, (m, next) => by
    let s := decodePoly p (d + 1) m.val
    have hslen : s.length ≤ d + 1 := Nat.le_of_eq (decodePoly_length p (d + 1) m.val)
    change finSumNat p (fun r =>
      amCount p (p ^ (d + 1)) n
        (if (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p then
          sumCheckAMVerifier p d n (fun r' => g (r, r')) (evalPolyMod p s r.val)
        else
          amReject p (p ^ (d + 1)) n)
        (next r)) =
      if s.length ≤ d + 1 ∧ (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p then
        finSumNat p (fun r =>
          sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val)
            (amToSumCheckProver p d n (next r)))
      else
        0
    by_cases hchk : (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p
    · rw [if_pos ⟨hslen, hchk⟩]
      apply finSumNat_congr
      intro r
      rw [if_pos hchk]
      exact amCount_sumCheckAMVerifier p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r)
    · rw [if_neg (fun h => hchk h.2)]
      apply finSumNat_zero
      intro r
      rw [if_neg hchk]
      exact amCount_amReject p (p ^ (d + 1)) n (next r)

private theorem sumCheckCount_le_amOptCount (p d : Nat) (hp : 0 < p) :
    ∀ (n : Nat) (g : CoinVec p n → Nat) (H : Nat) (P : SumCheckProver p n),
      sumCheckCount p d n g H P ≤ amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H)
  | 0, g, H, () => by
    change (if g () % p = H % p then 1 else 0) ≤ Bool.toNat (decide (g () % p = H % p))
    by_cases h : g () % p = H % p
    · simp [h]
    · simp [h]
  | n + 1, g, H, (s, next) => by
    change (if s.length ≤ d + 1 ∧ (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p then
      finSumNat p (fun r => sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r))
    else
      0) ≤
      finMaxNat (p ^ (d + 1)) (fun m =>
        finSumNat p (fun r => amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d (n + 1) g H m r)))
    by_cases hcond : s.length ≤ d + 1 ∧ (evalPolyMod p s 0 + evalPolyMod p s 1) % p = H % p
    · rw [if_pos hcond]
      rcases hcond with ⟨hslen, hchk⟩
      let m : Fin (p ^ (d + 1)) := ⟨encodePoly p (d + 1) s, encodePoly_lt p hp (d + 1) s⟩
      have heval : ∀ x : Nat, evalPolyMod p (decodePoly p (d + 1) m.val) x = evalPolyMod p s x :=
        evalPolyMod_decode_encode p hp (d + 1) s hslen
      have hchk' : (evalPolyMod p (decodePoly p (d + 1) m.val) 0 +
          evalPolyMod p (decodePoly p (d + 1) m.val) 1) % p = H % p := by
        rw [heval 0, heval 1]
        exact hchk
      calc
        finSumNat p (fun r => sumCheckCount p d n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r))
            ≤ finSumNat p (fun r =>
                amOptCount p (p ^ (d + 1)) n
                  (sumCheckAMVerifier p d n (fun r' => g (r, r')) (evalPolyMod p s r.val))) :=
          finSumNat_le_finSumNat (fun r =>
            sumCheckCount_le_amOptCount p d hp n (fun r' => g (r, r')) (evalPolyMod p s r.val) (next r))
        _ = finSumNat p (fun r =>
              amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d (n + 1) g H m r)) := by
          apply finSumNat_congr
          intro r
          change amOptCount p (p ^ (d + 1)) n
              (sumCheckAMVerifier p d n (fun r' => g (r, r')) (evalPolyMod p s r.val)) =
            amOptCount p (p ^ (d + 1)) n
              (if (evalPolyMod p (decodePoly p (d + 1) m.val) 0 +
                   evalPolyMod p (decodePoly p (d + 1) m.val) 1) % p = H % p then
                sumCheckAMVerifier p d n (fun r' => g (r, r'))
                  (evalPolyMod p (decodePoly p (d + 1) m.val) r.val)
              else
                amReject p (p ^ (d + 1)) n)
          rw [if_pos hchk', heval r.val]
        _ ≤ finMaxNat (p ^ (d + 1)) (fun m' =>
              finSumNat p (fun r => amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d (n + 1) g H m' r))) :=
          le_finMaxNat
            (fun m' => finSumNat p (fun r => amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d (n + 1) g H m' r)))
            m
    · rw [if_neg hcond]
      exact Nat.zero_le _

private theorem part4_sumcheck_am (p d n : Nat) (hp : IsPrimeMod p)
    (g : CoinVec p n → Nat) (H : Nat) (hdeg : HasIndivDeg p d hp.1 n g) :
    (boolSum p hp.1 n g = H % p →
      amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) = p ^ n) ∧
    (boolSum p hp.1 n g ≠ H % p →
      p * amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) ≤ n * d * p ^ n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  constructor
  · intro heq
    rcases part2_completeness p d hp.1 n g H hdeg heq with ⟨P, hP⟩
    have hge : p ^ n ≤ amOptCount p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H) := by
      rw [← hP]
      exact sumCheckCount_le_amOptCount p d hp0 n g H P
    exact Nat.le_antisymm (amOptCount_le_pow p (p ^ (d + 1)) n (sumCheckAMVerifier p d n g H)) hge
  · intro hne
    rcases part4_am_attains p (p ^ (d + 1)) (Nat.pow_pos hp0) n (sumCheckAMVerifier p d n g H) with ⟨Popt, hPopt⟩
    rw [← hPopt, amCount_sumCheckAMVerifier p d n g H Popt]
    exact part2_soundness p d hp n g H hdeg hne (amToSumCheckProver p d n Popt)

end Part4AM

end OMA.P_mo_74589

theorem OMA.solution : type_of% @OMA.S_mo_74589.main :=
  ⟨OMA.P_mo_74589.part1_proof,
   fun p d n hp g H hdeg =>
     ⟨OMA.P_mo_74589.part2_completeness p d hp.1 n g H hdeg,
      OMA.P_mo_74589.part2_soundness p d hp n g H hdeg⟩,
   ⟨OMA.P_mo_74589.part3_qbf, OMA.P_mo_74589.part3_lin⟩,
   ⟨fun R M k hM V =>
      ⟨OMA.P_mo_74589.part4_am_le R M k V,
       OMA.P_mo_74589.part4_am_attains R M hM k V⟩,
    fun p d n hp g H hdeg =>
      OMA.P_mo_74589.part4_sumcheck_am p d n hp g H hdeg⟩⟩
