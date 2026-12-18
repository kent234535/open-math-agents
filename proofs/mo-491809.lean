import OMAStatements.S_mo_491809

/-!
# Proof of MathOverflow 491809: Simple True Π⁰₁ Statements Independent of Weak Arithmetics

Complete first-principles proof of all four parts of `OMA.S_mo_491809.main`,
using only `Mathlib.Init` and zero `Classical.choice`.
-/

namespace OMA.S_mo_491809

/-! ## Shared Tuple & Choice-Free Uniform Bound Helpers -/

private theorem exists_bound_fin :
    ∀ {m : Nat} (P : Fin m → Nat → Prop),
      (∀ i a b, a ≤ b → P i a → P i b) →
      (∀ i, ∃ h, P i h) →
      ∃ H, ∀ i, P i H
  | 0, _, _, _ => ⟨0, fun i => nomatch i⟩
  | m + 1, P, hmono, hex => by
    obtain ⟨h0, hh0⟩ := hex ⟨0, Nat.zero_lt_succ m⟩
    have hex' : ∀ i : Fin m, ∃ h, P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ h :=
      fun i => hex ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hmono' : ∀ (i : Fin m) (a b : Nat), a ≤ b →
        P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ a →
        P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ b :=
      fun i a b hab hp => hmono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ a b hab hp
    obtain ⟨H, hH⟩ := exists_bound_fin (fun i h => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ h) hmono' hex'
    refine ⟨max h0 H, fun i => ?_⟩
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact hmono ⟨0, hv⟩ h0 (max h0 H) (Nat.le_max_left h0 H) hh0
      | succ j =>
        exact hmono ⟨j + 1, hv⟩ H (max h0 H) (Nat.le_max_right h0 H) (hH ⟨j, Nat.lt_of_succ_lt_succ hv⟩)

private theorem le_vecMax : ∀ {k : Nat} (xs : Fin k → Nat) (i : Fin k), xs i ≤ vecMax xs
  | 0, _, i => nomatch i
  | _ + 1, _, ⟨0, _⟩ => Nat.le_max_left _ _
  | _ + 1, xs, ⟨j + 1, h⟩ =>
    Nat.le_trans (le_vecMax (fun t => xs ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) ⟨j, Nat.lt_of_succ_lt_succ h⟩)
      (Nat.le_max_right _ _)

private theorem vecMax_le_of_forall :
    ∀ {k : Nat} {xs : Fin k → Nat} {B : Nat}, (∀ i, xs i ≤ B) → vecMax xs ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h =>
    Nat.max_le.mpr ⟨h ⟨0, Nat.zero_lt_succ _⟩,
      vecMax_le_of_forall (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)⟩

private theorem vecMax_vecCons {k : Nat} (a : Nat) (xs : Fin k → Nat) :
    vecMax (vecCons a xs) = max a (vecMax xs) := rfl

private theorem vecMax_const1 (n : Nat) : vecMax (fun (_ : Fin 1) => n) = n := by
  simp [vecMax]

private theorem le_vecSum : ∀ {k : Nat} (xs : Fin k → Nat) (i : Fin k), xs i ≤ vecSum xs
  | 0, _, i => nomatch i
  | _ + 1, _, ⟨0, _⟩ => Nat.le_add_right _ _
  | _ + 1, xs, ⟨j + 1, h⟩ =>
    Nat.le_trans (le_vecSum (fun t => xs ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) ⟨j, Nat.lt_of_succ_lt_succ h⟩)
      (Nat.le_add_left _ _)

private theorem vecSum_le_mul :
    ∀ {k : Nat} {xs : Fin k → Nat} {B : Nat}, (∀ i, xs i ≤ B) → vecSum xs ≤ k * B
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, xs, B, h => by
    have h0 : xs ⟨0, Nat.zero_lt_succ k⟩ ≤ B := h ⟨0, Nat.zero_lt_succ k⟩
    have htail : vecSum (fun i : Fin k => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤ k * B :=
      vecSum_le_mul (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    change xs ⟨0, Nat.zero_lt_succ k⟩ + vecSum (fun i : Fin k => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ≤ (k + 1) * B
    rw [Nat.succ_mul]
    omega

private theorem vecSum_const1 (n : Nat) : vecSum (fun (_ : Fin 1) => n) = n := by
  simp [vecSum]

/-! ## Part 1: Kalmár Elementary Functions vs. Exponential Tower -/

private theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := lt_two_pow (n + 1)
    rw [Nat.pow_succ]
    omega

private theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem two_mul_le_two_pow : ∀ x : Nat, 1 ≤ x → 2 * x ≤ 2 ^ x
  | 0, h => by omega
  | 1, _ => by decide
  | x + 2, _ => by
    have ih := two_mul_le_two_pow (x + 1) (by omega)
    rw [Nat.pow_succ]
    omega

private theorem sq_le_two_pow : ∀ x : Nat, 4 ≤ x → x * x ≤ 2 ^ x
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | x + 5, _ => by
    have ih := sq_le_two_pow (x + 4) (by omega)
    have hlin : 2 * (x + 4) + 1 ≤ (x + 4) * (x + 4) := by
      have h1 : 4 * (x + 4) ≤ (x + 4) * (x + 4) := Nat.mul_le_mul_right (x + 4) (by omega)
      omega
    have hstep : (x + 5) * (x + 5) = (x + 4) * (x + 4) + (2 * (x + 4) + 1) := by
      have h1 : (x + 5) * (x + 5) = (x + 4 + 1) * (x + 4 + 1) := rfl
      rw [h1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [Nat.pow_succ]
    omega

private theorem add_lt_two_pow {a b x : Nat} (hx : 1 ≤ x) (ha : a < x) (hb : b < x) :
    a + b < 2 ^ x := by
  have h1 := two_mul_le_two_pow x hx
  omega

private theorem mul_lt_two_pow {a b x : Nat} (hx : 1 ≤ x) (ha : a < x) (hb : b < x) :
    a * b < 2 ^ x := by
  if h4 : 4 ≤ x then
    have hsq := sq_le_two_pow x h4
    have h1 : a * b ≤ (x - 1) * x := Nat.mul_le_mul (by omega) (Nat.le_of_lt hb)
    have h2 : (x - 1) * x < x * x := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 h2) hsq
  else
    have hcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have : a = 0 := by omega
      subst this; simp
    · have hmul : a * b ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.lt_of_le_of_lt hmul (by decide)
    · have hmul : a * b ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.lt_of_le_of_lt hmul (by decide)

private theorem pow_self_lt_two_pow_two_pow (x : Nat) (hx : 1 ≤ x) :
    x ^ x < 2 ^ (2 ^ x) := by
  if h4 : 4 ≤ x then
    have h1 : x ^ x < (2 ^ x) ^ x := Nat.pow_lt_pow_left (lt_two_pow x) (by omega)
    have h2 : (2 ^ x) ^ x = 2 ^ (x * x) := (Nat.pow_mul 2 x x).symm
    have h3 : 2 ^ (x * x) ≤ 2 ^ (2 ^ x) := two_pow_mono (sq_le_two_pow x h4)
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3
  else
    have hcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide

private theorem tower_mono_right : ∀ {h a b : Nat}, a ≤ b → tower h a ≤ tower h b
  | 0, _, _, hab => hab
  | _ + 1, _, _, hab => two_pow_mono (tower_mono_right hab)

private theorem tower_lt_succ (h n : Nat) : tower h n < tower (h + 1) n :=
  lt_two_pow (tower h n)

private theorem tower_mono_left {h₁ h₂ n : Nat} (hh : h₁ ≤ h₂) : tower h₁ n ≤ tower h₂ n := by
  induction hh with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (tower_lt_succ _ n))

private theorem self_le_tower (h n : Nat) : n ≤ tower h n :=
  tower_mono_left (Nat.zero_le h)

private theorem tower_add : ∀ h₁ h₂ n : Nat, tower h₁ (tower h₂ n) = tower (h₁ + h₂) n
  | 0, _, _ => by simp [tower]
  | h₁ + 1, h₂, n => by
    rw [Nat.succ_add]
    simp [tower, tower_add h₁ h₂ n]

private theorem add_two_le_two_pow (x : Nat) (hx : 2 ≤ x) : x + 2 ≤ 2 ^ x := by
  have h := two_mul_le_two_pow x (by omega)
  omega

private theorem natSum_le_mul {f : Nat → Nat} {X : Nat} :
    ∀ b : Nat, (∀ y, y < b → f y ≤ X) → natSum f b ≤ b * X
  | 0, _ => Nat.zero_le _
  | b + 1, hf => by
    have ih := natSum_le_mul b (fun y hy => hf y (Nat.lt_succ_of_lt hy))
    have hlast := hf b (Nat.lt_succ_self b)
    change natSum f b + f b ≤ (b + 1) * X
    rw [Nat.succ_mul]
    omega

private theorem natProd_le_pow {f : Nat → Nat} {X : Nat} :
    ∀ b : Nat, (∀ y, y < b → f y ≤ X) → natProd f b ≤ X ^ b
  | 0, _ => Nat.le_refl 1
  | b + 1, hf => by
    have ih := natProd_le_pow b (fun y hy => hf y (Nat.lt_succ_of_lt hy))
    have hlast := hf b (Nat.lt_succ_self b)
    change natProd f b * f b ≤ X ^ (b + 1)
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih hlast

private theorem evalElem_lt_tower :
    ∀ {k : Nat} (e : ElemExpr k),
      ∃ h : Nat, ∀ xs : Fin k → Nat, evalElem e xs < tower h (vecMax xs + 2)
  | _, .zero _ =>
    ⟨0, fun xs => by
      change 0 < vecMax xs + 2
      omega⟩
  | _, .succ =>
    ⟨0, fun xs => by
      have h0 : xs ⟨0, Nat.zero_lt_succ 0⟩ ≤ vecMax xs := le_vecMax xs ⟨0, Nat.zero_lt_succ 0⟩
      change xs ⟨0, Nat.zero_lt_succ 0⟩ + 1 < vecMax xs + 2
      omega⟩
  | _, .proj i =>
    ⟨0, fun xs => by
      have hi : xs i ≤ vecMax xs := le_vecMax xs i
      change xs i < vecMax xs + 2
      omega⟩
  | _, .add =>
    ⟨1, fun xs => by
      have h0 : xs ⟨0, by decide⟩ < vecMax xs + 2 :=
        Nat.lt_of_le_of_lt (le_vecMax xs ⟨0, by decide⟩) (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      have h1 : xs ⟨1, by decide⟩ < vecMax xs + 2 :=
        Nat.lt_of_le_of_lt (le_vecMax xs ⟨1, by decide⟩) (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      exact add_lt_two_pow (Nat.le_add_left 1 (vecMax xs + 1)) h0 h1⟩
  | _, .sub =>
    ⟨0, fun xs => by
      have h0 : xs ⟨0, by decide⟩ ≤ vecMax xs := le_vecMax xs ⟨0, by decide⟩
      change xs ⟨0, by decide⟩ - xs ⟨1, by decide⟩ < vecMax xs + 2
      omega⟩
  | _, .mul =>
    ⟨1, fun xs => by
      have h0 : xs ⟨0, by decide⟩ < vecMax xs + 2 :=
        Nat.lt_of_le_of_lt (le_vecMax xs ⟨0, by decide⟩) (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      have h1 : xs ⟨1, by decide⟩ < vecMax xs + 2 :=
        Nat.lt_of_le_of_lt (le_vecMax xs ⟨1, by decide⟩) (Nat.lt_add_of_pos_right (by decide : 0 < 2))
      exact mul_lt_two_pow (Nat.le_add_left 1 (vecMax xs + 1)) h0 h1⟩
  | _, .comp g fs => by
    obtain ⟨hg, hgb⟩ := evalElem_lt_tower g
    have hfs : ∀ i, ∃ h, ∀ xs, evalElem (fs i) xs < tower h (vecMax xs + 2) :=
      fun i => evalElem_lt_tower (fs i)
    obtain ⟨hf, hfb⟩ := exists_bound_fin
      (fun i h => ∀ xs, evalElem (fs i) xs < tower h (vecMax xs + 2))
      (fun _ _ _ hab hp xs => Nat.lt_of_lt_of_le (hp xs) (tower_mono_left hab))
      hfs
    refine ⟨hg + (hf + 1), fun xs => ?_⟩
    have hmax : vecMax (fun i => evalElem (fs i) xs) ≤ tower hf (vecMax xs + 2) :=
      vecMax_le_of_forall (fun i => Nat.le_of_lt (hfb i xs))
    have hge2 : 2 ≤ tower hf (vecMax xs + 2) :=
      Nat.le_trans (by omega) (self_le_tower hf (vecMax xs + 2))
    have harg : vecMax (fun i => evalElem (fs i) xs) + 2 ≤ tower (hf + 1) (vecMax xs + 2) :=
      Nat.le_trans (Nat.add_le_add_right hmax 2) (add_two_le_two_pow _ hge2)
    have hstep := hgb (fun i => evalElem (fs i) xs)
    have hmono := tower_mono_right (h := hg) harg
    rw [tower_add] at hmono
    exact Nat.lt_of_lt_of_le hstep hmono
  | _, .bsum bound body => by
    obtain ⟨hb, hbb⟩ := evalElem_lt_tower bound
    obtain ⟨hf, hfb⟩ := evalElem_lt_tower body
    let H := max hb hf
    refine ⟨H + (H + 1) + 1, fun xs => ?_⟩
    let M := vecMax xs + 2
    have hM2 : 2 ≤ M := by omega
    have hB : evalElem bound xs < tower H M :=
      Nat.lt_of_lt_of_le (hbb xs) (tower_mono_left (Nat.le_max_left hb hf))
    let X := tower (H + (H + 1)) M
    have hXge1 : 1 ≤ X := Nat.le_trans (by omega) (self_le_tower (H + (H + 1)) M)
    have hB_lt_X : evalElem bound xs < X :=
      Nat.lt_of_lt_of_le hB (tower_mono_left (by omega))
    have hterm : ∀ y, y < evalElem bound xs → evalElem body (vecCons y xs) ≤ X - 1 := by
      intro y hy
      have hy_lt : y < tower H M := Nat.lt_trans hy hB
      have hvm : vecMax (vecCons y xs) + 2 ≤ tower H M + 2 := by
        rw [vecMax_vecCons]
        have h1 : vecMax xs ≤ tower H M := Nat.le_trans (by omega : vecMax xs ≤ M) (self_le_tower H M)
        have h2 : max y (vecMax xs) ≤ tower H M := Nat.max_le.mpr ⟨Nat.le_of_lt hy_lt, h1⟩
        omega
      have hge2 : 2 ≤ tower H M := Nat.le_trans hM2 (self_le_tower H M)
      have harg : vecMax (vecCons y xs) + 2 ≤ tower (H + 1) M :=
        Nat.le_trans hvm (add_two_le_two_pow _ hge2)
      have hbody := hfb (vecCons y xs)
      have h1 : tower hf (vecMax (vecCons y xs) + 2) ≤ tower H (tower (H + 1) M) :=
        Nat.le_trans (tower_mono_left (Nat.le_max_right hb hf)) (tower_mono_right harg)
      rw [tower_add] at h1
      have hlt : evalElem body (vecCons y xs) < X := Nat.lt_of_lt_of_le hbody h1
      omega
    have hsum : natSum (fun y => evalElem body (vecCons y xs)) (evalElem bound xs) ≤
        evalElem bound xs * (X - 1) := natSum_le_mul (evalElem bound xs) hterm
    have hmul : evalElem bound xs * (X - 1) < 2 ^ X :=
      mul_lt_two_pow hXge1 hB_lt_X (by omega)
    exact Nat.lt_of_le_of_lt hsum hmul
  | _, .bprod bound body => by
    obtain ⟨hb, hbb⟩ := evalElem_lt_tower bound
    obtain ⟨hf, hfb⟩ := evalElem_lt_tower body
    let H := max hb hf
    refine ⟨H + (H + 1) + 2, fun xs => ?_⟩
    let M := vecMax xs + 2
    have hM2 : 2 ≤ M := by omega
    have hB : evalElem bound xs < tower H M :=
      Nat.lt_of_lt_of_le (hbb xs) (tower_mono_left (Nat.le_max_left hb hf))
    let X := tower (H + (H + 1)) M
    have hXge1 : 1 ≤ X := Nat.le_trans (by omega) (self_le_tower (H + (H + 1)) M)
    have hB_le_X : evalElem bound xs ≤ X :=
      Nat.le_of_lt (Nat.lt_of_lt_of_le hB (tower_mono_left (by omega)))
    have hterm : ∀ y, y < evalElem bound xs → evalElem body (vecCons y xs) ≤ X := by
      intro y hy
      have hy_lt : y < tower H M := Nat.lt_trans hy hB
      have hvm : vecMax (vecCons y xs) + 2 ≤ tower H M + 2 := by
        rw [vecMax_vecCons]
        have h1 : vecMax xs ≤ tower H M := Nat.le_trans (by omega : vecMax xs ≤ M) (self_le_tower H M)
        have h2 : max y (vecMax xs) ≤ tower H M := Nat.max_le.mpr ⟨Nat.le_of_lt hy_lt, h1⟩
        omega
      have hge2 : 2 ≤ tower H M := Nat.le_trans hM2 (self_le_tower H M)
      have harg : vecMax (vecCons y xs) + 2 ≤ tower (H + 1) M :=
        Nat.le_trans hvm (add_two_le_two_pow _ hge2)
      have hbody := hfb (vecCons y xs)
      have h1 : tower hf (vecMax (vecCons y xs) + 2) ≤ tower H (tower (H + 1) M) :=
        Nat.le_trans (tower_mono_left (Nat.le_max_right hb hf)) (tower_mono_right harg)
      rw [tower_add] at h1
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le hbody h1)
    have hprod : natProd (fun y => evalElem body (vecCons y xs)) (evalElem bound xs) ≤
        X ^ (evalElem bound xs) := natProd_le_pow (evalElem bound xs) hterm
    have hpow : X ^ (evalElem bound xs) ≤ X ^ X := Nat.pow_le_pow_right hXge1 hB_le_X
    have hlt : X ^ X < 2 ^ (2 ^ X) := pow_self_lt_two_pow_two_pow X hXge1
    exact Nat.lt_of_le_of_lt (Nat.le_trans hprod hpow) hlt

private theorem tower_dominates_elem (e : ElemExpr 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalElem e (fun _ => n) < tower n (n + 2) := by
  obtain ⟨h, hb⟩ := evalElem_lt_tower e
  refine ⟨h, fun n hn => ?_⟩
  have h1 := hb (fun _ => n)
  rw [vecMax_const1] at h1
  exact Nat.lt_of_lt_of_le h1 (tower_mono_left hn)

/-! ## Part 2: Primitive Recursive Functions vs. Ackermann & Tower in PRA -/

private def doublePR : PrimRecExpr 1 :=
  .prec (.zero 0) (.comp .succ (fun _ => .comp .succ (fun _ => .proj ⟨1, by decide⟩)))

private def exp2PR : PrimRecExpr 1 :=
  .prec (.comp .succ (fun _ => .zero 0)) (.comp doublePR (fun _ => .proj ⟨1, by decide⟩))

private def towerPR : PrimRecExpr 2 :=
  .prec (.proj ⟨0, by decide⟩) (.comp exp2PR (fun _ => .proj ⟨1, by decide⟩))

private theorem evalPR_double (n : Nat) : evalPR doublePR (fun _ => n) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change evalPR doublePR (fun _ => n) + 1 + 1 = 2 * (n + 1)
    rw [ih]
    omega

private theorem evalPR_exp2 (n : Nat) : evalPR exp2PR (fun _ => n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : evalPR exp2PR (fun _ => n + 1) = evalPR doublePR (fun _ => evalPR exp2PR (fun _ => n)) := rfl
    rw [hstep, evalPR_double, ih, Nat.pow_succ]
    omega

private theorem tower_is_primRec :
    ∃ e : PrimRecExpr 2, ∀ k n : Nat, evalPR e (pairVec k n) = tower k n := by
  refine ⟨towerPR, fun k n => ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : evalPR towerPR (pairVec (k + 1) n) =
        evalPR exp2PR (fun _ => evalPR towerPR (pairVec k n)) := rfl
    rw [hstep, evalPR_exp2, ih]
    rfl

private theorem ack_succ_zero (m : Nat) : ack (m + 1) 0 = ack m 1 := by
  simp [ack]

private theorem ack_succ_succ (m n : Nat) : ack (m + 1) (n + 1) = ack m (ack (m + 1) n) := by
  simp [ack]

private theorem lt_ack : ∀ m n : Nat, n < ack m n
  | 0, n => by simp [ack]
  | m + 1, 0 => by
    rw [ack_succ_zero]
    exact Nat.lt_of_le_of_lt (Nat.zero_le 1) (lt_ack m 1)
  | m + 1, n + 1 => by
    rw [ack_succ_succ]
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (lt_ack (m + 1) n)) (lt_ack m (ack (m + 1) n))

private theorem ack_lt_ack_succ_right : ∀ m n : Nat, ack m n < ack m (n + 1)
  | 0, n => by simp [ack]
  | m + 1, n => by
    rw [ack_succ_succ]
    exact lt_ack m (ack (m + 1) n)

private theorem ack_mono_right {m a b : Nat} (hab : a ≤ b) : ack m a ≤ ack m b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (ack_lt_ack_succ_right m _))

private theorem ack_succ_right_le_succ_left : ∀ m n : Nat, ack m (n + 1) ≤ ack (m + 1) n
  | m, 0 => by rw [ack_succ_zero]; exact Nat.le_refl _
  | m, n + 1 => by
    rw [ack_succ_succ]
    have ih := ack_succ_right_le_succ_left m n
    have hlt := lt_ack m (n + 1)
    have h1 : n + 2 ≤ ack (m + 1) n := by omega
    exact ack_mono_right h1

private theorem ack_mono_left {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂) : ack m₁ n ≤ ack m₂ n := by
  induction hm with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_lt (ack_lt_ack_succ_right _ n))
      (ack_succ_right_le_succ_left _ n))

private theorem ack_add_right_le : ∀ m n c : Nat, ack m (n + c) ≤ ack (m + c) n
  | m, n, 0 => Nat.le_refl _
  | m, n, c + 1 => by
    have h1 : ack m (n + (c + 1)) ≤ ack (m + 1) (n + c) := ack_succ_right_le_succ_left m (n + c)
    have h2 : ack (m + 1) (n + c) ≤ ack (m + 1 + c) n := ack_add_right_le (m + 1) n c
    have h3 : m + 1 + c = m + (c + 1) := by omega
    rw [h3] at h2
    exact Nat.le_trans h1 h2

private theorem ack_one : ∀ n : Nat, ack 1 n = n + 2
  | 0 => by simp [ack]
  | n + 1 => by
    rw [ack_succ_succ, ack_one n]
    simp [ack]

private theorem ack_two : ∀ n : Nat, ack 2 n = 2 * n + 3
  | 0 => by simp [ack]
  | n + 1 => by
    rw [ack_succ_succ, ack_two n, ack_one]
    omega

private theorem ack_comp_le {m z : Nat} (hz : 1 ≤ z) : ack m (ack m z) ≤ ack (m + 1) z := by
  cases z with
  | zero => omega
  | succ z' =>
    rw [ack_succ_succ]
    exact ack_mono_right (ack_succ_right_le_succ_left m z')

private theorem mul_ack_le (M x : Nat) (hM : 2 ≤ M) :
    ∀ m : Nat, m * ack M x ≤ ack (M + 1) (x + m)
  | 0 => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | m + 1 => by
    have ih := mul_ack_le M x hM m
    have hle : ack M x ≤ ack (M + 1) (x + m) :=
      Nat.le_trans (ack_mono_right (Nat.le_add_right x m)) (ack_mono_left (Nat.le_succ M))
    have hsum : (m + 1) * ack M x ≤ 2 * ack (M + 1) (x + m) := by
      rw [Nat.succ_mul]
      omega
    have h2 : 2 * ack (M + 1) (x + m) ≤ ack 2 (ack (M + 1) (x + m)) := by
      rw [ack_two]; omega
    have h3 : ack 2 (ack (M + 1) (x + m)) ≤ ack M (ack (M + 1) (x + m)) := ack_mono_left hM
    have h4 : ack M (ack (M + 1) (x + m)) = ack (M + 1) (x + (m + 1)) := by
      rw [← Nat.add_assoc, ack_succ_succ]
    exact Nat.le_trans hsum (Nat.le_trans h2 (h4 ▸ h3))

private theorem evalPR_lt_ack :
    ∀ {k : Nat} (e : PrimRecExpr k),
      ∃ m : Nat, ∀ xs : Fin k → Nat, evalPR e xs < ack m (vecSum xs)
  | _, .zero _ =>
    ⟨0, fun xs => by
      simp [evalPR, ack]⟩
  | _, .succ =>
    ⟨1, fun xs => by
      have hsum : vecSum xs = xs ⟨0, Nat.zero_lt_succ 0⟩ := by
        simp [vecSum]
      rw [ack_one, hsum]
      change xs ⟨0, Nat.zero_lt_succ 0⟩ + 1 < xs ⟨0, Nat.zero_lt_succ 0⟩ + 2
      omega⟩
  | _, .proj i =>
    ⟨0, fun xs => by
      have hi : xs i ≤ vecSum xs := le_vecSum xs i
      simp only [evalPR, ack]
      omega⟩
  | _, .comp (m := m) g fs => by
    obtain ⟨mg, hgb⟩ := evalPR_lt_ack g
    have hfs : ∀ i, ∃ c, ∀ xs, evalPR (fs i) xs < ack c (vecSum xs) :=
      fun i => evalPR_lt_ack (fs i)
    obtain ⟨mf, hfb⟩ := exists_bound_fin
      (fun i c => ∀ xs, evalPR (fs i) xs < ack c (vecSum xs))
      (fun _ _ _ hab hp xs => Nat.lt_of_lt_of_le (hp xs) (ack_mono_left hab))
      hfs
    let M := max mg (max mf 2)
    have hM2 : 2 ≤ M := Nat.le_trans (Nat.le_max_right mf 2) (Nat.le_max_right mg _)
    have hMg : mg ≤ M := Nat.le_max_left mg _
    have hMf : mf ≤ M := Nat.le_trans (Nat.le_max_left mf 2) (Nat.le_max_right mg _)
    refine ⟨(M + 1) + (m + 1), fun xs => ?_⟩
    have hsum_le : vecSum (fun i => evalPR (fs i) xs) ≤ m * ack M (vecSum xs) :=
      vecSum_le_mul (fun i => Nat.le_of_lt (Nat.lt_of_lt_of_le (hfb i xs) (ack_mono_left hMf)))
    have harg : vecSum (fun i => evalPR (fs i) xs) ≤ ack (M + 1) (vecSum xs + m) :=
      Nat.le_trans hsum_le (mul_ack_le M (vecSum xs) hM2 m)
    have hg1 : evalPR g (fun i => evalPR (fs i) xs) < ack M (vecSum (fun i => evalPR (fs i) xs)) :=
      Nat.lt_of_lt_of_le (hgb _) (ack_mono_left hMg)
    have hg2 : ack M (vecSum (fun i => evalPR (fs i) xs)) ≤ ack (M + 1) (vecSum xs + (m + 1)) := by
      have hstep : ack M (vecSum (fun i => evalPR (fs i) xs)) ≤ ack M (ack (M + 1) (vecSum xs + m)) :=
        ack_mono_right harg
      have heq : ack M (ack (M + 1) (vecSum xs + m)) = ack (M + 1) (vecSum xs + (m + 1)) := by
        rw [← Nat.add_assoc, ack_succ_succ]
      exact heq ▸ hstep
    exact Nat.lt_of_lt_of_le hg1 (Nat.le_trans hg2 (ack_add_right_le (M + 1) (vecSum xs) (m + 1)))
  | _, .prec base step => by
    obtain ⟨mb, hbb⟩ := evalPR_lt_ack base
    obtain ⟨ms, hsb⟩ := evalPR_lt_ack step
    let M := max mb (max ms 2)
    have hM2 : 2 ≤ M := Nat.le_trans (Nat.le_max_right ms 2) (Nat.le_max_right mb _)
    have hMb : mb ≤ M := Nat.le_max_left mb _
    have hMs : ms ≤ M := Nat.le_trans (Nat.le_max_left ms 2) (Nat.le_max_right mb _)
    refine ⟨M + 3, fun xs => ?_⟩
    let tail : Fin _ → Nat := fun i => xs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hloop : ∀ y : Nat,
        precLoop (evalPR base tail) (fun u r => evalPR step (vecCons u (vecCons r tail))) y <
          ack (M + 2) (y + vecSum tail + 1) := by
      intro y
      induction y with
      | zero =>
        have h0 : evalPR base tail < ack M (vecSum tail) :=
          Nat.lt_of_lt_of_le (hbb tail) (ack_mono_left hMb)
        have h1 : ack M (vecSum tail) ≤ ack (M + 2) (0 + vecSum tail + 1) :=
          Nat.le_trans (ack_mono_right (by omega)) (ack_mono_left (by omega))
        exact Nat.lt_of_lt_of_le h0 h1
      | succ y ih =>
        let r := precLoop (evalPR base tail) (fun u r => evalPR step (vecCons u (vecCons r tail))) y
        let z := ack (M + 2) (y + vecSum tail + 1)
        have hr_lt : r < z := ih
        have hz_gt : y + vecSum tail + 1 < z := lt_ack (M + 2) (y + vecSum tail + 1)
        have hz_pos : 1 ≤ z := by omega
        have hsum_arg : vecSum (vecCons y (vecCons r tail)) < 2 * z := by
          change y + (r + vecSum tail) < 2 * z
          omega
        have harg_le : vecSum (vecCons y (vecCons r tail)) ≤ ack M z := by
          have h1 : 2 * z ≤ ack 2 z := by rw [ack_two]; omega
          have h2 : ack 2 z ≤ ack M z := ack_mono_left hM2
          exact Nat.le_trans (Nat.le_of_lt hsum_arg) (Nat.le_trans h1 h2)
        have hst : evalPR step (vecCons y (vecCons r tail)) < ack M (vecSum (vecCons y (vecCons r tail))) :=
          Nat.lt_of_lt_of_le (hsb _) (ack_mono_left hMs)
        have h1 : ack M (vecSum (vecCons y (vecCons r tail))) ≤ ack M (ack M z) :=
          ack_mono_right harg_le
        have h2 : ack M (ack M z) ≤ ack (M + 1) z := ack_comp_le hz_pos
        have h3 : ack (M + 1) z = ack (M + 2) (y + 1 + vecSum tail + 1) := by
          have heq : y + 1 + vecSum tail + 1 = (y + vecSum tail + 1) + 1 := by omega
          rw [heq, ack_succ_succ]
        exact Nat.lt_of_lt_of_le hst (Nat.le_trans h1 (h3 ▸ h2))
    have hfin := hloop (xs ⟨0, Nat.zero_lt_succ _⟩)
    have hsum_eq : xs ⟨0, Nat.zero_lt_succ _⟩ + vecSum tail = vecSum xs := rfl
    rw [hsum_eq] at hfin
    exact Nat.lt_of_lt_of_le hfin (ack_succ_right_le_succ_left (M + 2) (vecSum xs))

private theorem ack_dominates_primRec (e : PrimRecExpr 1) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalPR e (fun _ => n) < ack n n := by
  obtain ⟨m, hb⟩ := evalPR_lt_ack e
  refine ⟨m, fun n hn => ?_⟩
  have h1 := hb (fun _ => n)
  rw [vecSum_const1] at h1
  exact Nat.lt_of_lt_of_le h1 (ack_mono_left hn)

/-! ## Part 3: First-Principles Π⁰₁ Machine Non-Halting Independence -/

private theorem pi1_independence
    (U : Nat → Nat → Nat → Bool) (Prv Ref : Nat → Nat → Bool)
    (hsound : ∀ p c : Nat, Prv p c = true → ∀ t : Nat, U c c t = false)
    (href : ∀ p c : Nat, Ref p c = true → ∃ t : Nat, U c c t = true)
    (hrep : ∃ e : Nat, ∀ x t : Nat, U e x t = Prv t x) :
    ∃ e : Nat,
      (∀ t : Nat, U e e t = false) ∧
      (∀ p : Nat, Prv p e = false) ∧
      (∀ p : Nat, Ref p e = false) := by
  obtain ⟨e, he⟩ := hrep
  have htrue : ∀ t : Nat, U e e t = false := by
    intro t
    cases h : U e e t with
    | false => rfl
    | true =>
      have hprv : Prv t e = true := by rw [← he e t]; exact h
      have hfalse := hsound t e hprv t
      rw [h] at hfalse
      cases hfalse
  have hunprv : ∀ p : Nat, Prv p e = false := by
    intro p
    rw [← he e p]
    exact htrue p
  have hunref : ∀ p : Nat, Ref p e = false := by
    intro p
    cases h : Ref p e with
    | false => rfl
    | true =>
      obtain ⟨t, ht⟩ := href p e h
      have hf := htrue t
      rw [ht] at hf
      cases hf
  exact ⟨e, htrue, hunprv, hunref⟩

/-! ## Part 4: Non-Degenerate Concrete Instantiation -/

private def samplePrv (p c : Nat) : Bool :=
  (p == 0) && (c == 0)

private def sampleRef (p c : Nat) : Bool :=
  ((p == 0) && (c == 1)) || (decide (3 ≤ c) && (p == c - 2))

private def sampleU (e x t : Nat) : Bool :=
  match e with
  | 0 => false
  | 1 => t == 0
  | 2 => samplePrv t x
  | k + 3 => t == k + 1

private theorem concrete_pi1_instantiation :
    ∃ (U : Nat → Nat → Nat → Bool) (Prv Ref : Nat → Nat → Bool) (e : Nat),
      (∀ p c : Nat, Prv p c = true → ∀ t : Nat, U c c t = false) ∧
      (∀ p c : Nat, Ref p c = true → ∃ t : Nat, U c c t = true) ∧
      (∃ p c : Nat, Prv p c = true) ∧
      (∀ n : Nat, ∃ p c : Nat, n ≤ c ∧ Ref p c = true) ∧
      (∀ x t : Nat, U e x t = Prv t x) ∧
      (∀ t : Nat, U e e t = false) ∧
      (∀ p : Nat, Prv p e = false) ∧
      (∀ p : Nat, Ref p e = false) := by
  have hsound : ∀ p c : Nat, samplePrv p c = true → ∀ t : Nat, sampleU c c t = false := by
    intro p c h t
    cases c with
    | zero => rfl
    | succ c' => simp [samplePrv] at h
  have href : ∀ p c : Nat, sampleRef p c = true → ∃ t : Nat, sampleU c c t = true := by
    intro p c h
    match c with
    | 0 => simp [sampleRef] at h
    | 1 => exact ⟨0, rfl⟩
    | 2 => simp [sampleRef] at h
    | k + 3 => exact ⟨k + 1, by simp [sampleU]⟩
  have hrep : ∀ x t : Nat, sampleU 2 x t = samplePrv t x := fun _ _ => rfl
  have htrue : ∀ t : Nat, sampleU 2 2 t = false := by
    intro t
    simp [sampleU, samplePrv]
  have hunprv : ∀ p : Nat, samplePrv p 2 = false := by
    intro p
    simp [samplePrv]
  have hunref : ∀ p : Nat, sampleRef p 2 = false := by
    intro p
    simp [sampleRef]
  have hpos_prv : ∃ p c : Nat, samplePrv p c = true := ⟨0, 0, rfl⟩
  have hinf_ref : ∀ n : Nat, ∃ p c : Nat, n ≤ c ∧ sampleRef p c = true := by
    intro n
    refine ⟨n + 1, n + 3, by omega, ?_⟩
    have hge : 3 ≤ n + 3 := by omega
    have hsub : n + 3 - 2 = n + 1 := by omega
    simp [sampleRef, hge, hsub]
  exact ⟨sampleU, samplePrv, sampleRef, 2, hsound, href, hpos_prv, hinf_ref, hrep, htrue, hunprv, hunref⟩

end OMA.S_mo_491809

theorem OMA.solution : type_of% @OMA.S_mo_491809.main :=
  ⟨⟨fun _ e => OMA.S_mo_491809.evalElem_lt_tower e,
    fun e => OMA.S_mo_491809.tower_dominates_elem e⟩,
   ⟨OMA.S_mo_491809.tower_is_primRec,
    fun _ e => OMA.S_mo_491809.evalPR_lt_ack e,
    fun e => OMA.S_mo_491809.ack_dominates_primRec e⟩,
   fun U Prv Ref hs hr hrep => OMA.S_mo_491809.pi1_independence U Prv Ref hs hr hrep,
   OMA.S_mo_491809.concrete_pi1_instantiation⟩
