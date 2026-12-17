import OMAStatements.S_mo_95499

open OMA.S_mo_95499

namespace OMA.P_mo_95499

-- ============================================================================
-- 1. Finite Function Equality Helpers
-- ============================================================================

private theorem finEqAux_true_iff {α : Type} (eqb : α → α → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → α),
      finEqAux eqb k n hk f g = true ↔ ∀ i : Fin n, i.val < k → f i = g i
  | 0, _, _, _, _ => by
      constructor
      · intro _ i hi; exact False.elim (Nat.not_lt_zero i.val hi)
      · intro _; rfl
  | k + 1, n, hk, f, g => by
      dsimp only [finEqAux]
      rw [Bool.and_eq_true, finEqAux_true_iff eqb heqb k n (Nat.le_of_succ_le hk) f g, heqb]
      constructor
      · intro ⟨hprev, hlast⟩ i hi
        rcases Decidable.em (i.val < k) with hlt | hlt
        · exact hprev i hlt
        · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
          rw [heq]; exact hlast
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩

private theorem finEqFin_true_iff {n : Nat} (f g : Fin n → Fin n) :
    finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) f g = true ↔
      ∀ i : Fin n, f i = g i := by
  have heqb : ∀ a b : Fin n, decide (a.val = b.val) = true ↔ a = b := by
    intro a b
    rw [decide_eq_true_eq]
    exact ⟨Fin.ext, congrArg Fin.val⟩
  rw [finEqAux_true_iff _ heqb n n (Nat.le_refl n) f g]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

private theorem finEqBool_true_iff {n : Nat} (f g : Fin n → Bool) :
    finEqAux (fun a b => a == b) n n (Nat.le_refl n) f g = true ↔
      ∀ i : Fin n, f i = g i := by
  have heqb : ∀ a b : Bool, (a == b) = true ↔ a = b := fun a b => beq_iff_eq
  rw [finEqAux_true_iff _ heqb n n (Nat.le_refl n) f g]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

private theorem finEqFin_congr_left {n : Nat} {f₁ f₂ g : Fin n → Fin n}
    (h : ∀ i, f₁ i = f₂ i) :
    finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) f₁ g =
    finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) f₂ g := by
  cases h₁ : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) f₁ g
  · cases h₂ : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) f₂ g
    · rfl
    · have hEq := (finEqFin_true_iff f₂ g).mp h₂
      have hEq₁ : ∀ i, f₁ i = g i := fun i => by rw [h i]; exact hEq i
      rw [(finEqFin_true_iff f₁ g).mpr hEq₁] at h₁
      exact Bool.noConfusion h₁
  · have hEq := (finEqFin_true_iff f₁ g).mp h₁
    have hEq₂ : ∀ i, f₂ i = g i := fun i => by rw [← h i]; exact hEq i
    exact ((finEqFin_true_iff f₂ g).mpr hEq₂).symm

private theorem finEqBool_congr_left {n : Nat} {f₁ f₂ g : Fin n → Bool}
    (h : ∀ i, f₁ i = f₂ i) :
    finEqAux (fun a b => a == b) n n (Nat.le_refl n) f₁ g =
    finEqAux (fun a b => a == b) n n (Nat.le_refl n) f₂ g := by
  cases h₁ : finEqAux (fun a b => a == b) n n (Nat.le_refl n) f₁ g
  · cases h₂ : finEqAux (fun a b => a == b) n n (Nat.le_refl n) f₂ g
    · rfl
    · have hEq := (finEqBool_true_iff f₂ g).mp h₂
      have hEq₁ : ∀ i, f₁ i = g i := fun i => by rw [h i]; exact hEq i
      rw [(finEqBool_true_iff f₁ g).mpr hEq₁] at h₁
      exact Bool.noConfusion h₁
  · have hEq := (finEqBool_true_iff f₁ g).mp h₁
    have hEq₂ : ∀ i, f₂ i = g i := fun i => by rw [← h i]; exact hEq i
    exact ((finEqBool_true_iff f₂ g).mpr hEq₂).symm

-- ============================================================================
-- 2. Commutative Monoid Fold over Fin n and Permutation Invariance
-- ============================================================================

private def foldFinAux {α : Type} (e : α) (op : α → α → α) :
    ∀ (k n : Nat), k ≤ n → (Fin n → α) → α
  | 0, _, _, _ => e
  | k + 1, n, h, f => op (foldFinAux e op k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

private def foldFin {α : Type} (e : α) (op : α → α → α) {n : Nat} (f : Fin n → α) : α :=
  foldFinAux e op n n (Nat.le_refl n) f

private theorem foldFinAux_congr {α : Type} (e : α) (op : α → α → α) :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → α),
      (∀ i : Fin n, i.val < k → f i = g i) →
      foldFinAux e op k n h f = foldFinAux e op k n h g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, h, f, g, hfg => by
      dsimp only [foldFinAux]
      rw [foldFinAux_congr e op k n (Nat.le_of_succ_le h) f g
            (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
          hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem foldFinAux_update {α : Type} (e : α) (op : α → α → α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) :
    ∀ (k n : Nat) (hk : k ≤ n) (f : Fin n → α) (idx : Fin n) (v : α),
      idx.val < k →
      op (foldFinAux e op k n hk (fun i => if i = idx then v else f i)) (f idx) =
      op (foldFinAux e op k n hk f) v
  | 0, _, _, _, idx, _, hlt => False.elim (Nat.not_lt_zero idx.val hlt)
  | k + 1, n, hk, f, idx, v, hlt => by
      dsimp only [foldFinAux]
      rcases Decidable.em (idx.val = k) with heq | heq
      · have hidx : idx = ⟨k, hk⟩ := Fin.ext heq
        have hprev :
            foldFinAux e op k n (Nat.le_of_succ_le hk) (fun i => if i = idx then v else f i) =
            foldFinAux e op k n (Nat.le_of_succ_le hk) f := by
          apply foldFinAux_congr
          intro i hi
          have hne : i ≠ idx := fun h => by subst h; omega
          rw [if_neg hne]
        rw [hprev, hidx, if_pos rfl, hassoc, hcomm v (f ⟨k, hk⟩), ← hassoc]
      · have hlt' : idx.val < k := by omega
        have hne : (⟨k, hk⟩ : Fin n) ≠ idx := fun h => heq (congrArg Fin.val h).symm
        rw [if_neg hne]
        calc
          op (op (foldFinAux e op k n (Nat.le_of_succ_le hk) (fun i => if i = idx then v else f i))
                 (f ⟨k, hk⟩)) (f idx)
              = op (op (foldFinAux e op k n (Nat.le_of_succ_le hk)
                          (fun i => if i = idx then v else f i)) (f idx)) (f ⟨k, hk⟩) := by
                  rw [hassoc, hcomm (f ⟨k, hk⟩) (f idx), ← hassoc]
          _ = op (op (foldFinAux e op k n (Nat.le_of_succ_le hk) f) v) (f ⟨k, hk⟩) := by
                  rw [foldFinAux_update e op hassoc hcomm k n (Nat.le_of_succ_le hk) f idx v hlt']
          _ = op (op (foldFinAux e op k n (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)) v := by
                  rw [hassoc, hcomm v (f ⟨k, hk⟩), ← hassoc]

private theorem foldFin_perm {α : Type} (e : α) (op : α → α → α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a) :
    ∀ (n : Nat) (σ : Perm n) (f : Fin n → α),
      foldFin e op (fun i => f (σ.toFun i)) = foldFin e op f
  | 0, _, _ => rfl
  | n + 1, σ, f => by
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let k : Fin (n + 1) := σ.invFun last
      let swapFun : Fin (n + 1) → Fin (n + 1) :=
        fun i => if i = k then last else if i = last then k else i
      have hswap_inv : ∀ i, swapFun (swapFun i) = i := by
        intro i
        dsimp only [swapFun]
        rcases Decidable.em (i = k) with h1 | h1
        · subst h1
          rcases Decidable.em (k = last) with hkl | hkl
          · rw [if_pos rfl, if_pos hkl.symm, hkl]
          · rw [if_pos rfl, if_neg (Ne.symm hkl), if_pos rfl]
        · rcases Decidable.em (i = last) with h2 | h2
          · subst h2
            rw [if_neg h1, if_pos rfl, if_pos rfl]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
      let τFun : Fin (n + 1) → Fin (n + 1) := fun i => σ.toFun (swapFun i)
      let τInv : Fin (n + 1) → Fin (n + 1) := fun i => swapFun (σ.invFun i)
      have hτ_last : τFun last = last := by
        dsimp only [τFun, swapFun]
        rcases Decidable.em (last = k) with hlk | hlk
        · rw [if_pos hlk]; exact (congrArg σ.toFun hlk).trans (σ.right_inv last)
        · rw [if_neg hlk, if_pos rfl]; exact σ.right_inv last
      have hτ_inv_last : τInv last = last := by
        dsimp only [τInv, swapFun]
        rw [if_pos rfl]
      have hτ_lt : ∀ i : Fin n, (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg τInv heq
          have hleft : τInv (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
            dsimp only [τInv, τFun]
            rw [σ.left_inv, hswap_inv]
          rw [hleft, hτ_inv_last] at h1
          have hval := congrArg Fin.val h1
          exact Nat.ne_of_lt i.isLt hval
        have hlt := (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hne_val : (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n :=
          fun hv => hne (Fin.ext hv)
        omega
      have hτ_inv_lt : ∀ i : Fin n, (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg τFun heq
          have hright : τFun (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
            dsimp only [τFun, τInv]
            rw [hswap_inv, σ.right_inv]
          rw [hright, hτ_last] at h1
          have hval := congrArg Fin.val h1
          exact Nat.ne_of_lt i.isLt hval
        have hlt := (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hne_val : (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n :=
          fun hv => hne (Fin.ext hv)
        omega
      let τRestr : Perm n :=
        { toFun := fun i => ⟨(τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_lt i⟩
          invFun := fun i => ⟨(τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_inv_lt i⟩
          left_inv := fun i => by
            apply Fin.ext
            dsimp only
            have h1 : τInv (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
              dsimp only [τInv, τFun]; rw [σ.left_inv, hswap_inv]
            exact congrArg Fin.val h1
          right_inv := fun i => by
            apply Fin.ext
            dsimp only
            have h1 : τFun (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
              dsimp only [τFun, τInv]; rw [hswap_inv, σ.right_inv]
            exact congrArg Fin.val h1 }
      have hswap_step : foldFin e op (fun i => f (σ.toFun i)) =
          foldFin e op (fun i => f (τFun i)) := by
        dsimp only [foldFin, foldFinAux]
        rcases Decidable.em (k = last) with hkl | hkl
        · have hcongr : ∀ i : Fin (n + 1), swapFun i = i := by
            intro i
            dsimp only [swapFun]
            rcases Decidable.em (i = k) with h1 | h1
            · rw [if_pos h1, h1, hkl]
            · rw [if_neg h1, if_neg (fun h => h1 (h.trans hkl.symm))]
          rw [foldFinAux_congr e op n (n + 1) (Nat.le_succ n)
                (fun i => f (σ.toFun i)) (fun i => f (τFun i))
                (fun i _ => by dsimp only [τFun]; rw [hcongr])]
          dsimp only [τFun]; rw [hcongr]
        · have hklt : k.val < n := by
            have hk_ne : k.val ≠ n := fun hv => hkl (Fin.ext hv)
            have := k.isLt; omega
          have hτ_k : f (τFun last) = f (σ.toFun k) := by
            rw [hτ_last]; exact (congrArg f (σ.right_inv last)).symm
          have hτ_body :
              foldFinAux e op n (n + 1) (Nat.le_succ n) (fun i => f (τFun i)) =
              foldFinAux e op n (n + 1) (Nat.le_succ n)
                (fun i => if i = k then f (σ.toFun last) else f (σ.toFun i)) := by
            apply foldFinAux_congr
            intro i hi
            have hilast : i ≠ last := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
            dsimp only [τFun, swapFun]
            rcases Decidable.em (i = k) with hik | hik
            · rw [if_pos hik, if_pos hik]
            · rw [if_neg hik, if_neg hilast, if_neg hik]
          rw [hτ_body, hτ_k]
          exact (foldFinAux_update e op hassoc hcomm n (n + 1) (Nat.le_succ n)
            (fun i => f (σ.toFun i)) k (f (σ.toFun last)) hklt).symm
      rw [hswap_step]
      dsimp only [foldFin, foldFinAux]
      rw [hτ_last]
      have hcast : ∀ (g : Fin (n + 1) → α) (m : Nat) (hm : m ≤ n),
          foldFinAux e op m (n + 1) (Nat.le_trans hm (Nat.le_succ n)) g =
          foldFinAux e op m n hm (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro g m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm
            dsimp only [foldFinAux]
            rw [ih (Nat.le_of_succ_le hm)]
      rw [hcast (fun i => f (τFun i)) n (Nat.le_refl n),
          hcast f n (Nat.le_refl n)]
      have hih := foldFin_perm e op hassoc hcomm n τRestr
        (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      dsimp only [foldFin] at hih
      rw [hih]

-- ============================================================================
-- 3. Parity and Sign Character Properties
-- ============================================================================

private theorem signParityAux_eq_fold :
    ∀ (k n : Nat) (hk : k ≤ n) (ε : Fin n → Bool),
      signParityAux k n hk ε = foldFinAux false xor k n hk ε
  | 0, _, _, _ => rfl
  | k + 1, n, hk, ε => by
      dsimp only [signParityAux, foldFinAux]
      rw [signParityAux_eq_fold k n (Nat.le_of_succ_le hk) ε]

private theorem signParity_perm {n : Nat} (σ : Perm n) (ε : Fin n → Bool) :
    signParity (fun i => ε (σ.toFun i)) = signParity ε := by
  dsimp only [signParity]
  rw [signParityAux_eq_fold, signParityAux_eq_fold]
  exact foldFin_perm false xor Bool.xor_assoc Bool.xor_comm n σ ε

private theorem signParityAux_xor :
    ∀ (k n : Nat) (hk : k ≤ n) (ε₁ ε₂ : Fin n → Bool),
      signParityAux k n hk (signXor ε₁ ε₂) =
      xor (signParityAux k n hk ε₁) (signParityAux k n hk ε₂)
  | 0, _, _, _, _ => rfl
  | k + 1, n, hk, ε₁, ε₂ => by
      dsimp only [signParityAux, signXor]
      rw [signParityAux_xor k n (Nat.le_of_succ_le hk) ε₁ ε₂]
      cases signParityAux k n (Nat.le_of_succ_le hk) ε₁ <;>
      cases signParityAux k n (Nat.le_of_succ_le hk) ε₂ <;>
      cases ε₁ ⟨k, hk⟩ <;> cases ε₂ ⟨k, hk⟩ <;> rfl

private theorem signParity_xor {n : Nat} (ε₁ ε₂ : Fin n → Bool) :
    signParity (signXor ε₁ ε₂) = xor (signParity ε₁) (signParity ε₂) :=
  signParityAux_xor n n (Nat.le_refl n) ε₁ ε₂

private theorem signParityAux_snoc (n : Nat) (b : Bool) (ε : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      signParityAux k (n + 1) (Nat.le_trans hk (Nat.le_succ n)) (signSnoc b ε) =
      signParityAux k n hk ε
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [signParityAux, signSnoc]
      rw [dif_pos (show k < n from hk), signParityAux_snoc n b ε k (Nat.le_of_succ_le hk)]

private theorem signParity_snoc {n : Nat} (b : Bool) (ε : Fin n → Bool) :
    signParity (signSnoc b ε) = xor (signParity ε) b := by
  dsimp only [signParity, signParityAux]
  rw [signParityAux_snoc n b ε n (Nat.le_refl n)]
  dsimp only [signSnoc]
  rw [dif_neg (Nat.lt_irrefl n)]

private theorem mem_signVecsWithParity :
    ∀ (n : Nat) (p : Bool) (ε : Fin n → Bool),
      ε ∈ signVecsWithParity n p → signParity ε = p
  | 0, false, ε, hmem => by
      dsimp only [signVecsWithParity] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem; rfl
  | 0, true, _, hmem => by
      dsimp only [signVecsWithParity] at hmem
      exact False.elim (List.not_mem_nil hmem)
  | n + 1, p, ε, hmem => by
      dsimp only [signVecsWithParity] at hmem
      rw [List.mem_append, List.mem_map, List.mem_map] at hmem
      rcases hmem with ⟨ε', hε', rfl⟩ | ⟨ε', hε', rfl⟩
      · rw [signParity_snoc, mem_signVecsWithParity n p ε' hε', Bool.xor_false]
      · rw [signParity_snoc, mem_signVecsWithParity n (!p) ε' hε']
        cases p <;> rfl

private theorem signCharAux_eq_fold :
    ∀ (k n : Nat) (hk : k ≤ n) (A ε : Fin n → Bool),
      signCharAux k n hk A ε =
      foldFinAux (1 : Int) (· * ·) k n hk
        (fun i => if A i then (if ε i then -1 else 1) else 1)
  | 0, _, _, _, _ => rfl
  | k + 1, n, hk, A, ε => by
      dsimp only [signCharAux, foldFinAux]
      rw [signCharAux_eq_fold k n (Nat.le_of_succ_le hk) A ε]

private theorem signChar_congr {n : Nat} {A₁ A₂ ε₁ ε₂ : Fin n → Bool}
    (hA : ∀ i, A₁ i = A₂ i) (hε : ∀ i, ε₁ i = ε₂ i) :
    signChar A₁ ε₁ = signChar A₂ ε₂ := by
  dsimp only [signChar]
  rw [signCharAux_eq_fold, signCharAux_eq_fold]
  apply foldFinAux_congr
  intro i _
  rw [hA i, hε i]

private theorem signChar_perm {n : Nat} (A ε : Fin n → Bool) (σ : Perm n) :
    signChar A (fun i => ε (σ.invFun i)) = signChar (fun i => A (σ.toFun i)) ε := by
  dsimp only [signChar]
  rw [signCharAux_eq_fold, signCharAux_eq_fold]
  have h := foldFin_perm (1 : Int) (· * ·) Int.mul_assoc Int.mul_comm n σ
    (fun i => if A i then (if ε (σ.invFun i) then -1 else 1) else 1)
  dsimp only [foldFin] at h
  rw [← h]
  apply foldFinAux_congr
  intro i _
  rw [σ.left_inv]

private theorem signCharAux_xor :
    ∀ (k n : Nat) (hk : k ≤ n) (A ε₁ ε₂ : Fin n → Bool),
      signCharAux k n hk A (signXor ε₁ ε₂) =
      signCharAux k n hk A ε₁ * signCharAux k n hk A ε₂
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, hk, A, ε₁, ε₂ => by
      dsimp only [signCharAux, signXor]
      rw [signCharAux_xor k n (Nat.le_of_succ_le hk) A ε₁ ε₂]
      rcases Bool.eq_false_or_eq_true (A ⟨k, hk⟩) with hA | hA <;>
      rcases Bool.eq_false_or_eq_true (ε₁ ⟨k, hk⟩) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (ε₂ ⟨k, hk⟩) with h2 | h2 <;>
        simp [hA, h1, h2, Int.neg_mul, Int.mul_neg]

private theorem signChar_xor {n : Nat} (A ε₁ ε₂ : Fin n → Bool) :
    signChar A (signXor ε₁ ε₂) = signChar A ε₁ * signChar A ε₂ :=
  signCharAux_xor n n (Nat.le_refl n) A ε₁ ε₂

private theorem signCharAux_sq :
    ∀ (k n : Nat) (hk : k ≤ n) (A ε : Fin n → Bool),
      signCharAux k n hk A ε * signCharAux k n hk A ε = 1
  | 0, _, _, _, _ => rfl
  | k + 1, n, hk, A, ε => by
      dsimp only [signCharAux]
      have ih := signCharAux_sq k n (Nat.le_of_succ_le hk) A ε
      rcases Bool.eq_false_or_eq_true (A ⟨k, hk⟩) with hA | hA <;>
      rcases Bool.eq_false_or_eq_true (ε ⟨k, hk⟩) with hε | hε <;>
        simp [hA, hε, Int.neg_mul_neg, ih]

private theorem signChar_sq {n : Nat} (A ε : Fin n → Bool) :
    signChar A ε * signChar A ε = 1 :=
  signCharAux_sq n n (Nat.le_refl n) A ε

private theorem signCharAux_compl :
    ∀ (k n : Nat) (hk : k ≤ n) (A ε : Fin n → Bool),
      signCharAux k n hk (fun i => !(A i)) ε =
      (if signParityAux k n hk ε then -1 else 1) * signCharAux k n hk A ε
  | 0, _, _, _, _ => rfl
  | k + 1, n, hk, A, ε => by
      dsimp only [signCharAux, signParityAux]
      rw [signCharAux_compl k n (Nat.le_of_succ_le hk) A ε]
      rcases Bool.eq_false_or_eq_true (signParityAux k n (Nat.le_of_succ_le hk) ε) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (A ⟨k, hk⟩) with hA | hA <;>
      rcases Bool.eq_false_or_eq_true (ε ⟨k, hk⟩) with hε | hε <;>
        simp [hp, hA, hε, Int.mul_comm]

private theorem signChar_compl {n : Nat} (A ε : Fin n → Bool) (he : signParity ε = false) :
    signChar (fun i => !(A i)) ε = signChar A ε := by
  dsimp only [signChar]
  rw [signCharAux_compl n n (Nat.le_refl n) A ε]
  dsimp only [signParity] at he
  rw [he]
  exact Int.one_mul _

private theorem signParityAux_flipTwo {n : Nat} (i₀ j₀ : Fin n) (hne : i₀ ≠ j₀) :
    ∀ (k : Nat) (hk : k ≤ n),
      signParityAux k n hk (fun i => decide (i = i₀ ∨ i = j₀)) =
      xor (decide (i₀.val < k)) (decide (j₀.val < k))
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [signParityAux]
      rw [signParityAux_flipTwo i₀ j₀ hne k (Nat.le_of_succ_le hk)]
      rcases Decidable.em (i₀.val = k) with h1 | h1
      · have hi₀ : (⟨k, hk⟩ : Fin n) = i₀ := Fin.ext h1.symm
        have hj₀_ne : j₀.val ≠ k := fun h2 => hne (Fin.ext (h1.trans h2.symm))
        have hlt1 : ¬ i₀.val < k := by omega
        have hlt1' : i₀.val < k + 1 := by omega
        have hlt2_iff : j₀.val < k + 1 ↔ j₀.val < k := by omega
        rcases Decidable.em (j₀.val < k) with hj | hj
        · have hj' : j₀.val < k + 1 := hlt2_iff.mpr hj
          simp [hi₀, hlt1, hlt1', hj, hj']
        · have hj' : ¬ j₀.val < k + 1 := fun h => hj (hlt2_iff.mp h)
          simp [hi₀, hlt1, hlt1', hj, hj']
      · rcases Decidable.em (j₀.val = k) with h2 | h2
        · have hj₀ : (⟨k, hk⟩ : Fin n) = j₀ := Fin.ext h2.symm
          have hlt2 : ¬ j₀.val < k := by omega
          have hlt2' : j₀.val < k + 1 := by omega
          have hlt1_iff : i₀.val < k + 1 ↔ i₀.val < k := by omega
          rcases Decidable.em (i₀.val < k) with hi | hi
          · have hi' : i₀.val < k + 1 := hlt1_iff.mpr hi
            simp [hj₀, hlt2, hlt2', hi, hi']
          · have hi' : ¬ i₀.val < k + 1 := fun h => hi (hlt1_iff.mp h)
            simp [hj₀, hlt2, hlt2', hi, hi']
        · have hne1 : (⟨k, hk⟩ : Fin n) ≠ i₀ := fun h => h1 (congrArg Fin.val h).symm
          have hne2 : (⟨k, hk⟩ : Fin n) ≠ j₀ := fun h => h2 (congrArg Fin.val h).symm
          have h1_iff : i₀.val < k + 1 ↔ i₀.val < k := by omega
          have h2_iff : j₀.val < k + 1 ↔ j₀.val < k := by omega
          simp [hne1, hne2, h1_iff, h2_iff]

private theorem signCharAux_prod_flipTwo {n : Nat} (A B : Fin n → Bool) (i₀ j₀ : Fin n)
    (hdiff : A i₀ ≠ B i₀) (hsame : A j₀ = B j₀) :
    ∀ (k : Nat) (hk : k ≤ n),
      signCharAux k n hk A (fun i => decide (i = i₀ ∨ i = j₀)) *
      signCharAux k n hk B (fun i => decide (i = i₀ ∨ i = j₀)) =
      if i₀.val < k then -1 else 1
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [signCharAux]
      have ih := signCharAux_prod_flipTwo A B i₀ j₀ hdiff hsame k (Nat.le_of_succ_le hk)
      have hrearr : ∀ (a b c d : Int), (a * b) * (c * d) = (a * c) * (b * d) := by
        intro a b c d
        simp [Int.mul_comm, Int.mul_left_comm]
      rw [hrearr, ih]
      rcases Decidable.em (i₀.val = k) with h1 | h1
      · have hi₀ : (⟨k, hk⟩ : Fin n) = i₀ := Fin.ext h1.symm
        have hlt : ¬ i₀.val < k := by omega
        have hlt' : i₀.val < k + 1 := by omega
        rw [if_neg hlt, if_pos hlt', hi₀]
        cases hA : A i₀ <;> cases hB : B i₀
        · exact False.elim (hdiff (hA.trans hB.symm))
        · simp
        · simp
        · exact False.elim (hdiff (hA.trans hB.symm))
      · have hne1 : (⟨k, hk⟩ : Fin n) ≠ i₀ := fun h => h1 (congrArg Fin.val h).symm
        have hlt_iff : i₀.val < k + 1 ↔ i₀.val < k := by omega
        rcases Decidable.em (j₀.val = k) with h2 | h2
        · have hj₀ : (⟨k, hk⟩ : Fin n) = j₀ := Fin.ext h2.symm
          rw [hj₀, hsame]
          rcases Decidable.em (i₀.val < k) with hi | hi
          · have hi' : i₀.val < k + 1 := hlt_iff.mpr hi
            cases B j₀ <;> simp [hi, hi']
          · have hi' : ¬ i₀.val < k + 1 := fun h => hi (hlt_iff.mp h)
            cases B j₀ <;> simp [hi, hi']
        · have hne2 : (⟨k, hk⟩ : Fin n) ≠ j₀ := fun h => h2 (congrArg Fin.val h).symm
          rcases Decidable.em (i₀.val < k) with hi | hi
          · have hi' : i₀.val < k + 1 := hlt_iff.mpr hi
            simp [hne1, hne2, hi, hi']
          · have hi' : ¬ i₀.val < k + 1 := fun h => hi (hlt_iff.mp h)
            simp [hne1, hne2, hi, hi']

-- ============================================================================
-- 4. Sums over signVecsWithParity (Dirac Delta & XOR Reindexing)
-- ============================================================================

private def listSum {α : Type} (L : List α) (f : α → Int) : Int :=
  L.foldr (fun x acc => f x + acc) 0

private theorem listSum_append {α : Type} (L₁ L₂ : List α) (f : α → Int) :
    listSum (L₁ ++ L₂) f = listSum L₁ f + listSum L₂ f := by
  induction L₁ with
  | nil => dsimp only [listSum]; simp
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.cons_append, List.foldr_cons]
      rw [ih]; omega

private theorem listSum_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    listSum (L.map g) f = listSum L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.map_cons, List.foldr_cons]
      rw [ih]

private theorem listSum_congr {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x, f x = g x) : listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons]
      rw [h x, ih]

private theorem listSum_congr_mem {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x, x ∈ L → f x = g x) : listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons]
      rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSum_const {α : Type} (L : List α) (c : Int) :
    listSum L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => dsimp only [listSum]; simp
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons, List.length_cons]
      rw [ih]
      have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]; omega

private theorem listSum_neg {α : Type} (L : List α) (f : α → Int) :
    listSum L (fun x => - f x) = - listSum L f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons]
      rw [ih]; omega

private theorem foldr_add_right_eq_listSum {α : Type} (L : List α) (f : α → Int) :
    L.foldr (fun x acc => acc + f x) 0 = listSum L f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons]
      rw [ih]; omega

private theorem foldr_ite_eq_listSum {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    L.foldr (fun x acc => if p x then f x + acc else acc) 0 =
    listSum L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons]
      rw [ih]
      cases p x <;> simp

private theorem signSnoc_eq_iff {n : Nat} (b : Bool) (ε : Fin n → Bool) (η : Fin (n + 1) → Bool) :
    finEqAux (fun x y => x == y) (n + 1) (n + 1) (Nat.le_refl (n + 1)) (signSnoc b ε) η =
    (finEqAux (fun x y => x == y) n n (Nat.le_refl n) ε
      (fun i => η ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && (b == η ⟨n, Nat.lt_succ_self n⟩)) := by
  cases h : finEqAux (fun x y => x == y) (n + 1) (n + 1) (Nat.le_refl (n + 1)) (signSnoc b ε) η
  · cases h' : finEqAux (fun x y => x == y) n n (Nat.le_refl n) ε
      (fun i => η ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && (b == η ⟨n, Nat.lt_succ_self n⟩)
    · rfl
    · rw [Bool.and_eq_true, finEqBool_true_iff, beq_iff_eq] at h'
      have hall : ∀ i : Fin (n + 1), signSnoc b ε i = η i := by
        intro i
        dsimp only [signSnoc]
        rcases Decidable.em (i.val < n) with hlt | hlt
        · rw [dif_pos hlt]; exact h'.1 ⟨i.val, hlt⟩
        · rw [dif_neg hlt]
          have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
          rw [hi]; exact h'.2
      rw [(finEqBool_true_iff _ _).mpr hall] at h
      exact Bool.noConfusion h
  · rw [finEqBool_true_iff] at h
    symm
    rw [Bool.and_eq_true, finEqBool_true_iff, beq_iff_eq]
    constructor
    · intro i
      have hi := h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      dsimp only [signSnoc] at hi
      rw [dif_pos i.isLt] at hi
      exact hi
    · have hl := h ⟨n, Nat.lt_succ_self n⟩
      dsimp only [signSnoc] at hl
      rw [dif_neg (Nat.lt_irrefl n)] at hl
      exact hl

private theorem sum_signVecsWithParity_delta :
    ∀ (n : Nat) (p : Bool) (η : Fin n → Bool) (F : (Fin n → Bool) → Int),
      (∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂) →
      listSum (signVecsWithParity n p)
        (fun ε => if finEqAux (fun x y => x == y) n n (Nat.le_refl n) ε η then F ε else 0) =
      if signParity η == p then F η else 0
  | 0, false, η, F, hF => by
      dsimp only [signVecsWithParity, listSum, finEqAux, signParity, signParityAux]
      simp only [List.foldr_cons, List.foldr_nil, beq_self_eq_true, ↓reduceIte, Int.add_zero]
      exact hF (fun i => Fin.elim0 i) η (fun i => Fin.elim0 i)
  | 0, true, η, F, _ => by
      dsimp only [signVecsWithParity, listSum, signParity, signParityAux]
      rfl
  | n + 1, p, η, F, hF => by
      dsimp only [signVecsWithParity]
      rw [listSum_append, listSum_map, listSum_map]
      let ηInit : Fin n → Bool := fun i => η ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let ηLast : Bool := η ⟨n, Nat.lt_succ_self n⟩
      have hη_eq : ∀ i : Fin (n + 1), signSnoc ηLast ηInit i = η i := by
        intro i
        dsimp only [signSnoc, ηInit, ηLast]
        rcases Decidable.em (i.val < n) with hlt | hlt
        · rw [dif_pos hlt]
        · rw [dif_neg hlt]
          have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
          rw [hi]
      have hpar : signParity η = xor (signParity ηInit) ηLast := by
        have h1 : signParity η = signParity (signSnoc ηLast ηInit) := by
          dsimp only [signParity]
          rw [signParityAux_eq_fold, signParityAux_eq_fold]
          exact foldFinAux_congr false xor (n + 1) (n + 1) (Nat.le_refl _) _ _
            (fun i _ => (hη_eq i).symm)
        rw [h1, signParity_snoc]
      have hF_snoc : ∀ (b : Bool) (ε₁ ε₂ : Fin n → Bool),
          (∀ i, ε₁ i = ε₂ i) → F (signSnoc b ε₁) = F (signSnoc b ε₂) := by
        intro b ε₁ ε₂ h
        apply hF
        intro i
        dsimp only [signSnoc]
        rcases Decidable.em (i.val < n) with hlt | hlt
        · rw [dif_pos hlt, dif_pos hlt, h]
        · rw [dif_neg hlt, dif_neg hlt]
      have hfalse :
          listSum (signVecsWithParity n p)
            (fun ε => if finEqAux (fun x y => x == y) (n + 1) (n + 1) (Nat.le_refl _)
                        (signSnoc false ε) η then F (signSnoc false ε) else 0) =
          if false == ηLast then (if signParity ηInit == p then F (signSnoc false ηInit) else 0)
          else 0 := by
        rw [listSum_congr _ _ _ (fun ε => by rw [signSnoc_eq_iff])]
        cases hlast : (false == ηLast)
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [listSum_const]; simp
        · simp only [Bool.and_true, ↓reduceIte]
          exact sum_signVecsWithParity_delta n p ηInit (fun ε => F (signSnoc false ε))
            (hF_snoc false)
      have htrue :
          listSum (signVecsWithParity n (!p))
            (fun ε => if finEqAux (fun x y => x == y) (n + 1) (n + 1) (Nat.le_refl _)
                        (signSnoc true ε) η then F (signSnoc true ε) else 0) =
          if true == ηLast then (if signParity ηInit == !p then F (signSnoc true ηInit) else 0)
          else 0 := by
        rw [listSum_congr _ _ _ (fun ε => by rw [signSnoc_eq_iff])]
        cases hlast : (true == ηLast)
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [listSum_const]; simp
        · simp only [Bool.and_true, ↓reduceIte]
          exact sum_signVecsWithParity_delta n (!p) ηInit (fun ε => F (signSnoc true ε))
            (hF_snoc true)
      rw [hfalse, htrue, hpar]
      have hFη : F (signSnoc ηLast ηInit) = F η := hF _ _ hη_eq
      cases hL : ηLast <;> cases hp : p <;> cases hI : signParity ηInit <;>
        simp [hL] at hFη ⊢ <;> omega

private theorem sum_signVecsWithParity_xor :
    ∀ (n : Nat) (p : Bool) (τ : Fin n → Bool) (F : (Fin n → Bool) → Int),
      (∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂) →
      listSum (signVecsWithParity n p) (fun ε => F (signXor ε τ)) =
      listSum (signVecsWithParity n (xor p (signParity τ))) F
  | 0, false, τ, F, hF => by
      dsimp only [signParity, signParityAux]
      rw [Bool.xor_false]
      dsimp only [signVecsWithParity, listSum]
      simp only [List.foldr_cons, List.foldr_nil, Int.add_zero]
      exact hF _ _ (fun i => Fin.elim0 i)
  | 0, true, τ, F, _ => by
      dsimp only [signVecsWithParity, signParity, signParityAux, listSum]
      rfl
  | n + 1, p, τ, F, hF => by
      dsimp only [signVecsWithParity]
      rw [listSum_append, listSum_map, listSum_map]
      let τInit : Fin n → Bool := fun i => τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let τLast : Bool := τ ⟨n, Nat.lt_succ_self n⟩
      have hτ_eq : ∀ i : Fin (n + 1), signSnoc τLast τInit i = τ i := by
        intro i
        dsimp only [signSnoc, τInit, τLast]
        rcases Decidable.em (i.val < n) with hlt | hlt
        · rw [dif_pos hlt]
        · rw [dif_neg hlt]
          have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
          rw [hi]
      have hpar : signParity τ = xor (signParity τInit) τLast := by
        have h1 : signParity τ = signParity (signSnoc τLast τInit) := by
          dsimp only [signParity]
          rw [signParityAux_eq_fold, signParityAux_eq_fold]
          exact foldFinAux_congr false xor (n + 1) (n + 1) (Nat.le_refl _) _ _
            (fun i _ => (hτ_eq i).symm)
        rw [h1, signParity_snoc]
      have hxor_snoc : ∀ (b : Bool) (ε : Fin n → Bool) (i : Fin (n + 1)),
          signXor (signSnoc b ε) τ i = signSnoc (xor b τLast) (signXor ε τInit) i := by
        intro b ε i
        dsimp only [signXor, signSnoc, τInit, τLast]
        rcases Decidable.em (i.val < n) with hlt | hlt
        · rw [dif_pos hlt, dif_pos hlt]
        · rw [dif_neg hlt, dif_neg hlt]
          have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
          rw [hi]
      have hF_snoc : ∀ (b : Bool) (ε₁ ε₂ : Fin n → Bool),
          (∀ i, ε₁ i = ε₂ i) → F (signSnoc b ε₁) = F (signSnoc b ε₂) := by
        intro b ε₁ ε₂ h
        apply hF
        intro i
        dsimp only [signSnoc]
        rcases Decidable.em (i.val < n) with hlt | hlt
        · rw [dif_pos hlt, dif_pos hlt, h]
        · rw [dif_neg hlt, dif_neg hlt]
      rw [listSum_congr _ _ _ (fun ε => hF _ _ (hxor_snoc false ε)),
          listSum_congr _ _ _ (fun ε => hF _ _ (hxor_snoc true ε))]
      rw [sum_signVecsWithParity_xor n p τInit (fun ε => F (signSnoc (xor false τLast) ε))
            (hF_snoc _),
          sum_signVecsWithParity_xor n (!p) τInit (fun ε => F (signSnoc (xor true τLast) ε))
            (hF_snoc _)]
      rw [hpar]
      rw [listSum_append, listSum_map, listSum_map]
      cases τLast <;> cases p <;> cases signParity τInit <;> simp <;> omega

-- ============================================================================
-- 5. Evaluation Helpers & The Five Main Theorems
-- ============================================================================

private theorem evenSignCoeff_eval {n : Nat} (A : Fin n → Bool) (g : WDn n) :
    evenSignCoeff A g =
    if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
    then signChar A g.sign
    else 0 := by
  dsimp only [evenSignCoeff]
  rw [foldr_ite_eq_listSum]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [listSum_const]; simp
  · simp only [Bool.true_and, ↓reduceIte]
    rw [sum_signVecsWithParity_delta n false g.sign (signChar A)
          (fun _ _ h => signChar_congr (fun _ => rfl) h)]
    rw [g.even]; rfl

private theorem mulEvenSignEvenSign_eval {n : Nat} (A B : Fin n → Bool) (g : WDn n) :
    mulEvenSignEvenSign A B g =
    if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
    then listSum (signVecsWithParity n false)
           (fun ε₁ => signChar A ε₁ * signChar B (signXor ε₁ g.sign))
    else 0 := by
  dsimp only [mulEvenSignEvenSign]
  rw [foldr_add_right_eq_listSum]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hzero : ∀ ε₁ : Fin n → Bool,
        (signVecsWithParity n false).foldr (fun _ (acc₂ : Int) => acc₂) (0 : Int) = (0 : Int) := by
      intro _
      induction (signVecsWithParity n false) with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [listSum_congr _ _ _ hzero, listSum_const]; simp
  · simp only [Bool.true_and, ↓reduceIte]
    apply listSum_congr_mem
    intro ε₁ hε₁
    rw [foldr_ite_eq_listSum]
    have hrewrite : ∀ ε₂ : Fin n → Bool,
        (if finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign
         then signChar A ε₁ * signChar B ε₂ else 0) =
        (if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε₂ (signXor ε₁ g.sign)
         then signChar A ε₁ * signChar B ε₂ else 0) := by
      intro ε₂
      have heq :
          finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign =
          finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε₂ (signXor ε₁ g.sign) := by
        cases h₁ : finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign
        · cases h₂ : finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε₂ (signXor ε₁ g.sign)
          · rfl
          · rw [finEqBool_true_iff] at h₂
            have h1' : ∀ i, signXor ε₁ ε₂ i = g.sign i := by
              intro i; dsimp only [signXor]; rw [h₂ i]
              dsimp only [signXor]; cases ε₁ i <;> cases g.sign i <;> rfl
            rw [(finEqBool_true_iff _ _).mpr h1'] at h₁; exact Bool.noConfusion h₁
        · rw [finEqBool_true_iff] at h₁
          symm; rw [finEqBool_true_iff]
          intro i; have hi := h₁ i; dsimp only [signXor] at hi ⊢
          rw [← hi]; cases ε₁ i <;> cases ε₂ i <;> rfl
      rw [heq]
    rw [listSum_congr _ _ _ hrewrite]
    rw [sum_signVecsWithParity_delta n false (signXor ε₁ g.sign)
          (fun ε₂ => signChar A ε₁ * signChar B ε₂)
          (fun _ _ h => by rw [signChar_congr (fun _ => rfl) h])]
    have hpar : signParity (signXor ε₁ g.sign) = false := by
      rw [signParity_xor, mem_signVecsWithParity n false ε₁ hε₁, g.even]; rfl
    rw [hpar]; rfl

private theorem quasi_idemp (n : Nat) (A : Fin n → Bool) (g : WDn n) :
    mulEvenSignEvenSign A A g =
      ((signVecsWithParity n false).length : Int) * evenSignCoeff A g := by
  rw [mulEvenSignEvenSign_eval, evenSignCoeff_eval]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · simp
  · simp only [↓reduceIte]
    have hterm : ∀ ε₁ : Fin n → Bool,
        signChar A ε₁ * signChar A (signXor ε₁ g.sign) = signChar A g.sign := by
      intro ε₁
      rw [signChar_xor, ← Int.mul_assoc, signChar_sq, Int.one_mul]
    rw [listSum_congr _ _ _ hterm, listSum_const]

private theorem compl_eq (n : Nat) (A : Fin n → Bool) (g : WDn n) :
    evenSignCoeff (fun i => !(A i)) g = evenSignCoeff A g := by
  rw [evenSignCoeff_eval, evenSignCoeff_eval]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · rfl
  · simp only [↓reduceIte]
    exact signChar_compl A g.sign g.even

private theorem orthog (n : Nat) (A B : Fin n → Bool) (i₀ j₀ : Fin n)
    (hdiff : A i₀ ≠ B i₀) (hsame : A j₀ = B j₀) (g : WDn n) :
    mulEvenSignEvenSign A B g = 0 := by
  rw [mulEvenSignEvenSign_eval]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · rfl
  · simp only [↓reduceIte]
    have hne : i₀ ≠ j₀ := fun h => by subst h; exact hdiff hsame
    let τ : Fin n → Bool := fun i => decide (i = i₀ ∨ i = j₀)
    have hτ_par : signParity τ = false := by
      dsimp only [signParity, τ]
      rw [signParityAux_flipTwo i₀ j₀ hne n (Nat.le_refl n)]
      simp [i₀.isLt, j₀.isLt]
    have hτ_prod : signChar A τ * signChar B τ = -1 := by
      dsimp only [signChar, τ]
      rw [signCharAux_prod_flipTwo A B i₀ j₀ hdiff hsame n (Nat.le_refl n)]
      rw [if_pos i₀.isLt]
    let F : (Fin n → Bool) → Int := fun ε₁ => signChar A ε₁ * signChar B (signXor ε₁ g.sign)
    have hF_congr : ∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂ := by
      intro ε₁ ε₂ h
      dsimp only [F]
      have h1 : signChar A ε₁ = signChar A ε₂ := signChar_congr (fun _ => rfl) h
      have h2 : signChar B (signXor ε₁ g.sign) = signChar B (signXor ε₂ g.sign) :=
        signChar_congr (fun _ => rfl) (fun i => by dsimp only [signXor]; rw [h i])
      rw [h1, h2]
    have hreindex := sum_signVecsWithParity_xor n false τ F hF_congr
    rw [hτ_par, Bool.xor_false] at hreindex
    have hneg : ∀ ε₁ : Fin n → Bool, F (signXor ε₁ τ) = - F ε₁ := by
      intro ε₁
      dsimp only [F]
      have hxor_assoc : ∀ i, signXor (signXor ε₁ τ) g.sign i = signXor (signXor ε₁ g.sign) τ i := by
        intro i; dsimp only [signXor]
        cases ε₁ i <;> cases τ i <;> cases g.sign i <;> rfl
      rw [signChar_congr (fun _ => rfl) hxor_assoc, signChar_xor, signChar_xor]
      calc
        signChar A ε₁ * signChar A τ * (signChar B (signXor ε₁ g.sign) * signChar B τ)
            = (signChar A τ * signChar B τ) * (signChar A ε₁ * signChar B (signXor ε₁ g.sign)) := by
                simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = (-1) * (signChar A ε₁ * signChar B (signXor ε₁ g.sign)) := by rw [hτ_prod]
        _ = - (signChar A ε₁ * signChar B (signXor ε₁ g.sign)) := by omega
    rw [listSum_congr _ _ _ hneg, listSum_neg] at hreindex
    dsimp only [F] at hreindex ⊢
    omega

private theorem mulRight_permElem_eval {n : Nat} (σ : Perm n) (A : Fin n → Bool) (g : WDn n) :
    mulRightEvenSign (permElem σ) A g =
    if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
    then signChar A g.sign
    else 0 := by
  dsimp only [mulRightEvenSign, permElem, wdnOfPerm]
  simp only [List.foldr_cons, List.foldr_nil, Int.zero_add, Int.one_mul]
  rw [foldr_ite_eq_listSum]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [listSum_const]; simp
  · simp only [Bool.true_and, ↓reduceIte]
    have hxor0 : ∀ ε : Fin n → Bool,
        finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun _ => false) ε) g.sign =
        finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε g.sign := by
      intro ε
      exact finEqBool_congr_left (fun i => by dsimp only [signXor]; exact Bool.false_xor (ε i))
    rw [listSum_congr _ _ _ (fun ε => by rw [hxor0 ε])]
    rw [sum_signVecsWithParity_delta n false g.sign (signChar A)
          (fun _ _ h => signChar_congr (fun _ => rfl) h)]
    rw [g.even]; rfl

private theorem wdnOfPerm_perm {n : Nat} (σ : Perm n) : (wdnOfPerm σ).perm = σ := rfl
private theorem wdnOfPerm_sign {n : Nat} (σ : Perm n) : (wdnOfPerm σ).sign = fun _ => false := rfl

private theorem mulLeft_permElem_eval {n : Nat} (A : Fin n → Bool) (σ : Perm n) (g : WDn n) :
    mulLeftEvenSign A (permElem σ) g =
    if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
    then signChar A (fun i => g.sign (σ.invFun i))
    else 0 := by
  dsimp only [mulLeftEvenSign, permElem]
  rw [foldr_add_right_eq_listSum]
  simp only [List.foldr_cons, List.foldr_nil, wdnOfPerm_perm, wdnOfPerm_sign]
  have hcases :
      finEqAux (fun (a b : Fin n) => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun = false ∨
      finEqAux (fun (a b : Fin n) => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun = true := by
    cases finEqAux (fun (a b : Fin n) => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with hp | hp
  · simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [listSum_const]; simp
  · simp only [hp, Bool.true_and, Int.mul_one, Int.add_zero, ↓reduceIte]
    have hrewrite : ∀ ε : Fin n → Bool,
        (if finEqAux (fun a b => a == b) n n (Nat.le_refl n)
              (signXor (fun i => ε (σ.toFun i)) (fun _ => false)) g.sign
         then signChar A ε else 0) =
        (if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε (fun i => g.sign (σ.invFun i))
         then signChar A ε else 0) := by
      intro ε
      have heq :
          finEqAux (fun a b => a == b) n n (Nat.le_refl n)
            (signXor (fun i => ε (σ.toFun i)) (fun _ => false)) g.sign =
          finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε (fun i => g.sign (σ.invFun i)) := by
        cases h₁ : finEqAux (fun a b => a == b) n n (Nat.le_refl n)
            (signXor (fun i => ε (σ.toFun i)) (fun _ => false)) g.sign
        · cases h₂ : finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε
            (fun i => g.sign (σ.invFun i))
          · rfl
          · rw [finEqBool_true_iff] at h₂
            have h1' : ∀ i, signXor (fun j => ε (σ.toFun j)) (fun _ => false) i = g.sign i := by
              intro i; dsimp only [signXor]; rw [Bool.xor_false, h₂ (σ.toFun i), σ.left_inv]
            rw [(finEqBool_true_iff _ _).mpr h1'] at h₁; exact Bool.noConfusion h₁
        · rw [finEqBool_true_iff] at h₁
          symm; rw [finEqBool_true_iff]
          intro i
          have hi := h₁ (σ.invFun i)
          dsimp only [signXor] at hi
          rw [Bool.xor_false, σ.right_inv] at hi
          exact hi
      rw [heq]
    rw [listSum_congr _ _ _ hrewrite]
    rw [sum_signVecsWithParity_delta n false (fun i => g.sign (σ.invFun i)) (signChar A)
          (fun _ _ h => signChar_congr (fun _ => rfl) h)]
    have hpar : signParity (fun i => g.sign (σ.invFun i)) = false := by
      let σInv : Perm n :=
        { toFun := σ.invFun, invFun := σ.toFun, left_inv := σ.right_inv, right_inv := σ.left_inv }
      have h1 := signParity_perm σInv g.sign
      dsimp only [σInv] at h1
      rw [h1, g.even]
    rw [hpar]; rfl

private theorem comm_perm (n : Nat) (A : Fin n → Bool) (σ : Perm n)
    (hA : (∀ i : Fin n, A (σ.toFun i) = A i) ∨ (∀ i : Fin n, A (σ.toFun i) = !(A i)))
    (g : WDn n) :
    mulRightEvenSign (permElem σ) A g = mulLeftEvenSign A (permElem σ) g := by
  rw [mulRight_permElem_eval, mulLeft_permElem_eval]
  cases hp : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
  · rfl
  · simp only [↓reduceIte]
    rw [signChar_perm]
    rcases hA with hpres | hswap
    · exact signChar_congr (fun i => (hpres i).symm) (fun _ => rfl)
    · rw [signChar_congr hswap (fun _ => rfl), signChar_compl A g.sign g.even]

private theorem mulRight_append {n : Nat} (L₁ L₂ : AlgElem n) (A : Fin n → Bool) (g : WDn n) :
    mulRightEvenSign (L₁ ++ L₂) A g = mulRightEvenSign L₁ A g + mulRightEvenSign L₂ A g := by
  dsimp only [mulRightEvenSign]
  rw [foldr_add_right_eq_listSum, foldr_add_right_eq_listSum, foldr_add_right_eq_listSum,
      listSum_append]

private theorem mulLeft_append {n : Nat} (A : Fin n → Bool) (L₁ L₂ : AlgElem n) (g : WDn n) :
    mulLeftEvenSign A (L₁ ++ L₂) g = mulLeftEvenSign A L₁ g + mulLeftEvenSign A L₂ g := by
  dsimp only [mulLeftEvenSign]
  rw [foldr_add_right_eq_listSum, foldr_add_right_eq_listSum, foldr_add_right_eq_listSum]
  have hinner : ∀ ε : Fin n → Bool,
      (L₁ ++ L₂).foldr
        (fun p acc₂ =>
          if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
             finEqAux (fun a b => a == b) n n (Nat.le_refl n)
               (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
          then signChar A ε * p.1 + acc₂ else acc₂) 0 =
      L₁.foldr
        (fun p acc₂ =>
          if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
             finEqAux (fun a b => a == b) n n (Nat.le_refl n)
               (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
          then signChar A ε * p.1 + acc₂ else acc₂) 0 +
      L₂.foldr
        (fun p acc₂ =>
          if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
             finEqAux (fun a b => a == b) n n (Nat.le_refl n)
               (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
          then signChar A ε * p.1 + acc₂ else acc₂) 0 := by
    intro ε
    rw [foldr_ite_eq_listSum, foldr_ite_eq_listSum, foldr_ite_eq_listSum, listSum_append]
  rw [listSum_congr _ _ _ hinner]
  induction (signVecsWithParity n false) with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [listSum] at ih ⊢
      simp only [List.foldr_cons]
      omega

private theorem mulRight_scale_neg1 {n : Nat} (σ : Perm n) (A : Fin n → Bool) (g : WDn n) :
    mulRightEvenSign (algScale (-1) (permElem σ)) A g = - mulRightEvenSign (permElem σ) A g := by
  dsimp only [mulRightEvenSign, algScale, permElem]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.zero_add]
  rw [foldr_ite_eq_listSum, foldr_ite_eq_listSum, ← listSum_neg]
  apply listSum_congr
  intro ε
  cases (finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (wdnOfPerm σ).perm.toFun g.perm.toFun &&
         finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (wdnOfPerm σ).sign ε) g.sign) <;>
    simp

private theorem mulLeft_scale_neg1 {n : Nat} (A : Fin n → Bool) (σ : Perm n) (g : WDn n) :
    mulLeftEvenSign A (algScale (-1) (permElem σ)) g = - mulLeftEvenSign A (permElem σ) g := by
  dsimp only [mulLeftEvenSign, algScale, permElem]
  rw [foldr_add_right_eq_listSum, foldr_add_right_eq_listSum, ← listSum_neg]
  apply listSum_congr
  intro ε
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  cases (finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (wdnOfPerm σ).perm.toFun g.perm.toFun &&
         finEqAux (fun a b => a == b) n n (Nat.le_refl n)
           (signXor (fun i => ε ((wdnOfPerm σ).perm.toFun i)) (wdnOfPerm σ).sign) g.sign) <;>
    simp

private theorem split_idemp (n : Nat) (A : Fin n → Bool) (w₀ : Perm n)
    (hinv : ∀ i : Fin n, w₀.toFun (w₀.toFun i) = i)
    (hswap : ∀ i : Fin n, A (w₀.toFun i) = !(A i)) :
    let pPlus : AlgElem n := algAdd (permElem (permId n)) (permElem w₀)
    let pMinus : AlgElem n := algAdd (permElem (permId n)) (algScale (-1) (permElem w₀))
    (∀ g : WDn n, mulRightEvenSign pPlus A g = mulLeftEvenSign A pPlus g) ∧
    (∀ g : WDn n, mulRightEvenSign pMinus A g = mulLeftEvenSign A pMinus g) ∧
    (∀ g : WDn n, mulRightEvenSign pPlus A g + mulRightEvenSign pMinus A g = 2 * evenSignCoeff A g) ∧
    (∀ g : WDn n, algMulCoeff pPlus pMinus g = 0) := by
  have hid : ∀ g : WDn n, mulRightEvenSign (permElem (permId n)) A g =
      mulLeftEvenSign A (permElem (permId n)) g :=
    comm_perm n A (permId n) (Or.inl (fun _ => rfl))
  have hw : ∀ g : WDn n, mulRightEvenSign (permElem w₀) A g =
      mulLeftEvenSign A (permElem w₀) g :=
    comm_perm n A w₀ (Or.inr hswap)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    dsimp only [algAdd]
    rw [mulRight_append, mulLeft_append, hid g, hw g]
  · intro g
    dsimp only [algAdd]
    rw [mulRight_append, mulLeft_append, mulRight_scale_neg1, mulLeft_scale_neg1, hid g, hw g]
  · intro g
    dsimp only [algAdd]
    rw [mulRight_append, mulRight_append, mulRight_scale_neg1]
    have h1 : mulRightEvenSign (permElem (permId n)) A g = evenSignCoeff A g := by
      rw [mulRight_permElem_eval, evenSignCoeff_eval]; rfl
    rw [h1]; omega
  · intro g
    dsimp only [algMulCoeff, algAdd, algScale, permElem, wdnOfPerm, permId]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               List.foldr_cons, List.foldr_nil]
    have hsq : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n)
        (fun i => w₀.toFun (w₀.toFun i)) g.perm.toFun =
        finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun :=
      finEqFin_congr_left hinv
    rw [hsq]
    cases (finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun) <;>
    cases (finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) w₀.toFun g.perm.toFun) <;>
    cases (finEqAux (fun a b => a == b) n n (Nat.le_refl n)
             (signXor (fun _ => false) (fun _ => false)) g.sign) <;> simp

end OMA.P_mo_95499

theorem OMA.solution : type_of% @OMA.S_mo_95499.main :=
  ⟨OMA.P_mo_95499.quasi_idemp,
   OMA.P_mo_95499.compl_eq,
   OMA.P_mo_95499.orthog,
   OMA.P_mo_95499.comm_perm,
   OMA.P_mo_95499.split_idemp⟩
