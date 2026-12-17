import OMAStatements.S_mo_445034

open OMA.S_mo_445034

namespace OMA.P_mo_445034

-- ============================================================================
-- 1. The 15-Point Integer Trefoil Configuration
-- ============================================================================

private def trefoil15 (i : Fin 15) : Pt3 :=
  match i.val with
  | 0  => ⟨45, 1, -1⟩
  | 1  => ⟨29, 23, 14⟩
  | 2  => ⟨-2, 19, 13⟩
  | 3  => ⟨-17, 9, -13⟩
  | 4  => ⟨-32, -15, -17⟩
  | 5  => ⟨-22, -40, -1⟩
  | 6  => ⟨5, -37, 14⟩
  | 7  => ⟨17, -8, 13⟩
  | 8  => ⟨16, 10, -13⟩
  | 9  => ⟨3, 35, -17⟩
  | 10 => ⟨-24, 39, -1⟩
  | 11 => ⟨-34, 14, 14⟩
  | 12 => ⟨-15, -11, 13⟩
  | 13 => ⟨0, -19, -13⟩
  | _  => ⟨29, -20, -17⟩

-- ============================================================================
-- 2. Ordered-Monoid Sum Helpers & Permutation Invariance (Constructive)
-- ============================================================================

private theorem sumFinAux_congr (W : OrderedWeight) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → W.α),
      (∀ i : Fin n, i.val < k → f i = g i) →
      sumFinAux W k n hk f = sumFinAux W k n hk g
  | 0, _, _, _, _, _ => rfl
  | k + 1, n, hk, f, g, hfg => by
      dsimp only [sumFinAux]
      rw [sumFinAux_congr W k n (Nat.le_of_succ_le hk) f g
            (fun i hi => hfg i (Nat.lt_succ_of_lt hi)),
          hfg ⟨k, hk⟩ (Nat.lt_succ_self k)]

private theorem sumFinAux_add (W : OrderedWeight) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → W.α),
      sumFinAux W k n hk (fun i => W.add (f i) (g i)) =
      W.add (sumFinAux W k n hk f) (sumFinAux W k n hk g)
  | 0, _, _, _, _ => (W.zero_add W.zero).symm
  | k + 1, n, hk, f, g => by
      dsimp only [sumFinAux]
      rw [sumFinAux_add W k n (Nat.le_of_succ_le hk) f g]
      have hrearr : ∀ a b c d : W.α,
          W.add (W.add a b) (W.add c d) = W.add (W.add a c) (W.add b d) := by
        intro a b c d
        rw [W.add_assoc, ← W.add_assoc b c d, W.add_comm b c, W.add_assoc c b d, ← W.add_assoc]
      exact hrearr _ _ _ _

private theorem sumFinAux_le (W : OrderedWeight) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → W.α),
      (∀ i : Fin n, i.val < k → W.le (f i) (g i)) →
      W.le (sumFinAux W k n hk f) (sumFinAux W k n hk g)
  | 0, _, _, _, _, _ => W.le_refl W.zero
  | k + 1, n, hk, f, g, hle => by
      dsimp only [sumFinAux]
      exact W.add_le_add _ _ _ _
        (sumFinAux_le W k n (Nat.le_of_succ_le hk) f g (fun i hi => hle i (Nat.lt_succ_of_lt hi)))
        (hle ⟨k, hk⟩ (Nat.lt_succ_self k))

private theorem sumFinAux_lt (W : OrderedWeight) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → W.α),
      (∀ i : Fin n, i.val < k → W.le (f i) (g i)) →
      (∃ idx : Fin n, idx.val < k ∧ W.lt (f idx) (g idx)) →
      W.lt (sumFinAux W k n hk f) (sumFinAux W k n hk g)
  | 0, _, _, _, _, _, ⟨idx, hlt, _⟩ => False.elim (Nat.not_lt_zero idx.val hlt)
  | k + 1, n, hk, f, g, hle, ⟨idx, hlt, hstrict⟩ => by
      dsimp only [sumFinAux]
      have hprev_le : W.le (sumFinAux W k n (Nat.le_of_succ_le hk) f)
                           (sumFinAux W k n (Nat.le_of_succ_le hk) g) :=
        sumFinAux_le W k n (Nat.le_of_succ_le hk) f g (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      rcases Decidable.em (idx.val = k) with heq | hne
      · have hidx : idx = ⟨k, hk⟩ := Fin.ext heq
        rw [hidx] at hstrict
        exact W.lt_of_le_of_lt _ _ _
          (W.add_le_add _ _ _ _ hprev_le (W.le_refl _))
          (W.add_lt_add_left _ _ _ hstrict)
      · have hlt' : idx.val < k := by omega
        have hprev_lt : W.lt (sumFinAux W k n (Nat.le_of_succ_le hk) f)
                             (sumFinAux W k n (Nat.le_of_succ_le hk) g) :=
          sumFinAux_lt W k n (Nat.le_of_succ_le hk) f g
            (fun i hi => hle i (Nat.lt_succ_of_lt hi)) ⟨idx, hlt', hstrict⟩
        exact W.lt_of_lt_of_le _ _ _
          (W.add_lt_add_right _ _ _ hprev_lt)
          (W.add_le_add _ _ _ _ (W.le_refl _) (hle ⟨k, hk⟩ (Nat.lt_succ_self k)))

private theorem sumFinAux_update (W : OrderedWeight) :
    ∀ (k n : Nat) (hk : k ≤ n) (f : Fin n → W.α) (idx : Fin n) (v : W.α),
      idx.val < k →
      W.add (sumFinAux W k n hk (fun i => if i = idx then v else f i)) (f idx) =
      W.add (sumFinAux W k n hk f) v
  | 0, _, _, _, idx, _, hlt => False.elim (Nat.not_lt_zero idx.val hlt)
  | k + 1, n, hk, f, idx, v, hlt => by
      dsimp only [sumFinAux]
      rcases Decidable.em (idx.val = k) with heq | hne
      · have hidx : idx = ⟨k, hk⟩ := Fin.ext heq
        have hprev :
            sumFinAux W k n (Nat.le_of_succ_le hk) (fun i => if i = idx then v else f i) =
            sumFinAux W k n (Nat.le_of_succ_le hk) f := by
          apply sumFinAux_congr
          intro i hi
          have hni : i ≠ idx := fun h => by subst h; omega
          rw [if_neg hni]
        rw [hprev, hidx, if_pos rfl, W.add_assoc, W.add_comm v (f ⟨k, hk⟩), ← W.add_assoc]
      · have hlt' : idx.val < k := by omega
        have hnk : (⟨k, hk⟩ : Fin n) ≠ idx := fun h => hne (congrArg Fin.val h).symm
        rw [if_neg hnk]
        calc
          W.add (W.add (sumFinAux W k n (Nat.le_of_succ_le hk)
                          (fun i => if i = idx then v else f i)) (f ⟨k, hk⟩)) (f idx)
              = W.add (W.add (sumFinAux W k n (Nat.le_of_succ_le hk)
                          (fun i => if i = idx then v else f i)) (f idx)) (f ⟨k, hk⟩) := by
                  rw [W.add_assoc, W.add_comm (f ⟨k, hk⟩) (f idx), ← W.add_assoc]
          _ = W.add (W.add (sumFinAux W k n (Nat.le_of_succ_le hk) f) v) (f ⟨k, hk⟩) := by
                  rw [sumFinAux_update W k n (Nat.le_of_succ_le hk) f idx v hlt']
          _ = W.add (W.add (sumFinAux W k n (Nat.le_of_succ_le hk) f) (f ⟨k, hk⟩)) v := by
                  rw [W.add_assoc, W.add_comm v (f ⟨k, hk⟩), ← W.add_assoc]

private theorem sumFin_perm (W : OrderedWeight) :
    ∀ (n : Nat) (σ : Perm n) (f : Fin n → W.α),
      sumFinAux W n n (Nat.le_refl n) (fun i => f (σ.toFun i)) =
      sumFinAux W n n (Nat.le_refl n) f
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
        dsimp only [τInv, swapFun]; rw [if_pos rfl]
      have hτ_lt : ∀ i : Fin n, (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg τInv heq
          have hleft : τInv (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
              ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
            dsimp only [τInv, τFun]; rw [σ.left_inv, hswap_inv]
          rw [hleft, hτ_inv_last] at h1
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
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
            dsimp only [τFun, τInv]; rw [hswap_inv, σ.right_inv]
          rw [hright, hτ_last] at h1
          exact Nat.ne_of_lt i.isLt (congrArg Fin.val h1)
        have hlt := (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hne_val : (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n :=
          fun hv => hne (Fin.ext hv)
        omega
      let τRestr : Perm n :=
        { toFun := fun i => ⟨(τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_lt i⟩
          invFun := fun i => ⟨(τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hτ_inv_lt i⟩
          left_inv := fun i => by
            apply Fin.ext; dsimp only
            have h1 : τInv (τFun ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
              dsimp only [τInv, τFun]; rw [σ.left_inv, hswap_inv]
            exact congrArg Fin.val h1
          right_inv := fun i => by
            apply Fin.ext; dsimp only
            have h1 : τFun (τInv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
                ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
              dsimp only [τFun, τInv]; rw [hswap_inv, σ.right_inv]
            exact congrArg Fin.val h1 }
      have hswap_step :
          sumFinAux W (n + 1) (n + 1) (Nat.le_refl _) (fun i => f (σ.toFun i)) =
          sumFinAux W (n + 1) (n + 1) (Nat.le_refl _) (fun i => f (τFun i)) := by
        dsimp only [sumFinAux]
        rcases Decidable.em (k = last) with hkl | hkl
        · have hcongr : ∀ i : Fin (n + 1), swapFun i = i := by
            intro i; dsimp only [swapFun]
            rcases Decidable.em (i = k) with h1 | h1
            · rw [if_pos h1, h1, hkl]
            · rw [if_neg h1, if_neg (fun h => h1 (h.trans hkl.symm))]
          rw [sumFinAux_congr W n (n + 1) (Nat.le_succ n)
                (fun i => f (σ.toFun i)) (fun i => f (τFun i))
                (fun i _ => by dsimp only [τFun]; rw [hcongr])]
          dsimp only [τFun]; rw [hcongr]
        · have hklt : k.val < n := by
            have hk_ne : k.val ≠ n := fun hv => hkl (Fin.ext hv)
            have := k.isLt; omega
          have hτ_k : f (τFun last) = f (σ.toFun k) := by
            rw [hτ_last]; exact (congrArg f (σ.right_inv last)).symm
          have hτ_body :
              sumFinAux W n (n + 1) (Nat.le_succ n) (fun i => f (τFun i)) =
              sumFinAux W n (n + 1) (Nat.le_succ n)
                (fun i => if i = k then f (σ.toFun last) else f (σ.toFun i)) := by
            apply sumFinAux_congr
            intro i hi
            have hilast : i ≠ last := fun h => Nat.ne_of_lt hi (congrArg Fin.val h)
            dsimp only [τFun, swapFun]
            rcases Decidable.em (i = k) with hik | hik
            · rw [if_pos hik, if_pos hik]
            · rw [if_neg hik, if_neg hilast, if_neg hik]
          rw [hτ_body, hτ_k]
          exact (sumFinAux_update W n (n + 1) (Nat.le_succ n)
            (fun i => f (σ.toFun i)) k (f (σ.toFun last)) hklt).symm
      rw [hswap_step]
      dsimp only [sumFinAux]
      rw [hτ_last]
      have hcast : ∀ (g : Fin (n + 1) → W.α) (m : Nat) (hm : m ≤ n),
          sumFinAux W m (n + 1) (Nat.le_trans hm (Nat.le_succ n)) g =
          sumFinAux W m n hm (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro g m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
            intro hm; dsimp only [sumFinAux]; rw [ih (Nat.le_of_succ_le hm)]
      rw [hcast (fun i => f (τFun i)) n (Nat.le_refl n),
          hcast f n (Nat.le_refl n)]
      rw [sumFin_perm W n τRestr (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

-- ============================================================================
-- 3. Global Unique TSP Optimality via Strict 2-Nearest-Neighbor Certificate
-- ============================================================================

private theorem distSq_symm (p q : Pt3) : distSq p q = distSq q p := by
  dsimp only [distSq]
  have habs : ∀ a b : Int, (a - b).natAbs = (b - a).natAbs := by
    intro a b; omega
  rw [habs p.x q.x, habs p.y q.y, habs p.z q.z]

private theorem cycPrev_cycNext_15 (i : Fin 15) : cycPrev (cycNext i) = i := by
  apply Fin.ext; dsimp only [cycPrev, cycNext]; omega

private theorem cycNext_cycPrev_15 (i : Fin 15) : cycNext (cycPrev i) = i := by
  apply Fin.ext; dsimp only [cycPrev, cycNext]; omega

private theorem cycNext_ne_self_15 (i : Fin 15) : cycNext i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cycNext] at hv; omega

private theorem cycPrev_ne_self_15 (i : Fin 15) : cycPrev i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cycPrev] at hv; omega

private theorem cycNext_ne_cycPrev_15 (i : Fin 15) : cycNext i ≠ cycPrev i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [cycNext, cycPrev] at hv; omega

private theorem trefoil15_strict_2nn :
    ∀ i j : Fin 15, j ≠ i → j ≠ cycPrev i → j ≠ cycNext i →
      distSq (trefoil15 i) (trefoil15 (cycPrev i)) < distSq (trefoil15 i) (trefoil15 j) ∧
      distSq (trefoil15 i) (trefoil15 (cycNext i)) < distSq (trefoil15 i) (trefoil15 j) := by
  decide

private theorem find_nonCanonical_witness (π : Perm 15) (h : ¬ isCanonicalCycle π) :
    ∃ k : Fin 15,
      π.toFun (cycNext k) ≠ cycNext (π.toFun k) ∧
      π.toFun (cycNext k) ≠ cycPrev (π.toFun k) := by
  have haux : ∀ (m : Nat) (hm : m ≤ 15),
      (∃ k : Fin 15, k.val < m ∧
        π.toFun (cycNext k) ≠ cycNext (π.toFun k) ∧
        π.toFun (cycNext k) ≠ cycPrev (π.toFun k)) ∨
      (∀ k : Fin 15, k.val < m →
        π.toFun (cycNext k) = cycNext (π.toFun k) ∨
        π.toFun (cycNext k) = cycPrev (π.toFun k)) := by
    intro m
    induction m with
    | zero =>
        intro _; exact Or.inr (fun k hk => False.elim (Nat.not_lt_zero k.val hk))
    | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_succ_le hm) with ⟨k, hk, h1, h2⟩ | hall
        · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
        · let cur : Fin 15 := ⟨m, hm⟩
          rcases Decidable.em (π.toFun (cycNext cur) = cycNext (π.toFun cur)) with h1 | h1
          · refine Or.inr (fun k hk => ?_)
            rcases Decidable.em (k.val < m) with hlt | hge
            · exact hall k hlt
            · have heq : k = cur := Fin.ext (show k.val = m by omega)
              rw [heq]; exact Or.inl h1
          · rcases Decidable.em (π.toFun (cycNext cur) = cycPrev (π.toFun cur)) with h2 | h2
            · refine Or.inr (fun k hk => ?_)
              rcases Decidable.em (k.val < m) with hlt | hge
              · exact hall k hlt
              · have heq : k = cur := Fin.ext (show k.val = m by omega)
                rw [heq]; exact Or.inr h2
            · exact Or.inl ⟨cur, Nat.lt_succ_self m, h1, h2⟩
  rcases haux 15 (Nat.le_refl 15) with ⟨k, _, h1, h2⟩ | hall
  · exact ⟨k, h1, h2⟩
  · exact False.elim (h (fun k => hall k k.isLt))

private theorem trefoil15_unique_shortest : IsUniqueShortestTour trefoil15 := by
  intro W π
  let P := trefoil15
  let L0 := tourLength W P (permId 15)
  let L := tourLength W P π
  -- Reindex L by π⁻¹ and by cycPrev ∘ π⁻¹
  let σ1 : Perm 15 :=
    { toFun := π.invFun, invFun := π.toFun, left_inv := π.right_inv, right_inv := π.left_inv }
  let σ2 : Perm 15 :=
    { toFun := fun i => cycPrev (π.invFun i)
      invFun := fun k => π.toFun (cycNext k)
      left_inv := fun i => by rw [cycNext_cycPrev_15, π.right_inv]
      right_inv := fun k => by rw [π.left_inv, cycPrev_cycNext_15] }
  let u : Fin 15 → Fin 15 := fun i => π.toFun (cycNext (π.invFun i))
  let v : Fin 15 → Fin 15 := fun i => π.toFun (cycPrev (π.invFun i))
  have hL_u : L = sumFinAux W 15 15 (Nat.le_refl 15) (fun i => W.w (distSq (P i) (P (u i)))) := by
    dsimp only [L, tourLength]
    rw [← sumFin_perm W 15 σ1]
    apply sumFinAux_congr
    intro i _
    dsimp only [σ1, u]
    rw [π.right_inv]
  have hL_v : L = sumFinAux W 15 15 (Nat.le_refl 15) (fun i => W.w (distSq (P i) (P (v i)))) := by
    dsimp only [L, tourLength]
    rw [← sumFin_perm W 15 σ2]
    apply sumFinAux_congr
    intro i _
    dsimp only [σ2, v]
    rw [cycNext_cycPrev_15, π.right_inv, distSq_symm]
  have h2L : W.add L L = sumFinAux W 15 15 (Nat.le_refl 15)
      (fun i => W.add (W.w (distSq (P i) (P (u i)))) (W.w (distSq (P i) (P (v i))))) := by
    rw [sumFinAux_add, ← hL_u, ← hL_v]
  -- Same doubling for the canonical tour L0
  let σPrev : Perm 15 :=
    { toFun := cycPrev, invFun := cycNext,
      left_inv := cycNext_cycPrev_15, right_inv := cycPrev_cycNext_15 }
  have hL0_next : L0 = sumFinAux W 15 15 (Nat.le_refl 15)
      (fun i => W.w (distSq (P i) (P (cycNext i)))) := rfl
  have hL0_prev : L0 = sumFinAux W 15 15 (Nat.le_refl 15)
      (fun i => W.w (distSq (P i) (P (cycPrev i)))) := by
    dsimp only [L0, tourLength, permId]
    rw [← sumFin_perm W 15 σPrev]
    apply sumFinAux_congr
    intro i _
    dsimp only [σPrev]
    rw [cycNext_cycPrev_15, distSq_symm]
  have h2L0 : W.add L0 L0 = sumFinAux W 15 15 (Nat.le_refl 15)
      (fun i => W.add (W.w (distSq (P i) (P (cycNext i))))
                      (W.w (distSq (P i) (P (cycPrev i))))) := by
    rw [sumFinAux_add, ← hL0_next, ← hL0_prev]
  -- Vertex-wise neighbor distinctness
  have hu_ne : ∀ i : Fin 15, u i ≠ i := by
    intro i heq
    have h1 := congrArg π.invFun heq
    dsimp only [u] at h1
    rw [π.left_inv] at h1
    exact cycNext_ne_self_15 (π.invFun i) h1
  have hv_ne : ∀ i : Fin 15, v i ≠ i := by
    intro i heq
    have h1 := congrArg π.invFun heq
    dsimp only [v] at h1
    rw [π.left_inv] at h1
    exact cycPrev_ne_self_15 (π.invFun i) h1
  have huv_ne : ∀ i : Fin 15, u i ≠ v i := by
    intro i heq
    have h1 := congrArg π.invFun heq
    dsimp only [u, v] at h1
    rw [π.left_inv, π.left_inv] at h1
    exact cycNext_ne_cycPrev_15 (π.invFun i) h1
  -- Vertex-wise inequality
  have hpair_le : ∀ i : Fin 15,
      W.le (W.add (W.w (distSq (P i) (P (cycNext i)))) (W.w (distSq (P i) (P (cycPrev i)))))
           (W.add (W.w (distSq (P i) (P (u i)))) (W.w (distSq (P i) (P (v i))))) := by
    intro i
    rcases Decidable.em (u i = cycNext i) with hu1 | hu1
    · rw [hu1]
      rcases Decidable.em (v i = cycPrev i) with hv1 | hv1
      · rw [hv1]; exact W.le_refl _
      · have hv2 : v i ≠ cycNext i := fun h => huv_ne i (hu1.trans h.symm)
        have hlt := (trefoil15_strict_2nn i (v i) (hv_ne i) hv1 hv2).1
        exact W.le_of_lt _ _ (W.add_lt_add_left _ _ _ (W.w_strictMono _ _ hlt))
    · rcases Decidable.em (u i = cycPrev i) with hu2 | hu2
      · rw [hu2, W.add_comm (W.w (distSq (P i) (P (cycPrev i))))]
        rcases Decidable.em (v i = cycNext i) with hv1 | hv1
        · rw [hv1]; exact W.le_refl _
        · have hv2 : v i ≠ cycPrev i := fun h => huv_ne i (hu2.trans h.symm)
          have hlt := (trefoil15_strict_2nn i (v i) (hv_ne i) hv2 hv1).2
          exact W.le_of_lt _ _ (W.add_lt_add_right _ _ _ (W.w_strictMono _ _ hlt))
      · have hult := trefoil15_strict_2nn i (u i) (hu_ne i) hu2 hu1
        rcases Decidable.em (v i = cycPrev i) with hv1 | hv1
        · rw [hv1]
          exact W.le_of_lt _ _ (W.add_lt_add_right _ _ _ (W.w_strictMono _ _ hult.2))
        · rcases Decidable.em (v i = cycNext i) with hv2 | hv2
          · rw [hv2, W.add_comm (W.w (distSq (P i) (P (u i))))]
            exact W.le_of_lt _ _ (W.add_lt_add_left _ _ _ (W.w_strictMono _ _ hult.1))
          · have hvlt := trefoil15_strict_2nn i (v i) (hv_ne i) hv1 hv2
            exact W.add_le_add _ _ _ _
              (W.le_of_lt _ _ (W.w_strictMono _ _ hult.2))
              (W.le_of_lt _ _ (W.w_strictMono _ _ hvlt.1))
  constructor
  · apply W.le_of_double_le
    rw [h2L0, h2L]
    exact sumFinAux_le W 15 15 (Nat.le_refl 15) _ _ (fun i _ => hpair_le i)
  · intro hnot
    rcases find_nonCanonical_witness π hnot with ⟨k, hne1, hne2⟩
    let i0 : Fin 15 := π.toFun k
    have hu_i0 : u i0 = π.toFun (cycNext k) := by
      dsimp only [u, i0]; rw [π.left_inv]
    have hu1 : u i0 ≠ cycNext i0 := by rw [hu_i0]; exact hne1
    have hu2 : u i0 ≠ cycPrev i0 := by rw [hu_i0]; exact hne2
    have hult := trefoil15_strict_2nn i0 (u i0) (hu_ne i0) hu2 hu1
    have hstrict_i0 :
        W.lt (W.add (W.w (distSq (P i0) (P (cycNext i0)))) (W.w (distSq (P i0) (P (cycPrev i0)))))
             (W.add (W.w (distSq (P i0) (P (u i0)))) (W.w (distSq (P i0) (P (v i0))))) := by
      rcases Decidable.em (v i0 = cycPrev i0) with hv1 | hv1
      · rw [hv1]; exact W.add_lt_add_right _ _ _ (W.w_strictMono _ _ hult.2)
      · rcases Decidable.em (v i0 = cycNext i0) with hv2 | hv2
        · rw [hv2, W.add_comm (W.w (distSq (P i0) (P (u i0))))]
          exact W.add_lt_add_left _ _ _ (W.w_strictMono _ _ hult.1)
        · have hvlt := trefoil15_strict_2nn i0 (v i0) (hv_ne i0) hv1 hv2
          exact W.lt_of_lt_of_le _ _ _
            (W.add_lt_add_right _ _ _ (W.w_strictMono _ _ hult.2))
            (W.add_le_add _ _ _ _ (W.le_refl _) (W.le_of_lt _ _ (W.w_strictMono _ _ hvlt.1)))
    apply W.lt_of_double_lt
    rw [h2L0, h2L]
    exact sumFinAux_lt W 15 15 (Nat.le_refl 15) _ _
      (fun i _ => hpair_le i) ⟨i0, i0.isLt, hstrict_i0⟩

-- ============================================================================
-- 4. Regularity, Trefoil Crossings & Nontrivial Fox 3-Coloring
-- ============================================================================

private def onSegXYBool (a b p : Pt3) : Bool :=
  (cross2 a b p == 0) &&
  ((decide (a.x ≤ p.x) && decide (p.x ≤ b.x)) || (decide (b.x ≤ p.x) && decide (p.x ≤ a.x))) &&
  ((decide (a.y ≤ p.y) && decide (p.y ≤ b.y)) || (decide (b.y ≤ p.y) && decide (p.y ≤ a.y)))

private theorem onSegXY_iff_bool (a b p : Pt3) : onSegXY a b p ↔ onSegXYBool a b p = true := by
  dsimp only [onSegXY, onSegXYBool]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private def closedSegIntersectXYBool (a b c d : Pt3) : Bool :=
  (decide (cross2 a b c * cross2 a b d < 0) && decide (cross2 c d a * cross2 c d b < 0)) ||
  onSegXYBool a b c || onSegXYBool a b d || onSegXYBool c d a || onSegXYBool c d b

private theorem closedSegIntersectXY_iff_bool (a b c d : Pt3) :
    closedSegIntersectXY a b c d ↔ closedSegIntersectXYBool a b c d = true := by
  dsimp only [closedSegIntersectXY, closedSegIntersectXYBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← onSegXY_iff_bool, or_assoc]

private def transverseOverXYBool (a b c d : Pt3) : Bool :=
  let dx1 := b.x - a.x
  let dy1 := b.y - a.y
  let dx2 := d.x - c.x
  let dy2 := d.y - c.y
  let denom := dx1 * dy2 - dy1 * dx2
  let numT := (c.x - a.x) * dy2 - (c.y - a.y) * dx2
  let numU := (c.x - a.x) * dy1 - (c.y - a.y) * dx1
  let numZ := (a.z - c.z) * denom + numT * (b.z - a.z) - numU * (d.z - c.z)
  (decide (0 < denom) && decide (0 < numT) && decide (numT < denom) &&
   decide (0 < numU) && decide (numU < denom) && decide (0 < numZ)) ||
  (decide (denom < 0) && decide (denom < numT) && decide (numT < 0) &&
   decide (denom < numU) && decide (numU < 0) && decide (numZ < 0))

private theorem transverseOverXY_iff_bool (a b c d : Pt3) :
    transverseOverXY a b c d ↔ transverseOverXYBool a b c d = true := by
  dsimp only [transverseOverXY, transverseOverXYBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem trefoil15_distinct_xy :
    ∀ i j : Fin 15, i ≠ j →
      (trefoil15 i).x ≠ (trefoil15 j).x ∨ (trefoil15 i).y ≠ (trefoil15 j).y := by
  decide

private theorem trefoil15_no_vert_on_edge_bool :
    ∀ i k : Fin 15, k ≠ i → k ≠ cycNext i →
      onSegXYBool (trefoil15 i) (trefoil15 (cycNext i)) (trefoil15 k) = false := by
  decide

private theorem trefoil15_crossings_bool :
    ∀ i j : Fin 15,
      i.val + 1 < j.val → ¬ (i.val = 0 ∧ j.val + 1 = 15) →
      closedSegIntersectXYBool (trefoil15 i) (trefoil15 (cycNext i))
                               (trefoil15 j) (trefoil15 (cycNext j)) = true →
      (i = ⟨1, by decide⟩ ∧ j = ⟨8, by decide⟩) ∨
      (i = ⟨3, by decide⟩ ∧ j = ⟨11, by decide⟩) ∨
      (i = ⟨6, by decide⟩ ∧ j = ⟨13, by decide⟩) := by
  decide

private theorem trefoil15_over_1_8 :
    transverseOverXYBool (trefoil15 ⟨1, by decide⟩) (trefoil15 (cycNext ⟨1, by decide⟩))
                         (trefoil15 ⟨8, by decide⟩) (trefoil15 (cycNext ⟨8, by decide⟩)) = true := by
  decide

private theorem trefoil15_over_6_13 :
    transverseOverXYBool (trefoil15 ⟨6, by decide⟩) (trefoil15 (cycNext ⟨6, by decide⟩))
                         (trefoil15 ⟨13, by decide⟩) (trefoil15 (cycNext ⟨13, by decide⟩)) = true := by
  decide

private theorem trefoil15_over_11_3 :
    transverseOverXYBool (trefoil15 ⟨11, by decide⟩) (trefoil15 (cycNext ⟨11, by decide⟩))
                         (trefoil15 ⟨3, by decide⟩) (trefoil15 (cycNext ⟨3, by decide⟩)) = true := by
  decide

private theorem trefoil15_realizes : Realizes3ArcTrefoil trefoil15 := by
  have h18 := (transverseOverXY_iff_bool _ _ _ _).mpr trefoil15_over_1_8
  have h613 := (transverseOverXY_iff_bool _ _ _ _).mpr trefoil15_over_6_13
  have h113 := (transverseOverXY_iff_bool _ _ _ _).mpr trefoil15_over_11_3
  have honly : ∀ i j : Fin 15, nonAdjEdge i j →
      closedSegIntersectXY (trefoil15 i) (trefoil15 (cycNext i))
                           (trefoil15 j) (trefoil15 (cycNext j)) →
      (i = ⟨1, by decide⟩ ∧ j = ⟨8, by decide⟩) ∨
      (i = ⟨3, by decide⟩ ∧ j = ⟨11, by decide⟩) ∨
      (i = ⟨6, by decide⟩ ∧ j = ⟨13, by decide⟩) := by
    intro i j hna hint
    exact trefoil15_crossings_bool i j hna.1 hna.2
      ((closedSegIntersectXY_iff_bool _ _ _ _).mp hint)
  refine ⟨?_, ⟨1, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩,
              ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩, ?_⟩
  · refine ⟨trefoil15_distinct_xy, ?_, ?_⟩
    · intro i k h1 h2 hon
      have hfalse := trefoil15_no_vert_on_edge_bool i k h1 h2
      rw [(onSegXY_iff_bool _ _ _).mp hon] at hfalse
      exact Bool.noConfusion hfalse
    · intro i j hna hint
      rcases honly i j hna hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h18
      · exact Or.inr h113
      · exact Or.inl h613
  · refine ⟨by decide, by decide, Or.inl (by decide), ⟨by decide, by decide⟩,
            ⟨by decide, by decide⟩, h18, h613, h113, ?_, ?_⟩
    · intro i j hna hint
      rcases honly i j hna hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · refine ⟨fun i => i, ?_, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide

-- ============================================================================
-- 5. Reidemeister I, II, III Invariance & <= 2 Crossings Monochromaticity
-- ============================================================================

private theorem r1_fox3 : ∀ a b : Fin 3, (2 * a.val) % 3 = (a.val + b.val) % 3 ↔ a = b := by
  decide

private theorem r2_fox3 :
    ∀ a b d : Fin 3,
      (∃ c : Fin 3, (2 * a.val) % 3 = (b.val + c.val) % 3 ∧
                    (2 * a.val) % 3 = (c.val + d.val) % 3) ↔ b = d := by
  decide

private theorem r3_fox3 :
    ∀ a b c : Fin 3,
      ∃ b' c' c'' c₁ c₂ : Fin 3,
        (2 * a.val) % 3 = (b.val + b'.val) % 3 ∧
        (2 * a.val) % 3 = (c.val + c'.val) % 3 ∧
        (2 * b'.val) % 3 = (c'.val + c''.val) % 3 ∧
        (2 * b.val) % 3 = (c.val + c₁.val) % 3 ∧
        (2 * a.val) % 3 = (c₁.val + c₂.val) % 3 ∧
        c'' = c₂ := by
  decide

private theorem one_crossing_mono :
    ∀ (o : Fin 1), ¬ HasNontrivialFox3Coloring [⟨o, ⟨0, by decide⟩, ⟨0, by decide⟩⟩] := by
  intro o ⟨c, _, a, b, hne⟩
  have ha : a = ⟨0, by decide⟩ := Fin.ext (by have := a.isLt; omega)
  have hb : b = ⟨0, by decide⟩ := Fin.ext (by have := b.isLt; omega)
  exact hne (by rw [ha, hb])

private theorem two_crossing_mono :
    ∀ (o0 o1 : Fin 2),
      ¬ HasNontrivialFox3Coloring
        [⟨o0, ⟨0, by decide⟩, ⟨1, by decide⟩⟩,
         ⟨o1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩] := by
  intro o0 _ ⟨c, hcol, a, b, hne⟩
  have hc0 : (2 * (c o0).val) % 3 = ((c ⟨0, by decide⟩).val + (c ⟨1, by decide⟩).val) % 3 :=
    hcol _ (List.mem_cons_self ..)
  have heq01 : c ⟨0, by decide⟩ = c ⟨1, by decide⟩ := by
    have ho : o0 = ⟨0, by decide⟩ ∨ o0 = ⟨1, by decide⟩ := by
      have := o0.isLt
      rcases Decidable.em (o0.val = 0) with h0 | h0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (show o0.val = 1 by omega))
    rcases ho with rfl | rfl
    · exact (r1_fox3 (c ⟨0, by decide⟩) (c ⟨1, by decide⟩)).mp hc0
    · rw [Nat.add_comm] at hc0
      exact ((r1_fox3 (c ⟨1, by decide⟩) (c ⟨0, by decide⟩)).mp hc0).symm
  have hall : ∀ i : Fin 2, c i = c ⟨0, by decide⟩ := by
    intro i
    have := i.isLt
    rcases Decidable.em (i.val = 0) with h0 | h0
    · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h0
      rw [hi0]
    · have hi1 : i = ⟨1, by decide⟩ := Fin.ext (show i.val = 1 by omega)
      rw [hi1]; exact heq01.symm
  exact hne ((hall a).trans (hall b).symm)

end OMA.P_mo_445034

theorem OMA.solution : type_of% @OMA.S_mo_445034.main :=
  ⟨⟨OMA.P_mo_445034.trefoil15,
    OMA.P_mo_445034.trefoil15_unique_shortest,
    OMA.P_mo_445034.trefoil15_realizes⟩,
   OMA.P_mo_445034.r1_fox3,
   OMA.P_mo_445034.r2_fox3,
   OMA.P_mo_445034.r3_fox3,
   OMA.P_mo_445034.one_crossing_mono,
   OMA.P_mo_445034.two_crossing_mono⟩
