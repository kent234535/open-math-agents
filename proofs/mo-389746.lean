import OMAStatements.S_mo_389746

open OMA.S_mo_389746

private theorem consBit_tailWord (w : CantorWord) : consBit (w 0) (tailWord w) = w := by
  funext i
  cases i with
  | zero => rfl
  | succ k => rfl

private theorem thompsonX0Inv_thompsonX0 (w : CantorWord) :
    thompsonX0Inv (thompsonX0 w) = w := by
  unfold thompsonX0 thompsonX0Inv
  cases h0 : w 0
  · simp only [↓reduceIte, consBit, h0]
    funext i
    rfl
  · cases h1 : w 1
    · simp only [Bool.true_eq_false, ↓reduceIte, consBit]
      funext i
      cases i with
      | zero => exact h0.symm
      | succ k =>
        cases k with
        | zero => exact h1.symm
        | succ m => rfl
    · simp only [Bool.true_eq_false, ↓reduceIte, tailWord, h1]
      funext i
      cases i with
      | zero => exact h0.symm
      | succ k => rfl

private theorem thompsonX0_thompsonX0Inv (w : CantorWord) :
    thompsonX0 (thompsonX0Inv w) = w := by
  unfold thompsonX0 thompsonX0Inv
  cases h0 : w 0
  · cases h1 : w 1
    · simp only [↓reduceIte]
      have h1' : (tailWord w) 0 = false := h1
      simp only [h1', ↓reduceIte]
      funext i
      cases i with
      | zero => exact h0.symm
      | succ k => rfl
    · simp only [Bool.true_eq_false, ↓reduceIte, consBit]
      funext i
      cases i with
      | zero => exact h0.symm
      | succ k =>
        cases k with
        | zero => exact h1.symm
        | succ m => rfl
  · simp only [Bool.true_eq_false, ↓reduceIte, consBit, h0]
    funext i
    rfl

private theorem thompsonXInv_thompsonX (n : Nat) (w : CantorWord) :
    thompsonXInv n (thompsonX n w) = w := by
  induction n generalizing w with
  | zero => exact thompsonX0Inv_thompsonX0 w
  | succ k ih =>
    unfold thompsonX thompsonXInv
    cases h0 : w 0
    · simp only [Bool.false_eq_true, ↓reduceIte, h0]
    · simp only [↓reduceIte, consBit]
      change consBit true (thompsonXInv k (thompsonX k (tailWord w))) = w
      rw [ih (tailWord w), ← h0]
      exact consBit_tailWord w

private theorem thompsonX_thompsonXInv (n : Nat) (w : CantorWord) :
    thompsonX n (thompsonXInv n w) = w := by
  induction n generalizing w with
  | zero => exact thompsonX0_thompsonX0Inv w
  | succ k ih =>
    unfold thompsonX thompsonXInv
    cases h0 : w 0
    · simp only [Bool.false_eq_true, ↓reduceIte, h0]
    · simp only [↓reduceIte, consBit]
      change consBit true (thompsonX k (thompsonXInv k (tailWord w))) = w
      rw [ih (tailWord w), ← h0]
      exact consBit_tailWord w

private theorem thompsonX_succ (n : Nat) (w : CantorWord) :
    thompsonX (n + 1) w = if w 0 = true then consBit true (thompsonX n (tailWord w)) else w := rfl

private theorem thompsonXInv_succ (n : Nat) (w : CantorWord) :
    thompsonXInv (n + 1) w = if w 0 = true then consBit true (thompsonXInv n (tailWord w)) else w := rfl

private theorem cylShift_succ (k : Nat) (f : CantorWord → CantorWord) (w : CantorWord) :
    cylShift (k + 1) f w = embedRight (cylShift k f) w := rfl

private theorem thompson_rel (k n : Nat) (w : CantorWord) (hkn : k < n) :
    thompsonXInv k (thompsonX n (thompsonX k w)) = thompsonX (n + 1) w := by
  induction k generalizing n w with
  | zero =>
    cases n with
    | zero => omega
    | succ n' =>
      change thompsonX0Inv (thompsonX (n' + 1) (thompsonX0 w)) = thompsonX (n' + 2) w
      cases h0 : w 0
      · have hx0 : thompsonX0 w = consBit false w := by
          unfold thompsonX0; simp [h0]
        rw [hx0]
        have hxn : thompsonX (n' + 1) (consBit false w) = consBit false w := by
          rw [thompsonX_succ]; simp [consBit]
        rw [hxn]
        have hinv : thompsonX0Inv (consBit false w) = w := by
          unfold thompsonX0Inv; simp [consBit, h0]; funext i; rfl
        rw [hinv, thompsonX_succ]
        simp [h0]
      · cases h1 : w 1
        · have hx0 : thompsonX0 w = consBit false (consBit true (tailWord (tailWord w))) := by
            unfold thompsonX0; simp [h0, h1]
          rw [hx0]
          have hxn : thompsonX (n' + 1) (consBit false (consBit true (tailWord (tailWord w)))) =
                     consBit false (consBit true (tailWord (tailWord w))) := by
            rw [thompsonX_succ]; simp [consBit]
          rw [hxn]
          have hinv : thompsonX0Inv (consBit false (consBit true (tailWord (tailWord w)))) = w := by
            unfold thompsonX0Inv
            simp only [consBit, Bool.true_eq_false, ↓reduceIte]
            funext i
            cases i with
            | zero => exact h0.symm
            | succ m =>
              cases m with
              | zero => exact h1.symm
              | succ r => rfl
          rw [hinv, thompsonX_succ]
          have ht0 : (tailWord w) 0 = false := h1
          simp only [h0, ↓reduceIte]
          have hinner : thompsonX (n' + 1) (tailWord w) = tailWord w := by
            rw [thompsonX_succ]; simp [ht0]
          rw [hinner, ← h0]
          exact (consBit_tailWord w).symm
        · have hx0 : thompsonX0 w = tailWord w := by
            unfold thompsonX0; simp [h0, h1]
          rw [hx0]
          have ht0 : (tailWord w) 0 = true := h1
          have hxn : thompsonX (n' + 1) (tailWord w) =
                     consBit true (thompsonX n' (tailWord (tailWord w))) := by
            rw [thompsonX_succ]; simp [ht0]
          rw [hxn]
          have hinv : thompsonX0Inv (consBit true (thompsonX n' (tailWord (tailWord w)))) =
                      consBit true (consBit true (thompsonX n' (tailWord (tailWord w)))) := by
            unfold thompsonX0Inv; simp [consBit]
          rw [hinv, thompsonX_succ]
          simp only [h0, ↓reduceIte]
          rw [hxn]
  | succ k' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      have hk'n' : k' < n' := by omega
      cases h0 : w 0
      · rw [thompsonX_succ, thompsonX_succ, thompsonX_succ, thompsonXInv_succ]
        simp [h0]
      · have step1 : thompsonX (k' + 1) w = consBit true (thompsonX k' (tailWord w)) := by
          rw [thompsonX_succ]; simp [h0]
        rw [step1]
        have step2 : thompsonX (n' + 1) (consBit true (thompsonX k' (tailWord w))) =
                     consBit true (thompsonX n' (thompsonX k' (tailWord w))) := by
          rw [thompsonX_succ]; simp [consBit]; rfl
        rw [step2]
        have step3 : thompsonXInv (k' + 1) (consBit true (thompsonX n' (thompsonX k' (tailWord w)))) =
                     consBit true (thompsonXInv k' (thompsonX n' (thompsonX k' (tailWord w)))) := by
          rw [thompsonXInv_succ]; simp [consBit]; rfl
        rw [step3, ih n' (tailWord w) hk'n']
        symm
        rw [thompsonX_succ]
        simp [h0]

private theorem thompson_non_abelian :
    ∃ w : CantorWord, thompsonX 0 (thompsonX 1 w) ≠ thompsonX 1 (thompsonX 0 w) := by
  refine ⟨fun i => decide (i < 3), ?_⟩
  intro heq
  have h2 := congrFun heq 2
  simp [thompsonX, thompsonX0, consBit, tailWord] at h2

private theorem embedLeft_embedRight_comm (f g : CantorWord → CantorWord) (w : CantorWord) :
    embedLeft f (embedRight g w) = embedRight g (embedLeft f w) := by
  unfold embedLeft embedRight
  cases h0 : w 0
  · simp [h0, consBit]
  · simp [h0, consBit]

private theorem commGen_comm (j k : Nat) (w : CantorWord) :
    commGen j (commGen k w) = commGen k (commGen j w) := by
  unfold commGen
  induction j generalizing k w with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => exact embedLeft_embedRight_comm _ _ w
  | succ j' ih =>
    cases k with
    | zero => exact (embedLeft_embedRight_comm _ _ w).symm
    | succ k' =>
      simp only [cylShift_succ, embedRight]
      cases h0 : w 0
      · simp [h0]
      · simp only [↓reduceIte, consBit]
        change consBit true (cylShift j' thompsonX0 (cylShift k' thompsonX0 (tailWord w))) =
               consBit true (cylShift k' thompsonX0 (cylShift j' thompsonX0 (tailWord w)))
        rw [ih k' (tailWord w)]

private theorem iterMap_thompsonX0_step (m : Nat) :
    iterMap thompsonX0 m (fun i => decide (1 ≤ i)) = fun i => decide (m + 1 ≤ i) := by
  induction m with
  | zero =>
    funext i
    rfl
  | succ k ih =>
    unfold iterMap
    rw [ih]
    unfold thompsonX0
    have h0 : decide (k + 1 ≤ 0) = false := decide_eq_false (Nat.not_succ_le_zero k)
    simp only [h0, ↓reduceIte]
    funext i
    cases i with
    | zero => simp [consBit]
    | succ r =>
      simp only [consBit, decide_eq_decide]
      omega

private theorem iterMap_embedLeft (f : CantorWord → CantorWord) (m : Nat) (w : CantorWord) :
    iterMap (embedLeft f) m (consBit false w) = consBit false (iterMap f m w) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold iterMap
    rw [ih]
    unfold embedLeft
    simp [consBit]
    rfl

private theorem iterMap_embedRight (f : CantorWord → CantorWord) (m : Nat) (w : CantorWord) :
    iterMap (embedRight f) m (consBit true w) = consBit true (iterMap f m w) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold iterMap
    rw [ih]
    unfold embedRight
    simp [consBit]
    rfl

private def prefixOnes : Nat → CantorWord → CantorWord
  | 0, w => consBit false w
  | k + 1, w => consBit true (prefixOnes k w)

private theorem consBit_inj {b : Bool} {u v : CantorWord} (h : consBit b u = consBit b v) :
    u = v := by
  funext i
  exact congrFun h (i + 1)

private theorem prefixOnes_inj (k : Nat) {u v : CantorWord}
    (h : prefixOnes k u = prefixOnes k v) : u = v := by
  induction k with
  | zero => exact consBit_inj h
  | succ k' ih => exact ih (consBit_inj h)

private theorem iterMap_cylShift (k m : Nat) (f : CantorWord → CantorWord) (w : CantorWord) :
    iterMap (cylShift k f) m (prefixOnes k w) = prefixOnes k (iterMap f m w) := by
  induction k generalizing m with
  | zero => exact iterMap_embedLeft f m w
  | succ k' ih =>
    unfold cylShift prefixOnes
    rw [iterMap_embedRight, ih]

private theorem commGen_inf_order (k m : Nat) (hm : 0 < m) :
    ∃ w : CantorWord, iterMap (commGen k) m w ≠ w := by
  let w₀ : CantorWord := fun i => decide (1 ≤ i)
  refine ⟨prefixOnes k w₀, ?_⟩
  intro heq
  unfold commGen at heq
  rw [iterMap_cylShift] at heq
  have h1 : iterMap thompsonX0 m w₀ = w₀ := prefixOnes_inj k heq
  rw [iterMap_thompsonX0_step] at h1
  have h2 := congrFun h1 1
  simp only [w₀, decide_eq_decide] at h2
  have hge : m + 1 ≤ 1 := h2.mpr (Nat.le_refl 1)
  omega

private theorem leafCount_eq_caretCount_succ (T : BinTree) : leafCount T = caretCount T + 1 := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr =>
    unfold leafCount caretCount
    omega

private theorem leafCount_pos (T : BinTree) : 0 < leafCount T := by
  rw [leafCount_eq_caretCount_succ]
  omega

private theorem signedEdgeSum_zero (P : TreePair) : signedEdgeSum P = 0 := by
  unfold signedEdgeSum
  have h1 := leafCount_eq_caretCount_succ P.top
  have h2 := leafCount_eq_caretCount_succ P.bot
  have hb := P.balanced
  omega

private theorem leafCount_expandLeaf (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    leafCount (expandLeaf T i) = leafCount T + 1 := by
  induction T generalizing i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ k => simp [leafCount] at hi
  | node l r ihl ihr =>
    unfold expandLeaf
    if h : i < leafCount l then
      simp only [h, ↓reduceIte, leafCount]
      rw [ihl i h]
      omega
    else
      simp only [h, ↓reduceIte, leafCount]
      have hr : i - leafCount l < leafCount r := by simp [leafCount] at hi; omega
      rw [ihr (i - leafCount l) hr]
      omega

private theorem leftDepth_expandLeaf (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    leftDepth (expandLeaf T i) = if i = 0 then leftDepth T + 1 else leftDepth T := by
  induction T generalizing i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ k => simp [leafCount] at hi
  | node l r ihl _ =>
    unfold expandLeaf
    if h : i < leafCount l then
      simp only [h, ↓reduceIte, leftDepth]
      rw [ihl i h]
      if h0 : i = 0 then
        simp only [h0, ↓reduceIte]; omega
      else
        simp only [h0, ↓reduceIte]
    else
      have hpos := leafCount_pos l
      have h0 : i ≠ 0 := by omega
      simp only [h, h0, ↓reduceIte, leftDepth]

private theorem rightDepth_expandLeaf (T : BinTree) (i : Nat) (hi : i < leafCount T) :
    rightDepth (expandLeaf T i) =
      if i + 1 = leafCount T then rightDepth T + 1 else rightDepth T := by
  induction T generalizing i with
  | leaf =>
    cases i with
    | zero => rfl
    | succ k => simp [leafCount] at hi
  | node l r _ ihr =>
    unfold expandLeaf
    if h : i < leafCount l then
      have hpos := leafCount_pos r
      have hne : i + 1 ≠ leafCount (BinTree.node l r) := by simp [leafCount]; omega
      simp only [h, hne, ↓reduceIte, rightDepth]
    else
      have hr : i - leafCount l < leafCount r := by simp [leafCount] at hi; omega
      simp only [h, ↓reduceIte, rightDepth]
      rw [ihr (i - leafCount l) hr]
      have hiff : i - leafCount l + 1 = leafCount r ↔ i + 1 = leafCount (BinTree.node l r) := by
        simp [leafCount]; omega
      if heq : i - leafCount l + 1 = leafCount r then
        have heq' := hiff.mp heq
        simp only [heq, heq', ↓reduceIte]; omega
      else
        have heq' : i + 1 ≠ leafCount (BinTree.node l r) := fun e => heq (hiff.mpr e)
        simp only [heq, heq', ↓reduceIte]

private theorem depthList_length (T : BinTree) : (depthList T).length = leafCount T := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr =>
    simp [depthList, leafCount, ihl, ihr]

private theorem getD_append {α : Type} (l₁ l₂ : List α) (j : Nat) (d : α) :
    (l₁ ++ l₂).getD j d = if j < l₁.length then l₁.getD j d else l₂.getD (j - l₁.length) d := by
  induction l₁ generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
      rw [ih j']
      if h : j' < t.length then
        have h' : j' + 1 < t.length + 1 := by omega
        simp [h, h']
      else
        have h' : ¬ (j' + 1 < t.length + 1) := by omega
        have hsub : j' + 1 - (t.length + 1) = j' - t.length := by omega
        simp [h, h', hsub]

private theorem getD_map_succ (l : List Nat) (j : Nat) :
    (l.map (· + 1)).getD j 0 = if j < l.length then l.getD j 0 + 1 else 0 := by
  induction l generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j' =>
      simp only [List.map_cons, List.getD_cons_succ, List.length_cons]
      rw [ih j']
      if h : j' < t.length then
        have h' : j' + 1 < t.length + 1 := by omega
        simp [h, h']
      else
        have h' : ¬ (j' + 1 < t.length + 1) := by omega
        simp [h, h']

private theorem depthList_expandLeaf_getD (T : BinTree) (i j : Nat) (hi : i < leafCount T) :
    (depthList (expandLeaf T i)).getD j 0 =
      if j < i then (depthList T).getD j 0
      else if j = i ∨ j = i + 1 then (depthList T).getD i 0 + 1
      else (depthList T).getD (j - 1) 0 := by
  induction T generalizing i j with
  | leaf =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ j'' => simp [expandLeaf, depthList]
    | succ k => simp [leafCount] at hi
  | node l r ihl ihr =>
    unfold expandLeaf
    if h : i < leafCount l then
      simp only [h, ↓reduceIte, depthList]
      rw [getD_append, List.length_map, depthList_length, leafCount_expandLeaf l i h]
      if hj : j < leafCount l + 1 then
        simp only [hj, ↓reduceIte]
        rw [getD_map_succ, depthList_length, leafCount_expandLeaf l i h]
        simp only [hj, ↓reduceIte]
        rw [ihl i j h]
        if hji : j < i then
          have hjl : j < leafCount l := by omega
          simp only [hji, ↓reduceIte]
          rw [getD_append, List.length_map, depthList_length]
          simp only [hjl, ↓reduceIte]
          rw [getD_map_succ, depthList_length]
          simp [hjl]
        else if hjeq : j = i ∨ j = i + 1 then
          simp only [hji, hjeq, ↓reduceIte]
          rw [getD_append, List.length_map, depthList_length]
          simp only [h, ↓reduceIte]
          rw [getD_map_succ, depthList_length]
          simp [h]
        else
          have hj1l : j - 1 < leafCount l := by omega
          simp only [hji, hjeq, ↓reduceIte]
          rw [getD_append, List.length_map, depthList_length]
          simp only [hj1l, ↓reduceIte]
          rw [getD_map_succ, depthList_length]
          simp [hj1l]
      else
        have hji : ¬ (j < i) := by omega
        have hjeq : ¬ (j = i ∨ j = i + 1) := by omega
        have hj1l : ¬ (j - 1 < leafCount l) := by omega
        have hsub : j - (leafCount l + 1) = j - 1 - leafCount l := by omega
        simp only [hj, hji, hjeq, ↓reduceIte, hsub]
        rw [getD_append, List.length_map, depthList_length]
        simp only [hj1l, ↓reduceIte]
    else
      have hr : i - leafCount l < leafCount r := by simp [leafCount] at hi; omega
      simp only [h, ↓reduceIte, depthList]
      rw [getD_append, List.length_map, depthList_length]
      if hj : j < leafCount l then
        have hji : j < i := by omega
        simp only [hj, hji, ↓reduceIte]
        rw [getD_append, List.length_map, depthList_length]
        simp only [hj, ↓reduceIte]
      else
        simp only [hj, ↓reduceIte]
        rw [getD_map_succ, depthList_length, leafCount_expandLeaf r (i - leafCount l) hr]
        if hjr : j - leafCount l < leafCount r + 1 then
          simp only [hjr, ↓reduceIte]
          rw [ihr (i - leafCount l) (j - leafCount l) hr]
          if hji : j < i then
            have hjil : j - leafCount l < i - leafCount l := by omega
            have hjr' : j - leafCount l < leafCount r := by omega
            simp only [hji, hjil, ↓reduceIte]
            rw [getD_append, List.length_map, depthList_length]
            simp only [hj, ↓reduceIte]
            rw [getD_map_succ, depthList_length]
            simp [hjr']
          else if hjeq : j = i ∨ j = i + 1 then
            have hjil : ¬ (j - leafCount l < i - leafCount l) := by omega
            have hjeql : j - leafCount l = i - leafCount l ∨ j - leafCount l = i - leafCount l + 1 := by omega
            simp only [hji, hjeq, hjil, hjeql, ↓reduceIte]
            rw [getD_append, List.length_map, depthList_length]
            simp only [h, ↓reduceIte]
            rw [getD_map_succ, depthList_length]
            simp [hr]
          else
            have hjil : ¬ (j - leafCount l < i - leafCount l) := by omega
            have hjeql : ¬ (j - leafCount l = i - leafCount l ∨ j - leafCount l = i - leafCount l + 1) := by omega
            have hj1l : ¬ (j - 1 < leafCount l) := by omega
            have hj1r : j - 1 - leafCount l < leafCount r := by omega
            have hsub : j - leafCount l - 1 = j - 1 - leafCount l := by omega
            simp only [hji, hjeq, hjil, hjeql, ↓reduceIte, hsub]
            rw [getD_append, List.length_map, depthList_length]
            simp only [hj1l, ↓reduceIte]
            rw [getD_map_succ, depthList_length]
            simp [hj1r]
        else
          have hji : ¬ (j < i) := by omega
          have hjeq : ¬ (j = i ∨ j = i + 1) := by omega
          have hj1l : ¬ (j - 1 < leafCount l) := by omega
          have hj1r : ¬ (j - 1 - leafCount l < leafCount r) := by omega
          simp only [hjr, hji, hjeq, ↓reduceIte]
          rw [getD_append, List.length_map, depthList_length]
          simp only [hj1l, ↓reduceIte]
          rw [getD_map_succ, depthList_length]
          simp [hj1r]

private def leftComb : Nat → BinTree
  | 0 => BinTree.leaf
  | k + 1 => BinTree.node (leftComb k) BinTree.leaf

private def rightComb : Nat → BinTree
  | 0 => BinTree.leaf
  | k + 1 => BinTree.node BinTree.leaf (rightComb k)

private theorem leafCount_leftComb (k : Nat) : leafCount (leftComb k) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [leftComb, leafCount, ih]

private theorem leftDepth_leftComb (k : Nat) : leftDepth (leftComb k) = k := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [leftComb, leftDepth, ih]; omega

private theorem leafCount_rightComb (k : Nat) : leafCount (rightComb k) = k + 1 := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [rightComb, leafCount, ih]; omega

private theorem rightDepth_rightComb (k : Nat) : rightDepth (rightComb k) = k := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [rightComb, rightDepth, ih]; omega

private def midTree (l m r : Nat) : BinTree :=
  BinTree.node (BinTree.node (leftComb l) (rightComb m)) (rightComb r)

private theorem slopes_surjective (a b : Int) :
    ∃ P : TreePair, leftSlope P = a ∧ rightSlope P = b := by
  let l₁ := a.toNat
  let l₂ := (-a).toNat
  let r₁ := b.toNat
  let r₂ := (-b).toNat
  let m₁ := l₂ + r₂
  let m₂ := l₁ + r₁
  have hbal : leafCount (midTree l₁ m₁ r₁) = leafCount (midTree l₂ m₂ r₂) := by
    simp only [midTree, leafCount, leafCount_leftComb, leafCount_rightComb]
    omega
  refine ⟨⟨midTree l₁ m₁ r₁, midTree l₂ m₂ r₂, hbal⟩, ?_, ?_⟩
  · unfold leftSlope
    simp only [midTree, leftDepth, leftDepth_leftComb]
    omega
  · unfold rightSlope
    simp only [midTree, rightDepth, rightDepth_rightComb]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_389746.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thompsonXInv_thompsonX
  · exact thompsonX_thompsonXInv
  · exact thompson_rel
  · exact thompson_non_abelian
  · exact embedLeft_embedRight_comm
  · intro n w; rfl
  · exact commGen_comm
  · exact commGen_inf_order
  · exact leafCount_eq_caretCount_succ
  · exact signedEdgeSum_zero
  · intro P i hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact leafCount_expandLeaf P.top i hi
    · unfold leftSlope stabilize
      simp only
      rw [leftDepth_expandLeaf P.top i hi, leftDepth_expandLeaf P.bot i (P.balanced ▸ hi)]
      if h0 : i = 0 then
        simp only [h0, ↓reduceIte]; omega
      else
        simp only [h0, ↓reduceIte]
    · unfold rightSlope stabilize
      simp only
      rw [rightDepth_expandLeaf P.top i hi, rightDepth_expandLeaf P.bot i (P.balanced ▸ hi), P.balanced]
      if hlast : i + 1 = leafCount P.bot then
        simp only [hlast, ↓reduceIte]; omega
      else
        simp only [hlast, ↓reduceIte]
    · intro halign j
      unfold stabilize
      simp only
      rw [depthList_expandLeaf_getD P.top i j hi,
          depthList_expandLeaf_getD P.bot i j (P.balanced ▸ hi)]
      if hji : j < i then
        simp only [hji, ↓reduceIte]
        exact halign j
      else if hjeq : j = i ∨ j = i + 1 then
        simp only [hji, hjeq, ↓reduceIte]
        have hi_al := halign i
        omega
      else
        simp only [hji, hjeq, ↓reduceIte]
        exact halign (j - 1)
  · exact slopes_surjective
