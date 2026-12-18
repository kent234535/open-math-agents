import OMAStatements.S_mo_406067

namespace OMA.S_mo_406067

/-! ## Section 1: Finite Tuple Encoding and Generic Word-Simulation Reduction -/

private def decodeTuple (n : Nat) (hn : 0 < n) : (m : Nat) → Fin (n ^ m) → Fin m → Fin n
  | 0, _, i => Fin.elim0 i
  | m + 1, code, i =>
      if h : i.val < m then
        decodeTuple n hn m ⟨code.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq code.isLt (by rw [Nat.pow_succ, Nat.mul_comm]))⟩ ⟨i.val, h⟩
      else
        ⟨code.val % n, Nat.mod_lt _ hn⟩

private def encodeTuple (n : Nat) (hn : 0 < n) : (m : Nat) → (Fin m → Fin n) → Fin (n ^ m)
  | 0, _ => ⟨0, by simp⟩
  | m + 1, f =>
      let prev := encodeTuple n hn m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let last := f ⟨m, Nat.lt_succ_self m⟩
      ⟨prev.val * n + last.val, by
        rw [Nat.pow_succ]
        have h1 : prev.val + 1 ≤ n ^ m := prev.isLt
        have h2 : (prev.val + 1) * n ≤ n ^ m * n := Nat.mul_le_mul_right n h1
        have h3 : prev.val * n + n = (prev.val + 1) * n := by rw [Nat.succ_mul]
        omega⟩

private lemma decodeTuple_encodeTuple (n : Nat) (hn : 0 < n) :
    ∀ (m : Nat) (f : Fin m → Fin n) (i : Fin m),
      decodeTuple n hn m (encodeTuple n hn m f) i = f i
  | 0, _, i => Fin.elim0 i
  | m + 1, f, i => by
      simp only [decodeTuple, encodeTuple]
      split
      · next h =>
          have hdiv : ((encodeTuple n hn m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * n +
              (f ⟨m, Nat.lt_succ_self m⟩).val) / n =
              (encodeTuple n hn m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (f ⟨m, Nat.lt_succ_self m⟩).isLt, Nat.add_zero]
          have hlt' : ((encodeTuple n hn m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * n +
              (f ⟨m, Nat.lt_succ_self m⟩).val) / n < n ^ m := by
            rw [hdiv]; exact (encodeTuple n hn m _).isLt
          have hfin : (⟨((encodeTuple n hn m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * n +
              (f ⟨m, Nat.lt_succ_self m⟩).val) / n, hlt'⟩ : Fin (n ^ m)) =
              encodeTuple n hn m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := Fin.ext hdiv
          rw [hfin, decodeTuple_encodeTuple n hn m]
      · next h =>
          have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.val = m; have := i.isLt; omega)
          subst hi
          apply Fin.ext
          simp only
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f ⟨m, Nat.lt_succ_self m⟩).isLt]

private def allFin (m : Nat) (p : Fin m → Bool) : Bool :=
  (List.finRange m).all p

private lemma allFin_eq_true {m : Nat} {p : Fin m → Bool} :
    allFin m p = true ↔ ∀ i : Fin m, p i = true := by
  simp only [allFin, List.all_eq_true, List.mem_finRange, true_implies]

private def anyFin (m : Nat) (p : Fin m → Bool) : Bool :=
  (List.finRange m).any p

private lemma anyFin_eq_true {m : Nat} {p : Fin m → Bool} :
    anyFin m p = true ↔ ∃ i : Fin m, p i = true := by
  simp only [anyFin, List.any_eq_true, List.mem_finRange, true_and]

private def maxWordLen {k M : Nat} (W : Fin M → List (Fin k)) : Nat :=
  (List.finRange M).foldl (fun acc j => max acc (W j).length) 0

private lemma le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat), a ≤ l.foldl (fun acc x => max acc (f x)) a
  | [], _ => Nat.le_refl _
  | x :: xs, a =>
      Nat.le_trans (Nat.le_max_left a (f x)) (le_foldl_max f xs (max a (f x)))

private lemma mem_le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a : Nat) (x : α), x ∈ l → f x ≤ l.foldl (fun acc y => max acc (f y)) a
  | [], _, _, h => nomatch h
  | y :: ys, a, x, h => by
      cases h with
      | head => exact Nat.le_trans (Nat.le_max_right a (f y)) (le_foldl_max f ys _)
      | tail _ hmem => exact mem_le_foldl_max f ys (max a (f y)) x hmem

private lemma word_length_le_max {k M : Nat} (W : Fin M → List (Fin k)) (j : Fin M) :
    (W j).length ≤ maxWordLen W :=
  mem_le_foldl_max (fun j => (W j).length) (List.finRange M) 0 j (List.mem_finRange j)

private lemma list_getElem?_drop {α : Type} :
    ∀ (l : List α) (s : Nat) (a : α), l[s]? = some a → l.drop s = a :: l.drop (s + 1)
  | [], _, _, h => by simp at h
  | x :: xs, 0, a, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
  | _ :: xs, s + 1, a, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.drop_succ_cons]
      exact list_getElem?_drop xs s a h

private lemma evalWord_cons {k : Nat} (G : FGGenGroup k) (a : Fin k) (rest : List (Fin k)) :
    evalWord G (a :: rest) = G.mul (G.gen a) (evalWord G rest) := rfl

/-- Master constructive reduction: a finite system of word-offset constraints on `G`
reduces computably to a `DominoInstance kG` on `G`. -/
private def reduceWordSystem {kG M : Nat} (W : Fin M → List (Fin kG))
    (n : Nat) (ok : Fin M → Fin n → Fin n → Bool) : DominoInstance kG :=
  if hn : 0 < n then
    if hk : 0 < kG then
      let L := maxWordLen W
      let S := 1 + M * (L + 1)
      let baseSlot : Fin S := ⟨0, by omega⟩
      let wordSlot : (j : Fin M) → (s : Fin (L + 1)) → Fin S := fun j s =>
        ⟨1 + j.val * (L + 1) + s.val, by
          have hj : j.val + 1 ≤ M := j.isLt
          have h1 : (j.val + 1) * (L + 1) ≤ M * (L + 1) := Nat.mul_le_mul_right (L + 1) hj
          have h2 : j.val * (L + 1) + (L + 1) = (j.val + 1) * (L + 1) := by rw [Nat.succ_mul]
          have hs : s.val < L + 1 := s.isLt
          omega⟩
      let isGood : Fin (n ^ S) → Bool := fun t =>
        let f := decodeTuple n hn S t
        allFin M fun j =>
          let endIdx : Fin (L + 1) := ⟨(W j).length, Nat.lt_succ_of_le (word_length_le_max W j)⟩
          let zeroIdx : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
          decide (f (wordSlot j endIdx) = f baseSlot) &&
          ok j (f baseSlot) (f (wordSlot j zeroIdx))
      let shiftOk : Fin kG → Fin (n ^ S) → Fin (n ^ S) → Bool := fun a t₁ t₂ =>
        let f₁ := decodeTuple n hn S t₁
        let f₂ := decodeTuple n hn S t₂
        allFin M fun j =>
          allFin (L + 1) fun s =>
            if hs : s.val < (W j).length then
              match (W j)[s.val]? with
              | some b =>
                  if b = a then
                    let s' : Fin (L + 1) := ⟨s.val + 1, by
                      have := word_length_le_max W j; omega⟩
                    decide (f₁ (wordSlot j s) = f₂ (wordSlot j s'))
                  else true
              | none => true
            else true
      ⟨n ^ S, fun a t₁ t₂ => isGood t₁ && isGood t₂ && shiftOk a t₁ t₂⟩
    else
      if anyFin n (fun x => allFin M (fun j => ok j x x)) then
        ⟨1, fun _ _ _ => true⟩
      else
        ⟨0, fun _ _ _ => false⟩
  else
    ⟨0, fun _ _ _ => false⟩

private lemma reduceWordSystem_iff {kG M : Nat} (G : FGGenGroup kG)
    (W : Fin M → List (Fin kG)) (n : Nat) (ok : Fin M → Fin n → Fin n → Bool) :
    (∃ c : G.Carrier → Fin n, ∀ (g : G.Carrier) (j : Fin M),
      ok j (c g) (c (G.mul g (evalWord G (W j)))) = true) ↔
    Tileable G (reduceWordSystem W n ok) := by
  unfold reduceWordSystem
  split
  · next hn =>
      split
      · next hk =>
          dsimp only
          let L := maxWordLen W
          let S := 1 + M * (L + 1)
          let baseSlot : Fin S := ⟨0, by omega⟩
          let wordSlot : (j : Fin M) → (s : Fin (L + 1)) → Fin S := fun j s =>
            ⟨1 + j.val * (L + 1) + s.val, by
              have hj : j.val + 1 ≤ M := j.isLt
              have h1 : (j.val + 1) * (L + 1) ≤ M * (L + 1) := Nat.mul_le_mul_right (L + 1) hj
              have h2 : j.val * (L + 1) + (L + 1) = (j.val + 1) * (L + 1) := by rw [Nat.succ_mul]
              have hs : s.val < L + 1 := s.isLt
              omega⟩
          constructor
          · rintro ⟨c, hc⟩
            let slotVal : G.Carrier → Fin S → Fin n := fun g idx =>
              if h0 : idx.val = 0 then c g
              else
                let q := (idx.val - 1) / (L + 1)
                let r := (idx.val - 1) % (L + 1)
                if hq : q < M then
                  c (G.mul g (evalWord G ((W ⟨q, hq⟩).drop r)))
                else c g
            have hbase : ∀ g, slotVal g baseSlot = c g := fun g => by
              simp [slotVal, baseSlot]
            have hword : ∀ g (j : Fin M) (s : Fin (L + 1)),
                slotVal g (wordSlot j s) = c (G.mul g (evalWord G ((W j).drop s.val))) := by
              intro g j s
              simp only [slotVal, wordSlot]
              have hne : 1 + j.val * (L + 1) + s.val ≠ 0 := by omega
              rw [dif_neg hne]
              have hsub : 1 + j.val * (L + 1) + s.val - 1 = j.val * (L + 1) + s.val := by omega
              have hdiv : (1 + j.val * (L + 1) + s.val - 1) / (L + 1) = j.val := by
                rw [hsub, Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ L),
                    Nat.div_eq_of_lt s.isLt, Nat.add_zero]
              have hmod : (1 + j.val * (L + 1) + s.val - 1) % (L + 1) = s.val := by
                rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
              have hq : (1 + j.val * (L + 1) + s.val - 1) / (L + 1) < M := by
                rw [hdiv]; exact j.isLt
              rw [dif_pos hq]
              have hfin : (⟨(1 + j.val * (L + 1) + s.val - 1) / (L + 1), hq⟩ : Fin M) = j :=
                Fin.ext hdiv
              rw [hfin, hmod]
            refine ⟨fun g => encodeTuple n hn S (slotVal g), fun g a => ?_⟩
            simp only [Bool.and_eq_true]
            have hgood : ∀ x : G.Carrier,
                (allFin M fun j =>
                  decide (decodeTuple n hn S (encodeTuple n hn S (slotVal x))
                    (wordSlot j ⟨(W j).length, Nat.lt_succ_of_le (word_length_le_max W j)⟩) =
                    decodeTuple n hn S (encodeTuple n hn S (slotVal x)) baseSlot) &&
                  ok j (decodeTuple n hn S (encodeTuple n hn S (slotVal x)) baseSlot)
                    (decodeTuple n hn S (encodeTuple n hn S (slotVal x))
                      (wordSlot j ⟨0, Nat.zero_lt_succ L⟩))) = true := by
              intro x
              rw [allFin_eq_true]
              intro j
              simp only [Bool.and_eq_true, decodeTuple_encodeTuple, hbase, hword, decide_eq_true_eq]
              constructor
              · simp [List.drop_length, evalWord, G.mul_one]
              · simp only [List.drop_zero]
                exact hc x j
            refine ⟨⟨hgood g, hgood (G.mul g (G.gen a))⟩, ?_⟩
            rw [allFin_eq_true]
            intro j
            rw [allFin_eq_true]
            intro s
            split
            · next hs =>
                cases hget : (W j)[s.val]? with
                | none => rfl
                | some b =>
                    change (if b = a then _ else true) = true
                    by_cases hba : b = a
                    · rw [if_pos hba]
                      subst hba
                      rw [decide_eq_true_eq]
                      have hdrop := list_getElem?_drop (W j) s.val b hget
                      change decodeTuple n hn S (encodeTuple n hn S (slotVal g)) (wordSlot j s) =
                        decodeTuple n hn S (encodeTuple n hn S (slotVal (G.mul g (G.gen b))))
                          (wordSlot j ⟨s.val + 1, by have := word_length_le_max W j; omega⟩)
                      rw [decodeTuple_encodeTuple, decodeTuple_encodeTuple, hword, hword]
                      simp only
                      rw [hdrop, evalWord_cons, G.mul_assoc]
                    · rw [if_neg hba]
            · rfl
          · rintro ⟨c', hc'⟩
            let c : G.Carrier → Fin n := fun g => decodeTuple n hn S (c' g) baseSlot
            have hgood : ∀ g : G.Carrier, ∀ j : Fin M,
                decodeTuple n hn S (c' g) (wordSlot j ⟨(W j).length, Nat.lt_succ_of_le (word_length_le_max W j)⟩) = c g ∧
                ok j (c g) (decodeTuple n hn S (c' g) (wordSlot j ⟨0, Nat.zero_lt_succ L⟩)) = true := by
              intro g j
              have hstep := hc' g ⟨0, hk⟩
              simp only [Bool.and_eq_true] at hstep
              have hg := allFin_eq_true.mp hstep.1.1 j
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
              exact hg
            have hshift : ∀ (g : G.Carrier) (a : Fin kG) (j : Fin M) (s : Fin (L + 1))
                (hs : s.val < (W j).length),
                (W j)[s.val]? = some a →
                decodeTuple n hn S (c' g) (wordSlot j s) =
                  decodeTuple n hn S (c' (G.mul g (G.gen a)))
                    (wordSlot j ⟨s.val + 1, by have := word_length_le_max W j; omega⟩) := by
              intro g a j s hs hget
              have hstep := hc' g a
              simp only [Bool.and_eq_true] at hstep
              have h1 := allFin_eq_true.mp (allFin_eq_true.mp hstep.2 j) s
              rw [dif_pos hs, hget] at h1
              simp only [↓reduceIte, decide_eq_true_eq] at h1
              exact h1
            have hdrop_eq : ∀ (j : Fin M) (k : Nat) (hklen : k ≤ (W j).length) (g : G.Carrier),
                decodeTuple n hn S (c' g)
                  (wordSlot j ⟨(W j).length - k, by have := word_length_le_max W j; omega⟩) =
                c (G.mul g (evalWord G ((W j).drop ((W j).length - k)))) := by
              intro j k
              induction k with
              | zero =>
                  intro _ g
                  simp only [Nat.sub_zero, List.drop_length, evalWord, G.mul_one]
                  exact (hgood g j).1
              | succ k ih =>
                  intro hklen g
                  let sVal := (W j).length - (k + 1)
                  have hsLt : sVal < (W j).length := by omega
                  have hsLe : sVal + 1 = (W j).length - k := by omega
                  let a : Fin kG := (W j)[sVal]'hsLt
                  have hget : (W j)[sVal]? = some a := List.getElem?_eq_getElem hsLt
                  have hdrop := list_getElem?_drop (W j) sVal a hget
                  have h1 := hshift g a j ⟨sVal, by have := word_length_le_max W j; omega⟩ hsLt hget
                  have h2 := ih (by omega) (G.mul g (G.gen a))
                  have hfin : (⟨sVal + 1, by have := word_length_le_max W j; omega⟩ : Fin (L + 1)) =
                      ⟨(W j).length - k, by have := word_length_le_max W j; omega⟩ := Fin.ext hsLe
                  rw [hfin] at h1
                  rw [h1, h2, hdrop, evalWord_cons, ← G.mul_assoc, hsLe]
            refine ⟨c, fun g j => ?_⟩
            have h0 := hdrop_eq j (W j).length (Nat.le_refl _) g
            have hsub0 : (W j).length - (W j).length = 0 := Nat.sub_self _
            have hfin0 : (⟨(W j).length - (W j).length, by have := word_length_le_max W j; omega⟩ : Fin (L + 1)) =
                ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext hsub0
            rw [hfin0, hsub0, List.drop_zero] at h0
            have hok := (hgood g j).2
            rw [h0] at hok
            exact hok
      · next hk =>
          have hk0 : kG = 0 := by omega
          subst hk0
          have hW : ∀ j : Fin M, W j = [] := fun j => by
            cases h : W j with
            | nil => rfl
            | cons a _ => exact Fin.elim0 a
          split
          · next hEx =>
              rw [anyFin_eq_true] at hEx
              obtain ⟨x, hx⟩ := hEx
              rw [allFin_eq_true] at hx
              constructor
              · intro _
                exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ i => Fin.elim0 i⟩
              · intro _
                refine ⟨fun _ => x, fun g j => ?_⟩
                rw [hW j, evalWord, G.mul_one]
                exact hx j
          · next hNo =>
              constructor
              · rintro ⟨c, hc⟩
                exfalso
                apply hNo
                rw [anyFin_eq_true]
                refine ⟨c G.one, allFin_eq_true.mpr fun j => ?_⟩
                have hj := hc G.one j
                rw [hW j, evalWord, G.mul_one] at hj
                exact hj
              · rintro ⟨c, _⟩
                exact Fin.elim0 (c G.one)
  · next hn =>
      have hn0 : n = 0 := by omega
      subst hn0
      constructor
      · rintro ⟨c, _⟩
        exact Fin.elim0 (c G.one)
      · rintro ⟨c, _⟩
        exact Fin.elim0 (c G.one)

/-! ## Section 2: Subgroup Transfer and Finite-Index Equivalence -/

private lemma subgroup_transfer {kH kG : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG)
    (T : SubgroupTransversal H G) :
    ∃ reduce : DominoInstance kH → DominoInstance kG,
      ∀ D : DominoInstance kH, Tileable H D ↔ Tileable G (reduce D) := by
  refine ⟨fun D => reduceWordSystem T.genWord D.numTiles D.compat, fun D => ?_⟩
  rw [← reduceWordSystem_iff G T.genWord D.numTiles D.compat]
  constructor
  · rintro ⟨cH, hcH⟩
    refine ⟨fun g => cH (T.proj g), fun g j => ?_⟩
    dsimp only
    rw [T.genWord_spec j, T.proj_mul_emb]
    exact hcH (T.proj g) j
  · rintro ⟨cG, hcG⟩
    refine ⟨fun h => cG (T.emb h), fun h j => ?_⟩
    have hj := hcG (T.emb h) j
    rw [T.genWord_spec j, ← T.emb_mul] at hj
    exact hj

private lemma finite_index_transfer {kH kG d : Nat} (H : FGGenGroup kH) (G : FGGenGroup kG)
    (F : FiniteIndexDecomp H G d) :
    ∃ reduce : DominoInstance kG → DominoInstance kH,
      ∀ D : DominoInstance kG, Tileable G D ↔ Tileable H (reduce D) := by
  let pairFst : Fin (d * kG) → Fin d := fun p =>
    ⟨p.val / kG, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm d kG))⟩
  let pairSnd : Fin (d * kG) → Fin kG := fun p =>
    have hk : 0 < kG := by
      cases kG with
      | zero => simp at p; exact Fin.elim0 p
      | succ _ => exact Nat.zero_lt_succ _
    ⟨p.val % kG, Nat.mod_lt _ hk⟩
  let W : Fin (d * kG) → List (Fin kH) := fun p => F.schreierWord (pairFst p) (pairSnd p)
  let reduce : DominoInstance kG → DominoInstance kH := fun D =>
    if hn : 0 < D.numTiles then
      let ok : Fin (d * kG) → Fin (D.numTiles ^ d) → Fin (D.numTiles ^ d) → Bool := fun p v₁ v₂ =>
        let r := pairFst p
        let i := pairSnd p
        let r' := F.coset (G.mul (F.rep r) (G.gen i))
        D.compat i (decodeTuple D.numTiles hn d v₁ r) (decodeTuple D.numTiles hn d v₂ r')
      reduceWordSystem W (D.numTiles ^ d) ok
    else
      ⟨0, fun _ _ _ => false⟩
  refine ⟨reduce, fun D => ?_⟩
  dsimp only [reduce]
  split
  · next hn =>
      let ok : Fin (d * kG) → Fin (D.numTiles ^ d) → Fin (D.numTiles ^ d) → Bool := fun p v₁ v₂ =>
        let r := pairFst p
        let i := pairSnd p
        let r' := F.coset (G.mul (F.rep r) (G.gen i))
        D.compat i (decodeTuple D.numTiles hn d v₁ r) (decodeTuple D.numTiles hn d v₂ r')
      rw [← reduceWordSystem_iff H W (D.numTiles ^ d) ok]
      constructor
      · rintro ⟨cG, hcG⟩
        let cH : H.Carrier → Fin (D.numTiles ^ d) := fun h =>
          encodeTuple D.numTiles hn d (fun r => cG (G.mul (F.emb h) (F.rep r)))
        refine ⟨cH, fun h p => ?_⟩
        dsimp only [ok, cH]
        rw [decodeTuple_encodeTuple, decodeTuple_encodeTuple]
        let r := pairFst p
        let i := pairSnd p
        have hstep : G.mul (G.mul (F.emb h) (F.rep r)) (G.gen i) =
            G.mul (F.emb (H.mul h (evalWord H (W p)))) (F.rep (F.coset (G.mul (F.rep r) (G.gen i)))) := by
          rw [G.mul_assoc, F.emb_mul, G.mul_assoc]
          congr 1
          dsimp only [W]
          rw [F.schreierWord_spec r i, F.decomp]
        rw [← hstep]
        exact hcG (G.mul (F.emb h) (F.rep r)) i
      · rintro ⟨cH, hcH⟩
        let cG : G.Carrier → Fin D.numTiles := fun g =>
          decodeTuple D.numTiles hn d (cH (F.hpart g)) (F.coset g)
        refine ⟨cG, fun g i => ?_⟩
        dsimp only [cG]
        have hk : 0 < kG := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
        let r := F.coset g
        let p : Fin (d * kG) := ⟨r.val * kG + i.val, by
          have hr : r.val + 1 ≤ d := r.isLt
          have h1 : (r.val + 1) * kG ≤ d * kG := Nat.mul_le_mul_right kG hr
          have h2 : r.val * kG + kG = (r.val + 1) * kG := by rw [Nat.succ_mul]
          omega⟩
        have hpf : pairFst p = r := Fin.ext (by
          dsimp only [pairFst, p]
          rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt, Nat.add_zero])
        have hps : pairSnd p = i := Fin.ext (by
          dsimp only [pairSnd, p]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])
        have hp := hcH (F.hpart g) p
        have hdecomp : G.mul g (G.gen i) = G.mul (F.emb (F.hpart g)) (G.mul (F.rep r) (G.gen i)) := by
          rw [← G.mul_assoc, F.decomp]
        have hcos : F.coset (G.mul g (G.gen i)) = F.coset (G.mul (F.rep r) (G.gen i)) := by
          rw [hdecomp, F.coset_mul]
        have hhpart : F.hpart (G.mul g (G.gen i)) = H.mul (F.hpart g) (evalWord H (W p)) := by
          rw [hdecomp, F.hpart_mul]
          congr 1
          dsimp only [W]
          rw [hpf, hps, F.schreierWord_spec]
        rw [hhpart, hcos]
        dsimp only [ok] at hp; simpa only [hpf, hps] using hp
  · next hn =>
      have hn0 : D.numTiles = 0 := by omega
      constructor
      · rintro ⟨c, _⟩
        exact Fin.elim0 (hn0 ▸ c G.one)
      · rintro ⟨c, _⟩
        exact Fin.elim0 (c H.one)

/-! ## Section 3: Concrete Genus-2 Surface Group `Σ₂` and Index-`n` Coverings -/

private lemma invSurfGen_invol (i : Fin 8) : invSurfGen (invSurfGen i) = i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private def invWord8 (w : List (Fin 8)) : List (Fin 8) :=
  (w.map invSurfGen).reverse

private lemma invWord8_append (u v : List (Fin 8)) :
    invWord8 (u ++ v) = invWord8 v ++ invWord8 u := by
  simp [invWord8]

private lemma surf2Eq_append_left (w : List (Fin 8)) {u v : List (Fin 8)} (h : Surf2Eq u v) :
    Surf2Eq (w ++ u) (w ++ v) := by
  induction h with
  | refl _ => exact Surf2Eq.refl _
  | step hs =>
      cases hs with
      | cancel a b i =>
          have h1 : w ++ (a ++ [i, invSurfGen i] ++ b) = (w ++ a) ++ [i, invSurfGen i] ++ b := by
            simp [List.append_assoc]
          have h2 : w ++ (a ++ b) = (w ++ a) ++ b := by simp [List.append_assoc]
          rw [h1, h2]
          exact Surf2Eq.step (Surf2Step.cancel (w ++ a) b i)
      | relator a b =>
          have h1 : w ++ (a ++ surf2Relator ++ b) = (w ++ a) ++ surf2Relator ++ b := by
            simp [List.append_assoc]
          have h2 : w ++ (a ++ b) = (w ++ a) ++ b := by simp [List.append_assoc]
          rw [h1, h2]
          exact Surf2Eq.step (Surf2Step.relator (w ++ a) b)
  | symm _ ih => exact Surf2Eq.symm ih
  | trans _ _ ih₁ ih₂ => exact Surf2Eq.trans ih₁ ih₂

private lemma surf2Eq_append_right {u v : List (Fin 8)} (w : List (Fin 8)) (h : Surf2Eq u v) :
    Surf2Eq (u ++ w) (v ++ w) := by
  induction h with
  | refl _ => exact Surf2Eq.refl _
  | step hs =>
      cases hs with
      | cancel a b i =>
          have h1 : (a ++ [i, invSurfGen i] ++ b) ++ w = a ++ [i, invSurfGen i] ++ (b ++ w) := by
            simp [List.append_assoc]
          have h2 : (a ++ b) ++ w = a ++ (b ++ w) := by simp [List.append_assoc]
          rw [h1, h2]
          exact Surf2Eq.step (Surf2Step.cancel a (b ++ w) i)
      | relator a b =>
          have h1 : (a ++ surf2Relator ++ b) ++ w = a ++ surf2Relator ++ (b ++ w) := by
            simp [List.append_assoc]
          have h2 : (a ++ b) ++ w = a ++ (b ++ w) := by simp [List.append_assoc]
          rw [h1, h2]
          exact Surf2Eq.step (Surf2Step.relator a (b ++ w))
  | symm _ ih => exact Surf2Eq.symm ih
  | trans _ _ ih₁ ih₂ => exact Surf2Eq.trans ih₁ ih₂

private lemma surf2Eq_mul_inv : ∀ w : List (Fin 8), Surf2Eq (w ++ invWord8 w) []
  | [] => Surf2Eq.refl []
  | i :: rest => by
      have h1 : (i :: rest) ++ invWord8 (i :: rest) =
          [i] ++ (rest ++ invWord8 rest) ++ [invSurfGen i] := by
        simp [invWord8, List.append_assoc]
      rw [h1]
      have h2 : Surf2Eq ([i] ++ (rest ++ invWord8 rest) ++ [invSurfGen i])
          ([i] ++ [] ++ [invSurfGen i]) :=
        surf2Eq_append_right [invSurfGen i] (surf2Eq_append_left [i] (surf2Eq_mul_inv rest))
      have h3 : [i] ++ ([] : List (Fin 8)) ++ [invSurfGen i] =
          [] ++ [i, invSurfGen i] ++ [] := rfl
      exact Surf2Eq.trans h2 (h3 ▸ Surf2Eq.step (Surf2Step.cancel [] [] i))

private lemma surf2Eq_inv_mul : ∀ w : List (Fin 8), Surf2Eq (invWord8 w ++ w) []
  | [] => Surf2Eq.refl []
  | i :: rest => by
      have h1 : invWord8 (i :: rest) ++ (i :: rest) =
          invWord8 rest ++ ([invSurfGen i, invSurfGen (invSurfGen i)] ++ rest) := by
        simp [invWord8, invSurfGen_invol, List.append_assoc]
      rw [h1]
      have h2 : Surf2Eq (invWord8 rest ++ ([invSurfGen i, invSurfGen (invSurfGen i)] ++ rest))
          (invWord8 rest ++ rest) := by
        have hstep : Surf2Eq ([] ++ [invSurfGen i, invSurfGen (invSurfGen i)] ++ rest) ([] ++ rest) :=
          Surf2Eq.step (Surf2Step.cancel [] rest (invSurfGen i))
        exact surf2Eq_append_left (invWord8 rest) hstep
      exact Surf2Eq.trans h2 (surf2Eq_inv_mul rest)

private lemma surf2Eq_inv_relator : Surf2Eq (invWord8 surf2Relator) [] := by
  have h1 : Surf2Eq (invWord8 surf2Relator) (invWord8 surf2Relator ++ surf2Relator) := by
    have hr : Surf2Eq (invWord8 surf2Relator ++ surf2Relator ++ []) (invWord8 surf2Relator ++ []) :=
      Surf2Eq.step (Surf2Step.relator (invWord8 surf2Relator) [])
    simp only [List.append_nil] at hr
    exact Surf2Eq.symm hr
  exact Surf2Eq.trans h1 (surf2Eq_inv_mul surf2Relator)

private lemma surf2Eq_inv {u v : List (Fin 8)} (h : Surf2Eq u v) :
    Surf2Eq (invWord8 u) (invWord8 v) := by
  induction h with
  | refl _ => exact Surf2Eq.refl _
  | step hs =>
      cases hs with
      | cancel a b i =>
          have h1 : invWord8 (a ++ [i, invSurfGen i] ++ b) =
              invWord8 b ++ [invSurfGen (invSurfGen i), invSurfGen i] ++ invWord8 a := by
            simp [invWord8, List.append_assoc]
          have h2 : invWord8 (a ++ b) = invWord8 b ++ invWord8 a := invWord8_append a b
          rw [h1, h2, invSurfGen_invol]
          exact Surf2Eq.step (Surf2Step.cancel (invWord8 b) (invWord8 a) i)
      | relator a b =>
          have h1 : invWord8 (a ++ surf2Relator ++ b) =
              invWord8 b ++ invWord8 surf2Relator ++ invWord8 a := by
            simp [invWord8, List.append_assoc]
          have h2 : invWord8 (a ++ b) = invWord8 b ++ invWord8 a := invWord8_append a b
          rw [h1, h2]
          have h3 := surf2Eq_append_right (invWord8 a) (surf2Eq_append_left (invWord8 b) surf2Eq_inv_relator)
          simpa [List.append_assoc] using h3
  | symm _ ih => exact Surf2Eq.symm ih
  | trans _ _ ih₁ ih₂ => exact Surf2Eq.trans ih₁ ih₂

private def surf2MulLeft (u : List (Fin 8)) : SurfaceGroup2 → SurfaceGroup2 :=
  Quot.lift (fun v => Quot.mk Surf2Eq (u ++ v))
    (fun _ _ h => Quot.sound (surf2Eq_append_left u h))

private def surf2Mul : SurfaceGroup2 → SurfaceGroup2 → SurfaceGroup2 :=
  Quot.lift surf2MulLeft
    (fun _ _ h => funext fun y => by
      induction y using Quot.ind with
      | _ v => exact Quot.sound (surf2Eq_append_right v h))

private def surf2Inv : SurfaceGroup2 → SurfaceGroup2 :=
  Quot.lift (fun u => Quot.mk Surf2Eq (invWord8 u))
    (fun _ _ h => Quot.sound (surf2Eq_inv h))

private abbrev surfaceGroup2FG : FGGenGroup 8 where
  Carrier := SurfaceGroup2
  mul := surf2Mul
  one := Quot.mk Surf2Eq []
  inv := surf2Inv
  mul_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ u =>
      induction b using Quot.ind with
      | _ v =>
        induction c using Quot.ind with
        | _ w => exact congrArg (Quot.mk Surf2Eq) (List.append_assoc u v w)
  one_mul := fun a => by
    induction a using Quot.ind with
    | _ _ => rfl
  mul_one := fun a => by
    induction a using Quot.ind with
    | _ u => exact congrArg (Quot.mk Surf2Eq) (List.append_nil u)
  inv_mul := fun a => by
    induction a using Quot.ind with
    | _ u => exact Quot.sound (surf2Eq_inv_mul u)
  mul_inv := fun a => by
    induction a using Quot.ind with
    | _ u => exact Quot.sound (surf2Eq_mul_inv u)
  gen := fun i => Quot.mk Surf2Eq [i]

private lemma surf2Mul_assoc (a b c : SurfaceGroup2) :
    surf2Mul (surf2Mul a b) c = surf2Mul a (surf2Mul b c) :=
  surfaceGroup2FG.mul_assoc a b c

private lemma surf2Mul_one (a : SurfaceGroup2) :
    surf2Mul a (Quot.mk Surf2Eq []) = a :=
  surfaceGroup2FG.mul_one a

private lemma surf2Mul_gen0_gen1 :
    surf2Mul (Quot.mk Surf2Eq [⟨0, by decide⟩]) (Quot.mk Surf2Eq [⟨1, by decide⟩]) = Quot.mk Surf2Eq [] := by
  change Quot.mk Surf2Eq ([] ++ [⟨0, by decide⟩, invSurfGen ⟨0, by decide⟩] ++ []) = Quot.mk Surf2Eq ([] ++ [])
  exact Quot.sound (Surf2Eq.step (Surf2Step.cancel [] [] ⟨0, by decide⟩))

private lemma surf2Mul_gen1_gen0 :
    surf2Mul (Quot.mk Surf2Eq [⟨1, by decide⟩]) (Quot.mk Surf2Eq [⟨0, by decide⟩]) = Quot.mk Surf2Eq [] := by
  change Quot.mk Surf2Eq ([] ++ [⟨1, by decide⟩, invSurfGen ⟨1, by decide⟩] ++ []) = Quot.mk Surf2Eq ([] ++ [])
  exact Quot.sound (Surf2Eq.step (Surf2Step.cancel [] [] ⟨1, by decide⟩))

private lemma evalWord_surfaceGroup2 :
    ∀ w : List (Fin 8), evalWord surfaceGroup2FG w = Quot.mk Surf2Eq w
  | [] => rfl
  | i :: rest => by
      simp only [evalWord, evalWord_surfaceGroup2 rest]
      rfl

private def expA1Word : List (Fin 8) → Int
  | [] => 0
  | i :: rest =>
      (if i.val = 0 then (1 : Int) else if i.val = 1 then (-1 : Int) else 0) + expA1Word rest

private lemma expA1Word_append :
    ∀ u v : List (Fin 8), expA1Word (u ++ v) = expA1Word u + expA1Word v
  | [], v => by simp [expA1Word]
  | i :: u, v => by
      simp only [List.cons_append, expA1Word, expA1Word_append u v]
      omega

private lemma expA1Word_inv_pair (i : Fin 8) : expA1Word [i, invSurfGen i] = 0 := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private lemma expA1Word_relator : expA1Word surf2Relator = 0 := by decide

private lemma expA1Word_surf2Eq {u v : List (Fin 8)} (h : Surf2Eq u v) :
    expA1Word u = expA1Word v := by
  induction h with
  | refl _ => rfl
  | step hs =>
      cases hs with
      | cancel a b i =>
          simp only [expA1Word_append, expA1Word_inv_pair]
          omega
      | relator a b =>
          simp only [expA1Word_append, expA1Word_relator]
          omega
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def surf2ExpA1 : SurfaceGroup2 → Int :=
  Quot.lift expA1Word (fun _ _ h => expA1Word_surf2Eq h)

private lemma surf2ExpA1_one : surf2ExpA1 surfaceGroup2FG.one = 0 := rfl

private lemma surf2ExpA1_mul (x y : SurfaceGroup2) :
    surf2ExpA1 (surfaceGroup2FG.mul x y) = surf2ExpA1 x + surf2ExpA1 y := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v => exact expA1Word_append u v

private lemma surf2ExpA1_inv (x : SurfaceGroup2) :
    surf2ExpA1 (surfaceGroup2FG.inv x) = -surf2ExpA1 x := by
  have h := surf2ExpA1_mul (surfaceGroup2FG.inv x) x
  rw [surfaceGroup2FG.inv_mul, surf2ExpA1_one] at h
  omega

private lemma isSurfaceGroup2_surfaceGroup2FG : isSurfaceGroup2 surfaceGroup2FG := by
  refine ⟨rfl, ?_, ?_, surf2ExpA1, surf2ExpA1_one, surf2ExpA1_mul, rfl, rfl, ?_⟩
  · rw [evalWord_surfaceGroup2]
    change Quot.mk Surf2Eq ([] ++ surf2Relator ++ []) = Quot.mk Surf2Eq ([] ++ [])
    exact Quot.sound (Surf2Eq.step (Surf2Step.relator [] []))
  · intro i
    change Quot.mk Surf2Eq ([] ++ [i, invSurfGen i] ++ []) = Quot.mk Surf2Eq ([] ++ [])
    exact Quot.sound (Surf2Eq.step (Surf2Step.cancel [] [] i))
  · intro i hi
    have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    change (if i.val = 0 then (1 : Int) else if i.val = 1 then (-1 : Int) else 0) + 0 = 0
    rw [if_neg h0, if_neg h1]
    rfl

private def a1Pow (m : Nat) : SurfaceGroup2 :=
  Quot.mk Surf2Eq (List.replicate m ⟨0, by omega⟩)

private def a1NegPow (m : Nat) : SurfaceGroup2 :=
  Quot.mk Surf2Eq (List.replicate m ⟨1, by omega⟩)

private lemma list_replicate_add {α : Type} (x : α) :
    ∀ a b : Nat, List.replicate a x ++ List.replicate b x = List.replicate (a + b) x
  | 0, _ => by simp
  | a + 1, b => by
      simp only [List.replicate_succ, List.cons_append, Nat.succ_add]
      exact congrArg (List.cons x) (list_replicate_add x a b)

private lemma a1Pow_add (a b : Nat) :
    surfaceGroup2FG.mul (a1Pow a) (a1Pow b) = a1Pow (a + b) := by
  change Quot.mk Surf2Eq (List.replicate a ⟨0, by omega⟩ ++ List.replicate b ⟨0, by omega⟩) =
    Quot.mk Surf2Eq (List.replicate (a + b) ⟨0, by omega⟩)
  rw [list_replicate_add]

private lemma a1Pow_mul_a1NegPow :
    ∀ m : Nat, surfaceGroup2FG.mul (a1Pow m) (a1NegPow m) = surfaceGroup2FG.one
  | 0 => rfl
  | m + 1 => by
      have h1 : a1Pow (m + 1) = surfaceGroup2FG.mul (a1Pow m) (surfaceGroup2FG.gen ⟨0, by omega⟩) := by
        simpa [a1Pow] using (a1Pow_add m 1).symm
      have h2 : a1NegPow (m + 1) = surfaceGroup2FG.mul (surfaceGroup2FG.gen ⟨1, by omega⟩) (a1NegPow m) := rfl
      rw [h1, h2, surfaceGroup2FG.mul_assoc, ← surfaceGroup2FG.mul_assoc (surfaceGroup2FG.gen ⟨0, by omega⟩)]
      have hc : surfaceGroup2FG.mul (surfaceGroup2FG.gen ⟨0, by omega⟩) (surfaceGroup2FG.gen ⟨1, by omega⟩) =
          surfaceGroup2FG.one := surf2Mul_gen0_gen1
      rw [hc, surfaceGroup2FG.one_mul]
      exact a1Pow_mul_a1NegPow m

private lemma a1NegPow_mul_a1Pow :
    ∀ m : Nat, surfaceGroup2FG.mul (a1NegPow m) (a1Pow m) = surfaceGroup2FG.one
  | 0 => rfl
  | m + 1 => by
      have h1 : a1NegPow (m + 1) = surfaceGroup2FG.mul (a1NegPow m) (surfaceGroup2FG.gen ⟨1, by omega⟩) := by
        change Quot.mk Surf2Eq (List.replicate (m + 1) ⟨1, by omega⟩) =
          Quot.mk Surf2Eq (List.replicate m ⟨1, by omega⟩ ++ List.replicate 1 ⟨1, by omega⟩)
        rw [list_replicate_add]
      have h2 : a1Pow (m + 1) = surfaceGroup2FG.mul (surfaceGroup2FG.gen ⟨0, by omega⟩) (a1Pow m) := rfl
      rw [h1, h2, surfaceGroup2FG.mul_assoc, ← surfaceGroup2FG.mul_assoc (surfaceGroup2FG.gen ⟨1, by omega⟩)]
      have hc : surfaceGroup2FG.mul (surfaceGroup2FG.gen ⟨1, by omega⟩) (surfaceGroup2FG.gen ⟨0, by omega⟩) =
          surfaceGroup2FG.one := surf2Mul_gen1_gen0
      rw [hc, surfaceGroup2FG.one_mul]
      exact a1NegPow_mul_a1Pow m

private lemma expA1_a1Pow : ∀ m : Nat, surf2ExpA1 (a1Pow m) = (m : Int)
  | 0 => rfl
  | m + 1 => by
      have h := surf2ExpA1_mul (surfaceGroup2FG.gen ⟨0, by omega⟩) (a1Pow m)
      change surf2ExpA1 (a1Pow (m + 1)) = 1 + surf2ExpA1 (a1Pow m) at h
      rw [h, expA1_a1Pow m]
      omega

private lemma expA1_a1NegPow : ∀ m : Nat, surf2ExpA1 (a1NegPow m) = -(m : Int)
  | 0 => rfl
  | m + 1 => by
      have h := surf2ExpA1_mul (surfaceGroup2FG.gen ⟨1, by omega⟩) (a1NegPow m)
      change surf2ExpA1 (a1NegPow (m + 1)) = -1 + surf2ExpA1 (a1NegPow m) at h
      rw [h, expA1_a1NegPow m]
      omega

/-- Index-`n` unramified covering subgroup `Kₙ = ker(Σ₂ → ℤ/nℤ)` of `Σ₂` (genus `n + 1`). -/
private abbrev surf2CoverFG (n : Nat) (_hn : 0 < n) : FGGenGroup (2 + 6 * n) where
  Carrier := { g : SurfaceGroup2 // surf2ExpA1 g % (n : Int) = 0 }
  mul := fun a b =>
    ⟨surfaceGroup2FG.mul a.val b.val, by
      rw [surf2ExpA1_mul, Int.add_emod, a.property, b.property]
      simp⟩
  one := ⟨surfaceGroup2FG.one, by rw [surf2ExpA1_one]; simp⟩
  inv := fun a =>
    ⟨surfaceGroup2FG.inv a.val, by
      rw [surf2ExpA1_inv]
      have h := Int.mul_ediv_add_emod (surf2ExpA1 a.val) (n : Int)
      rw [a.property, Int.add_zero] at h
      have hneg : -surf2ExpA1 a.val = (n : Int) * (-(surf2ExpA1 a.val / (n : Int))) := by
        rw [Int.mul_neg, h]
      rw [hneg, Int.mul_emod_right]⟩
  mul_assoc := fun a b c => Subtype.ext (surfaceGroup2FG.mul_assoc a.val b.val c.val)
  one_mul := fun a => Subtype.ext (surfaceGroup2FG.one_mul a.val)
  mul_one := fun a => Subtype.ext (surfaceGroup2FG.mul_one a.val)
  inv_mul := fun a => Subtype.ext (surfaceGroup2FG.inv_mul a.val)
  mul_inv := fun a => Subtype.ext (surfaceGroup2FG.mul_inv a.val)
  gen := fun i =>
    if i.val = 0 then
      ⟨a1Pow n, by rw [expA1_a1Pow]; exact Int.emod_self⟩
    else if i.val = 1 then
      ⟨a1NegPow n, by
        rw [expA1_a1NegPow]
        have h : -(n : Int) = (n : Int) * (-1) := by omega
        rw [h, Int.mul_emod_right]⟩
    else
      let idx := i.val - 2
      let r := idx / 6
      let j := idx % 6
      let g : SurfaceGroup2 :=
        surfaceGroup2FG.mul (a1Pow r)
          (surfaceGroup2FG.mul (surfaceGroup2FG.gen ⟨j + 2, by omega⟩) (a1NegPow r))
      ⟨g, by
        dsimp only [g]
        rw [surf2ExpA1_mul, surf2ExpA1_mul, expA1_a1Pow, expA1_a1NegPow]
        have hj : surf2ExpA1 (surfaceGroup2FG.gen ⟨j + 2, by omega⟩) = 0 := by
          change (if j + 2 = 0 then (1 : Int) else if j + 2 = 1 then (-1 : Int) else 0) + 0 = 0
          simp
        rw [hj]
        have hz : (r : Int) + (0 + -(r : Int)) = 0 := by omega
        rw [hz]
        simp⟩

private lemma int_emod_nonneg_lt (x : Int) (n : Nat) (hn : 0 < n) :
    0 ≤ x % (n : Int) ∧ (x % (n : Int)).toNat < n := by
  have hn' : (0 : Int) < (n : Int) := Int.natCast_pos.mpr hn
  have h1 : 0 ≤ x % (n : Int) := Int.emod_nonneg x (Int.ne_of_gt hn')
  have h2 : x % (n : Int) < (n : Int) := Int.emod_lt_of_pos x hn'
  exact ⟨h1, by omega⟩

private def surf2CoverGenWord (n : Nat) (i : Fin (2 + 6 * n)) : List (Fin 8) :=
  if i.val = 0 then List.replicate n ⟨0, by decide⟩
  else if i.val = 1 then List.replicate n ⟨1, by decide⟩
  else
    let idx := i.val - 2
    let r := idx / 6
    let j := idx % 6
    List.replicate r ⟨0, by decide⟩ ++ [⟨j + 2, by omega⟩] ++ List.replicate r ⟨1, by decide⟩

private def surf2CoverTransversal (n : Nat) (hn : 0 < n) :
    SubgroupTransversal (surf2CoverFG n hn) surfaceGroup2FG where
  emb := Subtype.val
  emb_one := rfl
  emb_mul := fun _ _ => rfl
  proj := fun g =>
    let r := (surf2ExpA1 g % (n : Int)).toNat
    ⟨surfaceGroup2FG.mul (a1NegPow r) g, by
      rw [surf2ExpA1_mul, expA1_a1NegPow]
      have hnn := (int_emod_nonneg_lt (surf2ExpA1 g) n hn).1
      have hr : (r : Int) = surf2ExpA1 g % (n : Int) := Int.toNat_of_nonneg hnn
      rw [hr]
      have hdiv := Int.mul_ediv_add_emod (surf2ExpA1 g) (n : Int)
      have heq : -(surf2ExpA1 g % (n : Int)) + surf2ExpA1 g = (n : Int) * (surf2ExpA1 g / (n : Int)) := by
        omega
      rw [heq, Int.mul_emod_right]⟩
  proj_mul_emb := fun g h => by
    apply Subtype.ext
    dsimp only
    have hmod : surf2ExpA1 (surf2Mul g h.val) % (n : Int) = surf2ExpA1 g % (n : Int) := by
      rw [surf2ExpA1_mul, Int.add_emod, h.property, Int.add_zero, Int.emod_emod]
    rw [hmod, surf2Mul_assoc]
  genWord := surf2CoverGenWord n
  genWord_spec := fun i => by
    dsimp only [surf2CoverGenWord, surf2CoverFG]
    split
    · rw [evalWord_surfaceGroup2]; rfl
    · split
      · rw [evalWord_surfaceGroup2]; rfl
      · rw [evalWord_surfaceGroup2]
        exact congrArg (Quot.mk Surf2Eq) (List.append_assoc _ _ _)

private def surf2CoverDecomp (n : Nat) (hn : 0 < n) :
    FiniteIndexDecomp (surf2CoverFG n hn) surfaceGroup2FG n where
  hd := hn
  emb := Subtype.val
  emb_one := rfl
  emb_mul := fun _ _ => rfl
  coset := fun g => ⟨(surf2ExpA1 g % (n : Int)).toNat, (int_emod_nonneg_lt (surf2ExpA1 g) n hn).2⟩
  hpart := fun g =>
    let r := (surf2ExpA1 g % (n : Int)).toNat
    ⟨surfaceGroup2FG.mul g (a1NegPow r), by
      rw [surf2ExpA1_mul, expA1_a1NegPow]
      have hnn := (int_emod_nonneg_lt (surf2ExpA1 g) n hn).1
      have hr : (r : Int) = surf2ExpA1 g % (n : Int) := Int.toNat_of_nonneg hnn
      rw [hr]
      have hdiv := Int.mul_ediv_add_emod (surf2ExpA1 g) (n : Int)
      have heq : surf2ExpA1 g + -(surf2ExpA1 g % (n : Int)) = (n : Int) * (surf2ExpA1 g / (n : Int)) := by
        omega
      rw [heq, Int.mul_emod_right]⟩
  rep := fun r => a1Pow r.val
  decomp := fun g => by
    dsimp only
    rw [surf2Mul_assoc]
    change surf2Mul g (surfaceGroup2FG.mul (a1NegPow _) (a1Pow _)) = g
    rw [a1NegPow_mul_a1Pow]
    exact surf2Mul_one g
  coset_mul := fun h g => by
    apply Fin.ext
    dsimp only
    rw [surf2ExpA1_mul, Int.add_emod, h.property, Int.zero_add, Int.emod_emod]
  hpart_mul := fun h g => by
    apply Subtype.ext
    dsimp only
    have hmod : surf2ExpA1 (surf2Mul h.val g) % (n : Int) = surf2ExpA1 g % (n : Int) := by
      rw [surf2ExpA1_mul, Int.add_emod, h.property, Int.zero_add, Int.emod_emod]
    rw [hmod, surf2Mul_assoc]
  schreierWord := fun r i =>
    if i.val = 0 then
      if r.val + 1 < n then [] else [⟨0, by omega⟩]
    else if i.val = 1 then
      if 0 < r.val then [] else [⟨1, by omega⟩]
    else
      [⟨2 + 6 * r.val + (i.val - 2), by have := r.isLt; have := i.isLt; omega⟩]
  schreierWord_spec := fun r i => by
    apply Subtype.ext
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0
      subst hi
      simp only [↓reduceIte]
      have hexp : surf2ExpA1 (surfaceGroup2FG.mul (a1Pow r.val) (surfaceGroup2FG.gen ⟨0, by omega⟩)) =
          ((r.val + 1 : Nat) : Int) := by
        rw [surf2ExpA1_mul, expA1_a1Pow]
        change (r.val : Int) + 1 = ((r.val + 1 : Nat) : Int)
        omega
      have hmul : surf2Mul (a1Pow r.val) (Quot.mk Surf2Eq [⟨0, by decide⟩]) = a1Pow (r.val + 1) := by
        simpa [a1Pow] using a1Pow_add r.val 1
      split
      · next hlt =>
          have hmod : (((r.val + 1 : Nat) : Int) % (n : Int)).toNat = r.val + 1 := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          dsimp only [evalWord, surf2CoverFG]
          rw [hexp, hmod, hmul]
          exact (a1Pow_mul_a1NegPow (r.val + 1)).symm
      · next hge =>
          have hrn : r.val + 1 = n := by have := r.isLt; omega
          have hmod : (((r.val + 1 : Nat) : Int) % (n : Int)).toNat = 0 := by
            rw [hrn, Int.emod_self]; rfl
          dsimp only [evalWord, surf2CoverFG]
          simp only [↓reduceIte]
          rw [hexp, hmod, hmul, hrn]
          rfl
    · by_cases hi1 : i.val = 1
      · have hi : i = ⟨1, by decide⟩ := Fin.ext hi1
        subst hi
        simp only [hi0, ↓reduceIte]
        have hexp : surf2ExpA1 (surfaceGroup2FG.mul (a1Pow r.val) (surfaceGroup2FG.gen ⟨1, by omega⟩)) =
            (r.val : Int) - 1 := by
          rw [surf2ExpA1_mul, expA1_a1Pow]
          change (r.val : Int) + -1 = (r.val : Int) - 1
          omega
        split
        · next hpos =>
            have hr1 : r.val = (r.val - 1) + 1 := by omega
            have hmul : surf2Mul (a1Pow r.val) (Quot.mk Surf2Eq [⟨1, by decide⟩]) =
                a1Pow (r.val - 1) := by
              have ha : a1Pow r.val =
                  surf2Mul (a1Pow (r.val - 1)) (Quot.mk Surf2Eq [⟨0, by decide⟩]) := by
                have h0 : a1Pow (r.val - 1 + 1) =
                    surf2Mul (a1Pow (r.val - 1)) (Quot.mk Surf2Eq [⟨0, by decide⟩]) := by
                  simpa [a1Pow] using (a1Pow_add (r.val - 1) 1).symm
                rw [← hr1] at h0
                exact h0
              rw [ha, surf2Mul_assoc, surf2Mul_gen0_gen1, surf2Mul_one]
            have hmod : (((r.val : Int) - 1) % (n : Int)).toNat = r.val - 1 := by
              have hlt := r.isLt
              rw [Int.emod_eq_of_lt (by omega) (by omega)]
              omega
            dsimp only [evalWord, surf2CoverFG]
            rw [hexp, hmod, hmul]
            exact (a1Pow_mul_a1NegPow (r.val - 1)).symm
        · next hzero =>
            have hr0 : r.val = 0 := by omega
            have hmod : (((r.val : Int) - 1) % (n : Int)).toNat = n - 1 := by
              rw [hr0]
              simp only [Int.ofNat_zero]
              have h1 : ((0 : Int) - 1) = (n : Int) * (-1) + ((n - 1 : Nat) : Int) := by omega
              rw [h1, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
              omega
            dsimp only [evalWord, surf2CoverFG]
            simp only [↓reduceIte]
            rw [hexp, hmod, hr0]
            change surfaceGroup2FG.mul (a1NegPow n) surfaceGroup2FG.one =
              surfaceGroup2FG.mul (surfaceGroup2FG.mul surfaceGroup2FG.one (surfaceGroup2FG.gen ⟨1, by decide⟩))
                (a1NegPow (n - 1))
            rw [surfaceGroup2FG.mul_one, surfaceGroup2FG.one_mul]
            have hrep : ∀ k : Nat, k = (n - 1) + 1 →
                List.replicate k (⟨1, by decide⟩ : Fin 8) =
                ⟨1, by decide⟩ :: List.replicate (n - 1) ⟨1, by decide⟩ := by
              intro k hk
              subst hk
              rfl
            exact congrArg (Quot.mk Surf2Eq) (hrep n (by omega))
      · simp only [hi0, hi1, ↓reduceIte]
        have hi2 : 2 ≤ i.val := by omega
        have hexp : surf2ExpA1 (surfaceGroup2FG.mul (a1Pow r.val) (surfaceGroup2FG.gen i)) = (r.val : Int) := by
          rw [surf2ExpA1_mul, expA1_a1Pow]
          have hgi : surf2ExpA1 (surfaceGroup2FG.gen i) = 0 := by
            change (if i.val = 0 then (1 : Int) else if i.val = 1 then (-1 : Int) else 0) + 0 = 0
            rw [if_neg hi0, if_neg hi1]
            rfl
          rw [hgi, Int.add_zero]
        have hmod : ((r.val : Int) % (n : Int)).toNat = r.val := by
          have := r.isLt
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        simp only [evalWord, hexp, hmod]
        have hne0 : 2 + 6 * r.val + (i.val - 2) ≠ 0 := by omega
        have hne1 : 2 + 6 * r.val + (i.val - 2) ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte]
        have hsub : 2 + 6 * r.val + (i.val - 2) - 2 = 6 * r.val + (i.val - 2) := by omega
        have hdiv : (2 + 6 * r.val + (i.val - 2) - 2) / 6 = r.val := by
          rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by have := i.isLt; omega), Nat.add_zero]
        have hfin : (⟨(2 + 6 * r.val + (i.val - 2) - 2) % 6 + 2, by omega⟩ : Fin 8) = i := by
          apply Fin.ext
          dsimp only
          have hrem : (2 + 6 * r.val + (i.val - 2) - 2) % 6 = i.val - 2 := by
            rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          omega
        rw [hdiv, hfin, surf2Mul_one, surf2Mul_assoc]

/-! ## Section 4: Concrete Free Group `F₂` and Exact Decidability of `DP(F₂)` -/

private lemma invFreeGen_invol (i : Fin 4) : invFreeGen (invFreeGen i) = i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private lemma isReduced_reduceCons (x : Fin 4) :
    ∀ {w : List (Fin 4)}, IsReduced w → IsReduced (reduceCons x w)
  | [], _ => trivial
  | y :: rest, hw => by
      simp only [reduceCons]
      split
      · cases rest with
        | nil => trivial
        | cons z zs => exact hw.2
      · next hne => exact ⟨hne, hw⟩

private lemma isReduced_reduceWord : ∀ w : List (Fin 4), IsReduced (reduceWord w)
  | [] => trivial
  | x :: rest => isReduced_reduceCons x (isReduced_reduceWord rest)

private lemma reduceCons_eq_cons {x : Fin 4} :
    ∀ {w : List (Fin 4)}, IsReduced (x :: w) → reduceCons x w = x :: w
  | [], _ => rfl
  | y :: rest, hw => by
      simp only [reduceCons, if_neg hw.1]

private lemma reduceWord_of_isReduced : ∀ {w : List (Fin 4)}, IsReduced w → reduceWord w = w
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hw => by
      change reduceCons x (reduceWord (y :: rest)) = x :: y :: rest
      rw [reduceWord_of_isReduced hw.2]
      exact reduceCons_eq_cons hw

private lemma reduceCons_inv_cancel (x : Fin 4) :
    ∀ {w : List (Fin 4)}, IsReduced w → reduceCons (invFreeGen x) (reduceCons x w) = w
  | [], _ => by simp [reduceCons, invFreeGen_invol]
  | y :: rest, hw => by
      by_cases h : invFreeGen x = y
      · subst h
        have h1 : reduceCons x (invFreeGen x :: rest) = rest := by simp [reduceCons]
        rw [h1]
        cases rest with
        | nil => rfl
        | cons z zs =>
            simp only [reduceCons]
            have hne' : x ≠ z := by
              have h1 := hw.1
              rw [invFreeGen_invol] at h1
              exact h1
            rw [invFreeGen_invol, if_neg hne']
      · have h1 : reduceCons x (y :: rest) = x :: y :: rest := by simp [reduceCons, h]
        rw [h1]
        simp [reduceCons, invFreeGen_invol]

private lemma reduceWord_append_right :
    ∀ (u v : List (Fin 4)), reduceWord (u ++ v) = reduceWord (u ++ reduceWord v)
  | [], v => by simp [reduceWord_of_isReduced (isReduced_reduceWord v)]
  | x :: u, v => by
      simp only [List.cons_append, reduceWord]
      rw [reduceWord_append_right u v]

private lemma reduceWord_reduceCons_append (x : Fin 4) (u v : List (Fin 4)) :
    reduceWord (reduceCons x u ++ v) = reduceCons x (reduceWord (u ++ v)) := by
  cases u with
  | nil => rfl
  | cons y rest =>
      by_cases h : invFreeGen x = y
      · subst h
        have h1 : reduceCons x (invFreeGen x :: rest) = rest := by simp [reduceCons]
        rw [h1]
        change reduceWord (rest ++ v) = reduceCons x (reduceCons (invFreeGen x) (reduceWord (rest ++ v)))
        have h2 := reduceCons_inv_cancel (invFreeGen x) (isReduced_reduceWord (rest ++ v))
        rw [invFreeGen_invol] at h2
        exact h2.symm
      · have h1 : reduceCons x (y :: rest) = x :: y :: rest := by simp [reduceCons, h]
        rw [h1]
        rfl

private lemma reduceWord_append_left :
    ∀ (u v : List (Fin 4)), reduceWord (reduceWord u ++ v) = reduceWord (u ++ v)
  | [], _ => rfl
  | x :: u, v => by
      change reduceWord (reduceCons x (reduceWord u) ++ v) = reduceCons x (reduceWord (u ++ v))
      rw [reduceWord_reduceCons_append, reduceWord_append_left u v]

private def invWord4 (w : List (Fin 4)) : List (Fin 4) :=
  (w.map invFreeGen).reverse

private lemma isReduced_invWord4 :
    ∀ {w : List (Fin 4)}, IsReduced w → IsReduced (invWord4 w) := by
  have aux : ∀ (w : List (Fin 4)) (a : Fin 4), IsReduced (a :: w) → IsReduced (invWord4 w ++ [invFreeGen a]) := by
    intro w
    induction w with
    | nil => intro a _; trivial
    | cons b rest ih =>
        intro a hred
        have hne : invFreeGen (invFreeGen b) ≠ invFreeGen a := by
          intro h
          apply hred.1
          rw [invFreeGen_invol] at h
          exact h.symm
        have hstep : invWord4 (b :: rest) ++ [invFreeGen a] =
            invWord4 rest ++ [invFreeGen b, invFreeGen a] := by
          simp [invWord4, List.append_assoc]
        have hbase : ∀ (u : List (Fin 4)) (p q : Fin 4),
            IsReduced (u ++ [p]) → invFreeGen p ≠ q → IsReduced (u ++ [p, q]) := by
          intro u
          induction u with
          | nil => intro p q _ hpq; exact ⟨hpq, trivial⟩
          | cons c cs ihu =>
              intro p q hred' hpq
              cases cs with
              | nil => exact ⟨hred'.1, ⟨hpq, trivial⟩⟩
              | cons d ds => exact ⟨hred'.1, ihu p q hred'.2 hpq⟩
        rw [hstep]
        exact hbase (invWord4 rest) (invFreeGen b) (invFreeGen a) (ih b hred.2) hne
  intro w hw
  cases w with
  | nil => trivial
  | cons a rest =>
      simp only [invWord4, List.map_cons, List.reverse_cons]
      exact aux rest a hw

private lemma reduceWord_inv_mul : ∀ w : List (Fin 4), reduceWord (invWord4 w ++ w) = []
  | [] => rfl
  | x :: rest => by
      have h1 : invWord4 (x :: rest) ++ (x :: rest) = invWord4 rest ++ (invFreeGen x :: x :: rest) := by
        simp [invWord4, List.append_assoc]
      rw [h1, reduceWord_append_right]
      simp only [reduceWord]
      rw [reduceCons_inv_cancel x (isReduced_reduceWord rest),
          ← reduceWord_append_right, reduceWord_inv_mul rest]

private lemma reduceWord_mul_inv : ∀ w : List (Fin 4), reduceWord (w ++ invWord4 w) = []
  | [] => rfl
  | x :: rest => by
      have h1 : (x :: rest) ++ invWord4 (x :: rest) = x :: (rest ++ invWord4 rest ++ [invFreeGen x]) := by
        simp [invWord4, List.append_assoc]
      rw [h1]
      simp only [reduceWord]
      rw [← reduceWord_append_left (rest ++ invWord4 rest) [invFreeGen x],
          reduceWord_mul_inv rest]
      simp [reduceWord, reduceCons]

private def freeGroup2FG : FGGenGroup 4 where
  Carrier := FreeGroup2
  mul := fun u v => ⟨reduceWord (u.val ++ v.val), isReduced_reduceWord _⟩
  one := ⟨[], trivial⟩
  inv := fun u => ⟨invWord4 u.val, isReduced_invWord4 u.property⟩
  mul_assoc := fun a b c => Subtype.ext (by
    dsimp only
    rw [reduceWord_append_left, ← reduceWord_append_right, List.append_assoc])
  one_mul := fun a => Subtype.ext (by
    dsimp only
    rw [List.nil_append, reduceWord_of_isReduced a.property])
  mul_one := fun a => Subtype.ext (by
    dsimp only
    rw [List.append_nil, reduceWord_of_isReduced a.property])
  inv_mul := fun a => Subtype.ext (reduceWord_inv_mul a.val)
  mul_inv := fun a => Subtype.ext (reduceWord_mul_inv a.val)
  gen := fun i => ⟨[i], trivial⟩

private lemma isFreeGroup2_freeGroup2FG : isFreeGroup2 freeGroup2FG :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-! ### Iterative Pruning Decision Procedure for `DP(F₂)` -/

private def symCompat (D : DominoInstance 4) (i : Fin 4) (t₁ t₂ : Fin D.numTiles) : Bool :=
  D.compat i t₁ t₂ && D.compat (invFreeGen i) t₂ t₁

private def pruneStep (D : DominoInstance 4) (S : Fin D.numTiles → Bool) : Fin D.numTiles → Bool :=
  fun t => S t && allFin 4 (fun i => anyFin D.numTiles (fun t' => S t' && symCompat D i t t'))

private def pruneIter (D : DominoInstance 4) : Nat → (Fin D.numTiles → Bool) → (Fin D.numTiles → Bool)
  | 0, S => S
  | k + 1, S => pruneIter D k (pruneStep D S)

private def decideFreeGroupDP (D : DominoInstance 4) : Bool :=
  anyFin D.numTiles (pruneIter D D.numTiles (fun _ => true))

private def countTrue {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

private lemma countTrue_le {n : Nat} (S : Fin n → Bool) : countTrue S ≤ n := by
  have h := List.length_filter_le S (List.finRange n)
  simpa [countTrue, List.length_finRange] using h

private lemma list_length_filter_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
      (l.filter q).length ≤ (l.filter p).length
  | [], _ => Nat.le_refl 0
  | a :: xs, hle => by
      have hrec := list_length_filter_le_of_imp p q xs (fun z hz => hle z (List.mem_cons_of_mem a hz))
      cases hqa : q a with
      | false =>
          cases hpa : p a <;> simp [hqa, hpa] <;> omega
      | true =>
          have hpa := hle a (List.mem_cons_self ..) hqa
          simp [hqa, hpa]
          omega

private lemma list_length_filter_lt {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
      (∃ x ∈ l, p x = true ∧ q x = false) →
      (l.filter q).length < (l.filter p).length
  | [], _, ⟨_, hmem, _, _⟩ => nomatch hmem
  | a :: xs, hle, ⟨x, hmem, hpx, hqx⟩ => by
      cases hmem with
      | head =>
          have hsub := list_length_filter_le_of_imp p q xs (fun z hz => hle z (List.mem_cons_of_mem a hz))
          simp [hpx, hqx]
          omega
      | tail _ hmem' =>
          have hrec := list_length_filter_lt p q xs (fun z hz => hle z (List.mem_cons_of_mem a hz)) ⟨x, hmem', hpx, hqx⟩
          cases hqa : q a with
          | false =>
              cases hpa : p a <;> simp [hqa, hpa] <;> omega
          | true =>
              have hpa := hle a (List.mem_cons_self ..) hqa
              simp [hqa, hpa]
              omega

private lemma pruneStep_sub (D : DominoInstance 4) (S : Fin D.numTiles → Bool) (t : Fin D.numTiles) :
    pruneStep D S t = true → S t = true := by
  intro h
  simp only [pruneStep, Bool.and_eq_true] at h
  exact h.1

private lemma pruneIter_step_comm (D : DominoInstance 4) :
    ∀ (k : Nat) (S : Fin D.numTiles → Bool),
      pruneIter D (k + 1) S = pruneStep D (pruneIter D k S)
  | 0, _ => rfl
  | k + 1, S => pruneIter_step_comm D k (pruneStep D S)

private lemma pruneIter_fixed (D : DominoInstance 4) :
    ∀ (k : Nat) (S : Fin D.numTiles → Bool),
      countTrue S ≤ k →
      pruneStep D (pruneIter D k S) = pruneIter D k S
  | 0, S, hle => by
      have hzero : ∀ t : Fin D.numTiles, S t = false := by
        intro t
        by_cases ht : S t = true
        · have hmem : t ∈ (List.finRange D.numTiles).filter S :=
            List.mem_filter.mpr ⟨List.mem_finRange t, ht⟩
          have hpos : 0 < countTrue S := List.length_pos_of_mem hmem
          omega
        · cases h : S t
          · rfl
          · exact absurd h ht
      funext t
      simp [pruneIter, pruneStep, hzero t]
  | k + 1, S, hle => by
      by_cases heq : pruneStep D S = S
      · have hconst : ∀ m : Nat, pruneIter D m S = S := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [pruneIter, heq, ihm]
        rw [hconst (k + 1), heq]
      · have hex : ∃ t : Fin D.numTiles, S t = true ∧ pruneStep D S t = false := by
          by_cases h : anyFin D.numTiles (fun t => S t && !pruneStep D S t) = true
          · rw [anyFin_eq_true] at h
            obtain ⟨t, ht⟩ := h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
            exact ⟨t, ht⟩
          · exfalso
            apply heq
            funext t
            cases hst : S t with
            | false => simp [pruneStep, hst]
            | true =>
                cases hpst : pruneStep D S t with
                | true => rfl
                | false =>
                    exfalso
                    apply h
                    rw [anyFin_eq_true]
                    exact ⟨t, by simp [hst, hpst]⟩
        obtain ⟨t, hst, hpst⟩ := hex
        have hlt : countTrue (pruneStep D S) < countTrue S :=
          list_length_filter_lt S (pruneStep D S) (List.finRange D.numTiles)
            (fun x _ hx => pruneStep_sub D S x hx)
            ⟨t, List.mem_finRange t, hst, hpst⟩
        exact pruneIter_fixed D k (pruneStep D S) (by omega)

private def findFirstFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
      if p ⟨0, Nat.zero_lt_succ n⟩ then some ⟨0, Nat.zero_lt_succ n⟩
      else (findFirstFin n (fun i => p i.succ)).map Fin.succ

private lemma findFirstFin_some {n : Nat} {p : Fin n → Bool} {x : Fin n}
    (h : findFirstFin n p = some x) : p x = true := by
  induction n with
  | zero => simp [findFirstFin] at h
  | succ n ih =>
      simp only [findFirstFin] at h
      split at h
      · next hp0 =>
          cases h
          exact hp0
      · cases hrec : findFirstFin n (fun i => p i.succ) with
        | none => simp [hrec] at h
        | some y =>
            simp only [hrec, Option.map_some, Option.some.injEq] at h
            subst h
            exact ih hrec

private lemma findFirstFin_exists {n : Nat} {p : Fin n → Bool} :
    (∃ i : Fin n, p i = true) → ∃ x : Fin n, findFirstFin n p = some x := by
  induction n with
  | zero => rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
      rintro ⟨i, hi⟩
      simp only [findFirstFin]
      split
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
      · next h0 =>
          cases i using Fin.cases with
          | zero => exact absurd hi h0
          | succ j =>
              obtain ⟨y, hy⟩ := ih (p := fun k => p k.succ) ⟨j, hi⟩
              exact ⟨y.succ, by rw [hy]; rfl⟩

private def tileWordRev (D : DominoInstance 4) (S : Fin D.numTiles → Bool)
    (t₀ : Fin D.numTiles) : List (Fin 4) → Fin D.numTiles
  | [] => t₀
  | a :: revInit =>
      let tPrev := tileWordRev D S t₀ revInit
      match findFirstFin D.numTiles (fun t' => S t' && symCompat D a tPrev t') with
      | some t' => t'
      | none => t₀

private def tileWord (D : DominoInstance 4) (S : Fin D.numTiles → Bool)
    (t₀ : Fin D.numTiles) (w : List (Fin 4)) : Fin D.numTiles :=
  tileWordRev D S t₀ w.reverse

private lemma tileWord_snoc (D : DominoInstance 4) (S : Fin D.numTiles → Bool)
    (t₀ : Fin D.numTiles) (u : List (Fin 4)) (a : Fin 4) :
    tileWord D S t₀ (u ++ [a]) =
      match findFirstFin D.numTiles (fun t' => S t' && symCompat D a (tileWord D S t₀ u) t') with
      | some t' => t'
      | none => t₀ := by
  simp only [tileWord, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, tileWordRev]

private lemma reduceWord_append_singleton (u : List (Fin 4)) (hu : IsReduced u) (a : Fin 4) :
    (∀ u' : List (Fin 4), u ≠ u' ++ [invFreeGen a]) →
    reduceWord (u ++ [a]) = u ++ [a] := by
  intro hne
  have hred : IsReduced (u ++ [a]) := by
    induction u with
    | nil => trivial
    | cons x xs ih =>
        cases xs with
        | nil =>
            refine ⟨?_, trivial⟩
            intro hinv
            apply hne []
            have h1 := congrArg invFreeGen hinv
            rw [invFreeGen_invol] at h1
            simp [h1]
        | cons y ys =>
            refine ⟨hu.1, ih hu.2 (fun u' heq => hne (x :: u') (by simp [heq]))⟩
  exact reduceWord_of_isReduced hred

private lemma reduceWord_snoc_cancel (u : List (Fin 4)) (hu : IsReduced u) (a : Fin 4) :
    reduceWord ((u ++ [invFreeGen a]) ++ [a]) = u := by
  rw [List.append_assoc, reduceWord_append_right]
  have hcancel : reduceWord ([invFreeGen a] ++ [a]) = [] := by
    simp [reduceWord, reduceCons, invFreeGen_invol]
  rw [hcancel, List.append_nil, reduceWord_of_isReduced hu]

private lemma isReduced_init {u : List (Fin 4)} {x : Fin 4} (h : IsReduced (u ++ [x])) :
    IsReduced u := by
  induction u with
  | nil => trivial
  | cons a as ih =>
      cases as with
      | nil => trivial
      | cons b bs => exact ⟨h.1, ih h.2⟩

private lemma decideFreeGroupDP_iff (D : DominoInstance 4) :
    decideFreeGroupDP D = true ↔ Tileable freeGroup2FG D := by
  let S := pruneIter D D.numTiles (fun _ => true)
  have hfix : pruneStep D S = S := pruneIter_fixed D D.numTiles (fun _ => true) (countTrue_le _)
  constructor
  · intro hdec
    rw [decideFreeGroupDP, anyFin_eq_true] at hdec
    obtain ⟨t₀, ht₀⟩ := hdec
    have hstep_ok : ∀ (t : Fin D.numTiles), S t = true → ∀ (i : Fin 4),
        ∃ t' : Fin D.numTiles, S t' = true ∧ symCompat D i t t' = true := by
      intro t ht i
      have hp : pruneStep D S t = true := by rw [hfix]; exact ht
      simp only [pruneStep, Bool.and_eq_true] at hp
      have hi := allFin_eq_true.mp hp.2 i
      rw [anyFin_eq_true] at hi
      obtain ⟨t', ht'⟩ := hi
      simp only [Bool.and_eq_true] at ht'
      exact ⟨t', ht'⟩
    have htw_in : ∀ w : List (Fin 4), S (tileWord D S t₀ w) = true := by
      intro w
      induction hlen : w.length generalizing w with
      | zero =>
          cases w with
          | nil => exact ht₀
          | cons _ _ => simp at hlen
      | succ k ih =>
          cases hr : w.reverse with
          | nil =>
              have : w = [] := List.reverse_eq_nil_iff.mp hr
              subst this; simp at hlen
          | cons a revInit =>
              have hw : w = revInit.reverse ++ [a] := by
                have := congrArg List.reverse hr
                simpa using this
              rw [hw, tileWord_snoc]
              have hlen' : revInit.reverse.length = k := by
                rw [hw, List.length_append] at hlen
                simp at hlen
                rw [List.length_reverse]
                exact hlen
              have hprev : S (tileWord D S t₀ revInit.reverse) = true := ih revInit.reverse hlen'
              have hex : ∃ t' : Fin D.numTiles, (S t' && symCompat D a (tileWord D S t₀ revInit.reverse) t') = true := by
                obtain ⟨t', h1, h2⟩ := hstep_ok _ hprev a
                exact ⟨t', by simp [h1, h2]⟩
              obtain ⟨t', ht'⟩ := findFirstFin_exists hex
              rw [ht']
              have hspec := findFirstFin_some ht'
              simp only [Bool.and_eq_true] at hspec
              exact hspec.1
    have htw_edge : ∀ (u : List (Fin 4)) (a : Fin 4),
        symCompat D a (tileWord D S t₀ u) (tileWord D S t₀ (u ++ [a])) = true := by
      intro u a
      rw [tileWord_snoc]
      have hprev : S (tileWord D S t₀ u) = true := htw_in u
      have hex : ∃ t' : Fin D.numTiles, (S t' && symCompat D a (tileWord D S t₀ u) t') = true := by
        obtain ⟨t', h1, h2⟩ := hstep_ok _ hprev a
        exact ⟨t', by simp [h1, h2]⟩
      obtain ⟨t', ht'⟩ := findFirstFin_exists hex
      rw [ht']
      have hspec := findFirstFin_some ht'
      simp only [Bool.and_eq_true] at hspec
      exact hspec.2
    refine ⟨fun g => tileWord D S t₀ g.val, fun g i => ?_⟩
    cases hr : g.val.reverse with
    | nil =>
        have hg : g.val = [] := List.reverse_eq_nil_iff.mp hr
        have hmul : (freeGroup2FG.mul g (freeGroup2FG.gen i)).val = [] ++ [i] := by
          change reduceWord (g.val ++ [i]) = [i]
          rw [hg]; rfl
        dsimp only
        rw [hmul, hg]
        have he := htw_edge [] i
        simp only [symCompat, Bool.and_eq_true] at he
        exact he.1
    | cons last revInit =>
        have hg : g.val = revInit.reverse ++ [last] := by
          have := congrArg List.reverse hr
          simpa using this
        by_cases hinv : last = invFreeGen i
        · subst hinv
          have hu_red : IsReduced revInit.reverse := isReduced_init (hg ▸ g.property)
          have hmul : (freeGroup2FG.mul g (freeGroup2FG.gen i)).val = revInit.reverse := by
            change reduceWord (g.val ++ [i]) = revInit.reverse
            rw [hg]
            exact reduceWord_snoc_cancel revInit.reverse hu_red i
          dsimp only
          rw [hmul, hg]
          have he := htw_edge revInit.reverse (invFreeGen i)
          simp only [symCompat, invFreeGen_invol, Bool.and_eq_true] at he
          exact he.2
        · have hne : ∀ u' : List (Fin 4), g.val ≠ u' ++ [invFreeGen i] := by
            intro u' heq
            have hrev := congrArg List.reverse heq
            rw [hr, List.reverse_append] at hrev
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq] at hrev
            exact hinv hrev.1
          have hmul : (freeGroup2FG.mul g (freeGroup2FG.gen i)).val = g.val ++ [i] :=
            reduceWord_append_singleton g.val g.property i hne
          dsimp only
          rw [hmul]
          have he := htw_edge g.val i
          simp only [symCompat, Bool.and_eq_true] at he
          exact he.1
  · rintro ⟨c, hc⟩
    have hinv_iter : ∀ (k : Nat) (g : freeGroup2FG.Carrier),
        pruneIter D k (fun _ => true) (c g) = true := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro g
          rw [pruneIter_step_comm]
          simp only [pruneStep, Bool.and_eq_true]
          refine ⟨ih g, allFin_eq_true.mpr fun i => anyFin_eq_true.mpr ?_⟩
          refine ⟨c (freeGroup2FG.mul g (freeGroup2FG.gen i)), ?_⟩
          simp only [Bool.and_eq_true, symCompat]
          refine ⟨ih _, hc g i, ?_⟩
          have hback : freeGroup2FG.mul (freeGroup2FG.mul g (freeGroup2FG.gen i))
              (freeGroup2FG.gen (invFreeGen i)) = g := by
            rw [freeGroup2FG.mul_assoc]
            have hcan : freeGroup2FG.mul (freeGroup2FG.gen i) (freeGroup2FG.gen (invFreeGen i)) =
                freeGroup2FG.one := by
              apply Subtype.ext
              change reduceWord ([i] ++ [invFreeGen i]) = []
              simp [reduceWord, reduceCons]
            rw [hcan, freeGroup2FG.mul_one]
          have hrev := hc (freeGroup2FG.mul g (freeGroup2FG.gen i)) (invFreeGen i)
          rw [hback] at hrev
          exact hrev
    rw [decideFreeGroupDP, anyFin_eq_true]
    exact ⟨c freeGroup2FG.one, hinv_iter D.numTiles freeGroup2FG.one⟩

/-- Concrete non-degenerate tileable `DominoInstance 4` on `F₂` (2-coloring). -/
private def sampleTileableF2 : DominoInstance 4 where
  numTiles := 2
  compat := fun _ t₁ t₂ => decide (t₁ ≠ t₂)

/-- Concrete non-degenerate untileable `DominoInstance 4` on `F₂` (dead-end tile set). -/
private def sampleUntileableF2 : DominoInstance 4 where
  numTiles := 2
  compat := fun i t₁ t₂ =>
    if i.val = 0 then decide (t₁.val = 0 ∧ t₂.val = 1)
    else true

private lemma sampleTileableF2_ok :
    0 < sampleTileableF2.numTiles ∧
    decideFreeGroupDP sampleTileableF2 = true ∧
    Tileable freeGroup2FG sampleTileableF2 := by
  have hdec : decideFreeGroupDP sampleTileableF2 = true := by decide
  exact ⟨by decide, hdec, (decideFreeGroupDP_iff sampleTileableF2).mp hdec⟩

private lemma sampleUntileableF2_ok :
    0 < sampleUntileableF2.numTiles ∧
    decideFreeGroupDP sampleUntileableF2 = false ∧
    ¬ Tileable freeGroup2FG sampleUntileableF2 := by
  have hdec : decideFreeGroupDP sampleUntileableF2 = false := by decide
  refine ⟨by decide, hdec, fun h => ?_⟩
  have ht := (decideFreeGroupDP_iff sampleUntileableF2).mpr h
  rw [hdec] at ht
  cases ht

end OMA.S_mo_406067

theorem OMA.solution : type_of% @OMA.S_mo_406067.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by omega, by omega, by omega⟩, fun h => by unfold OMA.S_mo_406067.IsHyperbolicTessellation at h; omega,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  · intro _ _ H G T
    exact OMA.S_mo_406067.subgroup_transfer H G T
  · intro _ _ _ H G F
    exact OMA.S_mo_406067.finite_index_transfer H G F
  · refine ⟨OMA.S_mo_406067.surfaceGroup2FG, OMA.S_mo_406067.isSurfaceGroup2_surfaceGroup2FG, fun n hn => ?_⟩
    let H := OMA.S_mo_406067.surf2CoverFG n hn
    let T := OMA.S_mo_406067.surf2CoverTransversal n hn
    let F := OMA.S_mo_406067.surf2CoverDecomp n hn
    exact ⟨2 + 6 * n, H, ⟨T⟩, ⟨F⟩,
      OMA.S_mo_406067.subgroup_transfer H OMA.S_mo_406067.surfaceGroup2FG T,
      OMA.S_mo_406067.finite_index_transfer H OMA.S_mo_406067.surfaceGroup2FG F⟩
  · exact ⟨OMA.S_mo_406067.freeGroup2FG, OMA.S_mo_406067.decideFreeGroupDP,
      OMA.S_mo_406067.isFreeGroup2_freeGroup2FG, OMA.S_mo_406067.decideFreeGroupDP_iff,
      ⟨OMA.S_mo_406067.sampleTileableF2, OMA.S_mo_406067.sampleTileableF2_ok⟩,
      ⟨OMA.S_mo_406067.sampleUntileableF2, OMA.S_mo_406067.sampleUntileableF2_ok⟩⟩
