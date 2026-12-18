import OMAStatements.S_mo_57838

namespace OMA.S_mo_57838

/-!
Complete constructive first-principles proof for MathOverflow 57838.
Uses only `Mathlib.Init` with zero `Classical.choice`.
All helper definitions and lemmas are `private`; only `OMA.solution` is public.
-/

-- ============================================================================
-- Section 1: Basic Fin, List, Nodup, altSign, finSum, and finProd helpers
-- ============================================================================

private lemma mem_finList : ∀ {m : Nat} (i : Fin m), i ∈ finList m
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, ⟨j + 1, hj⟩ =>
    List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, mem_finList _, rfl⟩)

private lemma mem_tupleToList {α : Type} :
    ∀ {k : Nat} (v : Fin k → α) (i : Fin k), v i ∈ tupleToList v
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, v, ⟨j + 1, hj⟩ =>
    List.mem_cons_of_mem _
      (mem_tupleToList (fun t => v t.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

private lemma mem_tupleToList_iff {α : Type} :
    ∀ {k : Nat} (v : Fin k → α) (x : α), x ∈ tupleToList v ↔ ∃ i : Fin k, v i = x
  | 0, _, _ => ⟨fun h => False.elim (List.not_mem_nil h), fun ⟨i, _⟩ => Fin.elim0 i⟩
  | _ + 1, v, x => by
    simp only [tupleToList, List.mem_cons, mem_tupleToList_iff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      cases j with
      | zero => exact Or.inl rfl
      | succ t => exact Or.inr ⟨⟨t, Nat.lt_of_succ_lt_succ hj⟩, rfl⟩

private lemma nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj hf h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact h.1 (hf b a hfb ▸ hb)

private lemma nodup_filter_aux {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    rw [List.nodup_cons] at h
    cases hp : p a with
    | false =>
      simp only [List.filter_cons, hp]
      exact nodup_filter_aux p h.2
    | true =>
      simp only [List.filter_cons, hp, ite_true]
      rw [List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, nodup_filter_aux p h.2⟩

private lemma nodup_append_aux {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 → x ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: rest, l2, h1, h2, hdisj => by
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, nodup_append_aux h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hL | hR
    · exact h1.1 hL
    · exact hdisj a List.mem_cons_self hR

private lemma nodup_get_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | a :: rest, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | a :: rest, h, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    rw [List.nodup_cons] at h
    exfalso
    change a = rest.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ at heq
    exact h.1 (heq ▸ List.get_mem rest ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  | a :: rest, h, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    rw [List.nodup_cons] at h
    exfalso
    change rest.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ = a at heq
    exact h.1 (heq ▸ List.get_mem rest ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
  | _ :: rest, h, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    rw [List.nodup_cons] at h
    have hsub := nodup_get_inj h.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
    exact Fin.ext (congrArg (· + 1) (congrArg Fin.val hsub))

private lemma nodup_finList : ∀ {m : Nat}, (finList m).Nodup
  | 0 => List.nodup_nil
  | _ + 1 => by
    rw [finList, List.nodup_cons]
    refine ⟨?_, nodup_map_inj (fun x y hxy => Fin.ext (Nat.succ.inj (congrArg Fin.val hxy))) nodup_finList⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
    have hv := congrArg Fin.val hx
    simp only [Fin.val_succ] at hv
    omega

private lemma altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  unfold altSign
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ite_true, ite_false]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp only [h, h1, ite_true, ite_false]
    rfl

private lemma altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  unfold altSign
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp only [ha, hb, hab, ite_true]; rfl
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false]; rfl
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false]; rfl
  · have hab : (a + b) % 2 = 0 := by omega
    simp only [ha, hb, hab, ite_true, ite_false]; rfl

private lemma altSign_ne_zero (n : Nat) : altSign n ≠ 0 := by
  unfold altSign
  by_cases h : n % 2 = 0
  · simp only [h, ite_true]; omega
  · simp only [h, ite_false]; omega

private lemma finSum_succ {m : Nat} (f : Fin (m + 1) → Int) :
    finSum f = f ⟨0, Nat.zero_lt_succ m⟩ + finSum (fun i : Fin m => f i.succ) := rfl

private lemma finSum_zero : ∀ {m : Nat}, finSum (fun _ : Fin m => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by
    rw [finSum_succ, finSum_zero (m := m)]
    rfl

private lemma finSum_congr :
    ∀ {m : Nat} {f g : Fin m → Int}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    rw [finSum_succ f, finSum_succ g, h ⟨0, Nat.zero_lt_succ _⟩,
      finSum_congr (fun i => h i.succ)]

private lemma finSum_add :
    ∀ {m : Nat} (f g : Fin m → Int), finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    rw [finSum_succ, finSum_succ f, finSum_succ g,
      finSum_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

private lemma finSum_neg :
    ∀ {m : Nat} (f : Fin m → Int), finSum (fun i => -f i) = -finSum f
  | 0, _ => rfl
  | _ + 1, f => by
    rw [finSum_succ, finSum_succ f, finSum_neg (fun i => f i.succ)]
    omega

private lemma finSum_sub {m : Nat} (f g : Fin m → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + -g i) := by
    funext i; omega
  rw [h1, finSum_add, finSum_neg]
  omega

private lemma finSum_mul_left :
    ∀ {m : Nat} (c : Int) (f : Fin m → Int),
      finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by simp only [finSum, Int.mul_zero]
  | _ + 1, c, f => by
    rw [finSum_succ, finSum_succ f, finSum_mul_left c (fun i => f i.succ), Int.mul_add]

private lemma finSum_mul_right :
    ∀ {m : Nat} (f : Fin m → Int) (c : Int),
      finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => by simp only [finSum, Int.zero_mul]
  | _ + 1, f, c => by
    rw [finSum_succ, finSum_succ f, finSum_mul_right (fun i => f i.succ) c, Int.add_mul]

private lemma finSum_swap :
    ∀ {m n : Nat} (f : Fin m → Fin n → Int),
      finSum (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    change 0 = finSum (fun _ => 0)
    exact finSum_zero.symm
  | _ + 1, _, f => by
    rw [finSum_succ]
    rw [finSum_swap (fun i j => f i.succ j), ← finSum_add]
    rfl

private lemma finSum_eq_single :
    ∀ {m : Nat} (k : Fin m) (f : Fin m → Int),
      (∀ i, i ≠ k → f i = 0) → finSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | _ + 1, ⟨0, _⟩, f, h => by
    rw [finSum_succ]
    have h0 : finSum (fun i => f i.succ) = 0 := by
      rw [finSum_congr (fun i => h i.succ (fun heq => by
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ] at hv
        omega))]
      exact finSum_zero
    rw [h0, Int.add_zero]
  | _ + 1, ⟨k + 1, hk⟩, f, h => by
    rw [finSum_succ]
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = 0 := h ⟨0, Nat.zero_lt_succ _⟩ (fun heq => by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega)
    rw [h0, Int.zero_add]
    exact finSum_eq_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ) (fun i hi => by
      apply h i.succ
      intro heq
      apply hi
      apply Fin.ext
      have hv := congrArg Fin.val heq
      simp only [Fin.val_succ] at hv
      dsimp only
      omega)

private lemma finSum_eq_two :
    ∀ {m : Nat} (a b : Fin m), a.val < b.val → ∀ (f : Fin m → Int),
      (∀ i, i ≠ a → i ≠ b → f i = 0) → finSum f = f a + f b
  | 0, a, _, _, _, _ => Fin.elim0 a
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, hab, _, _ => by dsimp only at hab; omega
  | _ + 1, ⟨0, _⟩, ⟨b + 1, hb⟩, _, f, h => by
    rw [finSum_succ]
    congr 1
    exact finSum_eq_single ⟨b, Nat.lt_of_succ_lt_succ hb⟩ (fun i => f i.succ) (fun i hi => by
      apply h i.succ
      · intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ] at hv
        omega
      · intro heq
        apply hi
        apply Fin.ext
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ] at hv
        dsimp only
        omega)
  | _ + 1, ⟨a + 1, _⟩, ⟨0, _⟩, hab, _, _ => by dsimp only at hab; omega
  | _ + 1, ⟨a + 1, ha⟩, ⟨b + 1, hb⟩, hab, f, h => by
    rw [finSum_succ]
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = 0 := h ⟨0, Nat.zero_lt_succ _⟩
      (fun heq => by have hv := congrArg Fin.val heq; dsimp only at hv; omega)
      (fun heq => by have hv := congrArg Fin.val heq; dsimp only at hv; omega)
    rw [h0, Int.zero_add]
    have hab' : a < b := by dsimp only at hab; omega
    exact finSum_eq_two ⟨a, Nat.lt_of_succ_lt_succ ha⟩ ⟨b, Nat.lt_of_succ_lt_succ hb⟩
      hab' (fun i => f i.succ) (fun i hia hib => by
        apply h i.succ
        · intro heq; apply hia; apply Fin.ext
          have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; dsimp only; omega
        · intro heq; apply hib; apply Fin.ext
          have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; dsimp only; omega)

private lemma finSum_split_last :
    ∀ {m : Nat} (f : Fin (m + 1) → Int),
      finSum f = finSum (fun i : Fin m => f ⟨i.val, by omega⟩) + f ⟨m, Nat.lt_succ_self m⟩
  | 0, f => by
    change f ⟨0, Nat.zero_lt_succ 0⟩ + 0 = 0 + f ⟨0, Nat.zero_lt_succ 0⟩
    omega
  | m + 1, f => by
    rw [finSum_succ f, finSum_succ (fun i : Fin (m + 1) => f ⟨i.val, by omega⟩)]
    rw [finSum_split_last (fun i : Fin (m + 1) => f i.succ)]
    have hHead : f ⟨(⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val, by omega⟩ = f ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    have hTail :
        (fun i : Fin m => f (⟨i.val, by omega⟩ : Fin (m + 1)).succ) =
        (fun i : Fin m => f ⟨i.succ.val, by omega⟩) := by
      funext i; rfl
    have hLast : f (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    rw [hHead, hTail, hLast]
    omega

private lemma finSum_telescoping :
    ∀ {m : Nat} (g : Fin (m + 1) → Int),
      finSum (fun j : Fin m => g ⟨j.val, by omega⟩ - g ⟨j.val + 1, by omega⟩) =
      g ⟨0, Nat.zero_lt_succ m⟩ - g ⟨m, Nat.lt_succ_self m⟩
  | 0, g => by
    change 0 = g ⟨0, Nat.zero_lt_succ 0⟩ - g ⟨0, Nat.zero_lt_succ 0⟩
    omega
  | m + 1, g => by
    rw [finSum_succ]
    have ih := finSum_telescoping (fun j : Fin (m + 1) => g j.succ)
    have hEq :
        finSum (fun j : Fin m => g ⟨j.succ.val, by omega⟩ - g ⟨j.succ.val + 1, by omega⟩) =
        g ⟨1, by omega⟩ - g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := ih
    have h0 : g ⟨(⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val, by omega⟩ = g ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    have h1 : g ⟨(⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).val + 1, by omega⟩ = g ⟨1, by omega⟩ := rfl
    rw [h0, h1, hEq]
    omega

-- ============================================================================
-- Section 2: Simplicial face identities and coboundary complex
-- ============================================================================

private lemma face_face_le {α : Type} {k : Nat} (i : Fin (k + 2)) (j : Fin (k + 3))
    (hij : i.val < j.val) (v : Fin (k + 3) → α) :
    face i (face j v) = face ⟨j.val - 1, by omega⟩ (face ⟨i.val, by omega⟩ v) := by
  funext t
  simp only [face]
  by_cases hti : t.val < i.val
  · have htj : t.val < j.val := by omega
    have htj1 : t.val < j.val - 1 := by omega
    simp only [hti, htj, htj1, dite_true]
  · by_cases htj1 : t.val < j.val - 1
    · have ht1j : t.val + 1 < j.val := by omega
      simp only [hti, htj1, ht1j, dite_true, dite_false]
    · have ht1j : ¬ (t.val + 1 < j.val) := by omega
      have ht1i : ¬ (t.val + 1 < i.val) := by omega
      simp only [hti, htj1, ht1j, ht1i, dite_false]

private lemma double_face_sum_zero {α : Type} {k : Nat} (F : (Fin (k + 1) → α) → Int)
    (v : Fin (k + 3) → α) :
    finSum (fun j : Fin (k + 3) =>
      altSign j.val * finSum (fun i : Fin (k + 2) =>
        altSign i.val * F (face i (face j v)))) = 0 := by
  let term : Fin (k + 3) → Fin (k + 2) → Int := fun j i =>
    altSign j.val * (altSign i.val * F (face i (face j v)))
  have hL :
      finSum (fun j : Fin (k + 3) =>
        altSign j.val * finSum (fun i : Fin (k + 2) =>
          altSign i.val * F (face i (face j v)))) =
      finSum (fun j => finSum (fun i => term j i)) := by
    apply finSum_congr
    intro j
    rw [← finSum_mul_left]
  rw [hL]
  let low : Fin (k + 3) → Fin (k + 2) → Int := fun j i =>
    if i.val < j.val then term j i else 0
  let high : Fin (k + 3) → Fin (k + 2) → Int := fun j i =>
    if i.val < j.val then 0 else term j i
  have hSplit :
      finSum (fun j => finSum (fun i => term j i)) =
      finSum (fun j => finSum (fun i => low j i)) +
      finSum (fun j => finSum (fun i => high j i)) := by
    rw [← finSum_add]
    apply finSum_congr
    intro j
    rw [← finSum_add]
    apply finSum_congr
    intro i
    simp only [low, high]
    by_cases h : i.val < j.val
    · simp only [h, ite_true, Int.add_zero]
    · simp only [h, ite_false, Int.zero_add]
  rw [hSplit]
  have hLow0 :
      finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => low j i)) =
      finSum (fun j' : Fin (k + 2) => finSum (fun i : Fin (k + 2) => low j'.succ i)) := by
    rw [finSum_succ]
    have hz : finSum (fun i : Fin (k + 2) => low ⟨0, Nat.zero_lt_succ _⟩ i) = 0 := by
      have h0 : ∀ i : Fin (k + 2), low ⟨0, Nat.zero_lt_succ _⟩ i = 0 := fun i => by
        simp only [low]
        have : ¬ (i.val < 0) := by omega
        simp only [this, ite_false]
      rw [finSum_congr h0]
      exact finSum_zero
    rw [hz, Int.zero_add]
  have hHighLast :
      finSum (fun j : Fin (k + 3) => finSum (fun i : Fin (k + 2) => high j i)) =
      finSum (fun j' : Fin (k + 2) => finSum (fun i : Fin (k + 2) => high ⟨j'.val, by omega⟩ i)) := by
    rw [finSum_split_last]
    have hz : finSum (fun i : Fin (k + 2) => high ⟨k + 2, Nat.lt_succ_self (k + 2)⟩ i) = 0 := by
      have h0 : ∀ i : Fin (k + 2), high ⟨k + 2, Nat.lt_succ_self (k + 2)⟩ i = 0 := fun i => by
        simp only [high]
        have hi : i.val < k + 2 := i.isLt
        simp only [hi, ite_true]
      rw [finSum_congr h0]
      exact finSum_zero
    rw [hz, Int.add_zero]
  rw [hLow0, hHighLast, finSum_swap (f := fun j' i => high ⟨j'.val, by omega⟩ i), ← finSum_add]
  have hPair : ∀ j' : Fin (k + 2),
      finSum (fun i : Fin (k + 2) => low j'.succ i) +
      finSum (fun i : Fin (k + 2) => high ⟨i.val, by omega⟩ j') = 0 := by
    intro j'
    rw [← finSum_add]
    have hCell : ∀ i : Fin (k + 2), low j'.succ i + high ⟨i.val, by omega⟩ j' = 0 := by
      intro i
      simp only [low, high, term, Fin.val_succ]
      by_cases hij : i.val < j'.val + 1
      · have hnot : ¬ (j'.val < i.val) := by omega
        simp only [hij, hnot, ite_true, ite_false]
        have hij' : i.val < j'.succ.val := by simp only [Fin.val_succ]; omega
        have hface := face_face_le i j'.succ hij' v
        have hsub : (⟨j'.succ.val - 1, by omega⟩ : Fin (k + 2)) = j' := by
          apply Fin.ext; simp only [Fin.val_succ]; omega
        rw [hface, hsub, altSign_succ]
        have hcomm :
            altSign i.val * (altSign j'.val * F (face j' (face ⟨i.val, by omega⟩ v))) =
            altSign j'.val * (altSign i.val * F (face j' (face ⟨i.val, by omega⟩ v))) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (altSign i.val) (altSign j'.val)]
        rw [hcomm, Int.neg_mul]
        omega
      · have hlt : j'.val < i.val := by omega
        simp only [hij, hlt, ite_true, ite_false, Int.add_zero]
    rw [finSum_congr hCell]
    exact finSum_zero
  rw [finSum_congr hPair]
  exact finSum_zero

private lemma coboundary_coboundary {V k : Nat} (c : Cochain V k)
    (v : Fin (k + 3) → Fin V) :
    coboundary (coboundary c) v = 0 :=
  double_face_sum_zero c v

private lemma pullback_coboundary {K L : FinSimpComplex} (f : SimpMap K L) {k : Nat}
    (c : Cochain L.numVerts k) (v : Fin (k + 2) → Fin K.numVerts) :
    pullback f (coboundary c) v = coboundary (pullback f c) v := by
  simp only [pullback, coboundary]
  apply finSum_congr
  intro i
  congr 1
  congr 1
  funext j
  simp only [face]
  split <;> rfl

private lemma coboundary_zero {V k : Nat} (v : Fin (k + 2) → Fin V) :
    coboundary (fun _ : Fin (k + 1) → Fin V => (0 : Int)) v = 0 := by
  simp only [coboundary]
  rw [finSum_congr (fun i => Int.mul_zero _)]
  exact finSum_zero

private lemma coboundary_neg {V k : Nat} (u : Cochain V k) (v : Fin (k + 2) → Fin V) :
    coboundary (fun w => -u w) v = -coboundary u v := by
  simp only [coboundary]
  rw [← finSum_neg]
  apply finSum_congr
  intro i
  rw [Int.mul_neg]

private lemma coboundary_add {V k : Nat} (u1 u2 : Cochain V k) (v : Fin (k + 2) → Fin V) :
    coboundary (fun w => u1 w + u2 w) v = coboundary u1 v + coboundary u2 v := by
  simp only [coboundary]
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [Int.mul_add]

-- ============================================================================
-- Section 3: Prism operator, contiguity chain homotopy, homotopy invariance
-- ============================================================================

private def prism {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (j : Fin (k + 1)) (v : Fin (k + 1) → Fin K.numVerts) : Fin (k + 2) → Fin L.numVerts :=
  fun t =>
    if h : t.val ≤ j.val then
      f.toFun (v ⟨t.val, by omega⟩)
    else
      g.toFun (v ⟨t.val - 1, by omega⟩)

private lemma memTuple_prism {K L : FinSimpComplex} {f g : SimpMap K L}
    (hCont : Contiguous f g) {k : Nat} (j : Fin (k + 1))
    (v : Fin (k + 1) → Fin K.numVerts) (hv : memTuple K v = true) :
    memTuple L (prism f g j v) = true := by
  have hU := hCont (tupleToList v) hv
  apply L.simplex_subset hU
  intro x hx
  rcases (mem_tupleToList_iff (prism f g j v) x).mp hx with ⟨t, rfl⟩
  simp only [prism]
  by_cases ht : t.val ≤ j.val
  · simp only [ht, dite_true]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v ⟨t.val, by omega⟩, mem_tupleToList v _, rfl⟩)
  · simp only [ht, dite_false]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v ⟨t.val - 1, by omega⟩, mem_tupleToList v _, rfl⟩)

private lemma face_prism_lt {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (i : Fin (k + 3)) (j : Fin (k + 2)) (hij : i.val < j.val)
    (w : Fin (k + 2) → Fin K.numVerts) :
    face i (prism f g j w) = prism f g ⟨j.val - 1, by omega⟩ (face ⟨i.val, by omega⟩ w) := by
  funext t
  simp only [face, prism]
  by_cases hti : t.val < i.val
  · have htj : t.val ≤ j.val := by omega
    have htj1 : t.val ≤ j.val - 1 := by omega
    simp only [hti, htj, htj1, dite_true]
  · by_cases htj1 : t.val ≤ j.val - 1
    · have ht1j : t.val + 1 ≤ j.val := by omega
      simp only [hti, htj1, ht1j, dite_true, dite_false]
    · have ht1j : ¬ (t.val + 1 ≤ j.val) := by omega
      have ht1i : ¬ (t.val - 1 < i.val) := by omega
      simp only [hti, htj1, ht1j, ht1i, dite_false]
      congr 2
      apply Fin.ext
      dsimp only
      omega

private lemma face_prism_gt {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (i : Fin (k + 3)) (j : Fin (k + 2)) (hij : j.val + 1 < i.val)
    (w : Fin (k + 2) → Fin K.numVerts) :
    face i (prism f g j w) = prism f g ⟨j.val, by omega⟩ (face ⟨i.val - 1, by omega⟩ w) := by
  funext t
  simp only [face, prism]
  by_cases htj : t.val ≤ j.val
  · have hti : t.val < i.val := by omega
    have hti1 : t.val < i.val - 1 := by omega
    simp only [htj, hti, hti1, dite_true]
  · by_cases hti : t.val < i.val
    · have hti1 : t.val - 1 < i.val - 1 := by omega
      simp only [htj, hti, hti1, dite_true, dite_false]
    · have ht1j : ¬ (t.val + 1 ≤ j.val) := by omega
      have hti1 : ¬ (t.val - 1 < i.val - 1) := by omega
      simp only [htj, hti, ht1j, hti1, dite_false]
      congr 2
      apply Fin.ext
      dsimp only
      omega

private def mixTuple {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (j : Fin (k + 3)) (w : Fin (k + 2) → Fin K.numVerts) : Fin (k + 2) → Fin L.numVerts :=
  fun t =>
    if t.val < j.val then f.toFun (w t) else g.toFun (w t)

private lemma face_prism_eq {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (j : Fin (k + 2)) (w : Fin (k + 2) → Fin K.numVerts) :
    face ⟨j.val, by omega⟩ (prism f g j w) = mixTuple f g ⟨j.val, by omega⟩ w := by
  funext t
  simp only [face, prism, mixTuple]
  by_cases ht : t.val < j.val
  · have htle : t.val ≤ j.val := by omega
    simp only [ht, htle, dite_true, ite_true]
  · have ht1 : ¬ (t.val + 1 ≤ j.val) := by omega
    simp only [ht, ht1, dite_false, ite_false]
    exact congrArg g.toFun (congrArg w (Fin.ext (by dsimp only; omega)))

private lemma face_prism_succ {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (j : Fin (k + 2)) (w : Fin (k + 2) → Fin K.numVerts) :
    face ⟨j.val + 1, by omega⟩ (prism f g j w) = mixTuple f g ⟨j.val + 1, by omega⟩ w := by
  funext t
  simp only [face, prism, mixTuple]
  by_cases ht : t.val < j.val + 1
  · have htle : t.val ≤ j.val := by omega
    simp only [ht, htle, dite_true, ite_true]
  · have ht1 : ¬ (t.val + 1 ≤ j.val) := by omega
    simp only [ht, ht1, dite_false, ite_false]
    exact congrArg g.toFun (congrArg w (Fin.ext (by dsimp only; omega)))

private def prismOp {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (c : Cochain L.numVerts (k + 1)) : Cochain K.numVerts k :=
  fun v => finSum (fun j : Fin (k + 1) => altSign j.val * c (prism f g j v))

private lemma prism_chain_homotopy {K L : FinSimpComplex} (f g : SimpMap K L) {k : Nat}
    (c : Cochain L.numVerts (k + 1)) (w : Fin (k + 2) → Fin K.numVerts) :
    coboundary (prismOp f g c) w + prismOp f g (coboundary c) w =
    pullback g c w - pullback f c w := by
  have h1 :
      coboundary (prismOp f g c) w =
      finSum (fun i : Fin (k + 2) => finSum (fun j : Fin (k + 1) =>
        altSign i.val * (altSign j.val * c (prism f g j (face i w))))) := by
    simp only [coboundary, prismOp]
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
  have h2 :
      prismOp f g (coboundary c) w =
      finSum (fun j : Fin (k + 2) => finSum (fun i : Fin (k + 3) =>
        altSign j.val * (altSign i.val * c (face i (prism f g j w))))) := by
    simp only [prismOp, coboundary]
    apply finSum_congr
    intro j
    rw [← finSum_mul_left]
  rw [h1, h2]
  let T : Fin (k + 2) → Fin (k + 3) → Int := fun j i =>
    altSign j.val * (altSign i.val * c (face i (prism f g j w)))
  let Tlt : Fin (k + 2) → Fin (k + 3) → Int := fun j i => if i.val < j.val then T j i else 0
  let Tdiag : Fin (k + 2) → Fin (k + 3) → Int := fun j i =>
    if i.val = j.val ∨ i.val = j.val + 1 then T j i else 0
  let Tgt : Fin (k + 2) → Fin (k + 3) → Int := fun j i => if j.val + 1 < i.val then T j i else 0
  have hSplit2 :
      finSum (fun j => finSum (fun i => T j i)) =
      finSum (fun j => finSum (fun i => Tlt j i)) +
      finSum (fun j => finSum (fun i => Tdiag j i)) +
      finSum (fun j => finSum (fun i => Tgt j i)) := by
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro j
    rw [← finSum_add, ← finSum_add]
    apply finSum_congr; intro i
    simp only [Tlt, Tdiag, Tgt]
    by_cases hlt : i.val < j.val
    · have h1' : ¬ (i.val = j.val ∨ i.val = j.val + 1) := by omega
      have h2' : ¬ (j.val + 1 < i.val) := by omega
      simp only [hlt, h1', h2', ite_true, ite_false, Int.add_zero]
    · by_cases hd : i.val = j.val ∨ i.val = j.val + 1
      · have h2' : ¬ (j.val + 1 < i.val) := by omega
        simp only [hlt, hd, h2', ite_true, ite_false, Int.zero_add, Int.add_zero]
      · have hgt : j.val + 1 < i.val := by omega
        simp only [hlt, hd, hgt, ite_true, ite_false, Int.zero_add]
  let S : Fin (k + 2) → Fin (k + 1) → Int := fun i j =>
    altSign i.val * (altSign j.val * c (prism f g j (face i w)))
  let Sle : Fin (k + 2) → Fin (k + 1) → Int := fun i j => if i.val ≤ j.val then S i j else 0
  let Sgt : Fin (k + 2) → Fin (k + 1) → Int := fun i j => if j.val < i.val then S i j else 0
  have hSplit1 :
      finSum (fun i => finSum (fun j => S i j)) =
      finSum (fun i => finSum (fun j => Sle i j)) +
      finSum (fun i => finSum (fun j => Sgt i j)) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_add]
    apply finSum_congr; intro j
    simp only [Sle, Sgt]
    by_cases hle : i.val ≤ j.val
    · have hgt : ¬ (j.val < i.val) := by omega
      simp only [hle, hgt, ite_true, ite_false, Int.add_zero]
    · have hgt : j.val < i.val := by omega
      simp only [hle, hgt, ite_true, ite_false, Int.zero_add]
  have hCanc1 :
      finSum (fun i => finSum (fun j => Sle i j)) +
      finSum (fun j => finSum (fun i => Tlt j i)) = 0 := by
    have hTlt1 :
        finSum (fun j : Fin (k + 2) => finSum (fun i : Fin (k + 3) => Tlt j i)) =
        finSum (fun j' : Fin (k + 1) => finSum (fun i : Fin (k + 3) => Tlt j'.succ i)) := by
      rw [finSum_succ]
      have hz : finSum (fun i : Fin (k + 3) => Tlt ⟨0, Nat.zero_lt_succ _⟩ i) = 0 := by
        have h0 : ∀ i : Fin (k + 3), Tlt ⟨0, Nat.zero_lt_succ _⟩ i = 0 := fun i => by
          simp only [Tlt]
          have : ¬ (i.val < 0) := by omega
          simp only [this, ite_false]
        rw [finSum_congr h0]
        exact finSum_zero
      rw [hz, Int.zero_add]
    have hTlt2 :
        finSum (fun j' : Fin (k + 1) => finSum (fun i : Fin (k + 3) => Tlt j'.succ i)) =
        finSum (fun j' : Fin (k + 1) => finSum (fun i' : Fin (k + 2) => Tlt j'.succ ⟨i'.val, by omega⟩)) := by
      apply finSum_congr; intro j'
      rw [finSum_split_last]
      have hz : Tlt j'.succ ⟨k + 2, Nat.lt_succ_self _⟩ = 0 := by
        simp only [Tlt]
        have : ¬ (k + 2 < j'.succ.val) := by have := j'.isLt; simp only [Fin.val_succ]; omega
        simp only [this, ite_false]
      rw [hz, Int.add_zero]
    rw [hTlt1, hTlt2, finSum_swap (f := Sle), ← finSum_add]
    have hRow : ∀ j' : Fin (k + 1),
        finSum (fun i : Fin (k + 2) => Sle i j') +
        finSum (fun i' : Fin (k + 2) => Tlt j'.succ ⟨i'.val, by omega⟩) = 0 := by
      intro j'
      rw [← finSum_add]
      have hCell : ∀ i' : Fin (k + 2), Sle i' j' + Tlt j'.succ ⟨i'.val, by omega⟩ = 0 := by
        intro i'
        simp only [Sle, Tlt, S, T]
        by_cases hle : i'.val ≤ j'.val
        · have hlt : i'.val < j'.succ.val := by simp only [Fin.val_succ]; omega
          simp only [hle, hlt, ite_true]
          have hfp := face_prism_lt f g ⟨i'.val, by omega⟩ j'.succ hlt w
          have hsub : (⟨j'.succ.val - 1, by omega⟩ : Fin (k + 1)) = j' := by
            apply Fin.ext; simp only [Fin.val_succ]; omega
          rw [hfp, hsub]
          have hfin : (⟨i'.val, by omega⟩ : Fin (k + 2)) = i' := Fin.ext rfl
          rw [hfin]
          simp only [Fin.val_succ, altSign_succ]
          have hcomm :
              -altSign j'.val * (altSign i'.val * c (prism f g j' (face i' w))) =
              -(altSign i'.val * (altSign j'.val * c (prism f g j' (face i' w)))) := by
            rw [Int.neg_mul, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (altSign j'.val) (altSign i'.val)]
          rw [hcomm]
          omega
        · have hlt : ¬ (i'.val < j'.succ.val) := by simp only [Fin.val_succ]; omega
          simp only [hle, hlt, ite_false, Int.add_zero]
      rw [finSum_congr hCell]
      exact finSum_zero
    rw [finSum_congr hRow]
    exact finSum_zero
  have hCanc2 :
      finSum (fun i => finSum (fun j => Sgt i j)) +
      finSum (fun j => finSum (fun i => Tgt j i)) = 0 := by
    have hTgt1 :
        finSum (fun j : Fin (k + 2) => finSum (fun i : Fin (k + 3) => Tgt j i)) =
        finSum (fun j' : Fin (k + 1) => finSum (fun i : Fin (k + 3) => Tgt ⟨j'.val, by omega⟩ i)) := by
      rw [finSum_split_last]
      have hz : finSum (fun i : Fin (k + 3) => Tgt ⟨k + 1, Nat.lt_succ_self _⟩ i) = 0 := by
        have h0 : ∀ i : Fin (k + 3), Tgt ⟨k + 1, Nat.lt_succ_self _⟩ i = 0 := fun i => by
          simp only [Tgt]
          have : ¬ (k + 1 + 1 < i.val) := by omega
          simp only [this, ite_false]
        rw [finSum_congr h0]
        exact finSum_zero
      rw [hz, Int.add_zero]
    have hTgt2 :
        finSum (fun j' : Fin (k + 1) => finSum (fun i : Fin (k + 3) => Tgt ⟨j'.val, by omega⟩ i)) =
        finSum (fun j' : Fin (k + 1) => finSum (fun i' : Fin (k + 2) => Tgt ⟨j'.val, by omega⟩ i'.succ)) := by
      apply finSum_congr; intro j'
      rw [finSum_succ]
      have hz : Tgt ⟨j'.val, by omega⟩ ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
        simp only [Tgt]
        have : ¬ (j'.val + 1 < 0) := by omega
        simp only [this, ite_false]
      rw [hz, Int.zero_add]
    rw [hTgt1, hTgt2, finSum_swap (f := Sgt), ← finSum_add]
    have hRow : ∀ j' : Fin (k + 1),
        finSum (fun i : Fin (k + 2) => Sgt i j') +
        finSum (fun i' : Fin (k + 2) => Tgt ⟨j'.val, by omega⟩ i'.succ) = 0 := by
      intro j'
      rw [← finSum_add]
      have hCell : ∀ i' : Fin (k + 2), Sgt i' j' + Tgt ⟨j'.val, by omega⟩ i'.succ = 0 := by
        intro i'
        simp only [Sgt, Tgt, S, T]
        by_cases hgt : j'.val < i'.val
        · have hgt1 : j'.val + 1 < i'.succ.val := by simp only [Fin.val_succ]; omega
          simp only [hgt, hgt1, ite_true]
          have hfp := face_prism_gt f g i'.succ ⟨j'.val, by omega⟩ hgt1 w
          have hsub : (⟨i'.succ.val - 1, by omega⟩ : Fin (k + 2)) = i' := by
            apply Fin.ext; simp only [Fin.val_succ]; omega
          rw [hfp, hsub]
          simp only [Fin.val_succ, altSign_succ]
          have hcomm :
              altSign j'.val * (-altSign i'.val * c (prism f g j' (face i' w))) =
              -(altSign i'.val * (altSign j'.val * c (prism f g j' (face i' w)))) := by
            rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, ← Int.mul_assoc,
              Int.mul_comm (altSign j'.val) (altSign i'.val)]
          rw [hcomm]
          omega
        · have hgt1 : ¬ (j'.val + 1 < i'.succ.val) := by simp only [Fin.val_succ]; omega
          simp only [hgt, hgt1, ite_false, Int.add_zero]
      rw [finSum_congr hCell]
      exact finSum_zero
    rw [finSum_congr hRow]
    exact finSum_zero
  have hDiag :
      finSum (fun j : Fin (k + 2) => finSum (fun i : Fin (k + 3) => Tdiag j i)) =
      pullback g c w - pullback f c w := by
    have hRow : ∀ j : Fin (k + 2),
        finSum (fun i : Fin (k + 3) => Tdiag j i) =
        c (mixTuple f g ⟨j.val, by omega⟩ w) - c (mixTuple f g ⟨j.val + 1, by omega⟩ w) := by
      intro j
      have hlt_jj : (⟨j.val, by omega⟩ : Fin (k + 3)).val < (⟨j.val + 1, by omega⟩ : Fin (k + 3)).val := by
        dsimp only; omega
      rw [finSum_eq_two ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ hlt_jj]
      · simp only [Tdiag, T, Or.inl, Or.inr, ite_true, face_prism_eq, face_prism_succ, altSign_succ]
        have hsq : altSign j.val * altSign j.val = 1 := by
          unfold altSign
          by_cases h : j.val % 2 = 0 <;> simp only [h, ite_true, ite_false] <;> rfl
        rw [← Int.mul_assoc, hsq, Int.one_mul, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, hsq, Int.one_mul]
        omega
      · intro i hia hib
        simp only [Tdiag]
        have hne : ¬ (i.val = j.val ∨ i.val = j.val + 1) := by
          rintro (h1' | h2')
          · exact hia (Fin.ext h1')
          · exact hib (Fin.ext h2')
        simp only [hne, ite_false]
    rw [finSum_congr hRow, finSum_telescoping (fun j : Fin (k + 3) => c (mixTuple f g j w))]
    have h0 : mixTuple f g ⟨0, Nat.zero_lt_succ _⟩ w = fun t => g.toFun (w t) := by
      funext t
      simp only [mixTuple]
      have : ¬ (t.val < 0) := by omega
      simp only [this, ite_false]
    have hLast : mixTuple f g ⟨k + 2, Nat.lt_succ_self _⟩ w = fun t => f.toFun (w t) := by
      funext t
      simp only [mixTuple, t.isLt, ite_true]
    rw [h0, hLast]
    rfl
  rw [hSplit1, hSplit2]
  omega

private lemma contiguous_coboundary {K L : FinSimpComplex} {f g : SimpMap K L}
    (hCont : Contiguous f g) {m : Nat} (c : Cochain L.numVerts (m + 1))
    (hc : IsCocycle L (m + 1) c) :
    IsCoboundary K m (fun v => pullback g c v - pullback f c v) := by
  refine ⟨prismOp f g c, ?_⟩
  intro w hw
  have hch := prism_chain_homotopy f g c w
  have hzero : prismOp f g (coboundary c) w = 0 := by
    simp only [prismOp]
    rw [finSum_congr (fun j => by
      rw [hc (prism f g j w) (memTuple_prism hCont j w hw), Int.mul_zero])]
    exact finSum_zero
  rw [hzero, Int.add_zero] at hch
  exact hch

private lemma simpHomotopic_coboundary {K L : FinSimpComplex} {f g : SimpMap K L}
    (hHom : SimpHomotopic f g) {m : Nat} (c : Cochain L.numVerts (m + 1))
    (hc : IsCocycle L (m + 1) c) :
    IsCoboundary K m (fun v => pullback g c v - pullback f c v) := by
  induction hHom with
  | refl f =>
    refine ⟨fun _ => 0, ?_⟩
    intro v _
    rw [coboundary_zero]
    dsimp only
    omega
  | step hCont =>
    exact contiguous_coboundary hCont c hc
  | symm _ ih =>
    rcases ih with ⟨u, hu⟩
    refine ⟨fun w => -u w, ?_⟩
    intro v hv
    have h1 := hu v hv
    dsimp only at h1 ⊢
    rw [coboundary_neg, h1]
    omega
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨u1, hu1⟩
    rcases ih2 with ⟨u2, hu2⟩
    refine ⟨fun w => u1 w + u2 w, ?_⟩
    intro v hv
    have h1 := hu1 v hv
    have h2 := hu2 v hv
    dsimp only at h1 h2 ⊢
    rw [coboundary_add, h1, h2]
    omega

-- ============================================================================
-- Section 4: Fundamental sphere cocycle, sphere pairing, and non-contractibility
-- ============================================================================

private lemma isTopFacetPerm_iff {m : Nat} (v : Fin (m + 2) → Fin (m + 3)) :
    isTopFacetPerm v = true ↔
      (∀ i : Fin (m + 2), (v i).val < m + 2) ∧
      (∀ i j : Fin (m + 2), i.val < j.val → v i ≠ v j) := by
  unfold isTopFacetPerm
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => of_decide_eq_true (h1 i (mem_finList i)), ?_⟩
    intro i j hij
    have h2' := List.all_eq_true.mp (h2 i (mem_finList i)) j (mem_finList j)
    simp only [decide_eq_true hij, Bool.not_true, Bool.false_or, Bool.not_eq_true',
      decide_eq_false_iff_not] at h2'
    exact h2'
  · rintro ⟨h1, h2⟩
    refine ⟨fun i _ => decide_eq_true (h1 i), fun i _ => List.all_eq_true.mpr (fun j _ => ?_)⟩
    by_cases hij : i.val < j.val
    · simp only [decide_eq_true hij, Bool.not_true, Bool.false_or, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact h2 i j hij
    · simp only [decide_eq_false hij, Bool.not_false, Bool.true_or]

private lemma isTopFacetPerm_inj {m : Nat} {v : Fin (m + 2) → Fin (m + 3)}
    (hv : isTopFacetPerm v = true) {i j : Fin (m + 2)} (h : v i = v j) : i = j := by
  have h2 := ((isTopFacetPerm_iff v).mp hv).2
  apply Fin.ext
  by_cases hlt : i.val < j.val
  · exact absurd h (h2 i j hlt)
  · by_cases hgt : j.val < i.val
    · exact absurd h.symm (h2 j i hgt)
    · omega

private lemma omegaSphere_const (m : Nat) (x : Fin (m + 3)) :
    omegaSphere m (fun _ => x) = 0 := by
  unfold omegaSphere
  have hF : isTopFacetPerm (fun _ : Fin (m + 2) => x) = false := by
    cases h : isTopFacetPerm (fun _ : Fin (m + 2) => x) with
    | false => rfl
    | true =>
      have hinj := isTopFacetPerm_inj h (i := ⟨0, Nat.zero_lt_succ _⟩)
        (j := ⟨1, by omega⟩) rfl
      have hv := congrArg Fin.val hinj
      dsimp only at hv
      omega
  rw [hF]
  rfl

private lemma pigeonhole_fin :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n),
      ∃ a b : Fin (n + 1), a.val < b.val ∧ f a = f b
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let hitsN : List (Fin (n + 2)) := (finList (n + 2)).filter (fun i => decide ((f i).val = n))
    match hHits : hitsN with
    | [] =>
      have hlt : ∀ i : Fin (n + 2), (f i).val < n := by
        intro i
        have hne : (f i).val ≠ n := by
          intro heq
          have hmem : i ∈ hitsN := List.mem_filter.mpr ⟨mem_finList i, decide_eq_true heq⟩
          rw [hHits] at hmem
          exact nomatch hmem
        have := (f i).isLt
        omega
      let g : Fin (n + 1) → Fin n := fun i => ⟨(f ⟨i.val, by omega⟩).val, hlt ⟨i.val, by omega⟩⟩
      rcases pigeonhole_fin g with ⟨a, b, hab, hfg⟩
      refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, hab, ?_⟩
      apply Fin.ext
      have hv : (g a).val = (g b).val := congrArg Fin.val hfg
      exact hv
    | [k] =>
      have hlt : ∀ i : Fin (n + 1), (face k f i).val < n := by
        intro i
        have hne : (face k f i).val ≠ n := by
          intro heq
          simp only [face] at heq
          split at heq
          · have hmem : (⟨i.val, by omega⟩ : Fin (n + 2)) ∈ hitsN :=
              List.mem_filter.mpr ⟨mem_finList _, decide_eq_true heq⟩
            rw [hHits, List.mem_singleton] at hmem
            have hv := congrArg Fin.val hmem
            dsimp only at hv
            omega
          · have hmem : (⟨i.val + 1, by omega⟩ : Fin (n + 2)) ∈ hitsN :=
              List.mem_filter.mpr ⟨mem_finList _, decide_eq_true heq⟩
            rw [hHits, List.mem_singleton] at hmem
            have hv := congrArg Fin.val hmem
            dsimp only at hv
            omega
        have := (face k f i).isLt
        omega
      let g : Fin (n + 1) → Fin n := fun i => ⟨(face k f i).val, hlt i⟩
      rcases pigeonhole_fin g with ⟨a, b, hab, hfg⟩
      have hv : (g a).val = (g b).val := congrArg Fin.val hfg
      have hfeq : face k f a = face k f b := Fin.ext hv
      let liftIdx : Fin (n + 1) → Fin (n + 2) := fun i =>
        if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hlift : ∀ i, f (liftIdx i) = face k f i := fun i => by
        simp only [liftIdx, face]
        split <;> rfl
      have hlt_ab : (liftIdx a).val < (liftIdx b).val := by
        simp only [liftIdx]
        split <;> split <;> dsimp only <;> omega
      refine ⟨liftIdx a, liftIdx b, hlt_ab, ?_⟩
      rw [hlift a, hlift b, hfeq]
    | a :: b :: _ =>
      have ha : a ∈ hitsN := by rw [hHits]; exact List.mem_cons_self
      have hb : b ∈ hitsN := by rw [hHits]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have haEq : (f a).val = n := of_decide_eq_true (List.mem_filter.mp ha).2
      have hbEq : (f b).val = n := of_decide_eq_true (List.mem_filter.mp hb).2
      have hfeq : f a = f b := Fin.ext (haEq.trans hbEq.symm)
      have hNodupHits : hitsN.Nodup := nodup_filter_aux _ nodup_finList
      rw [hHits, List.nodup_cons] at hNodupHits
      have habNe : a ≠ b := fun h => hNodupHits.1 (h ▸ List.mem_cons_self)
      by_cases hlt : a.val < b.val
      · exact ⟨a, b, hlt, hfeq⟩
      · have hgt : b.val < a.val := by
          have : a.val ≠ b.val := fun h => habNe (Fin.ext h)
          omega
        exact ⟨b, a, hgt, hfeq.symm⟩

private def finProd : ∀ {m : Nat}, (Fin m → Int) → Int
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * finProd (fun i => f i.succ)

private lemma finProd_succ {m : Nat} (f : Fin (m + 1) → Int) :
    finProd f = f ⟨0, Nat.zero_lt_succ m⟩ * finProd (fun i : Fin m => f i.succ) := rfl

private lemma finProd_congr :
    ∀ {m : Nat} {f g : Fin m → Int}, (∀ i, f i = g i) → finProd f = finProd g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    rw [finProd_succ f, finProd_succ g, h ⟨0, Nat.zero_lt_succ _⟩,
      finProd_congr (fun i => h i.succ)]

private lemma finProd_mul :
    ∀ {m : Nat} (f g : Fin m → Int), finProd (fun i => f i * g i) = finProd f * finProd g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    rw [finProd_succ, finProd_succ f, finProd_succ g,
      finProd_mul (fun i => f i.succ) (fun i => g i.succ)]
    rw [Int.mul_assoc, Int.mul_assoc]
    congr 1
    rw [← Int.mul_assoc, Int.mul_comm (g _) (finProd (fun i => f i.succ)), Int.mul_assoc]

private lemma finProd_one : ∀ {m : Nat}, finProd (fun _ : Fin m => (1 : Int)) = 1
  | 0 => rfl
  | m + 1 => by rw [finProd_succ, finProd_one (m := m), Int.one_mul]

private lemma finProd_eq_single :
    ∀ {r : Nat} (t : Fin r) (g : Fin r → Int),
      (∀ j, j ≠ t → g j = 1) → finProd g = g t
  | 0, t, _, _ => Fin.elim0 t
  | _ + 1, ⟨0, _⟩, g, hg => by
    rw [finProd_succ]
    rw [finProd_congr (fun j => hg j.succ (fun h => by
      have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega)),
      finProd_one, Int.mul_one]
  | _ + 1, ⟨t' + 1, ht⟩, g, hg => by
    rw [finProd_succ]
    rw [hg ⟨0, Nat.zero_lt_succ _⟩ (fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega), Int.one_mul]
    exact finProd_eq_single ⟨t', Nat.lt_of_succ_lt_succ ht⟩ (fun j => g j.succ) (fun j hj =>
      hg j.succ (fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))

private lemma altSign_list_flatMap_length {α β : Type} (l : List α) (f : α → List β) :
    altSign (l.flatMap f).length =
    l.foldr (fun a acc => altSign (f a).length * acc) 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.foldr_cons, altSign_add, ih]

private lemma foldr_finList_eq_finProd :
    ∀ {m : Nat} (f : Fin m → Int),
      (finList m).foldr (fun i acc => f i * acc) 1 = finProd f
  | 0, _ => rfl
  | _ + 1, f => by
    rw [finList, List.foldr_cons, List.foldr_map, finProd_succ]
    rw [foldr_finList_eq_finProd (fun i => f i.succ)]

private def invEntry {k V : Nat} (v : Fin k → Fin V) (a b : Fin k) : Int :=
  if a.val < b.val && (v b).val < (v a).val then -1 else 1

private def invProd {k V : Nat} (v : Fin k → Fin V) : Int :=
  finProd (fun a => finProd (fun b => invEntry v a b))

private lemma altSign_inversionCount_eq_invProd {k V : Nat} (v : Fin k → Fin V) :
    altSign (inversionCount v) = invProd v := by
  unfold inversionCount invProd
  rw [altSign_list_flatMap_length, foldr_finList_eq_finProd]
  apply finProd_congr
  intro a
  rw [altSign_list_flatMap_length, foldr_finList_eq_finProd]
  apply finProd_congr
  intro b
  simp only [invEntry]
  split <;> rfl

private def swapAdjIdx {k : Nat} (s : Nat) (hs : s + 1 < k) (i : Fin k) : Fin k :=
  if h1 : i.val = s then ⟨s + 1, hs⟩
  else if h2 : i.val = s + 1 then ⟨s, by omega⟩
  else i

private lemma swapAdjIdx_invol {k : Nat} (s : Nat) (hs : s + 1 < k) (i : Fin k) :
    swapAdjIdx s hs (swapAdjIdx s hs i) = i := by
  by_cases h1 : i.val = s
  · have hstep : swapAdjIdx s hs i = ⟨s + 1, hs⟩ := by
      unfold swapAdjIdx; simp only [h1, dite_true]
    rw [hstep]
    unfold swapAdjIdx
    have hne : ¬ (s + 1 = s) := by omega
    simp only [hne, dite_false, dite_true]
    exact Fin.ext h1.symm
  · by_cases h2 : i.val = s + 1
    · have hstep : swapAdjIdx s hs i = ⟨s, by omega⟩ := by
        unfold swapAdjIdx
        have hne : ¬ (s + 1 = s) := by omega
        simp only [h2, hne, dite_false, dite_true]
      rw [hstep]
      unfold swapAdjIdx
      simp only [dite_true]
      exact Fin.ext h2.symm
    · have hstep : swapAdjIdx s hs i = i := by
        unfold swapAdjIdx; simp only [h1, h2, dite_false]
      rw [hstep, hstep]

private lemma finProd_swapAdj :
    ∀ {k : Nat} (s : Nat) (hs : s + 1 < k) (f : Fin k → Int),
      finProd (fun i => f (swapAdjIdx s hs i)) = finProd f
  | 0, _, hs, _ => by omega
  | 1, _, hs, _ => by omega
  | k + 2, 0, hs, f => by
    rw [finProd_succ, finProd_succ (fun i : Fin (k + 1) => f (swapAdjIdx 0 hs i.succ))]
    rw [finProd_succ f, finProd_succ (fun i : Fin (k + 1) => f i.succ)]
    have h0 : swapAdjIdx 0 hs ⟨0, Nat.zero_lt_succ (k + 1)⟩ = ⟨1, hs⟩ := rfl
    have h1 : swapAdjIdx 0 hs (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).succ = ⟨0, Nat.zero_lt_succ (k + 1)⟩ := rfl
    have htail : ∀ i : Fin k, swapAdjIdx 0 hs i.succ.succ = i.succ.succ := fun i => by
      simp only [swapAdjIdx, Fin.val_succ]
      have hne0 : i.val + 1 + 1 ≠ 0 := by omega
      have hne1 : i.val + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, dite_false]
    rw [h0, h1, finProd_congr (fun i => by rw [htail i])]
    have h1eq : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).succ = ⟨1, hs⟩ := rfl
    rw [h1eq]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (f ⟨1, hs⟩) (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)]
  | k + 2, s + 1, hs, f => by
    rw [finProd_succ, finProd_succ f]
    have h0 : swapAdjIdx (s + 1) hs ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
      unfold swapAdjIdx
      have hne1 : ¬ ((0 : Nat) = s + 1) := by omega
      have hne2 : ¬ ((0 : Nat) = s + 1 + 1) := by omega
      simp only [hne1, hne2, dite_false]
    rw [h0]
    congr 1
    have hsucc : ∀ i : Fin (k + 1),
        swapAdjIdx (s + 1) hs i.succ = (swapAdjIdx s (by omega) i).succ := fun i => by
      apply Fin.ext
      by_cases h1 : i.val = s
      · have h1' : i.succ.val = s + 1 := by simp only [Fin.val_succ]; omega
        have hL : swapAdjIdx (s + 1) hs i.succ = ⟨s + 1 + 1, hs⟩ := by
          unfold swapAdjIdx; simp only [h1', dite_true]
        have hR : swapAdjIdx s (by omega) i = ⟨s + 1, by omega⟩ := by
          unfold swapAdjIdx; simp only [h1, dite_true]
        rw [hL, hR]
        rfl
      · by_cases h2 : i.val = s + 1
        · have h2' : i.succ.val = s + 1 + 1 := by simp only [Fin.val_succ]; omega
          have hne1 : ¬ (s + 1 + 1 = s + 1) := by omega
          have hne2 : ¬ (s + 1 = s) := by omega
          have hL : swapAdjIdx (s + 1) hs i.succ = ⟨s + 1, by omega⟩ := by
            unfold swapAdjIdx; simp only [h2', hne1, dite_false, dite_true]
          have hR : swapAdjIdx s (by omega) i = ⟨s, by omega⟩ := by
            unfold swapAdjIdx; simp only [h2, hne2, dite_false, dite_true]
          rw [hL, hR]
          rfl
        · have h1' : ¬ (i.succ.val = s + 1) := by simp only [Fin.val_succ]; omega
          have h2' : ¬ (i.succ.val = s + 1 + 1) := by simp only [Fin.val_succ]; omega
          have hL : swapAdjIdx (s + 1) hs i.succ = i.succ := by
            unfold swapAdjIdx; simp only [h1', h2', dite_false]
          have hR : swapAdjIdx s (by omega) i = i := by
            unfold swapAdjIdx; simp only [h1, h2, dite_false]
          rw [hL, hR]
    rw [finProd_congr (fun i => by rw [hsucc i])]
    exact finProd_swapAdj s (by omega) (fun i => f i.succ)

private lemma finProd_two_adj :
    ∀ {r : Nat} (s0 : Nat), s0 + 1 < r → ∀ (val : Int),
      finProd (fun a : Fin r => if a.val = s0 then val else if a.val = s0 + 1 then -val else 1) =
      -(val * val)
  | 0, _, hs0, _ => by omega
  | 1, _, hs0, _ => by omega
  | r'' + 2, 0, _, val => by
    rw [finProd_succ, finProd_succ]
    have hrest : finProd (fun a : Fin r'' =>
        if a.succ.succ.val = 0 then val else if a.succ.succ.val = 0 + 1 then -val else 1) = 1 := by
      have hEach : ∀ a : Fin r'',
          (if a.succ.succ.val = 0 then val else if a.succ.succ.val = 0 + 1 then -val else 1) = 1 := by
        intro a
        have c1 : ¬ (a.succ.succ.val = 0) := by simp only [Fin.val_succ]; omega
        have c2 : ¬ (a.succ.succ.val = 0 + 1) := by simp only [Fin.val_succ]; omega
        simp only [c1, c2, ite_false]
      rw [finProd_congr hEach]
      exact finProd_one
    rw [hrest, Int.mul_one]
    change val * (-val) = -(val * val)
    rw [Int.mul_neg]
  | r' + 1, s' + 1, hs0, val => by
    rw [finProd_succ]
    have h0a : ¬ ((0 : Nat) = s' + 1) := by omega
    have h0b : ¬ ((0 : Nat) = s' + 1 + 1) := by omega
    simp only [h0a, h0b, ite_false, Int.one_mul]
    have hshift : ∀ a : Fin r',
        (if a.succ.val = s' + 1 then val else if a.succ.val = s' + 1 + 1 then -val else 1) =
        (if a.val = s' then val else if a.val = s' + 1 then -val else 1) := fun a => by
      by_cases c1 : a.val = s'
      · have c1' : a.succ.val = s' + 1 := by simp only [Fin.val_succ]; omega
        simp only [c1, c1', ite_true]
      · have c1' : ¬ (a.succ.val = s' + 1) := by simp only [Fin.val_succ]; omega
        by_cases c2 : a.val = s' + 1
        · have c2' : a.succ.val = s' + 1 + 1 := by simp only [Fin.val_succ]; omega
          have hne1 : ¬ (s' + 1 = s') := by omega
          have hne2 : ¬ (s' + 1 + 1 = s' + 1) := by omega
          simp only [c2, c2', hne1, hne2, ite_false, ite_true]
        · have c2' : ¬ (a.succ.val = s' + 1 + 1) := by simp only [Fin.val_succ]; omega
          simp only [c1, c1', c2, c2', ite_false]
    rw [finProd_congr hshift]
    exact finProd_two_adj s' (by omega) val

private lemma invProd_swapAdj {k V : Nat} (s : Nat) (hs : s + 1 < k)
    (v : Fin k → Fin V) (hne : v ⟨s, by omega⟩ ≠ v ⟨s + 1, hs⟩) :
    invProd (fun i => v (swapAdjIdx s hs i)) = -invProd v := by
  unfold invProd
  rw [← finProd_swapAdj s hs (fun a => finProd (fun b => invEntry (fun i => v (swapAdjIdx s hs i)) a b))]
  have hInner : ∀ a : Fin k,
      finProd (fun b => invEntry (fun i => v (swapAdjIdx s hs i)) (swapAdjIdx s hs a) b) =
      finProd (fun b => invEntry (fun i => v (swapAdjIdx s hs i)) (swapAdjIdx s hs a) (swapAdjIdx s hs b)) :=
    fun a => (finProd_swapAdj s hs _).symm
  rw [finProd_congr hInner]
  let diffMat : Fin k → Fin k → Int := fun a b =>
    if a.val = s ∧ b.val = s + 1 then invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩
    else if a.val = s + 1 ∧ b.val = s then -invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩
    else 1
  have hPoint : ∀ a b : Fin k,
      invEntry (fun i => v (swapAdjIdx s hs i)) (swapAdjIdx s hs a) (swapAdjIdx s hs b) =
      invEntry v a b * diffMat a b := by
    intro a b
    simp only [invEntry, swapAdjIdx_invol, diffMat]
    have hs0 : s < k := Nat.lt_of_succ_lt hs
    by_cases h1 : a.val = s ∧ b.val = s + 1
    · rcases h1 with ⟨ha, hb⟩
      have haEq : a = ⟨s, hs0⟩ := Fin.ext ha
      have hbEq : b = ⟨s + 1, hs⟩ := Fin.ext hb
      clear ha hb
      subst haEq
      subst hbEq
      have hσa : (swapAdjIdx s hs ⟨s, by omega⟩).val = s + 1 := by
        unfold swapAdjIdx; simp only [dite_true]
      have hσb : (swapAdjIdx s hs ⟨s + 1, hs⟩).val = s := by
        unfold swapAdjIdx
        have hne1 : ¬ (s + 1 = s) := by omega
        simp only [hne1, dite_false, dite_true]
      have hlt_s : s < s + 1 := by omega
      have hnot_σ : ¬ ((swapAdjIdx s hs ⟨s, by omega⟩).val < (swapAdjIdx s hs ⟨s + 1, hs⟩).val) := by omega
      simp only [hnot_σ, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        and_self, hlt_s, decide_true, Bool.true_and]
      by_cases hv : (v ⟨s + 1, hs⟩).val < (v ⟨s, by omega⟩).val
      · simp only [hv, decide_true, ite_true]; rfl
      · simp only [hv, decide_false, Bool.false_eq_true, ite_false]; rfl
    · by_cases h2 : a.val = s + 1 ∧ b.val = s
      · rcases h2 with ⟨ha, hb⟩
        have haEq : a = ⟨s + 1, hs⟩ := Fin.ext ha
        have hbEq : b = ⟨s, hs0⟩ := Fin.ext hb
        clear ha hb
        subst haEq
        subst hbEq
        have hσa : (swapAdjIdx s hs ⟨s + 1, hs⟩).val = s := by
          unfold swapAdjIdx
          have hne1 : ¬ (s + 1 = s) := by omega
          simp only [hne1, dite_false, dite_true]
        have hσb : (swapAdjIdx s hs ⟨s, by omega⟩).val = s + 1 := by
          unfold swapAdjIdx; simp only [dite_true]
        have hnot_ab : ¬ (s + 1 < s) := by omega
        have hlt_σ : (swapAdjIdx s hs ⟨s + 1, hs⟩).val < (swapAdjIdx s hs ⟨s, by omega⟩).val := by omega
        have hlt_s : s < s + 1 := by omega
        have hnot1 : ¬ (s + 1 = s ∧ s = s + 1) := by omega
        simp only [hnot1, and_self, ite_true, ite_false, hnot_ab, hlt_σ, hlt_s,
          decide_false, decide_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, Int.one_mul]
        have hvNe : (v ⟨s, by omega⟩).val ≠ (v ⟨s + 1, hs⟩).val := fun h => hne (Fin.ext h)
        by_cases hv : (v ⟨s + 1, hs⟩).val < (v ⟨s, by omega⟩).val
        · have hv' : ¬ ((v ⟨s, by omega⟩).val < (v ⟨s + 1, hs⟩).val) := by omega
          simp only [hv, hv', decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; rfl
        · have hv' : (v ⟨s, hs0⟩).val < (v ⟨s + 1, hs⟩).val := by omega
          simp only [hv, hv', decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
      · simp only [h1, h2, ite_false, Int.mul_one]
        have hOrder : (swapAdjIdx s hs a).val < (swapAdjIdx s hs b).val ↔ a.val < b.val := by
          have hneS : ¬ (s + 1 = s) := by omega
          simp only [swapAdjIdx]
          by_cases ha1 : a.val = s <;> by_cases ha2 : a.val = s + 1 <;>
            by_cases hb1 : b.val = s <;> by_cases hb2 : b.val = s + 1 <;>
            simp only [ha1, ha2, hb1, hb2, hneS, dite_true, dite_false] <;> omega
        by_cases hab : a.val < b.val
        · have hσab : (swapAdjIdx s hs a).val < (swapAdjIdx s hs b).val := hOrder.mpr hab
          simp only [hab, hσab, decide_true, Bool.true_and]
        · have hσab : ¬ ((swapAdjIdx s hs a).val < (swapAdjIdx s hs b).val) := fun h => hab (hOrder.mp h)
          simp only [hab, hσab, decide_false, Bool.false_and]
  rw [finProd_congr (fun a => by rw [finProd_congr (hPoint a), finProd_mul]), finProd_mul]
  have hRowDiff : ∀ a : Fin k,
      finProd (fun b => diffMat a b) =
      if a.val = s then invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩
      else if a.val = s + 1 then -invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩
      else 1 := by
    intro a
    by_cases ha1 : a.val = s
    · simp only [ha1, ite_true]
      rw [finProd_eq_single ⟨s + 1, hs⟩ (fun b => diffMat a b)]
      · simp only [diffMat, ha1, and_self, ite_true]
      · intro b hb
        simp only [diffMat, ha1]
        have hne1 : ¬ (b.val = s + 1) := fun h => hb (Fin.ext h)
        have hne2 : ¬ (s = s + 1) := by omega
        simp only [hne1, hne2, and_false, false_and, ite_false]
    · by_cases ha2 : a.val = s + 1
      · have hneS : ¬ (s + 1 = s) := by omega
        simp only [ha2, hneS, ite_false, ite_true]
        rw [finProd_eq_single ⟨s, by omega⟩ (fun b => diffMat a b)]
        · simp only [diffMat, ha2, hneS, false_and, and_self, ite_false, ite_true]
        · intro b hb
          have hne1 : ¬ (b.val = s) := fun h => hb (Fin.ext h)
          simp only [diffMat, ha2, hneS, hne1, false_and, and_false, ite_false]
      · simp only [ha1, ha2, ite_false]
        have hAll : ∀ b : Fin k, diffMat a b = 1 := fun b => by
          simp only [diffMat, ha1, ha2, false_and, ite_false]
        rw [finProd_congr hAll]
        exact finProd_one
  rw [finProd_congr hRowDiff, finProd_two_adj s hs (invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩)]
  have hsq : invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩ * invEntry v ⟨s, by omega⟩ ⟨s + 1, hs⟩ = 1 := by
    simp only [invEntry]
    split <;> rfl
  rw [hsq, Int.mul_neg, Int.mul_one]

private def moveRight {k V : Nat} (a : Nat) :
    (d : Nat) → (a + d < k) → (Fin k → Fin V) → (Fin k → Fin V)
  | 0, _, v => v
  | d + 1, h, v =>
    moveRight (a + 1) d (by omega) (fun i => v (swapAdjIdx a (by omega) i))

private lemma moveRight_invProd {k V : Nat} :
    ∀ (d a : Nat) (h : a + d < k) (v : Fin k → Fin V),
      (∀ i j, v i = v j → i = j) →
      invProd (moveRight a d h v) = altSign d * invProd v
  | 0, _, _, v, _ => by
    change invProd v = 1 * invProd v
    rw [Int.one_mul]
  | d + 1, a, h, v, hinj => by
    simp only [moveRight]
    have hne : v ⟨a, by omega⟩ ≠ v ⟨a + 1, by omega⟩ := fun heq => by
      have hv := congrArg Fin.val (hinj _ _ heq)
      dsimp only at hv
      omega
    have hinj' : ∀ i j, v (swapAdjIdx a (by omega) i) = v (swapAdjIdx a (by omega) j) → i = j := by
      intro i j hij
      have h1 := hinj _ _ hij
      have h2 := congrArg (swapAdjIdx a (by omega)) h1
      rwa [swapAdjIdx_invol, swapAdjIdx_invol] at h2
    rw [moveRight_invProd d (a + 1) (by omega) _ hinj', invProd_swapAdj a (by omega) v hne,
      altSign_succ, Int.mul_neg, Int.neg_mul]

private lemma moveRight_eval {k V : Nat} :
    ∀ (d a : Nat) (h : a + d < k) (v : Fin k → Fin V) (t : Fin k),
      moveRight a d h v t =
      if t.val < a then v t
      else if hlt : t.val < a + d then v ⟨t.val + 1, by omega⟩
      else if t.val = a + d then v ⟨a, by omega⟩
      else v t
  | 0, a, _, v, t => by
    simp only [moveRight]
    by_cases h1 : t.val < a
    · rw [if_pos h1]
    · have h2 : ¬ (t.val < a + 0) := by omega
      by_cases h3 : t.val = a + 0
      · rw [if_neg h1, dif_neg h2, if_pos h3]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · rw [if_neg h1, dif_neg h2, if_neg h3]
  | d + 1, a, h, v, t => by
    simp only [moveRight]
    rw [moveRight_eval d (a + 1) (by omega) (fun i => v (swapAdjIdx a (by omega) i)) t]
    by_cases h1 : t.val < a
    · have h1' : t.val < a + 1 := by omega
      have hne1 : t.val ≠ a := by omega
      have hne2 : t.val ≠ a + 1 := by omega
      rw [if_pos h1', if_pos h1]
      have hs : swapAdjIdx a (by omega) t = t := by unfold swapAdjIdx; simp only [hne1, hne2, dite_false]
      rw [hs]
    · by_cases hEqA : t.val = a
      · have h1' : t.val < a + 1 := by omega
        have h2 : t.val < a + (d + 1) := by omega
        rw [if_pos h1', if_neg h1, dif_pos h2]
        have hs : swapAdjIdx a (by omega) t = ⟨a + 1, by omega⟩ := by
          unfold swapAdjIdx; simp only [hEqA, dite_true]
        rw [hs]
        exact congrArg v (Fin.ext (by dsimp only; omega))
      · by_cases h2 : t.val < a + (d + 1)
        · have h1' : ¬ (t.val < a + 1) := by omega
          have h2' : t.val < (a + 1) + d := by omega
          have hne1 : ¬ (t.val + 1 = a) := by omega
          have hne2 : ¬ (t.val + 1 = a + 1) := by omega
          rw [if_neg h1', dif_pos h2', if_neg h1, dif_pos h2]
          have hs : swapAdjIdx a (by omega) (⟨t.val + 1, by omega⟩ : Fin k) = ⟨t.val + 1, by omega⟩ := by
            unfold swapAdjIdx; simp only [hne1, hne2, dite_false]
          rw [hs]
        · by_cases h3 : t.val = a + (d + 1)
          · have h1' : ¬ (t.val < a + 1) := by omega
            have h2' : ¬ (t.val < (a + 1) + d) := by omega
            have h3' : t.val = (a + 1) + d := by omega
            have hne1 : ¬ (a + 1 = a) := by omega
            rw [if_neg h1', dif_neg h2', if_pos h3', if_neg h1, dif_neg h2, if_pos h3]
            have hs : swapAdjIdx a (by omega) (⟨a + 1, by omega⟩ : Fin k) = ⟨a, by omega⟩ := by
              unfold swapAdjIdx; simp only [hne1, dite_false, dite_true]
            rw [hs]
          · have h1' : ¬ (t.val < a + 1) := by omega
            have h2' : ¬ (t.val < (a + 1) + d) := by omega
            have h3' : ¬ (t.val = (a + 1) + d) := by omega
            have hne1 : t.val ≠ a := by omega
            have hne2 : t.val ≠ a + 1 := by omega
            rw [if_neg h1', dif_neg h2', if_neg h3', if_neg h1, dif_neg h2, if_neg h3]
            have hs : swapAdjIdx a (by omega) t = t := by
              unfold swapAdjIdx; simp only [hne1, hne2, dite_false]
            rw [hs]

private lemma face_eq_moveRight {m : Nat} (w : Fin (m + 3) → Fin (m + 3))
    (a b : Fin (m + 3)) (hab : a.val < b.val) (hwab : w a = w b) :
    face a w = moveRight a.val (b.val - a.val - 1) (by omega) (face b w) := by
  funext t
  rw [moveRight_eval]
  simp only [face]
  by_cases h1 : t.val < a.val
  · have htb : t.val < b.val := by omega
    rw [if_pos h1, dif_pos h1, dif_pos htb]
  · by_cases h2 : t.val < a.val + (b.val - a.val - 1)
    · have ht1b : t.val + 1 < b.val := by omega
      rw [if_neg h1, dif_pos h2, dif_neg h1, dif_pos ht1b]
    · by_cases h3 : t.val = a.val + (b.val - a.val - 1)
      · rw [if_neg h1, dif_neg h2, if_pos h3, dif_neg h1, dif_pos hab]
        have htb : (⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (m + 3)) = b := Fin.ext (by dsimp only; omega)
        have hta : (⟨a.val, by omega⟩ : Fin (m + 3)) = a := Fin.ext rfl
        rw [htb, hta, hwab]
      · have htb : ¬ (t.val < b.val) := by omega
        rw [if_neg h1, dif_neg h2, if_neg h3, dif_neg h1, dif_neg htb]

private lemma omegaSphere_isCocycle (m : Nat) :
    IsCocycle (sphereComplex (m + 1)) (m + 1) (omegaSphere m) := by
  intro (w : Fin (m + 3) → Fin (m + 3)) hw
  simp only [memTuple, sphereComplex, List.any_eq_true] at hw
  rcases hw with ⟨u, _, huNot⟩
  have huMiss : ∀ i : Fin (m + 3), w i ≠ u := by
    intro i heq
    have hmem : u ∈ tupleToList w := (mem_tupleToList_iff w u).mpr ⟨i, heq⟩
    have hcont : (tupleToList w).contains u = true := List.contains_iff_mem.mpr hmem
    simp only [hcont, Bool.not_true] at huNot
    exact nomatch huNot
  by_cases huTop : u.val < m + 2
  · change finSum (fun i : Fin (m + 3) => altSign i.val * omegaSphere m (face i w)) = 0
    have hEach : ∀ i : Fin (m + 3), altSign i.val * omegaSphere m (face i w) = 0 := by
      intro i
      have hFalse : isTopFacetPerm (face i w) = false := by
        cases hP : isTopFacetPerm (face i w) with
        | false => rfl
        | true =>
          have hBound := ((isTopFacetPerm_iff (face i w)).mp hP).1
          let g : Fin (m + 2) → Fin (m + 1) := fun j =>
            if hlt : (face i w j).val < u.val then ⟨(face i w j).val, by omega⟩
            else ⟨(face i w j).val - 1, by
              have hne : face i w j ≠ u := by
                simp only [face]; split <;> exact huMiss _
              have hlt2 := hBound j
              have hvalNe : (face i w j).val ≠ u.val := fun h => hne (Fin.ext h)
              omega⟩
          rcases pigeonhole_fin g with ⟨a, b, hab, hgab⟩
          have hfeq : face i w a = face i w b := by
            apply Fin.ext
            have hval : (g a).val = (g b).val := congrArg Fin.val hgab
            simp only [g] at hval
            have hnea : (face i w a).val ≠ u.val := fun h => by
              have : face i w a ≠ u := by simp only [face]; split <;> exact huMiss _
              exact this (Fin.ext h)
            have hneb : (face i w b).val ≠ u.val := fun h => by
              have : face i w b ≠ u := by simp only [face]; split <;> exact huMiss _
              exact this (Fin.ext h)
            by_cases ha : (face i w a).val < u.val <;> by_cases hb : (face i w b).val < u.val <;>
              simp only [ha, hb, dite_true, dite_false] at hval <;> omega
          have habEq := isTopFacetPerm_inj hP hfeq
          have : a.val = b.val := congrArg Fin.val habEq
          omega
      simp only [omegaSphere, hFalse, Bool.false_eq_true, ite_false, Int.mul_zero]
    rw [finSum_congr hEach]
    exact finSum_zero
  · have huEq : u.val = m + 2 := by have := u.isLt; omega
    have hwLt : ∀ i : Fin (m + 3), (w i).val < m + 2 := by
      intro i
      have hne : (w i).val ≠ m + 2 := fun h => huMiss i (Fin.ext (h.trans huEq.symm))
      have := (w i).isLt
      omega
    let w' : Fin (m + 3) → Fin (m + 2) := fun i => ⟨(w i).val, hwLt i⟩
    rcases pigeonhole_fin w' with ⟨a, b, hab, hwab'⟩
    have hwabVal : (w' a).val = (w' b).val := congrArg Fin.val hwab'
    have hwab : w a = w b := Fin.ext hwabVal
    have hZeroOther : ∀ i : Fin (m + 3), i ≠ a → i ≠ b → omegaSphere m (face i w) = 0 := by
      intro i hia hib
      unfold omegaSphere
      have hFalse : isTopFacetPerm (face i w) = false := by
        cases hP : isTopFacetPerm (face i w) with
        | false => rfl
        | true =>
          let a' : Fin (m + 2) := if ha : a.val < i.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩
          let b' : Fin (m + 2) := if hb : b.val < i.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
          have haFace : face i w a' = w a := by
            simp only [face, a']
            by_cases ha : a.val < i.val
            · simp only [ha, dite_true]
            · have hne : a.val ≠ i.val := fun h => hia (Fin.ext h.symm)
              have hge : ¬ (a.val - 1 < i.val) := by omega
              simp only [ha, hge, dite_false]
              exact congrArg w (Fin.ext (by dsimp only; omega))
          have hbFace : face i w b' = w b := by
            simp only [face, b']
            by_cases hb : b.val < i.val
            · simp only [hb, dite_true]
            · have hne : b.val ≠ i.val := fun h => hib (Fin.ext h.symm)
              have hge : ¬ (b.val - 1 < i.val) := by omega
              simp only [hb, hge, dite_false]
              exact congrArg w (Fin.ext (by dsimp only; omega))
          have hEq := isTopFacetPerm_inj hP (haFace.trans (hwab.trans hbFace.symm))
          have hVal : a'.val = b'.val := congrArg Fin.val hEq
          have hneA : a.val ≠ i.val := fun h => hia (Fin.ext h.symm)
          have hneB : b.val ≠ i.val := fun h => hib (Fin.ext h.symm)
          simp only [a', b'] at hVal
          by_cases ha : a.val < i.val <;> by_cases hb : b.val < i.val <;>
            simp only [ha, hb, dite_true, dite_false] at hVal <;> omega
      rw [hFalse]
      rfl
    change finSum (fun i : Fin (m + 3) => altSign i.val * omegaSphere m (face i w)) = 0
    rw [finSum_eq_two a b hab _ (fun i hia hib => by rw [hZeroOther i hia hib, Int.mul_zero])]
    cases hPb : isTopFacetPerm (face b w) with
    | false =>
      have hPa : isTopFacetPerm (face a w) = false := by
        cases hPa' : isTopFacetPerm (face a w) with
        | false => rfl
        | true =>
          have hPbTrue : isTopFacetPerm (face b w) = true := by
            rw [isTopFacetPerm_iff]
            refine ⟨fun j => by simp only [face]; split <;> exact hwLt _, ?_⟩
            intro j1 j2 hj12 heq
            have hfeq := face_eq_moveRight w a b hab hwab
            let σ : Fin (m + 2) → Fin (m + 2) := fun x =>
              if x.val < a.val then x
              else if x.val = a.val then ⟨b.val - 1, by omega⟩
              else if x.val < b.val then ⟨x.val - 1, by omega⟩
              else x
            have hComp : ∀ x, face a w (σ x) = face b w x := fun x => by
              rw [hfeq]
              by_cases c1 : x.val < a.val
              · have hσx : σ x = x := by simp only [σ]; rw [if_pos c1]
                rw [hσx, moveRight_eval, if_pos c1]
              · by_cases c2 : x.val = a.val
                · have hσx : σ x = ⟨b.val - 1, by omega⟩ := by
                    simp only [σ]; rw [if_neg c1, if_pos c2]
                  have c3 : ¬ (b.val - 1 < a.val) := by omega
                  have c4 : ¬ (b.val - 1 < a.val + (b.val - a.val - 1)) := by omega
                  have c5 : b.val - 1 = a.val + (b.val - a.val - 1) := by omega
                  rw [hσx, moveRight_eval]
                  dsimp only
                  rw [if_neg c3, dif_neg c4, if_pos c5]
                  exact congrArg (face b w) (Fin.ext (by dsimp only; omega))
                · by_cases c3 : x.val < b.val
                  · have hσx : σ x = ⟨x.val - 1, by omega⟩ := by
                      simp only [σ]; rw [if_neg c1, if_neg c2, if_pos c3]
                    have c4 : ¬ (x.val - 1 < a.val) := by omega
                    have c5 : x.val - 1 < a.val + (b.val - a.val - 1) := by omega
                    rw [hσx, moveRight_eval]
                    dsimp only
                    rw [if_neg c4, dif_pos c5]
                    exact congrArg (face b w) (Fin.ext (by dsimp only; omega))
                  · have hσx : σ x = x := by
                      simp only [σ]; rw [if_neg c1, if_neg c2, if_neg c3]
                    have c4 : ¬ (x.val < a.val + (b.val - a.val - 1)) := by omega
                    have c5 : ¬ (x.val = a.val + (b.val - a.val - 1)) := by omega
                    rw [hσx, moveRight_eval, if_neg c1, dif_neg c4, if_neg c5]
            have hσ := isTopFacetPerm_inj hPa' ((hComp j1).trans (heq.trans (hComp j2).symm))
            have hσVal : ∀ x : Fin (m + 2),
                (σ x).val = if x.val < a.val then x.val
                  else if x.val = a.val then b.val - 1
                  else if x.val < b.val then x.val - 1
                  else x.val := fun x => by
              simp only [σ]
              split
              · rfl
              · split
                · rfl
                · split
                  · rfl
                  · rfl
            have hv : (σ j1).val = (σ j2).val := congrArg Fin.val hσ
            rw [hσVal j1, hσVal j2] at hv
            repeat (first | omega | split at hv)
          rw [hPb] at hPbTrue
          exact nomatch hPbTrue
      simp only [omegaSphere, hPa, hPb, Bool.false_eq_true, ite_false, Int.mul_zero, Int.add_zero]
    | true =>
      have hInjB : ∀ x y, face b w x = face b w y → x = y := fun _ _ h => isTopFacetPerm_inj hPb h
      have hfeq := face_eq_moveRight w a b hab hwab
      have hPa : isTopFacetPerm (face a w) = true := by
        rw [isTopFacetPerm_iff]
        refine ⟨fun j => by simp only [face]; split <;> exact hwLt _, ?_⟩
        intro j1 j2 hj12 heq
        rw [hfeq, moveRight_eval, moveRight_eval] at heq
        split at heq <;> split at heq
        all_goals (try split at heq)
        all_goals (try split at heq)
        all_goals (try split at heq)
        all_goals (try split at heq)
        all_goals (have hv := congrArg Fin.val (hInjB _ _ heq); (try dsimp only at hv); omega)
      simp only [omegaSphere, hPa, hPb, ite_true, altSign_inversionCount_eq_invProd]
      rw [hfeq, moveRight_invProd (b.val - a.val - 1) a.val (by omega) (face b w) hInjB]
      rw [← Int.mul_assoc, ← altSign_add]
      have hsum : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
      have hSign : altSign (a.val + (b.val - a.val - 1)) = -altSign b.val := by
        have h1 := altSign_succ (a.val + (b.val - a.val - 1))
        rw [hsum] at h1
        omega
      rw [hSign, Int.neg_mul]
      omega

private lemma nullhomotopic_coboundary {K : FinSimpComplex} (m : Nat)
    (f : SimpMap K (sphereComplex (m + 1))) (hNull : SimpNullhomotopic f) :
    IsCoboundary K m (pullback f (omegaSphere m)) := by
  rcases hNull with ⟨v, hv, hHom⟩
  have hDiff := simpHomotopic_coboundary hHom (omegaSphere m) (omegaSphere_isCocycle m)
  rcases hDiff with ⟨u, hu⟩
  refine ⟨fun w => -u w, ?_⟩
  intro w hw
  have h1 := hu w hw
  dsimp only at h1
  have hConst : pullback (constSimpMap K (sphereComplex (m + 1)) v hv) (omegaSphere m) w = 0 :=
    omegaSphere_const m v
  rw [hConst] at h1
  rw [coboundary_neg, h1]
  omega

private lemma spherePairing_coboundary (m : Nat) (u : Cochain (m + 3) m) :
    spherePairing m (coboundary u) = 0 :=
  double_face_sum_zero u (fun i => i)

private lemma spherePairing_sub (m : Nat) (c1 c2 : Cochain (m + 3) (m + 1)) :
    spherePairing m (fun v => c1 v - c2 v) = spherePairing m c1 - spherePairing m c2 := by
  simp only [spherePairing]
  rw [← finSum_sub]
  apply finSum_congr
  intro k
  rw [Int.mul_sub]

private lemma memTuple_sphere_fundFace (m : Nat) (k : Fin (m + 3)) :
    memTuple (sphereComplex (m + 1)) (face k (fun i : Fin (m + 3) => i)) = true := by
  simp only [memTuple, sphereComplex, List.any_eq_true]
  refine ⟨k, mem_finList k, ?_⟩
  cases h : (tupleToList (face k (fun i : Fin (m + 3) => i))).contains k with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp h
    rcases (mem_tupleToList_iff _ k).mp hmem with ⟨j, hj⟩
    simp only [face] at hj
    split at hj
    · have hv := congrArg Fin.val hj; dsimp only at hv; omega
    · have hv := congrArg Fin.val hj; dsimp only at hv; omega

private lemma spherePairing_eq_zero_of_coboundary (m : Nat) (c : Cochain (m + 3) (m + 1))
    (hc : IsCoboundary (sphereComplex (m + 1)) m c) :
    spherePairing m c = 0 := by
  rcases hc with ⟨u, hu⟩
  have hEq : spherePairing m c = spherePairing m (coboundary (V := m + 3) u) := by
    simp only [spherePairing]
    apply finSum_congr
    intro k
    have hk : coboundary (V := m + 3) u (face k (fun i : Fin (m + 3) => i)) =
        c (face k (fun i : Fin (m + 3) => i)) :=
      hu (face k (fun i : Fin (m + 3) => i)) (memTuple_sphere_fundFace m k)
    rw [hk]
  rw [hEq, spherePairing_coboundary m u]

private lemma sphereDegree_homotopy_invariant (m : Nat)
    (f g : SimpMap (sphereComplex (m + 1)) (sphereComplex (m + 1)))
    (hHom : SimpHomotopic f g) :
    spherePairing m (pullback f (omegaSphere m)) =
    spherePairing m (pullback g (omegaSphere m)) := by
  have hDiff := simpHomotopic_coboundary hHom (omegaSphere m) (omegaSphere_isCocycle m)
  have h0 : spherePairing m (fun v => pullback g (omegaSphere m) v - pullback f (omegaSphere m) v) = 0 :=
    spherePairing_eq_zero_of_coboundary m _ hDiff
  rw [spherePairing_sub m (pullback g (omegaSphere m)) (pullback f (omegaSphere m))] at h0
  omega

private lemma spherePairing_omegaSphere (m : Nat) :
    spherePairing m (omegaSphere m) = altSign (m + 2) := by
  simp only [spherePairing]
  rw [finSum_eq_single ⟨m + 2, Nat.lt_succ_self (m + 2)⟩]
  · have hTop : isTopFacetPerm (face ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (fun i : Fin (m + 3) => i)) = true := by
      rw [isTopFacetPerm_iff]
      refine ⟨fun i => by simp only [face, i.isLt, dite_true], fun i j hij heq => by
        simp only [face, i.isLt, j.isLt, dite_true] at heq
        have hv := congrArg Fin.val heq; dsimp only at hv; omega⟩
    have hInv : inversionCount (face ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (fun i : Fin (m + 3) => i)) = 0 := by
      unfold inversionCount
      have hNil : ∀ {α : Type} (l : List α) (f : α → List Unit),
          (∀ x ∈ l, f x = []) → (l.flatMap f).length = 0 := by
        intro α l f hf
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, hf x List.mem_cons_self, List.nil_append]
          exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      apply hNil
      intro a _
      have hInner : ∀ (l : List (Fin (m + 2))),
          (l.flatMap fun b =>
            if a.val < b.val &&
              (face ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (fun i : Fin (m + 3) => i) b).val <
              (face ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (fun i : Fin (m + 3) => i) a).val
            then [()] else []) = [] := by
        intro l
        induction l with
        | nil => rfl
        | cons b bs ih =>
          rw [List.flatMap_cons]
          have hcond :
              (decide (a.val < b.val) &&
                decide ((face ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (fun i : Fin (m + 3) => i) b).val <
                        (face ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ (fun i : Fin (m + 3) => i) a).val)) = false := by
            simp only [face, a.isLt, b.isLt, dite_true]
            by_cases h : a.val < b.val
            · have h2 : ¬ (b.val < a.val) := by omega
              simp only [h, h2, decide_true, decide_false, Bool.and_false]
            · simp only [h, decide_false, Bool.false_and]
          rw [hcond]
          exact ih
      exact hInner (finList (m + 2))
    simp only [omegaSphere, hTop, ite_true, hInv]
    change altSign (m + 2) * 1 = altSign (m + 2)
    rw [Int.mul_one]
  · intro k hk
    have hlt : k.val < m + 2 := by
      have hne : k.val ≠ m + 2 := fun h => hk (Fin.ext h)
      have := k.isLt
      omega
    have hFalse : isTopFacetPerm (face k (fun i : Fin (m + 3) => i)) = false := by
      cases hP : isTopFacetPerm (face k (fun i : Fin (m + 3) => i)) with
      | false => rfl
      | true =>
        have hB := ((isTopFacetPerm_iff _).mp hP).1 ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
        simp only [face] at hB
        have hge : ¬ (m + 1 < k.val) := by omega
        simp only [hge, dite_false] at hB
        omega
    simp only [omegaSphere, hFalse, Bool.false_eq_true, ite_false, Int.mul_zero]

private lemma id_not_coboundary (m : Nat) :
    ¬ IsCoboundary (sphereComplex (m + 1)) m
        (pullback (idSimpMap (sphereComplex (m + 1))) (omegaSphere m)) := by
  intro hCob
  have h0 := spherePairing_eq_zero_of_coboundary m _ hCob
  have hId : pullback (idSimpMap (sphereComplex (m + 1))) (omegaSphere m) = omegaSphere m := rfl
  rw [hId, spherePairing_omegaSphere] at h0
  exact altSign_ne_zero (m + 2) h0

private lemma id_not_nullhomotopic (m : Nat) :
    ¬ SimpNullhomotopic (idSimpMap (sphereComplex (m + 1))) :=
  fun hNull => id_not_coboundary m (nullhomotopic_coboundary m _ hNull)

-- ============================================================================
-- Section 5: Exact integer linear system solver and decidable `decideCoboundary`
-- ============================================================================

private def InColSpan {R C : Nat} (A : Fin R → Fin C → Int) (b : Fin R → Int) : Prop :=
  ∃ x : Fin C → Int, ∀ r : Fin R, finSum (fun j : Fin C => A r j * x j) = b r

private def colSwap {R C : Nat} (A : Fin R → Fin C → Int) (j k : Fin C) : Fin R → Fin C → Int :=
  fun r t => if t = j then A r k else if t = k then A r j else A r t

private lemma inColSpan_colSwap_mp {R C : Nat} (A : Fin R → Fin C → Int) (j k : Fin C)
    (b : Fin R → Int) (h : InColSpan A b) : InColSpan (colSwap A j k) b := by
  rcases h with ⟨x, hx⟩
  let x' : Fin C → Int := fun t => if t = j then x k else if t = k then x j else x t
  refine ⟨x', ?_⟩
  intro r
  rw [← hx r]
  by_cases hjk : j = k
  · subst hjk
    apply finSum_congr; intro t
    simp only [colSwap, x']
    by_cases htj : t = j
    · rw [htj]; simp only [ite_true]
    · simp only [htj, ite_false]
  · have hDiff :
        finSum (fun t : Fin C => colSwap A j k r t * x' t - A r t * x t) = 0 := by
      have hZero : ∀ t, t ≠ j → t ≠ k → colSwap A j k r t * x' t - A r t * x t = 0 := by
        intro t htj htk
        simp only [colSwap, x', htj, htk, ite_false]
        omega
      by_cases hlt : j.val < k.val
      · rw [finSum_eq_two j k hlt _ hZero]
        have hkj : k ≠ j := fun h => hjk h.symm
        simp only [colSwap, x', hkj, ite_true, ite_false]
        omega
      · have hgt : k.val < j.val := by
          have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          omega
        rw [finSum_eq_two k j hgt _ (fun t htk htj => hZero t htj htk)]
        have hkj : k ≠ j := fun h => hjk h.symm
        simp only [colSwap, x', hkj, ite_true, ite_false]
        omega
    rw [finSum_sub] at hDiff
    omega

private lemma colSwap_invol {R C : Nat} (A : Fin R → Fin C → Int) (j k : Fin C) :
    colSwap (colSwap A j k) j k = A := by
  funext r t
  simp only [colSwap]
  by_cases htj : t = j
  · rw [htj]
    by_cases hjk : j = k
    · rw [hjk]; simp only [ite_true]
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp only [hkj, ite_true, ite_false]
  · by_cases htk : t = k
    · rw [htk] at htj
      rw [htk]
      simp only [htj, ite_true, ite_false]
    · simp only [htj, htk, ite_false]

private lemma inColSpan_colSwap {R C : Nat} (A : Fin R → Fin C → Int) (j k : Fin C)
    (b : Fin R → Int) : InColSpan (colSwap A j k) b ↔ InColSpan A b :=
  ⟨fun h => by rw [← colSwap_invol A j k]; exact inColSpan_colSwap_mp _ j k b h,
   inColSpan_colSwap_mp A j k b⟩

private def colAddMul {R C : Nat} (A : Fin R → Fin C → Int) (j k : Fin C) (q : Int) :
    Fin R → Fin C → Int :=
  fun r t => if t = k then A r k + q * A r j else A r t

private lemma inColSpan_colAddMul_mp {R C : Nat} (A : Fin R → Fin C → Int)
    (j k : Fin C) (hjk : j ≠ k) (q : Int) (b : Fin R → Int) (h : InColSpan A b) :
    InColSpan (colAddMul A j k q) b := by
  rcases h with ⟨x, hx⟩
  let x' : Fin C → Int := fun t => if t = j then x j - q * x k else x t
  refine ⟨x', ?_⟩
  intro r
  rw [← hx r]
  have hDiff :
      finSum (fun t : Fin C => colAddMul A j k q r t * x' t - A r t * x t) = 0 := by
    have hZero : ∀ t, t ≠ j → t ≠ k → colAddMul A j k q r t * x' t - A r t * x t = 0 := by
      intro t htj htk
      simp only [colAddMul, x', htj, htk, ite_false]
      omega
    have hVal :
        (colAddMul A j k q r j * x' j - A r j * x j) +
        (colAddMul A j k q r k * x' k - A r k * x k) = 0 := by
      have hkj : k ≠ j := fun h => hjk h.symm
      simp only [colAddMul, x', hjk, hkj, ite_true, ite_false]
      rw [Int.mul_sub, Int.add_mul, ← Int.mul_assoc, Int.mul_comm (A r j) q, Int.mul_assoc]
      omega
    by_cases hlt : j.val < k.val
    · rw [finSum_eq_two j k hlt _ hZero]
      exact hVal
    · have hgt : k.val < j.val := by
        have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        omega
      rw [finSum_eq_two k j hgt _ (fun t htk htj => hZero t htj htk)]
      omega
  rw [finSum_sub] at hDiff
  omega

private lemma colAddMul_neg {R C : Nat} (A : Fin R → Fin C → Int)
    (j k : Fin C) (hjk : j ≠ k) (q : Int) :
    colAddMul (colAddMul A j k q) j k (-q) = A := by
  funext r t
  simp only [colAddMul]
  by_cases htk : t = k
  · rw [htk]
    simp only [hjk, ite_true, ite_false, Int.neg_mul]
    omega
  · simp only [htk, ite_false]

private lemma inColSpan_colAddMul {R C : Nat} (A : Fin R → Fin C → Int)
    (j k : Fin C) (hjk : j ≠ k) (q : Int) (b : Fin R → Int) :
    InColSpan (colAddMul A j k q) b ↔ InColSpan A b :=
  ⟨fun h => by rw [← colAddMul_neg A j k hjk q]; exact inColSpan_colAddMul_mp _ j k hjk (-q) b h,
   inColSpan_colAddMul_mp A j k hjk q b⟩

private def finSumNat : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSumNat (fun i => f i.succ)

private lemma finSumNat_succ {m : Nat} (f : Fin (m + 1) → Nat) :
    finSumNat f = f ⟨0, Nat.zero_lt_succ m⟩ + finSumNat (fun i : Fin m => f i.succ) := rfl

private lemma finSumNat_lt_of_single_lt :
    ∀ {m : Nat} (k : Fin m) (f g : Fin m → Nat),
      (∀ i, i ≠ k → f i = g i) → f k < g k → finSumNat f < finSumNat g
  | 0, k, _, _, _, _ => Fin.elim0 k
  | _ + 1, ⟨0, _⟩, f, g, heq, hlt => by
    rw [finSumNat_succ f, finSumNat_succ g]
    have htail : finSumNat (fun i => f i.succ) = finSumNat (fun i => g i.succ) := by
      have hcongr : ∀ {r : Nat} {u v : Fin r → Nat}, (∀ i, u i = v i) → finSumNat u = finSumNat v := by
        intro r
        induction r with
        | zero => intro _ _ _; rfl
        | succ r' ih =>
          intro u v huv
          rw [finSumNat_succ u, finSumNat_succ v, huv ⟨0, Nat.zero_lt_succ _⟩, ih (fun i => huv i.succ)]
      exact hcongr (fun i => heq i.succ (fun h => by
        have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega))
    omega
  | _ + 1, ⟨k + 1, hk⟩, f, g, heq, hlt => by
    rw [finSumNat_succ f, finSumNat_succ g]
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = g ⟨0, Nat.zero_lt_succ _⟩ :=
      heq ⟨0, Nat.zero_lt_succ _⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have ih := finSumNat_lt_of_single_lt ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (fun i => f i.succ) (fun i => g i.succ)
      (fun i hi => heq i.succ (fun h => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
      hlt
    omega

private def findTwoNonzero {C : Nat} (row : Fin C → Int) : Option (Fin C × Fin C) :=
  let nz := (finList C).filter (fun j => decide (row j ≠ 0))
  match nz with
  | a :: b :: _ =>
    if (row a).natAbs ≤ (row b).natAbs then some (a, b) else some (b, a)
  | _ => none

private def findFirstNonzero {C : Nat} (row : Fin C → Int) : Option (Fin C) :=
  ((finList C).filter (fun j => decide (row j ≠ 0))).head?

private lemma findTwoNonzero_some {C : Nat} {row : Fin C → Int} {j k : Fin C}
    (h : findTwoNonzero row = some (j, k)) :
    j ≠ k ∧ row j ≠ 0 ∧ row k ≠ 0 ∧ (row j).natAbs ≤ (row k).natAbs := by
  unfold findTwoNonzero at h
  generalize hnz : (finList C).filter (fun i => decide (row i ≠ 0)) = nz at h
  cases nz with
  | nil => exact nomatch h
  | cons a rest =>
    cases rest with
    | nil => exact nomatch h
    | cons b rest' =>
      have hNodup : (a :: b :: rest').Nodup := hnz ▸ nodup_filter_aux _ nodup_finList
      rw [List.nodup_cons] at hNodup
      have hab : a ≠ b := fun heq => hNodup.1 (heq ▸ List.mem_cons_self)
      have haMem : a ∈ (finList C).filter (fun i => decide (row i ≠ 0)) := by
        rw [hnz]; exact List.mem_cons_self
      have hbMem : b ∈ (finList C).filter (fun i => decide (row i ≠ 0)) := by
        rw [hnz]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have haNz : row a ≠ 0 := of_decide_eq_true (List.mem_filter.mp haMem).2
      have hbNz : row b ≠ 0 := of_decide_eq_true (List.mem_filter.mp hbMem).2
      by_cases hle : (row a).natAbs ≤ (row b).natAbs
      · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨hab, haNz, hbNz, hle⟩
      · simp only [hle, ite_false, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun heq => hab heq.symm, hbNz, haNz, by omega⟩

private lemma findTwoNonzero_none {C : Nat} {row : Fin C → Int}
    (h : findTwoNonzero row = none) (j k : Fin C) (hj : row j ≠ 0) (hk : row k ≠ 0) :
    j = k := by
  unfold findTwoNonzero at h
  generalize hnz : (finList C).filter (fun i => decide (row i ≠ 0)) = nz at h
  have hjMem : j ∈ nz := hnz ▸ List.mem_filter.mpr ⟨mem_finList j, decide_eq_true hj⟩
  have hkMem : k ∈ nz := hnz ▸ List.mem_filter.mpr ⟨mem_finList k, decide_eq_true hk⟩
  cases nz with
  | nil => exact nomatch hjMem
  | cons a rest =>
    cases rest with
    | nil =>
      rw [List.mem_singleton] at hjMem hkMem
      exact hjMem.trans hkMem.symm
    | cons b _ =>
      dsimp only at h
      by_cases hle : (row a).natAbs ≤ (row b).natAbs
      · simp only [hle, ite_true] at h; exact nomatch h
      · simp only [hle, ite_false] at h; exact nomatch h

private def rowAbsSum {R C : Nat} (A : Fin (R + 1) → Fin C → Int) : Nat :=
  finSumNat (fun j : Fin C => (A ⟨0, Nat.zero_lt_succ R⟩ j).natAbs)

private lemma natAbs_sub_ediv_lt (a b : Int) (hb : b ≠ 0) (hle : b.natAbs ≤ a.natAbs) :
    (a + -(a / b) * b).natAbs < a.natAbs := by
  have hmod : a + -(a / b) * b = a % b := by
    have hdiv := Int.mul_ediv_add_emod a b
    rw [Int.neg_mul, Int.mul_comm (a / b) b]
    omega
  rw [hmod]
  have hlt : a % b < (b.natAbs : Int) := Int.emod_lt a hb
  have hge : 0 ≤ a % b := Int.emod_nonneg a hb
  omega

private def reduceRow0Aux {R C : Nat} :
    (fuel : Nat) → (A : Fin (R + 1) → Fin C → Int) → Fin (R + 1) → Fin C → Int
  | 0, A => A
  | fuel + 1, A =>
    match findTwoNonzero (A ⟨0, Nat.zero_lt_succ R⟩) with
    | none => A
    | some (j, k) =>
      let q : Int := -(A ⟨0, Nat.zero_lt_succ R⟩ k / A ⟨0, Nat.zero_lt_succ R⟩ j)
      reduceRow0Aux fuel (colAddMul A j k q)

private lemma reduceRow0Aux_inColSpan {R C : Nat} :
    ∀ (fuel : Nat) (A : Fin (R + 1) → Fin C → Int) (b : Fin (R + 1) → Int),
      InColSpan (reduceRow0Aux fuel A) b ↔ InColSpan A b
  | 0, _, _ => Iff.rfl
  | fuel + 1, A, b => by
    simp only [reduceRow0Aux]
    cases h : findTwoNonzero (A ⟨0, Nat.zero_lt_succ R⟩) with
    | none => exact Iff.rfl
    | some jk =>
      rcases jk with ⟨j, k⟩
      rcases findTwoNonzero_some h with ⟨hjk, _, _, _⟩
      rw [reduceRow0Aux_inColSpan fuel _ b]
      exact inColSpan_colAddMul A j k hjk _ b

private lemma reduceRow0Aux_atMostOne {R C : Nat} :
    ∀ (fuel : Nat) (A : Fin (R + 1) → Fin C → Int),
      rowAbsSum A ≤ fuel →
      ∀ j k : Fin C,
        reduceRow0Aux fuel A ⟨0, Nat.zero_lt_succ R⟩ j ≠ 0 →
        reduceRow0Aux fuel A ⟨0, Nat.zero_lt_succ R⟩ k ≠ 0 →
        j = k
  | 0, A, hfuel, j, _, hj, _ => by
    have hZero : ∀ {m : Nat} (f : Fin m → Nat), finSumNat f = 0 → ∀ i, f i = 0 := by
      intro m
      induction m with
      | zero => intro _ _ i; exact Fin.elim0 i
      | succ m' ih =>
        intro f hf i
        rw [finSumNat_succ] at hf
        cases i with
        | mk iv hiv =>
          cases iv with
          | zero => omega
          | succ iv' => exact ih (fun t => f t.succ) (by omega) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
    have h0 : (A ⟨0, Nat.zero_lt_succ R⟩ j).natAbs = 0 :=
      hZero _ (Nat.eq_zero_of_le_zero hfuel) j
    exact absurd (Int.natAbs_eq_zero.mp h0) hj
  | fuel + 1, A, hfuel, j, k, hj, hk => by
    simp only [reduceRow0Aux] at hj hk
    cases h : findTwoNonzero (A ⟨0, Nat.zero_lt_succ R⟩) with
    | none =>
      simp only [h] at hj hk
      exact findTwoNonzero_none h j k hj hk
    | some p =>
      rcases p with ⟨j0, k0⟩
      simp only [h] at hj hk
      rcases findTwoNonzero_some h with ⟨_, hj0Nz, _, hle0⟩
      let q : Int := -(A ⟨0, Nat.zero_lt_succ R⟩ k0 / A ⟨0, Nat.zero_lt_succ R⟩ j0)
      have hDec : rowAbsSum (colAddMul A j0 k0 q) < rowAbsSum A := by
        unfold rowAbsSum
        apply finSumNat_lt_of_single_lt k0
        · intro t htk
          simp only [colAddMul, htk, ite_false]
        · simp only [colAddMul, ite_true, q]
          exact natAbs_sub_ediv_lt _ _ hj0Nz hle0
      exact reduceRow0Aux_atMostOne fuel (colAddMul A j0 k0 q) (by omega) j k hj hk

private def reduceRow0 {R C : Nat} (A : Fin (R + 1) → Fin (C + 1) → Int) :
    Fin (R + 1) → Fin (C + 1) → Int :=
  let A1 := reduceRow0Aux (rowAbsSum A) A
  match findFirstNonzero (A1 ⟨0, Nat.zero_lt_succ R⟩) with
  | none => A1
  | some j => colSwap A1 ⟨0, Nat.zero_lt_succ C⟩ j

private lemma reduceRow0_inColSpan {R C : Nat} (A : Fin (R + 1) → Fin (C + 1) → Int)
    (b : Fin (R + 1) → Int) :
    InColSpan (reduceRow0 A) b ↔ InColSpan A b := by
  dsimp only [reduceRow0]
  split
  · exact reduceRow0Aux_inColSpan (rowAbsSum A) A b
  · rw [inColSpan_colSwap]
    exact reduceRow0Aux_inColSpan (rowAbsSum A) A b

private lemma reduceRow0_zero_tail {R C : Nat} (A : Fin (R + 1) → Fin (C + 1) → Int)
    (j : Fin C) :
    reduceRow0 A ⟨0, Nat.zero_lt_succ R⟩ j.succ = 0 := by
  unfold reduceRow0
  let A1 := reduceRow0Aux (rowAbsSum A) A
  have hAtMost : ∀ u v : Fin (C + 1),
      A1 ⟨0, Nat.zero_lt_succ R⟩ u ≠ 0 → A1 ⟨0, Nat.zero_lt_succ R⟩ v ≠ 0 → u = v :=
    reduceRow0Aux_atMostOne (rowAbsSum A) A (Nat.le_refl _)
  cases h : findFirstNonzero (A1 ⟨0, Nat.zero_lt_succ R⟩) with
  | none =>
    unfold findFirstNonzero at h
    cases hf : (finList (C + 1)).filter (fun t => decide (A1 ⟨0, Nat.zero_lt_succ R⟩ t ≠ 0)) with
    | nil =>
      by_cases hnz : A1 ⟨0, Nat.zero_lt_succ R⟩ j.succ = 0
      · exact hnz
      · have hmem : j.succ ∈ (finList (C + 1)).filter (fun t => decide (A1 ⟨0, Nat.zero_lt_succ R⟩ t ≠ 0)) :=
          List.mem_filter.mpr ⟨mem_finList j.succ, decide_eq_true hnz⟩
        rw [hf] at hmem
        exact nomatch hmem
    | cons _ _ =>
      rw [hf] at h
      exact nomatch h
  | some p =>
    unfold findFirstNonzero at h
    have hpNz : A1 ⟨0, Nat.zero_lt_succ R⟩ p ≠ 0 := by
      cases hf : (finList (C + 1)).filter (fun t => decide (A1 ⟨0, Nat.zero_lt_succ R⟩ t ≠ 0)) with
      | nil => rw [hf] at h; exact nomatch h
      | cons a _ =>
        rw [hf, List.head?_cons, Option.some.injEq] at h
        subst h
        have hmem : a ∈ (finList (C + 1)).filter (fun t => decide (A1 ⟨0, Nat.zero_lt_succ R⟩ t ≠ 0)) := by
          rw [hf]; exact List.mem_cons_self
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
    simp only [colSwap]
    have hne0 : j.succ ≠ ⟨0, Nat.zero_lt_succ C⟩ := fun heq => by
      have hv := congrArg Fin.val heq; simp only [Fin.val_succ] at hv; omega
    simp only [hne0, ite_false]
    by_cases hjp : j.succ = p
    · simp only [hjp, ite_true]
      by_cases h0 : A1 ⟨0, Nat.zero_lt_succ R⟩ ⟨0, Nat.zero_lt_succ C⟩ = 0
      · exact h0
      · exfalso
        have hp0 := hAtMost ⟨0, Nat.zero_lt_succ C⟩ p h0 hpNz
        rw [← hp0] at hjp
        exact hne0 hjp
    · simp only [hjp, ite_false]
      by_cases hj0 : A1 ⟨0, Nat.zero_lt_succ R⟩ j.succ = 0
      · exact hj0
      · exfalso
        exact hjp (hAtMost j.succ p hj0 hpNz)

private def solveIntSystem : ∀ {R C : Nat}, (Fin R → Fin C → Int) → (Fin R → Int) → Bool
  | 0, _, _, _ => true
  | _ + 1, 0, _, b => (finList _).all (fun r => decide (b r = 0))
  | R + 1, C + 1, A, b =>
    let A' := reduceRow0 A
    let g := A' ⟨0, Nat.zero_lt_succ R⟩ ⟨0, Nat.zero_lt_succ C⟩
    if g = 0 then
      decide (b ⟨0, Nat.zero_lt_succ R⟩ = 0) &&
      solveIntSystem (fun r => A' r.succ) (fun r => b r.succ)
    else if b ⟨0, Nat.zero_lt_succ R⟩ % g = 0 then
      let q := b ⟨0, Nat.zero_lt_succ R⟩ / g
      solveIntSystem
        (fun r j => A' r.succ j.succ)
        (fun r => b r.succ - q * A' r.succ ⟨0, Nat.zero_lt_succ C⟩)
    else
      false

private lemma solveIntSystem_iff :
    ∀ {R C : Nat} (A : Fin R → Fin C → Int) (b : Fin R → Int),
      solveIntSystem A b = true ↔ InColSpan A b
  | 0, _, _, _ =>
    ⟨fun _ => ⟨fun _ => 0, fun r => Fin.elim0 r⟩, fun _ => rfl⟩
  | _ + 1, 0, _, b => by
    simp only [solveIntSystem, List.all_eq_true, InColSpan]
    constructor
    · intro h
      refine ⟨Fin.elim0, fun r => ?_⟩
      change 0 = b r
      exact (of_decide_eq_true (h r (mem_finList r))).symm
    · rintro ⟨_, hx⟩ r _
      have hr : 0 = b r := hx r
      exact decide_eq_true hr.symm
  | R + 1, C + 1, A, b => by
    dsimp only [solveIntSystem]
    rw [← reduceRow0_inColSpan A b]
    have hRow0 : ∀ x : Fin (C + 1) → Int,
        finSum (fun j : Fin (C + 1) => reduceRow0 A ⟨0, Nat.zero_lt_succ R⟩ j * x j) =
        reduceRow0 A ⟨0, Nat.zero_lt_succ R⟩ ⟨0, Nat.zero_lt_succ C⟩ * x ⟨0, Nat.zero_lt_succ C⟩ := by
      intro x
      rw [finSum_succ]
      have htail : finSum (fun j : Fin C => reduceRow0 A ⟨0, Nat.zero_lt_succ R⟩ j.succ * x j.succ) = 0 := by
        rw [finSum_congr (fun j => by rw [reduceRow0_zero_tail A j, Int.zero_mul])]
        exact finSum_zero
      rw [htail, Int.add_zero]
    by_cases hg : reduceRow0 A ⟨0, Nat.zero_lt_succ R⟩ ⟨0, Nat.zero_lt_succ C⟩ = 0
    · simp only [hg, ite_true, Bool.and_eq_true, decide_eq_true_eq,
        solveIntSystem_iff (fun r => reduceRow0 A r.succ) (fun r => b r.succ)]
      constructor
      · rintro ⟨hb0, ⟨x, hx⟩⟩
        refine ⟨x, fun r => ?_⟩
        cases r with
        | mk rv hrv =>
          cases rv with
          | zero => rw [hRow0, hg, Int.zero_mul, hb0]
          | succ r' => exact hx ⟨r', Nat.lt_of_succ_lt_succ hrv⟩
      · rintro ⟨x, hx⟩
        refine ⟨?_, ⟨x, fun r => hx r.succ⟩⟩
        have h0 := hx ⟨0, Nat.zero_lt_succ R⟩
        rw [hRow0, hg, Int.zero_mul] at h0
        exact h0.symm
    · simp only [hg, ite_false]
      let g := reduceRow0 A ⟨0, Nat.zero_lt_succ R⟩ ⟨0, Nat.zero_lt_succ C⟩
      by_cases hmod : b ⟨0, Nat.zero_lt_succ R⟩ % g = 0
      · simp only [g] at hmod
        simp only [hmod, ite_true]
        rw [solveIntSystem_iff]
        let q := b ⟨0, Nat.zero_lt_succ R⟩ / g
        have hqg : g * q = b ⟨0, Nat.zero_lt_succ R⟩ := by
          have hdiv := Int.mul_ediv_add_emod (b ⟨0, Nat.zero_lt_succ R⟩) g
          simp only [g] at hdiv
          rw [hmod, Int.add_zero] at hdiv
          exact hdiv
        constructor
        · rintro ⟨x', hx'⟩
          let x : Fin (C + 1) → Int := fun j =>
            match j with
            | ⟨0, _⟩ => q
            | ⟨t + 1, ht⟩ => x' ⟨t, Nat.lt_of_succ_lt_succ ht⟩
          refine ⟨x, fun r => ?_⟩
          cases r with
          | mk rv hrv =>
            cases rv with
            | zero =>
              rw [hRow0]
              exact hqg
            | succ r' =>
              have hhr := hx' ⟨r', Nat.lt_of_succ_lt_succ hrv⟩
              dsimp only at hhr
              rw [finSum_succ]
              change reduceRow0 A ⟨r' + 1, hrv⟩ ⟨0, Nat.zero_lt_succ C⟩ * q +
                finSum (fun j : Fin C => reduceRow0 A ⟨r' + 1, hrv⟩ j.succ * x' j) = b ⟨r' + 1, hrv⟩
              change finSum (fun j : Fin C => reduceRow0 A ⟨r' + 1, hrv⟩ j.succ * x' j) =
                b ⟨r' + 1, hrv⟩ - q * reduceRow0 A ⟨r' + 1, hrv⟩ ⟨0, Nat.zero_lt_succ C⟩ at hhr
              rw [hhr, Int.mul_comm (reduceRow0 A ⟨r' + 1, hrv⟩ ⟨0, Nat.zero_lt_succ C⟩) q]
              omega
        · rintro ⟨x, hx⟩
          have h0 := hx ⟨0, Nat.zero_lt_succ R⟩
          rw [hRow0] at h0
          have hx0 : x ⟨0, Nat.zero_lt_succ C⟩ = q := by
            have hdiff : g * (x ⟨0, Nat.zero_lt_succ C⟩ - q) = 0 := by
              rw [Int.mul_sub, h0, hqg]; omega
            rcases Int.mul_eq_zero.mp hdiff with hg0 | hx0'
            · exact absurd hg0 hg
            · omega
          refine ⟨fun j => x j.succ, fun r => ?_⟩
          dsimp only
          have hr := hx r.succ
          rw [finSum_succ] at hr
          rw [hx0, Int.mul_comm (reduceRow0 A r.succ ⟨0, Nat.zero_lt_succ C⟩) q] at hr
          change q * reduceRow0 A r.succ ⟨0, Nat.zero_lt_succ C⟩ +
            finSum (fun j : Fin C => reduceRow0 A r.succ j.succ * x j.succ) = b r.succ at hr
          change finSum (fun j : Fin C => reduceRow0 A r.succ j.succ * x j.succ) =
            b r.succ - q * reduceRow0 A r.succ ⟨0, Nat.zero_lt_succ C⟩
          omega
      · simp only [g] at hmod
        simp only [hmod, ite_false]
        constructor
        · intro hF; exact nomatch hF
        · rintro ⟨x, hx⟩
          have h0 := hx ⟨0, Nat.zero_lt_succ R⟩
          rw [hRow0] at h0
          have hdiv0 : b ⟨0, Nat.zero_lt_succ R⟩ % g = 0 := by
            rw [← h0, Int.mul_emod_right]
          exact absurd hdiv0 hmod

private def consTuple {α : Type} {k : Nat} (x : α) (v : Fin k → α) : Fin (k + 1) → α :=
  fun i =>
    match i with
    | ⟨0, _⟩ => x
    | ⟨j + 1, hj⟩ => v ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private def allTuples (V : Nat) : (k : Nat) → List (Fin k → Fin V)
  | 0 => [Fin.elim0]
  | k + 1 =>
    (finList V).flatMap fun x =>
      (allTuples V k).map (consTuple x)

private lemma mem_allTuples (V : Nat) :
    ∀ {k : Nat} (v : Fin k → Fin V), v ∈ allTuples V k
  | 0, v => by
    simp only [allTuples, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | k + 1, v => by
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    refine ⟨v ⟨0, Nat.zero_lt_succ k⟩, mem_finList _, fun i => v i.succ, mem_allTuples V _, ?_⟩
    funext i
    cases i with
    | mk j hj =>
      cases j with
      | zero => rfl
      | succ t => rfl

private lemma nodup_allTuples (V : Nat) :
    ∀ (k : Nat), (allTuples V k).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | k + 1 => by
    have ih := nodup_allTuples V k
    have hFlat : ∀ (xs : List (Fin V)), xs.Nodup →
        (xs.flatMap fun x => (allTuples V k).map (consTuple x)).Nodup := by
      intro xs hxs
      induction xs with
      | nil => exact List.nodup_nil
      | cons x rest ihx =>
        rw [List.nodup_cons] at hxs
        simp only [List.flatMap_cons]
        apply nodup_append_aux
        · exact nodup_map_inj (fun v1 v2 h => by
            funext i
            exact congrFun h i.succ) ih
        · exact ihx hxs.2
        · intro u hu1 hu2
          rcases List.mem_map.mp hu1 with ⟨t1, _, rfl⟩
          rcases List.mem_flatMap.mp hu2 with ⟨y, hy, hyMap⟩
          rcases List.mem_map.mp hyMap with ⟨t2, _, hEq⟩
          have h0 : consTuple y t2 ⟨0, Nat.zero_lt_succ k⟩ =
              consTuple x t1 ⟨0, Nat.zero_lt_succ k⟩ := congrFun hEq ⟨0, Nat.zero_lt_succ k⟩
          change y = x at h0
          subst h0
          exact hxs.1 hy
    exact hFlat (finList V) nodup_finList

private def validTuples (K : FinSimpComplex) (k : Nat) : List (Fin (k + 1) → Fin K.numVerts) :=
  (allTuples K.numVerts (k + 1)).filter (fun v => memTuple K v)

private lemma mem_validTuples_iff (K : FinSimpComplex) (k : Nat)
    (v : Fin (k + 1) → Fin K.numVerts) :
    v ∈ validTuples K k ↔ memTuple K v = true := by
  simp only [validTuples, List.mem_filter, mem_allTuples, true_and]

private lemma nodup_validTuples (K : FinSimpComplex) (k : Nat) :
    (validTuples K k).Nodup :=
  nodup_filter_aux _ (nodup_allTuples K.numVerts (k + 1))

private lemma memTuple_face (K : FinSimpComplex) {k : Nat}
    (i : Fin (k + 2)) (v : Fin (k + 2) → Fin K.numVerts) (hv : memTuple K v = true) :
    memTuple K (face i v) = true := by
  apply K.simplex_subset hv
  intro x hx
  rcases (mem_tupleToList_iff (face i v) x).mp hx with ⟨j, rfl⟩
  simp only [face]
  split <;> exact mem_tupleToList v _

private def tupleEq {k V : Nat} (u v : Fin k → Fin V) : Bool :=
  (finList k).all (fun i => decide (u i = v i))

private lemma tupleEq_iff {k V : Nat} (u v : Fin k → Fin V) :
    tupleEq u v = true ↔ u = v := by
  unfold tupleEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact of_decide_eq_true (h i (mem_finList i))
  · intro h i _
    rw [h]
    exact decide_eq_true rfl

private lemma tupleEq_false_of_ne {k V : Nat} {u v : Fin k → Fin V} (h : u ≠ v) :
    tupleEq u v = false := by
  cases heq : tupleEq u v with
  | false => rfl
  | true => exact absurd ((tupleEq_iff u v).mp heq) h

private def decideCoboundary (K : FinSimpComplex) (m : Nat)
    (c : Cochain K.numVerts (m + 1)) : Bool :=
  let rows := validTuples K (m + 1)
  let cols := validTuples K m
  let A : Fin rows.length → Fin cols.length → Int := fun r j =>
    finSum (fun i : Fin (m + 2) =>
      if tupleEq (face i (rows.get r)) (cols.get j) then altSign i.val else 0)
  let b : Fin rows.length → Int := fun r => c (rows.get r)
  solveIntSystem A b

private lemma decideCoboundary_iff (K : FinSimpComplex) (m : Nat)
    (c : Cochain K.numVerts (m + 1)) :
    decideCoboundary K m c = true ↔ IsCoboundary K m c := by
  unfold decideCoboundary
  rw [solveIntSystem_iff]
  let rows := validTuples K (m + 1)
  let cols := validTuples K m
  let A : Fin rows.length → Fin cols.length → Int := fun r j =>
    finSum (fun i : Fin (m + 2) =>
      if tupleEq (face i (rows.get r)) (cols.get j) then altSign i.val else 0)
  let b : Fin rows.length → Int := fun r => c (rows.get r)
  have hGetInj : ∀ j1 j2 : Fin cols.length, cols.get j1 = cols.get j2 → j1 = j2 :=
    nodup_get_inj (nodup_validTuples K m)
  have hMatVec : ∀ (u : Cochain K.numVerts m) (r : Fin rows.length),
      finSum (fun j : Fin cols.length => A r j * u (cols.get j)) =
      coboundary u (rows.get r) := by
    intro u r
    have hrValid : memTuple K (rows.get r) = true :=
      (mem_validTuples_iff K (m + 1) _).mp (List.get_mem rows r)
    have hExpand :
        finSum (fun j : Fin cols.length => A r j * u (cols.get j)) =
        finSum (fun j : Fin cols.length => finSum (fun i : Fin (m + 2) =>
          (if tupleEq (face i (rows.get r)) (cols.get j) then altSign i.val else 0) * u (cols.get j))) := by
      apply finSum_congr; intro j
      rw [← finSum_mul_right]
    rw [hExpand, finSum_swap]
    simp only [coboundary]
    apply finSum_congr
    intro i
    have hiMem : face i (rows.get r) ∈ cols :=
      (mem_validTuples_iff K m _).mpr (memTuple_face K i (rows.get r) hrValid)
    rcases List.mem_iff_get.mp hiMem with ⟨j0, hj0⟩
    rw [finSum_eq_single j0]
    · have ht : tupleEq (face i (rows.get r)) (cols.get j0) = true :=
        (tupleEq_iff _ _).mpr hj0.symm
      rw [ht, hj0]
      rfl
    · intro j hj
      have hne : face i (rows.get r) ≠ cols.get j := fun heq =>
        hj (hGetInj j j0 (heq.symm.trans hj0.symm))
      rw [tupleEq_false_of_ne hne]
      exact Int.zero_mul _
  constructor
  · rintro ⟨x, hx⟩
    let lookup : (Fin (m + 1) → Fin K.numVerts) → Int := fun w =>
      finSum (fun j : Fin cols.length => if tupleEq (cols.get j) w then x j else 0)
    have hLookup : ∀ j : Fin cols.length, lookup (cols.get j) = x j := by
      intro j
      simp only [lookup]
      rw [finSum_eq_single j]
      · rw [(tupleEq_iff _ _).mpr rfl]
        rfl
      · intro j' hj'
        have hne : cols.get j' ≠ cols.get j := fun h => hj' (hGetInj j' j h)
        rw [tupleEq_false_of_ne hne]
        rfl
    refine ⟨lookup, ?_⟩
    intro v hv
    have hvMem : v ∈ rows := (mem_validTuples_iff K (m + 1) v).mpr hv
    rcases List.mem_iff_get.mp hvMem with ⟨r, rfl⟩
    rw [← hMatVec lookup r]
    rw [finSum_congr (fun j => by rw [hLookup j])]
    exact hx r
  · rintro ⟨u, hu⟩
    refine ⟨fun j => u (cols.get j), ?_⟩
    intro r
    rw [hMatVec u r]
    exact hu (rows.get r) ((mem_validTuples_iff K (m + 1) _).mp (List.get_mem rows r))

-- ============================================================================
-- Section 6: Concrete non-constant nullhomotopic self-map of every `S^{m+1}`
-- ============================================================================

private def foldSphereFun (m : Nat) (x : Fin (m + 3)) : Fin (m + 3) :=
  if x.val = m + 2 then ⟨0, Nat.zero_lt_succ (m + 2)⟩ else x

private lemma foldSphereFun_ne_last (m : Nat) (x : Fin (m + 3)) :
    foldSphereFun m x ≠ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := by
  simp only [foldSphereFun]
  by_cases h : x.val = m + 2
  · simp only [h, ite_true]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega
  · simp only [h, ite_false]
    intro heq
    exact h (congrArg Fin.val heq)

private def foldSphere (m : Nat) : SimpMap (sphereComplex (m + 1)) (sphereComplex (m + 1)) where
  toFun := foldSphereFun m
  map_simplex s _ := by
    simp only [sphereComplex, List.any_eq_true]
    refine ⟨⟨m + 2, Nat.lt_succ_self (m + 2)⟩, mem_finList _, ?_⟩
    cases h : (s.map (foldSphereFun m)).contains ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ with
    | false => rfl
    | true =>
      have hmem := List.contains_iff_mem.mp h
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      exact absurd hx (foldSphereFun_ne_last m x)

private lemma sphere_singleton_simplex (m : Nat) :
    (sphereComplex (m + 1)).isSimplex [⟨0, Nat.zero_lt_succ (m + 2)⟩] = true := by
  simp only [sphereComplex, List.any_eq_true]
  refine ⟨⟨m + 2, Nat.lt_succ_self (m + 2)⟩, mem_finList _, ?_⟩
  cases h : ([⟨0, Nat.zero_lt_succ (m + 2)⟩] : List (Fin (m + 3))).contains
      ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp h
    rw [List.mem_singleton] at hmem
    have hv := congrArg Fin.val hmem
    dsimp only at hv
    omega

private lemma foldSphere_nullhomotopic (m : Nat) : SimpNullhomotopic (foldSphere m) := by
  refine ⟨⟨0, Nat.zero_lt_succ (m + 2)⟩, sphere_singleton_simplex m, SimpHomotopic.step ?_⟩
  intro s _
  change (finList (m + 3)).any (fun w => !(s.map (foldSphereFun m) ++ s.map (fun _ => (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)))).contains w) = true
  rw [List.any_eq_true]
  refine ⟨⟨m + 2, Nat.lt_succ_self (m + 2)⟩, mem_finList _, ?_⟩
  cases h : (s.map (foldSphereFun m) ++ s.map (fun _ => (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)))).contains
      ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ with
  | false => rfl
  | true =>
    have hmem := List.contains_iff_mem.mp h
    rcases List.mem_append.mp hmem with hL | hR
    · rcases List.mem_map.mp hL with ⟨x, _, hx⟩
      exact absurd hx (foldSphereFun_ne_last m x)
    · rcases List.mem_map.mp hR with ⟨_, _, hx⟩
      have hv : (0 : Nat) = m + 2 := congrArg Fin.val hx
      omega

private lemma foldSphere_nonconstant (m : Nat) :
    ∃ u v : Fin (m + 3), (foldSphere m).toFun u ≠ (foldSphere m).toFun v := by
  refine ⟨⟨0, Nat.zero_lt_succ (m + 2)⟩, ⟨1, by omega⟩, ?_⟩
  simp only [foldSphere, foldSphereFun]
  have h0 : ¬ ((0 : Nat) = m + 2) := by omega
  have h1 : ¬ ((1 : Nat) = m + 2) := by omega
  simp only [h0, h1, ite_false]
  intro heq
  have hv : (0 : Nat) = 1 := congrArg Fin.val heq
  omega

end OMA.S_mo_57838

open OMA.S_mo_57838

theorem OMA.solution : type_of% @OMA.S_mo_57838.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L f k c
    exact ⟨coboundary_coboundary c, pullback_coboundary f c⟩
  · intro K L f g m c hHom hc
    exact simpHomotopic_coboundary hHom c hc
  · intro m
    exact ⟨omegaSphere_isCocycle m, fun K f hNull => nullhomotopic_coboundary m f hNull⟩
  · intro m
    exact ⟨sphereDegree_homotopy_invariant m, id_not_coboundary m, id_not_nullhomotopic m⟩
  · refine ⟨decideCoboundary, decideCoboundary_iff, ?_⟩
    intro K m f hNull
    exact (decideCoboundary_iff K m _).mpr (nullhomotopic_coboundary m f hNull)
  · intro m
    have hNull := foldSphere_nullhomotopic m
    exact ⟨foldSphere m, foldSphere_nonconstant m, hNull, nullhomotopic_coboundary m _ hNull⟩
