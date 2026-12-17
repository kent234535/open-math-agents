import OMAStatements.S_mo_122309

namespace OMA.S_mo_122309

private theorem part1_augmentation_split :
    ∀ (R S : Type) (addR : R → R → R) (negR : R → R) (zeroR : R)
      (addS : S → S → S) (negS : S → S) (zeroS : S)
      (η : S → R) (ε : R → S),
      (∀ a b c : R, addR (addR a b) c = addR a (addR b c)) →
      (∀ a : R, addR a zeroR = a ∧ addR zeroR a = a) →
      (∀ a : R, addR a (negR a) = zeroR ∧ addR (negR a) a = zeroR) →
      (∀ a : S, addS (negS a) a = zeroS ∧ addS a zeroS = a) →
      (∀ x y : R, ε (addR x y) = addS (ε x) (ε y)) →
      (∀ x : R, ε (negR x) = negS (ε x)) →
      (∀ s : S, ε (η s) = s) →
      (∀ x : R, η (ε (η (ε x))) = η (ε x)) ∧
      (∀ x : R,
        (∃ s : S, ∃ k : R, x = addR (η s) k ∧ ε k = zeroS) ∧
        (∀ s1 s2 : S, ∀ k1 k2 : R,
          addR (η s1) k1 = addR (η s2) k2 →
          ε k1 = zeroS → ε k2 = zeroS →
          s1 = s2 ∧ k1 = k2)) := by
  intro R S addR negR zeroR addS negS zeroS η ε hRass hRid hRinv hS hεadd hεneg hsec
  refine ⟨?_, ?_⟩
  · intro x
    rw [hsec (ε x)]
  · intro x
    refine ⟨?_, ?_⟩
    · refine ⟨ε x, addR (negR (η (ε x))) x, ?_, ?_⟩
      · rw [← hRass, (hRinv (η (ε x))).1, (hRid x).2]
      · rw [hεadd, hεneg, hsec (ε x), (hS (ε x)).1]
    · intro s1 s2 k1 k2 heq hk1 hk2
      have hs : s1 = s2 := by
        have hεeq := congrArg ε heq
        rw [hεadd, hεadd, hsec s1, hsec s2, hk1, hk2, (hS s1).2, (hS s2).2] at hεeq
        exact hεeq
      refine ⟨hs, ?_⟩
      subst hs
      have hcancel := congrArg (addR (negR (η s1))) heq
      rw [← hRass, ← hRass, (hRinv (η s1)).2, (hRid k1).2, (hRid k2).2] at hcancel
      exact hcancel

private theorem popLast_cons_some {R : Type} (r : R) (rs : List R) :
    ∃ init last, popLast (r :: rs) = some (init, last) := by
  induction rs generalizing r with
  | nil =>
    exact ⟨[], r, rfl⟩
  | cons r2 rest ih =>
    obtain ⟨init, last, h⟩ := ih r2
    refine ⟨r :: init, last, ?_⟩
    simp only [popLast, h]

private theorem part2_bar_extra_deg :
    ∀ (R N : Type) (mul : R → R → R) (one : R) (actL : R → N → N),
      (∀ a : R, mul one a = a) →
      (∀ x : R × List R × N,
        barFace mul mul actL 0 (extraDeg one x) = x) ∧
      (∀ (k : Nat) (x : R × List R × N),
        x.2.1 ≠ [] →
        barFace mul mul actL (k + 1) (extraDeg one x) =
        extraDeg one (barFace mul mul actL k x)) := by
  intro R N mul one actL h1
  refine ⟨?_, ?_⟩
  · intro ⟨r0, rs, n⟩
    unfold extraDeg barFace
    dsimp only
    rw [h1 r0]
  · intro k ⟨r0, rs, n⟩ hne
    cases rs with
    | nil => exact False.elim (hne rfl)
    | cons r1 rest =>
      cases k with
      | zero =>
        unfold extraDeg barFace
        dsimp only
        have hlt : 1 < (r0 :: r1 :: rest).length :=
          Nat.succ_lt_succ (Nat.zero_lt_succ rest.length)
        rw [if_pos hlt]
        rfl
      | succ m =>
        unfold extraDeg barFace
        dsimp only
        refine Decidable.byCases (p := m + 1 < (r1 :: rest).length) (fun hlt => ?_) (fun hlt => ?_)
        · have hlt' : m + 2 < (r0 :: r1 :: rest).length := Nat.succ_lt_succ hlt
          rw [if_pos hlt', if_pos hlt]
          rfl
        · have hlt' : ¬ (m + 2 < (r0 :: r1 :: rest).length) :=
            fun h => hlt (Nat.lt_of_succ_lt_succ h)
          rw [if_neg hlt', if_neg hlt]
          obtain ⟨init, last, hp⟩ := popLast_cons_some r1 rest
          change (match popLast (r0 :: r1 :: rest) with
            | some (init, last) => (one, init, actL last n)
            | none => (one, r0 :: r1 :: rest, n)) =
            (one, (match popLast (r1 :: rest) with
              | some (init, last) => (r0, init, actL last n)
              | none => (r0, r1 :: rest, n)).1 ::
              (match popLast (r1 :: rest) with
              | some (init, last) => (r0, init, actL last n)
              | none => (r0, r1 :: rest, n)).2.1,
              (match popLast (r1 :: rest) with
              | some (init, last) => (r0, init, actL last n)
              | none => (r0, r1 :: rest, n)).2.2)
          simp only [popLast, hp]

private theorem hh_alt_cancel (a b c : Int) :
    (a - b) - (a - c) + (b - c) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg]
  calc ((a + -b) + (-a + c)) + (b + -c)
      = ((a + -a) + (-b + c)) + (b + -c) := by
          rw [Int.add_assoc a (-b) (-a + c), ← Int.add_assoc (-b) (-a) c,
              Int.add_comm (-b) (-a), Int.add_assoc (-a) (-b) c,
              ← Int.add_assoc a (-a) (-b + c)]
    _ = (-b + c) + (b + -c) := by rw [Int.add_right_neg, Int.zero_add]
    _ = (-b + b) + (c + -c) := by
          rw [Int.add_assoc (-b) c (b + -c), ← Int.add_assoc c b (-c),
              Int.add_comm c b, Int.add_assoc b c (-c), ← Int.add_assoc (-b) b (c + -c)]
    _ = 0 := by rw [Int.add_left_neg, Int.add_right_neg, Int.add_zero]

private theorem part3_cyclic_bar :
    ∀ (R : Type) (mul : R → R → R) (one : R),
      (∀ a b c : R, mul (mul a b) c = mul a (mul b c)) →
      (∀ a : R, mul one a = a ∧ mul a one = a) →
      (∀ r : R, cycFace1_0 mul (cycDeg0 one r) = r ∧ cycFace1_1 mul (cycDeg0 one r) = r) ∧
      (∀ x : R × R × R,
        cycFace1_0 mul (cycFace2_1 mul x) = cycFace1_0 mul (cycFace2_0 mul x) ∧
        cycFace1_0 mul (cycFace2_2 mul x) = cycFace1_1 mul (cycFace2_0 mul x) ∧
        cycFace1_1 mul (cycFace2_2 mul x) = cycFace1_1 mul (cycFace2_1 mul x)) ∧
      (∀ (f : R → Int) (x : R × R × R), hhBound12 mul f x = 0) := by
  intro R mul one hass h1
  have hfaces :
      ∀ x : R × R × R,
        cycFace1_0 mul (cycFace2_1 mul x) = cycFace1_0 mul (cycFace2_0 mul x) ∧
        cycFace1_0 mul (cycFace2_2 mul x) = cycFace1_1 mul (cycFace2_0 mul x) ∧
        cycFace1_1 mul (cycFace2_2 mul x) = cycFace1_1 mul (cycFace2_1 mul x) := by
    intro ⟨r0, r1, r2⟩
    unfold cycFace1_0 cycFace1_1 cycFace2_0 cycFace2_1 cycFace2_2
    dsimp only
    exact ⟨(hass r0 r1 r2).symm, hass r2 r0 r1, (hass r1 r2 r0).symm⟩
  refine ⟨?_, hfaces, ?_⟩
  · intro r
    unfold cycFace1_0 cycFace1_1 cycDeg0
    dsimp only
    exact ⟨(h1 r).2, (h1 r).1⟩
  · intro f x
    obtain ⟨hf1, hf2, hf3⟩ := hfaces x
    unfold hhBound12 hhBound1
    rw [hf1, hf2, hf3]
    exact hh_alt_cancel
      (f (cycFace1_0 mul (cycFace2_0 mul x)))
      (f (cycFace1_1 mul (cycFace2_0 mul x)))
      (f (cycFace1_1 mul (cycFace2_1 mul x)))

private theorem part4_units :
    ∀ (R : Type) (mul : R → R → R) (one : R),
      (∀ a b c : R, mul (mul a b) c = mul a (mul b c)) →
      (∀ a : R, mul one a = a ∧ mul a one = a) →
      isUnit mul one one one ∧
      (∀ u u' v v' : R,
        isUnit mul one u u' → isUnit mul one v v' →
        isUnit mul one (mul u v) (mul v' u')) ∧
      (∀ u v1 v2 : R, isUnit mul one u v1 → isUnit mul one u v2 → v1 = v2) := by
  intro R mul one hass h1
  refine ⟨⟨(h1 one).1, (h1 one).1⟩, ?_, ?_⟩
  · intro u u' v v' ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    constructor
    · rw [hass u v (mul v' u'), ← hass v v' u', hv1, (h1 u').1, hu1]
    · rw [hass v' u' (mul u v), ← hass u' u v, hu2, (h1 v).1, hv2]
  · intro u v1 v2 ⟨_, hv1⟩ ⟨hv2, _⟩
    calc v1 = mul v1 one := ((h1 v1).2).symm
      _ = mul v1 (mul u v2) := by rw [hv2]
      _ = mul (mul v1 u) v2 := (hass v1 u v2).symm
      _ = mul one v2 := by rw [hv1]
      _ = v2 := (h1 v2).1

end OMA.S_mo_122309

theorem OMA.solution : type_of% @OMA.S_mo_122309.main :=
  ⟨OMA.S_mo_122309.part1_augmentation_split,
   OMA.S_mo_122309.part2_bar_extra_deg,
   OMA.S_mo_122309.part3_cyclic_bar,
   OMA.S_mo_122309.part4_units⟩
