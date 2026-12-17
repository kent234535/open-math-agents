import OMAStatements.S_mo_363844

open OMA.S_mo_363844

namespace OMA.P_mo_363844

private lemma cycPhi_face (A B : E1Algebra) {n : Nat}
    (i : Fin (n + 2)) (x : CycBar (tensorAlg A B) (n + 1)) :
    cycPhi A B (face (tensorAlg A B) i x) =
      (face A i (cycPhi A B x).1, face B i (cycPhi A B x).2) := by
  apply Prod.ext
  · funext j
    unfold cycPhi face
    dsimp only
    by_cases h1 : i.val < n + 1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : j.val < i.val
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : j.val = i.val
        · rw [if_pos h3, if_pos h3]; rfl
        · rw [if_neg h3, if_neg h3]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.val = 0
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]
  · funext j
    unfold cycPhi face
    dsimp only
    by_cases h1 : i.val < n + 1
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : j.val < i.val
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : j.val = i.val
        · rw [if_pos h3, if_pos h3]; rfl
        · rw [if_neg h3, if_neg h3]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : j.val = 0
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]

private lemma cycPhi_degen (A B : E1Algebra) {n : Nat}
    (i : Fin (n + 1)) (x : CycBar (tensorAlg A B) n) :
    cycPhi A B (degen (tensorAlg A B) i x) =
      (degen A i (cycPhi A B x).1, degen B i (cycPhi A B x).2) := by
  apply Prod.ext
  · funext j
    unfold cycPhi degen
    dsimp only
    by_cases h1 : j.val ≤ i.val
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : j.val = i.val + 1
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]
  · funext j
    unfold cycPhi degen
    dsimp only
    by_cases h1 : j.val ≤ i.val
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : j.val = i.val + 1
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]

private lemma cycPhi_cyclicOp (A B : E1Algebra) {n : Nat}
    (x : CycBar (tensorAlg A B) n) :
    cycPhi A B (cyclicOp (tensorAlg A B) x) =
      (cyclicOp A (cycPhi A B x).1, cyclicOp B (cycPhi A B x).2) := by
  apply Prod.ext
  · funext j
    unfold cycPhi cyclicOp
    dsimp only
    by_cases h : j.val = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · funext j
    unfold cycPhi cyclicOp
    dsimp only
    by_cases h : j.val = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]

private lemma cyclicPow_formula (A : E1Algebra) {n : Nat} :
    ∀ (k : Nat), k ≤ n + 1 → ∀ (x : CycBar A n) (j : Fin (n + 1)),
      cyclicPow A k x j = x ⟨(j.val + (n + 1 - k)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  | 0, _, x, j => by
    unfold cyclicPow
    congr 1
    apply Fin.ext
    dsimp only
    have hj : j.val < n + 1 := j.isLt
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  | k + 1, hk, x, j => by
    unfold cyclicPow cyclicOp
    have ih := cyclicPow_formula A k (by omega) x
    by_cases hj0 : j.val = 0
    · simp only [hj0, if_pos]
      rw [ih ⟨n, by omega⟩]
      congr 1
      apply Fin.ext
      dsimp only
      have h1 : n + (n + 1 - k) = (n + 1) + (n - k) := by omega
      have h2 : 0 + (n + 1 - (k + 1)) = n - k := by omega
      rw [h1, h2, Nat.add_mod_left]
    · simp only [hj0, if_neg, not_false_eq_true]
      rw [ih ⟨j.val - 1, by omega⟩]
      congr 1
      apply Fin.ext
      dsimp only
      have h1 : j.val - 1 + (n + 1 - k) = j.val + (n + 1 - (k + 1)) := by omega
      rw [h1]

private lemma cyclicPow_order (A : E1Algebra) {n : Nat} (x : CycBar A n) :
    cyclicPow A (n + 1) x = x := by
  funext j
  rw [cyclicPow_formula A (n + 1) (Nat.le_refl _) x j]
  congr 1
  apply Fin.ext
  dsimp only
  have hj : j.val < n + 1 := j.isLt
  rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hj]

private def hh0Fwd (A B : E1Algebra) : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
  Quot.lift
    (fun p => (Quot.mk (HH0Rel A) p.1, Quot.mk (HH0Rel B) p.2))
    (fun _ _ h => by
      rcases h with ⟨u, v, h1, h2⟩
      apply Prod.ext
      · apply Quot.sound
        exact ⟨u.1, v.1, congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · apply Quot.sound
        exact ⟨u.2, v.2, congrArg Prod.snd h1, congrArg Prod.snd h2⟩)

private def hh0BwdLeft (A B : E1Algebra) (a : A.Carrier) : HH0 B → HH0 (tensorAlg A B) :=
  Quot.lift
    (fun b => Quot.mk (HH0Rel (tensorAlg A B)) (a, b))
    (fun b1 b2 h => by
      rcases h with ⟨u, v, hb1, hb2⟩
      apply Quot.sound
      refine ⟨(a, u), (A.one, v), ?_, ?_⟩
      · exact Prod.ext (A.mul_one a).symm hb1
      · exact Prod.ext (A.one_mul a).symm hb2)

private def hh0Bwd (A B : E1Algebra) : HH0 A × HH0 B → HH0 (tensorAlg A B) :=
  fun p =>
    Quot.lift
      (fun a => hh0BwdLeft A B a p.2)
      (fun a1 a2 h => by
        rcases h with ⟨u, v, ha1, ha2⟩
        induction p.2 using Quot.ind with
        | _ b =>
          apply Quot.sound
          refine ⟨(u, b), (v, B.one), ?_, ?_⟩
          · exact Prod.ext ha1 (B.mul_one b).symm
          · exact Prod.ext ha2 (B.one_mul b).symm)
      p.1

/-- Free associative algebra on two generators (words over Bool), strictly noncommutative. -/
private def freeWordAlg : E1Algebra where
  Carrier := List Bool
  one := []
  mul := List.append
  mul_assoc := List.append_assoc
  one_mul := List.nil_append
  mul_one := List.append_nil

end OMA.P_mo_363844

theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B n
    refine ⟨fun _ => rfl, fun _ => rfl,
      OMA.P_mo_363844.cycPhi_face A B,
      OMA.P_mo_363844.cycPhi_degen A B,
      OMA.P_mo_363844.cycPhi_cyclicOp A B,
      OMA.P_mo_363844.cyclicPow_order A⟩
  · intro A B
    refine ⟨OMA.P_mo_363844.hh0Fwd A B, ⟨OMA.P_mo_363844.hh0Bwd A B, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro x
      induction x using Quot.ind with
      | _ p => rfl
    · intro y
      rcases y with ⟨qa, qb⟩
      induction qa using Quot.ind with
      | _ a =>
        induction qb using Quot.ind with
        | _ b => rfl
  · refine ⟨OMA.P_mo_363844.freeWordAlg, [false], [true], ?_⟩
    intro h
    cases h
