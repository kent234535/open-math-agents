import OMAStatements.S_mo_487624

namespace OMA.P_mo_487624

open OMA.S_mo_487624

-- Part 1: Singularity at the origin iff vanishing to order at least 2
private lemma singular_iff_vanishes2 (f : Poly2) :
    IsSingularAtOrigin f ↔ VanishesOrder f 2 := by
  constructor
  · rintro ⟨h00, hx, hy⟩ i j hij
    change (1 : Int) * f 1 0 = 0 at hx
    change (1 : Int) * f 0 1 = 0 at hy
    rw [Int.one_mul] at hx hy
    match i, j with
    | 0, 0 => exact h00
    | 1, 0 => exact hx
    | 0, 1 => exact hy
    | i + 2, _ => omega
    | _, j + 2 => omega
    | i + 1, j + 1 => omega
  · intro hv
    refine ⟨hv 0 0 (by omega), ?_, ?_⟩
    · unfold dx
      rw [hv 1 0 (by omega), Int.mul_zero]
    · unfold dy
      rw [hv 0 1 (by omega), Int.mul_zero]

-- Part 2: Exact A_k blow-up reduction and resolution in (k + 1) / 2 steps
private lemma polyAk_mult2 (k : Nat) (hk : 1 ≤ k) : HasMultiplicity (polyAk k) 2 := by
  refine ⟨?_, ⟨0, 2, rfl, fun h => by change (1 : Int) = 0 at h; cases h⟩⟩
  intro i j hij
  unfold polyAk
  rw [if_neg (by omega), if_neg (by omega)]

private lemma polyAk_blowup_step (k : Nat) (hk : 3 ≤ k) :
    blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
  funext a b
  unfold blowupChartX polyAk
  rcases Decidable.em (b ≤ a + 2) with hle | hle
  · rw [if_pos hle]
    rcases Decidable.em (a = 0 ∧ b = 2) with h1 | h1
    · rcases h1 with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
    · rw [if_neg h1]
      have h1' : ¬ (a + 2 - b = 0 ∧ b = 2) := by omega
      rw [if_neg h1']
      rcases Decidable.em (a = k - 2 + 1 ∧ b = 0) with h2 | h2
      · rcases h2 with ⟨rfl, rfl⟩
        rw [if_pos ⟨by omega, rfl⟩, if_pos ⟨rfl, rfl⟩]
      · rw [if_neg h2]
        have h2' : ¬ (a + 2 - b = k + 1 ∧ b = 0) := by omega
        rw [if_neg h2']
  · rw [if_neg hle]
    rw [if_neg (by omega), if_neg (by omega)]

private lemma polyAk_resolve_base (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    ¬ IsSingularAtOrigin (iterBlowupX2 1 (polyAk k)) := by
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl
  · intro hsing
    have h00 := hsing.1
    have : iterBlowupX2 1 (polyAk 1) 0 0 = -1 := rfl
    rw [this] at h00
    cases h00
  · intro hsing
    have hx := hsing.2.1
    have : dx (iterBlowupX2 1 (polyAk 2)) 0 0 = -1 := rfl
    rw [this] at hx
    cases hx

private lemma polyAk_resolve (k : Nat) (hk : 1 ≤ k) :
    ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k)) := by
  suffices ∀ m, ∀ j, 1 ≤ j → j ≤ m → ¬ IsSingularAtOrigin (iterBlowupX2 ((j + 1) / 2) (polyAk j)) by
    exact this k k hk (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro j hj hle; omega
  | succ m ih =>
    intro j hj hle
    rcases Decidable.em (j ≤ 2) with hsmall | hsmall
    · have hdiv : (j + 1) / 2 = 1 := by omega
      rw [hdiv]
      exact polyAk_resolve_base j hj hsmall
    · have h3 : 3 ≤ j := by omega
      have hdiv : (j + 1) / 2 = (j - 2 + 1) / 2 + 1 := by omega
      rw [hdiv]
      change ¬ IsSingularAtOrigin (iterBlowupX2 ((j - 2 + 1) / 2) (blowupChartX (polyAk j) 2))
      rw [polyAk_blowup_step j h3]
      exact ih (j - 2) (by omega) (by omega)

private lemma ak_theorem (k : Nat) (hk : 1 ≤ k) :
    HasMultiplicity (polyAk k) 2 ∧
    (3 ≤ k → blowupChartX (polyAk k) 2 = polyAk (k - 2)) ∧
    ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k)) :=
  ⟨polyAk_mult2 k hk, polyAk_blowup_step k, polyAk_resolve k hk⟩

-- Part 3: ADE triple points (D4, E6, E7, E8) vs non-simple boundary singularities (X9, J10)
private def polyD4 : Poly2 :=
  fun i j => if i = 2 ∧ j = 1 then 1 else if i = 0 ∧ j = 3 then -1 else 0

private def polyE6 : Poly2 :=
  fun i j => if i = 0 ∧ j = 3 then 1 else if i = 4 ∧ j = 0 then -1 else 0

private def polyE7 : Poly2 :=
  fun i j => if i = 0 ∧ j = 3 then 1 else if i = 3 ∧ j = 1 then -1 else 0

private def polyE8 : Poly2 :=
  fun i j => if i = 0 ∧ j = 3 then 1 else if i = 5 ∧ j = 0 then -1 else 0

private def polyX9 : Poly2 :=
  fun i j => if i = 0 ∧ j = 4 then 1 else if i = 4 ∧ j = 0 then -1 else 0

private def polyJ10 : Poly2 :=
  fun i j => if i = 0 ∧ j = 3 then 1 else if i = 6 ∧ j = 0 then -1 else 0

private lemma ade_and_nonsimple_witness :
    ∃ D4 E6 E7 E8 X9 J10 : Poly2,
      HasMultiplicity D4 3 ∧ ¬ IsSingularAtOrigin (blowupChartX D4 3) ∧
      HasMultiplicity E6 3 ∧ ¬ IsSingularAtOrigin (blowupChartX E6 3) ∧
      HasMultiplicity E7 3 ∧ HasMultiplicity (blowupChartX E7 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartX (blowupChartX E7 3) 2) ∧
      HasMultiplicity E8 3 ∧ HasMultiplicity (blowupChartX E8 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartY (blowupChartX E8 3) 2) ∧
      HasMultiplicity X9 4 ∧
      HasMultiplicity J10 3 ∧ HasMultiplicity (blowupChartX J10 3) 3 := by
  refine ⟨polyD4, polyE6, polyE7, polyE8, polyX9, polyJ10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- D4 mult 3
    refine ⟨fun i j hij => by unfold polyD4; rw [if_neg (by omega), if_neg (by omega)],
      ⟨2, 1, rfl, by decide⟩⟩
  · -- blowup(D4) smooth: dy(0,0) = 1
    intro h
    have hy := h.2.2
    have : dy (blowupChartX polyD4 3) 0 0 = 1 := rfl
    rw [this] at hy; cases hy
  · -- E6 mult 3
    refine ⟨fun i j hij => by unfold polyE6; rw [if_neg (by omega), if_neg (by omega)],
      ⟨0, 3, rfl, by decide⟩⟩
  · -- blowup(E6) smooth: dx(0,0) = -1
    intro h
    have hx := h.2.1
    have : dx (blowupChartX polyE6 3) 0 0 = -1 := rfl
    rw [this] at hx; cases hx
  · -- E7 mult 3
    refine ⟨fun i j hij => by unfold polyE7; rw [if_neg (by omega), if_neg (by omega)],
      ⟨0, 3, rfl, by decide⟩⟩
  · -- blowup(E7) mult 2: v^3 - u*v
    refine ⟨?_, ⟨1, 1, rfl, by decide⟩⟩
    intro a b hab
    unfold blowupChartX polyE7
    rcases Decidable.em (b ≤ a + 3) with hle | hle
    · rw [if_pos hle, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hle]
  · -- blowup(blowup(E7)) smooth: dy(0,0) = -1
    intro h
    have hy := h.2.2
    have : dy (blowupChartX (blowupChartX polyE7 3) 2) 0 0 = -1 := rfl
    rw [this] at hy; cases hy
  · -- E8 mult 3
    refine ⟨fun i j hij => by unfold polyE8; rw [if_neg (by omega), if_neg (by omega)],
      ⟨0, 3, rfl, by decide⟩⟩
  · -- blowup(E8) mult 2: v^3 - u^2
    refine ⟨?_, ⟨2, 0, rfl, by decide⟩⟩
    intro a b hab
    unfold blowupChartX polyE8
    rcases Decidable.em (b ≤ a + 3) with hle | hle
    · rw [if_pos hle, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hle]
  · -- blowupY(blowupX(E8)) smooth: dy(0,0) = 1
    intro h
    have hy := h.2.2
    have : dy (blowupChartY (blowupChartX polyE8 3) 2) 0 0 = 1 := rfl
    rw [this] at hy; cases hy
  · -- X9 mult 4
    refine ⟨fun i j hij => by unfold polyX9; rw [if_neg (by omega), if_neg (by omega)],
      ⟨0, 4, rfl, by decide⟩⟩
  · -- J10 mult 3
    refine ⟨fun i j hij => by unfold polyJ10; rw [if_neg (by omega), if_neg (by omega)],
      ⟨0, 3, rfl, by decide⟩⟩
  · -- blowup(J10) still mult 3: v^3 - u^3
    refine ⟨?_, ⟨0, 3, rfl, by decide⟩⟩
    intro a b hab
    unfold blowupChartX polyJ10
    rcases Decidable.em (b ≤ a + 3) with hle | hle
    · rw [if_pos hle, if_neg (by omega), if_neg (by omega)]
    · rw [if_neg hle]

end OMA.P_mo_487624

theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.P_mo_487624.singular_iff_vanishes2
  · exact OMA.P_mo_487624.ak_theorem
  · exact OMA.P_mo_487624.ade_and_nonsimple_witness
