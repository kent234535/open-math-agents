/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import OMAStatements.S_mo_311019

/-!
# Proof for `mo-311019`: Decomposition of Forcing Iterations

Self-contained first-principles proof (0 extra imports beyond `OMAStatements.S_mo_311019`).
-/

namespace OMA.P_mo_311019

open OMA.S_mo_311019

/-! ## Part 1: Two-Step Quotient Factoring via Forcing Projections -/

private theorem projFilter_isFilter {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    {H : ℙ.P → Prop} (hH : IsFilter ℙ H) :
    IsFilter ℚ (projFilter π H) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨ℙ.top, hH.1, ?_⟩
    rw [π.map_top]
    exact ℚ.le_refl ℚ.top
  · intro q₁ q₂ ⟨p, hp, hle⟩ hq
    exact ⟨p, hp, ℚ.le_trans hle hq⟩
  · intro q₁ q₂ ⟨p₁, hp₁, hle₁⟩ ⟨p₂, hp₂, hle₂⟩
    obtain ⟨r, hr, hr₁, hr₂⟩ := hH.2.2 hp₁ hp₂
    exact ⟨π.proj r, ⟨r, hr, ℚ.le_refl _⟩,
      ℚ.le_trans (π.mono hr₁) hle₁, ℚ.le_trans (π.mono hr₂) hle₂⟩

private theorem projFilter_isGeneric {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    {H : ℙ.P → Prop} (hH : IsGeneric ℙ H) :
    IsGeneric ℚ (projFilter π H) := by
  refine ⟨projFilter_isFilter π hH.1, ?_⟩
  intro q₀ D ⟨p₀, hp₀, hle₀⟩ hD
  let E : ℙ.P → Prop := fun p => ∃ q, ℚ.le (π.proj p) q ∧ D q
  have hE : IsDenseBelow ℙ p₀ E := by
    intro p hp
    have hq₀ : ℚ.le (π.proj p) q₀ := ℚ.le_trans (π.mono hp) hle₀
    obtain ⟨q, hqp, hDq⟩ := hD (π.proj p) hq₀
    obtain ⟨r, hrp, hrq⟩ := π.lift p q hqp
    exact ⟨r, hrp, q, hrq, hDq⟩
  obtain ⟨r, hHr, q, hrq, hDq⟩ := hH.2 p₀ E hp₀ hE
  exact ⟨q, ⟨r, hHr, hrq⟩, hDq⟩

private theorem quotient_restrict_isFilter {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    {H : ℙ.P → Prop} (hH : IsFilter ℙ H) (hTop : projFilter π H ℚ.top) :
    IsFilter (QuotientPoset π (projFilter π H) hTop) (fun x => H x.1) := by
  refine ⟨hH.1, ?_, ?_⟩
  · intro x y hx hxy
    exact hH.2.1 hx hxy
  · intro x y hx hy
    obtain ⟨r, hr, hrx, hry⟩ := hH.2.2 hx hy
    exact ⟨⟨r, ⟨r, hr, ℚ.le_refl _⟩⟩, hr, hrx, hry⟩

private theorem liftFilter_isFilter {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    {G : ℚ.P → Prop} (hG : IsFilter ℚ G)
    {H : (QuotientPoset π G hG.1).P → Prop} (hH : IsFilter (QuotientPoset π G hG.1) H) :
    IsFilter ℙ (liftFilter π G hG.1 H) := by
  refine ⟨⟨π.map_top ▸ hG.1, hH.1⟩, ?_, ?_⟩
  · intro p q ⟨hpG, hpH⟩ hpq
    have hqG : G (π.proj q) := hG.2.1 hpG (π.mono hpq)
    exact ⟨hqG, hH.2.1 (p := ⟨p, hpG⟩) (q := ⟨q, hqG⟩) hpH hpq⟩
  · intro p₁ p₂ ⟨hp₁G, hp₁H⟩ ⟨hp₂G, hp₂H⟩
    obtain ⟨r, hrH, hr₁, hr₂⟩ := hH.2.2 (p := ⟨p₁, hp₁G⟩) (q := ⟨p₂, hp₂G⟩) hp₁H hp₂H
    exact ⟨r.1, ⟨r.2, hrH⟩, hr₁, hr₂⟩

private theorem liftFilter_isGeneric {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ)
    {G : ℚ.P → Prop} (hG : IsGeneric ℚ G)
    {H : (QuotientPoset π G hG.1.1).P → Prop}
    (hH : IsGeneric (QuotientPoset π G hG.1.1) H) :
    IsGeneric ℙ (liftFilter π G hG.1.1 H) := by
  refine ⟨liftFilter_isFilter π hG.1 hH.1, ?_⟩
  intro p₀ D ⟨hp₀G, hp₀H⟩ hD
  let Dq : (QuotientPoset π G hG.1.1).P → Prop := fun x => D x.1
  have hDq : IsDenseBelow (QuotientPoset π G hG.1.1) ⟨p₀, hp₀G⟩ Dq := by
    intro x hxp₀
    let E : ℚ.P → Prop := fun q => ∃ r, ℙ.le r x.1 ∧ D r ∧ ℚ.le q (π.proj r)
    have hE : IsDenseBelow ℚ (π.proj x.1) E := by
      intro q hqx
      obtain ⟨r₁, hr₁x, hr₁q⟩ := π.lift x.1 q hqx
      obtain ⟨r, hrr₁, hDr⟩ := hD r₁ (ℙ.le_trans hr₁x hxp₀)
      have hrx : ℙ.le r x.1 := ℙ.le_trans hrr₁ hr₁x
      have hrq : ℚ.le (π.proj r) q := ℚ.le_trans (π.mono hrr₁) hr₁q
      exact ⟨π.proj r, hrq, r, hrx, hDr, ℚ.le_refl _⟩
    obtain ⟨q, hqG, r, hrx, hDr, hqr⟩ := hG.2 (π.proj x.1) E x.2 hE
    have hrG : G (π.proj r) := hG.1.2.1 hqG hqr
    exact ⟨⟨r, hrG⟩, hrx, hDr⟩
  obtain ⟨y, hyH, hDy⟩ := hH.2 ⟨p₀, hp₀G⟩ Dq hp₀H hDq
  exact ⟨y.1, ⟨y.2, hyH⟩, hDy⟩

/-! ## Part 2: Finite-Stage Projection and Universal Finite-Tuple Decision -/

private theorem finProd_projection (a b : Nat) (hab : a ≤ b) (Q : Fin b → ForcingPoset) :
    ∃ π : ForcingProjection (finProdPoset b Q)
        (finProdPoset a (fun i => Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)),
      ∀ p i, π.proj p i = p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩ := by
  refine ⟨{
    proj := fun p i => p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩
    mono := fun h i => h ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩
    map_top := rfl
    lift := fun p q hqp => ?_
  }, fun _ _ => rfl⟩
  let r : (finProdPoset b Q).P := fun j =>
    if h : j.1 < a then q ⟨j.1, h⟩ else p j
  refine ⟨r, ?_, ?_⟩
  · intro j
    dsimp only [r]
    split
    · next h => exact hqp ⟨j.1, h⟩
    · exact (Q j).le_refl (p j)
  · intro i
    dsimp only [r]
    rw [dif_pos i.2]
    exact (Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩).le_refl (q i)

private theorem finite_tuple_decision (ℙ : ForcingPoset) :
    ∀ (k : Nat) (I : Type) (τ : Fin k → I → ℙ.P → Prop),
      IsNameForFunc ℙ τ →
      IsDense ℙ (fun p => ∃ g : Fin k → I, ∀ a : Fin k, τ a (g a) p) := by
  intro k
  induction k with
  | zero =>
    intro I τ _ p
    exact ⟨p, ℙ.le_refl p, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro I τ hτ p
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    obtain ⟨p₁, hp₁p, iLast, hLast⟩ := (hτ last).1.1 p
    let τ' : Fin k → I → ℙ.P → Prop := fun a => τ a.castSucc
    have hτ' : IsNameForFunc ℙ τ' := fun a => hτ a.castSucc
    obtain ⟨q, hqp₁, g', hg'⟩ := ih I τ' hτ' p₁
    have hLast_q : τ last iLast q := (hτ last).2 hqp₁ hLast
    let g : Fin (k + 1) → I := fun a =>
      if h : a.1 < k then g' ⟨a.1, h⟩ else iLast
    refine ⟨q, ℙ.le_trans hqp₁ hp₁p, g, ?_⟩
    intro a
    dsimp only [g]
    split
    · next h =>
      exact hg' ⟨a.1, h⟩
    · next h =>
      have ha : a = last := by
        apply Fin.ext
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp a.2) (Nat.le_of_not_lt h)
      rw [ha]
      exact hLast_q

/-! ## Part 3: Countable Closure Implies Countable Distributivity and Sequence Decision -/

private noncomputable def chooseChain (ℙ : ForcingPoset) (D : Nat → ℙ.P → Prop)
    (hD : ∀ n, IsDenseOpen ℙ (D n)) (p : ℙ.P) : Nat → ℙ.P
  | 0 => p
  | n + 1 => Classical.choose ((hD n).1 (chooseChain ℙ D hD p n))

private theorem chooseChain_spec (ℙ : ForcingPoset) (D : Nat → ℙ.P → Prop)
    (hD : ∀ n, IsDenseOpen ℙ (D n)) (p : ℙ.P) (n : Nat) :
    ℙ.le (chooseChain ℙ D hD p (n + 1)) (chooseChain ℙ D hD p n) ∧
      D n (chooseChain ℙ D hD p (n + 1)) :=
  Classical.choose_spec ((hD n).1 (chooseChain ℙ D hD p n))

private theorem countablyClosed_implies_distributive (ℙ : ForcingPoset)
    (hClosed : IsCountablyClosed ℙ) :
    IsCountablyDistributive ℙ := by
  intro D hD p
  let f := chooseChain ℙ D hD p
  have hdec : ∀ n, ℙ.le (f (n + 1)) (f n) := fun n => (chooseChain_spec ℙ D hD p n).1
  obtain ⟨q, hq⟩ := hClosed f hdec
  refine ⟨q, hq 0, ?_⟩
  intro n
  exact (hD n).2 (hq (n + 1)) (chooseChain_spec ℙ D hD p n).2

private theorem distributive_decides_omega_seq (ℙ : ForcingPoset)
    (hDist : IsCountablyDistributive ℙ) (I : Type) (τ : Nat → I → ℙ.P → Prop)
    (hτ : IsNameForFunc ℙ τ) :
    IsDense ℙ (fun p => ∃ g : Nat → I, ∀ n : Nat, τ n (g n) p) := by
  intro p
  obtain ⟨q, hqp, hdec⟩ := hDist (fun n r => ∃ i : I, τ n i r) (fun n => (hτ n).1) p
  exact ⟨q, hqp, fun n => Classical.choose (hdec n), fun n => Classical.choose_spec (hdec n)⟩

/-! ## Part 4: Counterexample `Col(ω, Nat → Bool)` -/

private def diagFn (g : Nat → (Nat → Bool)) : Nat → Bool :=
  fun n => !(g n n)

private theorem diagFn_ne (g : Nat → (Nat → Bool)) (m : Nat) : g m ≠ diagFn g := by
  intro heq
  have hval : g m m = !(g m m) := congrFun heq m
  cases h : g m m <;> rw [h] at hval <;> cases hval

private theorem colPoset_escapes_countable_support (g : Nat → (Nat → Bool)) :
    IsDenseOpen (colPoset (Nat → Bool))
      (fun (p : List (Nat → Bool)) =>
        ∃ k : Nat, ∃ x : Nat → Bool, p[k]? = some x ∧ ∀ m : Nat, g m ≠ x) := by
  refine ⟨?_, ?_⟩
  · intro (p : List (Nat → Bool))
    refine ⟨p ++ [diagFn g], ⟨[diagFn g], rfl⟩, p.length, diagFn g, ?_, diagFn_ne g⟩
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · intro (p : List (Nat → Bool)) (q : List (Nat → Bool)) ⟨r, hr⟩ ⟨k, x, hpk, hne⟩
    refine ⟨k, x, ?_, hne⟩
    have hk : k < p.length := by
      cases Nat.lt_or_ge k p.length with
      | inl h => exact h
      | inr h =>
        rw [List.getElem?_eq_none h] at hpk
        cases hpk
    rw [← hr, List.getElem?_append_left hk]
    exact hpk

private theorem colPoset_not_distributive :
    ¬ IsCountablyDistributive (colPoset (Nat → Bool)) := by
  intro hDist
  let D : Nat → List (Nat → Bool) → Prop := fun n p => n < p.length
  have hD : ∀ n, IsDenseOpen (colPoset (Nat → Bool)) (D n) := by
    intro n
    refine ⟨?_, ?_⟩
    · intro (p : List (Nat → Bool))
      let r : List (Nat → Bool) := List.replicate (n + 1) (fun _ => false)
      refine ⟨p ++ r, ⟨r, rfl⟩, ?_⟩
      change n < (p ++ r).length
      rw [List.length_append, List.length_replicate]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_left (n + 1) p.length)
    · intro (p : List (Nat → Bool)) (q : List (Nat → Bool)) ⟨r, hr⟩ hnp
      change n < q.length
      rw [← hr, List.length_append]
      exact Nat.lt_of_lt_of_le hnp (Nat.le_add_right p.length r.length)
  obtain ⟨(q : List (Nat → Bool)), _, hq⟩ := hDist D hD []
  exact Nat.lt_irrefl q.length (hq q.length)

end OMA.P_mo_311019

theorem OMA.solution : type_of% @OMA.S_mo_311019.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℙ ℚ π
    refine ⟨?_, ?_⟩
    · intro H hH
      exact ⟨OMA.P_mo_311019.projFilter_isGeneric π hH,
        fun hTop => OMA.P_mo_311019.quotient_restrict_isFilter π hH.1 hTop⟩
    · intro G hG H hH
      exact OMA.P_mo_311019.liftFilter_isGeneric π hG hH
  · exact ⟨OMA.P_mo_311019.finProd_projection, OMA.P_mo_311019.finite_tuple_decision⟩
  · intro ℙ hClosed
    have hDist := OMA.P_mo_311019.countablyClosed_implies_distributive ℙ hClosed
    exact ⟨hDist, OMA.P_mo_311019.distributive_decides_omega_seq ℙ hDist⟩
  · exact ⟨OMA.P_mo_311019.colPoset_escapes_countable_support,
      OMA.P_mo_311019.colPoset_not_distributive,
      fun hClosed => OMA.P_mo_311019.colPoset_not_distributive
        (OMA.P_mo_311019.countablyClosed_implies_distributive _ hClosed)⟩
