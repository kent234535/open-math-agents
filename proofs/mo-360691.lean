import OMAStatements.S_mo_360691
import Mathlib.Topology.LocallyClosed
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Fintype.Card

/-!
# Proof of mo-360691: Scissor Relations in Grothendieck Rings and Their Motivic Origin

Proves all five parts of `OMA.S_mo_360691.main` using native Mathlib types:
1. Universal property of `GrothendieckScissorGroup X` via `FreeAbelianGroup.lift` and
   `QuotientAddGroup.lift`.
2. Empty-set vanishing `[∅] = 0`, closed Mayer–Vietoris `[C₁ ∪ C₂] + [C₁ ∩ C₂] = [C₁] + [C₂]`,
   and finite closed-stratification additivity by induction on `n`.
3. Finite point-counting realization `A ↦ (Nat.card A.1 : ℤ)` via `Equiv` splitting
   `A ≃ (A \ C) ⊕ (A ∩ C)`.
4. Multiplicativity of point-counting on products `A ×ˢ B` via `Equiv.Set.prod`.
5. Motivic / compactly supported cohomology localization identity `χ(X) = χ(U) + χ(Z)` via
   rank–nullity (`LinearMap.finrank_range_add_finrank_ker`) and a telescoping alternating sum.
-/

namespace OMA.P_mo_360691

open OMA.S_mo_360691

universe u v

private theorem scissorClass_eq {X : Type u} [TopologicalSpace X]
    (A : LocallyClosed X) (C : Set X) (hC : IsClosed C) :
    scissorClass A =
      scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩ +
      scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ := by
  have hmem :
      FreeAbelianGroup.of A
        - FreeAbelianGroup.of ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
        - FreeAbelianGroup.of ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ ∈ scissorRel X :=
    AddSubgroup.subset_closure ⟨A, C, hC, rfl⟩
  have hq :
      QuotientAddGroup.mk (s := scissorRel X)
        (FreeAbelianGroup.of A
          - FreeAbelianGroup.of ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
          - FreeAbelianGroup.of ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change scissorClass A
    - scissorClass ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
    - scissorClass ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩ = 0 at hq
  rw [sub_sub, sub_eq_zero] at hq
  exact hq

private theorem scissorClass_congr {X : Type u} [TopologicalSpace X]
    {A B : LocallyClosed X} (h : A.1 = B.1) :
    scissorClass A = scissorClass B := by
  cases A; cases B; simp only at h; subst h; rfl

private theorem universal_property (X : Type u) [TopologicalSpace X]
    (M : Type v) [AddCommGroup M] (μ : LocallyClosed X → M) :
    IsScissorAdditive μ ↔
      ∃! φ : GrothendieckScissorGroup X →+ M,
        ∀ A : LocallyClosed X, φ (scissorClass A) = μ A := by
  constructor
  · intro hμ
    let f : FreeAbelianGroup (LocallyClosed X) →+ M := FreeAbelianGroup.lift μ
    have hker : scissorRel X ≤ f.ker := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro g ⟨A, C, hC, rfl⟩
      change f _ = 0
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of,
          FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact hμ A C hC
    refine ⟨QuotientAddGroup.lift (scissorRel X) f hker, ?_, ?_⟩
    · intro A
      change f (FreeAbelianGroup.of A) = μ A
      exact FreeAbelianGroup.lift_apply_of μ A
    · intro ψ hψ
      apply QuotientAddGroup.addMonoidHom_ext
      apply FreeAbelianGroup.lift_ext
      intro A
      simpa [scissorClass, f, FreeAbelianGroup.lift_apply_of] using hψ A
  · rintro ⟨φ, hφ, _⟩ A C hC
    have h1 := hφ A
    have h2 := hφ ⟨A.1 \ C, A.2.inter hC.isOpen_compl.isLocallyClosed⟩
    have h3 := hφ ⟨A.1 ∩ C, A.2.inter hC.isLocallyClosed⟩
    rw [← h1, ← h2, ← h3, ← map_add, ← scissorClass_eq A C hC]

private theorem scissorClass_empty (X : Type u) [TopologicalSpace X] :
    scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) = 0 := by
  have h := scissorClass_eq (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) ∅ isClosed_empty
  have h1 : scissorClass (⟨∅ \ ∅, isClosed_empty.isLocallyClosed.inter isClosed_empty.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) :=
    scissorClass_congr (Set.empty_sdiff ∅)
  have h2 : scissorClass (⟨∅ ∩ ∅, isClosed_empty.isLocallyClosed.inter isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) :=
    scissorClass_congr (Set.empty_inter ∅)
  rw [h1, h2] at h
  have h0 := congrArg (fun x => x - scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X)) h
  rw [sub_self, add_sub_cancel_right] at h0
  exact h0.symm

private theorem scissorClass_mayer_vietoris {X : Type u} [TopologicalSpace X]
    (C₁ C₂ : Set X) (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) :
    scissorClass ⟨C₁ ∪ C₂, (hC₁.union hC₂).isLocallyClosed⟩ +
      scissorClass ⟨C₁ ∩ C₂, (hC₁.inter hC₂).isLocallyClosed⟩ =
    scissorClass ⟨C₁, hC₁.isLocallyClosed⟩ +
      scissorClass ⟨C₂, hC₂.isLocallyClosed⟩ := by
  have hu := scissorClass_eq ⟨C₁ ∪ C₂, (hC₁.union hC₂).isLocallyClosed⟩ C₂ hC₂
  have hc := scissorClass_eq ⟨C₁, hC₁.isLocallyClosed⟩ C₂ hC₂
  have hd : scissorClass (⟨(C₁ ∪ C₂) \ C₂, (hC₁.union hC₂).isLocallyClosed.inter hC₂.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass (⟨C₁ \ C₂, hC₁.isLocallyClosed.inter hC₂.isOpen_compl.isLocallyClosed⟩ : LocallyClosed X) :=
    scissorClass_congr Set.union_sdiff_right
  have hi : scissorClass (⟨(C₁ ∪ C₂) ∩ C₂, (hC₁.union hC₂).isLocallyClosed.inter hC₂.isLocallyClosed⟩ : LocallyClosed X) =
      scissorClass (⟨C₂, hC₂.isLocallyClosed⟩ : LocallyClosed X) :=
    scissorClass_congr Set.union_inter_cancel_right
  rw [hd, hi] at hu
  rw [hu, hc, add_right_comm]

private theorem scissorClass_stratification {X : Type u} [TopologicalSpace X] :
    ∀ (n : ℕ) (Z : Fin (n + 1) → Set X) (hZ : ∀ i, IsClosed (Z i)),
      Z ⟨0, Nat.zero_lt_succ n⟩ = ∅ →
      (∀ i : Fin n, Z i.castSucc ⊆ Z i.succ) →
      scissorClass ⟨Z ⟨n, Nat.lt_succ_self n⟩, (hZ _).isLocallyClosed⟩ =
        ∑ i : Fin n,
          scissorClass ⟨Z i.succ \ Z i.castSucc,
            (hZ i.succ).isLocallyClosed.inter (hZ i.castSucc).isOpen_compl.isLocallyClosed⟩
  | 0, Z, hZ, h0, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [scissorClass_congr (B := ⟨∅, isClosed_empty.isLocallyClosed⟩) h0, scissorClass_empty]
  | n + 1, Z, hZ, h0, hmono => by
      have hstep := scissorClass_eq
        ⟨Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩, (hZ _).isLocallyClosed⟩
        (Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)
        (hZ _)
      have hinter :
          Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∩ Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ =
          Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ :=
        Set.inter_eq_right.mpr (hmono ⟨n, Nat.lt_succ_self n⟩)
      have hinter_cls : scissorClass (⟨Z ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ∩ Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩, (hZ _).isLocallyClosed.inter (hZ _).isLocallyClosed⟩ : LocallyClosed X) = scissorClass ⟨Z ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩, (hZ _).isLocallyClosed⟩ := scissorClass_congr hinter
      rw [hinter_cls] at hstep
      have ih := scissorClass_stratification n (fun i => Z i.castSucc) (fun i => hZ i.castSucc)
        h0 (fun i => hmono i.castSucc)
      rw [Fin.sum_univ_castSucc]
      have hcast :
          ∑ i : Fin n,
            scissorClass ⟨Z i.castSucc.succ \ Z i.castSucc.castSucc,
              (hZ i.castSucc.succ).isLocallyClosed.inter (hZ i.castSucc.castSucc).isOpen_compl.isLocallyClosed⟩ =
          ∑ i : Fin n,
            scissorClass ⟨Z i.succ.castSucc \ Z i.castSucc.castSucc,
              (hZ i.succ.castSucc).isLocallyClosed.inter (hZ i.castSucc.castSucc).isOpen_compl.isLocallyClosed⟩ :=
        Finset.sum_congr rfl (fun i _ => scissorClass_congr (by rw [Fin.succ_castSucc]))
      rw [hcast, ← ih]
      exact hstep.trans (add_comm _ _)

private theorem natCard_scissorAdditive (X : Type u) [TopologicalSpace X] [Finite X] :
    IsScissorAdditive (fun A : LocallyClosed X => (Nat.card A.1 : ℤ)) := by
  intro A C _
  classical
  let e : A.1 ≃ (↑(A.1 \ C) ⊕ ↑(A.1 ∩ C)) :=
    { toFun := fun x =>
        if hx : x.1 ∈ C then Sum.inr ⟨x.1, x.2, hx⟩ else Sum.inl ⟨x.1, x.2, hx⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1, x.2.1⟩
        | Sum.inr x => ⟨x.1, x.2.1⟩
      left_inv := fun x => by by_cases hx : x.1 ∈ C <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2.2]
        | inr x => simp [x.2.2] }
  have hcard : Nat.card A.1 = Nat.card ↑(A.1 \ C) + Nat.card ↑(A.1 ∩ C) := by
    rw [Nat.card_congr e, Nat.card_sum]
  dsimp only
  exact_mod_cast hcard

private theorem prod_locallyClosed_and_card
    (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [Finite X] [Finite Y]
    (A : LocallyClosed X) (B : LocallyClosed Y) :
    IsLocallyClosed (A.1 ×ˢ B.1) ∧
      (Nat.card ↑(A.1 ×ˢ B.1) : ℤ) = (Nat.card A.1 : ℤ) * (Nat.card B.1 : ℤ) := by
  constructor
  · rcases A.2 with ⟨U₁, F₁, hU₁, hF₁, hA⟩
    rcases B.2 with ⟨U₂, F₂, hU₂, hF₂, hB⟩
    refine ⟨U₁ ×ˢ U₂, F₁ ×ˢ F₂, hU₁.prod hU₂, hF₁.prod hF₂, ?_⟩
    rw [hA, hB]
    exact Set.prod_inter_prod.symm
  · have hcard : Nat.card ↑(A.1 ×ˢ B.1) = Nat.card A.1 * Nat.card B.1 := by
      rw [Nat.card_congr (Equiv.Set.prod A.1 B.1), Nat.card_prod]
    exact_mod_cast hcard

private theorem telescoping_fin_sum :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℤ),
      ∑ i : Fin n, (f i.castSucc - f i.succ) =
        f ⟨0, Nat.zero_lt_succ n⟩ - f ⟨n, Nat.lt_succ_self n⟩
  | 0, f => by simp
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have hcast :
          ∑ i : Fin n, (f i.castSucc.castSucc - f i.castSucc.succ) =
          ∑ i : Fin n, (f i.castSucc.castSucc - f i.succ.castSucc) :=
        Finset.sum_congr rfl (fun i _ => by rw [Fin.succ_castSucc])
      rw [hcast, telescoping_fin_sum n (fun i => f i.castSucc)]
      exact sub_add_sub_cancel _ _ _

private theorem localization_eulerChar
    (K : Type u) [Field K] (n : ℕ)
    (U X Z : Fin n → Type u)
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, FiniteDimensional K (X i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)] [∀ i, FiniteDimensional K (Z i)]
    (α : ∀ i, U i →ₗ[K] X i)
    (β : ∀ i, X i →ₗ[K] Z i)
    (δ : ∀ (i : Fin n) (h : i.1 + 1 < n), Z i →ₗ[K] U ⟨i.1 + 1, h⟩)
    (hα0 : ∀ h0 : 0 < n, Function.Injective (α ⟨0, h0⟩))
    (hβn : ∀ hn : 0 < n, Function.Surjective (β ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (hαβ : ∀ i : Fin n, Function.Exact (α i) (β i))
    (hβδ : ∀ (i : Fin n) (h : i.1 + 1 < n), Function.Exact (β i) (δ i h))
    (hδα : ∀ (i : Fin n) (h : i.1 + 1 < n), Function.Exact (δ i h) (α ⟨i.1 + 1, h⟩)) :
    eulerChar K X = eulerChar K U + eulerChar K Z := by
  let r : Fin (n + 1) → ℤ := fun j =>
    if h1 : 0 < j.1 then
      if h2 : j.1 < n then
        (Module.finrank K (LinearMap.range (δ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) h2⟩
          (by rw [Nat.sub_add_cancel h1]; exact h2))) : ℤ)
      else 0
    else 0
  have hr0 : r ⟨0, Nat.zero_lt_succ n⟩ = 0 := by simp [r]
  have hrn : r ⟨n, Nat.lt_succ_self n⟩ = 0 := by
    dsimp only [r]
    split_ifs with h1 h2
    · exact absurd h2 (Nat.lt_irrefl n)
    · rfl
    · rfl
  have hterm : ∀ i : Fin n,
      (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (X i) : ℤ) -
      (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (U i) : ℤ) -
      (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (Z i) : ℤ) =
      (-1 : ℤ) ^ (i.1 + 1) * r i.castSucc - (-1 : ℤ) ^ (i.1 + 2) * r i.succ := by
    intro i
    have hU : (Module.finrank K (U i) : ℤ) =
        (Module.finrank K (LinearMap.range (α i)) : ℤ) + r i.castSucc := by
      have hrnU := LinearMap.finrank_range_add_finrank_ker (α i)
      have hkerU : (Module.finrank K (LinearMap.ker (α i)) : ℤ) = r i.castSucc := by
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
          have hkbot : LinearMap.ker (α ⟨0, hiv⟩) = ⊥ := LinearMap.ker_eq_bot.mpr (hα0 hiv)
          have hzr : r (Fin.castSucc ⟨0, hiv⟩) = 0 := by
            dsimp only [r]; simp
          rw [hkbot, finrank_bot, Nat.cast_zero, hzr]
        | succ m =>
          have hm : m < n := Nat.lt_trans (Nat.lt_succ_self m) hiv
          have hex : LinearMap.ker (α ⟨m + 1, hiv⟩) = LinearMap.range (δ ⟨m, hm⟩ hiv) :=
            LinearMap.exact_iff.mp (hδα ⟨m, hm⟩ hiv)
          rw [hex]
          dsimp only [r]
          have h1 : 0 < (Fin.castSucc ⟨m + 1, hiv⟩).1 := Nat.succ_pos m
          have h2 : (Fin.castSucc ⟨m + 1, hiv⟩).1 < n := hiv
          simp only [h1, h2, ↓reduceDIte]
          rfl
      have hrnU' : (Module.finrank K (LinearMap.range (α i)) : ℤ) +
          (Module.finrank K (LinearMap.ker (α i)) : ℤ) = (Module.finrank K (U i) : ℤ) := by
        exact_mod_cast hrnU
      rw [← hkerU, ← hrnU']
    have hX : (Module.finrank K (X i) : ℤ) =
        (Module.finrank K (LinearMap.range (β i)) : ℤ) +
        (Module.finrank K (LinearMap.range (α i)) : ℤ) := by
      have hrnX := LinearMap.finrank_range_add_finrank_ker (β i)
      have hex : LinearMap.ker (β i) = LinearMap.range (α i) :=
        LinearMap.exact_iff.mp (hαβ i)
      rw [hex] at hrnX
      exact_mod_cast hrnX.symm
    have hZ : (Module.finrank K (Z i) : ℤ) =
        (Module.finrank K (LinearMap.range (β i)) : ℤ) + r i.succ := by
      by_cases hlt : i.1 + 1 < n
      · have hrnZ := LinearMap.finrank_range_add_finrank_ker (δ i hlt)
        have hex : LinearMap.ker (δ i hlt) = LinearMap.range (β i) :=
          LinearMap.exact_iff.mp (hβδ i hlt)
        rw [hex] at hrnZ
        have hrsucc : r i.succ = (Module.finrank K (LinearMap.range (δ i hlt)) : ℤ) := by
          dsimp only [r]
          have h1 : 0 < i.succ.1 := Nat.succ_pos i.1
          have h2 : i.succ.1 < n := hlt
          simp only [h1, h2, ↓reduceDIte]
          congr 2
        rw [hrsucc]
        have hrnZ' : (Module.finrank K (LinearMap.range (δ i hlt)) : ℤ) +
            (Module.finrank K (LinearMap.range (β i)) : ℤ) = (Module.finrank K (Z i) : ℤ) := by
          exact_mod_cast hrnZ
        rw [add_comm, hrnZ']
      · have hi_last : i.1 = n - 1 := by
          have := i.2
          exact Nat.eq_sub_of_add_eq (Nat.le_antisymm this (Nat.le_of_not_lt hlt))
        have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
        have hieq : i = ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := Fin.ext hi_last
        have hsurj : Function.Surjective (β i) := by
          rw [hieq]; exact hβn hn0
        have hrtop : LinearMap.range (β i) = ⊤ := LinearMap.range_eq_top.mpr hsurj
        have hrsucc : r i.succ = 0 := by
          dsimp only [r]
          have h1 : 0 < i.succ.1 := Nat.succ_pos i.1
          have h2 : ¬ i.succ.1 < n := hlt
          simp only [h1, h2, ↓reduceDIte]
        rw [hrtop, finrank_top, hrsucc, add_zero]
    have hdiff : (Module.finrank K (X i) : ℤ) - (Module.finrank K (U i) : ℤ) -
        (Module.finrank K (Z i) : ℤ) = -r i.castSucc - r i.succ := by
      rw [hX, hU, hZ]
      have h1 : ∀ a b c d : ℤ, (a + b) - (b + c) - (a + d) = -c - d := by
        intro a b c d
        calc (a + b) - (b + c) - (a + d)
            = (a - c) - (a + d) := by rw [add_comm a b, add_sub_add_left_eq_sub]
          _ = -c - d := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
                add_comm a (-c), add_assoc (-c) a, ← add_assoc a (-a),
                add_neg_cancel, zero_add]
      exact h1 _ _ _ _
    have hs1 : (-1 : ℤ) ^ (i.1 + 1) = -((-1 : ℤ) ^ i.1) := by
      rw [pow_succ, mul_neg_one]
    have hs2 : (-1 : ℤ) ^ (i.1 + 2) = (-1 : ℤ) ^ i.1 := by
      rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
    calc
      (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (X i) : ℤ) -
        (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (U i) : ℤ) -
        (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (Z i) : ℤ)
          = (-1 : ℤ) ^ (i : ℕ) * ((Module.finrank K (X i) : ℤ) -
              (Module.finrank K (U i) : ℤ) - (Module.finrank K (Z i) : ℤ)) := by
            rw [mul_sub, mul_sub]
      _ = (-1 : ℤ) ^ (i : ℕ) * (-r i.castSucc - r i.succ) := by rw [hdiff]
      _ = (-1 : ℤ) ^ (i.1 + 1) * r i.castSucc - (-1 : ℤ) ^ (i.1 + 2) * r i.succ := by
            rw [hs1, hs2, mul_sub, mul_neg, neg_mul]
  have hsum : eulerChar K X - eulerChar K U - eulerChar K Z = 0 := by
    dsimp only [eulerChar]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hrew :
        (∑ i : Fin n,
          ((-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (X i) : ℤ) -
           (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (U i) : ℤ) -
           (-1 : ℤ) ^ (i : ℕ) * (Module.finrank K (Z i) : ℤ))) =
        ∑ i : Fin n,
          ((-1 : ℤ) ^ (i.1 + 1) * r i.castSucc - (-1 : ℤ) ^ (i.1 + 2) * r i.succ) :=
      Finset.sum_congr rfl (fun i _ => hterm i)
    rw [hrew]
    let f : Fin (n + 1) → ℤ := fun j => (-1 : ℤ) ^ (j.1 + 1) * r j
    have ht := telescoping_fin_sum n f
    change ∑ i : Fin n, (f i.castSucc - f i.succ) = 0
    rw [ht]
    dsimp only [f]
    rw [hr0, hrn, mul_zero, mul_zero, sub_self]
  rw [sub_sub, sub_eq_zero] at hsum
  exact hsum

end OMA.P_mo_360691

theorem OMA.solution : type_of% @OMA.S_mo_360691.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X _ M _ μ
    exact OMA.P_mo_360691.universal_property X M μ
  · intro X _
    exact ⟨OMA.P_mo_360691.scissorClass_empty X,
      OMA.P_mo_360691.scissorClass_mayer_vietoris,
      OMA.P_mo_360691.scissorClass_stratification⟩
  · intro X _ _
    exact (OMA.P_mo_360691.universal_property X ℤ _).mp
      (OMA.P_mo_360691.natCard_scissorAdditive X)
  · intro X Y _ _ _ _ A B
    exact OMA.P_mo_360691.prod_locallyClosed_and_card X Y A B
  · intro K _ n U X Z _ _ _ _ _ _ _ _ _ α β δ hα0 hβn hαβ hβδ hδα
    exact OMA.P_mo_360691.localization_eulerChar K n U X Z α β δ hα0 hβn hαβ hβδ hδα
