import OMAStatements.S_mo_218070
import Mathlib

/-!
# Proof of `OMA.S_mo_218070.main`

We prove both bounds for a family `p : Fin m → Fin (s * k) → Fin k` of `s`-equipartitions with
pairwise block intersections of size at most `ell`:
1. Since `_distinct` guarantees that the partitions have distinct fiber sets, `p` is injective,
   whence `m ≤ k ^ (s * k)` by `Fintype.card_le_of_injective`.
2. Since `ell + 1 ≥ 1`, any `(ell + 1)`-subset of `Fin (s * k)` can lie in at most one block
   `{x | p i x = a}` across all `(i, a) : Fin m × Fin k` (distinct blocks of the same partition
   are disjoint, while blocks of distinct partitions intersect in at most `ell` elements). Summing
   `(s).choose (ell + 1)` over all `m * k` blocks yields `m * k * s.choose (ell + 1) ≤ (s * k).choose (ell + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell _ _ p hdistinct hblocks hintersection
  constructor
  · have hinj : Function.Injective p := by
      intro i j hpij
      by_contra hij
      exact hdistinct i j hij (by rw [hpij])
    have hcard := Fintype.card_le_of_injective p hinj
    simpa [Fintype.card_fin, Fintype.card_fun] using hcard
  · let B : Fin m × Fin k → Finset (Fin (s * k)) :=
      fun ia => Finset.univ.filter (fun x => p ia.1 x = ia.2)
    let F : Fin m × Fin k → Finset (Finset (Fin (s * k))) :=
      fun ia => (B ia).powersetCard (ell + 1)
    let U : Finset (Finset (Fin (s * k))) :=
      (Finset.univ : Finset (Fin (s * k))).powersetCard (ell + 1)
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin m × Fin k)) F := by
      intro ia _ jb _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1 hS2
      have hsub : S ⊆ B ia ∩ B jb := Finset.subset_inter hS1.1 hS2.1
      have hle : ell + 1 ≤ (B ia ∩ B jb).card := by
        rw [← hS1.2]
        exact Finset.card_le_card hsub
      by_cases h1 : ia.1 = jb.1
      · have h2 : ia.2 ≠ jb.2 := by
          intro h2
          exact hne (Prod.ext h1 h2)
        have hempty : B ia ∩ B jb = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
          exact h2 (hx.1.2.symm.trans (by rw [h1]; exact hx.2.2))
        rw [hempty, Finset.card_empty] at hle
        omega
      · have hinter : B ia ∩ B jb =
            Finset.univ.filter (fun x => p ia.1 x = ia.2 ∧ p jb.1 x = jb.2) := by
          ext x
          simp [B]
        rw [hinter] at hle
        have hcap := hintersection ia.1 jb.1 h1 ia.2 jb.2
        omega
    let D : Finset (Finset (Fin (s * k))) :=
      (Finset.univ : Finset (Fin m × Fin k)).biUnion F
    have hDU : D ⊆ U := by
      intro S hS
      rw [Finset.mem_biUnion] at hS
      rcases hS with ⟨ia, _, hSia⟩
      rw [Finset.mem_powersetCard] at hSia ⊢
      exact ⟨Finset.subset_univ S, hSia.2⟩
    have hcardD : D.card = m * k * s.choose (ell + 1) := by
      rw [Finset.card_biUnion (fun ia _ jb _ hne => hdisj (Set.mem_univ ia) (Set.mem_univ jb) hne)]
      have hFcard : ∀ ia : Fin m × Fin k, (F ia).card = s.choose (ell + 1) := by
        intro ia
        rw [Finset.card_powersetCard, hblocks ia.1 ia.2]
      simp_rw [hFcard]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
    have hcardU : U.card = (s * k).choose (ell + 1) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hcardD, ← hcardU]
    exact Finset.card_le_card hDU
