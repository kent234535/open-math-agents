import OMAStatements.S_mo_315352
import Mathlib

/-!
# Proof for `mo-315352`

Proves `OMA.S_mo_315352.main` by structural induction on `xs : List ℤ`:
1. Every pair `(s, ys) ∈ bySum xs` satisfies `s = ys.sum`.
2. `(bySum xs).map Prod.snd` is a permutation of `xs.sublists`, so filtering nonempty lists yields
   `(selections xs).Perm (xs.sublists.filter (· ≠ []))`.
3. `bySum xs` is pairwise ordered by `Prod.fst` (via `List.pairwise_merge`), which implies
   `(selections xs).Pairwise (fun a b => a.sum ≤ b.sum)`.
-/

namespace OMA.P_mo_315352

private lemma merge_perm_append {α : Type*} (le : α → α → Bool) :
    ∀ l₁ l₂ : List α, (l₁.merge l₂ le).Perm (l₁ ++ l₂)
  | [], l₂ => by simp
  | l₁, [] => by simp
  | a :: l₁, b :: l₂ => by
      simp only [List.merge]
      split
      · exact (merge_perm_append le l₁ (b :: l₂)).cons a
      · exact ((merge_perm_append le (a :: l₁) l₂).cons b).trans List.perm_middle.symm

private lemma flatMap_pair_perm {α : Type*} (f : α → α) :
    ∀ L : List α, (L.flatMap fun x => [x, f x]).Perm (L ++ L.map f)
  | [] => by simp
  | x :: L => by
      simp only [List.flatMap_cons, List.map_cons, List.cons_append]
      exact (((flatMap_pair_perm f L).cons (f x)).cons x).trans (List.Perm.cons x List.perm_middle.symm)

private lemma merge_pairwise {α : Type*} (le : α → α → Bool)
    (htot : ∀ x y, le x y = true ∨ le y x = true)
    (htrans : ∀ {x y z}, le x y = true → le y z = true → le x z = true) :
    ∀ (l₁ l₂ : List α),
      l₁.Pairwise (fun x y => le x y = true) →
      l₂.Pairwise (fun x y => le x y = true) →
      (l₁.merge l₂ le).Pairwise (fun x y => le x y = true)
  | [], l₂, _, h2 => by simpa [List.merge] using h2
  | l₁, [], h1, _ => by simpa [List.merge] using h1
  | a :: l₁, b :: l₂, h1, h2 => by
      rcases List.pairwise_cons.mp h1 with ⟨ha, h1'⟩
      rcases List.pairwise_cons.mp h2 with ⟨hb, h2'⟩
      simp only [List.merge]
      split
      · rename_i hab
        refine List.pairwise_cons.mpr ⟨?_, merge_pairwise le htot htrans l₁ (b :: l₂) h1' h2⟩
        intro z hz
        have hz' := (merge_perm_append le l₁ (b :: l₂)).mem_iff.mp hz
        rcases List.mem_append.mp hz' with hz1 | hz2
        · exact ha z hz1
        · rcases List.mem_cons.mp hz2 with rfl | hz2'
          · exact hab
          · exact htrans hab (hb z hz2')
      · rename_i hba
        have hba' : le b a = true := (htot a b).resolve_left hba
        refine List.pairwise_cons.mpr ⟨?_, merge_pairwise le htot htrans (a :: l₁) l₂ h1 h2'⟩
        intro z hz
        have hz' := (merge_perm_append le (a :: l₁) l₂).mem_iff.mp hz
        rcases List.mem_append.mp hz' with hz1 | hz2
        · rcases List.mem_cons.mp hz1 with rfl | hz1'
          · exact hba'
          · exact htrans hba' (ha z hz1')
        · exact hb z hz2

private lemma bySum_fst_eq_sum : ∀ (xs : List ℤ) (p : ℤ × List ℤ),
    p ∈ OMA.S_mo_315352.bySum xs → p.1 = p.2.sum
  | [], p, hp => by
      simp only [OMA.S_mo_315352.bySum, List.mem_singleton] at hp
      subst hp; rfl
  | a :: xs, p, hp => by
      simp only [OMA.S_mo_315352.bySum] at hp
      have hp' := (merge_perm_append _ _ _).mem_iff.mp hp
      rcases List.mem_append.mp hp' with h1 | h2
      · exact bySum_fst_eq_sum xs p h1
      · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩
        simp [bySum_fst_eq_sum xs q hq]

private lemma bySum_perm_sublists : ∀ xs : List ℤ,
    ((OMA.S_mo_315352.bySum xs).map Prod.snd).Perm xs.sublists
  | [] => by simp [OMA.S_mo_315352.bySum]
  | a :: xs => by
      simp only [OMA.S_mo_315352.bySum]
      have hmerge := (merge_perm_append
        (fun u v : ℤ × List ℤ => decide (u.1 ≤ v.1))
        (OMA.S_mo_315352.bySum xs)
        ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2))).map Prod.snd
      have hmap :
          (((OMA.S_mo_315352.bySum xs) ++
            ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2))).map Prod.snd) =
          (OMA.S_mo_315352.bySum xs).map Prod.snd ++
            ((OMA.S_mo_315352.bySum xs).map Prod.snd).map (a :: ·) := by
        simp [List.map_append, List.map_map, Function.comp_def]
      rw [hmap] at hmerge
      have ih := bySum_perm_sublists xs
      have hsub :
          ((OMA.S_mo_315352.bySum xs).map Prod.snd ++
            ((OMA.S_mo_315352.bySum xs).map Prod.snd).map (a :: ·)).Perm
          (xs.sublists ++ xs.sublists.map (a :: ·)) :=
        ih.append (ih.map (a :: ·))
      have hsub_cons : (a :: xs).sublists.Perm (xs.sublists ++ xs.sublists.map (a :: ·)) := by
        rw [List.sublists_cons]
        exact flatMap_pair_perm (a :: ·) xs.sublists
      exact (hmerge.trans hsub).trans hsub_cons.symm

private lemma bySum_pairwise : ∀ xs : List ℤ,
    (OMA.S_mo_315352.bySum xs).Pairwise (fun u v => u.1 ≤ v.1)
  | [] => by simp [OMA.S_mo_315352.bySum]
  | a :: xs => by
      simp only [OMA.S_mo_315352.bySum]
      have h1 : (OMA.S_mo_315352.bySum xs).Pairwise (fun u v => u.1 ≤ v.1) :=
        bySum_pairwise xs
      have h2 :
          ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2)).Pairwise
            (fun u v => u.1 ≤ v.1) := by
        refine List.pairwise_map.mpr ?_
        exact h1.imp fun {u v} huv => Int.add_le_add_left huv a
      have hle : ∀ u v : ℤ × List ℤ,
          (fun x y : ℤ × List ℤ => decide (x.1 ≤ y.1)) u v = true → u.1 ≤ v.1 := by
        intro u v huv; exact of_decide_eq_true huv
      have h1' : (OMA.S_mo_315352.bySum xs).Pairwise
          (fun x y : ℤ × List ℤ => decide (x.1 ≤ y.1) = true) :=
        h1.imp fun h => decide_eq_true h
      have h2' : ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2)).Pairwise
          (fun x y : ℤ × List ℤ => decide (x.1 ≤ y.1) = true) :=
        h2.imp fun h => decide_eq_true h
      have hm := merge_pairwise
        (fun x y : ℤ × List ℤ => decide (x.1 ≤ y.1))
        (fun x y => by simp only [decide_eq_true_eq]; exact le_total x.1 y.1)
        (fun {x y z} hxy hyz => by
          simp only [decide_eq_true_eq] at hxy hyz ⊢
          exact le_trans hxy hyz)
        (OMA.S_mo_315352.bySum xs)
        ((OMA.S_mo_315352.bySum xs).map fun p => (a + p.1, a :: p.2))
        h1' h2'
      exact hm.imp fun {u v} huv => of_decide_eq_true huv

end OMA.P_mo_315352

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro xs
  refine ⟨?_, ?_⟩
  · simpa [OMA.S_mo_315352.selections] using
      (OMA.P_mo_315352.bySum_perm_sublists xs).filter (fun l => decide (l ≠ []))
  · have hsum_pw : (OMA.S_mo_315352.bySum xs).Pairwise (fun u v => u.2.sum ≤ v.2.sum) := by
      refine (OMA.P_mo_315352.bySum_pairwise xs).imp_of_mem fun {u v} hu hv huv => ?_
      rw [← OMA.P_mo_315352.bySum_fst_eq_sum xs u hu,
        ← OMA.P_mo_315352.bySum_fst_eq_sum xs v hv]
      exact huv
    have hmap_pw :
        ((OMA.S_mo_315352.bySum xs).map Prod.snd).Pairwise (fun a b => a.sum ≤ b.sum) :=
      List.pairwise_map.mpr hsum_pw
    exact hmap_pw.filter _
