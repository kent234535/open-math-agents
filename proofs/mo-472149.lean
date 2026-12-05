import OMAStatements.S_mo_472149
import Mathlib

/-!
# Proof for MathOverflow 472149: One permuted perfect matching has no cycles

Proves `OMA.S_mo_472149.main`: if every vertex of a simple graph `M` on `Fin n` has a
unique neighbor, then for every permutation `π`, the permuted graph `G = M.map π.toEmbedding`
also has a unique neighbor at every vertex and is therefore acyclic (`G.IsAcyclic`).
-/

private lemma end_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) : b ∈ w.support := by
  induction w with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  set G := M.map π.toEmbedding
  have hG : ∀ v : Fin n, ∃! w, G.Adj v w := by
    intro v
    rcases hM (π.symm v) with ⟨w, hw, huniq⟩
    refine ⟨π w, ?_, ?_⟩
    · simp only [G, SimpleGraph.map_adj]
      exact ⟨π.symm v, w, hw, by simp, rfl⟩
    · intro u hu
      simp only [G, SimpleGraph.map_adj] at hu
      rcases hu with ⟨a, b, hab, ha, hb⟩
      have ha' : a = π.symm v := by simpa using congrArg π.symm ha
      subst ha'
      have hb' : b = w := huniq b hab
      subst hb'
      simpa using hb.symm
  intro v c hc
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hedges : c.edges.Nodup := hc.edges_nodup
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons hadj p =>
    rename_i u
    cases p with
    | nil => exact G.ne_of_adj hadj rfl
    | cons h₂ p₂ =>
      rename_i x
      cases p₂ with
      | nil =>
        have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_singleton, hswap, not_true_eq_false, false_and] at hedges
      | cons h₃ p₃ =>
        let prev : G.Walk v u :=
          (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ p₃)).reverse
        cases hprev : prev with
        | nil =>
          exfalso
          have hlen := congrArg SimpleGraph.Walk.length hprev
          simp [prev] at hlen
        | cons hvw q =>
          rename_i w
          cases q with
          | nil =>
            exfalso
            have hlen := congrArg SimpleGraph.Walk.length hprev
            simp [prev] at hlen
          | cons hwx q' =>
            have hrev : SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ p₃) =
                (SimpleGraph.Walk.cons hvw (SimpleGraph.Walk.cons hwx q')).reverse := by
              rw [← hprev]
              simp [prev]
            have hsup : (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ p₃)).support =
                q'.support.reverse ++ [w, v] := by
              rw [hrev, SimpleGraph.Walk.support_reverse]
              simp [List.reverse_cons]
            have htail : (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons h₂
                (SimpleGraph.Walk.cons h₃ p₃))).support.tail =
                q'.support.reverse ++ [w, v] := by
              simpa using hsup
            rw [htail, List.nodup_append] at hnodup
            have hu_mem : u ∈ q'.support.reverse := List.mem_reverse.mpr (end_mem_support q')
            have hu_ne_w : u ≠ w := fun huw => hnodup.2.2 u hu_mem w (by simp) huw
            rcases hG v with ⟨z, _, hz_uniq⟩
            have hu_eq_w : u = w := (hz_uniq u hadj).trans (hz_uniq w hvw).symm
            exact hu_ne_w hu_eq_w
