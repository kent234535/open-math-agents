import OMAStatements.S_mo_326218
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_326218 Submodule Module

private theorem oneFit (v x : Seq)
    (h : ∀ i j, ∃ b : ℂ, b * v i = x i ∧ b * v j = x j) :
    ∃ b : ℂ, ∀ i, b * v i = x i := by
  by_cases e : ∀ i, v i = 0
  · refine ⟨0, fun i => ?_⟩
    obtain ⟨b,hb,_⟩ := h i i
    rw [← hb,e,mul_zero,mul_zero]
  push Not at e
  obtain ⟨k,hk⟩ := e
  refine ⟨x k / v k, fun i => ?_⟩
  obtain ⟨b,hb,hi⟩ := h k i
  rwa [← hb,mul_div_cancel_right₀ _ hk]

theorem OMA.solution : type_of% @OMA.S_mo_326218.main := by
  classical
  constructor
  · intro u v x
    constructor
    · rintro ⟨a,b,h⟩ i j k
      exact ⟨a,b,h i,h j,h k⟩
    intro h
    by_cases e : ∀ i, u i = 0
    · obtain ⟨b,hb⟩ := oneFit v x (by
        intro i j
        obtain ⟨a,b,hi,hj,_⟩ := h i j j
        exact ⟨b,by simpa [e] using hi,by simpa [e] using hj⟩)
      exact ⟨0,b,fun i => by simpa using hb i⟩
    push Not at e
    obtain ⟨i,hi⟩ := e
    let d : Seq → Seq := fun z n => u i * z n - u n * z i
    obtain ⟨b,hb⟩ := oneFit (d v) (d x) (by
      intro j k
      obtain ⟨a,b,ei,ej,ek⟩ := h i j k
      refine ⟨b,?_,?_⟩
      · dsimp [d]
        linear_combination u i * ej - u j * ei
      · dsimp [d]
        linear_combination u i * ek - u k * ei)
    refine ⟨(x i - b * v i) / u i,b,fun j => ?_⟩
    specialize hb j
    dsimp [d] at hb
    field_simp
    linear_combination hb
  intro E inst P
  let : LocallyCompactSpace E := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ E
  let S := fun r : ℕ × ℕ => span ℂ ({P r.1, P r.2} : Set E)
  have mem (r : ℕ × ℕ) (x : E) : x ∈ S r ↔ fits (P r.1) (P r.2) x := by
    unfold S
    rw [mem_span_pair]
    constructor
    · rintro ⟨a,b,rfl⟩
      exact ⟨a,b,fun _ => rfl⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,Subtype.ext (funext h)⟩
  have closed (r : ℕ × ℕ) : IsClosed (S r : Set E) := (S r).closed_of_finiteDimensional
  constructor
  · constructor
    · intro cover
      have all : (⋃ r, (S r : Set E)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro x
        obtain ⟨i,j,h⟩ := cover x
        exact Set.mem_iUnion.mpr ⟨(i,j),(mem (i,j) x).mpr h⟩
      obtain ⟨r,hr⟩ := nonempty_interior_of_iUnion_of_closed closed all
      refine ⟨r.1,r.2,fun x => (mem r x).mp ?_⟩
      rw [(S r).eq_top_of_nonempty_interior' hr]
      exact mem_top
    · rintro ⟨i,j,h⟩ x
      exact ⟨i,j,h x⟩
  intro dim
  have dense (r : ℕ × ℕ) : Dense (S r : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    have top := (S r).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h)
    have bound : finrank ℂ (S r) ≤ 2 := by
      refine (finrank_span_le_card ({P r.1,P r.2} : Set E)).trans ?_
      simp only [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    rw [top,finrank_top] at bound
    exact dim.not_ge bound
  apply (dense_iInter_of_isOpen (fun r => (closed r).isOpen_compl) dense).mono
  intro x hx i j fit
  exact (Set.mem_iInter.mp hx (i,j)) ((mem (i,j) x).mpr fit)
