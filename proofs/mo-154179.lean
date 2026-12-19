import OMAStatements.S_mo_154179

open MvPolynomial Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_154179.main := by
  intro k A _ _ _ n x hx hj V graph ideal
  have eval_old (a : V) (p : MvPolynomial (Fin (n+1)) k) :
      aeval (graph a) (rename some p) = aeval x p := by
    rw [aeval_rename]
    rfl
  have inj : Function.Injective ideal := by
    intro a b h
    obtain ⟨p, hp⟩ := hx (a : A)
    have hm : X none - rename some p ∈ ideal a := by
      rw [show ideal a = RingHom.ker (aeval (R := k) (graph a)) from rfl,
        RingHom.mem_ker, map_sub, aeval_X, eval_old, hp]
      exact sub_self _
    rw [h] at hm
    change aeval (graph b) (X none - rename some p) = 0 at hm
    rw [map_sub, aeval_X, eval_old, hp] at hm
    exact Subtype.ext (sub_eq_zero.mp hm).symm
  refine ⟨?_, inj, ?_⟩
  · intro a
    constructor
    · intro y
      obtain ⟨p,hp⟩ := hx y
      exact ⟨rename some p, (eval_old a p).trans hp⟩
    · intro d
      have he : Submodule.span k (Set.range (graph a)) = V := by
        apply le_antisymm
        · apply Submodule.span_le.mpr
          rintro _ ⟨i,rfl⟩
          cases i with
          | none => exact a.property
          | some j => exact Submodule.subset_span (Set.mem_range_self (f := x) j)
        · apply Submodule.span_mono
          rintro _ ⟨j,rfl⟩
          exact ⟨some j,rfl⟩
      rw [he]
      exact ⟨rfl, rfl⟩
  · intro _ S hs
    obtain ⟨j,hj'⟩ := hj
    let line : k → V := fun t =>
      ⟨t • x j,V.smul_mem t (Submodule.subset_span (Set.mem_range_self j))⟩
    let φ : k → S := fun t => ⟨ideal (line t),hs (Set.mem_range_self _)⟩
    apply le_antisymm
    · let R := MvPolynomial (Option (Fin (n+1))) k
      have hg : Function.Surjective (fun s : Finset R => Ideal.span (s : Set R)) := by
        intro I
        exact I.fg_of_isNoetherianRing
      calc
        #S ≤ #(Ideal R) := Cardinal.mk_set_le S
        _ ≤ #(Finset R) := Cardinal.mk_le_of_surjective hg
        _ = #R := Cardinal.mk_finset_of_infinite R
        _ ≤ #k := by
          unfold R
          rw [MvPolynomial.cardinalMk_eq_max]
          exact sup_le (sup_le le_rfl (Cardinal.mk_lt_aleph0.le.trans
            (Cardinal.aleph0_le_mk k))) (Cardinal.aleph0_le_mk k)
    · apply Cardinal.mk_le_of_injective (f := φ)
      intro s t h
      have he : line s = line t := inj (congrArg Subtype.val h)
      exact smul_left_injective k hj' (congrArg Subtype.val he)
