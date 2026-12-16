import OMAStatements.S_mo_368579

open Cardinal OMA.S_mo_368579

private theorem family_bound (α : Type) (μ : Cardinal.{0}) (hμ : μ < #α)
    (A : Set (Set α)) (hsize : ∀ X ∈ A, #X = #α)
    (hsmall : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) :
    #A ≤ (#α) ^ μ := by
  classical
  -- Record an injectively indexed sequence of μ points from each member.
  have room (X : A) : Nonempty (μ.out ↪ X.val) := by
    rw [← Cardinal.le_def, mk_out, hsize X.val X.property]
    exact hμ.le
  let e (X : A) := Classical.choice (room X)
  let code (X : A) (j : μ.out) : α := (e X j).val
  have inj : Function.Injective code := by
    intro X Y h
    by_contra hne
    have small := hsmall X.val X.property Y.val Y.property (fun eq => hne (Subtype.ext eq))
    let common (j : μ.out) : (X.val ∩ Y.val : Set α) :=
      ⟨code X j, (e X j).property, by rw [congrFun h j]; exact (e Y j).property⟩
    have hinj : Function.Injective common := by
      intro i j hij
      exact (e X).injective (Subtype.ext (congrArg (fun z : (X.val ∩ Y.val : Set α) => z.val) hij))
    have lower := mk_le_of_injective hinj
    rw [mk_out] at lower
    exact small.not_ge lower
  rw [← mk_out μ, power_def]
  exact mk_le_of_injective inj

theorem OMA.solution : type_of% @OMA.S_mo_368579.main := by
  have obstruction (α : Type) (h : ∀ μ < #α, (#α) ^ μ ≤ #α) :
      ¬ IsIntersectionallyStrange α := by
    rintro ⟨_, μ, hμ, A, hsize, hlarge, hsmall⟩
    exact hlarge.not_ge ((family_bound α μ hμ A hsize hsmall).trans (h μ hμ))
  refine ⟨fun α μ _ hμ => family_bound α μ hμ, obstruction, obstruction ℕ ?_⟩
  rw [mk_nat]
  exact fun _ h => power_le_aleph0 le_rfl h
