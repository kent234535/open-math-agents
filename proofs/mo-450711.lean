import OMAStatements.S_mo_450711

open OMA.S_mo_450711 Module

theorem OMA.solution : type_of% @OMA.S_mo_450711.main := by
  intro U K H _ _ _ _ _ _ _ _ _ B C D g r₁ r₂ k d₁ d₂ hk hχ
  subst k
  constructor
  · let N := LinearMap.ker (block B C D)
    let p : N →ₗ[ℂ] K := (LinearMap.snd ℂ U K).comp N.subtype
    have coord (z : N) : z.val.1 = - B z.val.2 ∧ C z.val.1 + D z.val.2 = 0 := by
      have eq : block B C D z.val = 0 := z.property
      exact ⟨eq_neg_of_add_eq_zero_left (congrArg Prod.fst eq), congrArg Prod.snd eq⟩
    have inj : Function.Injective p := by
      intro x y h
      change x.val.2 = y.val.2 at h
      apply Subtype.ext
      exact Prod.ext (by rw [(coord x).1, (coord y).1, h]) h
    constructor
    · intro h
      have dim : finrank ℂ N = finrank ℂ K :=
        le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) h
      have full : LinearMap.range p = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj inj).trans dim)
      apply LinearMap.ext
      intro y
      obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp full y
      change z.val.2 = y at hz
      have e := (coord z).2
      rw [(coord z).1, hz, map_neg] at e
      exact neg_add_eq_zero.mp e |>.symm
    · intro h
      apply LinearMap.finrank_le_finrank_of_surjective (f := p)
      intro y
      have e : (-B y, y) ∈ N := by
        change (-B y + B y, C (-B y) + D y) = ((0 : U), (0 : H))
        rw [h, LinearMap.comp_apply, map_neg, neg_add_cancel, neg_add_cancel]
      exact ⟨⟨_, e⟩, rfl⟩
  · rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, ← hχ, sub_sub_cancel]
