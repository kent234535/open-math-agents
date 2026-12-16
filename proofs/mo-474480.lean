import OMAStatements.S_mo_474480

open Set OMA.S_mo_474480

private theorem categorical_image {G X : Type} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {U : Set X}
    (hU : IsEquivariantCategorical G U) :
    IsCategorical (Quotient.mk (MulAction.orbitRel G X) '' U) := by
  classical
  let q := Quotient.mk (MulAction.orbitRel G X)
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  obtain ⟨ho, hi, x₀, H, hc, he, h0, h1⟩ := hU
  let V := q '' U
  have hm : ∀ x ∈ U, q x ∈ V := fun x hx => ⟨x, hx, rfl⟩
  let p : U → V := Subtype.map q hm
  have hp : IsOpenQuotientMap p := by
    refine ⟨?_, hq.continuous.subtype_map hm, hq.isOpenMap.subtype_map ho hm⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  choose s hs using hp.surjective
  let K : unitInterval × V → MulAction.orbitRel.Quotient G X :=
    fun z => q (H (z.1, s z.2))
  have lift (t : unitInterval) (u : U) : K (t, p u) = q (H (t, u)) := by
    have eq : q (s (p u)).val = q u.val := congrArg Subtype.val (hs (p u))
    obtain ⟨g, hg⟩ := Quotient.exact eq
    have hu := hi g u.val u.property
    have eu : s (p u) = ⟨g • u.val, hu⟩ := Subtype.ext hg.symm
    change q (H (t, s (p u))) = _
    rw [eu, he g t u hu]
    exact Quotient.sound ⟨g, rfl⟩
  refine ⟨hq.isOpenMap U ho, q x₀, K, ?_, ?_, ?_⟩
  · apply (IsOpenQuotientMap.id.prodMap hp).continuous_comp_iff.mp
    have eq : K ∘ Prod.map (id : unitInterval → unitInterval) p = q ∘ H := by
      funext z
      exact lift z.1 z.2
    rw [eq]
    exact hq.continuous.comp hc
  · intro v
    obtain ⟨u, rfl⟩ := hp.surjective v
    rw [lift, h0]
    rfl
  · intro v
    obtain ⟨u, rfl⟩ := hp.surjective v
    obtain ⟨g, hg⟩ := h1 u
    rw [lift, hg]
    exact Quotient.sound ⟨g, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_474480.main := by
  intro G _ X _ _ _
  let q := Quotient.mk (MulAction.orbitRel G X)
  unfold lsCategory equivariantLSCategory
  apply le_sInf
  rintro k ⟨n, U, rfl, hU, hcover⟩
  apply sInf_le
  refine ⟨n, fun i => q '' U i, rfl, fun i => categorical_image (hU i), ?_⟩
  rw [← image_iUnion, hcover, image_univ]
  exact Set.range_eq_univ.mpr Quotient.mk_surjective
