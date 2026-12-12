import OMAStatements.S_mo_507309

open OMA.S_mo_507309

namespace OMA.S_mo_507309

private theorem norm_lift {E : NormData} (x : E.LowerIdele)
    (hx : ∀ v, x.1 v ∈ (E.norm v).range)
    (hs : E.nonsplit.Finite) : x ∈ E.ideleNorm.range := by
  classical
  have hlift : ∀ v, ∃ y : E.Upper v,
      E.norm v y = x.1 v ∧ (v ∉ E.nonsplit → x.1 v ∈ E.lowerUnit v → y ∈ E.upperUnit v) := by
    intro v
    by_cases h : v ∉ E.nonsplit ∧ x.1 v ∈ E.lowerUnit v
    · have hsplit : v ∉ E.ramified ∧ E.residueDegree v = 1 := by
        simpa [NormData.nonsplit] using h.1
      obtain ⟨y, hy, he⟩ := E.unitNorm_split v hsplit.1 hsplit.2 (x.1 v) h.2
      exact ⟨y, he, fun _ _ => hy⟩
    · obtain ⟨y, hy⟩ := hx v
      exact ⟨y, hy, fun hv hu => (h ⟨hv, hu⟩).elim⟩
  choose y hy using hlift
  refine ⟨⟨y, (hs.union x.2).subset ?_⟩, ?_⟩
  · intro v hv
    by_contra h
    have hgood : v ∉ E.nonsplit ∧ x.1 v ∈ E.lowerUnit v := by simpa using h
    exact hv ((hy v).2 hgood.1 hgood.2)
  · exact Subtype.ext (funext fun v => (hy v).1)

private theorem classes_trivial_of_finite_nonsplit {E : NormData} (P : E.Principal)
    (ha : P.WeakApproximation) (ho : E.OpenNormCosets) (hs : E.nonsplit.Finite) :
    Subsingleton P.ClassCokernel := by
  classical
  have hcover : ∀ x : E.LowerIdele, x ∈ P.lower ⊔ E.ideleNorm.range := by
    intro x
    have he : ∀ v : E.Place, ({b : E.Lower v | x.1 v - b ∈ (E.norm v).range}).Nonempty := by
      intro v
      exact ⟨x.1 v, by simpa only [Set.mem_ofPred_eq, sub_self] using (E.norm v).range.zero_mem⟩
    obtain ⟨a, hclose⟩ := ha hs.toFinset _ (fun v _ => ho v (x.1 v)) fun v _ => he v
    have hn : x - a.1 ∈ E.ideleNorm.range := by
      apply norm_lift _ _ hs
      intro v
      by_cases hv : v ∈ E.nonsplit
      · exact hclose v (hs.mem_toFinset.mpr hv)
      · have hsplit : v ∉ E.ramified ∧ E.residueDegree v = 1 := by
          simpa [NormData.nonsplit] using hv
        exact E.localNorm_split v hsplit.1 hsplit.2 _
    exact AddSubgroup.mem_sup.mpr ⟨a.1, a.2, x - a.1, hn, by abel⟩
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ y : P.ClassCokernel, y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (P.lower ⊔ E.ideleNorm.range) y
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hcover x)
  exact (hzero a).trans (hzero b).symm

private theorem nonsplit_infinite (G : Type) [Group G] [Nontrivial G] (E : NormData)
    (M : G → E.Intermediate)
    (hcft : ∀ g : G, Nonempty ((M g).principal.ClassCokernel ≃ Subgroup.zpowers g)) :
    E.nonsplit.Infinite := by
  intro hf
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let F := M g
  have hfib : (F.below ⁻¹' E.nonsplit).Finite := by
    have hu : (⋃ v ∈ E.nonsplit, F.below ⁻¹' ({v} : Set E.Place)).Finite :=
      hf.biUnion (fun v _ => F.finite_fiber v)
    apply hu.subset
    intro w hw
    exact Set.mem_iUnion₂.mpr ⟨F.below w, hw, rfl⟩
  have hfin : F.extension.nonsplit.Finite :=
    hfib.subset (fun w hw => F.nonsplit_below w hw)
  have : Subsingleton F.principal.ClassCokernel :=
    classes_trivial_of_finite_nonsplit F.principal F.approximation F.open_norm hfin
  obtain ⟨e⟩ := hcft g
  have h : (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) = 1 :=
    e.symm.injective (Subsingleton.elim _ _)
  exact hg (congrArg Subtype.val h)

private noncomputable def divisorSingle {V : Type} (v : V) : Divisor V := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, (Set.finite_singleton v).subset ?_⟩
  intro w hw
  by_contra h
  exact hw (by simp [show w ≠ v from h])

private theorem divisor_cokernel_infinite (E : NormData) (h : E.nonsplit.Infinite) :
    Infinite E.DivisorCokernel := by
  classical
  let S := {v : E.Place | E.residueDegree v ≠ 1}
  have hS : S.Infinite := by
    intro hf
    apply h
    exact E.ramified_finite.union hf
  have : Infinite S := hS.to_subtype
  let q := QuotientAddGroup.mk' (divisorNorm E.residueDegree).range
  apply Infinite.of_injective (f := fun v : S => q (divisorSingle v.1))
  intro v w he
  change q (divisorSingle v.1) = q (divisorSingle w.1) at he
  by_contra hn
  have hne : v.1 ≠ w.1 := fun h' => hn (Subtype.ext h')
  have hz : divisorSingle v.1 - divisorSingle w.1 ∈ (divisorNorm E.residueDegree).range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (divisorSingle v.1 - divisorSingle w.1) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨d, hd⟩ := hz
  have hv := congrArg (fun a : Divisor E.Place => a.1 v.1) hd
  change (E.residueDegree v.1 : ℤ) * d.1 v.1 =
    (if v.1 = v.1 then 1 else 0) - (if v.1 = w.1 then 1 else 0) at hv
  simp only [if_neg hne, sub_zero] at hv
  have hdvd : (E.residueDegree v.1 : ℤ) ∣ (1 : ℤ) := ⟨d.1 v.1, hv.symm⟩
  have hnat : E.residueDegree v.1 ∣ 1 := by exact_mod_cast hdvd
  exact v.2 (Nat.dvd_one.mp hnat)

private theorem lower_divisor_surjective (E : NormData) :
    Function.Surjective E.lowerDivisor := by
  classical
  intro d
  have hh : ∀ v, ∃ a : E.Lower v, E.lowerVal v a = d.1 v ∧
      (d.1 v = 0 → a ∈ E.lowerUnit v) := by
    intro v
    by_cases hd : d.1 v = 0
    · exact ⟨0, by rw [map_zero, hd], fun _ => (E.lowerUnit v).zero_mem⟩
    · obtain ⟨a, ha⟩ := E.lowerVal_surjective v (d.1 v)
      exact ⟨a, ha, fun h => (hd h).elim⟩
  choose a ha using hh
  refine ⟨⟨a, d.2.subset ?_⟩, Subtype.ext (funext fun v => (ha v).1)⟩
  intro v hv hv'
  exact hv ((ha v).2 (by simpa using hv'))

private theorem idele_cokernel_infinite (E : NormData) (h : Infinite E.DivisorCokernel) :
    Infinite E.IdeleCokernel := by
  let q := QuotientAddGroup.mk' (divisorNorm E.residueDegree).range
  let f := QuotientAddGroup.lift E.ideleNorm.range (q.comp E.lowerDivisor) (by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨E.upperDivisor y, Subtype.ext (funext fun v => ?_)⟩
    exact (E.norm_valuation v (y.1 v)).symm)
  refine Infinite.of_surjective f ?_
  intro d
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (divisorNorm E.residueDegree).range d
  obtain ⟨x, rfl⟩ := lower_divisor_surjective E a
  exact ⟨QuotientAddGroup.mk' E.ideleNorm.range x, rfl⟩

private theorem principal_cokernel_infinite {E : NormData} (P : E.Principal)
    (hC : Finite P.ClassCokernel) (hI : Infinite E.IdeleCokernel) :
    Infinite P.PrincipalCokernel := by
  classical
  by_contra! hP
  have : Finite P.PrincipalCokernel := hP
  let q := QuotientAddGroup.mk' E.ideleNorm.range
  let c := QuotientAddGroup.mk' (P.lower ⊔ E.ideleNorm.range)
  let p := QuotientAddGroup.lift P.principalNorm.range (q.comp P.lower.subtype) (by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y.1, rfl⟩)
  obtain ⟨r, hr⟩ := (QuotientAddGroup.mk'_surjective (P.lower ⊔ E.ideleNorm.range)).hasRightInverse
  have onto : Function.Surjective (fun a : P.PrincipalCokernel × P.ClassCokernel =>
      p a.1 + q (r a.2)) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective E.ideleNorm.range y
    have hm : x - r (c x) ∈ P.lower ⊔ E.ideleNorm.range := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change c (x - r (c x)) = 0
      rw [map_sub, hr (c x), sub_self]
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hm
    refine ⟨⟨(QuotientAddGroup.mk' P.principalNorm.range) ⟨a, ha⟩, c x⟩, ?_⟩
    change q a + q (r (c x)) = q x
    have hqb : q b = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hb
    have hqa := congrArg q hab
    rw [map_add, hqb, add_zero, map_sub] at hqa
    rw [hqa, sub_add_cancel]
  exact hI.not_finite (Finite.of_surjective _ onto)

end OMA.S_mo_507309

theorem OMA.solution : type_of% @OMA.S_mo_507309.main := by
  intro G _ _ _ E P M hC hCFT
  have hS := nonsplit_infinite G E M hCFT
  have hD := divisor_cokernel_infinite E hS
  have hI := idele_cokernel_infinite E hD
  exact ⟨hS, hD, hI, principal_cokernel_infinite P hC hI⟩
