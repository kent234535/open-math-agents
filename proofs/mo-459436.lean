import OMAStatements.S_mo_459436

open OMA.S_mo_459436

private lemma fiber_exact_criteria
    {R V1 V0 W1 W0 : Type*} [Ring R]
    [AddCommGroup V1] [Module R V1]
    [AddCommGroup V0] [Module R V0]
    [AddCommGroup W1] [Module R W1]
    [AddCommGroup W0] [Module R W0]
    (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0)
    (f1 : V1 →ₗ[R] W1) (f0 : V0 →ₗ[R] W0)
    (hcomm : f0.comp dX = dY.comp f1) :
    (fiberMap0 dY f0).comp (fiberMap1 dX f1) = 0 ∧
    (LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔
      Function.Injective (hNeg1Map dX dY f1 f0 hcomm)) ∧
    (LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
      (Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
    ((LinearMap.ker (fiberMap1 dX f1) = ⊥ ∧
        LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1)) ↔
      (Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Injective (hZeroMap dX dY f1 f0 hcomm))) ∧
    ((LinearMap.ker (fiberMap1 dX f1) = ⊥ ∧
        LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ∧
        LinearMap.range (fiberMap0 dY f0) = ⊤) ↔
      (Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Bijective (hZeroMap dX dY f1 f0 hcomm))) := by
  have hcomp : (fiberMap0 dY f0).comp (fiberMap1 dX f1) = 0 := by
    ext v
    change f0 (dX v) - dY (f1 v) = 0
    have h := LinearMap.congr_fun hcomm v
    change f0 (dX v) = dY (f1 v) at h
    rw [h, sub_self]
  have hneg1 : LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔
      Function.Injective (hNeg1Map dX dY f1 f0 hcomm) := by
    constructor
    · intro hker v₁ v₂ hv
      have hsub : v₁.1 - v₂.1 ∈ LinearMap.ker (fiberMap1 dX f1) := by
        change (dX (v₁.1 - v₂.1), f1 (v₁.1 - v₂.1)) = (0, 0)
        refine Prod.ext ?_ ?_
        · rw [dX.map_sub, v₁.2, v₂.2, sub_self]
        · rw [f1.map_sub]
          have hv' : f1 v₁.1 = f1 v₂.1 := congrArg Subtype.val hv
          rw [hv', sub_self]
      rw [hker] at hsub
      exact Subtype.ext (sub_eq_zero.mp hsub)
    · intro hinj
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv1 : dX v = 0 := congrArg Prod.fst hv
      have hv2 : f1 v = 0 := congrArg Prod.snd hv
      have hzero : hNeg1Map dX dY f1 f0 hcomm ⟨v, hv1⟩ = hNeg1Map dX dY f1 f0 hcomm 0 := by
        apply Subtype.ext
        change f1 v = f1 0
        rw [hv2, f1.map_zero]
      exact congrArg Subtype.val (hinj hzero)
  have hzero : LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
      (Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
        Function.Injective (hZeroMap dX dY f1 f0 hcomm)) := by
    constructor
    · intro heq
      constructor
      · intro w
        have hmem : ((0 : V0), w.1) ∈ LinearMap.ker (fiberMap0 dY f0) := by
          change f0 0 - dY w.1 = 0
          rw [f0.map_zero, w.2, sub_self]
        rw [heq] at hmem
        rcases hmem with ⟨v, hv⟩
        refine ⟨⟨v, congrArg Prod.fst hv⟩, Subtype.ext (congrArg Prod.snd hv)⟩
      · rw [injective_iff_map_eq_zero]
        intro q hq
        induction q using Submodule.Quotient.induction_on with
        | H u =>
          have hmemY : f0 u ∈ LinearMap.range dY := by
            exact (Submodule.Quotient.mk_eq_zero (LinearMap.range dY)).mp hq
          rcases hmemY with ⟨w, hw⟩
          have hmem : (u, w) ∈ LinearMap.ker (fiberMap0 dY f0) := by
            change f0 u - dY w = 0
            rw [hw, sub_self]
          rw [heq] at hmem
          rcases hmem with ⟨v, hv⟩
          exact (Submodule.Quotient.mk_eq_zero (LinearMap.range dX)).mpr ⟨v, congrArg Prod.fst hv⟩
    · rintro ⟨hsurj, hinj⟩
      apply le_antisymm
      · intro p hp
        change f0 p.1 - dY p.2 = 0 at hp
        have hfu : f0 p.1 = dY p.2 := sub_eq_zero.mp hp
        have hq0 : hZeroMap dX dY f1 f0 hcomm (Submodule.Quotient.mk p.1) = 0 := by
          exact (Submodule.Quotient.mk_eq_zero (LinearMap.range dY)).mpr ⟨p.2, hfu.symm⟩
        have hmk0 : Submodule.Quotient.mk (p := LinearMap.range dX) p.1 = 0 :=
          hinj (hq0.trans (map_zero _).symm)
        rcases (Submodule.Quotient.mk_eq_zero (LinearMap.range dX)).mp hmk0 with ⟨v₁, hv₁⟩
        have hkerw : p.2 - f1 v₁ ∈ LinearMap.ker dY := by
          change dY (p.2 - f1 v₁) = 0
          rw [dY.map_sub]
          have hc := LinearMap.congr_fun hcomm v₁
          change f0 (dX v₁) = dY (f1 v₁) at hc
          rw [← hc, hv₁, hfu, sub_self]
        rcases hsurj ⟨p.2 - f1 v₁, hkerw⟩ with ⟨v₂, hv₂⟩
        refine ⟨v₁ + v₂.1, Prod.ext ?_ ?_⟩
        · change dX (v₁ + v₂.1) = p.1
          rw [dX.map_add, hv₁, v₂.2, add_zero]
        · change f1 (v₁ + v₂.1) = p.2
          have hv₂' : f1 v₂.1 = p.2 - f1 v₁ := congrArg Subtype.val hv₂
          rw [f1.map_add, hv₂', add_sub_cancel]
      · rintro _ ⟨v, rfl⟩
        exact LinearMap.congr_fun hcomp v
  have hsurj0 : LinearMap.range (fiberMap0 dY f0) = ⊤ ↔
      Function.Surjective (hZeroMap dX dY f1 f0 hcomm) := by
    constructor
    · intro htop q
      induction q using Submodule.Quotient.induction_on with
      | H y =>
        have hy : y ∈ LinearMap.range (fiberMap0 dY f0) := by
          rw [htop]
          trivial
        rcases hy with ⟨⟨u, w⟩, huw⟩
        refine ⟨Submodule.Quotient.mk u, ?_⟩
        change Submodule.Quotient.mk (p := LinearMap.range dY) (f0 u) =
          Submodule.Quotient.mk (p := LinearMap.range dY) y
        rw [Submodule.Quotient.eq]
        refine ⟨w, ?_⟩
        change f0 u - dY w = y at huw
        rw [← huw, sub_sub_cancel]
    · intro hsurj
      rw [Submodule.eq_top_iff']
      intro y
      rcases hsurj (Submodule.Quotient.mk y) with ⟨q, hq⟩
      induction q using Submodule.Quotient.induction_on with
      | H u =>
        have hdiff : f0 u - y ∈ LinearMap.range dY := by
          exact (Submodule.Quotient.eq (LinearMap.range dY)).mp hq
        rcases hdiff with ⟨w, hw⟩
        refine ⟨(u, w), ?_⟩
        change f0 u - dY w = y
        rw [hw, sub_sub_cancel]
  refine ⟨hcomp, hneg1, hzero, ?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      rcases hzero.mp h2 with ⟨hs1, hi0⟩
      exact ⟨⟨hneg1.mp h1, hs1⟩, hi0⟩
    · rintro ⟨⟨hi1, hs1⟩, hi0⟩
      exact ⟨hneg1.mpr hi1, hzero.mpr ⟨hs1, hi0⟩⟩
  · constructor
    · rintro ⟨h1, h2, h3⟩
      rcases hzero.mp h2 with ⟨hs1, hi0⟩
      exact ⟨⟨hneg1.mp h1, hs1⟩, ⟨hi0, hsurj0.mp h3⟩⟩
    · rintro ⟨⟨hi1, hs1⟩, ⟨hi0, hs0⟩⟩
      exact ⟨hneg1.mpr hi1, hzero.mpr ⟨hs1, hi0⟩, hsurj0.mpr hs0⟩

theorem OMA.solution : type_of% @OMA.S_mo_459436.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V1 V0 W1 W0 _ _ _ _ _ _ _ _ _ dX dY f1 f0 hcomm
    exact fiber_exact_criteria dX dY f1 f0 hcomm
  · intro R _ _
    dsimp only
    let dX : PUnit →ₗ[R] PUnit := 0
    let dY : R →ₗ[R] PUnit := 0
    let f1 : PUnit →ₗ[R] R := 0
    let f0 : PUnit →ₗ[R] PUnit := 0
    let hcomm : f0.comp dX = dY.comp f1 := rfl
    have hi1 : Function.Injective (hNeg1Map dX dY f1 f0 hcomm) := by
      intro a b _
      exact Subtype.ext rfl
    have hi0 : Function.Injective (hZeroMap dX dY f1 f0 hcomm) := by
      intro a b _
      induction a using Submodule.Quotient.induction_on with
      | H u =>
        induction b using Submodule.Quotient.induction_on with
        | H v =>
          cases u
          cases v
          rfl
    have hns1 : ¬ Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) := by
      intro hsurj
      rcases hsurj ⟨(1 : R), rfl⟩ with ⟨_, hv⟩
      have h01 : (0 : R) = 1 := congrArg Subtype.val hv
      exact zero_ne_one h01
    have hne : LinearMap.ker (fiberMap0 dY f0) ≠ LinearMap.range (fiberMap1 dX f1) := by
      intro heq
      have hmem : (PUnit.unit, (1 : R)) ∈ LinearMap.ker (fiberMap0 dY f0) := rfl
      rw [heq] at hmem
      rcases hmem with ⟨_, hv⟩
      have h01 : (0 : R) = 1 := congrArg Prod.snd hv
      exact zero_ne_one h01
    exact ⟨hi1, hi0, hns1, hne⟩
  · intro R _ _
    dsimp only
    let dX : R →ₗ[R] PUnit := 0
    let dY : PUnit →ₗ[R] PUnit := 0
    let f1 : R →ₗ[R] PUnit := 0
    let f0 : PUnit →ₗ[R] PUnit := 0
    let hcomm : f0.comp dX = dY.comp f1 := rfl
    have hs1 : Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) := by
      intro w
      refine ⟨⟨0, rfl⟩, Subtype.ext rfl⟩
    have hi0 : Function.Injective (hZeroMap dX dY f1 f0 hcomm) := by
      intro a b _
      induction a using Submodule.Quotient.induction_on with
      | H u =>
        induction b using Submodule.Quotient.induction_on with
        | H v =>
          cases u
          cases v
          rfl
    have hni1 : ¬ Function.Injective (hNeg1Map dX dY f1 f0 hcomm) := by
      intro hinj
      have h01 : hNeg1Map dX dY f1 f0 hcomm ⟨(0 : R), rfl⟩ =
          hNeg1Map dX dY f1 f0 hcomm ⟨(1 : R), rfl⟩ := Subtype.ext rfl
      exact zero_ne_one (congrArg Subtype.val (hinj h01))
    have hne : LinearMap.ker (fiberMap1 dX f1) ≠ ⊥ := by
      intro heq
      have hmem : (1 : R) ∈ LinearMap.ker (fiberMap1 dX f1) := rfl
      rw [heq] at hmem
      exact one_ne_zero hmem
    exact ⟨hs1, hi0, hni1, hne⟩
  · intro R _ _
    dsimp only
    let dX : PUnit →ₗ[R] R := 0
    let dY : PUnit →ₗ[R] PUnit := 0
    let f1 : PUnit →ₗ[R] PUnit := 0
    let f0 : R →ₗ[R] PUnit := 0
    let hcomm : f0.comp dX = dY.comp f1 := rfl
    have hb1 : Function.Bijective (hNeg1Map dX dY f1 f0 hcomm) := by
      refine ⟨fun a b _ => Subtype.ext rfl, fun w => ⟨⟨PUnit.unit, rfl⟩, Subtype.ext rfl⟩⟩
    have hni0 : ¬ Function.Injective (hZeroMap dX dY f1 f0 hcomm) := by
      intro hinj
      have h01 : hZeroMap dX dY f1 f0 hcomm (Submodule.Quotient.mk (0 : R)) =
          hZeroMap dX dY f1 f0 hcomm (Submodule.Quotient.mk (1 : R)) := rfl
      have hmk := hinj h01
      have hmem : (0 : R) - 1 ∈ LinearMap.range dX :=
        (Submodule.Quotient.eq (LinearMap.range dX)).mp hmk
      rcases hmem with ⟨_, hv⟩
      have h0neg1 : (0 : R) = 0 - 1 := hv
      rw [zero_sub] at h0neg1
      exact one_ne_zero (neg_eq_zero.mp h0neg1.symm)
    have hne : LinearMap.ker (fiberMap0 dY f0) ≠ LinearMap.range (fiberMap1 dX f1) := by
      intro heq
      have hmem : ((1 : R), PUnit.unit) ∈ LinearMap.ker (fiberMap0 dY f0) := rfl
      rw [heq] at hmem
      rcases hmem with ⟨_, hv⟩
      have h01 : (0 : R) = 1 := congrArg Prod.fst hv
      exact zero_ne_one h01
    exact ⟨hb1, hni0, hne⟩
