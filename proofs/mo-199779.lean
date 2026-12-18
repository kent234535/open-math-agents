import OMAStatements.S_mo_199779

/-!
# Proof of `mo-199779` (Dimension Leaking in Homology as Opposed to Homotopy)

This file proves `OMA.S_mo_199779.main` from first principles in four parts:
1. General algebraic Mayer-Vietoris long exact sequence for any subcomplex covering `U + V = X`
   of a chain complex of abelian groups, and the exact non-leaking criterion.
2. Explicit dimension leak on `S¹ = I₊ ∪_{S⁰} I₋` (`H₁(I₊) = H₁(I₋) = H₁(S⁰) = 0`,
   `H₁(S¹) ≃+ ℤ`, `ker(α₀) ≃+ ℤ`).
3. Groupoid Seifert-van Kampen pushout universal property for `Π₁(S¹) ≅ Π₁(I₊) ⨿_{Π₁(S⁰)} Π₁(I₋)`.
4. Failure of homotopy excision on the triad `(C₂ ↪ S₃, 1)` contrasted with the abelianization
   isomorphism `Ab(C₂) ≃ Ab(S₃)`.
-/

open OMA.S_mo_199779

namespace OMA.S_mo_199779.Proof

/-! ## Section 1: General Mayer-Vietoris Long Exact Sequence -/

private lemma homology_mk_eq_zero_iff {C : ChainComplexAb} {n : Nat} (z : cycles C n) :
    (QuotientAddGroup.mk z : Homology C n) = 0 ↔ ∃ w : C.obj (n + 1), C.d n w = z.1 := by
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

private lemma homology_mk_eq_mk_iff {C : ChainComplexAb} {n : Nat} (z₁ z₂ : cycles C n) :
    (QuotientAddGroup.mk z₁ : Homology C n) = QuotientAddGroup.mk z₂ ↔
      ∃ w : C.obj (n + 1), C.d n w = z₁.1 - z₂.1 := by
  rw [← sub_eq_zero]
  have hsub : (QuotientAddGroup.mk z₁ : Homology C n) - QuotientAddGroup.mk z₂ =
      QuotientAddGroup.mk (z₁ - z₂) := rfl
  rw [hsub, homology_mk_eq_zero_iff]
  rfl

private lemma inducedHomologyMap_mk {A B : ChainComplexAb} (φ : ChainMap A B) (n : Nat)
    (z : cycles A n) :
    inducedHomologyMap φ n (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk ⟨φ.f n z.1, by
        cases n with
        | zero => trivial
        | succ k =>
          show B.d k (φ.f (k + 1) z.1) = 0
          rw [← φ.comm k z.1, z.2, map_zero]⟩ :=
  rfl

private def mvMkInterClass {X : ChainComplexAb} (U V : ChainSubcomplex X) (n : Nat)
    (u v : X.obj (n + 1)) (hu : u ∈ U.sub (n + 1)) (hv : v ∈ V.sub (n + 1))
    (hz : X.d n (u + v) = 0) : Homology (subcomplexToChain (subcomplexInter U V)) n :=
  QuotientAddGroup.mk
    ⟨⟨X.d n u, U.d_mem n hu, by
        have hsum : X.d n u + X.d n v = 0 := by rw [← map_add, hz]
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact (V.sub n).neg_mem (V.d_mem n hv)⟩,
      by
        cases n with
        | zero => trivial
        | succ k => exact Subtype.ext (X.d_comp_d k u)⟩

private lemma mvMkInterClass_zero {X : ChainComplexAb} (U V : ChainSubcomplex X) (n : Nat)
    (hz : X.d n ((0 : X.obj (n + 1)) + 0) = 0) :
    mvMkInterClass U V n 0 0 (U.sub (n + 1)).zero_mem (V.sub (n + 1)).zero_mem hz = 0 := by
  unfold mvMkInterClass
  have h0 : (⟨⟨X.d n 0, U.d_mem n (U.sub (n + 1)).zero_mem, by
      have hsum : X.d n 0 + X.d n 0 = 0 := by rw [← map_add, hz]
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact (V.sub n).neg_mem (V.d_mem n (V.sub (n + 1)).zero_mem)⟩,
    by
      cases n with
      | zero => trivial
      | succ k => exact Subtype.ext (X.d_comp_d k 0)⟩ :
    cycles (subcomplexToChain (subcomplexInter U V)) n) = 0 :=
    Subtype.ext (Subtype.ext (map_zero (X.d n)))
  rw [h0]
  exact QuotientAddGroup.mk_zero _

private lemma mvMkInterClass_add {X : ChainComplexAb} (U V : ChainSubcomplex X) (n : Nat)
    {u₁ u₂ v₁ v₂ : X.obj (n + 1)}
    (hu₁ : u₁ ∈ U.sub (n + 1)) (hv₁ : v₁ ∈ V.sub (n + 1)) (hz₁ : X.d n (u₁ + v₁) = 0)
    (hu₂ : u₂ ∈ U.sub (n + 1)) (hv₂ : v₂ ∈ V.sub (n + 1)) (hz₂ : X.d n (u₂ + v₂) = 0)
    (hz₁₂ : X.d n ((u₁ + u₂) + (v₁ + v₂)) = 0) :
    mvMkInterClass U V n (u₁ + u₂) (v₁ + v₂)
      ((U.sub (n + 1)).add_mem hu₁ hu₂) ((V.sub (n + 1)).add_mem hv₁ hv₂) hz₁₂ =
    mvMkInterClass U V n u₁ v₁ hu₁ hv₁ hz₁ + mvMkInterClass U V n u₂ v₂ hu₂ hv₂ hz₂ := by
  unfold mvMkInterClass
  exact congrArg (QuotientAddGroup.mk :
    cycles (subcomplexToChain (subcomplexInter U V)) n →
      Homology (subcomplexToChain (subcomplexInter U V)) n)
    (Subtype.ext (Subtype.ext (map_add (X.d n) u₁ u₂)))

private lemma mvDelta_well_defined {X : ChainComplexAb} (U V : ChainSubcomplex X)
    (hcov : ∀ m (x : X.obj m), ∃ u ∈ U.sub m, ∃ v ∈ V.sub m, u + v = x) (n : Nat)
    {u₁ u₂ v₁ v₂ : X.obj (n + 1)}
    (hu₁ : u₁ ∈ U.sub (n + 1)) (hv₁ : v₁ ∈ V.sub (n + 1))
    (hu₂ : u₂ ∈ U.sub (n + 1)) (hv₂ : v₂ ∈ V.sub (n + 1))
    (hz₁ : X.d n (u₁ + v₁) = 0) (hz₂ : X.d n (u₂ + v₂) = 0)
    (hb : ∃ w : X.obj (n + 2), X.d (n + 1) w = (u₁ + v₁) - (u₂ + v₂)) :
    mvMkInterClass U V n u₁ v₁ hu₁ hv₁ hz₁ = mvMkInterClass U V n u₂ v₂ hu₂ hv₂ hz₂ := by
  rcases hb with ⟨w, hw⟩
  rcases hcov (n + 2) w with ⟨a, ha, b, hb', hab⟩
  unfold mvMkInterClass
  refine (homology_mk_eq_mk_iff _ _).mpr ?_
  have htU : u₁ - u₂ - X.d (n + 1) a ∈ U.sub (n + 1) :=
    (U.sub (n + 1)).sub_mem ((U.sub (n + 1)).sub_mem hu₁ hu₂) (U.d_mem (n + 1) ha)
  have ht_eq : u₁ - u₂ - X.d (n + 1) a = -(v₁ - v₂ - X.d (n + 1) b) := by
    have h1 : X.d (n + 1) a + X.d (n + 1) b = (u₁ + v₁) - (u₂ + v₂) := by
      rw [← map_add, hab, hw]
    have h2 : (u₁ - u₂ - X.d (n + 1) a) + (v₁ - v₂ - X.d (n + 1) b) = 0 := by
      calc (u₁ - u₂ - X.d (n + 1) a) + (v₁ - v₂ - X.d (n + 1) b)
          = ((u₁ + v₁) - (u₂ + v₂)) - (X.d (n + 1) a + X.d (n + 1) b) := by
              simp only [sub_eq_add_neg, neg_add]; ac_rfl
        _ = 0 := by rw [h1, sub_self]
    exact eq_neg_of_add_eq_zero_left h2
  have htV : u₁ - u₂ - X.d (n + 1) a ∈ V.sub (n + 1) := by
    rw [ht_eq]
    exact (V.sub (n + 1)).neg_mem ((V.sub (n + 1)).sub_mem ((V.sub (n + 1)).sub_mem hv₁ hv₂)
      (V.d_mem (n + 1) hb'))
  refine ⟨⟨u₁ - u₂ - X.d (n + 1) a, htU, htV⟩, ?_⟩
  apply Subtype.ext
  show X.d n (u₁ - u₂ - X.d (n + 1) a) = X.d n u₁ - X.d n u₂
  rw [map_sub, map_sub, X.d_comp_d n a, sub_zero]

private noncomputable def mvDelta {X : ChainComplexAb} (U V : ChainSubcomplex X)
    (hcov : ∀ m (x : X.obj m), ∃ u ∈ U.sub m, ∃ v ∈ V.sub m, u + v = x) (n : Nat) :
    Homology X (n + 1) →+ Homology (subcomplexToChain (subcomplexInter U V)) n :=
  let δCycles : cycles X (n + 1) →+ Homology (subcomplexToChain (subcomplexInter U V)) n :=
    { toFun := fun z =>
        let hu := Classical.choose (hcov (n + 1) z.1)
        let hrest := Classical.choose_spec (hcov (n + 1) z.1)
        let hv := Classical.choose hrest.2
        let hspec := Classical.choose_spec hrest.2
        mvMkInterClass U V n hu hv hrest.1 hspec.1 (by rw [hspec.2]; exact z.2)
      map_zero' := by
        dsimp only
        have hz0 : X.d n ((0 : X.obj (n + 1)) + 0) = 0 := by rw [add_zero]; exact map_zero (X.d n)
        have hzero := mvDelta_well_defined U V hcov n
          (Classical.choose_spec (hcov (n + 1) (0 : cycles X (n + 1)).1)).1
          (Classical.choose_spec (Classical.choose_spec (hcov (n + 1) (0 : cycles X (n + 1)).1)).2).1
          (U.sub (n + 1)).zero_mem (V.sub (n + 1)).zero_mem
          (by
            rw [(Classical.choose_spec (Classical.choose_spec (hcov (n + 1) (0 : cycles X (n + 1)).1)).2).2]
            exact map_zero (X.d n))
          hz0
          ⟨0, by
            rw [(Classical.choose_spec (Classical.choose_spec (hcov (n + 1) (0 : cycles X (n + 1)).1)).2).2,
              add_zero, sub_zero, map_zero]
            rfl⟩
        exact hzero.trans (mvMkInterClass_zero U V n hz0)
      map_add' := fun z₁ z₂ => by
        dsimp only
        let u₁ := Classical.choose (hcov (n + 1) z₁.1)
        let h1 := Classical.choose_spec (hcov (n + 1) z₁.1)
        let v₁ := Classical.choose h1.2
        let hv1 := Classical.choose_spec h1.2
        let u₂ := Classical.choose (hcov (n + 1) z₂.1)
        let h2 := Classical.choose_spec (hcov (n + 1) z₂.1)
        let v₂ := Classical.choose h2.2
        let hv2 := Classical.choose_spec h2.2
        let h12 := Classical.choose_spec (hcov (n + 1) (z₁ + z₂).1)
        let hv12 := Classical.choose_spec h12.2
        have hsum : (u₁ + u₂) + (v₁ + v₂) = (z₁ + z₂).1 := by
          calc (u₁ + u₂) + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) := by ac_rfl
            _ = z₁.1 + z₂.1 := by rw [hv1.2, hv2.2]
        have hz₁₂ : X.d n ((u₁ + u₂) + (v₁ + v₂)) = 0 := by rw [hsum]; exact (z₁ + z₂).2
        have hwd := mvDelta_well_defined U V hcov n h12.1 hv12.1
          ((U.sub (n + 1)).add_mem h1.1 h2.1) ((V.sub (n + 1)).add_mem hv1.1 hv2.1)
          (by rw [hv12.2]; exact (z₁ + z₂).2) hz₁₂
          ⟨0, by rw [map_zero, hv12.2, hsum, sub_self]⟩
        exact hwd.trans (mvMkInterClass_add U V n h1.1 hv1.1 (by rw [hv1.2]; exact z₁.2)
          h2.1 hv2.1 (by rw [hv2.2]; exact z₂.2) hz₁₂) }
  QuotientAddGroup.lift ((boundaries X (n + 1)).addSubgroupOf (cycles X (n + 1))) δCycles
    (by
      intro z hz
      rcases hz with ⟨w, hw⟩
      show δCycles z = 0
      dsimp only [δCycles]
      let h1 := Classical.choose_spec (hcov (n + 1) z.1)
      let hv1 := Classical.choose_spec h1.2
      have hz0 : X.d n ((0 : X.obj (n + 1)) + 0) = 0 := by rw [add_zero]; exact map_zero (X.d n)
      have hwd := mvDelta_well_defined U V hcov n h1.1 hv1.1
        (U.sub (n + 1)).zero_mem (V.sub (n + 1)).zero_mem
        (by rw [hv1.2]; exact z.2) hz0
        ⟨w, by rw [hv1.2, add_zero, sub_zero]; exact hw⟩
      exact hwd.trans (mvMkInterClass_zero U V n hz0))

private lemma mvDelta_mk_eq {X : ChainComplexAb} (U V : ChainSubcomplex X)
    (hcov : ∀ m (x : X.obj m), ∃ u ∈ U.sub m, ∃ v ∈ V.sub m, u + v = x) (n : Nat)
    (z : cycles X (n + 1)) (u v : X.obj (n + 1))
    (hu : u ∈ U.sub (n + 1)) (hv : v ∈ V.sub (n + 1)) (huv : u + v = z.1) :
    mvDelta U V hcov n (QuotientAddGroup.mk z) =
      mvMkInterClass U V n u v hu hv (by rw [huv]; exact z.2) := by
  dsimp only [mvDelta]
  let h0 := Classical.choose_spec (hcov (n + 1) z.1)
  let hv0 := Classical.choose_spec h0.2
  exact mvDelta_well_defined U V hcov n h0.1 hv0.1 hu hv
    (by rw [hv0.2]; exact z.2) (by rw [huv]; exact z.2)
    ⟨0, by rw [hv0.2, huv, sub_self, map_zero]⟩

private theorem part1_mayer_vietoris (X : ChainComplexAb) (U V : ChainSubcomplex X)
    (hcov : ∀ m (x : X.obj m), ∃ u ∈ U.sub m, ∃ v ∈ V.sub m, u + v = x) (n : Nat) :
    ∃ (δ : Homology X (n + 1) →+ Homology (subcomplexToChain (subcomplexInter U V)) n),
      (∀ y, mvBeta U V (n + 1) y = 0 ↔ ∃ z, mvAlpha U V (n + 1) z = y) ∧
      (∀ x, δ x = 0 ↔ ∃ y, mvBeta U V (n + 1) y = x) ∧
      (∀ z, mvAlpha U V n z = 0 ↔ ∃ x, δ x = z) ∧
      (Function.Surjective (mvBeta U V (n + 1)) ↔ Function.Injective (mvAlpha U V n)) := by
  let δ := mvDelta U V hcov n
  have hδ_eq := mvDelta_mk_eq U V hcov n
  -- Exactness 1: ker β_{n+1} = im α_{n+1}
  have hexact1 : ∀ y, mvBeta U V (n + 1) y = 0 ↔ ∃ z, mvAlpha U V (n + 1) z = y := by
    intro y
    rcases y with ⟨yu, yv⟩
    induction yu using QuotientAddGroup.induction_on with
    | H zu =>
      induction yv using QuotientAddGroup.induction_on with
      | H zv =>
        constructor
        · intro hβ
          have hβ1 : inducedHomologyMap (subcomplexIncl U) (n + 1) (QuotientAddGroup.mk zu) +
              inducedHomologyMap (subcomplexIncl V) (n + 1) (QuotientAddGroup.mk zv) = 0 := hβ
          rw [inducedHomologyMap_mk, inducedHomologyMap_mk] at hβ1
          have hβ2 : (QuotientAddGroup.mk (⟨(subcomplexIncl U).f (n + 1) zu.1, _⟩ +
              ⟨(subcomplexIncl V).f (n + 1) zv.1, _⟩) : Homology X (n + 1)) = 0 := hβ1
          rcases (homology_mk_eq_zero_iff _).mp hβ2 with ⟨w, hw⟩
          rcases hcov (n + 2) w with ⟨a, ha, b, hb, hab⟩
          have hw_eq : X.d (n + 1) a + X.d (n + 1) b = zu.1.1 + zv.1.1 := by
            rw [← map_add, hab, hw]; rfl
          have htU : zu.1.1 - X.d (n + 1) a ∈ U.sub (n + 1) :=
            (U.sub (n + 1)).sub_mem zu.1.2 (U.d_mem (n + 1) ha)
          have ht_eq : zu.1.1 - X.d (n + 1) a = -(zv.1.1 - X.d (n + 1) b) := by
            apply eq_neg_of_add_eq_zero_left
            calc (zu.1.1 - X.d (n + 1) a) + (zv.1.1 - X.d (n + 1) b)
                = (zu.1.1 + zv.1.1) - (X.d (n + 1) a + X.d (n + 1) b) := by
                  simp only [sub_eq_add_neg, neg_add]; ac_rfl
              _ = 0 := by rw [hw_eq, sub_self]
          have htV : zu.1.1 - X.d (n + 1) a ∈ V.sub (n + 1) := by
            rw [ht_eq]
            exact (V.sub (n + 1)).neg_mem ((V.sub (n + 1)).sub_mem zv.1.2 (V.d_mem (n + 1) hb))
          let t : cycles (subcomplexToChain (subcomplexInter U V)) (n + 1) :=
            ⟨⟨zu.1.1 - X.d (n + 1) a, htU, htV⟩, by
              apply Subtype.ext
              show X.d n (zu.1.1 - X.d (n + 1) a) = 0
              rw [map_sub, X.d_comp_d n a, sub_zero]
              exact congrArg Subtype.val zu.2⟩
          refine ⟨QuotientAddGroup.mk t, Prod.ext ?_ ?_⟩
          · show inducedHomologyMap (interInclLeft U V) (n + 1) (QuotientAddGroup.mk t) =
              QuotientAddGroup.mk zu
            rw [inducedHomologyMap_mk]
            refine (homology_mk_eq_mk_iff _ _).mpr ?_
            refine ⟨⟨-a, (U.sub (n + 2)).neg_mem ha⟩, ?_⟩
            apply Subtype.ext
            show X.d (n + 1) (-a) = (zu.1.1 - X.d (n + 1) a) - zu.1.1
            rw [map_neg, sub_eq_add_neg, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
          · show -(inducedHomologyMap (interInclRight U V) (n + 1) (QuotientAddGroup.mk t)) =
              QuotientAddGroup.mk zv
            rw [inducedHomologyMap_mk]
            change (QuotientAddGroup.mk (-_) : Homology (subcomplexToChain V) (n + 1)) =
              QuotientAddGroup.mk zv
            refine (homology_mk_eq_mk_iff _ _).mpr ?_
            refine ⟨⟨-b, (V.sub (n + 2)).neg_mem hb⟩, ?_⟩
            apply Subtype.ext
            show X.d (n + 1) (-b) = -(zu.1.1 - X.d (n + 1) a) - zv.1.1
            rw [ht_eq, neg_neg, map_neg, sub_eq_add_neg, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
        · rintro ⟨z, hz⟩
          induction z using QuotientAddGroup.induction_on with
          | H zw =>
            rw [← hz]
            show inducedHomologyMap (subcomplexIncl U) (n + 1)
                (inducedHomologyMap (interInclLeft U V) (n + 1) (QuotientAddGroup.mk zw)) +
              inducedHomologyMap (subcomplexIncl V) (n + 1)
                (-(inducedHomologyMap (interInclRight U V) (n + 1) (QuotientAddGroup.mk zw))) = 0
            rw [map_neg, inducedHomologyMap_mk, inducedHomologyMap_mk,
              inducedHomologyMap_mk, inducedHomologyMap_mk]
            exact add_neg_cancel _
  -- Exactness 2: ker δ = im β_{n+1}
  have hexact2 : ∀ x, δ x = 0 ↔ ∃ y, mvBeta U V (n + 1) y = x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H zx =>
      constructor
      · intro hδ
        rcases hcov (n + 1) zx.1 with ⟨u, hu, v, hv, huv⟩
        rw [hδ_eq zx u v hu hv huv] at hδ
        unfold mvMkInterClass at hδ
        rcases (homology_mk_eq_zero_iff _).mp hδ with ⟨w, hw⟩
        have hdw : X.d n w.1 = X.d n u := congrArg Subtype.val hw
        let u' : cycles (subcomplexToChain U) (n + 1) :=
          ⟨⟨u - w.1, (U.sub (n + 1)).sub_mem hu w.2.1⟩, by
            apply Subtype.ext; show X.d n (u - w.1) = 0; rw [map_sub, hdw, sub_self]⟩
        let v' : cycles (subcomplexToChain V) (n + 1) :=
          ⟨⟨v + w.1, (V.sub (n + 1)).add_mem hv w.2.2⟩, by
            apply Subtype.ext
            show X.d n (v + w.1) = 0
            rw [map_add, hdw, add_comm, ← map_add, huv]
            exact zx.2⟩
        refine ⟨(QuotientAddGroup.mk u', QuotientAddGroup.mk v'), ?_⟩
        show inducedHomologyMap (subcomplexIncl U) (n + 1) (QuotientAddGroup.mk u') +
          inducedHomologyMap (subcomplexIncl V) (n + 1) (QuotientAddGroup.mk v') =
          QuotientAddGroup.mk zx
        rw [inducedHomologyMap_mk, inducedHomologyMap_mk]
        refine congrArg (QuotientAddGroup.mk : cycles X (n + 1) → Homology X (n + 1)) ?_
        apply Subtype.ext
        show (u - w.1) + (v + w.1) = zx.1
        rw [sub_eq_add_neg, add_assoc, add_left_comm (-w.1) v w.1, neg_add_cancel, add_zero, huv]
      · rintro ⟨⟨yu, yv⟩, hy⟩
        induction yu using QuotientAddGroup.induction_on with
        | H zu =>
          induction yv using QuotientAddGroup.induction_on with
          | H zv =>
            rw [← hy]
            show δ (inducedHomologyMap (subcomplexIncl U) (n + 1) (QuotientAddGroup.mk zu) +
              inducedHomologyMap (subcomplexIncl V) (n + 1) (QuotientAddGroup.mk zv)) = 0
            rw [inducedHomologyMap_mk, inducedHomologyMap_mk]
            have hδ0 := hδ_eq (⟨(subcomplexIncl U).f (n + 1) zu.1, by
                show X.d n zu.1.1 = 0; exact congrArg Subtype.val zu.2⟩ +
              ⟨(subcomplexIncl V).f (n + 1) zv.1, by
                show X.d n zv.1.1 = 0; exact congrArg Subtype.val zv.2⟩)
              zu.1.1 zv.1.1 zu.1.2 zv.1.2 rfl
            refine hδ0.trans ?_
            unfold mvMkInterClass
            refine (homology_mk_eq_zero_iff _).mpr ?_
            refine ⟨0, ?_⟩
            apply Subtype.ext
            show X.d n 0 = X.d n zu.1.1
            rw [map_zero]
            exact (congrArg Subtype.val zu.2).symm
  -- Exactness 3: ker α_n = im δ
  have hexact3 : ∀ z, mvAlpha U V n z = 0 ↔ ∃ x, δ x = z := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H zw =>
      constructor
      · intro hα
        have hL : inducedHomologyMap (interInclLeft U V) n (QuotientAddGroup.mk zw) = 0 :=
          congrArg Prod.fst hα
        have hR : -(inducedHomologyMap (interInclRight U V) n (QuotientAddGroup.mk zw)) = 0 :=
          congrArg Prod.snd hα
        rw [neg_eq_zero] at hR
        rw [inducedHomologyMap_mk] at hL hR
        rcases (homology_mk_eq_zero_iff _).mp hL with ⟨u, hu⟩
        rcases (homology_mk_eq_zero_iff _).mp hR with ⟨v, hv⟩
        have hdu : X.d n u.1 = zw.1.1 := congrArg Subtype.val hu
        have hdv : X.d n v.1 = zw.1.1 := congrArg Subtype.val hv
        let c : cycles X (n + 1) :=
          ⟨u.1 - v.1, by
            show X.d n (u.1 - v.1) = 0
            rw [map_sub, hdu, hdv, sub_self]⟩
        refine ⟨QuotientAddGroup.mk c, ?_⟩
        rw [hδ_eq c u.1 (-v.1) u.2 ((V.sub (n + 1)).neg_mem v.2) (sub_eq_add_neg u.1 v.1).symm]
        unfold mvMkInterClass
        congr 1; apply Subtype.ext; apply Subtype.ext; exact hdu
      · rintro ⟨x, hx⟩
        induction x using QuotientAddGroup.induction_on with
        | H zx =>
          rw [← hx]
          rcases hcov (n + 1) zx.1 with ⟨u, hu, v, hv, huv⟩
          rw [hδ_eq zx u v hu hv huv]
          unfold mvMkInterClass
          apply Prod.ext
          · change inducedHomologyMap (interInclLeft U V) n (QuotientAddGroup.mk _) = 0
            rw [inducedHomologyMap_mk]
            exact (homology_mk_eq_zero_iff _).mpr ⟨⟨u, hu⟩, rfl⟩
          · change -(inducedHomologyMap (interInclRight U V) n (QuotientAddGroup.mk _)) = 0
            rw [neg_eq_zero, inducedHomologyMap_mk]
            refine (homology_mk_eq_zero_iff _).mpr ⟨⟨-v, (V.sub (n + 1)).neg_mem hv⟩, ?_⟩
            apply Subtype.ext
            show X.d n (-v) = X.d n u
            rw [map_neg]
            have hsum : X.d n u + X.d n v = 0 := by rw [← map_add, huv]; exact zx.2
            exact (eq_neg_of_add_eq_zero_left hsum).symm
  -- Exact non-leaking criterion: Surjective β_{n+1} ↔ Injective α_n
  have hcrit : Function.Surjective (mvBeta U V (n + 1)) ↔ Function.Injective (mvAlpha U V n) := by
    constructor
    · intro hsurj z₁ z₂ hα
      have hsub : mvAlpha U V n (z₁ - z₂) = 0 := by rw [map_sub, hα, sub_self]
      rcases (hexact3 (z₁ - z₂)).mp hsub with ⟨x, hx⟩
      rcases hsurj x with ⟨y, hy⟩
      have hδ0 : δ x = 0 := (hexact2 x).mpr ⟨y, hy⟩
      rw [hδ0] at hx
      exact sub_eq_zero.mp hx.symm
    · intro hinj x
      have hα0 : mvAlpha U V n (δ x) = 0 := (hexact3 (δ x)).mpr ⟨x, rfl⟩
      have hδ0 : δ x = 0 := hinj (by rw [hα0, map_zero])
      exact (hexact2 x).mp hδ0
  exact ⟨δ, hexact1, hexact2, hexact3, hcrit⟩

/-! ## Section 2: Explicit Dimension Leaking on `S¹ = I₊ ∪_{S⁰} I₋` -/

private theorem part2_circle_dimension_leak :
    (∀ n (x : circleChainComplex.obj n),
        ∃ u ∈ upperArcSub.sub n, ∃ v ∈ lowerArcSub.sub n, u + v = x) ∧
      (∀ x : Homology (subcomplexToChain upperArcSub) 1, x = 0) ∧
      (∀ x : Homology (subcomplexToChain lowerArcSub) 1, x = 0) ∧
      (∀ x : Homology (subcomplexToChain (subcomplexInter upperArcSub lowerArcSub)) 1, x = 0) ∧
      Nonempty (Homology circleChainComplex 1 ≃+ Int) ∧
      Nonempty ((mvAlpha upperArcSub lowerArcSub 0).ker ≃+ Int) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Covering: upperArcSub + lowerArcSub = circleChainComplex
    intro n x
    cases n with
    | zero => exact ⟨x, trivial, 0, trivial, add_zero x⟩
    | succ k =>
      cases k with
      | zero =>
        refine ⟨(x.1, 0), rfl, (0, x.2), rfl, ?_⟩
        exact Prod.ext (Int.add_zero x.1) (Int.zero_add x.2)
      | succ _ => exact ⟨PUnit.unit, trivial, PUnit.unit, trivial, rfl⟩
  · -- H₁(I₊) = 0
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      have h2 : z.1.1.2 = 0 := z.1.2
      have hsum : -(z.1.1.1 + z.1.1.2) = 0 := congrArg Prod.fst (congrArg Subtype.val z.2)
      have h1 : z.1.1.1 = 0 := by omega
      have hz0 : z = 0 := Subtype.ext (Subtype.ext (Prod.ext h1 h2))
      rw [hz0]; rfl
  · -- H₁(I₋) = 0
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      have h1 : z.1.1.1 = 0 := z.1.2
      have hsum : -(z.1.1.1 + z.1.1.2) = 0 := congrArg Prod.fst (congrArg Subtype.val z.2)
      have h2 : z.1.1.2 = 0 := by omega
      have hz0 : z = 0 := Subtype.ext (Subtype.ext (Prod.ext h1 h2))
      rw [hz0]; rfl
  · -- H₁(S⁰) = 0
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      have h2 : z.1.1.2 = 0 := z.1.2.1
      have h1 : z.1.1.1 = 0 := z.1.2.2
      have hz0 : z = 0 := Subtype.ext (Subtype.ext (Prod.ext h1 h2))
      rw [hz0]; rfl
  · -- H₁(S¹) ≃+ ℤ
    let toZ : Homology circleChainComplex 1 →+ Int :=
      QuotientAddGroup.lift
        ((boundaries circleChainComplex 1).addSubgroupOf (cycles circleChainComplex 1))
        { toFun := fun z => z.1.1
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
        (by
          intro z hz
          rcases hz with ⟨_, hw⟩
          have hz0 : z.1 = (0, 0) := hw.symm
          exact congrArg Prod.fst hz0)
    let fromZ : Int → Homology circleChainComplex 1 := fun k =>
      QuotientAddGroup.mk ⟨(k, -k), Prod.ext (by show -(k + -k) = 0; omega)
        (by show k + -k = 0; omega)⟩
    refine ⟨{
      toFun := toZ
      invFun := fromZ
      left_inv := fun x => by
        induction x using QuotientAddGroup.induction_on with
        | H z =>
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk z
          congr 1
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · have hsum : z.1.1 + z.1.2 = 0 := congrArg Prod.snd z.2
            show -z.1.1 = z.1.2
            omega
      right_inv := fun _ => rfl
      map_add' := toZ.map_add
    }⟩
  · -- ker(α₀ : H₀(S⁰) → H₀(I₊) × H₀(I₋)) ≃+ ℤ
    have hker_iff : ∀ (p : Int × Int),
        (QuotientAddGroup.mk ⟨⟨p, trivial, trivial⟩, trivial⟩ :
          Homology (subcomplexToChain (subcomplexInter upperArcSub lowerArcSub)) 0) ∈
          (mvAlpha upperArcSub lowerArcSub 0).ker ↔ p.1 + p.2 = 0 := by
      intro p
      show mvAlpha upperArcSub lowerArcSub 0 _ = 0 ↔ p.1 + p.2 = 0
      constructor
      · intro hα
        have hL : inducedHomologyMap (interInclLeft upperArcSub lowerArcSub) 0
            (QuotientAddGroup.mk ⟨⟨p, trivial, trivial⟩, trivial⟩) = 0 :=
          congrArg Prod.fst hα
        rw [inducedHomologyMap_mk] at hL
        have hL' : (QuotientAddGroup.mk ⟨⟨p, trivial⟩, trivial⟩ :
            Homology (subcomplexToChain upperArcSub) 0) = 0 := hL
        rw [homology_mk_eq_zero_iff] at hL'
        rcases hL' with ⟨e, he⟩
        have h1 : -(e.1.1 + e.1.2) = p.1 := congrArg Prod.fst (congrArg Subtype.val he)
        have h2 : e.1.1 + e.1.2 = p.2 := congrArg Prod.snd (congrArg Subtype.val he)
        omega
      · intro hsum
        apply Prod.ext
        · change inducedHomologyMap (interInclLeft upperArcSub lowerArcSub) 0
              (QuotientAddGroup.mk ⟨⟨p, trivial, trivial⟩, trivial⟩) = 0
          rw [inducedHomologyMap_mk]
          change (QuotientAddGroup.mk ⟨⟨p, trivial⟩, trivial⟩ :
            Homology (subcomplexToChain upperArcSub) 0) = 0
          rw [homology_mk_eq_zero_iff]
          refine ⟨⟨(p.2, 0), rfl⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · show -(p.2 + 0) = p.1; omega
          · show p.2 + 0 = p.2; omega
        · change -(inducedHomologyMap (interInclRight upperArcSub lowerArcSub) 0
              (QuotientAddGroup.mk ⟨⟨p, trivial, trivial⟩, trivial⟩)) = 0
          rw [neg_eq_zero, inducedHomologyMap_mk]
          change (QuotientAddGroup.mk ⟨⟨p, trivial⟩, trivial⟩ :
            Homology (subcomplexToChain lowerArcSub) 0) = 0
          rw [homology_mk_eq_zero_iff]
          refine ⟨⟨(0, p.2), rfl⟩, ?_⟩
          apply Subtype.ext
          apply Prod.ext
          · show -(0 + p.2) = p.1; omega
          · show 0 + p.2 = p.2; omega
    let h0ToZ : Homology (subcomplexToChain (subcomplexInter upperArcSub lowerArcSub)) 0 →+ Int :=
      QuotientAddGroup.lift _
        { toFun := fun z => z.1.1.1
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
        (by
          intro z hz
          rcases hz with ⟨e, he⟩
          have he1 : e.1.2 = 0 := e.2.1
          have he2 : e.1.1 = 0 := e.2.2
          have hp1 : -(e.1.1 + e.1.2) = z.1.1.1 := congrArg Prod.fst (congrArg Subtype.val he)
          rw [he2, he1] at hp1
          exact hp1.symm)
    let toZ : (mvAlpha upperArcSub lowerArcSub 0).ker →+ Int :=
      h0ToZ.comp (mvAlpha upperArcSub lowerArcSub 0).ker.subtype
    let fromZ : Int → (mvAlpha upperArcSub lowerArcSub 0).ker := fun k =>
      ⟨QuotientAddGroup.mk ⟨⟨(k, -k), trivial, trivial⟩, trivial⟩,
        (hker_iff (k, -k)).mpr (by dsimp; omega)⟩
    refine ⟨{
      toFun := toZ
      invFun := fromZ
      left_inv := fun ⟨xval, hxker⟩ => by
        apply Subtype.ext
        induction xval using QuotientAddGroup.induction_on with
        | H z =>
          have hsum : z.1.1.1 + z.1.1.2 = 0 := (hker_iff z.1.1).mp hxker
          change QuotientAddGroup.mk _ = QuotientAddGroup.mk z
          congr 1
          apply Subtype.ext
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · show -z.1.1.1 = z.1.1.2; omega
      right_inv := fun _ => rfl
      map_add' := toZ.map_add
    }⟩

/-! ## Section 3: Groupoid Seifert-van Kampen on `S¹ = I₊ ∪_{S⁰} I₋` -/

private def gpdNatPow {G : SmallGroupoid} {a : G.Obj} (γ : G.Hom a a) : Nat → G.Hom a a
  | 0 => G.id a
  | n + 1 => G.comp (gpdNatPow γ n) γ

private lemma gpdNatPow_succ_left {G : SmallGroupoid} {a : G.Obj} (γ : G.Hom a a) (n : Nat) :
    gpdNatPow γ (n + 1) = G.comp γ (gpdNatPow γ n) := by
  induction n with
  | zero =>
    show G.comp (G.id a) γ = G.comp γ (G.id a)
    rw [G.id_comp, G.comp_id]
  | succ k ih =>
    calc gpdNatPow γ (k + 2)
        = G.comp (gpdNatPow γ (k + 1)) γ := rfl
      _ = G.comp (G.comp γ (gpdNatPow γ k)) γ := by rw [ih]
      _ = G.comp γ (G.comp (gpdNatPow γ k) γ) := G.comp_assoc _ _ _
      _ = G.comp γ (gpdNatPow γ (k + 1)) := rfl

private def gpdIntPow {G : SmallGroupoid} {a : G.Obj} (γ : G.Hom a a) : Int → G.Hom a a
  | Int.ofNat n => gpdNatPow γ n
  | Int.negSucc n => gpdNatPow (G.inv γ) (n + 1)

private lemma gpdIntPow_add_one {G : SmallGroupoid} {a : G.Obj} (γ : G.Hom a a) (k : Int) :
    gpdIntPow γ (k + 1) = G.comp γ (gpdIntPow γ k) := by
  cases k with
  | ofNat n =>
    exact gpdNatPow_succ_left γ n
  | negSucc n =>
    cases n with
    | zero =>
      show G.id a = G.comp γ (G.comp (G.id a) (G.inv γ))
      rw [G.id_comp, G.comp_inv]
    | succ m =>
      show gpdNatPow (G.inv γ) (m + 1) = G.comp γ (gpdNatPow (G.inv γ) (m + 2))
      rw [gpdNatPow_succ_left (G.inv γ) (m + 1), ← G.comp_assoc, G.comp_inv, G.id_comp]

private lemma gpdIntPow_sub_one {G : SmallGroupoid} {a : G.Obj} (γ : G.Hom a a) (k : Int) :
    gpdIntPow γ (k - 1) = G.comp (G.inv γ) (gpdIntPow γ k) := by
  have h := gpdIntPow_add_one γ (k - 1)
  rw [Int.sub_add_cancel] at h
  calc gpdIntPow γ (k - 1)
      = G.comp (G.id a) (gpdIntPow γ (k - 1)) := (G.id_comp _).symm
    _ = G.comp (G.comp (G.inv γ) γ) (gpdIntPow γ (k - 1)) := by rw [G.inv_comp]
    _ = G.comp (G.inv γ) (G.comp γ (gpdIntPow γ (k - 1))) := G.comp_assoc _ _ _
    _ = G.comp (G.inv γ) (gpdIntPow γ k) := by rw [← h]

private lemma gpdIntPow_add {G : SmallGroupoid} {a : G.Obj} (γ : G.Hom a a) (m n : Int) :
    gpdIntPow γ (m + n) = G.comp (gpdIntPow γ n) (gpdIntPow γ m) := by
  induction n using Int.induction_on with
  | zero =>
    rw [Int.add_zero]
    exact (G.id_comp _).symm
  | succ k ih =>
    rw [← Int.add_assoc, gpdIntPow_add_one, gpdIntPow_add_one, ih, G.comp_assoc]
  | pred k ih =>
    rw [← Int.add_sub_assoc, gpdIntPow_sub_one, gpdIntPow_sub_one, ih, G.comp_assoc]

private lemma gpd_functor_ext {G H : SmallGroupoid} {F₁ F₂ : GroupoidFunctor G H}
    (hobj : F₁.mapObj = F₂.mapObj)
    (hhom : ∀ x y (f : G.Hom x y),
      F₁.mapHom f = hobj ▸ F₂.mapHom f) :
    F₁ = F₂ := by
  cases F₁ with
  | mk mo₁ mh₁ mi₁ mc₁ =>
    cases F₂ with
    | mk mo₂ mh₂ mi₂ mc₂ =>
      dsimp only at hobj hhom
      subst hobj
      have hmh : @mh₁ = @mh₂ := by
        funext x y f
        exact hhom x y f
      subst hmh
      rfl

private lemma gpd_functor_map_inv {G H : SmallGroupoid} (F : GroupoidFunctor G H)
    {x y : G.Obj} (f : G.Hom x y) :
    F.mapHom (G.inv f) = H.inv (F.mapHom f) := by
  calc F.mapHom (G.inv f)
      = H.comp (F.mapHom (G.inv f)) (H.id (F.mapObj y)) := (H.comp_id _).symm
    _ = H.comp (F.mapHom (G.inv f)) (H.comp (F.mapHom f) (H.inv (F.mapHom f))) := by
          rw [H.comp_inv]
    _ = H.comp (H.comp (F.mapHom (G.inv f)) (F.mapHom f)) (H.inv (F.mapHom f)) :=
          (H.comp_assoc _ _ _).symm
    _ = H.comp (F.mapHom (G.comp (G.inv f) f)) (H.inv (F.mapHom f)) := by
          rw [F.map_comp]
    _ = H.comp (H.id (F.mapObj x)) (H.inv (F.mapHom f)) := by
          rw [G.inv_comp, F.map_id]
    _ = H.inv (F.mapHom f) := H.id_comp _

private lemma gpd_functor_eq_of_eq_on_arc {G : SmallGroupoid}
    (F : GroupoidFunctor circleGpd G)
    (γ : G.Hom (F.mapObj false) (F.mapObj false))
    (hγ : F.mapHom (x := false) (y := false) (1 : Int) = γ) :
    ∀ n : Int, F.mapHom (x := false) (y := false) n = gpdIntPow γ n := by
  intro n
  induction n using Int.induction_on with
  | zero =>
    exact F.map_id false
  | succ k ih =>
    have hcomp : F.mapHom (x := false) (y := false) ((k : Int) + 1) =
        G.comp (F.mapHom (x := false) (y := false) (1 : Int)) (F.mapHom (x := false) (y := false) (k : Int)) :=
      F.map_comp (x := false) (y := false) (z := false) (1 : Int) (k : Int)
    exact hcomp.trans (by rw [hγ, ih, gpdIntPow_add_one])
  | pred k ih =>
    have hneg1 : F.mapHom (x := false) (y := false) (-1 : Int) = G.inv γ := by
      have hi := gpd_functor_map_inv F (x := false) (y := false) (1 : Int)
      rw [hγ] at hi
      exact hi
    have hcomp : F.mapHom (x := false) (y := false) (-(k : Int) - 1) =
        G.comp (F.mapHom (x := false) (y := false) (-1 : Int)) (F.mapHom (x := false) (y := false) (-(k : Int))) :=
      F.map_comp (x := false) (y := false) (z := false) (-1 : Int) (-(k : Int))
    exact hcomp.trans (by rw [hneg1, ih, gpdIntPow_sub_one])

private lemma gpd_functor_eq_hom {G H : SmallGroupoid} {mo : G.Obj → H.Obj}
    {mh₁ mh₂ : ∀ {x y : G.Obj}, G.Hom x y → H.Hom (mo x) (mo y)}
    {mi₁ mi₂ mc₁ mc₂}
    (h : (⟨mo, @mh₁, mi₁, mc₁⟩ : GroupoidFunctor G H) = ⟨mo, @mh₂, mi₂, mc₂⟩)
    {x y : G.Obj} (f : G.Hom x y) : mh₁ f = mh₂ f := by
  cases h; rfl

private theorem part3_groupoid_svk :
    inclUpperArc.comp inclS0ToArc = inclLowerArc.comp inclS0ToArc ∧
      ∀ (G : SmallGroupoid)
        (F₁ F₂ : GroupoidFunctor indiscreteTwoGpd G),
        F₁.comp inclS0ToArc = F₂.comp inclS0ToArc →
        ∃! F : GroupoidFunctor circleGpd G,
          F.comp inclUpperArc = F₁ ∧ F.comp inclLowerArc = F₂ := by
  constructor
  · refine gpd_functor_ext rfl ?_
    intro x y f
    rcases f with ⟨rfl⟩
    exact (Int.sub_self (arcPotential x)).symm
  · intro G F₁ F₂ hcompat
    have hobj : F₁.mapObj = F₂.mapObj := congrArg (fun (K : GroupoidFunctor discreteTwoGpd G) => K.mapObj) hcompat
    -- Cast F₂'s object function to match F₁'s
    cases F₁ with
    | mk mo₁ mh₁ mi₁ mc₁ =>
      cases F₂ with
      | mk mo₂ mh₂ mi₂ mc₂ =>
        dsimp only [GroupoidFunctor.comp, inclS0ToArc] at hobj
        subst hobj
        let F₁ : GroupoidFunctor indiscreteTwoGpd G := ⟨mo₁, mh₁, mi₁, mc₁⟩
        let F₂ : GroupoidFunctor indiscreteTwoGpd G := ⟨mo₁, mh₂, mi₂, mc₂⟩
        let toF : ∀ x : Bool, G.Hom (mo₁ false) (mo₁ x)
          | false => G.id (mo₁ false)
          | true => mh₁ PUnit.unit
        have htoF_comp : ∀ x y : Bool,
            mh₁ (x := x) (y := y) PUnit.unit = G.comp (toF y) (G.inv (toF x)) := by
          intro x y
          cases x <;> cases y
          · change mh₁ (indiscreteTwoGpd.id false) = G.comp (G.id _) (G.inv (G.id _))
            rw [mi₁ false]
            have hinv_id : G.inv (G.id (mo₁ false)) = G.id (mo₁ false) := by
              calc G.inv (G.id (mo₁ false))
                  = G.comp (G.inv (G.id (mo₁ false))) (G.id (mo₁ false)) := (G.comp_id _).symm
                _ = G.id (mo₁ false) := G.inv_comp _
            rw [hinv_id, G.id_comp]
          · show mh₁ PUnit.unit = G.comp (mh₁ PUnit.unit) (G.inv (G.id _))
            have hinv_id : G.inv (G.id (mo₁ false)) = G.id (mo₁ false) := by
              calc G.inv (G.id (mo₁ false))
                  = G.comp (G.inv (G.id (mo₁ false))) (G.id (mo₁ false)) := (G.comp_id _).symm
                _ = G.id (mo₁ false) := G.inv_comp _
            rw [hinv_id, G.comp_id]
          · show mh₁ (x := true) (y := false) PUnit.unit = G.comp (G.id _) (G.inv (mh₁ PUnit.unit))
            rw [G.id_comp]
            exact gpd_functor_map_inv F₁ (x := false) (y := true) PUnit.unit
          · change mh₁ (indiscreteTwoGpd.id true) =
              G.comp (mh₁ PUnit.unit) (G.inv (mh₁ PUnit.unit))
            rw [mi₁ true, G.comp_inv]
        let u : G.Hom (mo₁ false) (mo₁ true) := mh₁ PUnit.unit
        let v : G.Hom (mo₁ false) (mo₁ true) := mh₂ PUnit.unit
        let γ : G.Hom (mo₁ false) (mo₁ false) := G.comp (G.inv u) v
        let F : GroupoidFunctor circleGpd G :=
          { mapObj := mo₁
            mapHom := fun {x y} n => G.comp (toF y) (G.comp (gpdIntPow γ n) (G.inv (toF x)))
            map_id := fun x => by
              show G.comp (toF x) (G.comp (G.id _) (G.inv (toF x))) = G.id (mo₁ x)
              rw [G.id_comp, G.comp_inv]
            map_comp := fun {x y z} g f => by
              let f' : Int := f
              let g' : Int := g
              show G.comp (toF z) (G.comp (gpdIntPow γ (f' + g')) (G.inv (toF x))) =
                G.comp (G.comp (toF z) (G.comp (gpdIntPow γ g') (G.inv (toF y))))
                  (G.comp (toF y) (G.comp (gpdIntPow γ f') (G.inv (toF x))))
              rw [gpdIntPow_add]
              simp only [G.comp_assoc]
              congr 1
              rw [← G.comp_assoc (G.inv (toF y)) (toF y), G.inv_comp, G.id_comp] }
        have hF₁ : F.comp inclUpperArc = F₁ := by
          refine gpd_functor_ext rfl ?_
          intro x y _
          show G.comp (toF y) (G.comp (G.id _) (G.inv (toF x))) = mh₁ PUnit.unit
          exact (congrArg (G.comp (toF y)) (G.id_comp _)).trans (htoF_comp x y).symm
        have hF₂ : F.comp inclLowerArc = F₂ := by
          refine gpd_functor_ext rfl ?_
          intro x y _
          cases x <;> cases y
          · show G.comp (toF false) (G.comp (G.id _) (G.inv (toF false))) = mh₂ (indiscreteTwoGpd.id false)
            rw [G.id_comp, G.comp_inv, mi₂ false]
          · show G.comp u (G.comp (gpdIntPow γ 1) (G.inv (G.id _))) = v
            have hinv_id : G.inv (G.id (mo₁ false)) = G.id (mo₁ false) := by
              calc G.inv (G.id (mo₁ false))
                  = G.comp (G.inv (G.id (mo₁ false))) (G.id (mo₁ false)) := (G.comp_id _).symm
                _ = G.id (mo₁ false) := G.inv_comp _
            have hγ1 : gpdIntPow γ 1 = γ := G.id_comp γ
            rw [hinv_id, G.comp_id, hγ1]
            show G.comp u (G.comp (G.inv u) v) = v
            rw [← G.comp_assoc, G.comp_inv, G.id_comp]
          · show G.comp (G.id _) (G.comp (gpdIntPow γ (-1)) (G.inv u)) = mh₂ PUnit.unit
            have hγm1 : gpdIntPow γ (-1) = G.inv γ := G.id_comp (G.inv γ)
            have hv_inv : mh₂ (x := true) (y := false) PUnit.unit = G.inv v :=
              gpd_functor_map_inv F₂ (x := false) (y := true) PUnit.unit
            rw [G.id_comp, hγm1, hv_inv]
            have hinvγ : G.comp (G.inv γ) (G.inv u) = G.inv v := by
              calc G.comp (G.inv γ) (G.inv u)
                  = G.comp (G.comp (G.inv γ) (G.inv u)) (G.id (mo₁ true)) := (G.comp_id _).symm
                _ = G.comp (G.comp (G.inv γ) (G.inv u)) (G.comp v (G.inv v)) := by rw [G.comp_inv]
                _ = G.comp (G.inv γ) (G.comp (G.inv u) (G.comp v (G.inv v))) := G.comp_assoc _ _ _
                _ = G.comp (G.inv γ) (G.comp (G.comp (G.inv u) v) (G.inv v)) := by rw [G.comp_assoc]
                _ = G.comp (G.comp (G.inv γ) γ) (G.inv v) := (G.comp_assoc _ _ _).symm
                _ = G.inv v := by rw [G.inv_comp, G.id_comp]
            exact hinvγ
          · show G.comp u (G.comp (G.id _) (G.inv u)) = mh₂ (indiscreteTwoGpd.id true)
            rw [G.id_comp, G.comp_inv, mi₂ true]
        refine ⟨F, ⟨hF₁, hF₂⟩, ?_⟩
        intro F' ⟨hF'₁, hF'₂⟩
        have hobj' : mo₁ = F'.mapObj := (congrArg (fun (K : GroupoidFunctor indiscreteTwoGpd G) => K.mapObj) hF'₁).symm
        cases F' with
        | mk mo' mh' mi' mc' =>
          dsimp only [GroupoidFunctor.comp, inclUpperArc] at hobj'
          subst hobj'
          let F' : GroupoidFunctor circleGpd G := ⟨mo₁, mh', mi', mc'⟩
          have h0 : ∀ x y : Bool, mh' (x := x) (y := y) (0 : Int) = mh₁ PUnit.unit := by
            intro x y
            exact gpd_functor_eq_hom hF'₁ (x := x) (y := y) PUnit.unit
          have h1 : mh' (x := false) (y := true) (1 : Int) = v :=
            gpd_functor_eq_hom hF'₂ (x := false) (y := true) PUnit.unit
          have htoF' : ∀ x : Bool, mh' (x := false) (y := x) (0 : Int) = toF x := by
            intro x
            cases x
            · exact mi' false
            · exact h0 false true
          have htoF'_inv : ∀ x : Bool, mh' (x := x) (y := false) (0 : Int) = G.inv (toF x) := by
            intro x
            have hi : mh' (x := x) (y := false) (0 : Int) =
                G.inv (mh' (x := false) (y := x) (0 : Int)) :=
              gpd_functor_map_inv F' (x := false) (y := x) (0 : Int)
            exact hi.trans (congrArg G.inv (htoF' x))
          have hloop1 : mh' (x := false) (y := false) (1 : Int) = γ := by
            have hc : mh' (x := false) (y := false) ((1 : Int) + (0 : Int)) =
                G.comp (mh' (x := true) (y := false) (0 : Int))
                  (mh' (x := false) (y := true) (1 : Int)) :=
              mc' (x := false) (y := true) (z := false) (0 : Int) (1 : Int)
            rw [Int.add_zero] at hc
            exact hc.trans (by rw [h1, htoF'_inv true])
          have hloop : ∀ n : Int, mh' (x := false) (y := false) n = gpdIntPow γ n :=
            gpd_functor_eq_of_eq_on_arc F' γ hloop1
          refine gpd_functor_ext rfl ?_
          intro x y n
          let n' : Int := n
          have hdecomp : mh' (x := x) (y := y) (((0 : Int) + n') + (0 : Int)) =
              G.comp (mh' (x := false) (y := y) (0 : Int))
                (G.comp (mh' (x := false) (y := false) n') (mh' (x := x) (y := false) (0 : Int))) := by
            have hc1 : mh' (x := x) (y := y) (((0 : Int) + n') + (0 : Int)) =
                G.comp (mh' (x := false) (y := y) (0 : Int))
                  (mh' (x := x) (y := false) ((0 : Int) + n')) :=
              mc' (x := x) (y := false) (z := y) (0 : Int) ((0 : Int) + n')
            have hc2 : mh' (x := x) (y := false) ((0 : Int) + n') =
                G.comp (mh' (x := false) (y := false) n')
                  (mh' (x := x) (y := false) (0 : Int)) :=
              mc' (x := x) (y := false) (z := false) n' (0 : Int)
            exact hc1.trans (congrArg (G.comp _) hc2)
          rw [Int.zero_add, Int.add_zero] at hdecomp
          exact hdecomp.trans (by rw [htoF' y, htoF'_inv x, hloop n'])

/-! ## Section 4: Failure of Homotopy Excision on `(C₂ ↪ S₃, 1)` vs. Abelianization -/

private theorem part4_homotopy_excision_failure :
    (∀ (Q : Type) [Group Q] (φ : S3 →* Q),
        (∀ b : C2, φ (c2ToS3 b) = 1) → ∀ g : S3, φ g = 1) ∧
      (∀ (Pi2UW Pi2XV : Type) [Group Pi2UW] [Group Pi2XV]
        (δ₁ : Pi2UW →* C2) (δ₂ : Pi2XV →* S3) (e : Pi2UW →* Pi2XV),
        Function.Surjective δ₂ →
        (∀ x, δ₂ (e x) = c2ToS3 (δ₁ x)) →
        ¬ Function.Surjective e) ∧
      (∀ (A : Type) [CommGroup A],
        Function.Bijective (fun φ : S3 →* A => φ.comp c2ToS3)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 4a: 1 *_{C₂} S₃ = 1 (normal closure of C₂ in S₃ is all of S₃)
    intro Q _ φ hkill g
    have ht0 : φ ⟨.r0, true⟩ = 1 := hkill ⟨true⟩
    have hconj : (⟨.r1, false⟩ : S3) * ⟨.r0, true⟩ * (⟨.r1, false⟩ : S3)⁻¹ = ⟨.r2, true⟩ := rfl
    have ht2 : φ ⟨.r2, true⟩ = 1 := by
      rw [← hconj, map_mul, map_mul, ht0, mul_one, ← map_mul, mul_inv_cancel, map_one]
    have hr2_eq : (⟨.r2, true⟩ : S3) * ⟨.r0, true⟩ = ⟨.r2, false⟩ := rfl
    have hr2 : φ ⟨.r2, false⟩ = 1 := by
      rw [← hr2_eq, map_mul, ht2, ht0, mul_one]
    have hr1_eq : (⟨.r2, false⟩ : S3) * ⟨.r2, false⟩ = ⟨.r1, false⟩ := rfl
    have hr1 : φ ⟨.r1, false⟩ = 1 := by
      rw [← hr1_eq, map_mul, hr2, mul_one]
    have ht1_eq : (⟨.r1, false⟩ : S3) * ⟨.r0, true⟩ = ⟨.r1, true⟩ := rfl
    have ht1 : φ ⟨.r1, true⟩ = 1 := by
      rw [← ht1_eq, map_mul, hr1, ht0, mul_one]
    rcases g with ⟨r, s⟩
    cases r <;> cases s
    · exact map_one φ
    · exact ht0
    · exact hr1
    · exact ht1
    · exact hr2
    · exact ht2
  · -- Part 4b: Failure of homotopy excision e : π₂(U, W) → π₂(X, V)
    intro Pi2UW Pi2XV _ _ δ₁ δ₂ e hsurj₂ hnat hsurj_e
    rcases hsurj₂ ⟨.r1, false⟩ with ⟨y, hy⟩
    rcases hsurj_e y with ⟨x, hx⟩
    have h := hnat x
    rw [hx, hy] at h
    have hrot : Rot3.r1 = Rot3.r0 := congrArg S3.rot h
    exact Rot3.noConfusion hrot
  · -- Part 4c: Abelianization isomorphism (S3 →* A) ≃ (C2 →* A)
    intro A _
    have hrot_one : ∀ (φ : S3 →* A), φ ⟨.r1, false⟩ = 1 := by
      intro φ
      have hconj : (⟨.r0, true⟩ : S3) * ⟨.r1, false⟩ * ⟨.r0, true⟩ = ⟨.r2, false⟩ := rfl
      have hsq : (⟨.r0, true⟩ : S3) * ⟨.r0, true⟩ = 1 := rfl
      have heq12 : φ ⟨.r2, false⟩ = φ ⟨.r1, false⟩ := by
        calc φ ⟨.r2, false⟩
            = φ (⟨.r0, true⟩ * ⟨.r1, false⟩ * ⟨.r0, true⟩) := by rw [hconj]
          _ = φ ⟨.r0, true⟩ * φ ⟨.r1, false⟩ * φ ⟨.r0, true⟩ := by rw [map_mul, map_mul]
          _ = φ ⟨.r1, false⟩ * (φ ⟨.r0, true⟩ * φ ⟨.r0, true⟩) := by
                rw [mul_comm (φ ⟨.r0, true⟩) (φ ⟨.r1, false⟩), mul_assoc]
          _ = φ ⟨.r1, false⟩ * φ (⟨.r0, true⟩ * ⟨.r0, true⟩) := by rw [← map_mul]
          _ = φ ⟨.r1, false⟩ := by rw [hsq, map_one, mul_one]
      have hsq1 : (⟨.r1, false⟩ : S3) * ⟨.r1, false⟩ = ⟨.r2, false⟩ := rfl
      have h1 : φ ⟨.r1, false⟩ * φ ⟨.r1, false⟩ = φ ⟨.r1, false⟩ := by
        calc φ ⟨.r1, false⟩ * φ ⟨.r1, false⟩
            = φ (⟨.r1, false⟩ * ⟨.r1, false⟩) := (map_mul φ _ _).symm
          _ = φ ⟨.r2, false⟩ := by rw [hsq1]
          _ = φ ⟨.r1, false⟩ := heq12
      exact mul_right_cancel (by rw [h1, one_mul])
    have hval : ∀ (φ : S3 →* A) (g : S3), φ g = φ (c2ToS3 ⟨g.refl⟩) := by
      intro φ g
      have hr1 : φ ⟨.r1, false⟩ = 1 := hrot_one φ
      have hr2 : φ ⟨.r2, false⟩ = 1 := by
        have hsq : (⟨.r1, false⟩ : S3) * ⟨.r1, false⟩ = ⟨.r2, false⟩ := rfl
        rw [← hsq, map_mul, hr1, mul_one]
      rcases g with ⟨r, s⟩
      cases r
      · rfl
      · have heq : (⟨.r1, false⟩ : S3) * ⟨.r0, s⟩ = ⟨.r1, s⟩ := by cases s <;> rfl
        calc φ ⟨.r1, s⟩ = φ (⟨.r1, false⟩ * ⟨.r0, s⟩) := by rw [heq]
          _ = φ ⟨.r1, false⟩ * φ ⟨.r0, s⟩ := map_mul φ _ _
          _ = φ ⟨.r0, s⟩ := by rw [hr1, one_mul]
      · have heq : (⟨.r2, false⟩ : S3) * ⟨.r0, s⟩ = ⟨.r2, s⟩ := by cases s <;> rfl
        calc φ ⟨.r2, s⟩ = φ (⟨.r2, false⟩ * ⟨.r0, s⟩) := by rw [heq]
          _ = φ ⟨.r2, false⟩ * φ ⟨.r0, s⟩ := map_mul φ _ _
          _ = φ ⟨.r0, s⟩ := by rw [hr2, one_mul]
    constructor
    · -- Injectivity
      intro φ₁ φ₂ hcomp
      ext g
      rw [hval φ₁ g, hval φ₂ g]
      exact DFunLike.congr_fun hcomp ⟨g.refl⟩
    · -- Surjectivity
      intro ψ
      refine ⟨{
        toFun := fun g => ψ ⟨g.refl⟩
        map_one' := ψ.map_one
        map_mul' := fun a b => ψ.map_mul ⟨a.refl⟩ ⟨b.refl⟩
      }, ?_⟩
      ext b; rfl

end OMA.S_mo_199779.Proof

theorem OMA.solution : type_of% @OMA.S_mo_199779.main :=
  ⟨OMA.S_mo_199779.Proof.part1_mayer_vietoris,
   OMA.S_mo_199779.Proof.part2_circle_dimension_leak,
   OMA.S_mo_199779.Proof.part3_groupoid_svk,
   OMA.S_mo_199779.Proof.part4_homotopy_excision_failure⟩
