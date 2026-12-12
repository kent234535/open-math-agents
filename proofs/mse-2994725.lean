import OMAStatements.S_mse_2994725

namespace OMA.S_mse_2994725

open CategoryTheory CategoryTheory.Limits

universe u

private theorem groupZero_apply {X Y : GrpCat.{u}} (x : X) :
    (0 : X ⟶ Y) x = 1 :=
  rfl

private theorem groupEpi {X Y : GrpCat.{u}} (q : X ⟶ Y)
    (hq : Function.Surjective q) : Epi q := by
  constructor
  intro Z f g h
  apply GrpCat.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  exact congrArg (fun m : X ⟶ Z => m x) h

private theorem algebraicKernel {X Q : GrpCat.{u}} (q : X ⟶ Q) :
    IsKernelInclusion (GrpCat.ofHom q.hom.ker.subtype) q := by
  let i := GrpCat.ofHom q.hom.ker.subtype
  have w : i ≫ q = 0 := by
    apply GrpCat.ext
    intro x
    rw [groupZero_apply]
    exact x.property
  refine ⟨w, ⟨KernelFork.IsLimit.ofι i w ?_ ?_ ?_⟩⟩
  · intro W g hg
    refine GrpCat.ofHom (g.hom.codRestrict q.hom.ker ?_)
    intro x
    change (g ≫ q) x = 1
    rw [hg, groupZero_apply]
  · intro W g hg
    apply GrpCat.ext
    intro x
    rfl
  · intro W g hg m hm
    apply GrpCat.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun a : W ⟶ X => a x) hm

private noncomputable def kernelEquiv {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q}
    (hi : IsKernelInclusion i q) : K ≃* q.hom.ker := by
  classical
  let w := hi.choose
  let firstLimit := (hi.choose_spec).some
  let standard := algebraicKernel q
  let secondLimit := standard.choose_spec.some
  exact (firstLimit.conePointUniqueUpToIso secondLimit).groupIsoToMulEquiv

private theorem quotient_comm {Q : GrpCat.{u}} (h : AbelianQuotient Q) :
    ∀ x y : Q, x * y = y * x := by
  obtain ⟨A, ⟨e⟩⟩ := h
  let m := e.groupIsoToMulEquiv
  intro x y
  apply m.symm.injective
  rw [map_mul, map_mul]
  have hc (a b : A) : a * b = b * a := mul_comm a b
  exact hc (m.symm x) (m.symm y)

private theorem abelianQuotient_of_commGroup (A : Type u) [CommGroup A] :
    AbelianQuotient (GrpCat.of A) :=
  ⟨CommGrpCat.of A, ⟨Iso.refl _⟩⟩

private theorem finite_hom_iff (X : GrpCat.{u}) : Finite (GroupProbe ⟶ X) ↔ Finite X := by
  let e : (GroupProbe ⟶ X) ≃ X :=
    { toFun := fun f => f (FreeGroup.of PUnit.unit)
      invFun := fun x => GrpCat.ofHom (FreeGroup.lift fun _ : PUnit.{u + 1} => x)
      left_inv := by
        intro f
        apply GrpCat.hom_ext
        apply FreeGroup.ext_hom
        intro a
        cases a
        simp
      right_inv := by
        intro x
        simp }
  exact ⟨fun _ => Finite.of_surjective e e.surjective,
    fun _ => Finite.of_injective e e.injective⟩

private theorem groupSolvable_of_categorical {X : GrpCat.{u}}
    (h : CategoricalSolvable AbelianQuotient X) : Group.IsSolvable X := by
  induction h with
  | zero hz =>
    let := GrpCat.subsingleton_of_isZero hz
    infer_instance
  | extension i q hi _ hQ _ ih =>
    let := ih
    let := Group.isSolvable_of_comm (quotient_comm hQ)
    let i' := q.hom.ker.subtype.comp (kernelEquiv hi).toMonoidHom
    apply Group.isSolvable_of_ker_le_range i' q.hom
    intro x hx
    obtain ⟨y, hy⟩ := (kernelEquiv hi).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

private theorem map_derivedSeries_commutator (X : GrpCat.{u}) (n : ℕ) :
    (derivedSeries (commutator X) n).map (commutator X).subtype =
      derivedSeries X (n + 1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_one,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih =>
    rw [derivedSeries_succ (commutator X) n, Subgroup.map_commutator, ih,
      derivedSeries_succ X (n + 1)]

private theorem categorical_of_derivedSeries (n : ℕ) (X : GrpCat.{u})
    (h : derivedSeries X n = ⊥) : CategoricalSolvable AbelianQuotient X := by
  induction n generalizing X with
  | zero =>
    change (⊤ : Subgroup X) = ⊥ at h
    have hone (x : X) : x = 1 :=
      Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x)
    let : Subsingleton X := ⟨fun x y => (hone x).trans (hone y).symm⟩
    exact .zero (GrpCat.isZero_of_subsingleton X)
  | succ n ih =>
    let q := GrpCat.ofHom (Abelianization.of : X →* Abelianization X)
    refine .extension _ q (algebraicKernel q)
      (groupEpi q (QuotientGroup.mk'_surjective (commutator X)))
      (abelianQuotient_of_commGroup _) ?_
    change CategoricalSolvable AbelianQuotient
      (GrpCat.of (Abelianization.of : X →* Abelianization X).ker)
    rw [Abelianization.ker_of]
    apply ih (GrpCat.of (commutator X))
    apply (Subgroup.map_eq_bot_iff_of_injective _ (commutator X).subtype_injective).mp
    rw [map_derivedSeries_commutator X n, h]

private theorem categorical_of_groupSolvable {X : GrpCat.{u}}
    (h : Group.IsSolvable X) : CategoricalSolvable AbelianQuotient X := by
  obtain ⟨n, hn⟩ := h.solvable
  exact categorical_of_derivedSeries n X hn

private theorem virtuallySolvable_iff (X : GrpCat.{u}) :
    CategoricalVirtuallySolvable AbelianQuotient GroupProbe X ↔
      ∃ H : Subgroup X, H.FiniteIndex ∧ Group.IsSolvable H := by
  constructor
  · rintro ⟨K, Q, i, q, hi, _, hf, hs⟩
    let : Finite Q := (finite_hom_iff Q).mp hf
    let : Group.IsSolvable K := groupSolvable_of_categorical hs
    exact ⟨q.hom.ker, inferInstance,
      Group.isSolvable_of_isSolvable_injective (kernelEquiv hi).symm.injective⟩
  · rintro ⟨H, hH, hs⟩
    let : H.FiniteIndex := hH
    let : Group.IsSolvable H := hs
    let N := H.normalCore
    let q := GrpCat.ofHom (QuotientGroup.mk' N)
    refine ⟨GrpCat.of q.hom.ker, GrpCat.of (X ⧸ N), _, q, algebraicKernel q,
      groupEpi q (QuotientGroup.mk'_surjective N), (finite_hom_iff _).mpr inferInstance, ?_⟩
    apply categorical_of_groupSolvable
    change Group.IsSolvable (QuotientGroup.mk' N).ker
    rw [QuotientGroup.ker_mk']
    exact Group.isSolvable_of_isSolvable_injective
      (Subgroup.inclusion_injective (H.normalCore_le : N ≤ H))

end OMA.S_mse_2994725

open OMA.S_mse_2994725

theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  exact ⟨⟨groupSolvable_of_categorical, categorical_of_groupSolvable⟩, virtuallySolvable_iff X⟩
