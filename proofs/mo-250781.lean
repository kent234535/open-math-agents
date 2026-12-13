import OMAStatements.S_mo_250781
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OMA.P_mo_250781

open OMA.S_mo_250781 TensorProduct

private lemma zhom_left_inv {k : Type} [Field k]
    {Obj : Type} {Hom : Obj → Obj → Type}
    {idHom : ∀ X, Hom X X}
    {compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z}
    {revHom : ∀ {X Y}, Hom X Y → Hom Y X}
    {ZObj : Obj → Type} [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
    {ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y}
    (hFun : IsLinearFunctor k Hom idHom compHom ZObj ZHom)
    (hCob : IsCobordismInvariant k Hom idHom compHom revHom ZObj ZHom)
    {X Y : Obj} (f : Hom X Y) :
    (ZHom (revHom f)).comp (ZHom f) = LinearMap.id := by
  calc
    (ZHom (revHom f)).comp (ZHom f)
        = ZHom (compHom f (revHom f)) := (hFun.2 f (revHom f)).symm
    _ = ZHom (idHom X) := hCob.1 f
    _ = LinearMap.id := hFun.1 X

private lemma zhom_right_inv {k : Type} [Field k]
    {Obj : Type} {Hom : Obj → Obj → Type}
    {idHom : ∀ X, Hom X X}
    {compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z}
    {revHom : ∀ {X Y}, Hom X Y → Hom Y X}
    {ZObj : Obj → Type} [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
    {ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y}
    (hFun : IsLinearFunctor k Hom idHom compHom ZObj ZHom)
    (hCob : IsCobordismInvariant k Hom idHom compHom revHom ZObj ZHom)
    {X Y : Obj} (f : Hom X Y) :
    (ZHom f).comp (ZHom (revHom f)) = LinearMap.id := by
  calc
    (ZHom f).comp (ZHom (revHom f))
        = ZHom (compHom (revHom f) f) := (hFun.2 (revHom f) f).symm
    _ = ZHom (idHom Y) := hCob.2 f
    _ = LinearMap.id := hFun.1 Y

private def zhomEquiv {k : Type} [Field k]
    {Obj : Type} {Hom : Obj → Obj → Type}
    {idHom : ∀ X, Hom X X}
    {compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z}
    {revHom : ∀ {X Y}, Hom X Y → Hom Y X}
    {ZObj : Obj → Type} [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
    {ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y}
    (hFun : IsLinearFunctor k Hom idHom compHom ZObj ZHom)
    (hCob : IsCobordismInvariant k Hom idHom compHom revHom ZObj ZHom)
    {X Y : Obj} (f : Hom X Y) :
    ZObj X ≃ₗ[k] ZObj Y :=
  LinearEquiv.ofLinearMap (ZHom f) (ZHom (revHom f))
    (zhom_right_inv hFun hCob f)
    (zhom_left_inv hFun hCob f)

private theorem part1_invertible :
    ∀ (k : Type) [Field k]
      (Obj : Type) (Hom : Obj → Obj → Type)
      (idHom : ∀ X, Hom X X)
      (compHom : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z)
      (revHom : ∀ {X Y}, Hom X Y → Hom Y X)
      (tens : Obj → Obj → Obj) (unitObj : Obj) (revObj : Obj → Obj),
      (∀ X, Hom (tens X (revObj X)) unitObj) →
      ∀ (ZObj : Obj → Type) [∀ X, AddCommGroup (ZObj X)] [∀ X, Module k (ZObj X)]
        (ZUnit : ZObj unitObj ≃ₗ[k] k),
      (∀ X Y, ZObj (tens X Y) ≃ₗ[k] TensorProduct k (ZObj X) (ZObj Y)) →
      ∀ (ZHom : ∀ {X Y}, Hom X Y → ZObj X →ₗ[k] ZObj Y),
      IsLinearFunctor k Hom idHom compHom ZObj ZHom →
      IsCobordismInvariant k Hom idHom compHom revHom ZObj ZHom →
        (∀ {X Y} (f : Hom X Y), Function.Bijective (ZHom f)) ∧
        (∀ X, Module.finrank k (ZObj X) = 1) ∧
        (∀ X, Nonempty (Hom unitObj X) → Nonempty (ZObj X ≃ₗ[k] k)) ∧
        (partitionScalar k Hom unitObj ZObj ZUnit ZHom (idHom unitObj) = 1 ∧
         (∀ w₁ w₂ : Hom unitObj unitObj,
           partitionScalar k Hom unitObj ZObj ZUnit ZHom (compHom w₁ w₂) =
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w₁ *
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w₂) ∧
         (∀ w : Hom unitObj unitObj,
           IsUnit (partitionScalar k Hom unitObj ZObj ZUnit ZHom w) ∧
           partitionScalar k Hom unitObj ZObj ZUnit ZHom (revHom w) *
             partitionScalar k Hom unitObj ZObj ZUnit ZHom w = 1)) := by
  intro k _ Obj Hom idHom compHom revHom tens unitObj revObj cylEval
    ZObj _ _ ZUnit ZTens ZHom hFun hCob
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) Every bordism induces a linear isomorphism
    intro X Y f
    exact (zhomEquiv hFun hCob f).bijective
  · -- (1b) Every state space is unconditionally 1-dimensional
    intro X
    let eEval : ZObj (tens X (revObj X)) ≃ₗ[k] ZObj unitObj :=
      zhomEquiv hFun hCob (cylEval X)
    let eProd : TensorProduct k (ZObj X) (ZObj (revObj X)) ≃ₗ[k] k :=
      (ZTens X (revObj X)).symm.trans (eEval.trans ZUnit)
    have hDim : Module.finrank k (TensorProduct k (ZObj X) (ZObj (revObj X))) =
        Module.finrank k k := eProd.finrank_eq
    rw [Module.finrank_tensorProduct, Module.finrank_self] at hDim
    exact Nat.eq_one_of_mul_eq_one_right hDim
  · -- (1c) Every null-cobordant manifold has Z(X) ≃ₗ[k] k
    intro X ⟨w⟩
    exact ⟨(zhomEquiv hFun hCob (revHom w)).trans ZUnit⟩
  · -- (1d) Partition function on closed n-manifolds
    have hId : partitionScalar k Hom unitObj ZObj ZUnit ZHom (idHom unitObj) = 1 := by
      simp [partitionScalar, hFun.1 unitObj]
    have hMul : ∀ w₁ w₂ : Hom unitObj unitObj,
        partitionScalar k Hom unitObj ZObj ZUnit ZHom (compHom w₁ w₂) =
          partitionScalar k Hom unitObj ZObj ZUnit ZHom w₁ *
          partitionScalar k Hom unitObj ZObj ZUnit ZHom w₂ := by
      intro w₁ w₂
      unfold partitionScalar
      rw [hFun.2 w₁ w₂, LinearMap.comp_apply]
      have hv : ZHom w₁ (ZUnit.symm 1) =
          (ZUnit (ZHom w₁ (ZUnit.symm 1))) • ZUnit.symm 1 := by
        apply ZUnit.injective
        rw [map_smul, ZUnit.apply_symm_apply, smul_eq_mul, mul_one]
      conv_lhs => rw [hv]
      rw [map_smul, map_smul, smul_eq_mul]
    refine ⟨hId, hMul, ?_⟩
    intro w
    have hRev : partitionScalar k Hom unitObj ZObj ZUnit ZHom (revHom w) *
        partitionScalar k Hom unitObj ZObj ZUnit ZHom w = 1 := by
      rw [← hMul (revHom w) w]
      unfold partitionScalar
      rw [hCob.2 w, hFun.1 unitObj, LinearMap.id_apply, ZUnit.apply_symm_apply]
    refine ⟨?_, hRev⟩
    rw [isUnit_iff_exists_inv]
    exact ⟨partitionScalar k Hom unitObj ZObj ZUnit ZHom (revHom w), by
      rw [mul_comm]; exact hRev⟩

private theorem part2_classification_2d :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (ε : A →ₗ[k] k),
      IsCobordismInvariant2D k A ε →
        IsCommFrobeniusCounit k A ε ∧
        Nonempty (k ≃ₐ[k] A) ∧
        (∀ a : A, algebraMap k A (ε a) = a) ∧
        (∀ c : k, ε (algebraMap k A c) = c) := by
  intro k A _ _ _ ε ⟨hId, hOne⟩
  have hRight : ∀ a : A, algebraMap k A (ε a) = a := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one]
    exact hId a
  have hLeft : ∀ c : k, ε (algebraMap k A c) = c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hOne, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, hRight, hLeft⟩
  · -- Nondegenerate Frobenius counit
    intro a ha
    have h0 : ε a = 0 := by
      have := ha 1
      rwa [mul_one] at this
    rw [← hId a, h0, zero_smul]
  · -- k ≃ₐ[k] A
    refine ⟨{
      toFun := algebraMap k A
      invFun := ε
      left_inv := hLeft
      right_inv := hRight
      map_mul' := map_mul (algebraMap k A)
      map_add' := map_add (algebraMap k A)
      commutes' := fun _ => rfl
    }⟩

private theorem part3_counterexample :
    ∀ (k : Type) [CommRing k] [Nontrivial k],
      IsCommFrobeniusCounit k (k × k) (twoPointCounit k) ∧
      ¬ ∃ ε : (k × k) →ₗ[k] k, IsCobordismInvariant2D k (k × k) ε := by
  intro k _ _
  refine ⟨?_, ?_⟩
  · -- (k × k, twoPointCounit k) is a nondegenerate commutative Frobenius k-algebra
    intro a ha
    have h1 : a.1 = 0 := by
      have := ha (1, 0)
      simpa [twoPointCounit] using this
    have h2 : a.2 = 0 := by
      have := ha (0, 1)
      simpa [twoPointCounit] using this
    exact Prod.ext h1 h2
  · -- No cobordism-invariant counit exists on k × k
    rintro ⟨ε, hId, _⟩
    have h10 := hId (1, 0)
    have hfst : ε (1, 0) = 1 := by
      have := congrArg Prod.fst h10
      simpa using this
    have hsnd : ε (1, 0) = 0 := by
      have := congrArg Prod.snd h10
      simpa using this
    exact one_ne_zero (hfst.symm.trans hsnd)

private theorem part4_trivial_2d :
    ∀ (k : Type) [CommRing k],
      IsCommFrobeniusCounit k k (LinearMap.id : k →ₗ[k] k) ∧
      IsCobordismInvariant2D k k (LinearMap.id : k →ₗ[k] k) := by
  intro k _
  refine ⟨?_, ?_, rfl⟩
  · intro a ha
    have := ha 1
    simpa using this
  · intro a
    simp

end OMA.P_mo_250781

theorem OMA.solution : type_of% @OMA.S_mo_250781.main :=
  ⟨OMA.P_mo_250781.part1_invertible,
   OMA.P_mo_250781.part2_classification_2d,
   OMA.P_mo_250781.part3_counterexample,
   OMA.P_mo_250781.part4_trivial_2d⟩
