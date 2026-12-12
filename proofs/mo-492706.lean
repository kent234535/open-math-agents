import OMAStatements.S_mo_492706
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-!
# Proof for MathOverflow #492706: $s$-Pure Exact Sequences and $s$-Flat Modules

We prove all five parts of `OMA.S_mo_492706.main`:
1. `EverySPureIsPure R → EverySFlatIsFlat R` for every commutative ring `R`.
2. Strict separation over `ℤ`: `EverySFlatIsFlat ℤ` (every `s`-flat `ℤ`-module is torsion-free,
   hence flat) and `¬ EverySPureIsPure ℤ` (witnessed by `ℤ · (2, 1) ⊆ ℤ × ZMod 2`).
3. Exact characterization of `EverySPureIsPure R` for every commutative local ring `(R, m)`:
   `EverySPureIsPure R ↔ ∃ x : R, m = Ideal.span {x} ∧ x ^ 2 = 0`.
4. Sufficiency of nilpotent maximal ideal for `EverySFlatIsFlat R` on commutative local rings.
5. Necessary condition on integral domains: `EverySFlatIsFlat R` forces every nonzero prime ideal
   to be maximal (Krull dimension `≤ 1`), via the residue field `FractionRing (R ⧸ p)`.
-/

namespace OMA.S_mo_492706

open scoped TensorProduct

private structure FreeWrap (R M : Type) [Zero R] where
  val : M →₀ R

private noncomputable instance freeWrapAddCommGroup (R M : Type) [CommRing R] : AddCommGroup (FreeWrap R M) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := congrArg FreeWrap.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg FreeWrap.mk (zero_add a.val)
  add_zero a := congrArg FreeWrap.mk (add_zero a.val)
  neg_add_cancel a := congrArg FreeWrap.mk (neg_add_cancel a.val)
  add_comm a b := congrArg FreeWrap.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg FreeWrap.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a := congrArg FreeWrap.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg FreeWrap.mk (succ_nsmul a.val n)
  zsmul_zero' a := congrArg FreeWrap.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg FreeWrap.mk (by rw [Nat.cast_succ, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n a := congrArg FreeWrap.mk (by rw [Int.negSucc_eq, neg_zsmul]; rfl)

private noncomputable instance freeWrapModule (R M : Type) [CommRing R] : Module R (FreeWrap R M) where
  smul r a := ⟨r • a.val⟩
  one_smul a := congrArg FreeWrap.mk (one_smul R a.val)
  mul_smul r s a := congrArg FreeWrap.mk (mul_smul r s a.val)
  smul_zero r := congrArg FreeWrap.mk (smul_zero r)
  smul_add r a b := congrArg FreeWrap.mk (smul_add r a.val b.val)
  add_smul r s a := congrArg FreeWrap.mk (add_smul r s a.val)
  zero_smul a := congrArg FreeWrap.mk (zero_smul R a.val)

private def freeWrapEquiv (R M : Type) [CommRing R] : FreeWrap R M ≃ₗ[R] (M →₀ R) where
  toFun := FreeWrap.val
  invFun := FreeWrap.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section CoreLemmas

variable {R : Type} [CommRing R]

/-- Right-exactness of `lTensor`: a short exact sequence remains short exact after `N ⊗ -`
if and only if `lTensor N f` is injective. -/
private lemma isShortExact_lTensor_iff {A B C N : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup N]
    [Module R A] [Module R B] [Module R C] [Module R N]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : IsShortExact f g) :
    IsShortExact (LinearMap.lTensor N f) (LinearMap.lTensor N g) ↔
      Function.Injective (LinearMap.lTensor N f) := by
  refine ⟨fun h => h.1, fun hinj => ⟨hinj, LinearMap.lTensor_surjective N hfg.2.1, ?_⟩⟩
  have hex : Function.Exact f g := LinearMap.exact_iff.mpr hfg.2.2.symm
  exact (LinearMap.exact_iff.mp (lTensor_exact N hex hfg.2.1)).symm

/-- `lTensor N f` injectivity transfers across linear equivalences `N ≃ₗ[R] N'`. -/
private lemma lTensor_injective_of_equiv {A B N N' : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup N] [AddCommGroup N']
    [Module R A] [Module R B] [Module R N] [Module R N']
    {f : A →ₗ[R] B} (e : N ≃ₗ[R] N')
    (h : Function.Injective (LinearMap.lTensor N f)) :
    Function.Injective (LinearMap.lTensor N' f) := by
  intro x y hxy
  have hcomm : ∀ z : N' ⊗[R] A,
      (TensorProduct.congr e (LinearEquiv.refl R B))
        (LinearMap.lTensor N f ((TensorProduct.congr e.symm (LinearEquiv.refl R A)) z)) =
      LinearMap.lTensor N' f z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n' a => simp
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  have h1 : LinearMap.lTensor N f ((TensorProduct.congr e.symm (LinearEquiv.refl R A)) x) =
      LinearMap.lTensor N f ((TensorProduct.congr e.symm (LinearEquiv.refl R A)) y) := by
    apply (TensorProduct.congr e (LinearEquiv.refl R B)).injective
    rw [hcomm x, hcomm y, hxy]
  exact (TensorProduct.congr e.symm (LinearEquiv.refl R A)).injective (h h1)

/-- Injectivity of `lTensor (R ⧸ I) f` is equivalent to the ideal-intersection criterion
`f a ∈ I • ⊤ → a ∈ I • ⊤`. -/
private lemma lTensor_quotient_injective_iff {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
    (I : Ideal R) (f : A →ₗ[R] B) :
    Function.Injective (LinearMap.lTensor (R ⧸ I) f) ↔
      ∀ a : A, f a ∈ (I • (⊤ : Submodule R B)) → a ∈ (I • (⊤ : Submodule R A)) := by
  let eA := TensorProduct.quotTensorEquivQuotSMul A I
  let eB := TensorProduct.quotTensorEquivQuotSMul B I
  have hcomm : ∀ z : (R ⧸ I) ⊗[R] A,
      eB (LinearMap.lTensor (R ⧸ I) f z) =
        (I • (⊤ : Submodule R A)).mapQ (I • (⊤ : Submodule R B)) f
          (by
            intro a ha
            change f a ∈ I • (⊤ : Submodule R B)
            have hle : Submodule.map f (I • (⊤ : Submodule R A)) ≤ I • (⊤ : Submodule R B) := by
              rw [Submodule.map_smul'']
              exact Submodule.smul_mono le_rfl le_top
            exact hle ⟨a, ha, rfl⟩)
          (eA z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q a =>
      rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
      simp [eA, eB, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Submodule.mapQ_apply]
    | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
  constructor
  · intro hinj a hfa
    have h0 : eB (LinearMap.lTensor (R ⧸ I) f (Ideal.Quotient.mk I 1 ⊗ₜ[R] a)) = 0 := by
      simp [eB, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Submodule.Quotient.mk_eq_zero, hfa]
    have h1 : LinearMap.lTensor (R ⧸ I) f (Ideal.Quotient.mk I 1 ⊗ₜ[R] a) = 0 :=
      eB.injective (by simpa using h0)
    have h2 : Ideal.Quotient.mk I (1 : R) ⊗ₜ[R] a = 0 := hinj (by simpa using h1)
    have h3 : eA (Ideal.Quotient.mk I (1 : R) ⊗ₜ[R] a) = 0 := by rw [h2, map_zero]
    simpa [eA, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, Submodule.Quotient.mk_eq_zero] using h3
  · intro hcrit
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply eA.injective
    rw [map_zero]
    rcases Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R A)) (eA z) with ⟨a, ha⟩
    have hfa0 : eB (LinearMap.lTensor (R ⧸ I) f z) = 0 := by rw [hz, map_zero]
    rw [hcomm z, ← ha, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hfa0
    rw [← ha, Submodule.Quotient.mk_eq_zero]
    exact hcrit a hfa0

/-- For a simple `R`-module `S`, there exists a maximal ideal `m` of `R` with `S ≃ₗ[R] R ⧸ m`. -/
private lemma exists_maximal_equiv_of_isSimple {S : Type} [AddCommGroup S] [Module R S]
    [hS : IsSimpleModule R S] :
    ∃ m : Ideal R, m.IsMaximal ∧ Nonempty (S ≃ₗ[R] R ⧸ m) := by
  have hnt : Nontrivial S := IsSimpleModule.nontrivial R S
  rcases exists_ne (0 : S) with ⟨s, hs⟩
  let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s
  have hne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    have hmem : s ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hs hmem
  have hsurj : Function.Surjective φ := by
    rcases hS.eq_bot_or_eq_top (LinearMap.range φ) with h | h
    · exact absurd h hne
    · intro y
      have : y ∈ LinearMap.range φ := by rw [h]; trivial
      exact this
  let m : Ideal R := LinearMap.ker φ
  let e : (R ⧸ m) ≃ₗ[R] S := LinearMap.quotKerEquivOfSurjective φ hsurj
  have hm_ne_top : m ≠ ⊤ := by
    intro htop
    have : (1 : R) ∈ m := by rw [htop]; trivial
    have h1 : φ 1 = 0 := this
    simp [φ] at h1
    exact hs h1
  have hm_max : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => hm_ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one), fun J x hle hx hxJ => ?_⟩
    let J' : Submodule R S := Submodule.map φ J
    have hJ'_ne_bot : J' ≠ ⊥ := by
      intro hbot
      have hmem : φ x ∈ J' := ⟨x, hxJ, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hx hmem
    have hJ'_top : J' = ⊤ := (hS.eq_bot_or_eq_top J').resolve_left hJ'_ne_bot
    have h1mem : s ∈ J' := by rw [hJ'_top]; trivial
    rcases h1mem with ⟨y, hyJ, hy⟩
    have hsub : 1 - y ∈ m := by
      change φ (1 - y) = 0
      rw [map_sub, hy]
      simp [φ]
    have h1J : (1 - y) + y ∈ J := J.add_mem (hle hsub) hyJ
    simpa [sub_add_cancel] using h1J
  exact ⟨m, hm_max, ⟨e.symm⟩⟩

/-- For any maximal ideal `m` of `R`, `R ⧸ m` is a simple `R`-module. -/
private lemma isSimpleModule_quotient_of_isMaximal (m : Ideal R) (hm : m.IsMaximal) :
    IsSimpleModule R (R ⧸ m) := by
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun N => ?_ }
  · have hmem : (Ideal.Quotient.mk m 1 : R ⧸ m) ∈ (⊥ : Submodule R (R ⧸ m)) := by
      rw [h]; trivial
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero hmem
  · by_cases hN : N = ⊥
    · exact Or.inl hN
    · right
      have hex : ∃ y ∈ N, y ≠ 0 := by
        by_contra h
        apply hN
        ext y
        simp only [Submodule.mem_bot]
        exact ⟨fun hy => by_contra fun hy0 => h ⟨y, hy, hy0⟩, fun hy => hy ▸ N.zero_mem⟩
      rcases hex with ⟨y, hyN, hy0⟩
      rw [eq_top_iff]
      intro x _
      rcases Ideal.Quotient.mk_surjective (x * y⁻¹) with ⟨r, hr⟩
      have hmul : r • y = x := by
        change Ideal.Quotient.mk m r * y = x
        rw [hr, inv_mul_cancel_right₀ hy0]
      rw [← hmul]
      exact N.smul_mem r hyN

/-- `lTensor (ι →₀ M) f` is injective whenever `lTensor M f` is injective. -/
private lemma lTensor_finsupp_injective {A B M ι : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    [Module R A] [Module R B] [Module R M]
    {f : A →ₗ[R] B} (h : Function.Injective (LinearMap.lTensor M f)) :
    Function.Injective (LinearMap.lTensor (ι →₀ M) f) := by
  classical
  let eA := TensorProduct.finsuppLeft R R M A ι
  let eB := TensorProduct.finsuppLeft R R M B ι
  have hcomm : ∀ z : (ι →₀ M) ⊗[R] A,
      eB (LinearMap.lTensor (ι →₀ M) f z) =
        Finsupp.mapRange.linearMap (LinearMap.lTensor M f) (eA z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p a =>
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p₁ p₂ hp₁ hp₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hp₁, hp₂]
      | single i m =>
        dsimp only [eA, eB]
        rw [LinearMap.lTensor_tmul, TensorProduct.finsuppLeft_apply_tmul,
          TensorProduct.finsuppLeft_apply_tmul, Finsupp.mapRange.linearMap_apply,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.mapRange_single, LinearMap.lTensor_tmul]
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  intro x y hxy
  apply eA.injective
  have h1 : Finsupp.mapRange.linearMap (LinearMap.lTensor M f) (eA x) =
      Finsupp.mapRange.linearMap (LinearMap.lTensor M f) (eA y) := by
    rw [← hcomm x, ← hcomm y, hxy]
  ext i
  exact h (congrFun (congrArg DFunLike.coe h1) i)

/-- `lTensor (P × Q) f` is injective whenever `lTensor P f` and `lTensor Q f` are injective. -/
private lemma lTensor_prod_injective {A B P Q : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup P] [AddCommGroup Q]
    [Module R A] [Module R B] [Module R P] [Module R Q]
    {f : A →ₗ[R] B}
    (hP : Function.Injective (LinearMap.lTensor P f))
    (hQ : Function.Injective (LinearMap.lTensor Q f)) :
    Function.Injective (LinearMap.lTensor (P × Q) f) := by
  let eA := TensorProduct.prodLeft R R P Q A
  let eB := TensorProduct.prodLeft R R P Q B
  have hcomm : ∀ z : (P × Q) ⊗[R] A,
      eB (LinearMap.lTensor (P × Q) f z) =
        (LinearMap.lTensor P f (eA z).1, LinearMap.lTensor Q f (eA z).2) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => ext <;> simp
    | tmul pq a =>
      rcases pq with ⟨p, q⟩
      ext <;> simp [eA, eB]
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, Prod.fst_add, Prod.snd_add, hz₁, hz₂, Prod.mk_add_mk]
  intro x y hxy
  apply eA.injective
  have h1 : (LinearMap.lTensor P f (eA x).1, LinearMap.lTensor Q f (eA x).2) =
      (LinearMap.lTensor P f (eA y).1, LinearMap.lTensor Q f (eA y).2) := by
    rw [← hcomm x, ← hcomm y, hxy]
  exact Prod.ext (hP (congrArg Prod.fst h1)) (hQ (congrArg Prod.snd h1))

/-- 3x3 diagram chase: if `M` is `Module.Flat R M`, then `M` is `IsFlatMod R M`. -/
private lemma isFlatMod_of_flat {M : Type} [AddCommGroup M] [Module R M] [Module.Flat R M] :
    IsFlatMod R M := by
  intro K L _ _ _ _ f g hfg
  refine ⟨hfg, fun N _ _ => (isShortExact_lTensor_iff hfg).mpr ?_⟩
  let F := FreeWrap R N
  let q : F →ₗ[R] N := (Finsupp.linearCombination R id).comp (freeWrapEquiv R N).toLinearMap
  have hq : Function.Surjective q := fun n => ⟨⟨Finsupp.single n (1 : R)⟩, by
    change Finsupp.linearCombination R id (Finsupp.single n 1) = n
    rw [Finsupp.linearCombination_single, one_smul]
    rfl⟩
  let P := LinearMap.ker q
  let p : P →ₗ[R] F := P.subtype
  have hp : Function.Injective p := Subtype.val_injective
  have hpq : Function.Exact p q := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have hfg_ex : Function.Exact f g := LinearMap.exact_iff.mpr hfg.2.2.symm
  rw [injective_iff_map_eq_zero]
  intro z hz
  rcases LinearMap.rTensor_surjective K hq z with ⟨y, rfl⟩
  have h1 : LinearMap.rTensor L q (LinearMap.lTensor F f y) = 0 := by
    have hcomm : ∀ t : F ⊗[R] K, LinearMap.rTensor L q (LinearMap.lTensor F f t) =
        LinearMap.lTensor N f (LinearMap.rTensor K q t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u k => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    rw [hcomm y, hz]
  have hkerL : LinearMap.lTensor F f y ∈ LinearMap.ker (LinearMap.rTensor L q) := h1
  rw [LinearMap.exact_iff.mp (rTensor_exact L hpq hq)] at hkerL
  rcases hkerL with ⟨w, hw⟩
  have hwM : LinearMap.rTensor M p (LinearMap.lTensor P g w) = 0 := by
    have hcomm1 : ∀ t : P ⊗[R] L, LinearMap.rTensor M p (LinearMap.lTensor P g t) =
        LinearMap.lTensor F g (LinearMap.rTensor L p t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u l => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    rw [hcomm1 w, hw]
    have hgf : (LinearMap.lTensor F g).comp (LinearMap.lTensor F f) = 0 := by
      ext u k
      have h0 : g (f k) = 0 := by
        have : f k ∈ LinearMap.ker g := by rw [← hfg.2.2]; exact ⟨k, rfl⟩
        exact this
      simp [h0]
    exact congrFun (congrArg DFunLike.coe hgf) y
  have hwM0 : LinearMap.lTensor P g w = 0 :=
    (Module.Flat.rTensor_preserves_injective_linearMap p hp) (by simpa using hwM)
  have hkerP : w ∈ LinearMap.ker (LinearMap.lTensor P g) := hwM0
  rw [LinearMap.exact_iff.mp (lTensor_exact P hfg_ex hfg.2.1)] at hkerP
  rcases hkerP with ⟨u, hu⟩
  have hyu : LinearMap.lTensor F f (y - LinearMap.rTensor K p u) = 0 := by
    rw [map_sub, sub_eq_zero, ← hw, ← hu]
    have hcomm2 : ∀ t : P ⊗[R] K, LinearMap.rTensor L p (LinearMap.lTensor P f t) =
        LinearMap.lTensor F f (LinearMap.rTensor K p t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a k => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    exact hcomm2 u
  have hy_eq : y = LinearMap.rTensor K p u := by
    haveI : Module.Flat R (N →₀ R) := Module.Flat.of_free
    have hF_inj : Function.Injective (LinearMap.lTensor F f) :=
      lTensor_injective_of_equiv (freeWrapEquiv R N).symm
        (Module.Flat.lTensor_preserves_injective_linearMap f hfg.1)
    exact sub_eq_zero.mp (hF_inj (by simpa using hyu))
  rw [hy_eq]
  have hqp : (LinearMap.rTensor K q).comp (LinearMap.rTensor K p) = 0 := by
    ext a k
    have h0 : q (p a) = 0 := a.2
    simp [h0]
  exact congrFun (congrArg DFunLike.coe hqp) u

/-- Converse 3x3 diagram chase: if a free presentation `0 → K → F → M → 0` stays injective after
`lTensor N` for every `N : Type`, then `Module.Flat R M`. -/
private lemma flat_of_free_presentation_pure {M : Type} [AddCommGroup M] [Module R M]
    (h : ∀ (N : Type) [AddCommGroup N] [Module R N],
      Function.Injective (LinearMap.lTensor N
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype)) :
    Module.Flat R M := by
  let F := FreeWrap R M
  let g : F →ₗ[R] M := (Finsupp.linearCombination R id).comp (freeWrapEquiv R M).toLinearMap
  have hg : Function.Surjective g := fun m => ⟨⟨Finsupp.single m (1 : R)⟩, by
    change Finsupp.linearCombination R id (Finsupp.single m 1) = m
    rw [Finsupp.linearCombination_single, one_smul]
    rfl⟩
  let K : Submodule R F := LinearMap.ker g
  let f : K →ₗ[R] F := K.subtype
  have hfg_ex : Function.Exact f g := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have hW : ∀ (N : Type) [AddCommGroup N] [Module R N],
      Function.Injective (LinearMap.lTensor N f) := by
    intro N _ _
    let g0 : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    let K0 : Submodule R (M →₀ R) := LinearMap.ker g0
    let eK : K ≃ₗ[R] K0 :=
      { toFun := fun k => ⟨(freeWrapEquiv R M) k.1, k.2⟩
        invFun := fun k => ⟨(freeWrapEquiv R M).symm k.1, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsq : ∀ z : N ⊗[R] K,
        (TensorProduct.congr (LinearEquiv.refl R N) (freeWrapEquiv R M))
          (LinearMap.lTensor N f z) =
        LinearMap.lTensor N K0.subtype
          ((TensorProduct.congr (LinearEquiv.refl R N) eK) z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul n k => rfl
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
    intro x y hxy
    have h1 : LinearMap.lTensor N K0.subtype
        ((TensorProduct.congr (LinearEquiv.refl R N) eK) x) =
        LinearMap.lTensor N K0.subtype
          ((TensorProduct.congr (LinearEquiv.refl R N) eK) y) := by
      rw [← hsq x, ← hsq y, hxy]
    exact (TensorProduct.congr (LinearEquiv.refl R N) eK).injective ((h N) h1)
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro P Q _ _ _ _ i hi
  let N := Q ⧸ LinearMap.range i
  let q : Q →ₗ[R] N := (LinearMap.range i).mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  have hiq : Function.Exact i q := LinearMap.exact_iff.mpr (Submodule.ker_mkQ (LinearMap.range i))
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases LinearMap.lTensor_surjective P hg x with ⟨w, rfl⟩
  have h1 : LinearMap.lTensor Q g (LinearMap.rTensor F i w) = 0 := by
    have hcomm : ∀ t : P ⊗[R] F, LinearMap.lTensor Q g (LinearMap.rTensor F i t) =
        LinearMap.rTensor M i (LinearMap.lTensor P g t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p u => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    rw [hcomm w, hx]
  have hkerQ : LinearMap.rTensor F i w ∈ LinearMap.ker (LinearMap.lTensor Q g) := h1
  rw [LinearMap.exact_iff.mp (lTensor_exact Q hfg_ex hg)] at hkerQ
  rcases hkerQ with ⟨y, hy⟩
  have hyN : LinearMap.lTensor N f (LinearMap.rTensor K q y) = 0 := by
    have hcomm : ∀ t : Q ⊗[R] K, LinearMap.lTensor N f (LinearMap.rTensor K q t) =
        LinearMap.rTensor F q (LinearMap.lTensor Q f t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u k => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    rw [hcomm y, hy]
    have hqi : (LinearMap.rTensor F q).comp (LinearMap.rTensor F i) = 0 := by
      ext p u
      have h0 : q (i p) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨p, rfl⟩
      simp [h0]
    exact congrFun (congrArg DFunLike.coe hqi) w
  have hyN0 : LinearMap.rTensor K q y = 0 := (hW N) (by simpa using hyN)
  have hkerK : y ∈ LinearMap.ker (LinearMap.rTensor K q) := hyN0
  rw [LinearMap.exact_iff.mp (rTensor_exact K hiq hq)] at hkerK
  rcases hkerK with ⟨u, hu⟩
  have hwu : LinearMap.rTensor F i (w - LinearMap.lTensor P f u) = 0 := by
    rw [map_sub, sub_eq_zero, ← hy, ← hu]
    have hcomm2 : ∀ t : P ⊗[R] K, LinearMap.lTensor Q f (LinearMap.rTensor K i t) =
        LinearMap.rTensor F i (LinearMap.lTensor P f t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p k => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    exact hcomm2 u
  have hw_eq : w = LinearMap.lTensor P f u := by
    haveI : Module.Flat R (M →₀ R) := Module.Flat.of_free
    have hr_inj : Function.Injective (LinearMap.rTensor F i) := by
      intro a b hab
      have hcomm3 : ∀ t : P ⊗[R] F,
          (TensorProduct.congr (LinearEquiv.refl R Q) (freeWrapEquiv R M))
            (LinearMap.rTensor F i t) =
          LinearMap.rTensor (M →₀ R) i
            ((TensorProduct.congr (LinearEquiv.refl R P) (freeWrapEquiv R M)) t) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul p u => rfl
        | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, map_add, map_add, ht₁, ht₂]
      have h1 : LinearMap.rTensor (M →₀ R) i
          ((TensorProduct.congr (LinearEquiv.refl R P) (freeWrapEquiv R M)) a) =
          LinearMap.rTensor (M →₀ R) i
            ((TensorProduct.congr (LinearEquiv.refl R P) (freeWrapEquiv R M)) b) := by
        rw [← hcomm3 a, ← hcomm3 b, hab]
      exact (TensorProduct.congr (LinearEquiv.refl R P) (freeWrapEquiv R M)).injective
        (Module.Flat.rTensor_preserves_injective_linearMap i hi h1)
    exact sub_eq_zero.mp (hr_inj (by simpa using hwu))
  rw [hw_eq]
  have hgf : (LinearMap.lTensor P g).comp (LinearMap.lTensor P f) = 0 := by
    ext p k
    have h0 : g (f k) = 0 := k.2
    simp [h0]
  exact congrFun (congrArg DFunLike.coe hgf) u

/-- Any `IsFlatMod R M` is `Module.Flat R M`. -/
private lemma flat_of_isFlatMod {M : Type} [AddCommGroup M] [Module R M]
    (hM : IsFlatMod R M) : Module.Flat R M := by
  let F := FreeWrap R M
  let g : F →ₗ[R] M := (Finsupp.linearCombination R id).comp (freeWrapEquiv R M).toLinearMap
  have hg : Function.Surjective g := fun m => ⟨⟨Finsupp.single m (1 : R)⟩, by
    change Finsupp.linearCombination R id (Finsupp.single m 1) = m
    rw [Finsupp.linearCombination_single, one_smul]
    rfl⟩
  let K : Submodule R F := LinearMap.ker g
  have hse : IsShortExact K.subtype g :=
    ⟨Subtype.val_injective, hg, Submodule.range_subtype K⟩
  have hpure := hM K F K.subtype g hse
  apply flat_of_free_presentation_pure
  intro N _ _
  let g0 : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  let K0 : Submodule R (M →₀ R) := LinearMap.ker g0
  let eK : K ≃ₗ[R] K0 :=
    { toFun := fun k => ⟨(freeWrapEquiv R M) k.1, k.2⟩
      invFun := fun k => ⟨(freeWrapEquiv R M).symm k.1, k.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsq : ∀ z : N ⊗[R] K0,
      (TensorProduct.congr (LinearEquiv.refl R N) (freeWrapEquiv R M).symm)
        (LinearMap.lTensor N K0.subtype z) =
      LinearMap.lTensor N K.subtype
        ((TensorProduct.congr (LinearEquiv.refl R N) eK.symm) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n k => rfl
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, map_add, map_add, hz₁, hz₂]
  intro x y hxy
  have h1 : LinearMap.lTensor N K.subtype
      ((TensorProduct.congr (LinearEquiv.refl R N) eK.symm) x) =
      LinearMap.lTensor N K.subtype
        ((TensorProduct.congr (LinearEquiv.refl R N) eK.symm) y) := by
    rw [← hsq x, ← hsq y, hxy]
  exact (TensorProduct.congr (LinearEquiv.refl R N) eK.symm).injective ((hpure.2 N).1 h1)

/-- Any `R`-module annihilated by a maximal ideal `m` is isomorphic to a direct sum of copies
of `R ⧸ m`. -/
private lemma module_equiv_finsupp_quotient (m : Ideal R) [hm : m.IsMaximal]
    (V : Type) [AddCommGroup V] [Module R V]
    (hkill : ∀ r ∈ m, ∀ v : V, r • v = 0) :
    ∃ s : Type, Nonempty ((s →₀ (R ⧸ m)) ≃ₗ[R] V) := by
  let k := R ⧸ m
  letI : Field k := Ideal.Quotient.field m
  letI modV : Module k V :=
    { smul := fun q v => Quotient.liftOn' q (fun r => r • v) fun r₁ r₂ h => by
        have hsub : r₁ - r₂ ∈ m := (Submodule.quotientRel_def m).mp h
        have h0 := hkill (r₁ - r₂) hsub v
        rw [sub_smul] at h0
        exact sub_eq_zero.mp h0
      one_smul := fun v => one_smul R v
      mul_smul := fun q₁ q₂ v => by
        rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
        exact mul_smul r₁ r₂ v
      smul_zero := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact smul_zero r
      smul_add := fun q v₁ v₂ => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact smul_add r v₁ v₂
      add_smul := fun q₁ q₂ v => by
        rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
        exact add_smul r₁ r₂ v
      zero_smul := fun v => zero_smul R v }
  rcases Module.Basis.exists_basis k V with ⟨s, ⟨b⟩⟩
  refine ⟨s, ⟨{
    toFun := b.repr.symm
    map_add' := b.repr.symm.map_add
    map_smul' := fun r p => by
      change b.repr.symm (r • p) = r • b.repr.symm p
      have hsmul : r • p = (Ideal.Quotient.mk m r) • p := rfl
      rw [hsmul, b.repr.symm.map_smul]
      rfl
    invFun := b.repr
    left_inv := b.repr.apply_symm_apply
    right_inv := b.repr.symm_apply_apply }⟩⟩

/-- Extension lemma for `lTensor` with a flat target: if `0 → N' → N → Q → 0` is short exact and
`F` is flat, then `lTensor N' f` and `lTensor Q f` injective implies `lTensor N f` injective. -/
private lemma lTensor_injective_of_shortExact {K F N' N Q : Type}
    [AddCommGroup K] [AddCommGroup F] [AddCommGroup N'] [AddCommGroup N] [AddCommGroup Q]
    [Module R K] [Module R F] [Module R N'] [Module R N] [Module R Q]
    [Module.Flat R F]
    {f : K →ₗ[R] F} {i : N' →ₗ[R] N} {q : N →ₗ[R] Q}
    (hiq : IsShortExact i q)
    (hN' : Function.Injective (LinearMap.lTensor N' f))
    (hQ : Function.Injective (LinearMap.lTensor Q f)) :
    Function.Injective (LinearMap.lTensor N f) := by
  have hiq_ex : Function.Exact i q := LinearMap.exact_iff.mpr hiq.2.2.symm
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hzQ : LinearMap.lTensor Q f (LinearMap.rTensor K q z) = 0 := by
    have hcomm : ∀ t : N ⊗[R] K, LinearMap.lTensor Q f (LinearMap.rTensor K q t) =
        LinearMap.rTensor F q (LinearMap.lTensor N f t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul n k => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    rw [hcomm z, hz, map_zero]
  have hzQ0 : LinearMap.rTensor K q z = 0 := hQ (by simpa using hzQ)
  have hkerK : z ∈ LinearMap.ker (LinearMap.rTensor K q) := hzQ0
  rw [LinearMap.exact_iff.mp (rTensor_exact K hiq_ex hiq.2.1)] at hkerK
  rcases hkerK with ⟨w, rfl⟩
  have hwF : LinearMap.rTensor F i (LinearMap.lTensor N' f w) = 0 := by
    have hcomm : ∀ t : N' ⊗[R] K, LinearMap.rTensor F i (LinearMap.lTensor N' f t) =
        LinearMap.lTensor N f (LinearMap.rTensor K i t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul n' k => simp
      | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]
    rw [hcomm w, hz]
  have hwF0 : LinearMap.lTensor N' f w = 0 :=
    (Module.Flat.rTensor_preserves_injective_linearMap i hiq.1) (by simpa using hwF)
  have hw0 : w = 0 := hN' (by simpa using hwF0)
  rw [hw0, map_zero]

end CoreLemmas

section Part1AndZ

/-- Part 1a: `EverySPureIsPure R → EverySFlatIsFlat R` for every commutative ring `R`. -/
private lemma everySFlatIsFlat_of_everySPureIsPure (R : Type) [CommRing R]
    (h : EverySPureIsPure R) : EverySFlatIsFlat R :=
  fun M _ _ hM K L _ _ _ _ f g hfg => h K L M f g (hM K L f g hfg)

/-- Part 1b: Over `ℤ`, every `s`-flat module is flat. -/
private lemma everySFlatIsFlat_int : EverySFlatIsFlat ℤ := by
  intro M _ instM hM
  obtain rfl : instM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  let F := FreeWrap ℤ M
  let g : F →ₗ[ℤ] M := (Finsupp.linearCombination ℤ id).comp (freeWrapEquiv ℤ M).toLinearMap
  have hg : Function.Surjective g := fun m => ⟨⟨Finsupp.single m (1 : ℤ)⟩, by
    change Finsupp.linearCombination ℤ id (Finsupp.single m 1) = m
    rw [Finsupp.linearCombination_single, one_zsmul]
    rfl⟩
  let K : Submodule ℤ F := LinearMap.ker g
  have hse : IsShortExact K.subtype g :=
    ⟨Subtype.val_injective, hg, Submodule.range_subtype K⟩
  have hsp : IsSPure K.subtype g := hM K F K.subtype g hse
  have hprime_tf : ∀ (p : ℕ), Nat.Prime p → ∀ m : M, (p : ℤ) • m = 0 → m = 0 := by
    intro p hp m hpm
    let I : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
    have hI_max : I.IsMaximal := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    haveI : IsSimpleModule ℤ (ℤ ⧸ I) := isSimpleModule_quotient_of_isMaximal I hI_max
    have hinj := (hsp.2 (ℤ ⧸ I)).1
    have hcrit := (lTensor_quotient_injective_iff I K.subtype).mp hinj
    let x : F := (p : ℤ) • ⟨Finsupp.single m (1 : ℤ)⟩
    have hxK : x ∈ K := by
      change g ((p : ℤ) • ⟨Finsupp.single m (1 : ℤ)⟩) = 0
      rw [map_smul]
      change (p : ℤ) • Finsupp.linearCombination ℤ id (Finsupp.single m (1 : ℤ)) = 0
      rw [Finsupp.linearCombination_single, one_zsmul]
      exact hpm
    have hxI : K.subtype ⟨x, hxK⟩ ∈ (I • (⊤ : Submodule ℤ F)) := by
      change x ∈ Ideal.span ({(p : ℤ)} : Set ℤ) • (⊤ : Submodule ℤ F)
      rw [Submodule.ideal_span_singleton_smul]
      exact ⟨⟨Finsupp.single m (1 : ℤ)⟩, trivial, rfl⟩
    have hxIK := hcrit ⟨x, hxK⟩ hxI
    rw [Submodule.ideal_span_singleton_smul] at hxIK
    rcases hxIK with ⟨k, _, hk⟩
    have hEq : (p : ℤ) • k.1.val = (p : ℤ) • Finsupp.single m (1 : ℤ) :=
      congrArg (fun t : K => t.1.val) hk
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hk_eq : k.1 = ⟨Finsupp.single m (1 : ℤ)⟩ := by
      apply congrArg FreeWrap.mk
      ext a
      have hcoord := congrFun (congrArg DFunLike.coe hEq) a
      exact mul_left_cancel₀ hp0 hcoord
    have hm0 : g ⟨Finsupp.single m (1 : ℤ)⟩ = 0 := by rw [← hk_eq]; exact k.2
    change Finsupp.linearCombination ℤ id (Finsupp.single m (1 : ℤ)) = 0 at hm0
    rw [Finsupp.linearCombination_single, one_zsmul] at hm0
    exact hm0
  have htor : Submodule.torsion ℤ M = ⊥ := by
    rw [eq_bot_iff]
    intro m hm
    rw [Submodule.mem_bot]
    rw [Submodule.mem_torsion_iff] at hm
    rcases hm with ⟨⟨r, hr⟩, hrm⟩
    have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
    have hnat : r.natAbs • m = 0 := by
      have hrm' : r • m = 0 := by simpa [Submonoid.smul_def] using hrm
      have h1 : (r.natAbs : ℤ) • m = 0 := by
        rcases Int.natAbs_eq r with hpos | hneg
        · rw [← hpos]; exact hrm'
        · have : (r.natAbs : ℤ) = -r := by omega
          rw [this, neg_zsmul, hrm', neg_zero]
      simpa using h1
    have hrec : ∀ (n : ℕ), n ≠ 0 → ∀ x : M, n • x = 0 → x = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn x hx
        by_cases h1 : n = 1
        · subst h1; simpa using hx
        · rcases Nat.exists_prime_and_dvd h1 with ⟨p, hp, k, rfl⟩
          have hk0 : k ≠ 0 := fun hk => hn (by simp [hk])
          have hklt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
          have hpk : (p : ℤ) • (k • x) = 0 := by
            rw [natCast_zsmul, ← mul_nsmul', hx]
          have hkx : k • x = 0 := hprime_tf p hp (k • x) hpk
          exact ih k hklt hk0 x hkx
    exact hrec r.natAbs (Int.natAbs_ne_zero.mpr hr0) m hnat
  haveI : Module.Flat ℤ M := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr htor
  exact isFlatMod_of_flat

/-- Part 1c: Over `ℤ`, not every `s`-pure short exact sequence is pure.
Counterexample: `A = ℤ · (2, 1) ⊆ B = ℤ × ZMod 2`. -/
private lemma not_everySPureIsPure_int : ¬ EverySPureIsPure ℤ := by
  intro hall
  let B := ℤ × ZMod 2
  let gen : B := (2, (1 : ZMod 2))
  let A : Submodule ℤ B := Submodule.span ℤ ({gen} : Set B)
  let C := B ⧸ A
  have hse : IsShortExact A.subtype A.mkQ :=
    ⟨Subtype.val_injective, Submodule.mkQ_surjective A,
      (Submodule.range_subtype A).trans (Submodule.ker_mkQ A).symm⟩
  have hsp : IsSPure A.subtype A.mkQ := by
    refine ⟨hse, fun S _ _ _ => (isShortExact_lTensor_iff hse).mpr ?_⟩
    rcases exists_maximal_equiv_of_isSimple (R := ℤ) (S := S) with ⟨m, hm, ⟨e⟩⟩
    apply lTensor_injective_of_equiv e.symm
    rw [lTensor_quotient_injective_iff]
    let d : ℤ := Submodule.IsPrincipal.generator m
    have hm_span : m = Ideal.span ({d} : Set ℤ) :=
      (Submodule.IsPrincipal.span_singleton_generator m).symm
    have hd_prime : Prime d := by
      have hirr : Irreducible d := by
        refine Ideal.irreducible_of_isMaximal_span_singleton ?_ (hm_span ▸ hm)
        intro h0
        have hmbot : m = ⊥ := by rw [hm_span, h0, Ideal.span_singleton_eq_bot]
        have h2_not_top : Ideal.span ({(2 : ℤ)} : Set ℤ) ≠ ⊤ := by
          intro htop
          rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
          omega
        have hmax := hm.eq_of_le h2_not_top (by rw [hmbot]; exact bot_le)
        rw [hmbot] at hmax
        have h20 : (2 : ℤ) = 0 := by
          have : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
            rw [hmax]; exact Ideal.subset_span (Set.mem_singleton 2)
          exact this
        omega
      exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    intro a ha
    rw [hm_span, Submodule.ideal_span_singleton_smul] at ha ⊢
    rcases ha with ⟨b, _, hb⟩
    rcases Submodule.mem_span_singleton.mp a.2 with ⟨k, hk⟩
    have hfst : d * b.1 = k * 2 := by
      have := congrArg Prod.fst (hb.trans hk.symm)
      change d * b.1 = k * 2 at this
      exact this
    have hsnd : d • b.2 = k • (1 : ZMod 2) := by
      have := congrArg Prod.snd (hb.trans hk.symm)
      change d • b.2 = k • (1 : ZMod 2) at this
      exact this
    have hdk : d ∣ k := by
      have hdvd : d ∣ k * 2 := ⟨b.1, hfst.symm⟩
      rcases hd_prime.dvd_or_dvd hdvd with h1 | h2
      · exact h1
      · have hdn : d.natAbs = 2 := by
          have h1 : d.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr h2
          rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h | h
          · exact absurd (Int.isUnit_iff_natAbs_eq.mpr h) hd_prime.not_unit
          · exact h
        have hd_eq : d = 2 ∨ d = -2 := by omega
        have hzero : (d • b.2 : ZMod 2) = 0 := by
          rcases hd_eq with hd2 | hd2
          · rw [hd2]; generalize b.2 = z; revert z; decide
          · rw [hd2]; generalize b.2 = z; revert z; decide
        rw [hzero] at hsnd
        have hk2 : (2 : ℤ) ∣ k := by
          have : (k : ZMod 2) = 0 := by simpa using hsnd.symm
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp this
        rcases hk2 with ⟨m', rfl⟩
        rcases hd_eq with hd2 | hd2
        · exact ⟨m', by rw [hd2]⟩
        · exact ⟨-m', by rw [hd2]; ring⟩
    rcases hdk with ⟨q, rfl⟩
    refine ⟨⟨q • gen, Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton gen))⟩,
      trivial, ?_⟩
    ext
    · have h1 := congrArg Prod.fst hk
      change (d * q) * 2 = a.1.1 at h1
      change d * (q * 2) = a.1.1
      linarith
    · have h2 := congrArg Prod.snd hk
      change (d * q) • (1 : ZMod 2) = a.1.2 at h2
      change d • (q • (1 : ZMod 2)) = a.1.2
      rw [← mul_smul, h2]
  have hpure := hall A B C A.subtype A.mkQ hsp
  let I4 : Ideal ℤ := Ideal.span ({(4 : ℤ)} : Set ℤ)
  have hinj4 := (hpure.2 (ℤ ⧸ I4)).1
  have hcrit4 := (lTensor_quotient_injective_iff I4 A.subtype).mp hinj4
  let a0 : A := ⟨(2 : ℤ) • gen, Submodule.smul_mem _ 2 (Submodule.subset_span (Set.mem_singleton gen))⟩
  have ha0B : A.subtype a0 ∈ I4 • (⊤ : Submodule ℤ B) := by
    rw [Submodule.ideal_span_singleton_smul]
    refine ⟨(1, (0 : ZMod 2)), trivial, ?_⟩
    ext
    · change (4 : ℤ) * 1 = (2 : ℤ) * 2
      ring
    · change (4 : ℤ) • (0 : ZMod 2) = (2 : ℤ) • (1 : ZMod 2)
      decide
  have ha0A := hcrit4 a0 ha0B
  rw [Submodule.ideal_span_singleton_smul] at ha0A
  rcases ha0A with ⟨⟨x, hxA⟩, _, hx⟩
  rcases Submodule.mem_span_singleton.mp hxA with ⟨k, rfl⟩
  have hfst : (4 : ℤ) * (k * 2) = (2 : ℤ) * 2 := by
    have := congrArg (fun t : A => t.1.1) hx
    change (4 : ℤ) * (k * 2) = (2 : ℤ) * 2 at this
    exact this
  omega

end Part1AndZ

section Part2LocalQ1

variable (R : Type) [CommRing R] [IsLocalRing R]

/-- Helper: in a local ring `(R, m)` with `m = Ideal.span {x}` and `x^2 = 0`, every `R`-module `N`
is isomorphic to `(s₁ →₀ R) × (s₂ →₀ (R ⧸ m))`. -/
private lemma local_sq_zero_module_decomp (x : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R))
    (hx2 : x ^ 2 = 0)
    (N : Type) [AddCommGroup N] [Module R N] :
    ∃ (s₁ s₂ : Type), Nonempty (((s₁ →₀ R) × (s₂ →₀ (R ⧸ IsLocalRing.maximalIdeal R))) ≃ₗ[R] N) := by
  let m := IsLocalRing.maximalIdeal R
  haveI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  let k := R ⧸ m
  letI : Field k := Ideal.Quotient.field m
  let Kx : Submodule R N :=
    { carrier := {v : N | x • v = 0}
      zero_mem' := smul_zero x
      add_mem' := fun {u v} hu hv => by change x • (u + v) = 0; rw [smul_add, hu, hv, add_zero]
      smul_mem' := fun r {v} hv => by
        change x • (r • v) = 0
        rw [smul_comm, hv, smul_zero] }
  let Q₁ := N ⧸ Kx
  have hmk_kills_Q₁ : ∀ (r : R), r ∈ m → ∀ q : Q₁, r • q = 0 := by
    intro r hr q
    rw [show m = Ideal.span ({x} : Set R) from hm, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    rcases Submodule.Quotient.mk_surjective Kx q with ⟨v, rfl⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change x • ((x * c) • v) = 0
    rw [← mul_smul, show x * (x * c) = x ^ 2 * c by ring, hx2, zero_mul, zero_smul]
  have hmk_kills_Kx : ∀ (r : R), r ∈ m → ∀ v : Kx, r • v = 0 := by
    intro r hr v
    rw [show m = Ideal.span ({x} : Set R) from hm, Ideal.mem_span_singleton] at hr
    rcases hr with ⟨c, rfl⟩
    ext
    change (x * c) • v.1 = 0
    rw [mul_comm, mul_smul, v.2, smul_zero]
  letI modQ₁ : Module k Q₁ :=
    { smul := fun q v => Quotient.liftOn' q (fun r => r • v) fun r₁ r₂ h => by
        have hsub : r₁ - r₂ ∈ m := (Submodule.quotientRel_def m).mp h
        have h0 := hmk_kills_Q₁ (r₁ - r₂) hsub v
        rw [sub_smul] at h0
        exact sub_eq_zero.mp h0
      one_smul := fun v => one_smul R v
      mul_smul := fun q₁ q₂ v => by
        rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
        exact mul_smul r₁ r₂ v
      smul_zero := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact smul_zero r
      smul_add := fun q v₁ v₂ => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact smul_add r v₁ v₂
      add_smul := fun q₁ q₂ v => by
        rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
        exact add_smul r₁ r₂ v
      zero_smul := fun v => zero_smul R v }
  letI modKx : Module k Kx :=
    { smul := fun q v => Quotient.liftOn' q (fun r => r • v) fun r₁ r₂ h => by
        have hsub : r₁ - r₂ ∈ m := (Submodule.quotientRel_def m).mp h
        have h0 := hmk_kills_Kx (r₁ - r₂) hsub v
        rw [sub_smul] at h0
        exact sub_eq_zero.mp h0
      one_smul := fun v => one_smul R v
      mul_smul := fun q₁ q₂ v => by
        rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
        exact mul_smul r₁ r₂ v
      smul_zero := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact smul_zero r
      smul_add := fun q v₁ v₂ => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact smul_add r v₁ v₂
      add_smul := fun q₁ q₂ v => by
        rcases Ideal.Quotient.mk_surjective q₁ with ⟨r₁, rfl⟩
        rcases Ideal.Quotient.mk_surjective q₂ with ⟨r₂, rfl⟩
        exact add_smul r₁ r₂ v
      zero_smul := fun v => zero_smul R v }
  rcases Module.Basis.exists_basis k Q₁ with ⟨s₁, ⟨b₁⟩⟩
  let e : s₁ → N := fun i => Classical.choose (Submodule.Quotient.mk_surjective Kx (b₁ i))
  have he : ∀ i : s₁, Kx.mkQ (e i) = b₁ i :=
    fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective Kx (b₁ i))
  let W : Submodule k Kx :=
    { carrier := {v : Kx | ∃ w : N, x • w = v.1}
      zero_mem' := ⟨0, smul_zero x⟩
      add_mem' := fun {v₁ v₂} ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ =>
        ⟨w₁ + w₂, by rw [smul_add, hw₁, hw₂]; rfl⟩
      smul_mem' := fun q {v} ⟨w, hw⟩ => by
        rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
        exact ⟨r • w, by rw [smul_comm, hw]; rfl⟩ }
  rcases Submodule.exists_isCompl W with ⟨U, hWU⟩
  rcases Module.Basis.exists_basis k U with ⟨s₂, ⟨b₂⟩⟩
  let φ₁ : (s₁ →₀ R) →ₗ[R] N := Finsupp.linearCombination R e
  let φ₂ : (s₂ →₀ k) →ₗ[R] N :=
    { toFun := fun q => (q.sum fun j c => c • (b₂ j).1).1
      map_add' := fun q₁ q₂ => by
        have hsum : (q₁ + q₂).sum (fun j c => c • (b₂ j).1) =
            q₁.sum (fun j c => c • (b₂ j).1) + q₂.sum (fun j c => c • (b₂ j).1) :=
          Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
        rw [hsum]; rfl
      map_smul' := fun r q => by
        have hsum : (r • q).sum (fun j c => c • (b₂ j).1) =
            (Ideal.Quotient.mk m r) • q.sum (fun j c => c • (b₂ j).1) := by
          rw [Finsupp.smul_sum]
          change (r • q).sum (fun j c => c • (b₂ j).1) =
            q.sum (fun j c => (Ideal.Quotient.mk m r) • (c • (b₂ j).1))
          rw [show r • q = (Ideal.Quotient.mk m r) • q from rfl]
          induction q using Finsupp.induction_linear with
          | zero => simp
          | add u v ihu ihv =>
            rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul]),
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_smul, smul_add]), ihu, ihv]
          | single j c =>
            rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), smul_eq_mul, mul_smul]
        rw [hsum]; rfl }
  let φ : ((s₁ →₀ R) × (s₂ →₀ k)) →ₗ[R] N := φ₁.coprod φ₂
  have hQ₁_zero_of_sum : ∀ p : s₁ →₀ R, Kx.mkQ (φ₁ p) = 0 → ∀ i : s₁, p i ∈ m := by
    intro p hp0 i
    let p' : s₁ →₀ k := p.mapRange (Ideal.Quotient.mk m) (map_zero _)
    have hp'0 : Finsupp.linearCombination k b₁ p' = 0 := by
      rw [Finsupp.linearCombination_apply]; dsimp only [p']; rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
      rw [← hp0]
      change p.sum (fun j r => (Ideal.Quotient.mk m r) • b₁ j) = Kx.mkQ (p.sum fun j r => r • e j)
      rw [map_finsuppSum]
      congr 1; funext j r
      rw [map_smul, he j]; rfl
    have hrepr : b₁.repr.symm p' = 0 := by
      simpa [Module.Basis.repr_symm_apply] using hp'0
    have hp'eq : p' = 0 := b₁.repr.symm.injective (by simpa using hrepr)
    have hp'i : p' i = 0 := congrFun (congrArg DFunLike.coe hp'eq) i
    exact Ideal.Quotient.eq_zero_iff_mem.mp hp'i
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, q⟩ hpq
    change φ₁ p + φ₂ q = 0 at hpq
    have hq_in_Kx : φ₂ q ∈ Kx := (q.sum fun j c => c • (b₂ j).1).2
    have hQ₁ : Kx.mkQ (φ₁ p) = 0 := by
      have h1 : Kx.mkQ (φ₁ p + φ₂ q) = 0 := by rw [hpq, map_zero]
      have hq0 : Kx.mkQ (φ₂ q) = 0 := (Submodule.Quotient.mk_eq_zero Kx).mpr hq_in_Kx
      rw [map_add, hq0, add_zero] at h1
      exact h1
    have hp_mem_m : ∀ i : s₁, p i ∈ m := hQ₁_zero_of_sum p hQ₁
    letI := Classical.decEq R
    letI := Classical.decPred (· ∈ m)
    let divX : R → R := fun r =>
      if h0 : r = 0 then 0
      else if hr : r ∈ m then Classical.choose ((Ideal.mem_span_singleton).mp (by rw [← hm]; exact hr : r ∈ Ideal.span ({x} : Set R)))
      else 0
    have hdivX0 : divX 0 = 0 := dif_pos rfl
    have hdivX_spec : ∀ r : R, r ∈ m → x * divX r = r := by
      intro r hr
      by_cases h0 : r = 0
      · simp [divX, h0]
      · simp only [divX, h0, ↓reduceDIte, hr]
        exact (Classical.choose_spec ((Ideal.mem_span_singleton).mp (by rw [← hm]; exact hr : r ∈ Ideal.span ({x} : Set R)))).symm
    let a : s₁ →₀ R := p.mapRange divX hdivX0
    have hφ₁_eq : φ₁ p = x • φ₁ a := by
      change p.sum (fun i r => r • e i) = x • (a.sum fun i r => r • e i)
      rw [Finsupp.smul_sum, Finsupp.sum_mapRange_index (fun _ => by simp)]
      rw [Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, hdivX_spec (p i) (hp_mem_m i)]
    have hφ₁_in_Kx : φ₁ p ∈ Kx := by
      change x • φ₁ p = 0
      rw [hφ₁_eq, ← mul_smul, ← sq, hx2, zero_smul]
    let vW : Kx := ⟨φ₁ p, hφ₁_in_Kx⟩
    let vU : Kx := q.sum fun j c => c • (b₂ j).1
    have hvW : vW ∈ W := ⟨φ₁ a, hφ₁_eq.symm⟩
    have hvU : vU ∈ U := Submodule.sum_mem U fun j _ => U.smul_mem _ (b₂ j).2
    have hv_sum : vW + vU = 0 := by ext; exact hpq
    have hvU_eq : vU = -vW := eq_neg_of_add_eq_zero_right hv_sum
    have hvU_in_W : vU ∈ W := by rw [hvU_eq]; exact W.neg_mem hvW
    have hvU0 : vU = 0 := by
      have : vU ∈ W ⊓ U := ⟨hvU_in_W, hvU⟩
      rw [hWU.inf_eq_bot, Submodule.mem_bot] at this
      exact this
    have hvW0 : vW = 0 := by
      rw [hvU0, add_zero] at hv_sum
      exact hv_sum
    have hq0 : q = 0 := by
      have hU0 : (q.sum fun j c => c • b₂ j) = 0 := by
        apply Subtype.ext
        simpa [vU, Finsupp.sum, AddSubmonoidClass.coe_finsetSum] using hvU0
      have hrepr : b₂.repr.symm q = 0 := by
        simpa [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply] using hU0
      exact b₂.repr.symm.injective (by simpa using hrepr)
    have ha_in_Kx : φ₁ a ∈ Kx := by
      change x • φ₁ a = 0
      rw [← hφ₁_eq]
      exact congrArg Subtype.val hvW0
    have ha_mem_m : ∀ i : s₁, a i ∈ m :=
      hQ₁_zero_of_sum a ((Submodule.Quotient.mk_eq_zero Kx).mpr ha_in_Kx)
    have hp0 : p = 0 := by
      ext i
      have hai : a i ∈ m := ha_mem_m i
      rw [show m = Ideal.span ({x} : Set R) from hm, Ideal.mem_span_singleton] at hai
      rcases hai with ⟨c, hc⟩
      have hpi : p i = x * a i := (hdivX_spec (p i) (hp_mem_m i)).symm
      rw [hpi, hc, ← mul_assoc, ← sq, hx2, zero_mul]; rfl
    exact Prod.ext hp0 hq0
  have hsurj : Function.Surjective φ := by
    intro v
    letI := Classical.decEq k
    let liftK : k → R := fun q =>
      if h0 : q = 0 then 0 else Classical.choose (Ideal.Quotient.mk_surjective q)
    have hliftK0 : liftK 0 = 0 := dif_pos rfl
    have hliftK_spec : ∀ q : k, Ideal.Quotient.mk m (liftK q) = q := by
      intro q
      by_cases h0 : q = 0
      · simp [liftK, h0]
      · simp only [liftK, h0, ↓reduceDIte]
        exact Classical.choose_spec (Ideal.Quotient.mk_surjective q)
    have hlift_Q₁ : ∀ w : N, ∃ p : s₁ →₀ R, w - φ₁ p ∈ Kx := by
      intro w
      let c := b₁.repr (Kx.mkQ w)
      let p : s₁ →₀ R := c.mapRange liftK hliftK0
      refine ⟨p, (Submodule.Quotient.mk_eq_zero Kx).mp ?_⟩
      change Kx.mkQ (w - φ₁ p) = 0
      rw [map_sub, sub_eq_zero]
      have h1 : Kx.mkQ (φ₁ p) = b₁.repr.symm c := by
        rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
        change Kx.mkQ (p.sum fun i r => r • e i) = c.sum fun i q => q • b₁ i
        rw [map_finsuppSum, Finsupp.sum_mapRange_index (fun _ => by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [map_smul, he i]
        change (Ideal.Quotient.mk m (liftK (c i))) • b₁ i = c i • b₁ i
        rw [hliftK_spec]
      rw [h1, b₁.repr.symm_apply_apply]
    rcases hlift_Q₁ v with ⟨p₁, hv₁⟩
    have hv₁_top : (⟨v - φ₁ p₁, hv₁⟩ : Kx) ∈ W ⊔ U := by rw [hWU.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hv₁_top with ⟨w, ⟨v', hv'⟩, u, huU, hwu⟩
    rcases hlift_Q₁ v' with ⟨p₂, hv₂⟩
    have hw_eq : w.1 = φ₁ (x • p₂) := by
      rw [← hv', map_smul]
      have h0 : x • (v' - φ₁ p₂) = 0 := hv₂
      rw [smul_sub] at h0
      exact sub_eq_zero.mp h0
    let q : s₂ →₀ k := b₂.repr ⟨u, huU⟩
    have hu_eq : u.1 = φ₂ q := by
      have h1 : b₂.repr.symm q = ⟨u, huU⟩ := b₂.repr.symm_apply_apply ⟨u, huU⟩
      have h2 := congrArg (fun t : U => t.1.1) h1
      simpa [φ₂, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finset_sum] using h2.symm
    refine ⟨(p₁ + x • p₂, q), ?_⟩
    change φ₁ (p₁ + x • p₂) + φ₂ q = v
    rw [map_add, ← hw_eq, ← hu_eq]
    have hsum : w.1 + u.1 = v - φ₁ p₁ := congrArg Subtype.val hwu
    rw [add_assoc, hsum, add_sub_cancel]
  exact ⟨s₁, s₂, ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩⟩

/-- Part 2 (←): If `(R, m)` is a local ring with `m = Ideal.span {x}` and `x^2 = 0`, then
`EverySPureIsPure R`. -/
private lemma everySPureIsPure_of_local_sq_zero (x : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R))
    (hx2 : x ^ 2 = 0) : EverySPureIsPure R := by
  intro A B C _ _ _ _ _ _ f g hsp
  refine ⟨hsp.1, fun N _ _ => (isShortExact_lTensor_iff hsp.1).mpr ?_⟩
  rcases local_sq_zero_module_decomp R x hm hx2 N with ⟨s₁, s₂, ⟨e⟩⟩
  apply lTensor_injective_of_equiv e
  apply lTensor_prod_injective
  · haveI : Module.Flat R (s₁ →₀ R) := Module.Flat.of_free
    exact Module.Flat.lTensor_preserves_injective_linearMap f hsp.1.1
  · haveI : (IsLocalRing.maximalIdeal R).IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
    haveI : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
      isSimpleModule_quotient_of_isMaximal _ (IsLocalRing.maximalIdeal.isMaximal R)
    exact lTensor_finsupp_injective (hsp.2 (R ⧸ IsLocalRing.maximalIdeal R)).1

/-- Part 2 (→): If `(R, m)` is a local ring with `EverySPureIsPure R`, then `m` is principal and
`m^2 = 0`. -/
private lemma local_sq_zero_of_everySPureIsPure (h : EverySPureIsPure R) :
    ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0 := by
  let m := IsLocalRing.maximalIdeal R
  haveI hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  -- Step 1: Every `x ∈ m` satisfies `x ^ 2 = 0`.
  have hsq : ∀ x ∈ m, x ^ 2 = 0 := by
    intro x hx
    let B := R × (R ⧸ m)
    let gen : B := (x, Ideal.Quotient.mk m 1)
    let A : Submodule R B := Submodule.span R ({gen} : Set B)
    let C := B ⧸ A
    have hse : IsShortExact A.subtype A.mkQ :=
      ⟨Subtype.val_injective, Submodule.mkQ_surjective A, (Submodule.range_subtype A).trans (Submodule.ker_mkQ A).symm⟩
    have hsp : IsSPure A.subtype A.mkQ := by
      refine ⟨hse, fun S _ _ _ => (isShortExact_lTensor_iff hse).mpr ?_⟩
      rcases exists_maximal_equiv_of_isSimple (R := R) (S := S) with ⟨m', hm', ⟨e⟩⟩
      have hm'_eq : m' = m := IsLocalRing.eq_maximalIdeal hm'
      subst hm'_eq
      apply lTensor_injective_of_equiv e.symm
      rw [lTensor_quotient_injective_iff]
      intro a ha
      rcases Submodule.mem_span_singleton.mp a.2 with ⟨r, hr⟩
      have hrm : r ∈ m := by
        have h_snd_zero : ∀ b : B, b ∈ m • (⊤ : Submodule R B) → b.2 = 0 := by
          intro b hb
          refine Submodule.smul_induction_on hb (fun s hs y _ => ?_) (fun y₁ y₂ hy₁ hy₂ => ?_)
          · change Ideal.Quotient.mk m s * y.2 = 0
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, zero_mul]
          · change y₁.2 + y₂.2 = 0
            rw [hy₁, hy₂, add_zero]
        have h0 : a.1.2 = 0 := h_snd_zero a.1 ha
        rw [← hr] at h0
        change Ideal.Quotient.mk m r * Ideal.Quotient.mk m 1 = 0 at h0
        rw [map_one, mul_one, Ideal.Quotient.eq_zero_iff_mem] at h0
        exact h0
      have ha_eq : a = r • ⟨gen, Submodule.subset_span (Set.mem_singleton gen)⟩ := by
        ext
        · exact (congrArg Prod.fst hr).symm
        · exact (congrArg Prod.snd hr).symm
      rw [ha_eq]
      exact Submodule.smul_mem_smul hrm trivial
    have hpure := h A B C A.subtype A.mkQ hsp
    let Ix2 : Ideal R := Ideal.span ({x ^ 2} : Set R)
    have hcrit := (lTensor_quotient_injective_iff Ix2 A.subtype).mp (hpure.2 (R ⧸ Ix2)).1
    let a0 : A := ⟨x • gen, Submodule.smul_mem _ x (Submodule.subset_span (Set.mem_singleton gen))⟩
    have ha0B : A.subtype a0 ∈ Ix2 • (⊤ : Submodule R B) := by
      rw [Submodule.ideal_span_singleton_smul]
      refine ⟨(1, 0), trivial, ?_⟩
      ext
      · change x ^ 2 * 1 = x * x; ring
      · change x ^ 2 • (0 : R ⧸ m) = x • Ideal.Quotient.mk m 1
        rw [smul_zero]
        change (0 : R ⧸ m) = Ideal.Quotient.mk m x * Ideal.Quotient.mk m 1
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul]
    have ha0A := hcrit a0 ha0B
    rw [Submodule.ideal_span_singleton_smul] at ha0A
    rcases ha0A with ⟨⟨y, hyA⟩, _, hy⟩
    rcases Submodule.mem_span_singleton.mp hyA with ⟨r, rfl⟩
    have hfst : x ^ 2 * (r * x) = x * x := by
      have := congrArg (fun t : A => t.1.1) hy
      change x ^ 2 * (r * x) = x * x at this
      exact this
    have hfac : x ^ 2 * (1 - r * x) = 0 := by
      calc x ^ 2 * (1 - r * x) = x * x - x ^ 2 * (r * x) := by ring
        _ = 0 := sub_eq_zero.mpr hfst.symm
    have hunit : IsUnit (1 - r * x) := by
      have hrx : r * x ∈ m := m.mul_mem_left r hx
      have h1 : (1 - r * x) + r * x = 1 := sub_add_cancel 1 (r * x)
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hu | hu
      · exact hu
      · exact absurd hu hrx
    rcases hunit with ⟨u, hu⟩
    calc x ^ 2 = x ^ 2 * ((u : R) * (u⁻¹ : Rˣ)) := by rw [Units.mul_inv, mul_one]
      _ = (x ^ 2 * (1 - r * x)) * (u⁻¹ : Rˣ) := by rw [hu, mul_assoc]
      _ = 0 := by rw [hfac, zero_mul]
  -- Step 2: For any `x, y ∈ m` with `x ≠ 0`, `y ∈ Ideal.span {x}`.
  have hdvd : ∀ x ∈ m, ∀ y ∈ m, x ≠ 0 → y ∈ Ideal.span ({x} : Set R) := by
    intro x hx y hy hx0
    let rel : Submodule R (R × R) := Submodule.span R ({(x, -y)} : Set (R × R))
    let B := (R × R) ⧸ rel
    let e₁ : B := Submodule.Quotient.mk (1, 0)
    let e₂ : B := Submodule.Quotient.mk (0, 1)
    let A : Submodule R B := Submodule.span R ({e₂} : Set B)
    let C := B ⧸ A
    have hse : IsShortExact A.subtype A.mkQ :=
      ⟨Subtype.val_injective, Submodule.mkQ_surjective A, (Submodule.range_subtype A).trans (Submodule.ker_mkQ A).symm⟩
    have hsp : IsSPure A.subtype A.mkQ := by
      refine ⟨hse, fun S _ _ _ => (isShortExact_lTensor_iff hse).mpr ?_⟩
      rcases exists_maximal_equiv_of_isSimple (R := R) (S := S) with ⟨m', hm', ⟨e⟩⟩
      have hm'_eq : m' = m := IsLocalRing.eq_maximalIdeal hm'
      subst hm'_eq
      apply lTensor_injective_of_equiv e.symm
      rw [lTensor_quotient_injective_iff]
      intro a ha
      rcases Submodule.mem_span_singleton.mp a.2 with ⟨r, hr⟩
      have hrm : r ∈ m := by
        have hproj : ∀ b : B, b ∈ m • (⊤ : Submodule R B) →
            ∀ u : R × R, Submodule.Quotient.mk u = b → u.2 ∈ m := by
          intro b hb
          refine Submodule.smul_induction_on hb (fun s hs z _ => ?_) (fun z₁ z₂ hz₁ hz₂ => ?_)
          · intro u hu
            rcases Submodule.Quotient.mk_surjective rel z with ⟨v, rfl⟩
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hu
            rcases Submodule.mem_span_singleton.mp hu with ⟨c, hc⟩
            have h2 : c * (-y) = u.2 - s * v.2 := congrArg Prod.snd hc
            have hu2 : u.2 = s * v.2 + c * (-y) := by
              have := eq_add_of_sub_eq h2.symm
              rw [add_comm] at this
              exact this
            rw [hu2]
            exact m.add_mem (m.mul_mem_right v.2 hs) (m.mul_mem_left c (m.neg_mem hy))
          · intro u hu
            rcases Submodule.Quotient.mk_surjective rel z₁ with ⟨v₁, hv₁⟩
            rcases Submodule.Quotient.mk_surjective rel z₂ with ⟨v₂, hv₂⟩
            have h1 : v₁.2 ∈ m := hz₁ v₁ hv₁
            have h2 : v₂.2 ∈ m := hz₂ v₂ hv₂
            rw [← hv₁, ← hv₂, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq] at hu
            rcases Submodule.mem_span_singleton.mp hu with ⟨c, hc⟩
            have hc2 : c * (-y) = u.2 - (v₁.2 + v₂.2) := congrArg Prod.snd hc
            have hu2 : u.2 = (v₁.2 + v₂.2) + c * (-y) := by
              have := eq_add_of_sub_eq hc2.symm
              rw [add_comm] at this
              exact this
            rw [hu2]
            exact m.add_mem (m.add_mem h1 h2) (m.mul_mem_left c (m.neg_mem hy))
        have hr_mk : Submodule.Quotient.mk (0, r) = a.1 := by
          rw [← hr]
          change Submodule.Quotient.mk (0, r) = r • Submodule.Quotient.mk (0, 1)
          rw [← Submodule.Quotient.mk_smul]
          simp
        exact hproj a.1 ha (0, r) hr_mk
      have ha_eq : a = r • ⟨e₂, Submodule.subset_span (Set.mem_singleton e₂)⟩ := by
        ext; exact hr.symm
      rw [ha_eq]
      exact Submodule.smul_mem_smul hrm trivial
    have hpure := h A B C A.subtype A.mkQ hsp
    let Ix : Ideal R := Ideal.span ({x} : Set R)
    have hcrit := (lTensor_quotient_injective_iff Ix A.subtype).mp (hpure.2 (R ⧸ Ix)).1
    let a0 : A := ⟨y • e₂, Submodule.smul_mem _ y (Submodule.subset_span (Set.mem_singleton e₂))⟩
    have ha0B : A.subtype a0 ∈ Ix • (⊤ : Submodule R B) := by
      rw [Submodule.ideal_span_singleton_smul]
      refine ⟨e₁, trivial, ?_⟩
      change x • (Submodule.Quotient.mk ((1 : R), (0 : R)) : B) = y • (Submodule.Quotient.mk ((0 : R), (1 : R)) : B)
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
      rw [Submodule.Quotient.eq]
      refine Submodule.mem_span_singleton.mpr ⟨1, ?_⟩
      ext <;> simp
    have ha0A := hcrit a0 ha0B
    rw [Submodule.ideal_span_singleton_smul] at ha0A
    rcases ha0A with ⟨⟨z, hzA⟩, _, hz⟩
    rcases Submodule.mem_span_singleton.mp hzA with ⟨r, rfl⟩
    have heq : Submodule.Quotient.mk (0, x * r) = (Submodule.Quotient.mk (0, y) : B) := by
      have h1 : x • (r • e₂) = y • e₂ := congrArg Subtype.val hz
      change x • (r • Submodule.Quotient.mk (0, 1)) = y • Submodule.Quotient.mk (0, 1) at h1
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul] at h1
      simpa [Prod.smul_mk, smul_eq_mul] using h1
    rw [Submodule.Quotient.eq] at heq
    rcases Submodule.mem_span_singleton.mp heq with ⟨c, hc⟩
    have h1 : c * x = 0 := by
      have := congrArg Prod.fst hc
      simpa using this
    have h2 : c * (-y) = x * r - y := by
      have := congrArg Prod.snd hc
      simpa using this
    have h3 : (1 - c) * y = x * r := by
      calc (1 - c) * y = y + c * (-y) := by ring
        _ = y + (x * r - y) := by rw [h2]
        _ = x * r := by ring
    have hsum : (1 - c) + c = 1 := sub_add_cancel 1 c
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [Ideal.mem_span_singleton]
      refine ⟨(u⁻¹ : Rˣ) * r, ?_⟩
      calc y = ((u⁻¹ : Rˣ) * (u : R)) * y := by rw [Units.inv_mul, one_mul]
        _ = (u⁻¹ : Rˣ) * ((1 - c) * y) := by rw [hu, mul_assoc]
        _ = (u⁻¹ : Rˣ) * (x * r) := by rw [h3]
        _ = x * ((u⁻¹ : Rˣ) * r) := by ring
    · exfalso
      have : x = 0 := by
        calc x = ((u⁻¹ : Rˣ) * (u : R)) * x := by rw [Units.inv_mul, one_mul]
          _ = (u⁻¹ : Rˣ) * (c * x) := by rw [hu, mul_assoc]
          _ = 0 := by rw [h1, mul_zero]
      exact hx0 this
  -- Combine Step 1 and Step 2:
  by_cases hbot : m = ⊥
  · exact ⟨0, by change m = Ideal.span ({0} : Set R); rw [hbot, Ideal.span_singleton_zero], by ring⟩
  · have hex : ∃ x ∈ m, x ≠ 0 := by
      by_contra hnone
      apply hbot
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_bot]
      by_contra hx0
      exact hnone ⟨x, hx, hx0⟩
    rcases hex with ⟨x, hx, hx0⟩
    refine ⟨x, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)), hsq x hx⟩
    intro y hy
    exact hdvd x hx y hy hx0

end Part2LocalQ1

section Part3LocalQ2

/-- Part 3: For every commutative local ring `(R, m)` with `m ^ n = ⊥`, `EverySFlatIsFlat R`. -/
private lemma everySFlatIsFlat_of_local_nilpotent (R : Type) [CommRing R] [IsLocalRing R]
    (n : ℕ) (hn : IsLocalRing.maximalIdeal R ^ n = ⊥) : EverySFlatIsFlat R := by
  let m := IsLocalRing.maximalIdeal R
  haveI hm_max : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  haveI : IsSimpleModule R (R ⧸ m) := isSimpleModule_quotient_of_isMaximal m hm_max
  intro M _ _ hM
  let F := FreeWrap R M
  let g : F →ₗ[R] M := (Finsupp.linearCombination R id).comp (freeWrapEquiv R M).toLinearMap
  have hg : Function.Surjective g := fun x => ⟨⟨Finsupp.single x (1 : R)⟩, by
    change Finsupp.linearCombination R id (Finsupp.single x 1) = x
    rw [Finsupp.linearCombination_single, one_smul]
    rfl⟩
  let K : Submodule R F := LinearMap.ker g
  have hse : IsShortExact K.subtype g :=
    ⟨K.injective_subtype, hg, Submodule.range_subtype K⟩
  have hsp : IsSPure K.subtype g := hM (↥K) F K.subtype g hse
  have hS_inj : Function.Injective (LinearMap.lTensor (R ⧸ m) K.subtype) := (hsp.2 (R ⧸ m)).1
  haveI : Module.Flat R F := Module.Flat.of_linearEquiv (freeWrapEquiv R M)
  have hflat : Module.Flat R M := by
    apply flat_of_free_presentation_pure
    intro N _ _
    have hstep : ∀ d : ℕ, d ≤ n →
        Function.Injective (LinearMap.lTensor (↥(m ^ (n - d) • (⊤ : Submodule R N))) K.subtype) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [Nat.sub_zero, hn, Submodule.bot_smul]
        intro x y _
        have hsub : Subsingleton ((⊥ : Submodule R N) ⊗[R] K) := by
          refine ⟨fun a b => ?_⟩
          have h0 : ∀ z : (⊥ : Submodule R N) ⊗[R] K, z = 0 := by
            intro z
            induction z using TensorProduct.induction_on with
            | zero => rfl
            | tmul u k =>
              have hu : u = 0 := Subtype.ext u.2
              rw [hu, TensorProduct.zero_tmul]
            | add z₁ z₂ hz₁ hz₂ => rw [hz₁, hz₂, add_zero]
          rw [h0 a, h0 b]
        exact Subsingleton.elim x y
      | succ d ih =>
        intro hd
        let k := n - (d + 1)
        have hk1 : k + 1 = n - d := by omega
        have hle : m ^ (k + 1) • (⊤ : Submodule R N) ≤ m ^ k • (⊤ : Submodule R N) := by
          apply Submodule.smul_mono_left
          rw [pow_succ]
          exact Ideal.mul_le_left
        let Nk := m ^ k • (⊤ : Submodule R N)
        let Nk1 := m ^ (k + 1) • (⊤ : Submodule R N)
        let inc : Nk1 →ₗ[R] Nk := Submodule.inclusion hle
        let Q := Nk ⧸ LinearMap.range inc
        let q : Nk →ₗ[R] Q := (LinearMap.range inc).mkQ
        have hiq : IsShortExact inc q :=
          ⟨Submodule.inclusion_injective hle, Submodule.mkQ_surjective _, (Submodule.ker_mkQ _).symm⟩
        have hkill : ∀ r ∈ m, ∀ v : Q, r • v = 0 := by
          intro r hr v
          rcases Submodule.Quotient.mk_surjective (LinearMap.range inc) v with ⟨w, rfl⟩
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          have hrw : r • w.1 ∈ Nk1 := by
            have hpow : m ^ (k + 1) • (⊤ : Submodule R N) = m • (m ^ k • (⊤ : Submodule R N)) := by
              rw [pow_succ', mul_smul]
            rw [show Nk1 = m • Nk from hpow]
            exact Submodule.smul_mem_smul hr w.2
          exact ⟨⟨r • w.1, hrw⟩, rfl⟩
        rcases module_equiv_finsupp_quotient m Q hkill with ⟨s, ⟨eQ⟩⟩
        have hQ_inj : Function.Injective (LinearMap.lTensor Q K.subtype) :=
          lTensor_injective_of_equiv eQ (lTensor_finsupp_injective hS_inj)
        have hNk1_inj : Function.Injective (LinearMap.lTensor Nk1 K.subtype) := by
          have hNk1_eq : Nk1 = m ^ (n - d) • (⊤ : Submodule R N) := by dsimp only [Nk1]; rw [hk1]
          rw [hNk1_eq]
          exact ih (by omega)
        exact lTensor_injective_of_shortExact hiq hNk1_inj hQ_inj
    have h0 := hstep n le_rfl
    rw [Nat.sub_self, pow_zero, Ideal.one_eq_top, Submodule.top_smul] at h0
    let K₀ := LinearMap.ker (Finsupp.linearCombination R (id : M → M))
    let eK : K ≃ₗ[R] K₀ :=
      { toFun := fun v => ⟨(freeWrapEquiv R M) v.1, v.2⟩
        invFun := fun v => ⟨(freeWrapEquiv R M).symm v.1, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hcomm : (LinearMap.lTensor N (freeWrapEquiv R M).toLinearMap).comp (LinearMap.lTensor N K.subtype) =
        (LinearMap.lTensor N K₀.subtype).comp (LinearMap.lTensor N eK.toLinearMap) := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]; rfl
    have hcomp_inj : Function.Injective
        ((LinearMap.lTensor N (freeWrapEquiv R M).toLinearMap).comp (LinearMap.lTensor N K.subtype)) :=
      (LinearEquiv.lTensor N (freeWrapEquiv R M)).injective.comp (lTensor_injective_of_equiv Submodule.topEquiv h0)
    rw [hcomm] at hcomp_inj
    intro a b hab
    rcases (LinearEquiv.lTensor N eK).surjective a with ⟨a', rfl⟩
    rcases (LinearEquiv.lTensor N eK).surjective b with ⟨b', rfl⟩
    exact congrArg (LinearEquiv.lTensor N eK) (hcomp_inj hab)
  exact isFlatMod_of_flat

end Part3LocalQ2

section Part4DomainQ2

/-- Part 4: For every commutative integral domain `R`, `EverySFlatIsFlat R` implies every nonzero
prime ideal of `R` is maximal. -/
private lemma isMaximal_of_isPrime_of_everySFlatIsFlat (R : Type) [CommRing R] [IsDomain R]
    (hR : EverySFlatIsFlat R) (p : Ideal R) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    p.IsMaximal := by
  by_contra hnotmax
  haveI : p.IsPrime := hp
  let Q := R ⧸ p
  let K := FractionRing Q
  have hsmul_def : ∀ (r : R) (x : K), r • x = algebraMap Q K (Ideal.Quotient.mk p r) * x :=
    fun r x => by rw [← IsScalarTower.algebraMap_smul Q r x, Algebra.smul_def]; rfl
  -- Step 1: K is s-flat as an R-module.
  have hK_sflat : IsSFlatMod R K := by
    intro A B _ _ _ _ f g hfg
    refine ⟨hfg, fun S _ _ _ => (isShortExact_lTensor_iff hfg).mpr ?_⟩
    rcases exists_maximal_equiv_of_isSimple (R := R) (S := S) with ⟨m, hm, ⟨e⟩⟩
    apply lTensor_injective_of_equiv e.symm
    rw [lTensor_quotient_injective_iff]
    -- Since p is not maximal and m is maximal, m is not contained in p.
    have hex_s : ∃ s ∈ m, s ∉ p := by
      by_contra hnone
      have hle : m ≤ p := fun s hs => by
        by_contra hsp
        exact hnone ⟨s, hs, hsp⟩
      have hmeq : m = p := hm.eq_of_le hp.ne_top hle
      exact hnotmax (hmeq ▸ hm)
    rcases hex_s with ⟨s, hsm, hsp⟩
    have hsK_ne : algebraMap Q K (Ideal.Quotient.mk p s) ≠ 0 := by
      intro h0
      have hq0 : Ideal.Quotient.mk p s = 0 :=
        IsFractionRing.injective Q K (by simpa using h0)
      exact hsp (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
    -- Every b ∈ B can be written as b = s • b' + f a' for some b' ∈ B, a' ∈ A.
    have hdiv : ∀ b : B, ∃ (b' : B) (a' : A), b = s • b' + f a' := by
      intro b
      let y : K := (algebraMap Q K (Ideal.Quotient.mk p s))⁻¹ * g b
      rcases hfg.2.1 y with ⟨b', hb'⟩
      have hgb : g (b - s • b') = 0 := by
        rw [map_sub, map_smul, hb', hsmul_def, ← mul_assoc, mul_inv_cancel₀ hsK_ne, one_mul, sub_self]
      have hker : b - s • b' ∈ LinearMap.range f := by rw [hfg.2.2]; exact hgb
      rcases hker with ⟨a', ha'⟩
      exact ⟨b', a', by rw [ha', add_sub_cancel]⟩
    -- Helper: any element of `m • ⊤` in B can be written as `s • b' + f a'` with `b' ∈ B, a' ∈ m • ⊤`.
    have hdecomp : ∀ z : B, z ∈ m • (⊤ : Submodule R B) →
        ∃ (b' : B) (a' : A), a' ∈ m • (⊤ : Submodule R A) ∧ z = s • b' + f a' := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun r hr b _ => ?_) (fun z₁ z₂ hz₁ hz₂ => ?_)
      · rcases hdiv b with ⟨b', a', hb⟩
        refine ⟨r • b', r • a', Submodule.smul_mem_smul hr trivial, ?_⟩
        rw [hb, smul_add, map_smul, smul_comm]
      · rcases hz₁ with ⟨b₁, a₁, ha₁, rfl⟩
        rcases hz₂ with ⟨b₂, a₂, ha₂, rfl⟩
        refine ⟨b₁ + b₂, a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, ?_⟩
        rw [smul_add, map_add]
        abel
    intro a hfa
    rcases hdecomp (f a) hfa with ⟨b', a', ha', hEq⟩
    have hgb' : g (s • b') = 0 := by
      have h1 : g (f a) = 0 := by
        have : f a ∈ LinearMap.ker g := by rw [← hfg.2.2]; exact ⟨a, rfl⟩
        exact this
      have h2 : g (f a') = 0 := by
        have : f a' ∈ LinearMap.ker g := by rw [← hfg.2.2]; exact ⟨a', rfl⟩
        exact this
      rw [hEq, map_add, h2, add_zero] at h1
      exact h1
    rw [map_smul, hsmul_def] at hgb'
    have hgb'0 : g b' = 0 := (mul_eq_zero.mp hgb').resolve_left hsK_ne
    have hb'_range : b' ∈ LinearMap.range f := by rw [hfg.2.2]; exact hgb'0
    rcases hb'_range with ⟨a'', ha''⟩
    have ha_eq : a = s • a'' + a' := hfg.1 (by rw [map_add, map_smul, ha'', hEq])
    rw [ha_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul hsm trivial) ha'
  -- Step 2: By hR, K is flat, hence torsion-free over the domain R.
  have hK_flat_mod : IsFlatMod R K := hR K hK_sflat
  haveI : Module.Flat R K := flat_of_isFlatMod hK_flat_mod
  haveI htf : Module.IsTorsionFree R K := Module.Flat.isTorsionFree
  -- Step 3: Pick a nonzero element `a ∈ p`; then `a • (1 : K) = 0`, contradicting torsion-freeness.
  have hex_a : ∃ a ∈ p, a ≠ 0 := by
    by_contra hnone
    apply hp0
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    by_contra ha0
    exact hnone ⟨a, ha, ha0⟩
  rcases hex_a with ⟨a, hap, ha0⟩
  have ha_smul : a • (1 : K) = 0 := by
    rw [hsmul_def, Ideal.Quotient.eq_zero_iff_mem.mpr hap, map_zero, zero_mul]
  have h10 : (1 : K) = 0 := (smul_eq_zero.mp ha_smul).resolve_left ha0
  exact one_ne_zero h10

end Part4DomainQ2

end OMA.S_mo_492706

theorem OMA.solution : type_of% @OMA.S_mo_492706.main :=
  ⟨OMA.S_mo_492706.everySFlatIsFlat_of_everySPureIsPure,
   ⟨OMA.S_mo_492706.everySFlatIsFlat_int, OMA.S_mo_492706.not_everySPureIsPure_int⟩,
   fun R _ _ =>
     ⟨OMA.S_mo_492706.local_sq_zero_of_everySPureIsPure R,
      fun ⟨x, hm, hx2⟩ => OMA.S_mo_492706.everySPureIsPure_of_local_sq_zero R x hm hx2⟩,
   fun R _ _ ⟨n, hn⟩ => OMA.S_mo_492706.everySFlatIsFlat_of_local_nilpotent R n hn,
   OMA.S_mo_492706.isMaximal_of_isPrime_of_everySFlatIsFlat⟩
