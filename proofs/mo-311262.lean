import OMAStatements.S_mo_311262

namespace OMA.P_mo_311262

open scoped TensorProduct
open OMA.S_mo_311262

/-- For any `k`-basis `b : Module.Basis ι k M` and `k`-module `N`, `M ⊗_k N ≃ₗ[k] (ι →₀ N)`. -/
private noncomputable def tensorFinsuppEquiv {k M N ι : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (b : Module.Basis ι k M) : (M ⊗[k] N) ≃ₗ[k] (ι →₀ N) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun m =>
          { toFun := fun n => (b.repr m).sum (fun i c => Finsupp.single i (c • n))
            map_add' := fun n₁ n₂ => by
              simp only [smul_add, Finsupp.single_add]
              exact Finsupp.sum_add
            map_smul' := fun c n => by
              simp only [RingHom.id_apply, smul_comm _ c n, ← Finsupp.smul_single]
              rw [Finsupp.smul_sum] }
        map_add' := fun m₁ m₂ => by
          ext n i
          simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [Finsupp.sum_add_index']
          · simp
          · intro j c₁ c₂
            rw [add_smul, Finsupp.single_add]
        map_smul' := fun c m => by
          ext n i
          simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            RingHom.id_apply]
          rw [Finsupp.sum_smul_index' (by simp)]
          simp only [smul_eq_mul, mul_smul, ← Finsupp.smul_single]
          rw [Finsupp.smul_sum] })
    (Finsupp.lsum k (fun i =>
      { toFun := fun n => b i ⊗ₜ[k] n
        map_add' := fun n₁ n₂ => TensorProduct.tmul_add (b i) n₁ n₂
        map_smul' := fun c n => by simp [TensorProduct.tmul_smul] }))
    (by
      apply Finsupp.lhom_ext'
      intro i
      ext n
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, b.repr_self]
      rw [Finsupp.sum_single_index (by simp only [zero_smul, Finsupp.single_zero]), one_smul])
    (by
      apply TensorProduct.ext'
      intro m n
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_finsuppSum]
      simp only [Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
        ← TensorProduct.smul_tmul]
      rw [Finsupp.sum, ← TensorProduct.sum_tmul]
      exact congrArg (· ⊗ₜ[k] n) (b.linearCombination_repr m))

/-- Decomposition `(V ⊗_k R) ≃ₗ[k] (K ⊗_k R) × (W ⊗_k R)` for complementary submodules `K, W`. -/
private noncomputable def tensorProdEquivOfIsCompl {k R V : Type*} [Field k]
    [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
    (K W : Submodule k V) (hKW : IsCompl K W) :
    (V ⊗[k] R) ≃ₗ[k] (K ⊗[k] R) × (W ⊗[k] R) :=
  let eV : V ≃ₗ[k] K × W := (Submodule.prodEquivOfIsCompl K W hKW).symm
  let toF : (V ⊗[k] R) →ₗ[k] (K ⊗[k] R) × (W ⊗[k] R) :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun r => ((eV v).1 ⊗ₜ[k] r, (eV v).2 ⊗ₜ[k] r)
            map_add' := fun r₁ r₂ => by
              ext <;> simp [TensorProduct.tmul_add]
            map_smul' := fun c r => by
              ext <;> simp [TensorProduct.tmul_smul] }
        map_add' := fun v₁ v₂ => by
          ext r <;> simp [map_add, TensorProduct.add_tmul]
        map_smul' := fun c v => by
          ext r <;> simp [map_smul, TensorProduct.smul_tmul'] }
  let inL : (K ⊗[k] R) →ₗ[k] (V ⊗[k] R) :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun r => (x : V) ⊗ₜ[k] r
            map_add' := fun r₁ r₂ => TensorProduct.tmul_add _ r₁ r₂
            map_smul' := fun c r => by simp [TensorProduct.tmul_smul] }
        map_add' := fun x₁ x₂ => by ext r; simp [TensorProduct.add_tmul]
        map_smul' := fun c x => by ext r; simp [TensorProduct.smul_tmul'] }
  let inR : (W ⊗[k] R) →ₗ[k] (V ⊗[k] R) :=
    TensorProduct.lift
      { toFun := fun w =>
          { toFun := fun r => (w : V) ⊗ₜ[k] r
            map_add' := fun r₁ r₂ => TensorProduct.tmul_add _ r₁ r₂
            map_smul' := fun c r => by simp [TensorProduct.tmul_smul] }
        map_add' := fun w₁ w₂ => by ext r; simp [TensorProduct.add_tmul]
        map_smul' := fun c w => by ext r; simp [TensorProduct.smul_tmul'] }
  have hL : toF.comp inL = LinearMap.inl k (K ⊗[k] R) (W ⊗[k] R) := by
    apply TensorProduct.ext'
    intro u r
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, inL, toF, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk, eV, Submodule.prodEquivOfIsCompl_symm_apply_left,
      TensorProduct.zero_tmul]
  have hR : toF.comp inR = LinearMap.inr k (K ⊗[k] R) (W ⊗[k] R) := by
    apply TensorProduct.ext'
    intro w r
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, inR, toF, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk, eV, Submodule.prodEquivOfIsCompl_symm_apply_right,
      TensorProduct.zero_tmul]
  LinearEquiv.ofLinearMap toF (LinearMap.coprod inL inR)
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coprod_apply, map_add]
      have hx : toF (inL x) = (x, 0) := by
        simpa [LinearMap.comp_apply, LinearMap.inl_apply] using LinearMap.congr_fun hL x
      have hy : toF (inR y) = (0, y) := by
        simpa [LinearMap.comp_apply, LinearMap.inr_apply] using LinearMap.congr_fun hR y
      rw [hx, hy, Prod.mk_add_mk, add_zero, zero_add])
    (by
      apply TensorProduct.ext'
      intro v r
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coprod_apply, inL, inR, ← TensorProduct.add_tmul]
      have hsum : ((eV v).1 : V) + ((eV v).2 : V) = v :=
        (Submodule.prodEquivOfIsCompl K W hKW).apply_symm_apply v
      rw [hsum])

private lemma tensorProdEquivOfIsCompl_tmul {k R V : Type*} [Field k]
    [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
    (K W : Submodule k V) (hKW : IsCompl K W) (v : V) (r : R) :
    tensorProdEquivOfIsCompl (R := R) K W hKW (v ⊗ₜ[k] r) =
      (((Submodule.prodEquivOfIsCompl K W hKW).symm v).1 ⊗ₜ[k] r,
       ((Submodule.prodEquivOfIsCompl K W hKW).symm v).2 ⊗ₜ[k] r) := by
  simp [tensorProdEquivOfIsCompl]

/-- Over a perfect field `k` of char `p`, if `W` is complementary to `ker F_V`, then `F_V`
maps any `k`-basis of `W` to a `k`-linearly independent family in `V`. -/
private lemma linearIndependent_frob_basis {k V ι : Type*} [Field k]
    [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p]
    (F_V : V →ₛₗ[frobenius k p] V) (hperf : Function.Surjective (frobenius k p))
    (W : Submodule k V) (hKW : IsCompl (LinearMap.ker F_V) W)
    (bW : Module.Basis ι k W) :
    LinearIndependent k (fun i => F_V (bW i : V)) := by
  classical
  rw [linearIndependent_iff]
  intro g hg
  let d : ι →₀ k :=
    { toFun := fun i => if g i = 0 then 0 else Classical.choose (hperf (g i))
      support := g.support
      mem_support_toFun := fun i => by
        constructor
        · intro hi
          have hgi : g i ≠ 0 := Finsupp.mem_support_iff.mp hi
          simp only [hgi, ↓reduceIte]
          intro h0
          have hspec := Classical.choose_spec (hperf (g i))
          rw [h0, map_zero] at hspec
          exact hgi hspec.symm
        · intro hne
          by_contra hnot
          have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hnot
          simp [hgi] at hne }
  have hd_pow : ∀ i, frobenius k p (d i) = g i := by
    intro i
    change frobenius k p (if g i = 0 then 0 else Classical.choose (hperf (g i))) = g i
    split_ifs with h0
    · rw [h0, map_zero]
    · exact Classical.choose_spec (hperf (g i))
  have hsum_zero : F_V (Finsupp.linearCombination k (fun i => (bW i : V)) d) = 0 := by
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    have h1 : d.sum (fun i c => F_V (c • (bW i : V))) =
        g.sum (fun i c => c • F_V (bW i : V)) := by
      simp only [Finsupp.sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smulₛₗ, hd_pow i]
    rw [h1]
    simpa [Finsupp.linearCombination_apply] using hg
  have hmemK : Finsupp.linearCombination k (fun i => (bW i : V)) d ∈ LinearMap.ker F_V :=
    LinearMap.mem_ker.mpr hsum_zero
  have hmemW : Finsupp.linearCombination k (fun i => (bW i : V)) d ∈ W := by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem W (fun i _ => W.smul_mem (d i) (bW i).2)
  have hbot : Finsupp.linearCombination k (fun i => (bW i : V)) d = 0 := by
    have hinf : Finsupp.linearCombination k (fun i => (bW i : V)) d ∈ LinearMap.ker F_V ⊓ W :=
      ⟨hmemK, hmemW⟩
    rw [hKW.inf_eq_bot] at hinf
    exact (Submodule.mem_bot k).mp hinf
  have hd_zero : d = 0 := by
    have hW0 : Finsupp.linearCombination k bW d = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_zero, Finsupp.linearCombination_apply]
      rw [Finsupp.linearCombination_apply] at hbot
      rw [← hbot]
      exact map_finsuppSum W.subtype d (fun i c => c • bW i)
    exact linearIndependent_iff.mp bW.linearIndependent d hW0
  ext i
  rw [← hd_pow i, hd_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero]

/-- If `v : ι → V` is `k`-linearly independent, then `∑ i, v i ⊗ₜ r_i = 0` in `V ⊗_k R`
implies `r_i = 0` for all `i`. -/
private lemma finsupp_sum_tmul_eq_zero_iff {k R V ι : Type*} [Field k]
    [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
    {v : ι → V} (hv : LinearIndependent k v) (f : ι →₀ R) :
    f.sum (fun i r => v i ⊗ₜ[k] r) = 0 ↔ f = 0 := by
  classical
  constructor
  · intro hsum
    let S : Submodule k V := Submodule.span k (Set.range v)
    rcases Submodule.exists_isCompl S with ⟨U, hSU⟩
    let bS : Module.Basis ι k S := Module.Basis.span hv
    let projS : V →ₗ[k] S :=
      (LinearMap.fst k S U).comp (Submodule.prodEquivOfIsCompl S U hSU).symm.toLinearMap
    have hproj_v : ∀ i, projS (v i) = bS i := by
      intro i
      have hvS : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have h1 : (Submodule.prodEquivOfIsCompl S U hSU).symm (⟨v i, hvS⟩ : S) = (⟨v i, hvS⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left S U hSU ⟨v i, hvS⟩
      change ((Submodule.prodEquivOfIsCompl S U hSU).symm (v i)).1 = bS i
      rw [h1]
      exact (Module.Basis.span_apply hv i).symm
    ext i₀
    let φ : V →ₗ[k] k := (bS.coord i₀).comp projS
    let evalφ : (V ⊗[k] R) →ₗ[k] R :=
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun r => φ x • r
              map_add' := fun r₁ r₂ => smul_add (φ x) r₁ r₂
              map_smul' := fun c r => by
                change φ x • (c • r) = c • (φ x • r)
                exact smul_comm (φ x) c r }
          map_add' := fun x₁ x₂ => by ext r; simp [map_add, add_smul]
          map_smul' := fun c x => by ext r; simp [map_smul, mul_smul] }
    have h0 : evalφ (f.sum (fun i r => v i ⊗ₜ[k] r)) = 0 := by rw [hsum, map_zero]
    rw [map_finsuppSum] at h0
    have hterm : ∀ i, evalφ (v i ⊗ₜ[k] f i) = if i = i₀ then f i else 0 := by
      intro i
      simp only [evalφ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        φ, LinearMap.comp_apply, hproj_v i, bS.coord_apply, bS.repr_self]
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [hi, Finsupp.single_eq_of_ne (Ne.symm hi)]
    have hsum_eval : f.sum (fun i r => evalφ (v i ⊗ₜ[k] r)) = f i₀ := by
      simp only [Finsupp.sum]
      calc ∑ i ∈ f.support, evalφ (v i ⊗ₜ[k] f i)
          = ∑ i ∈ f.support, (if i = i₀ then f i else 0) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
        _ = if i₀ ∈ f.support then f i₀ else 0 := by simp
        _ = f i₀ := by
            split_ifs with hmem
            · rfl
            · exact (Finsupp.notMem_support_iff.mp hmem).symm
    rw [hsum_eval] at h0
    exact h0
  · rintro rfl
    simp

/-- Part 1: `baseChangeMap` is always injective, and
`ker(F_V ⊗ F_R) ≃ₗ[k] (ker F_V ⊗_k R) × (W ⊗_k α_p(R))`. -/
private lemma part1 {k R V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
    (F_V : V →ₛₗ[frobenius k p] V) (hperf : Function.Surjective (frobenius k p)) :
    Function.Injective (baseChangeMap (R := R) p F_V) ∧
    ∀ (W : Submodule k V), IsCompl (LinearMap.ker F_V) W →
      Nonempty (LinearMap.ker (frobTensor (R := R) p F_V) ≃ₗ[k]
        ((LinearMap.ker F_V) ⊗[k] R) × (W ⊗[k] alphaP k R p)) := by
  classical
  have hdecomp : ∀ (W : Submodule k V) (hKW : IsCompl (LinearMap.ker F_V) W),
      Function.Injective (baseChangeMap (R := R) p F_V) ∧
      Nonempty (LinearMap.ker (frobTensor (R := R) p F_V) ≃ₗ[k]
        ((LinearMap.ker F_V) ⊗[k] R) × (W ⊗[k] alphaP k R p)) := by
    intro W hKW
    let K := LinearMap.ker F_V
    let bW := Module.Basis.ofVectorSpace k W
    let eP := tensorProdEquivOfIsCompl (R := R) K W hKW
    let eW := tensorFinsuppEquiv (N := R) bW
    let eVR : (V ⊗[k] R) ≃ₗ[k] (K ⊗[k] R) × (_ →₀ R) :=
      eP.trans (LinearEquiv.prodCongr (LinearEquiv.refl k (K ⊗[k] R)) eW)
    have hbc_eVR : ∀ x : K ⊗[k] R,
        eVR ((baseChangeMap (R := R) p F_V x) : V ⊗[k] R) = (x, 0) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, Submodule.coe_zero]
        rfl
      | tmul u r =>
        have h2 : eP ((u : V) ⊗ₜ[k] r) = (u ⊗ₜ[k] r, 0) := by
          rw [tensorProdEquivOfIsCompl_tmul, Submodule.prodEquivOfIsCompl_symm_apply_left]
          simp
        apply Prod.ext
        · change (eP ((u : V) ⊗ₜ[k] r)).1 = u ⊗ₜ[k] r
          rw [h2]
        · change eW (eP ((u : V) ⊗ₜ[k] r)).2 = 0
          rw [h2, map_zero]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, Submodule.coe_add, hx₁, hx₂, Prod.mk_add_mk, add_zero]
    have hinj : Function.Injective (baseChangeMap (R := R) p F_V) := by
      intro x y hxy
      have h1 := congrArg (fun z : LinearMap.ker (frobTensor (R := R) p F_V) => (eVR z.1).1) hxy
      simpa [hbc_eVR] using h1
    have hmem_iff : ∀ z : V ⊗[k] R,
        z ∈ LinearMap.ker (frobTensor (R := R) p F_V) ↔
        ∀ i, (eVR z).2 i ∈ alphaP k R p := by
      intro z
      let x : K ⊗[k] R := (eVR z).1
      let f := (eVR z).2
      have hz : z = (baseChangeMap (R := R) p F_V x : V ⊗[k] R) +
          f.sum (fun i r => (bW i : V) ⊗ₜ[k] r) := by
        apply eVR.injective
        rw [map_add, hbc_eVR x, map_finsuppSum]
        have hterm : ∀ i r, eVR ((bW i : V) ⊗ₜ[k] r) = (0, Finsupp.single i r) := by
          intro i r
          have h2 : eP ((bW i : V) ⊗ₜ[k] r) = (0, bW i ⊗ₜ[k] r) := by
            rw [tensorProdEquivOfIsCompl_tmul, Submodule.prodEquivOfIsCompl_symm_apply_right]
            simp
          apply Prod.ext
          · change (eP ((bW i : V) ⊗ₜ[k] r)).1 = 0
            rw [h2]
          · change eW (eP ((bW i : V) ⊗ₜ[k] r)).2 = Finsupp.single i r
            rw [h2]
            simp only [eW, tensorFinsuppEquiv, LinearEquiv.coe_ofLinearMap, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk, bW.repr_self]
            rw [Finsupp.sum_single_index (by simp only [zero_smul, Finsupp.single_zero]), one_smul]
        have hsum2 : f.sum (fun i r => eVR ((bW i : V) ⊗ₜ[k] r)) = (0, f) := by
          simp only [Finsupp.sum, hterm]
          apply Prod.ext
          · simp [Prod.fst_sum]
          · rw [Prod.snd_sum]
            exact Finsupp.sum_single f
        rw [hsum2, Prod.mk_add_mk, add_zero, zero_add]
      have hfrob_z : frobTensor (R := R) p F_V z =
          (f.mapRange (fun r => r ^ p) (zero_pow (Fact.out : p.Prime).ne_zero)).sum
            (fun i r => F_V (bW i : V) ⊗ₜ[k] r) := by
        conv_lhs => rw [hz]
        rw [map_add, (baseChangeMap (R := R) p F_V x).2, zero_add, map_finsuppSum]
        rw [Finsupp.sum_mapRange_index (by simp)]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [frobTensor]
      have hli := linearIndependent_frob_basis p F_V hperf W hKW bW
      rw [LinearMap.mem_ker, hfrob_z, finsupp_sum_tmul_eq_zero_iff hli]
      constructor
      · intro h0 i
        have := congrArg (fun g => g i) h0
        simpa [alphaP] using this
      · intro hall
        ext i
        simpa [alphaP] using hall i
    let eA := (tensorFinsuppEquiv (N := alphaP k R p) bW).symm
    let liftA : (↑(Module.Basis.ofVectorSpaceIndex k W) →₀ R) → (↑(Module.Basis.ofVectorSpaceIndex k W) →₀ alphaP k R p) :=
      fun f => f.mapRange (fun r => if hr : r ∈ alphaP k R p then ⟨r, hr⟩ else 0) (by simp)
    let toFun : LinearMap.ker (frobTensor (R := R) p F_V) →ₗ[k]
        (K ⊗[k] R) × (W ⊗[k] alphaP k R p) :=
      { toFun := fun z => ((eVR z.1).1, eA (liftA (eVR z.1).2))
        map_add' := fun z₁ z₂ => by
          apply Prod.ext
          · simp [map_add]
          · change eA (liftA (eVR (z₁.1 + z₂.1)).2) =
              eA (liftA (eVR z₁.1).2) + eA (liftA (eVR z₂.1).2)
            rw [← map_add]
            congr 1
            ext i
            have h1 := (hmem_iff z₁.1).mp z₁.2 i
            have h2 := (hmem_iff z₂.1).mp z₂.2 i
            have h12 : (eVR z₁.1).2 i + (eVR z₂.1).2 i ∈ alphaP k R p :=
              (alphaP k R p).add_mem h1 h2
            simp [liftA, map_add, h1, h2, h12]
        map_smul' := fun c z => by
          apply Prod.ext
          · simp [map_smul]
          · change eA (liftA (eVR (c • z.1)).2) = c • eA (liftA (eVR z.1).2)
            rw [← map_smul]
            congr 1
            ext i
            have h1 := (hmem_iff z.1).mp z.2 i
            have hc1 : c • (eVR z.1).2 i ∈ alphaP k R p := (alphaP k R p).smul_mem c h1
            simp [liftA, map_smul, h1, hc1] }
    let invFun : ((K ⊗[k] R) × (W ⊗[k] alphaP k R p)) →ₗ[k]
        LinearMap.ker (frobTensor (R := R) p F_V) :=
      { toFun := fun p' =>
          ⟨eVR.symm (p'.1, (eA.symm p'.2).mapRange Subtype.val rfl),
           (hmem_iff _).mpr (fun i => by
             simp only [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
             exact (eA.symm p'.2 i).2)⟩
        map_add' := fun p₁ p₂ => by
          apply Subtype.ext
          change eVR.symm _ = eVR.symm _ + eVR.symm _
          rw [← map_add]
          congr 1
          apply Prod.ext
          · rfl
          · ext i
            simp [map_add]
        map_smul' := fun c p' => by
          apply Subtype.ext
          change eVR.symm _ = c • eVR.symm _
          rw [← map_smul]
          congr 1
          apply Prod.ext
          · rfl
          · ext i
            simp [map_smul] }
    have h_left : invFun.comp toFun = LinearMap.id := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change eVR.symm ((eVR z.1).1, (eA.symm (eA (liftA (eVR z.1).2))).mapRange Subtype.val rfl) = z.1
      have h2 : (eA.symm (eA (liftA (eVR z.1).2))).mapRange Subtype.val rfl = (eVR z.1).2 := by
        rw [LinearEquiv.symm_apply_apply]
        ext i
        have hi := (hmem_iff z.1).mp z.2 i
        simp [liftA, hi]
      rw [h2]
      exact eVR.symm_apply_apply z.1
    have h_right : toFun.comp invFun = LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext
      · change (eVR (eVR.symm (x, (eA.symm y).mapRange Subtype.val rfl))).1 = x
        rw [LinearEquiv.apply_symm_apply]
      · change eA (liftA (eVR (eVR.symm (x, (eA.symm y).mapRange Subtype.val rfl))).2) = y
        rw [LinearEquiv.apply_symm_apply]
        have h2 : liftA ((eA.symm y).mapRange Subtype.val rfl) = eA.symm y := by
          ext i
          simp [liftA, (eA.symm y i).2]
        rw [h2, LinearEquiv.apply_symm_apply]
    exact ⟨hinj, ⟨LinearEquiv.ofLinearMap toFun invFun h_right h_left⟩⟩
  rcases Submodule.exists_isCompl (LinearMap.ker F_V) with ⟨W₀, hW₀⟩
  exact ⟨(hdecomp W₀ hW₀).1, fun W hKW => (hdecomp W hKW).2⟩

/-- Part 2: `baseChangeMap` is bijective iff `F_V = 0` or `alphaP k R p = ⊥`. -/
private lemma part2 {k R V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
    (F_V : V →ₛₗ[frobenius k p] V) (hperf : Function.Surjective (frobenius k p)) :
    Function.Bijective (baseChangeMap (R := R) p F_V) ↔
      F_V = 0 ∨ alphaP k R p = ⊥ := by
  classical
  have hp1 := part1 (R := R) p F_V hperf
  have hinj := hp1.1
  rcases Submodule.exists_isCompl (LinearMap.ker F_V) with ⟨W, hKW⟩
  let bW := Module.Basis.ofVectorSpace k W
  let eP := tensorProdEquivOfIsCompl (R := R) (LinearMap.ker F_V) W hKW
  let eW := tensorFinsuppEquiv (N := R) bW
  let eVR := eP.trans (LinearEquiv.prodCongr (LinearEquiv.refl k ((LinearMap.ker F_V) ⊗[k] R)) eW)
  have hbc_eVR : ∀ x : (LinearMap.ker F_V) ⊗[k] R,
      eVR ((baseChangeMap (R := R) p F_V x) : V ⊗[k] R) = (x, 0) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, Submodule.coe_zero]
      rfl
    | tmul u s =>
      have h2 : eP ((u : V) ⊗ₜ[k] s) = (u ⊗ₜ[k] s, 0) := by
        rw [tensorProdEquivOfIsCompl_tmul, Submodule.prodEquivOfIsCompl_symm_apply_left]
        simp
      apply Prod.ext
      · change (eP ((u : V) ⊗ₜ[k] s)).1 = u ⊗ₜ[k] s
        rw [h2]
      · change eW (eP ((u : V) ⊗ₜ[k] s)).2 = 0
        rw [h2, map_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, Submodule.coe_add, hx₁, hx₂, Prod.mk_add_mk, add_zero]
  constructor
  · intro hbij
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hF_ne, hA_ne⟩
    have hW_ex : ∃ v : V, F_V v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hF_ne
      ext v
      exact hall v
    rcases hW_ex with ⟨v, hv⟩
    have hA_ex : ∃ r : R, r ∈ alphaP k R p ∧ r ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hA_ne
      rw [Submodule.eq_bot_iff]
      intro r hr
      exact hall r hr
    rcases hA_ex with ⟨r, hr_mem, hr_ne⟩
    let z : LinearMap.ker (frobTensor (R := R) p F_V) :=
      ⟨v ⊗ₜ[k] r, by
        change frobTensor (R := R) p F_V (v ⊗ₜ[k] r) = 0
        have hr0 : r ^ p = 0 := hr_mem
        simp [frobTensor, hr0]⟩
    rcases hbij.2 z with ⟨x, hx⟩
    have hz2 : (eVR (z : V ⊗[k] R)).2 = 0 := by
      rw [← hx, hbc_eVR x]
    let eV := (Submodule.prodEquivOfIsCompl (LinearMap.ker F_V) W hKW).symm
    have hw_ne : (eV v).2 ≠ 0 := by
      intro h0
      have hv_eq : ((eV v).1 : V) + ((eV v).2 : V) = v :=
        (Submodule.prodEquivOfIsCompl (LinearMap.ker F_V) W hKW).apply_symm_apply v
      rw [h0, Submodule.coe_zero, add_zero] at hv_eq
      apply hv
      rw [← hv_eq]
      exact LinearMap.mem_ker.mp (eV v).1.2
    have htmul_zero : eW ((eV v).2 ⊗ₜ[k] r) = 0 := by
      have h1 : (eVR (v ⊗ₜ[k] r)).2 = eW ((eV v).2 ⊗ₜ[k] r) := by
        change eW (eP (v ⊗ₜ[k] r)).2 = eW ((eV v).2 ⊗ₜ[k] r)
        rw [tensorProdEquivOfIsCompl_tmul]
      rw [← h1]
      exact hz2
    have hne_repr : bW.repr (eV v).2 ≠ 0 := by
      intro hrepr0
      exact hw_ne (bW.repr.injective (by rw [hrepr0, map_zero]))
    rcases Finsupp.ne_iff.mp hne_repr with ⟨i₀, hi₀⟩
    have hcoeff := congrArg (fun g => g i₀) htmul_zero
    have hval : (eW ((eV v).2 ⊗ₜ[k] r)) i₀ = (bW.repr (eV v).2 i₀) • r := by
      simp only [eW, tensorFinsuppEquiv, LinearEquiv.coe_ofLinearMap, TensorProduct.lift.tmul,
        LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        simp [Finsupp.single_eq_of_ne hji.symm]
      · intro hnot
        exact absurd (Finsupp.mem_support_iff.mpr hi₀) hnot
    rw [hval, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hsmul0 : (bW.repr (eV v).2 i₀)⁻¹ • ((bW.repr (eV v).2 i₀) • r) = 0 := by
      rw [hcoeff, smul_zero]
    rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at hsmul0
    exact hr_ne hsmul0
  · intro hdisj
    refine ⟨hinj, ?_⟩
    intro z
    refine ⟨(eVR z.1).1, ?_⟩
    apply Subtype.ext
    apply eVR.injective
    rw [hbc_eVR]
    apply Prod.ext
    · rfl
    · ext i
      change 0 = (eVR z.1).2 i
      rcases hdisj with hF0 | hA0
      · have hWbot : W = ⊥ := by
          have hKtop : LinearMap.ker F_V = ⊤ := by
            rw [Submodule.eq_top_iff']
            intro v
            simp [hF0]
          rw [hKtop] at hKW
          exact eq_bot_iff.mpr (by rw [← hKW.inf_eq_bot]; exact le_inf le_top le_rfl)
        have hi0 : (bW i : W) = 0 := by
          apply Subtype.ext
          have hm : (bW i : V) ∈ (⊥ : Submodule k V) := hWbot ▸ (bW i).2
          exact (Submodule.mem_bot k).mp hm
        exact absurd hi0 (bW.ne_zero i)
      · have hz_eq : z.1 = (baseChangeMap (R := R) p F_V (eVR z.1).1 : V ⊗[k] R) +
            (eVR z.1).2.sum (fun j r => (bW j : V) ⊗ₜ[k] r) := by
          apply eVR.injective
          rw [map_add, hbc_eVR, map_finsuppSum]
          have hterm : ∀ j r, eVR ((bW j : V) ⊗ₜ[k] r) = (0, Finsupp.single j r) := by
            intro j r
            have h2 : eP ((bW j : V) ⊗ₜ[k] r) = (0, bW j ⊗ₜ[k] r) := by
              rw [tensorProdEquivOfIsCompl_tmul, Submodule.prodEquivOfIsCompl_symm_apply_right]
              simp
            apply Prod.ext
            · change (eP ((bW j : V) ⊗ₜ[k] r)).1 = 0
              rw [h2]
            · change eW (eP ((bW j : V) ⊗ₜ[k] r)).2 = Finsupp.single j r
              rw [h2]
              simp only [eW, tensorFinsuppEquiv, LinearEquiv.coe_ofLinearMap,
                TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, bW.repr_self]
              rw [Finsupp.sum_single_index (by simp only [zero_smul, Finsupp.single_zero]), one_smul]
          have hsum2 : (eVR z.1).2.sum (fun j r => eVR ((bW j : V) ⊗ₜ[k] r)) =
              (0, (eVR z.1).2) := by
            simp only [Finsupp.sum, hterm]
            apply Prod.ext
            · simp [Prod.fst_sum]
            · rw [Prod.snd_sum]
              exact Finsupp.sum_single (eVR z.1).2
          rw [hsum2, Prod.mk_add_mk, add_zero, zero_add]
        have hfrob0 : ((eVR z.1).2.mapRange (fun r => r ^ p)
            (zero_pow (Fact.out : p.Prime).ne_zero)).sum
            (fun j r => F_V (bW j : V) ⊗ₜ[k] r) = 0 := by
          have h0 : frobTensor (R := R) p F_V z.1 = 0 := z.2
          rw [hz_eq, map_add, (baseChangeMap (R := R) p F_V (eVR z.1).1).2, zero_add,
            map_finsuppSum] at h0
          rw [Finsupp.sum_mapRange_index (by simp)]
          simpa [frobTensor] using h0
        have hli := linearIndependent_frob_basis p F_V hperf W hKW bW
        have hmap0 := (finsupp_sum_tmul_eq_zero_iff hli _).mp hfrob0
        have hpow0 : ((eVR z.1).2 i) ^ p = 0 := by
          simpa using congrArg (fun g => g i) hmap0
        have hmemA : (eVR z.1).2 i ∈ alphaP k R p := hpow0
        rw [hA0] at hmemA
        exact ((Submodule.mem_bot k).mp hmemA).symm

/-- Part 3: Full `H^1_fl(X_R, α_p)` base-change criterion. -/
private lemma part3 {k R V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
    (F_V : V →ₛₗ[frobenius k p] V) (hperf : Function.Surjective (frobenius k p)) :
    (Function.Surjective (frobenius R p) ∧
        Function.Bijective (baseChangeMap (R := R) p F_V)) ↔
      Function.Bijective (frobenius R p) ∨
        (F_V = 0 ∧ Function.Surjective (frobenius R p)) := by
  have hinj_iff : Function.Injective (frobenius R p) ↔ alphaP k R p = ⊥ := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h
      rw [Submodule.eq_bot_iff]
      intro r hr
      have hrp : frobenius R p r = 0 := by
        rw [frobenius_def]
        exact hr
      exact h r hrp
    · intro h r hr
      have hmem : r ∈ alphaP k R p := by
        change r ^ p = 0
        rwa [← frobenius_def]
      rw [h] at hmem
      exact (Submodule.mem_bot k).mp hmem
  rw [part2 (R := R) p F_V hperf]
  unfold Function.Bijective
  rw [hinj_iff]
  tauto

/-- Square-zero dual numbers `k[ε]/(ε^2)` for witnessing the `α_p(R) ≠ ⊥` obstruction. -/
private structure DualNum (k : Type) where
  fst : k
  snd : k

private lemma dualNum_ext {k : Type} {x y : DualNum k}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

private instance instCommRingDualNum {k : Type} [Field k] : CommRing (DualNum k) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  add_assoc x y z := dualNum_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add x := dualNum_ext (zero_add _) (zero_add _)
  add_zero x := dualNum_ext (add_zero _) (add_zero _)
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := dualNum_ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n x := dualNum_ext (succ_nsmul _ _) (succ_nsmul _ _)
  neg x := ⟨-x.fst, -x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul_zero' x := dualNum_ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n x := dualNum_ext
    (show ((n.succ : ℤ) • x.fst) = (n : ℤ) • x.fst + x.fst by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (show ((n.succ : ℤ) • x.snd) = (n : ℤ) • x.snd + x.snd by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := dualNum_ext
    (show (Int.negSucc n • x.fst) = -((n.succ : ℤ) • x.fst) by rw [negSucc_zsmul]; simp)
    (show (Int.negSucc n • x.snd) = -((n.succ : ℤ) • x.snd) by rw [negSucc_zsmul]; simp)
  neg_add_cancel x := dualNum_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := dualNum_ext (add_comm _ _) (add_comm _ _)
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩
  left_distrib x y z := dualNum_ext
    (show x.fst * (y.fst + z.fst) = x.fst * y.fst + x.fst * z.fst by ring)
    (show x.fst * (y.snd + z.snd) + x.snd * (y.fst + z.fst) =
      (x.fst * y.snd + x.snd * y.fst) + (x.fst * z.snd + x.snd * z.fst) by ring)
  right_distrib x y z := dualNum_ext
    (show (x.fst + y.fst) * z.fst = x.fst * z.fst + y.fst * z.fst by ring)
    (show (x.fst + y.fst) * z.snd + (x.snd + y.snd) * z.fst =
      (x.fst * z.snd + x.snd * z.fst) + (y.fst * z.snd + y.snd * z.fst) by ring)
  zero_mul x := dualNum_ext (zero_mul _)
    (show 0 * x.snd + 0 * x.fst = 0 by simp)
  mul_zero x := dualNum_ext (mul_zero _)
    (show x.fst * 0 + x.snd * 0 = 0 by simp)
  mul_assoc x y z := dualNum_ext
    (show x.fst * y.fst * z.fst = x.fst * (y.fst * z.fst) by ring)
    (show x.fst * y.fst * z.snd + (x.fst * y.snd + x.snd * y.fst) * z.fst =
      x.fst * (y.fst * z.snd + y.snd * z.fst) + x.snd * (y.fst * z.fst) by ring)
  one := ⟨1, 0⟩
  one_mul x := dualNum_ext (one_mul _)
    (show 1 * x.snd + 0 * x.fst = x.snd by simp)
  mul_one x := dualNum_ext (mul_one _)
    (show x.fst * 0 + x.snd * 1 = x.snd by simp)
  mul_comm x y := dualNum_ext (mul_comm _ _)
    (show x.fst * y.snd + x.snd * y.fst = y.fst * x.snd + y.snd * x.fst by ring)

private def dualAlgebraMap (k : Type) [Field k] : k →+* DualNum k where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' a b := dualNum_ext rfl (show (0 : k) = a * 0 + 0 * b by simp)
  map_zero' := rfl
  map_add' a b := dualNum_ext rfl (show (0 : k) = 0 + 0 by simp)

private instance instAlgebraDualNum {k : Type} [Field k] : Algebra k (DualNum k) :=
  (dualAlgebraMap k).toAlgebra

private lemma dualNum_natCast {k : Type} [Field k] (n : ℕ) :
    (n : DualNum k) = ⟨(n : k), 0⟩ := by
  induction n with
  | zero => exact dualNum_ext (Nat.cast_zero (R := k)).symm rfl
  | succ m hm =>
    rw [Nat.cast_succ, Nat.cast_succ, hm]
    exact dualNum_ext rfl (show (0 : k) + 0 = 0 by simp)

private lemma dualNum_charP {k : Type} [Field k] (p : ℕ) [CharP k p] : CharP (DualNum k) p := by
  refine ⟨fun n => ?_⟩
  rw [dualNum_natCast]
  constructor
  · intro h
    have hf : (n : k) = 0 := congrArg DualNum.fst h
    exact (CharP.cast_eq_zero_iff k p n).mp hf
  · intro h
    have hf : (n : k) = 0 := (CharP.cast_eq_zero_iff k p n).mpr h
    exact dualNum_ext hf rfl

private lemma addMonoidAlgebra_natCast {k : Type} [Field k] (n : ℕ) :
    (n : AddMonoidAlgebra k ℕ) = AddMonoidAlgebra.single 0 (n : k) := by
  induction n with
  | zero => simp
  | succ m hm =>
    rw [Nat.cast_succ, Nat.cast_succ, hm, AddMonoidAlgebra.single_add]
    rfl

private lemma addMonoidAlgebra_charP {k : Type} [Field k] (p : ℕ) [CharP k p] :
    CharP (AddMonoidAlgebra k ℕ) p := by
  refine ⟨fun n => ?_⟩
  rw [addMonoidAlgebra_natCast]
  constructor
  · intro h
    have h0 : (n : k) = 0 := by
      have := congrArg (fun f : AddMonoidAlgebra k ℕ => f.coeff 0) h
      simpa using this
    exact (CharP.cast_eq_zero_iff k p n).mp h0
  · intro h
    have h0 : (n : k) = 0 := (CharP.cast_eq_zero_iff k p n).mpr h
    simp [h0]

/-- Part 4: Independent explicit witnesses of both obstructions over any field `k` of char `p`. -/
private lemma part4 {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : CharP R p),
      alphaP k R p = ⊥ ∧ ¬ Function.Surjective (frobenius R p)) ∧
    (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : CharP R p),
      alphaP k R p ≠ ⊥ ∧
      ¬ Function.Bijective (baseChangeMap (k := k) (R := R) (V := k) p
        { toFun := frobenius k p
          map_add' := map_add (frobenius k p)
          map_smul' := fun c x => by
            change frobenius k p (c * x) = frobenius k p c * frobenius k p x
            exact map_mul (frobenius k p) c x })) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · have : CharP (AddMonoidAlgebra k ℕ) p := addMonoidAlgebra_charP p
    let algRingHom : k →+* AddMonoidAlgebra k ℕ :=
      { toFun := fun c => AddMonoidAlgebra.single 0 c
        map_one' := rfl
        map_mul' := fun a b => by simp [AddMonoidAlgebra.single_mul_single]
        map_zero' := by simp
        map_add' := fun a b => by simp [AddMonoidAlgebra.single_add] }
    let algInst : Algebra k (AddMonoidAlgebra k ℕ) := algRingHom.toAlgebra
    refine ⟨AddMonoidAlgebra k ℕ, inferInstance, algInst, inferInstance, ?_, ?_⟩
    · have hpow_mul : ∀ (f : AddMonoidAlgebra k ℕ) (n : ℕ),
          (f ^ p).coeff (p * n) = (f.coeff n) ^ p := by
        intro f
        induction f using AddMonoidAlgebra.induction_linear with
        | zero =>
          intro n
          rw [zero_pow hp.ne_zero]
          simp [zero_pow hp.ne_zero]
        | add f₁ f₂ hf₁ hf₂ =>
          intro n
          rw [add_pow_char, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, hf₁ n, hf₂ n, add_pow_char]
        | single m a =>
          intro n
          rw [AddMonoidAlgebra.single_pow, smul_eq_mul, AddMonoidAlgebra.coeff_single,
            AddMonoidAlgebra.coeff_single]
          by_cases hmn : m = n
          · subst hmn
            simp
          · have hne : p * m ≠ p * n := fun h => hmn (Nat.eq_of_mul_eq_mul_left hp.pos h)
            rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hmn),
              zero_pow hp.ne_zero]
      refine eq_bot_iff.mpr ?_
      intro f hf
      have hf0 : f ^ p = 0 := hf
      have hfeq0 : f = 0 := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro n
        have h1 : (f.coeff n) ^ p = 0 := by
          rw [← hpow_mul f n, hf0]
          rfl
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        exact eq_zero_of_pow_eq_zero h1
      rw [hfeq0]
      exact Submodule.zero_mem _
    · intro hsurj
      rcases hsurj (AddMonoidAlgebra.single 1 (1 : k)) with ⟨f, hf⟩
      have hcoeff1 : ∀ g : AddMonoidAlgebra k ℕ, (g ^ p).coeff 1 = 0 := by
        intro g
        induction g using AddMonoidAlgebra.induction_linear with
        | zero =>
          rw [zero_pow hp.ne_zero]
          rfl
        | add g₁ g₂ hg₁ hg₂ =>
          rw [add_pow_char, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg₁, hg₂, add_zero]
        | single m a =>
          rw [AddMonoidAlgebra.single_pow, smul_eq_mul, AddMonoidAlgebra.coeff_single]
          have hne : p * m ≠ 1 := by
            intro h
            exact hp.not_dvd_one ⟨m, h.symm⟩
          exact Finsupp.single_eq_of_ne hne.symm
      have h1 : (AddMonoidAlgebra.single 1 (1 : k)).coeff 1 = 0 := by
        rw [← hf, frobenius_def]
        exact hcoeff1 f
      simp at h1
  · have : CharP (DualNum k) p := dualNum_charP p
    refine ⟨DualNum k, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · intro hbot
      let ε : DualNum k := ⟨0, 1⟩
      have hε2 : ε * ε = 0 := dualNum_ext
        (show (0 : k) * 0 = 0 by simp)
        (show (0 : k) * 1 + 1 * 0 = 0 by simp)
      have hεp : ε ^ p = 0 := by
        have hsplit : p = 2 + (p - 2) := by omega
        rw [hsplit, pow_add, pow_two, hε2, zero_mul]
      have hmem : ε ∈ alphaP k (DualNum k) p := hεp
      rw [hbot] at hmem
      have h0 : ε = 0 := (Submodule.mem_bot k).mp hmem
      exact one_ne_zero (congrArg DualNum.snd h0)
    · intro hbij
      let Fk : k →ₛₗ[frobenius k p] k :=
        { toFun := frobenius k p
          map_add' := map_add (frobenius k p)
          map_smul' := fun c x => by
            change frobenius k p (c * x) = frobenius k p c * frobenius k p x
            exact map_mul (frobenius k p) c x }
      let ε : DualNum k := ⟨0, 1⟩
      have hε2 : ε * ε = 0 := dualNum_ext
        (show (0 : k) * 0 = 0 by simp)
        (show (0 : k) * 1 + 1 * 0 = 0 by simp)
      have hεp : ε ^ p = 0 := by
        have hsplit : p = 2 + (p - 2) := by omega
        rw [hsplit, pow_add, pow_two, hε2, zero_mul]
      let z : LinearMap.ker (frobTensor (R := DualNum k) p Fk) :=
        ⟨(1 : k) ⊗ₜ[k] ε, by
          change frobTensor (R := DualNum k) p Fk ((1 : k) ⊗ₜ[k] ε) = 0
          simp [frobTensor, hεp]⟩
      rcases hbij.2 z with ⟨x, hx⟩
      have hker0 : ∀ u : LinearMap.ker Fk, u = 0 := by
        intro u
        apply Subtype.ext
        have hu : (u : k) ^ p = 0 := by
          have h1 : Fk (u : k) = 0 := LinearMap.mem_ker.mp u.2
          rw [← frobenius_def]
          exact h1
        exact eq_zero_of_pow_eq_zero hu
      have hx_all : ∀ y : (LinearMap.ker Fk) ⊗[k] DualNum k, y = 0 := by
        intro y
        induction y using TensorProduct.induction_on with
        | zero => rfl
        | tmul u r => rw [hker0 u, TensorProduct.zero_tmul]
        | add y₁ y₂ hy₁ hy₂ => rw [hy₁, hy₂, add_zero]
      rw [hx_all x, map_zero] at hx
      have hz0 : (1 : k) ⊗ₜ[k] ε = (0 : k ⊗[k] DualNum k) :=
        (congrArg Subtype.val hx).symm
      let eval : (k ⊗[k] DualNum k) →ₗ[k] DualNum k :=
        TensorProduct.lift
          { toFun := fun c =>
              { toFun := fun d => c • d
                map_add' := smul_add c
                map_smul' := fun a d => by
                  change c • (a • d) = a • (c • d)
                  exact smul_comm c a d }
            map_add' := fun c₁ c₂ => by ext d; simp [add_smul]
            map_smul' := fun a c => by ext d; simp [mul_smul] }
      have hε0 : ε = 0 := by
        have h1 := congrArg eval hz0
        simpa [eval] using h1
      exact one_ne_zero (congrArg DualNum.snd hε0)

end OMA.P_mo_311262

theorem OMA.solution : type_of% @OMA.S_mo_311262.main :=
  ⟨fun p _ _ _ F_V hperf => OMA.P_mo_311262.part1 p F_V hperf,
   fun p _ _ _ F_V hperf => OMA.P_mo_311262.part2 p F_V hperf,
   fun p _ _ _ F_V hperf => OMA.P_mo_311262.part3 p F_V hperf,
   fun p _ _ => OMA.P_mo_311262.part4 p⟩
