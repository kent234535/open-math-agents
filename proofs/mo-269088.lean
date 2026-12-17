import OMAStatements.S_mo_269088
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Proof of `mo-269088`: Equivalent Condition for the C*-Algebra Künneth Formula

Follows Schochet (1982), *Topological methods for C*-algebras II*, Remark 4.9 and
Theorem 4.1:
1. From Condition `(1)` and geometric free resolutions, we first establish the
   Künneth isomorphism `α(A, B)` for all nuclear `A` (with no freeness assumption
   on `K_*(A)`) whenever `K_*(B)` is free.
2. Applying this to a geometric free resolution `0 → C_B → F_B → B → 0` of an
   arbitrary separable `B` yields the full Künneth short exact sequence
   `0 → (K_*(A) ⊗ K_*(B))_i → K_i(A ⊗ B) → ker(1_{K_*(A)} ⊗ v_*)_{i+1} → 0`.
3. When `K_*(B)` is torsion-free over `ℤ`, it is flat (`ℤ` is a Bézout domain),
   so `1_{K_*(A)} ⊗ v_*` is injective via a free-presentation diagram chase,
   forcing the `Tor` term to vanish and `α(A, B)` to be an isomorphism.
4. Conversely, the Künneth isomorphism for torsion-free `K_*(B)` immediately
   implies Condition `(1)` via naturality of `α(-, B)`.
-/

open OMA.S_mo_269088

section Helpers

universe u

private lemma tensor_map_bijective
    {M₁ M₂ N₁ N₂ : Type u}
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁] [AddCommGroup N₂]
    {f : M₁ →ₗ[ℤ] M₂} {g : N₁ →ₗ[ℤ] N₂}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    Function.Bijective (TensorProduct.map f g) := by
  let ef := LinearEquiv.ofBijective f hf
  let eg := LinearEquiv.ofBijective g hg
  have h : TensorProduct.map f g = (TensorProduct.congr ef eg).toLinearMap := rfl
  rw [h]
  exact (TensorProduct.congr ef eg).bijective

private lemma gradedTensorMap_bijective
    {G' G'' H' H'' : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G' i)] [∀ i, AddCommGroup (G'' i)]
    [∀ i, AddCommGroup (H' i)] [∀ i, AddCommGroup (H'' i)]
    {f : ∀ i, G' i →ₗ[ℤ] G'' i} {g : ∀ i, H' i →ₗ[ℤ] H'' i}
    (hf : ∀ i, Function.Bijective (f i))
    (hg : ∀ i, Function.Bijective (g i))
    (i : ZMod 2) :
    Function.Bijective (gradedTensorMap f g i) := by
  have h0 := tensor_map_bijective (hf 0) (hg i)
  have h1 := tensor_map_bijective (hf 1) (hg (i + 1))
  constructor
  · intro x y hxy
    have hfst : TensorProduct.map (f 0) (g i) x.1 = TensorProduct.map (f 0) (g i) y.1 :=
      congrArg Prod.fst hxy
    have hsnd : TensorProduct.map (f 1) (g (i + 1)) x.2 =
        TensorProduct.map (f 1) (g (i + 1)) y.2 :=
      congrArg Prod.snd hxy
    exact Prod.ext (h0.1 hfst) (h1.1 hsnd)
  · intro y
    rcases h0.2 y.1 with ⟨x1, hx1⟩
    rcases h1.2 y.2 with ⟨x2, hx2⟩
    exact ⟨(x1, x2), Prod.ext hx1 hx2⟩

private lemma gradedTensorMap_rTensor_injective
    {G' G'' H : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G' i)] [∀ i, AddCommGroup (G'' i)] [∀ i, AddCommGroup (H i)]
    [∀ i, Module.Flat ℤ (H i)]
    {f : ∀ i, G' i →ₗ[ℤ] G'' i}
    (hf : ∀ i, Function.Injective (f i))
    (i : ZMod 2) :
    Function.Injective (gradedTensorMap (H' := H) (H'' := H) f (fun _ => LinearMap.id) i) := by
  have h0 : Function.Injective ((f 0).rTensor (H i)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (f 0) (hf 0)
  have h1 : Function.Injective ((f 1).rTensor (H (i + 1))) :=
    Module.Flat.rTensor_preserves_injective_linearMap (f 1) (hf 1)
  intro x y hxy
  have hfst : (f 0).rTensor (H i) x.1 = (f 0).rTensor (H i) y.1 := congrArg Prod.fst hxy
  have hsnd : (f 1).rTensor (H (i + 1)) x.2 = (f 1).rTensor (H (i + 1)) y.2 :=
    congrArg Prod.snd hxy
  exact Prod.ext (h0 hfst) (h1 hsnd)

private lemma gradedTensorMap_rTensor_exact
    {G₁ G₂ G₃ H : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G₁ i)] [∀ i, AddCommGroup (G₂ i)]
    [∀ i, AddCommGroup (G₃ i)] [∀ i, AddCommGroup (H i)]
    {f : ∀ i, G₁ i →ₗ[ℤ] G₂ i} {g : ∀ i, G₂ i →ₗ[ℤ] G₃ i}
    (hex : ∀ i, Function.Exact (f i) (g i))
    (hsurj : ∀ i, Function.Surjective (g i))
    (i : ZMod 2) :
    Function.Exact
      (gradedTensorMap (H' := H) (H'' := H) f (fun _ => LinearMap.id) i)
      (gradedTensorMap (H' := H) (H'' := H) g (fun _ => LinearMap.id) i) := by
  have h0 := rTensor_exact (H i) (hex 0) (hsurj 0)
  have h1 := rTensor_exact (H (i + 1)) (hex 1) (hsurj 1)
  intro y
  constructor
  · intro hy
    have hy1 : (g 0).rTensor (H i) y.1 = 0 := congrArg Prod.fst hy
    have hy2 : (g 1).rTensor (H (i + 1)) y.2 = 0 := congrArg Prod.snd hy
    rcases (h0 y.1).mp hy1 with ⟨x1, hx1⟩
    rcases (h1 y.2).mp hy2 with ⟨x2, hx2⟩
    exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
  · rintro ⟨x, rfl⟩
    exact Prod.ext ((h0 _).mpr ⟨x.1, rfl⟩) ((h1 _).mpr ⟨x.2, rfl⟩)

private lemma gradedTensorMap_rTensor_surjective
    {G₂ G₃ H : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G₂ i)] [∀ i, AddCommGroup (G₃ i)] [∀ i, AddCommGroup (H i)]
    {g : ∀ i, G₂ i →ₗ[ℤ] G₃ i}
    (hsurj : ∀ i, Function.Surjective (g i))
    (i : ZMod 2) :
    Function.Surjective (gradedTensorMap (H' := H) (H'' := H) g (fun _ => LinearMap.id) i) := by
  have h0 := LinearMap.rTensor_surjective (H i) (hsurj 0)
  have h1 := LinearMap.rTensor_surjective (H (i + 1)) (hsurj 1)
  intro y
  rcases h0 y.1 with ⟨x1, hx1⟩
  rcases h1 y.2 with ⟨x2, hx2⟩
  exact ⟨(x1, x2), Prod.ext hx1 hx2⟩

private lemma gradedTensorMap_lTensor_exact
    {G H₁ H₂ H₃ : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (H₁ i)]
    [∀ i, AddCommGroup (H₂ i)] [∀ i, AddCommGroup (H₃ i)]
    {f : ∀ i, H₁ i →ₗ[ℤ] H₂ i} {g : ∀ i, H₂ i →ₗ[ℤ] H₃ i}
    (hex : ∀ i, Function.Exact (f i) (g i))
    (hsurj : ∀ i, Function.Surjective (g i))
    (i : ZMod 2) :
    Function.Exact
      (gradedTensorMap (G' := G) (G'' := G) (fun _ => LinearMap.id) f i)
      (gradedTensorMap (G' := G) (G'' := G) (fun _ => LinearMap.id) g i) := by
  have h0 := lTensor_exact (G 0) (hex i) (hsurj i)
  have h1 := lTensor_exact (G 1) (hex (i + 1)) (hsurj (i + 1))
  intro y
  constructor
  · intro hy
    have hy1 : (g i).lTensor (G 0) y.1 = 0 := congrArg Prod.fst hy
    have hy2 : (g (i + 1)).lTensor (G 1) y.2 = 0 := congrArg Prod.snd hy
    rcases (h0 y.1).mp hy1 with ⟨x1, hx1⟩
    rcases (h1 y.2).mp hy2 with ⟨x2, hx2⟩
    exact ⟨(x1, x2), Prod.ext hx1 hx2⟩
  · rintro ⟨x, rfl⟩
    exact Prod.ext ((h0 _).mpr ⟨x.1, rfl⟩) ((h1 _).mpr ⟨x.2, rfl⟩)

private lemma gradedTensorMap_lTensor_surjective
    {G H₂ H₃ : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (H₂ i)] [∀ i, AddCommGroup (H₃ i)]
    {g : ∀ i, H₂ i →ₗ[ℤ] H₃ i}
    (hsurj : ∀ i, Function.Surjective (g i))
    (i : ZMod 2) :
    Function.Surjective (gradedTensorMap (G' := G) (G'' := G) (fun _ => LinearMap.id) g i) := by
  have h0 := LinearMap.lTensor_surjective (G 0) (hsurj i)
  have h1 := LinearMap.lTensor_surjective (G 1) (hsurj (i + 1))
  intro y
  rcases h0 y.1 with ⟨x1, hx1⟩
  rcases h1 y.2 with ⟨x2, hx2⟩
  exact ⟨(x1, x2), Prod.ext hx1 hx2⟩

private lemma lTensor_injective_of_flat_coker
    {M K F B : Type u}
    [AddCommGroup M] [AddCommGroup K] [AddCommGroup F] [AddCommGroup B]
    [Module.Flat ℤ B]
    {v : K →ₗ[ℤ] F} {μ : F →ₗ[ℤ] B}
    (hv : Function.Injective v)
    (hex : Function.Exact v μ)
    (hμ : Function.Surjective μ) :
    Function.Injective (v.lTensor M) := by
  let P := M →₀ ℤ
  let π : P →ₗ[ℤ] M := Finsupp.linearCombination ℤ id
  have hπ : Function.Surjective π := fun m =>
    ⟨Finsupp.single m 1, by dsimp [π]; rw [Finsupp.linearCombination_apply, Finsupp.sum_single_index (zero_smul ℤ m), one_smul]; rfl⟩
  let R := LinearMap.ker π
  let ι : R →ₗ[ℤ] P := R.subtype
  have hι : Function.Injective ι := Submodule.injective_subtype R
  have hex_R : Function.Exact ι π := by
    rw [LinearMap.exact_iff]
    exact (Submodule.range_subtype R).symm
  have hπ_K : Function.Surjective (π.rTensor K) := LinearMap.rTensor_surjective K hπ
  have hex_F : Function.Exact (ι.rTensor F) (π.rTensor F) :=
    rTensor_exact F hex_R hπ
  have hex_R_row : Function.Exact (v.lTensor R) (μ.lTensor R) :=
    lTensor_exact R hex hμ
  have hι_B : Function.Injective (ι.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap ι hι
  have hv_P : Function.Injective (v.lTensor P) :=
    Module.Flat.lTensor_preserves_injective_linearMap v hv
  have hcomm_π : (v.lTensor M).comp (π.rTensor K) = (π.rTensor F).comp (v.lTensor P) :=
    TensorProduct.ext' fun p k => by simp [LinearMap.lTensor, LinearMap.rTensor]
  have hcomm_ι_F : (μ.lTensor P).comp (ι.rTensor F) = (ι.rTensor B).comp (μ.lTensor R) :=
    TensorProduct.ext' fun r f => by simp [LinearMap.lTensor, LinearMap.rTensor]
  have hcomm_ι_K : (v.lTensor P).comp (ι.rTensor K) = (ι.rTensor F).comp (v.lTensor R) :=
    TensorProduct.ext' fun r k => by simp [LinearMap.lTensor, LinearMap.rTensor]
  have hμv_P : (μ.lTensor P).comp (v.lTensor P) = 0 :=
    TensorProduct.ext' fun p k => by
      have h0 : μ (v k) = 0 := (hex (v k)).mpr ⟨k, rfl⟩
      simp [LinearMap.lTensor, h0]
  have hπι_K : (π.rTensor K).comp (ι.rTensor K) = 0 :=
    TensorProduct.ext' fun r k => by
      have h0 : π (ι r) = 0 := r.2
      simp [LinearMap.rTensor, h0]
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases hπ_K x with ⟨y, rfl⟩
  have h1 : (π.rTensor F) ((v.lTensor P) y) = 0 := by
    rw [← LinearMap.comp_apply, ← hcomm_π, LinearMap.comp_apply, hx]
  rcases (hex_F _).mp h1 with ⟨z, hz⟩
  have h2 : (ι.rTensor B) ((μ.lTensor R) z) = 0 := by
    calc (ι.rTensor B) ((μ.lTensor R) z)
        = (μ.lTensor P) ((ι.rTensor F) z) := (LinearMap.congr_fun hcomm_ι_F z).symm
      _ = (μ.lTensor P) ((v.lTensor P) y) := by rw [hz]
      _ = ((μ.lTensor P).comp (v.lTensor P)) y := rfl
      _ = 0 := by rw [hμv_P]; rfl
  have h3 : (μ.lTensor R) z = 0 := by
    apply hι_B
    simpa using h2
  rcases (hex_R_row z).mp h3 with ⟨w, hw⟩
  have h4 : (v.lTensor P) ((ι.rTensor K) w) = (v.lTensor P) y := by
    calc (v.lTensor P) ((ι.rTensor K) w)
        = (ι.rTensor F) ((v.lTensor R) w) := LinearMap.congr_fun hcomm_ι_K w
      _ = (ι.rTensor F) z := by rw [hw]
      _ = (v.lTensor P) y := hz
  have h5 : (ι.rTensor K) w = y := hv_P h4
  calc (π.rTensor K) y
      = (π.rTensor K) ((ι.rTensor K) w) := by rw [h5]
    _ = ((π.rTensor K).comp (ι.rTensor K)) w := rfl
    _ = 0 := by rw [hπι_K]; rfl

private lemma gradedTensorMap_lTensor_injective_of_torsionFree
    {G H_C H_F H_B : ZMod 2 → Type u}
    [∀ i, AddCommGroup (G i)] [∀ i, AddCommGroup (H_C i)]
    [∀ i, AddCommGroup (H_F i)] [∀ i, AddCommGroup (H_B i)]
    (htf : ∀ i, Module.IsTorsionFree ℤ (H_B i))
    {v : ∀ i, H_C i →ₗ[ℤ] H_F i} {μ : ∀ i, H_F i →ₗ[ℤ] H_B i}
    (hv : ∀ i, Function.Injective (v i))
    (hex : ∀ i, Function.Exact (v i) (μ i))
    (hμ : ∀ i, Function.Surjective (μ i))
    (i : ZMod 2) :
    Function.Injective (gradedTensorMap (G' := G) (G'' := G) (fun _ => LinearMap.id) v i) := by
  have hflat : ∀ j, Module.Flat ℤ (H_B j) := fun j =>
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout (R := ℤ) (M := H_B j)).mpr
      ((Submodule.isTorsionFree_iff_torsion_eq_bot (R := ℤ) (M := H_B j)).mp (htf j))
  have h0 : Function.Injective ((v i).lTensor (G 0)) := by
    have := hflat i
    exact lTensor_injective_of_flat_coker (hv i) (hex i) (hμ i)
  have h1 : Function.Injective ((v (i + 1)).lTensor (G 1)) := by
    have := hflat (i + 1)
    exact lTensor_injective_of_flat_coker (hv (i + 1)) (hex (i + 1)) (hμ (i + 1))
  intro x y hxy
  have hfst : (v i).lTensor (G 0) x.1 = (v i).lTensor (G 0) y.1 := congrArg Prod.fst hxy
  have hsnd : (v (i + 1)).lTensor (G 1) x.2 = (v (i + 1)).lTensor (G 1) y.2 :=
    congrArg Prod.snd hxy
  exact Prod.ext (h0 hfst) (h1 hsnd)

private lemma injective_of_surjective_sixTerm
    (S : KunnethSystem.{u}) {C F X : S.Alg} {v : S.Hom C F} {μ : S.Hom F X}
    (hex : S.IsExactSeq v μ)
    (hμ : ∀ i : ZMod 2, Function.Surjective (S.KMap μ i)) :
    letI := S.kGroup
    ∀ i : ZMod 2,
      Function.Injective (S.KMap v i) ∧ Function.Exact (S.KMap v i) (S.KMap μ i) := by
  let _ := S.kGroup
  rcases S.sixTermExact hex with ⟨δ, hδ⟩
  have hδ0 : ∀ j : ZMod 2, ∀ x, δ j x = 0 := by
    intro j x
    rcases hμ j x with ⟨y, rfl⟩
    exact ((hδ j).2.1 (S.KMap μ j y)).mpr ⟨y, rfl⟩
  intro i
  refine ⟨?_, (hδ i).1⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  fin_cases i
  · rcases ((hδ 1).2.2 x).mp hx with ⟨y, hy⟩
    rw [← hy, hδ0 1 y]
  · rcases ((hδ 0).2.2 x).mp hx with ⟨y, hy⟩
    rw [← hy, hδ0 0 y]

private lemma alpha_bijective_of_free_right
    (S : KunnethSystem.{u}) (h1 : Hypothesis1 S)
    {A B : S.Alg} (hA : S.IsNuclear A)
    (hB : ∀ i : ZMod 2, letI := S.kGroup; Module.Free ℤ (S.K B i)) :
    ∀ i : ZMod 2, Function.Bijective (S.alpha A B i) := by
  let _ := S.kGroup
  have hB_flat : ∀ i : ZMod 2, Module.Flat ℤ (S.K B i) := fun i => by
    have := hB i
    infer_instance
  -- Step 1: Take a geometric free resolution 0 → C → F → A → 0 of A
  rcases S.free_resolution A with ⟨C, F, v, μ, hexA, hF_boot, hC_nuc, _, hC_free, hμ_surj⟩
  have hC_isNuc : S.IsNuclear C := hC_nuc hA
  -- Step 2: Realize K_*(C) (which is free) by a bootstrap algebra F' via g : F' → C
  rcases S.bootstrap_iso_of_free C hC_free with ⟨F', g, hF'_boot, hg_bij⟩
  -- Step 3: Apply Hypothesis1 to g : F' → C and B
  have hgB_bij : ∀ i : ZMod 2, Function.Bijective (S.KMap (S.rTensor g B) i) :=
    h1 F' C B g (S.nuclear_of_bootstrap hF'_boot) hC_isNuc hB hg_bij
  -- Step 4: Deduce α(C, B) is bijective by naturality along g
  have hαC : ∀ i : ZMod 2, Function.Bijective (S.alpha C B i) := by
    intro i
    have hαF' : Function.Bijective (S.alpha F' B i) := S.alpha_bijective_of_bootstrap B hF'_boot i
    have hgT : Function.Bijective
        (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap g) (fun _ => LinearMap.id) i) :=
      gradedTensorMap_bijective hg_bij (fun _ => Function.bijective_id) i
    have hnat := S.alpha_natural_left g B i
    have hcomp : Function.Bijective
        ((S.alpha C B i).comp
          (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap g) (fun _ => LinearMap.id) i)) := by
      rw [← hnat]
      exact (hgB_bij i).comp hαF'
    constructor
    · intro x y hxy
      rcases hgT.2 x with ⟨x', rfl⟩
      rcases hgT.2 y with ⟨y', rfl⟩
      have : x' = y' := hcomp.1 hxy
      rw [this]
    · intro z
      rcases hcomp.2 z with ⟨x', hx'⟩
      exact ⟨gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap g) (fun _ => LinearMap.id) i x',
        hx'⟩
  -- Step 5: α(F, B) is bijective since F is bootstrap
  have hαF : ∀ i : ZMod 2, Function.Bijective (S.alpha F B i) :=
    S.alpha_bijective_of_bootstrap B hF_boot
  -- Step 6: Compare the short exact sequence K_*(C)⊗K_*(B) → K_*(F)⊗K_*(B) → K_*(A)⊗K_*(B)
  -- with the 6-term exact sequence for 0 → C⊗B → F⊗B → A⊗B → 0
  have hA_seq := injective_of_surjective_sixTerm S hexA hμ_surj
  have hv_inj : ∀ i, Function.Injective (S.KMap v i) := fun i => (hA_seq i).1
  have hvμ_ex : ∀ i, Function.Exact (S.KMap v i) (S.KMap μ i) := fun i => (hA_seq i).2
  have hexAB : S.IsExactSeq (S.rTensor v B) (S.rTensor μ B) := S.exact_rTensor B hA hexA
  rcases S.sixTermExact hexAB with ⟨δ, hδ⟩
  -- (v ⊗ 1_B)_* is injective in every degree
  have hvB_inj : ∀ i : ZMod 2, Function.Injective (S.KMap (S.rTensor v B) i) := by
    intro i
    have hvT_inj : Function.Injective
        (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap v) (fun _ => LinearMap.id) i) :=
      gradedTensorMap_rTensor_injective hv_inj i
    have hnat := S.alpha_natural_left v B i
    intro x y hxy
    rcases (hαC i).2 x with ⟨x', rfl⟩
    rcases (hαC i).2 y with ⟨y', rfl⟩
    have h1' : S.alpha F B i
          (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap v) (fun _ => LinearMap.id) i x') =
        S.alpha F B i
          (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap v) (fun _ => LinearMap.id) i y') := by
      have hx' := LinearMap.congr_fun hnat x'
      have hy' := LinearMap.congr_fun hnat y'
      exact hx'.symm.trans (hxy.trans hy')
    have h2' : x' = y' := hvT_inj ((hαF i).1 h1')
    rw [h2']
  -- Hence δ = 0 in every degree, so (μ ⊗ 1_B)_* is surjective in every degree
  have hμB_surj : ∀ i : ZMod 2, Function.Surjective (S.KMap (S.rTensor μ B) i) := by
    intro i w
    have hδw : S.KMap (S.rTensor v B) (i + 1) (δ i w) = 0 :=
      ((hδ i).2.2 (δ i w)).mpr ⟨w, rfl⟩
    have hδ0 : δ i w = 0 := hvB_inj (i + 1) (by simpa using hδw)
    exact ((hδ i).2.1 w).mp hδ0
  -- Short Five Lemma for α(A, B)
  intro i
  have hμT_surj := gradedTensorMap_rTensor_surjective (H := S.K B) hμ_surj i
  have hT_ex := gradedTensorMap_rTensor_exact (H := S.K B) hvμ_ex hμ_surj i
  have hnat_v := S.alpha_natural_left v B i
  have hnat_μ := S.alpha_natural_left μ B i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rcases hμT_surj x with ⟨y, rfl⟩
    have hy0 : S.KMap (S.rTensor μ B) i (S.alpha F B i y) = 0 := by
      have := LinearMap.congr_fun hnat_μ y
      simpa [LinearMap.comp_apply, hx] using this
    rcases ((hδ i).1 _).mp hy0 with ⟨z', hz'⟩
    rcases (hαC i).2 z' with ⟨z, rfl⟩
    have hαFy : S.alpha F B i
          (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap v) (fun _ => LinearMap.id) i z) =
        S.alpha F B i y := by
      have := LinearMap.congr_fun hnat_v z
      exact this.symm.trans hz'
    have hzy : gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap v) (fun _ => LinearMap.id) i z =
        y := (hαF i).1 hαFy
    rw [← hzy]
    exact (hT_ex _).mpr ⟨z, rfl⟩
  · intro w
    rcases hμB_surj i w with ⟨y', hy'⟩
    rcases (hαF i).2 y' with ⟨y, rfl⟩
    refine ⟨gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap μ) (fun _ => LinearMap.id) i y,
      ?_⟩
    have := LinearMap.congr_fun hnat_μ y
    exact this.symm.trans hy'

private lemma kunnethExactSeq_of_hypothesis1
    (S : KunnethSystem.{u}) (h1 : Hypothesis1 S) :
    KunnethExactSeq S := by
  let _ := S.kGroup
  intro A B C_B F_B v μ hA hexB hFB_free hCB_free hμ_surj
  have hB_seq := injective_of_surjective_sixTerm S hexB hμ_surj
  have hvμ_ex : ∀ i, Function.Exact (S.KMap v i) (S.KMap μ i) := fun i => (hB_seq i).2
  have hαC : ∀ i, Function.Bijective (S.alpha A C_B i) :=
    alpha_bijective_of_free_right S h1 hA hCB_free
  have hαF : ∀ i, Function.Bijective (S.alpha A F_B i) :=
    alpha_bijective_of_free_right S h1 hA hFB_free
  have hexAB : S.IsExactSeq (S.lTensor A v) (S.lTensor A μ) := S.exact_lTensor hA hexB
  rcases S.sixTermExact hexAB with ⟨δ, hδ⟩
  -- Construct β_i : K_i(A ⊗ B) → ker(1_{K_*(A)} ⊗ v_*)_{i+1}
  let eC : ∀ j : ZMod 2, GradedTensor (S.K A) (S.K C_B) j ≃ₗ[ℤ] S.K (S.tensor A C_B) j :=
    fun j => LinearEquiv.ofBijective (S.alpha A C_B j) (hαC j)
  have hβ_mem : ∀ (i : ZMod 2) (w : S.K (S.tensor A B) i),
      (eC (i + 1)).symm (δ i w) ∈
        LinearMap.ker (gradedTensorMap (G' := S.K A) (G'' := S.K A)
          (fun _ => LinearMap.id) (S.KMap v) (i + 1)) := by
    intro i w
    rw [LinearMap.mem_ker]
    apply (hαF (i + 1)).1
    have hnat := LinearMap.congr_fun (S.alpha_natural_right A v (i + 1)) ((eC (i + 1)).symm (δ i w))
    have heC_apply : S.alpha A C_B (i + 1) ((eC (i + 1)).symm (δ i w)) = δ i w :=
      (eC (i + 1)).apply_symm_apply (δ i w)
    have h0 : S.KMap (S.lTensor A v) (i + 1) (δ i w) = 0 :=
      ((hδ i).2.2 (δ i w)).mpr ⟨w, rfl⟩
    calc S.alpha A F_B (i + 1)
          (gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap v) (i + 1)
            ((eC (i + 1)).symm (δ i w)))
        = S.KMap (S.lTensor A v) (i + 1) (S.alpha A C_B (i + 1) ((eC (i + 1)).symm (δ i w))) :=
          hnat.symm
      _ = S.KMap (S.lTensor A v) (i + 1) (δ i w) := by rw [heC_apply]
      _ = 0 := h0
      _ = S.alpha A F_B (i + 1) 0 := (map_zero _).symm
  let β : ∀ i : ZMod 2, S.K (S.tensor A B) i →ₗ[ℤ]
      LinearMap.ker (gradedTensorMap (G' := S.K A) (G'' := S.K A)
        (fun _ => LinearMap.id) (S.KMap v) (i + 1)) :=
    fun i => ((eC (i + 1)).symm.toLinearMap.comp (δ i)).codRestrict _ (hβ_mem i)
  refine ⟨β, fun i => ⟨?_, ?_, ?_⟩⟩
  · -- Injectivity of α(A, B)
    have hμT_surj := gradedTensorMap_lTensor_surjective (G := S.K A) hμ_surj i
    have hT_ex := gradedTensorMap_lTensor_exact (G := S.K A) hvμ_ex hμ_surj i
    have hnat_v := S.alpha_natural_right A v i
    have hnat_μ := S.alpha_natural_right A μ i
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases hμT_surj x with ⟨y, rfl⟩
    have hy0 : S.KMap (S.lTensor A μ) i (S.alpha A F_B i y) = 0 := by
      have := LinearMap.congr_fun hnat_μ y
      simpa [LinearMap.comp_apply, hx] using this
    rcases ((hδ i).1 _).mp hy0 with ⟨z', hz'⟩
    rcases (hαC i).2 z' with ⟨z, rfl⟩
    have hαFy : S.alpha A F_B i
        (gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap v) i z) =
        S.alpha A F_B i y := by
      have := LinearMap.congr_fun hnat_v z
      exact this.symm.trans hz'
    have hzy : gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap v) i z =
        y := (hαF i).1 hαFy
    rw [← hzy]
    exact (hT_ex _).mpr ⟨z, rfl⟩
  · -- Exactness at K_i(A ⊗ B)
    have hμT_surj := gradedTensorMap_lTensor_surjective (G := S.K A) hμ_surj i
    have hnat_μ := S.alpha_natural_right A μ i
    intro w
    constructor
    · intro hβw
      have hsymm0 : (eC (i + 1)).symm (δ i w) = 0 := congrArg Subtype.val hβw
      have hδw : δ i w = 0 := by
        have := congrArg (eC (i + 1)) hsymm0
        simpa using this
      rcases ((hδ i).2.1 w).mp hδw with ⟨y', hy'⟩
      rcases (hαF i).2 y' with ⟨y, rfl⟩
      refine ⟨gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap μ) i y,
        ?_⟩
      have := LinearMap.congr_fun hnat_μ y
      exact this.symm.trans hy'
    · rintro ⟨x, rfl⟩
      rcases hμT_surj x with ⟨y, rfl⟩
      have hαeq : S.alpha A B i
          (gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap μ) i y) =
          S.KMap (S.lTensor A μ) i (S.alpha A F_B i y) :=
        (LinearMap.congr_fun hnat_μ y).symm
      have hδ0 : δ i (S.alpha A B i
          (gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap μ) i y)) =
          0 := by
        rw [hαeq]
        exact ((hδ i).2.1 _).mpr ⟨S.alpha A F_B i y, rfl⟩
      apply Subtype.ext
      simp [β, hδ0]
  · -- Surjectivity of β_i
    rintro ⟨u, hu⟩
    have hu' : gradedTensorMap (G' := S.K A) (G'' := S.K A)
        (fun _ => LinearMap.id) (S.KMap v) (i + 1) u = 0 := hu
    have hv0 : S.KMap (S.lTensor A v) (i + 1) (S.alpha A C_B (i + 1) u) = 0 := by
      have hnat := LinearMap.congr_fun (S.alpha_natural_right A v (i + 1)) u
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hu', map_zero] at hnat
      exact hnat
    rcases ((hδ i).2.2 _).mp hv0 with ⟨w, hw⟩
    refine ⟨w, Subtype.ext ?_⟩
    change (eC (i + 1)).symm (δ i w) = u
    rw [hw]
    exact (eC (i + 1)).symm_apply_apply u

private lemma kunnethTorsionFree_of_hypothesis1
    (S : KunnethSystem.{u}) (h1 : Hypothesis1 S) :
    KunnethTorsionFree S := by
  let _ := S.kGroup
  intro A B hA hB_tf
  rcases S.free_resolution B with ⟨C_B, F_B, v, μ, hexB, _, _, hFB_free, hCB_free, hμ_surj⟩
  have hB_seq := injective_of_surjective_sixTerm S hexB hμ_surj
  rcases kunnethExactSeq_of_hypothesis1 S h1 A B C_B F_B v μ hA hexB hFB_free hCB_free hμ_surj with
    ⟨β, hβ⟩
  intro i
  refine ⟨(hβ i).1, ?_⟩
  have hker_inj :=
    gradedTensorMap_lTensor_injective_of_torsionFree (G := S.K A) hB_tf
      (fun j => (hB_seq j).1) (fun j => (hB_seq j).2) hμ_surj (i + 1)
  intro w
  have hβ0 : β i w = 0 := by
    apply Subtype.ext
    apply hker_inj
    have hmem : gradedTensorMap (G' := S.K A) (G'' := S.K A)
        (fun _ => LinearMap.id) (S.KMap v) (i + 1) (β i w).1 = 0 := (β i w).2
    rw [hmem, ZeroMemClass.coe_zero, map_zero]
  exact ((hβ i).2.1 w).mp hβ0

private lemma hypothesis1_of_kunnethTorsionFree
    (S : KunnethSystem.{u}) (h2 : KunnethTorsionFree S) :
    Hypothesis1 S := by
  let _ := S.kGroup
  intro A' A'' B f hA' hA'' hB_free hf_bij i
  have hB_tf : ∀ j : ZMod 2, Module.IsTorsionFree ℤ (S.K B j) := fun j => by
    have := hB_free j
    infer_instance
  have hα' : Function.Bijective (S.alpha A' B i) := h2 A' B hA' hB_tf i
  have hα'' : Function.Bijective (S.alpha A'' B i) := h2 A'' B hA'' hB_tf i
  have hfT : Function.Bijective
      (gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap f) (fun _ => LinearMap.id) i) :=
    gradedTensorMap_bijective hf_bij (fun _ => Function.bijective_id) i
  have hnat := S.alpha_natural_left f B i
  have hcomp : Function.Bijective ((S.KMap (S.rTensor f B) i).comp (S.alpha A' B i)) := by
    rw [hnat]
    exact hα''.comp hfT
  constructor
  · intro x y hxy
    rcases hα'.2 x with ⟨x', rfl⟩
    rcases hα'.2 y with ⟨y', rfl⟩
    have : x' = y' := hcomp.1 hxy
    rw [this]
  · intro z
    rcases hcomp.2 z with ⟨x', hx'⟩
    exact ⟨S.alpha A' B i x', hx'⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_269088.main := by
  intro S
  refine ⟨⟨kunnethTorsionFree_of_hypothesis1 S, hypothesis1_of_kunnethTorsionFree S⟩,
    kunnethExactSeq_of_hypothesis1 S⟩
