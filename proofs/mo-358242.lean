import OMAStatements.S_mo_358242
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

namespace OMA.P_mo_358242

open OMA.S_mo_358242

private lemma weightSpace_invariant {K g V : Type*} [Field K] [LieRing g] [LieAlgebra K g]
    [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (h : LieSubalgebra K g) (Ω : LieModuleHom K g V V)
    (μ : h → K) {v : V} (hv : v ∈ weightSpace h V μ) :
    Ω v ∈ weightSpace h V μ := by
  intro x
  rw [← Ω.map_lie (x : g) v, hv x, map_smul]

private lemma finite_sup_finset {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (f : ι → Submodule K V) (hfin : ∀ i, Module.Finite K (f i)) :
    Module.Finite K (s.sup f : Submodule K V) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have : Module.Finite K (f a) := hfin a
    have : Module.Finite K (s.sup f : Submodule K V) := ih
    let φ : (f a) × (s.sup f : Submodule K V) →ₗ[K] V :=
      (f a).subtype.coprod (s.sup f).subtype
    have hrange : LinearMap.range φ = f a ⊔ s.sup f := by
      ext x
      simp only [LinearMap.mem_range, Submodule.mem_sup, Prod.exists, φ,
        LinearMap.coprod_apply, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩, rfl⟩
        exact ⟨u, hu, w, hw, rfl⟩
      · rintro ⟨u, hu, w, hw, rfl⟩
        exact ⟨⟨u, hu⟩, ⟨w, hw⟩, rfl⟩
    rw [← hrange]
    exact Module.Finite.range φ

private lemma local_finite_of_weight_decomp {K g V : Type*} [Field K] [LieRing g]
    [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (h : LieSubalgebra K g)
    (hspan : (⨆ μ : h → K, weightSpace h V μ) = ⊤)
    (hfin : ∀ μ : h → K, Module.Finite K (weightSpace h V μ))
    (Ω : LieModuleHom K g V V) (v : V) :
    ∃ W : Submodule K V, Module.Finite K W ∧ v ∈ W ∧ ∀ w ∈ W, Ω w ∈ W := by
  have hv_top : v ∈ (⨆ μ : h → K, weightSpace h V μ) := by
    rw [hspan]
    trivial
  rcases (Submodule.mem_iSup_iff_exists_finset.mp hv_top) with ⟨s, hs⟩
  refine ⟨s.sup (weightSpace h V), finite_sup_finset s (weightSpace h V) hfin, ?_, ?_⟩
  · simpa only [Finset.sup_eq_iSup] using hs
  · intro w hw
    have hmap : (s.sup (weightSpace h V)).map Ω.toLinearMap ≤ s.sup (weightSpace h V) := by
      rw [Submodule.map_le_iff_le_comap]
      refine Finset.sup_le fun μ hμ => ?_
      intro u hu
      have hΩu : Ω u ∈ weightSpace h V μ := weightSpace_invariant h Ω μ hu
      exact Finset.le_sup (f := weightSpace h V) hμ hΩu
    exact hmap ⟨w, hw, rfl⟩

private lemma toSubmodule_genEigenspace {K g V : Type*} [Field K] [LieRing g]
    [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (Ω : LieModuleHom K g V V) (α : K) :
    (genEigenspaceSubmodule Ω α : LieSubmodule K g V).toSubmodule =
      Module.End.maxGenEigenspace Ω.toLinearMap α := by
  ext v
  simp only [LieSubmodule.mem_toSubmodule, Module.End.mem_maxGenEigenspace]
  rfl

private lemma toSubmodule_iSup_eq {K g V : Type*} {ι : Sort*} [Field K] [LieRing g]
    [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (f : ι → LieSubmodule K g V) :
    (⨆ i, f i).toSubmodule = ⨆ i, (f i).toSubmodule := by
  apply le_antisymm
  · let S : Submodule K V := ⨆ i, (f i).toSubmodule
    let L : LieSubmodule K g V :=
      { S with
        lie_mem := fun {x v} hv => by
          have hmap : S.map (LieModule.toEnd K g V x) ≤ S := by
            rw [Submodule.map_iSup]
            refine iSup_le fun i => ?_
            rintro _ ⟨u, hu, rfl⟩
            exact le_iSup (fun j => (f j).toSubmodule) i ((f i).lie_mem hu)
          exact hmap ⟨v, hv, rfl⟩ }
    have hle : (⨆ i, f i) ≤ L := iSup_le fun i v hv =>
      le_iSup (fun j => (f j).toSubmodule) i hv
    exact fun v hv => hle hv
  · exact iSup_le fun i v hv => le_iSup f i hv

private lemma toSubmodule_sup_eq {K g V : Type*} [Field K] [LieRing g]
    [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (U W : LieSubmodule K g V) :
    (U ⊔ W).toSubmodule = U.toSubmodule ⊔ W.toSubmodule := by
  apply le_antisymm
  · let S : Submodule K V := U.toSubmodule ⊔ W.toSubmodule
    let L : LieSubmodule K g V :=
      { S with
        lie_mem := fun {x v} hv => by
          rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
          rw [lie_add]
          exact Submodule.add_mem_sup (U.lie_mem hu) (W.lie_mem hw) }
    have hle : U ⊔ W ≤ L := sup_le (fun v hv => Submodule.mem_sup_left hv)
      (fun v hv => Submodule.mem_sup_right hv)
    exact fun v hv => hle hv
  · exact sup_le (fun v hv => le_sup_left (a := U) (b := W) hv)
      (fun v hv => le_sup_right (a := U) (b := W) hv)

private lemma genEigenspace_iSupIndep {K g V : Type*} [Field K] [LieRing g]
    [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V] [LieModule K g V]
    (Ω : LieModuleHom K g V V) :
    iSupIndep (genEigenspaceSubmodule Ω) := by
  have hind : iSupIndep (Module.End.maxGenEigenspace Ω.toLinearMap) :=
    Module.End.independent_maxGenEigenspace Ω.toLinearMap
  rw [iSupIndep_def] at hind ⊢
  intro α
  rw [disjoint_iff]
  apply SetLike.ext
  intro v
  constructor
  · intro hv
    have hv1 : v ∈ Module.End.maxGenEigenspace Ω.toLinearMap α := by
      rw [← toSubmodule_genEigenspace]
      exact hv.1
    have hv2 : v ∈ ⨆ β ≠ α, Module.End.maxGenEigenspace Ω.toLinearMap β := by
      have hmem : v ∈ (⨆ β ≠ α, genEigenspaceSubmodule Ω β).toSubmodule := hv.2
      rw [toSubmodule_iSup_eq] at hmem
      simp_rw [toSubmodule_iSup_eq, toSubmodule_genEigenspace] at hmem
      exact hmem
    have hdisj : (Module.End.maxGenEigenspace Ω.toLinearMap α) ⊓
        (⨆ β ≠ α, Module.End.maxGenEigenspace Ω.toLinearMap β) = ⊥ :=
      disjoint_iff.mp (hind α)
    have hbot : v ∈ (⊥ : Submodule K V) := by
      rw [← hdisj]
      exact ⟨hv1, hv2⟩
    exact hbot
  · intro hv
    have hv0 : v = 0 := hv
    subst hv0
    exact zero_mem _

private lemma genEigenspace_iSup_eq_top {K g V : Type*} [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g] [AddCommGroup V] [Module K V]
    [LieRingModule g V] [LieModule K g V]
    (h : LieSubalgebra K g)
    (hspan : (⨆ μ : h → K, weightSpace h V μ) = ⊤)
    (hfin : ∀ μ : h → K, Module.Finite K (weightSpace h V μ))
    (Ω : LieModuleHom K g V V) :
    (⨆ α : K, genEigenspaceSubmodule Ω α) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rcases local_finite_of_weight_decomp h hspan hfin Ω v with ⟨W, hWfin, hvW, hWinv⟩
  have : Module.Finite K W := hWfin
  let TW : Module.End K W := Ω.toLinearMap.restrict hWinv
  have htopW : (⨆ α : K, Module.End.maxGenEigenspace TW α) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top TW
  have hv_in : (⟨v, hvW⟩ : W) ∈ ⨆ α : K, Module.End.maxGenEigenspace TW α := by
    rw [htopW]
    trivial
  have hsub : (⨆ α : K, Module.End.maxGenEigenspace TW α).map W.subtype ≤
      (⨆ α : K, genEigenspaceSubmodule Ω α).toSubmodule := by
    rw [Submodule.map_iSup]
    refine iSup_le fun α => ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ Module.End.maxGenEigenspace TW α := hw
    rw [Module.End.mem_maxGenEigenspace] at hw'
    rcases hw' with ⟨r, hr⟩
    have hpow : ∀ n : ℕ, ∀ u : W,
        (((TW - α • (1 : Module.End K W)) ^ n) u : V) =
          ((Ω.toLinearMap - α • (1 : Module.End K V)) ^ n) (u : V) := by
      intro n
      induction n with
      | zero => intro u; rfl
      | succ n ih =>
        intro u
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
        rfl
    have hv_mem : (w : V) ∈ genEigenspaceSubmodule Ω α := by
      refine ⟨r, ?_⟩
      rw [← hpow r w, hr]
      rfl
    exact le_iSup (genEigenspaceSubmodule Ω) α hv_mem
  exact hsub ⟨⟨v, hvW⟩, hv_in, rfl⟩

private lemma indecomposable_unique_eigenvalue {K g V : Type*} [Field K] [IsAlgClosed K]
    [LieRing g] [LieAlgebra K g] [AddCommGroup V] [Module K V]
    [LieRingModule g V] [LieModule K g V]
    (h : LieSubalgebra K g)
    (hspan : (⨆ μ : h → K, weightSpace h V μ) = ⊤)
    (hfin : ∀ μ : h → K, Module.Finite K (weightSpace h V μ))
    (Ω : LieModuleHom K g V V)
    (hnt : Nontrivial V)
    (hindec : ∀ U W : LieSubmodule K g V, IsCompl U W → U = ⊥ ∨ W = ⊥) :
    ∃! a : K, ∀ v : V, ∃ r : ℕ, ((Ω.toLinearMap - a • (1 : Module.End K V)) ^ r) v = 0 := by
  have hind := genEigenspace_iSupIndep Ω
  have htop := genEigenspace_iSup_eq_top h hspan hfin Ω
  have hbot_ne_top : (⊥ : LieSubmodule K g V) ≠ ⊤ := by
    intro hbt
    rcases hnt.exists_pair_ne with ⟨x, y, hxy⟩
    have hx : x = 0 := by
      have : x ∈ (⊥ : LieSubmodule K g V) := by rw [hbt]; trivial
      exact this
    have hy : y = 0 := by
      have : y ∈ (⊥ : LieSubmodule K g V) := by rw [hbt]; trivial
      exact this
    exact hxy (hx.trans hy.symm)
  have hex : ∃ a : K, genEigenspaceSubmodule Ω a ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have : (⨆ α : K, genEigenspaceSubmodule Ω α) = ⊥ := by
      rw [iSup_eq_bot]
      exact hall
    exact hbot_ne_top (this.symm.trans htop)
  rcases hex with ⟨a, ha_ne⟩
  let U : LieSubmodule K g V := genEigenspaceSubmodule Ω a
  let W : LieSubmodule K g V := ⨆ β ≠ a, genEigenspaceSubmodule Ω β
  have hdisj : Disjoint U W := iSupIndep_def.mp hind a
  have hcodisj : Codisjoint U W := by
    rw [codisjoint_iff]
    refine le_antisymm le_top ?_
    rw [← htop]
    refine iSup_le fun β => ?_
    by_cases hβ : β = a
    · subst hβ
      exact le_sup_left
    · exact le_sup_of_le_right
        (le_iSup₂ (f := fun β (_ : β ≠ a) => genEigenspaceSubmodule Ω β) β hβ)
  have hcompl : IsCompl U W := ⟨hdisj, hcodisj⟩
  have hWbot : W = ⊥ := by
    rcases hindec U W hcompl with hU | hW
    · exact (ha_ne hU).elim
    · exact hW
  have hUtop : U = ⊤ := by
    have hsup : U ⊔ W = ⊤ := codisjoint_iff.mp hcodisj
    rw [hWbot, sup_bot_eq] at hsup
    exact hsup
  refine ⟨a, ?_, ?_⟩
  · intro v
    have hv : v ∈ U := by rw [hUtop]; trivial
    exact hv
  · intro a' ha'
    by_contra hne
    have htop' : genEigenspaceSubmodule Ω a' = ⊤ := by
      rw [eq_top_iff]
      intro v _
      exact ha' v
    have hle : genEigenspaceSubmodule Ω a' ≤ W :=
      le_iSup₂ (f := fun β (_ : β ≠ a) => genEigenspaceSubmodule Ω β) a' hne
    rw [hWbot, htop'] at hle
    exact hbot_ne_top (le_antisymm bot_le hle)

private lemma bilinear_casimir_identity {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E]
    (B : LinearMap.BilinForm K E) (hB : B.IsSymm) (lam mu rho : E) :
    B (lam + rho) (lam + rho) - B (mu + rho) (mu + rho) =
      2 * B (lam + rho) (lam - mu) - B (lam - mu) (lam - mu) := by
  have hrewrite : mu + rho = (lam + rho) - (lam - mu) := by abel
  rw [hrewrite, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  have hsym : B (lam - mu) (lam + rho) = B (lam + rho) (lam - mu) := hB.eq _ _
  rw [hsym]
  ring

private lemma pow_sub_smul_eigen {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (a c : K) (v : V) (hv : T v = c • v) (n : ℕ) :
    ((T - a • (1 : Module.End K V)) ^ n) v = (c - a) ^ n • v := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, hv,
      ← sub_smul, smul_smul, pow_succ, mul_comm]

private lemma verma_non_completely_reducible :
    let v₀ : ℕ →₀ ℚ := Finsupp.single 0 1
    let v₁ : ℕ →₀ ℚ := Finsupp.single 1 1
    v₀ ≠ 0 ∧ v₁ ≠ 0 ∧
    ⁅sl2E, v₀⁆ = 0 ∧ ⁅sl2H, v₀⁆ = (0 : ℚ) • v₀ ∧
    ⁅sl2E, v₁⁆ = 0 ∧ ⁅sl2H, v₁⁆ = (-2 : ℚ) • v₁ ∧
    ⁅sl2F, v₀⁆ = v₁ ∧
    vermaProperSub ≠ ⊥ ∧ vermaProperSub ≠ ⊤ ∧
    (¬ ∃ W : LieSubmodule ℚ sl2Q (ℕ →₀ ℚ), IsCompl vermaProperSub W) ∧
    (∀ u : ℕ →₀ ℚ, vermaCasimir u = 0) := by
  dsimp only
  set v₀ : ℕ →₀ ℚ := Finsupp.single 0 1
  set v₁ : ℕ →₀ ℚ := Finsupp.single 1 1
  have hv0 : v₀ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hv1 : v₁ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hEv0 : ⁅sl2E, v₀⁆ = 0 := by
    change sl2Act sl2E v₀ = 0
    simp [sl2Act, sl2E, vermaE, v₀]
  have hHv0 : ⁅sl2H, v₀⁆ = (0 : ℚ) • v₀ := by
    change sl2Act sl2H v₀ = (0 : ℚ) • v₀
    simp [sl2Act, sl2H, vermaH, v₀]
  have hEv1 : ⁅sl2E, v₁⁆ = 0 := by
    change sl2Act sl2E v₁ = 0
    simp [sl2Act, sl2E, vermaE, v₁]
  have hHv1 : ⁅sl2H, v₁⁆ = (-2 : ℚ) • v₁ := by
    change sl2Act sl2H v₁ = (-2 : ℚ) • v₁
    simp [sl2Act, sl2H, vermaH, v₁]
  have hFv0 : ⁅sl2F, v₀⁆ = v₁ := by
    change sl2Act sl2F v₀ = v₁
    simp [sl2Act, sl2F, vermaF, v₀, v₁]
  have hNbot : vermaProperSub ≠ ⊥ := by
    intro hbot
    have hv1_mem : v₁ ∈ vermaProperSub := by
      change v₁ 0 = 0
      simp [v₁]
    rw [hbot] at hv1_mem
    exact hv1 hv1_mem
  have hNtop : vermaProperSub ≠ ⊤ := by
    intro htop
    have hv0_mem : v₀ ∈ vermaProperSub := by
      rw [htop]
      trivial
    have h0 : v₀ 0 = 0 := hv0_mem
    simp [v₀] at h0
  have hno_compl : ¬ ∃ W : LieSubmodule ℚ sl2Q (ℕ →₀ ℚ), IsCompl vermaProperSub W := by
    rintro ⟨W, hdisj, hcodisj⟩
    have hsup : vermaProperSub ⊔ W = ⊤ := codisjoint_iff.mp hcodisj
    have hv0_sup : v₀ ∈ vermaProperSub.toSubmodule ⊔ W.toSubmodule := by
      rw [← toSubmodule_sup_eq, hsup]
      trivial
    rcases Submodule.mem_sup.mp hv0_sup with ⟨n, hn, w, hw, hnw⟩
    have hn0 : n 0 = 0 := hn
    have hw0 : w 0 = 1 := by
      have h0 : (n + w) 0 = v₀ 0 := congrFun (congrArg DFunLike.coe hnw) 0
      simp only [Finsupp.coe_add, Pi.add_apply, hn0, zero_add, v₀,
        Finsupp.single_eq_same] at h0
      exact h0
    let z : ℕ →₀ ℚ := ⁅sl2F, w⁆
    have hzW : z ∈ W := W.lie_mem hw
    have hzN : z ∈ vermaProperSub := by
      change (sl2Act sl2F w) 0 = 0
      have hF0 : (Finsupp.lapply 0).comp vermaF = 0 := by
        apply Finsupp.lhom_ext'
        intro k
        apply LinearMap.ext_ring
        simp [vermaF, Finsupp.single_eq_of_ne]
      have h1 : vermaF w 0 = 0 := congrFun (congrArg DFunLike.coe hF0) w
      simp [sl2Act, sl2F, h1]
    have hz_bot : z ∈ vermaProperSub ⊓ W := ⟨hzN, hzW⟩
    rw [disjoint_iff.mp hdisj] at hz_bot
    have hz_zero : z = 0 := hz_bot
    have hF1 : (Finsupp.lapply 1).comp vermaF = Finsupp.lapply 0 := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      cases k with
      | zero => simp [vermaF]
      | succ n => simp [vermaF, Finsupp.single_eq_of_ne]
    have hz1 : z 1 = 1 := by
      have hval : vermaF w 1 = w 0 := congrFun (congrArg DFunLike.coe hF1) w
      change (sl2Act sl2F w) 1 = 1
      simp [sl2Act, sl2F, hval, hw0]
    rw [hz_zero] at hz1
    norm_num at hz1
  have hcas : ∀ u : ℕ →₀ ℚ, vermaCasimir u = 0 := by
    let casLM : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
      (1 / 2 : ℚ) • (vermaH.comp vermaH) + vermaH + (2 : ℚ) • (vermaF.comp vermaE)
    have hcasLM : casLM = 0 := by
      apply Finsupp.lhom_ext'
      intro k
      apply LinearMap.ext_ring
      cases k with
      | zero =>
        simp [casLM, vermaH, vermaE, vermaF]
      | succ n =>
        simp only [casLM, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          LinearMap.zero_apply, Finsupp.lsingle_apply, vermaH, vermaE, vermaF,
          Finsupp.linearCombination_single, map_smul, smul_smul, one_mul, mul_one]
        rw [← add_smul, ← add_smul]
        have hcoeff :
            (1 / 2 : ℚ) * ((-2 * ((n + 1 : ℕ) : ℚ)) * (-2 * ((n + 1 : ℕ) : ℚ))) +
              (-2 * ((n + 1 : ℕ) : ℚ)) +
              (2 : ℚ) * (-(((n + 1 : ℕ) : ℚ) * (n : ℚ))) = 0 := by
          push_cast
          ring
        rw [hcoeff, zero_smul]
    intro u
    exact congrFun (congrArg DFunLike.coe hcasLM) u
  exact ⟨hv0, hv1, hEv0, hHv0, hEv1, hHv1, hFv0, hNbot, hNtop, hno_compl, hcas⟩

end OMA.P_mo_358242

theorem OMA.solution : type_of% @OMA.S_mo_358242.main := by
  refine ⟨?_, ?_, OMA.P_mo_358242.verma_non_completely_reducible⟩
  · intro K g V _ _ _ _ _ _ _ _ h hspan hfin Ω
    refine ⟨fun μ v hv => OMA.P_mo_358242.weightSpace_invariant h Ω μ hv,
      fun v => OMA.P_mo_358242.local_finite_of_weight_decomp h hspan hfin Ω v,
      ⟨OMA.P_mo_358242.genEigenspace_iSupIndep Ω,
        OMA.P_mo_358242.genEigenspace_iSup_eq_top h hspan hfin Ω⟩,
      fun hnt hindec => OMA.P_mo_358242.indecomposable_unique_eigenvalue h hspan hfin Ω hnt hindec⟩
  · intro K E V _ _ _ _ _ B hB lam mu rho
    have hid := OMA.P_mo_358242.bilinear_casimir_identity B hB lam mu rho
    have hiff : B (lam + rho) (lam + rho) = B (mu + rho) (mu + rho) ↔
        2 * B (lam + rho) (lam - mu) = B (lam - mu) (lam - mu) := by
      rw [← sub_eq_zero, hid, sub_eq_zero]
    refine ⟨hid, hiff, ?_⟩
    intro T a v₁ v₂ hnil hv₁ hv₂ hT₁ hT₂
    rcases hnil v₁ with ⟨r₁, hr₁⟩
    rcases hnil v₂ with ⟨r₂, hr₂⟩
    rw [OMA.P_mo_358242.pow_sub_smul_eigen T a _ v₁ hT₁ r₁, smul_eq_zero] at hr₁
    rw [OMA.P_mo_358242.pow_sub_smul_eigen T a _ v₂ hT₂ r₂, smul_eq_zero] at hr₂
    have h1 : B (lam + rho) (lam + rho) - B rho rho = a :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hr₁.resolve_right hv₁))
    have h2 : B (mu + rho) (mu + rho) - B rho rho = a :=
      sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hr₂.resolve_right hv₂))
    have heq : B (lam + rho) (lam + rho) = B (mu + rho) (mu + rho) := by
      have : B (lam + rho) (lam + rho) - B rho rho =
          B (mu + rho) (mu + rho) - B rho rho := h1.trans h2.symm
      exact sub_left_inj.mp this
    exact hiff.mp heq
