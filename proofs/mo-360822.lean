import OMAStatements.S_mo_360822

/-!
# Proof of `mo-360822`: Parametrization of Affine Lie Algebra Intertwiners

Proves all four parts of Etingof–Frenkel–Kirillov Jr., Theorem 3.1.1:
1. `tensorToHomDual : M_0 ⊗_K V → Hom_K(M_0*, V)` is a `𝔤`-equivariant bijection
   for finite-dimensional `M_0`.
2. `completedTensorToHom : CompletedTensor K M V → Hom_K(RestrictedDual K M, V)`
   is a `𝔤`-equivariant bijection when every graded piece `M_n` is finite-dimensional.
3. Under `completedTensorToHom`, `𝔤₊₊`-invariants in `CompletedTensor K M V`
   correspond exactly to `𝔤₊₊`-intertwiners `RestrictedDual K M → V`.
4. Using free generation of `RestrictedDual K M` over `𝔤₊₊` by `M_0*` and the
   adjoint compatibility `[x, a] ∈ 𝔤₊₊`, every `𝔤`-intertwiner `g : L → M_0 ⊗_K V`
   lifts uniquely to a `𝔤`-intertwiner `Φ : L → CompletedTensor K M V` landing in
   the `𝔤₊₊`-invariants with degree-`0` component `g`.
-/

open OMA.S_mo_360822

section Helpers

universe u

private lemma tensorToHomDual_tmul
    (K : Type u) [Field K]
    (W V : Type u) [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (w : W) (v : V) (φ : Module.Dual K W) :
    tensorToHomDual K W V (w ⊗ₜ[K] v) φ = φ w • v := by
  simp [tensorToHomDual]

private lemma tensorToHomDual_bijective
    (K : Type u) [Field K]
    (W V : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    [AddCommGroup V] [Module K V] :
    Function.Bijective (tensorToHomDual K W V) := by
  have h1 : Function.Bijective (dualTensorHom K (Module.Dual K W) V) :=
    (dualTensorHomEquiv K (Module.Dual K W) V).bijective
  have h2 : Function.Bijective
      (TensorProduct.map (Module.Dual.eval K W) (LinearMap.id : V →ₗ[K] V)) :=
    (TensorProduct.congr (Module.evalEquiv K W) (LinearEquiv.refl K V)).bijective
  exact h1.comp h2

private lemma tensorToHomDual_equivariant
    (K : Type u) [Field K]
    {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (actW : W →ₗ[K] W) (actV : V →ₗ[K] V) (t : TensorProduct K W V) :
    tensorToHomDual K W V (diagonalTensorAction K actW actV t) =
      homAction K (dualAction K actW) actV (tensorToHomDual K W V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v =>
    ext φ
    simp only [diagonalTensorAction, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, map_add, tensorToHomDual_tmul, homAction, LinearMap.sub_apply,
      LinearMap.llcomp_apply, LinearMap.lcomp_apply, dualAction,
      LinearMap.neg_apply, neg_smul, sub_neg_eq_add, map_smul, add_comm]
  | add t1 t2 ih1 ih2 =>
    simp only [map_add, ih1, ih2]

private lemma tensorToHomDual_map_left
    (K : Type u) [Field K]
    {W₁ W₂ V : Type u}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    [AddCommGroup V] [Module K V]
    (u : W₁ →ₗ[K] W₂) (t : TensorProduct K W₁ V) (φ : Module.Dual K W₂) :
    tensorToHomDual K W₂ V (TensorProduct.map u LinearMap.id t) φ =
      tensorToHomDual K W₁ V t (φ.comp u) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v =>
    simp [tensorToHomDual_tmul]
  | add t1 t2 ih1 ih2 =>
    simp only [map_add, LinearMap.add_apply, ih1, ih2]

private lemma tensorToHomDual_map_right
    (K : Type u) [Field K]
    {W V : Type u} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (actV : V →ₗ[K] V) (t : TensorProduct K W V) (φ : Module.Dual K W) :
    tensorToHomDual K W V (TensorProduct.map LinearMap.id actV t) φ =
      actV (tensorToHomDual K W V t φ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w v =>
    simp [tensorToHomDual_tmul]
  | add t1 t2 ih1 ih2 =>
    simp only [map_add, LinearMap.add_apply, ih1, ih2]

private lemma completedTensorToHom_apply_single
    (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V]
    (F : CompletedTensor K M V) (n : ℕ) (φ : Module.Dual K (M n)) :
    completedTensorToHom K M V F (DFinsupp.single n φ) =
      tensorToHomDual K (M n) V (F n) φ := by
  simp [completedTensorToHom]

private lemma completedTensorToHom_comp_lsingle
    (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V]
    (F : CompletedTensor K M V) (n : ℕ) :
    (completedTensorToHom K M V F).comp (DFinsupp.lsingle n) =
      tensorToHomDual K (M n) V (F n) := by
  ext φ
  exact completedTensorToHom_apply_single K M V F n φ

private lemma completedTensorToHom_bijective
    (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] [∀ n, Module.Finite K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V] :
    Function.Bijective (completedTensorToHom K M V) := by
  have hlsum : Function.Bijective
      (DFinsupp.lsum (R := K) K (M := fun n => Module.Dual K (M n)) (N := V)).toLinearMap :=
    (DFinsupp.lsum (R := K) K (M := fun n => Module.Dual K (M n)) (N := V)).bijective
  have hpi : Function.Bijective
      (LinearMap.pi fun n => (tensorToHomDual K (M n) V).comp (LinearMap.proj n)) := by
    constructor
    · intro F₁ F₂ h
      funext n
      have hn : tensorToHomDual K (M n) V (F₁ n) = tensorToHomDual K (M n) V (F₂ n) :=
        congrFun h n
      exact (tensorToHomDual_bijective K (M n) V).1 hn
    · intro G
      choose F hF using fun n => (tensorToHomDual_bijective K (M n) V).2 (G n)
      exact ⟨F, funext hF⟩
  exact hlsum.comp hpi

private lemma completedTensorToHom_equivariant
    (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V]
    (actM : ∀ n : ℕ, M n →ₗ[K] M n) (actV : V →ₗ[K] V)
    (F : CompletedTensor K M V) :
    completedTensorToHom K M V (completedTensorAction K M V actM actV F) =
      homAction K (restrictedDualAction K M actM) actV (completedTensorToHom K M V F) := by
  apply DFinsupp.lhom_ext'
  intro n
  ext φ
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, completedTensorToHom_apply_single,
    completedTensorAction, LinearMap.pi_apply, LinearMap.proj_apply,
    tensorToHomDual_equivariant, homAction, LinearMap.sub_apply, LinearMap.llcomp_apply,
    LinearMap.lcomp_apply, restrictedDualAction, DFinsupp.lsum_single]

private lemma completedTensorToHom_diagonalPosAction
    (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (V : Type u) [AddCommGroup V] [Module K V]
    (actPos : ∀ n m : ℕ, M n →ₗ[K] M m) (d : ℕ) (actV : V →ₗ[K] V)
    (F : CompletedTensor K M V) (ψ : RestrictedDual K M) :
    completedTensorToHom K M V (diagonalPosAction K M V actPos d actV F) ψ =
      actV (completedTensorToHom K M V F ψ) -
        completedTensorToHom K M V F (contragredientPosAction K M actPos d ψ) := by
  have hlin : completedTensorToHom K M V (diagonalPosAction K M V actPos d actV F) =
      homAction K (contragredientPosAction K M actPos d) actV (completedTensorToHom K M V F) := by
    apply DFinsupp.lhom_ext'
    intro m
    ext φ
    simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, completedTensorToHom_apply_single,
      diagonalPosAction, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, map_add, map_sum, tensorToHomDual_map_left, tensorToHomDual_map_right,
      homAction, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
      contragredientPosAction, DFinsupp.lsum_single, LinearMap.neg_apply, map_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add, add_comm]
    rfl
  exact LinearMap.congr_fun hlin ψ

private lemma contragredientPosAction_eq_of_le
    (K : Type u) [Field K]
    (M : ℕ → Type u) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    (actPos : ∀ n m : ℕ, M n →ₗ[K] M m) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hzero : ∀ n m : ℕ, m + d₁ < n → actPos n m = 0) :
    contragredientPosAction K M actPos d₁ = contragredientPosAction K M actPos d₂ := by
  apply DFinsupp.lhom_ext'
  intro m
  apply LinearMap.ext
  intro φ
  simp only [contragredientPosAction, LinearMap.comp_apply, DFinsupp.lsingle_apply,
    DFinsupp.lsum_single, LinearMap.sum_apply]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n _ hn_not
  have hgt : m + d₁ < n := by
    rw [Finset.mem_range] at hn_not
    omega
  have h0 : (LinearMap.lcomp K K (actPos n m)) φ = 0 := by
    ext w
    simp [hzero n m hgt]
  simp [h0]

private lemma comm_restrictedDual
    (K : Type u) [Field K] (D : AffineIntertwinerData K)
    (x : D.G) (a : D.GPos) :
    letI := D.addM
    letI := D.modM
    ∀ ψ : RestrictedDual K D.M,
      restrictedDualAction K D.M (D.actG_M x)
          (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) -
        contragredientPosAction K D.M (D.actPos_M a) (D.degBound a)
          (restrictedDualAction K D.M (D.actG_M x) ψ) =
      contragredientPosAction K D.M (D.actPos_M (D.adPos x a)) (D.degBound (D.adPos x a)) ψ := by
  let _ := D.addM
  let _ := D.modM
  let d := max (D.degBound a) (D.degBound (D.adPos x a))
  have ha_eq : contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) =
      contragredientPosAction K D.M (D.actPos_M a) d :=
    contragredientPosAction_eq_of_le K D.M (D.actPos_M a) (le_max_left _ _) (D.actPos_M_eq_zero a)
  have had_eq : contragredientPosAction K D.M (D.actPos_M (D.adPos x a)) (D.degBound (D.adPos x a)) =
      contragredientPosAction K D.M (D.actPos_M (D.adPos x a)) d :=
    contragredientPosAction_eq_of_le K D.M (D.actPos_M (D.adPos x a)) (le_max_right _ _)
      (D.actPos_M_eq_zero (D.adPos x a))
  have hlin : (restrictedDualAction K D.M (D.actG_M x)).comp
        (contragredientPosAction K D.M (D.actPos_M a) d) =
      (contragredientPosAction K D.M (D.actPos_M (D.adPos x a)) d) +
      (contragredientPosAction K D.M (D.actPos_M a) d).comp
        (restrictedDualAction K D.M (D.actG_M x)) := by
    apply DFinsupp.lhom_ext'
    intro m
    apply LinearMap.ext
    intro φ
    simp only [LinearMap.add_apply, LinearMap.comp_apply, DFinsupp.lsingle_apply,
      contragredientPosAction, restrictedDualAction, DFinsupp.lsum_single,
      LinearMap.sum_apply, map_sum, LinearMap.neg_apply, dualAction]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← DFinsupp.single_add]
    congr 1
    ext w
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.lcomp_apply, neg_neg]
    have hφ : φ (D.actG_M x m (D.actPos_M a n m w)) - φ (D.actPos_M a n m (D.actG_M x n w)) =
        φ (D.actPos_M (D.adPos x a) n m w) := by
      rw [← map_sub, D.comm_M x a n m w]
    rw [← hφ]
    abel
  intro ψ
  rw [ha_eq, had_eq]
  have hψ := LinearMap.congr_fun hlin ψ
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hψ
  ext i w
  have hiw := congrArg (fun f : RestrictedDual K D.M => f i w) hψ
  exact sub_eq_of_eq_add hiw

private lemma homAction_preserves_posIntertwiner
    (K : Type u) [Field K] (D : AffineIntertwinerData K)
    (x : D.G) :
    letI := D.addM
    letI := D.modM
    letI := D.addV
    letI := D.modV
    ∀ (f : RestrictedDual K D.M →ₗ[K] D.V),
      (∀ (a : D.GPos) (ψ : RestrictedDual K D.M),
        f (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) =
          D.actPos_V a (f ψ)) →
      ∀ (a : D.GPos) (ψ : RestrictedDual K D.M),
        homAction K (restrictedDualAction K D.M (D.actG_M x)) (D.actG_V x) f
          (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) =
        D.actPos_V a
          (homAction K (restrictedDualAction K D.M (D.actG_M x)) (D.actG_V x) f ψ) := by
  let _ := D.addM
  let _ := D.modM
  let _ := D.addV
  let _ := D.modV
  intro f hf a ψ
  simp only [homAction, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
    map_sub]
  rw [hf a ψ]
  have h1 : f (restrictedDualAction K D.M (D.actG_M x)
        (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ)) -
      f (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a)
        (restrictedDualAction K D.M (D.actG_M x) ψ)) =
      D.actPos_V (D.adPos x a) (f ψ) := by
    rw [← map_sub, comm_restrictedDual K D x a ψ, hf (D.adPos x a) ψ]
  have h2 : f (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a)
        (restrictedDualAction K D.M (D.actG_M x) ψ)) =
      D.actPos_V a (f (restrictedDualAction K D.M (D.actG_M x) ψ)) :=
    hf a (restrictedDualAction K D.M (D.actG_M x) ψ)
  have h3 := D.comm_V x a (f ψ)
  have h4 : f (restrictedDualAction K D.M (D.actG_M x)
        (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ)) =
      D.actPos_V (D.adPos x a) (f ψ) +
        D.actPos_V a (f (restrictedDualAction K D.M (D.actG_M x) ψ)) := by
    rw [← h2]
    exact eq_add_of_sub_eq h1
  rw [h4, ← h3]
  abel

private lemma part3_invariants_iff_intertwiners
    (K : Type u) [Field K] (D : AffineIntertwinerData K) :
    letI := D.addM
    letI := D.modM
    letI := D.addV
    letI := D.modV
    ∀ (F : CompletedTensor K D.M D.V),
      (∀ a : D.GPos,
        diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F = 0) ↔
      (∀ (a : D.GPos) (ψ : RestrictedDual K D.M),
        completedTensorToHom K D.M D.V F
          (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) =
        D.actPos_V a (completedTensorToHom K D.M D.V F ψ)) := by
  let _ := D.addM
  let _ := D.modM
  let _ := D.finM
  let _ := D.addV
  let _ := D.modV
  intro F
  have hbij := completedTensorToHom_bijective K D.M D.V
  constructor
  · intro hinv a ψ
    have h0 : completedTensorToHom K D.M D.V
        (diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) F) ψ = 0 := by
      rw [hinv a, map_zero, LinearMap.zero_apply]
    rw [completedTensorToHom_diagonalPosAction] at h0
    exact (sub_eq_zero.mp h0).symm
  · intro hint a
    apply hbij.1
    rw [map_zero]
    apply LinearMap.ext
    intro ψ
    rw [completedTensorToHom_diagonalPosAction, hint a ψ, sub_self, LinearMap.zero_apply]

private lemma part4_efk_parametrization
    (K : Type u) [Field K] (D : AffineIntertwinerData K) :
    letI := D.addL
    letI := D.modL
    letI := D.addM
    letI := D.modM
    letI := D.addV
    letI := D.modV
    ∀ (g : D.L →ₗ[K] TensorProduct K (D.M 0) D.V),
      (∀ (x : D.G) (w : D.L),
        g (D.actL x w) = diagonalTensorAction K (D.actG_M x 0) (D.actG_V x) (g w)) →
      ∃! (Φ : D.L →ₗ[K] CompletedTensor K D.M D.V),
        (∀ (x : D.G) (w : D.L),
          Φ (D.actL x w) = completedTensorAction K D.M D.V (D.actG_M x) (D.actG_V x) (Φ w)) ∧
        (∀ (a : D.GPos) (w : D.L),
          diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) (Φ w) = 0) ∧
        (∀ w : D.L, Φ w 0 = g w) := by
  let _ := D.addL
  let _ := D.modL
  let _ := D.addM
  let _ := D.modM
  let _ := D.finM
  let _ := D.addV
  let _ := D.modV
  intro g hg
  let PosHom := { f : RestrictedDual K D.M →ₗ[K] D.V //
    ∀ (a : D.GPos) (ψ : RestrictedDual K D.M),
      f (contragredientPosAction K D.M (D.actPos_M a) (D.degBound a) ψ) =
        D.actPos_V a (f ψ) }
  let resEquiv : PosHom ≃ (Module.Dual K (D.M 0) →ₗ[K] D.V) :=
    Equiv.ofBijective _ D.freeGen_restrictedDual
  let eCT : CompletedTensor K D.M D.V ≃ₗ[K] (RestrictedDual K D.M →ₗ[K] D.V) :=
    LinearEquiv.ofBijective _ (completedTensorToHom_bijective K D.M D.V)
  have hres_inv_add : ∀ h₁ h₂,
      (resEquiv.symm (h₁ + h₂)).1 = (resEquiv.symm h₁).1 + (resEquiv.symm h₂).1 := by
    intro h₁ h₂
    let fsum : PosHom := ⟨(resEquiv.symm h₁).1 + (resEquiv.symm h₂).1, fun a ψ => by
      simp only [LinearMap.add_apply, map_add, (resEquiv.symm h₁).2 a ψ, (resEquiv.symm h₂).2 a ψ]⟩
    have heq : resEquiv (resEquiv.symm (h₁ + h₂)) = resEquiv fsum := by
      rw [resEquiv.apply_symm_apply]
      change h₁ + h₂ = ((resEquiv.symm h₁).1 + (resEquiv.symm h₂).1).comp (DFinsupp.lsingle 0)
      rw [LinearMap.add_comp]
      have h1' : (resEquiv.symm h₁).1.comp (DFinsupp.lsingle 0) = h₁ :=
        resEquiv.apply_symm_apply h₁
      have h2' : (resEquiv.symm h₂).1.comp (DFinsupp.lsingle 0) = h₂ :=
        resEquiv.apply_symm_apply h₂
      rw [h1', h2']
    exact congrArg Subtype.val (resEquiv.injective heq)
  have hres_inv_smul : ∀ (c : K) h,
      (resEquiv.symm (c • h)).1 = c • (resEquiv.symm h).1 := by
    intro c h
    let fsmul : PosHom := ⟨c • (resEquiv.symm h).1, fun a ψ => by
      simp only [LinearMap.smul_apply, map_smul, (resEquiv.symm h).2 a ψ]⟩
    have heq : resEquiv (resEquiv.symm (c • h)) = resEquiv fsmul := by
      rw [resEquiv.apply_symm_apply]
      change c • h = (c • (resEquiv.symm h).1).comp (DFinsupp.lsingle 0)
      rw [LinearMap.smul_comp]
      have h' : (resEquiv.symm h).1.comp (DFinsupp.lsingle 0) = h :=
        resEquiv.apply_symm_apply h
      rw [h']
    exact congrArg Subtype.val (resEquiv.injective heq)
  let liftHom : (Module.Dual K (D.M 0) →ₗ[K] D.V) →ₗ[K] (RestrictedDual K D.M →ₗ[K] D.V) :=
    { toFun := fun h => (resEquiv.symm h).1
      map_add' := hres_inv_add
      map_smul' := hres_inv_smul }
  let Φ : D.L →ₗ[K] CompletedTensor K D.M D.V :=
    eCT.symm.toLinearMap.comp (liftHom.comp ((tensorToHomDual K (D.M 0) D.V).comp g))
  have hΦ_hom : ∀ w, completedTensorToHom K D.M D.V (Φ w) =
      (resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g w))).1 := by
    intro w
    exact eCT.apply_symm_apply _
  have hΦ_inv : ∀ (a : D.GPos) (w : D.L),
      diagonalPosAction K D.M D.V (D.actPos_M a) (D.degBound a) (D.actPos_V a) (Φ w) = 0 := by
    intro a w
    refine (part3_invariants_iff_intertwiners K D (Φ w)).mpr ?_ a
    intro b ψ
    rw [hΦ_hom w]
    exact (resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g w))).2 b ψ
  have hΦ_deg0 : ∀ w : D.L, Φ w 0 = g w := by
    intro w
    apply (tensorToHomDual_bijective K (D.M 0) D.V).1
    rw [← completedTensorToHom_comp_lsingle, hΦ_hom w]
    exact resEquiv.apply_symm_apply (tensorToHomDual K (D.M 0) D.V (g w))
  have hΦ_G : ∀ (x : D.G) (w : D.L),
      Φ (D.actL x w) = completedTensorAction K D.M D.V (D.actG_M x) (D.actG_V x) (Φ w) := by
    intro x w
    apply (completedTensorToHom_bijective K D.M D.V).1
    rw [completedTensorToHom_equivariant, hΦ_hom (D.actL x w), hΦ_hom w]
    let lhs : PosHom := resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g (D.actL x w)))
    let rhs : PosHom :=
      ⟨homAction K (restrictedDualAction K D.M (D.actG_M x)) (D.actG_V x)
          (resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g w))).1,
        homAction_preserves_posIntertwiner K D x _
          (resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g w))).2⟩
    have hres_eq : resEquiv lhs = resEquiv rhs := by
      have hl : resEquiv lhs = tensorToHomDual K (D.M 0) D.V (g (D.actL x w)) :=
        resEquiv.apply_symm_apply _
      rw [hl, hg x w, tensorToHomDual_equivariant]
      ext φ
      change (homAction K (dualAction K (D.actG_M x 0)) (D.actG_V x)
          (tensorToHomDual K (D.M 0) D.V (g w))) φ =
        (homAction K (restrictedDualAction K D.M (D.actG_M x)) (D.actG_V x)
          (resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g w))).1) (DFinsupp.single 0 φ)
      have h0 : ∀ η : Module.Dual K (D.M 0),
          (resEquiv.symm (tensorToHomDual K (D.M 0) D.V (g w))).1 (DFinsupp.single 0 η) =
            tensorToHomDual K (D.M 0) D.V (g w) η := fun η =>
        LinearMap.congr_fun (resEquiv.apply_symm_apply (tensorToHomDual K (D.M 0) D.V (g w))) η
      simp only [homAction, LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply,
        LinearMap.comp_apply, restrictedDualAction, DFinsupp.lsum_single, DFinsupp.lsingle_apply,
        h0]
    exact congrArg Subtype.val (resEquiv.injective hres_eq)
  refine ⟨Φ, ⟨hΦ_G, hΦ_inv, hΦ_deg0⟩, ?_⟩
  rintro Φ' ⟨_, hΦ'_inv, hΦ'_deg0⟩
  ext w
  have hEq : Φ' w = Φ w := by
    apply (completedTensorToHom_bijective K D.M D.V).1
    let p' : PosHom := ⟨completedTensorToHom K D.M D.V (Φ' w),
      (part3_invariants_iff_intertwiners K D (Φ' w)).mp (fun a => hΦ'_inv a w)⟩
    let p : PosHom := ⟨completedTensorToHom K D.M D.V (Φ w),
      (part3_invariants_iff_intertwiners K D (Φ w)).mp (fun a => hΦ_inv a w)⟩
    have hres_eq : resEquiv p' = resEquiv p := by
      change (completedTensorToHom K D.M D.V (Φ' w)).comp (DFinsupp.lsingle 0) =
        (completedTensorToHom K D.M D.V (Φ w)).comp (DFinsupp.lsingle 0)
      rw [completedTensorToHom_comp_lsingle, completedTensorToHom_comp_lsingle,
        hΦ'_deg0 w, hΦ_deg0 w]
    exact congrArg Subtype.val (resEquiv.injective hres_eq)
  exact congrFun hEq _

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_360822.main := by
  intro K _ D
  let _ := D.addL
  let _ := D.modL
  let _ := D.addM
  let _ := D.modM
  let _ := D.finM
  let _ := D.addV
  let _ := D.modV
  refine ⟨⟨tensorToHomDual_bijective K (D.M 0) D.V,
      fun x t => tensorToHomDual_equivariant K (D.actG_M x 0) (D.actG_V x) t⟩,
    ⟨completedTensorToHom_bijective K D.M D.V,
      fun x F => completedTensorToHom_equivariant K D.M D.V (D.actG_M x) (D.actG_V x) F⟩,
    part3_invariants_iff_intertwiners K D,
    part4_efk_parametrization K D⟩
