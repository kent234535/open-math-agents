import OMAStatements.S_mo_324473

namespace OMA.S_mo_324473.Proof

open OMA.S_mo_324473
open scoped TensorProduct

private lemma fin_smul_sum {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → M) :
    r • ∑ i ∈ s, f i = ∑ i ∈ s, r • f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, smul_add, ih]

private lemma fin_mul_sum {Γ : Type} [Ring Γ]
    (a : Γ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Γ) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx, mul_add, ih]

private def chiEval (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) :
    (Γ ⊗[R] M) →ₗ[R] Γ :=
  TensorProduct.lift
    { toFun := fun γ =>
        { toFun := fun m => (f m) • χ γ
          map_add' := fun m₁ m₂ => by simp [add_smul]
          map_smul' := fun r m => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }
      map_add' := fun γ₁ γ₂ => by
        ext m; simp [map_add, smul_add]
      map_smul' := fun r γ => by
        ext m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply]
        exact (smul_comm r (f m) (χ γ)).symm }

private lemma chiEval_tmul (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) (γ : Γ) (m : M) :
    chiEval R Γ M χ f (γ ⊗ₜ[R] m) = (f m) • χ γ := rfl

private def dualCoact (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (χ : Γ →ₗ[R] Γ) (ρ : M →ₗ[R] Γ ⊗[R] M)
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R)) :
    (M →ₗ[R] R) →ₗ[R] Γ ⊗[R] (M →ₗ[R] R) where
  toFun f := ∑ i : Fin k, (chiEval R Γ M χ f (ρ (e i))) ⊗ₜ[R] (φ i)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadd : chiEval R Γ M χ (f + g) (ρ (e i)) =
        chiEval R Γ M χ f (ρ (e i)) + chiEval R Γ M χ g (ρ (e i)) := by
      induction (ρ (e i)) using TensorProduct.induction_on with
      | zero => simp
      | tmul γ m => simp [chiEval_tmul, add_smul]
      | add x y ihx ihy =>
        simp only [map_add] at ihx ihy ⊢
        rw [ihx, ihy, add_add_add_comm]
    rw [hadd, TensorProduct.add_tmul]
  map_smul' r f := by
    rw [fin_smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsmul : chiEval R Γ M χ (r • f) (ρ (e i)) =
        r • chiEval R Γ M χ f (ρ (e i)) := by
      induction (ρ (e i)) using TensorProduct.induction_on with
      | zero => simp
      | tmul γ m => simp [chiEval_tmul, smul_smul]
      | add x y ihx ihy =>
        simp only [map_add, smul_add] at ihx ihy ⊢
        rw [ihx, ihy]
    rw [hsmul, TensorProduct.smul_tmul']
    rfl

private lemma dualCoact_counit (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ)
    (ρ : M →ₗ[R] Γ ⊗[R] M)
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R))
    (hχ : IsHopfAntipode R Γ ε Δ χ)
    (hcou : IsComoduleCounit R Γ M ε ρ)
    (hdual : IsDualBasis R M k e φ) :
    IsComoduleCounit R Γ (M →ₗ[R] R) ε (dualCoact R Γ M χ ρ k e φ) := by
  intro f
  ext x
  change ((TensorProduct.lid R (M →ₗ[R] R))
    ((LinearMap.rTensor (M →ₗ[R] R) ε.toLinearMap)
      (∑ i : Fin k, (chiEval R Γ M χ f (ρ (e i))) ⊗ₜ[R] (φ i)))) x = f x
  rw [map_sum, map_sum, LinearMap.sum_apply]
  have hterm : ∀ i : Fin k,
      ((TensorProduct.lid R (M →ₗ[R] R))
        ((LinearMap.rTensor (M →ₗ[R] R) ε.toLinearMap)
          ((chiEval R Γ M χ f (ρ (e i))) ⊗ₜ[R] (φ i)))) x =
      ε (chiEval R Γ M χ f (ρ (e i))) * φ i x := by
    intro i
    simp [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_eq_mul]
  simp_rw [hterm]
  have heps : ∀ t : Γ ⊗[R] M,
      ε (chiEval R Γ M χ f t) =
      f ((TensorProduct.lid R M) ((LinearMap.rTensor M ε.toLinearMap) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul γ m =>
      simp only [chiEval_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        map_smul, hχ.2 γ, smul_eq_mul]
      exact mul_comm _ _
    | add a b iha ihb =>
      simp only [map_add] at iha ihb ⊢
      rw [iha, ihb]
  have hsum : (∑ i : Fin k, ε (chiEval R Γ M χ f (ρ (e i))) * φ i x) =
      ε (chiEval R Γ M χ f (ρ (∑ i : Fin k, φ i x • e i))) := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]
  rw [hsum, hdual x, heps (ρ x), hcou x]

private def contractLeft (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) :
    (Γ ⊗[R] (Γ ⊗[R] M)) →ₗ[R] Γ :=
  TensorProduct.lift
    { toFun := fun γ₂ =>
        { toFun := fun t => γ₂ * chiEval R Γ M χ f t
          map_add' := fun t₁ t₂ => by simp [map_add, mul_add]
          map_smul' := fun r t => by
            simp only [map_smul, RingHom.id_apply, Algebra.mul_smul_comm] }
      map_add' := fun γ₂ γ₂' => by
        ext t; simp [add_mul]
      map_smul' := fun r γ₂ => by
        ext t; simp [Algebra.smul_mul_assoc] }

private lemma contractLeft_tmul (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (χ : Γ →ₗ[R] Γ) (f : M →ₗ[R] R) (γ₂ : Γ) (t : Γ ⊗[R] M) :
    contractLeft R Γ M χ f (γ₂ ⊗ₜ[R] t) = γ₂ * chiEval R Γ M χ f t := rfl

private lemma dualCoact_equivariant (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ)
    (ρ : M →ₗ[R] Γ ⊗[R] M)
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R))
    (hχ : IsHopfAntipode R Γ ε Δ χ)
    (hcou : IsComoduleCounit R Γ M ε ρ)
    (hcoassoc : IsComoduleCoassoc R Γ M Δ ρ)
    (hdual : IsDualBasis R M k e φ) :
    IsEvalEquivariant R Γ M ρ (dualCoact R Γ M χ ρ k e φ) := by
  intro f x
  change evalPairΓ R Γ M (∑ i : Fin k, (chiEval R Γ M χ f (ρ (e i))) ⊗ₜ[R] (φ i)) (ρ x) =
    (f x) • (1 : Γ)
  rw [map_sum, LinearMap.sum_apply]
  have h1 : ∀ t : Γ ⊗[R] M,
      (∑ i : Fin k, evalPairΓ R Γ M ((chiEval R Γ M χ f (ρ (e i))) ⊗ₜ[R] (φ i)) t) =
      contractLeft R Γ M χ f ((LinearMap.lTensor Γ ρ) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul γ₂ m =>
      simp only [LinearMap.lTensor_tmul, contractLeft_tmul]
      have hterm : ∀ i : Fin k,
          evalPairΓ R Γ M ((chiEval R Γ M χ f (ρ (e i))) ⊗ₜ[R] (φ i)) (γ₂ ⊗ₜ[R] m) =
          γ₂ * (φ i m • chiEval R Γ M χ f (ρ (e i))) := by
        intro i
        simp [evalPairΓ, evalPairAt, Algebra.mul_smul_comm]
      simp_rw [hterm]
      rw [← fin_mul_sum]
      congr 1
      have hsum : (∑ i : Fin k, φ i m • chiEval R Γ M χ f (ρ (e i))) =
          chiEval R Γ M χ f (ρ (∑ i : Fin k, φ i m • e i)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul]
      rw [hsum, hdual m]
    | add a b iha ihb =>
      simp only [Finset.sum_add_distrib, map_add] at iha ihb ⊢
      rw [iha, ihb]
  rw [h1 (ρ x), ← hcoassoc x]
  have h2 : ∀ t : Γ ⊗[R] M,
      contractLeft R Γ M χ f ((TensorProduct.assoc R Γ Γ M).toLinearMap ((LinearMap.rTensor M Δ) t)) =
      f ((TensorProduct.lid R M) ((LinearMap.rTensor M ε.toLinearMap) t)) • (1 : Γ) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul γ m =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
      have hinner : ∀ d : Γ ⊗[R] Γ,
          contractLeft R Γ M χ f ((TensorProduct.assoc R Γ Γ M).toLinearMap ((LinearMap.rTensor M (LinearMap.id)) (d ⊗ₜ[R] m))) =
          (f m) • (mulLin R Γ ((LinearMap.lTensor Γ χ) d)) := by
        intro d
        induction d using TensorProduct.induction_on with
        | zero => simp
        | tmul γ₁ γ₂ =>
          simp [TensorProduct.assoc_tmul, contractLeft_tmul,
            chiEval_tmul, LinearMap.lTensor_tmul, mulLin, Algebra.mul_smul_comm]
        | add a b iha ihb =>
          simp only [TensorProduct.add_tmul, map_add, smul_add] at iha ihb ⊢
          rw [iha, ihb]
      have hinner' := hinner (Δ γ)
      change contractLeft R Γ M χ f ((TensorProduct.assoc R Γ Γ M).toLinearMap (Δ γ ⊗ₜ[R] m)) =
        (f m) • (mulLin R Γ ((LinearMap.lTensor Γ χ) (Δ γ))) at hinner'
      rw [hinner', hχ.1 γ, smul_smul, mul_comm, smul_eq_mul]
      rfl
    | add a b iha ihb =>
      simp only [map_add, add_smul] at iha ihb ⊢
      rw [iha, ihb]
  rw [h2 (ρ x), hcou x]

private lemma triangles_hold (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R))
    (hdual : IsDualBasis R M k e φ) :
    leftTriangle R M k e φ = LinearMap.id ∧
    rightTriangle R M k e φ = LinearMap.id := by
  constructor
  · ext f x
    simp only [leftTriangle, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, LinearMap.id_apply]
    change ((TensorProduct.lid R (M →ₗ[R] R))
      ((LinearMap.rTensor (M →ₗ[R] R) (evalLin R M))
        ((TensorProduct.assoc R (M →ₗ[R] R) M (M →ₗ[R] R)).symm
          (f ⊗ₜ[R] ((1 : R) • ∑ i : Fin k, e i ⊗ₜ[R] φ i))))) x = f x
    rw [one_smul, TensorProduct.tmul_sum, map_sum, map_sum, map_sum,
      LinearMap.sum_apply]
    have hterm : ∀ i : Fin k,
        ((TensorProduct.lid R (M →ₗ[R] R))
          ((LinearMap.rTensor (M →ₗ[R] R) (evalLin R M))
            ((TensorProduct.assoc R (M →ₗ[R] R) M (M →ₗ[R] R)).symm
              (f ⊗ₜ[R] (e i ⊗ₜ[R] φ i))))) x =
        f (e i) * φ i x := by
      intro i
      simp [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, evalLin,
        TensorProduct.lid_tmul, smul_eq_mul]
    simp_rw [hterm]
    have hsum : (∑ i : Fin k, f (e i) * φ i x) = f (∑ i : Fin k, φ i x • e i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum, hdual x]
  · ext x
    simp only [rightTriangle, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, LinearMap.id_apply]
    change (TensorProduct.rid R M)
      ((LinearMap.lTensor M (evalLin R M))
        ((TensorProduct.assoc R M (M →ₗ[R] R) M)
          (((1 : R) • ∑ i : Fin k, e i ⊗ₜ[R] φ i) ⊗ₜ[R] x))) = x
    rw [one_smul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
    have hterm : ∀ i : Fin k,
        (TensorProduct.rid R M)
          ((LinearMap.lTensor M (evalLin R M))
            ((TensorProduct.assoc R M (M →ₗ[R] R) M)
              ((e i ⊗ₜ[R] φ i) ⊗ₜ[R] x))) =
        φ i x • e i := by
      intro i
      simp [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, evalLin,
        TensorProduct.rid_tmul]
    simp_rw [hterm]
    exact hdual x

private lemma dual_iso (R A B₁ B₂ : Type) [CommRing R]
    [AddCommGroup A] [Module R A]
    [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup B₂] [Module R B₂]
    (ev₁ : B₁ ⊗[R] A →ₗ[R] R) (coev₁ : R →ₗ[R] A ⊗[R] B₁)
    (ev₂ : B₂ ⊗[R] A →ₗ[R] R) (coev₂ : R →ₗ[R] A ⊗[R] B₂)
    (h₁ : IsDualPair R A B₁ ev₁ coev₁)
    (h₂ : IsDualPair R A B₂ ev₂ coev₂) :
    Nonempty (B₁ ≃ₗ[R] B₂) := by
  let to₁₂ : B₁ →ₗ[R] B₂ :=
    (TensorProduct.lid R B₂).toLinearMap.comp
      ((LinearMap.rTensor B₂ ev₁).comp
        ((TensorProduct.assoc R B₁ A B₂).symm.toLinearMap.comp
          ((LinearMap.lTensor B₁ coev₂).comp
            (TensorProduct.rid R B₁).symm.toLinearMap)))
  let to₂₁ : B₂ →ₗ[R] B₁ :=
    (TensorProduct.lid R B₁).toLinearMap.comp
      ((LinearMap.rTensor B₁ ev₂).comp
        ((TensorProduct.assoc R B₂ A B₁).symm.toLinearMap.comp
          ((LinearMap.lTensor B₂ coev₁).comp
            (TensorProduct.rid R B₂).symm.toLinearMap)))
  have hpair : ∀ (evX : B₁ ⊗[R] A →ₗ[R] R) (evY : B₂ ⊗[R] A →ₗ[R] R)
      (b₁ : B₁) (t : A ⊗[R] B₂) (a : A),
      evY (((TensorProduct.lid R B₂) ((LinearMap.rTensor B₂ evX)
        ((TensorProduct.assoc R B₁ A B₂).symm (b₁ ⊗ₜ[R] t)))) ⊗ₜ[R] a) =
      evX (b₁ ⊗ₜ[R] ((TensorProduct.rid R A) ((LinearMap.lTensor A evY)
        ((TensorProduct.assoc R A B₂ A) (t ⊗ₜ[R] a))))) := by
    intro evX evY b₁ t a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b₂ =>
      simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.smul_tmul, map_smul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, TensorProduct.tmul_smul, smul_eq_mul, mul_comm]
    | add x y ihx ihy =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at ihx ihy ⊢
      rw [ihx, ihy]
  have hev_comm : ∀ (b₁ : B₁) (a : A), ev₂ (to₁₂ b₁ ⊗ₜ[R] a) = ev₁ (b₁ ⊗ₜ[R] a) := by
    intro b₁ a
    have hstep := hpair ev₁ ev₂ b₁ (coev₂ 1) a
    have hright : (TensorProduct.rid R A) ((LinearMap.lTensor A ev₂)
        ((TensorProduct.assoc R A B₂ A) (coev₂ 1 ⊗ₜ[R] a))) = a := by
      have h2r := LinearMap.congr_fun h₂.2 a
      simpa [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
        LinearMap.rTensor_tmul, LinearMap.id_apply] using h2r
    rw [hright] at hstep
    simpa [to₁₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul] using hstep
  have hcomp_l : ∀ b₁ : B₁, to₂₁ (to₁₂ b₁) = b₁ := by
    intro b₁
    have hlift : ∀ t : A ⊗[R] B₁,
        (TensorProduct.lid R B₁) ((LinearMap.rTensor B₁ ev₂)
          ((TensorProduct.assoc R B₂ A B₁).symm (to₁₂ b₁ ⊗ₜ[R] t))) =
        (TensorProduct.lid R B₁) ((LinearMap.rTensor B₁ ev₁)
          ((TensorProduct.assoc R B₁ A B₁).symm (b₁ ⊗ₜ[R] t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b₁' =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        rw [hev_comm b₁ a]
      | add x y ihx ihy =>
        simp only [TensorProduct.tmul_add, map_add] at ihx ihy ⊢
        rw [ihx, ihy]
    have h1l := LinearMap.congr_fun h₁.1 b₁
    have h21 : to₂₁ (to₁₂ b₁) =
        (TensorProduct.lid R B₁) ((LinearMap.rTensor B₁ ev₂)
          ((TensorProduct.assoc R B₂ A B₁).symm (to₁₂ b₁ ⊗ₜ[R] coev₁ 1))) := by
      simp [to₂₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul]
    rw [h21, hlift (coev₁ 1)]
    simpa [LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, LinearMap.id_apply] using h1l
  -- Symmetric direction to₁₂ (to₂₁ b₂) = b₂
  have hpair' : ∀ (evX : B₂ ⊗[R] A →ₗ[R] R) (evY : B₁ ⊗[R] A →ₗ[R] R)
      (b₂ : B₂) (t : A ⊗[R] B₁) (a : A),
      evY (((TensorProduct.lid R B₁) ((LinearMap.rTensor B₁ evX)
        ((TensorProduct.assoc R B₂ A B₁).symm (b₂ ⊗ₜ[R] t)))) ⊗ₜ[R] a) =
      evX (b₂ ⊗ₜ[R] ((TensorProduct.rid R A) ((LinearMap.lTensor A evY)
        ((TensorProduct.assoc R A B₁ A) (t ⊗ₜ[R] a))))) := by
    intro evX evY b₂ t a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a' b₁ =>
      simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        TensorProduct.smul_tmul, map_smul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, TensorProduct.tmul_smul, smul_eq_mul, mul_comm]
    | add x y ihx ihy =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at ihx ihy ⊢
      rw [ihx, ihy]
  have hev_comm' : ∀ (b₂ : B₂) (a : A), ev₁ (to₂₁ b₂ ⊗ₜ[R] a) = ev₂ (b₂ ⊗ₜ[R] a) := by
    intro b₂ a
    have hstep := hpair' ev₂ ev₁ b₂ (coev₁ 1) a
    have hright : (TensorProduct.rid R A) ((LinearMap.lTensor A ev₁)
        ((TensorProduct.assoc R A B₁ A) (coev₁ 1 ⊗ₜ[R] a))) = a := by
      have h1r := LinearMap.congr_fun h₁.2 a
      simpa [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_symm_apply,
        LinearMap.rTensor_tmul, LinearMap.id_apply] using h1r
    rw [hright] at hstep
    simpa [to₂₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul] using hstep
  have hcomp_r : ∀ b₂ : B₂, to₁₂ (to₂₁ b₂) = b₂ := by
    intro b₂
    have hlift : ∀ t : A ⊗[R] B₂,
        (TensorProduct.lid R B₂) ((LinearMap.rTensor B₂ ev₁)
          ((TensorProduct.assoc R B₁ A B₂).symm (to₂₁ b₂ ⊗ₜ[R] t))) =
        (TensorProduct.lid R B₂) ((LinearMap.rTensor B₂ ev₂)
          ((TensorProduct.assoc R B₂ A B₂).symm (b₂ ⊗ₜ[R] t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b₂' =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
        rw [hev_comm' b₂ a]
      | add x y ihx ihy =>
        simp only [TensorProduct.tmul_add, map_add] at ihx ihy ⊢
        rw [ihx, ihy]
    have h2l := LinearMap.congr_fun h₂.1 b₂
    have h12 : to₁₂ (to₂₁ b₂) =
        (TensorProduct.lid R B₂) ((LinearMap.rTensor B₂ ev₁)
          ((TensorProduct.assoc R B₁ A B₂).symm (to₂₁ b₂ ⊗ₜ[R] coev₂ 1))) := by
      simp [to₁₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul]
    rw [h12, hlift (coev₂ 1)]
    simpa [LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, LinearMap.id_apply] using h2l
  exact ⟨LinearEquiv.ofLinearMap to₁₂ to₂₁ (LinearMap.ext hcomp_r) (LinearMap.ext hcomp_l)⟩

end OMA.S_mo_324473.Proof

theorem OMA.solution : type_of% @OMA.S_mo_324473.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R Γ M _ _ _ _ _ ε Δ χ ρ k e φ hχ hcou hcoassoc hdual
    refine ⟨OMA.S_mo_324473.Proof.dualCoact R Γ M χ ρ k e φ,
      OMA.S_mo_324473.Proof.dualCoact_counit R Γ M ε Δ χ ρ k e φ hχ hcou hdual,
      OMA.S_mo_324473.Proof.dualCoact_equivariant R Γ M ε Δ χ ρ k e φ hχ hcou hcoassoc hdual,
      OMA.S_mo_324473.Proof.triangles_hold R M k e φ hdual⟩
  · intro R A B₁ B₂ _ _ _ _ _ _ _ ev₁ coev₁ ev₂ coev₂ h₁ h₂
    exact OMA.S_mo_324473.Proof.dual_iso R A B₁ B₂ ev₁ coev₁ ev₂ coev₂ h₁ h₂
  · intro M _ p hp htor f
    ext x
    have h0 : (p : ℤ) * f x = 0 := by
      have h1 : (p : ℤ) • f x = f ((p : ℤ) • x) := (map_zsmul f (p : ℤ) x).symm
      rw [htor x, map_zero, smul_eq_mul] at h1
      exact h1
    exact (mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hp))
  · intro p hp
    refine ⟨LinearMap.id, fun h h_eq => ?_⟩
    have h1 : (1 : ℤ) = (p : ℤ) * h 1 := by
      have := LinearMap.congr_fun h_eq 1
      simpa using this
    have hp1 : (1 : ℤ) < (p : ℤ) := Int.ofNat_lt.mpr hp
    have hdiv : (p : ℤ) ∣ 1 := ⟨h 1, h1⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdiv
    omega
