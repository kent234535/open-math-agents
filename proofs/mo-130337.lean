import OMAStatements.S_mo_130337

open OMA.S_mo_130337
open scoped TensorProduct

namespace OMA.P_mo_130337

section Part1_Koszul

private lemma parityAut_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) :
    parityAut R M (ExteriorAlgebra.ι R m) = -ExteriorAlgebra.ι R m := by
  simp [parityAut]

private lemma parityAut_invol {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : ExteriorAlgebra R M) :
    parityAut R M (parityAut R M a) = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [parityAut_ι]
  | mul x y hx hy => simp [map_mul, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma koszulAction_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (m : M) (p : ExteriorAlgebra R M × ExteriorAlgebra R M) :
    koszulAction φ (ExteriorAlgebra.ι R m) p =
      (-(ExteriorAlgebra.ι R m * p.1) + φ m • p.2, ExteriorAlgebra.ι R m * p.2) := by
  simp [koszulAction]

private lemma koszulDiff_ι {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (m : M) :
    koszulDiff φ (ExteriorAlgebra.ι R m) = algebraMap R (ExteriorAlgebra R M) (φ m) := by
  simp [koszulDiff, koszulAction_ι, Algebra.algebraMap_eq_smul_one]

private lemma koszulDiff_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (r : R) :
    koszulDiff φ (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  simp [koszulDiff, Algebra.algebraMap_eq_smul_one]

private lemma koszulAction_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (a : ExteriorAlgebra R M)
    (p : ExteriorAlgebra R M × ExteriorAlgebra R M) :
    koszulAction φ a p = (parityAut R M a * p.1 + koszulDiff φ a * p.2, a * p.2) := by
  induction a using ExteriorAlgebra.induction generalizing p with
  | algebraMap r =>
    rw [koszulDiff_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one]
    rfl
  | ι m =>
    simp [koszulAction_ι, parityAut_ι, koszulDiff_ι, Algebra.algebraMap_eq_smul_one]
  | mul x y hx hy =>
    have hmul : koszulDiff φ (x * y) = parityAut R M x * koszulDiff φ y + koszulDiff φ x * y := by
      change (koszulAction φ (x * y) (0, 1)).1 = _
      rw [map_mul, Module.End.mul_apply, hy, hx]
      simp
    rw [map_mul, Module.End.mul_apply, hy, hx, hmul, map_mul]
    apply Prod.ext
    · dsimp only
      rw [mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc]
    · dsimp only
      rw [mul_assoc]
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add]
    apply Prod.ext
    · simp only [Prod.fst_add]
      rw [add_mul, add_mul, add_add_add_comm]
    · simp only [Prod.snd_add]
      rw [add_mul]

private lemma koszulDiff_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (a b : ExteriorAlgebra R M) :
    koszulDiff φ (a * b) = koszulDiff φ a * b + parityAut R M a * koszulDiff φ b := by
  change (koszulAction φ (a * b) (0, 1)).1 = _
  rw [map_mul, Module.End.mul_apply, koszulAction_eq, koszulAction_eq]
  simp [add_comm]

private lemma parityAut_koszulDiff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (a : ExteriorAlgebra R M) :
    parityAut R M (koszulDiff φ a) = -koszulDiff φ (parityAut R M a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [koszulDiff_algebraMap]
  | ι m => simp [parityAut_ι, koszulDiff_ι]
  | mul x y hx hy =>
    rw [koszulDiff_mul, map_add, map_mul, map_mul, hx, hy, map_mul, koszulDiff_mul,
      parityAut_invol]
    simp [mul_neg, neg_mul, add_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy, neg_add]

private lemma koszulDiff_sq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] R) (a : ExteriorAlgebra R M) :
    koszulDiff φ (koszulDiff φ a) = 0 := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [koszulDiff_algebraMap]
  | ι m => rw [koszulDiff_ι, koszulDiff_algebraMap]
  | mul x y hx hy =>
    rw [koszulDiff_mul, map_add, koszulDiff_mul, koszulDiff_mul, hx, hy, parityAut_koszulDiff]
    simp
  | add x y hx hy => simp [map_add, hx, hy]

private lemma extMap_ι {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (m : M) :
    extMap f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by
  simp [extMap]

private lemma extMap_parityAut {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : ExteriorAlgebra R M) :
    parityAut R N (extMap f a) = extMap f (parityAut R M a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [extMap_ι, parityAut_ι]
  | mul x y hx hy => simp [map_mul, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma koszulDiff_extMap {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (f : M →ₗ[R] N)
    (h : ψ.comp f = φ) (a : ExteriorAlgebra R M) :
    koszulDiff ψ (extMap f a) = extMap f (koszulDiff φ a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [koszulDiff_algebraMap]
  | ι m =>
    have hfm : ψ (f m) = φ m := LinearMap.congr_fun h m
    simp [extMap_ι, koszulDiff_ι, hfm]
  | mul x y hx hy =>
    rw [map_mul, koszulDiff_mul, koszulDiff_mul, map_add, map_mul, map_mul, hx, hy,
      extMap_parityAut]
  | add x y hx hy => simp [map_add, hx, hy]

end Part1_Koszul

section Part2_KoszulTate

private noncomputable def tateLift {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) :
    SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V) :=
  SymmetricAlgebra.lift
    { toFun := fun v =>
        TrivSqZeroExt.inl (SymmetricAlgebra.ι R V v) +
        TrivSqZeroExt.inr ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v))
      map_add' := fun v₁ v₂ => by
        rw [map_add, map_add, map_add, TensorProduct.tmul_add,
          TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add, add_add_add_comm]
      map_smul' := fun r v => by
        simp [map_smul, TensorProduct.tmul_smul, smul_add] }

private lemma tateLift_ι {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (v : V) :
    tateLift δ (SymmetricAlgebra.ι R V v) =
      TrivSqZeroExt.inl (SymmetricAlgebra.ι R V v) +
      TrivSqZeroExt.inr ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v)) := by
  simp [tateLift]

private lemma tateLift_fst {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V) :
    TrivSqZeroExt.fst (tateLift δ s) = s := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    rfl
  | ι v => simp [tateLift_ι]
  | mul s₁ s₂ h₁ h₂ => rw [map_mul, TrivSqZeroExt.fst_mul, h₁, h₂]
  | add s₁ s₂ h₁ h₂ => rw [map_add, TrivSqZeroExt.fst_add, h₁, h₂]

private lemma tateDer_algebraMap {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (r : R) :
    tateDer δ (algebraMap R (SymmetricAlgebra R V) r) = 0 := by
  change TrivSqZeroExt.snd (tateLift δ (algebraMap R (SymmetricAlgebra R V) r)) = 0
  rw [AlgHom.commutes]
  rfl

private lemma tateDer_one {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) :
    tateDer δ (1 : SymmetricAlgebra R V) = 0 := by
  simpa using tateDer_algebraMap δ 1

private lemma tateDer_ι {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (v : V) :
    tateDer δ (SymmetricAlgebra.ι R V v) =
      (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v) := by
  change TrivSqZeroExt.snd (tateLift δ (SymmetricAlgebra.ι R V v)) = _
  rw [tateLift_ι]
  simp

private lemma tmul_one_comm {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * a = a * (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s' x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, mul_comm s s']
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

private lemma sym_smul_eq_tmul_one_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    s • a = (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s' x =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  | add a b ha hb => rw [smul_add, mul_add, ha, hb]

private lemma tateDer_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (s₁ s₂ : SymmetricAlgebra R V) :
    tateDer δ (s₁ * s₂) =
      (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂ +
      (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₁ := by
  change TrivSqZeroExt.snd (tateLift δ (s₁ * s₂)) = _
  rw [map_mul, TrivSqZeroExt.snd_mul, tateLift_fst, tateLift_fst, op_smul_eq_smul,
    sym_smul_eq_tmul_one_mul, sym_smul_eq_tmul_one_mul]
  rfl

private lemma ι_mul_comm_parity {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : M) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R m * x = parityAut R M x * ExteriorAlgebra.ι R m := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.commutes]
  | ι n =>
    rw [parityAut_ι, neg_mul]
    have h : ExteriorAlgebra.ι R (m + n) * ExteriorAlgebra.ι R (m + n) = 0 :=
      ExteriorAlgebra.ι_sq_zero (m + n)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  | mul x y hx hy =>
    rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, hx, hy]

private lemma tateDer_mul_one_tmul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V)
    (x : ExteriorAlgebra R M) :
    tateDer δ s * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) =
      ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x) * tateDer δ s := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r => simp [tateDer_algebraMap]
  | ι v =>
    rw [tateDer_ι, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, ι_mul_comm_parity]
  | mul s₁ s₂ h₁ h₂ =>
    rw [tateDer_mul, add_mul, mul_add, mul_assoc, h₂, mul_assoc, h₁, ← mul_assoc, ← mul_assoc,
      tmul_one_comm s₁, tmul_one_comm s₂, mul_assoc, mul_assoc]
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, add_mul, mul_add, h₁, h₂]

private lemma ktDiff_tmul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
    (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktDiff φ δ (s ⊗ₜ[R] x) =
      s ⊗ₜ[R] koszulDiff φ x + tateDer δ s * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) :=
  rfl

private lemma ktDiff_one_tmul_ι {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (m : M) :
    ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) =
      algebraMap R (KTAlg R M V) (φ m) := by
  rw [ktDiff_tmul, tateDer_one, zero_mul, add_zero, koszulDiff_ι,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  rfl

private lemma ktDiff_ι_tmul_one {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (v : V) :
    ktDiff φ δ (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
      (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v) := by
  rw [ktDiff_tmul, show (1 : ExteriorAlgebra R M) = algebraMap R _ 1 from (map_one _).symm,
    koszulDiff_algebraMap, TensorProduct.tmul_zero, zero_add, tateDer_ι]
  exact mul_one _

private lemma ktDiff_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
    (a b : KTAlg R M V) :
    ktDiff φ δ (a * b) = ktDiff φ δ a * b + ktParity R M V a * ktDiff φ δ b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add, map_add, add_mul, add_mul, add_add_add_comm]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂, map_add, mul_add, mul_add, add_add_add_comm]
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ktDiff_tmul, ktDiff_tmul, ktDiff_tmul,
        koszulDiff_mul, tateDer_mul, TensorProduct.tmul_add, add_mul, add_mul, mul_add]
      have hp : ktParity R M V (s₁ ⊗ₜ[R] x₁) = s₁ ⊗ₜ[R] parityAut R M x₁ := rfl
      rw [hp, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have hterm3 :
          (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₁ *
            ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂)) =
          tateDer δ s₁ * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₁) * (s₂ ⊗ₜ[R] x₂) := by
        rw [mul_assoc (tateDer δ s₁), Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          show s₂ ⊗ₜ[R] (x₁ * x₂) =
            (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂)) by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
          ← mul_assoc (tateDer δ s₁), ← tmul_one_comm s₂ (tateDer δ s₁)]
      have hterm4 :
          (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂ *
            ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂)) =
          (s₁ ⊗ₜ[R] parityAut R M x₁) * (tateDer δ s₂ * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₂)) := by
        calc (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂ *
              ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂))
            = (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) *
                (tateDer δ s₂ * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₁) *
                  ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₂)) := by
              rw [mul_assoc, mul_assoc (tateDer δ s₂), Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          _ = (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) *
                (((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x₁) * tateDer δ s₂ *
                  ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₂)) := by
              rw [tateDer_mul_one_tmul]
          _ = (s₁ ⊗ₜ[R] parityAut R M x₁) *
                (tateDer δ s₂ * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₂)) := by
              rw [mul_assoc ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x₁),
                ← mul_assoc (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)),
                Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hterm3, hterm4, add_comm ((s₁ ⊗ₜ[R] parityAut R M x₁) * _), add_add_add_comm]

private lemma ktParity_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (a b : KTAlg R M V) :
    ktParity R M V (a * b) = ktParity R M V a * ktParity R M V b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change (s₁ * s₂) ⊗ₜ[R] parityAut R M (x₁ * x₂) =
        (s₁ ⊗ₜ[R] parityAut R M x₁) * (s₂ ⊗ₜ[R] parityAut R M x₂)
      rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma kt_mul_neg {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (a b : KTAlg R M V) :
    a * (-b) = -(a * b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mul_add, neg_add_cancel, mul_zero]

private lemma kt_neg_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (a b : KTAlg R M V) :
    (-a) * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_mul, neg_add_cancel, zero_mul]

private lemma ktParity_tateDer {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V) :
    ktParity R M V (tateDer δ s) = -tateDer δ s := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r => simp [tateDer_algebraMap]
  | ι v =>
    rw [tateDer_ι]
    change (1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M (ExteriorAlgebra.ι R (δ v)) = _
    rw [parityAut_ι, TensorProduct.tmul_neg]
  | mul s₁ s₂ h₁ h₂ =>
    rw [tateDer_mul, map_add, ktParity_mul, ktParity_mul, h₁, h₂]
    have hp1 : ktParity R M V (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
        s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M) := by
      change s₁ ⊗ₜ[R] parityAut R M 1 = _
      rw [map_one]
    have hp2 : ktParity R M V (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
        s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M) := by
      change s₂ ⊗ₜ[R] parityAut R M 1 = _
      rw [map_one]
    rw [hp1, hp2, kt_mul_neg, kt_mul_neg, neg_add]
  | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]

private lemma ktParity_ktDiff {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (a : KTAlg R M V) :
    ktParity R M V (ktDiff φ δ a) = -ktDiff φ δ (ktParity R M V a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    rw [ktDiff_tmul, map_add, ktParity_mul, ktParity_tateDer]
    have hp1 : ktParity R M V (s ⊗ₜ[R] koszulDiff φ x) =
        -(s ⊗ₜ[R] koszulDiff φ (parityAut R M x)) := by
      change s ⊗ₜ[R] parityAut R M (koszulDiff φ x) = _
      rw [parityAut_koszulDiff, TensorProduct.tmul_neg]
    have hp2 : ktParity R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) =
        (1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x := rfl
    have hp3 : ktParity R M V (s ⊗ₜ[R] x) = s ⊗ₜ[R] parityAut R M x := rfl
    rw [hp1, hp2, hp3, ktDiff_tmul, kt_neg_mul, neg_add]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]

private lemma ktDiff_sq_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
    {a b : KTAlg R M V}
    (ha : ktDiff φ δ (ktDiff φ δ a) = 0) (hb : ktDiff φ δ (ktDiff φ δ b) = 0) :
    ktDiff φ δ (ktDiff φ δ (a * b)) = 0 := by
  rw [ktDiff_mul, map_add, ktDiff_mul, ktDiff_mul, ha, hb, zero_mul, zero_add, mul_zero,
    add_zero, ktParity_ktDiff, kt_neg_mul, neg_add_cancel]

private lemma ktDiff_sq {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
    (hφδ : φ.comp δ = 0) (a : KTAlg R M V) :
    ktDiff φ δ (ktDiff φ δ a) = 0 := by
  have hS : ∀ s : SymmetricAlgebra R V,
      ktDiff φ δ (ktDiff φ δ (s ⊗ₜ[R] (1 : ExteriorAlgebra R M))) = 0 := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r =>
      have h0 : ktDiff φ δ (algebraMap R (SymmetricAlgebra R V) r ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
          0 := by
        rw [ktDiff_tmul, tateDer_algebraMap, zero_mul, add_zero,
          show (1 : ExteriorAlgebra R M) = algebraMap R _ 1 from (map_one _).symm,
          koszulDiff_algebraMap, TensorProduct.tmul_zero]
      rw [h0, map_zero]
    | ι v =>
      have hv : φ (δ v) = 0 := LinearMap.congr_fun hφδ v
      rw [ktDiff_ι_tmul_one, ktDiff_one_tmul_ι, hv, map_zero]
    | mul s₁ s₂ h₁ h₂ =>
      rw [show (s₁ * s₂) ⊗ₜ[R] (1 : ExteriorAlgebra R M) =
          (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]]
      exact ktDiff_sq_mul φ δ h₁ h₂
    | add s₁ s₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂, add_zero]
  have hE : ∀ x : ExteriorAlgebra R M,
      ktDiff φ δ (ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x)) = 0 := by
    intro x
    rw [ktDiff_tmul, tateDer_one, zero_mul, add_zero, ktDiff_tmul, tateDer_one, zero_mul,
      add_zero, koszulDiff_sq, TensorProduct.tmul_zero]
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    rw [show s ⊗ₜ[R] x =
        (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact ktDiff_sq_mul φ δ (hS s) (hE x)
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

private lemma ktMap_mul {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : M →ₗ[R] N) (g : V →ₗ[R] W) (a b : KTAlg R M V) :
    TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (a * b) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a *
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      change symMap g (s₁ * s₂) ⊗ₜ[R] extMap f (x₁ * x₂) =
        (symMap g s₁ * symMap g s₂) ⊗ₜ[R] (extMap f x₁ * extMap f x₂)
      rw [map_mul, map_mul]

private lemma tateDer_symMap {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (δ : V →ₗ[R] M) (δ' : W →ₗ[R] N) (f : M →ₗ[R] N) (g : V →ₗ[R] W)
    (h : f.comp δ = δ'.comp g) (s : SymmetricAlgebra R V) :
    tateDer δ' (symMap g s) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (tateDer δ s) := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r => simp [tateDer_algebraMap]
  | ι v =>
    have hv : f (δ v) = δ' (g v) := LinearMap.congr_fun h v
    have hsg : symMap g (SymmetricAlgebra.ι R V v) = SymmetricAlgebra.ι R W (g v) := by
      simp [symMap]
    rw [hsg, tateDer_ι, tateDer_ι, TensorProduct.map_tmul]
    change (1 : SymmetricAlgebra R W) ⊗ₜ[R] ExteriorAlgebra.ι R (δ' (g v)) =
      symMap g 1 ⊗ₜ[R] extMap f (ExteriorAlgebra.ι R (δ v))
    rw [map_one, extMap_ι, hv]
  | mul s₁ s₂ h₁ h₂ =>
    rw [map_mul, tateDer_mul, tateDer_mul, map_add, ktMap_mul, ktMap_mul, h₁, h₂]
    have h1 : TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap
        (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = symMap g s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R N) := by
      rw [TensorProduct.map_tmul]
      change symMap g s₁ ⊗ₜ[R] extMap f 1 = _
      rw [map_one]
    have h2 : TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap
        (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = symMap g s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R N) := by
      rw [TensorProduct.map_tmul]
      change symMap g s₂ ⊗ₜ[R] extMap f 1 = _
      rw [map_one]
    rw [h1, h2]
  | add s₁ s₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma ktDiff_map {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (δ : V →ₗ[R] M) (δ' : W →ₗ[R] N)
    (f : M →ₗ[R] N) (g : V →ₗ[R] W)
    (hφ : ψ.comp f = φ) (hδ : f.comp δ = δ'.comp g) (a : KTAlg R M V) :
    ktDiff ψ δ' (TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (ktDiff φ δ a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
    rw [TensorProduct.map_tmul, ktDiff_tmul, ktDiff_tmul, map_add, TensorProduct.map_tmul,
      ktMap_mul]
    change symMap g s ⊗ₜ[R] koszulDiff ψ (extMap f x) +
        tateDer δ' (symMap g s) * ((1 : SymmetricAlgebra R W) ⊗ₜ[R] extMap f x) =
      symMap g s ⊗ₜ[R] extMap f (koszulDiff φ x) +
        TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (tateDer δ s) *
        TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap
          ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x)
    rw [koszulDiff_extMap φ ψ f hφ x, tateDer_symMap δ δ' f g hδ s, TensorProduct.map_tmul]
    change _ = symMap g s ⊗ₜ[R] extMap f (koszulDiff φ x) +
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (tateDer δ s) *
        (symMap g 1 ⊗ₜ[R] extMap f x)
    rw [map_one]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

end Part2_KoszulTate

section Part4_Indecomposables

private noncomputable def augS (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    SymmetricAlgebra R V →ₐ[R] R :=
  SymmetricAlgebra.lift (0 : V →ₗ[R] R)

private def augE (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    ExteriorAlgebra R M →ₐ[R] R :=
  ExteriorAlgebra.lift R ⟨0, fun _ => by simp⟩

private lemma ktAug_tmul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktAug R M V (s ⊗ₜ[R] x) = augS R V s * augE R M x :=
  rfl

private lemma ktIndecM_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (a b : KTAlg R M V) :
    ktIndecM R M V (a * b) =
      ktAug R M V a • ktIndecM R M V b + ktAug R M V b • ktIndecM R M V a := by
  let _ : Module Rᵐᵒᵖ M :=
    { smul := fun r m => r.unop • m
      one_smul := fun m => one_smul R m
      mul_smul := fun r s m => by
        change (s.unop * r.unop) • m = r.unop • (s.unop • m)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r x y => smul_add r.unop x y
      add_smul := fun r s m => add_smul r.unop s.unop m
      zero_smul := fun m => zero_smul R m }
  have _ : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  let projE : ExteriorAlgebra R M →ₐ[R] TrivSqZeroExt R M :=
    ExteriorAlgebra.lift R
      ⟨{ toFun := TrivSqZeroExt.inr
         map_add' := fun m₁ m₂ => TrivSqZeroExt.inr_add R m₁ m₂
         map_smul' := fun r m => TrivSqZeroExt.inr_smul R r m },
       fun m => TrivSqZeroExt.inr_mul_inr R m m⟩
  have hfst : ∀ x : ExteriorAlgebra R M, TrivSqZeroExt.fst (projE x) = augE R M x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    | ι m => simp [projE, augE]
    | mul x₁ x₂ h₁ h₂ => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, TrivSqZeroExt.fst_add, h₁, h₂]
  have htoM : ∀ x₁ x₂ : ExteriorAlgebra R M,
      TrivSqZeroExt.snd (projE (x₁ * x₂)) =
        augE R M x₁ • TrivSqZeroExt.snd (projE x₂) +
        augE R M x₂ • TrivSqZeroExt.snd (projE x₁) := by
    intro x₁ x₂
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul]
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add, map_add, add_smul, smul_add, add_add_add_comm]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂, map_add, map_add, smul_add, add_smul, add_add_add_comm]
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ktAug_tmul, ktAug_tmul]
      change augS R V (s₁ * s₂) • TrivSqZeroExt.snd (projE (x₁ * x₂)) =
        (augS R V s₁ * augE R M x₁) • (augS R V s₂ • TrivSqZeroExt.snd (projE x₂)) +
        (augS R V s₂ * augE R M x₂) • (augS R V s₁ • TrivSqZeroExt.snd (projE x₁))
      rw [map_mul, htoM, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      congr 1
      · congr 1; exact mul_right_comm (augS R V s₁) (augS R V s₂) (augE R M x₁)
      · congr 1
        rw [mul_comm (augS R V s₁) (augS R V s₂), mul_right_comm]

private lemma ktIndecV_mul {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (a b : KTAlg R M V) :
    ktIndecV R M V (a * b) =
      ktAug R M V a • ktIndecV R M V b + ktAug R M V b • ktIndecV R M V a := by
  let _ : Module Rᵐᵒᵖ V :=
    { smul := fun r v => r.unop • v
      one_smul := fun v => one_smul R v
      mul_smul := fun r s v => by
        change (s.unop * r.unop) • v = r.unop • (s.unop • v)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r x y => smul_add r.unop x y
      add_smul := fun r s v => add_smul r.unop s.unop v
      zero_smul := fun v => zero_smul R v }
  have _ : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
  let projS : SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt R V :=
    SymmetricAlgebra.lift
      { toFun := TrivSqZeroExt.inr
        map_add' := fun v₁ v₂ => TrivSqZeroExt.inr_add R v₁ v₂
        map_smul' := fun r v => TrivSqZeroExt.inr_smul R r v }
  have hfst : ∀ s : SymmetricAlgebra R V, TrivSqZeroExt.fst (projS s) = augS R V s := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      rfl
    | ι v => simp [projS, augS]
    | mul s₁ s₂ h₁ h₂ => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, h₁, h₂]
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, TrivSqZeroExt.fst_add, h₁, h₂]
  have htoV : ∀ s₁ s₂ : SymmetricAlgebra R V,
      TrivSqZeroExt.snd (projS (s₁ * s₂)) =
        augS R V s₁ • TrivSqZeroExt.snd (projS s₂) +
        augS R V s₂ • TrivSqZeroExt.snd (projS s₁) := by
    intro s₁ s₂
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul]
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, map_add, h₁, h₂, map_add, map_add, add_smul, smul_add, add_add_add_comm]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add, map_add, h₁, h₂, map_add, map_add, smul_add, add_smul, add_add_add_comm]
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ktAug_tmul, ktAug_tmul]
      change augE R M (x₁ * x₂) • TrivSqZeroExt.snd (projS (s₁ * s₂)) =
        (augS R V s₁ * augE R M x₁) • (augE R M x₂ • TrivSqZeroExt.snd (projS s₂)) +
        (augS R V s₂ * augE R M x₂) • (augE R M x₁ • TrivSqZeroExt.snd (projS s₁))
      rw [map_mul, htoV, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      congr 1
      · congr 1
        rw [mul_comm (augE R M x₁ * augE R M x₂) (augS R V s₁), ← mul_assoc]
      · congr 1
        rw [mul_comm (augE R M x₁) (augE R M x₂),
          mul_comm (augE R M x₂ * augE R M x₁) (augS R V s₂), ← mul_assoc]

private lemma part4_indec :
    ∀ (R M V : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
      (m : M) (v : V) (a b : KTAlg R M V),
      ktAug R M V (1 : KTAlg R M V) = 1 ∧
      ktAug R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0 ∧
      ktAug R M V (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = 0 ∧
      ktIndecM R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) = m ∧
      ktIndecM R M V (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = 0 ∧
      ktIndecV R M V ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) = 0 ∧
      ktIndecV R M V (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = v ∧
      (ktAug R M V a = 0 → ktAug R M V b = 0 →
        ktIndecM R M V (a * b) = 0 ∧ ktIndecV R M V (a * b) = 0) := by
  intro R M V _ _ _ _ _ m v a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change augS R V 1 * augE R M 1 = 1
    simp
  · change augS R V 1 * augE R M (ExteriorAlgebra.ι R m) = 0
    simp [augE]
  · change augS R V (SymmetricAlgebra.ι R V v) * augE R M 1 = 0
    simp [augS]
  · simp [ktIndecM]
  · simp [ktIndecM]
  · simp [ktIndecV]
  · simp [ktIndecV]
  · intro ha hb
    rw [ktIndecM_mul, ktIndecV_mul, ha, hb]
    simp

end Part4_Indecomposables

private lemma part1_koszul :
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R)
        (a b : ExteriorAlgebra R M) (m : M),
        koszulDiff φ (ExteriorAlgebra.ι R m) = algebraMap R (ExteriorAlgebra R M) (φ m) ∧
        koszulDiff φ (a * b) =
          koszulDiff φ a * b + parityAut R M a * koszulDiff φ b ∧
        koszulDiff φ (koszulDiff φ a) = 0) ∧
    (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (f : M →ₗ[R] N),
        ψ.comp f = φ →
        ∀ a : ExteriorAlgebra R M,
          koszulDiff ψ (extMap f a) = extMap f (koszulDiff φ a)) :=
  ⟨fun _ _ _ _ _ φ a b m => ⟨koszulDiff_ι φ m, koszulDiff_mul φ a b, koszulDiff_sq φ a⟩,
   fun _ _ _ _ _ _ _ _ φ ψ f h a => koszulDiff_extMap φ ψ f h a⟩

private lemma part2_koszulTate :
    (∀ (R M V : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
        (φ : M →ₗ[R] R) (δ : V →ₗ[R] M),
        φ.comp δ = 0 →
        (∀ m : M, ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) =
          algebraMap R (KTAlg R M V) (φ m)) ∧
        (∀ v : V, ktDiff φ δ (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
          (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v)) ∧
        (∀ a b : KTAlg R M V,
          ktDiff φ δ (a * b) = ktDiff φ δ a * b + ktParity R M V a * ktDiff φ δ b) ∧
        (∀ a : KTAlg R M V, ktDiff φ δ (ktDiff φ δ a) = 0)) ∧
    (∀ (R M N V W : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
        (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (δ : V →ₗ[R] M) (δ' : W →ₗ[R] N)
        (f : M →ₗ[R] N) (g : V →ₗ[R] W),
        ψ.comp f = φ → f.comp δ = δ'.comp g →
        ∀ a : KTAlg R M V,
          ktDiff ψ δ' (TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a) =
            TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (ktDiff φ δ a)) :=
  ⟨fun _ _ _ _ _ _ _ _ φ δ hφδ =>
    ⟨ktDiff_one_tmul_ι φ δ, ktDiff_ι_tmul_one φ δ, ktDiff_mul φ δ, ktDiff_sq φ δ hφδ⟩,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ ψ δ δ' f g hφ hδ a =>
    ktDiff_map φ ψ δ δ' f g hφ hδ a⟩

private lemma part3_cycleKilling :
    ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (φ : M →ₗ[R] R)
      (m : M), φ m = 0 →
      ∃ y : KTAlg R M (LinearMap.ker φ),
        ktDiff φ (LinearMap.ker φ).subtype y =
          (1 : SymmetricAlgebra R (LinearMap.ker φ)) ⊗ₜ[R] ExteriorAlgebra.ι R m := by
  intro R M _ _ _ φ m hm
  exact ⟨SymmetricAlgebra.ι R (LinearMap.ker φ) ⟨m, hm⟩ ⊗ₜ[R] (1 : ExteriorAlgebra R M),
    ktDiff_ι_tmul_one φ (LinearMap.ker φ).subtype ⟨m, hm⟩⟩

end OMA.P_mo_130337

theorem OMA.solution : type_of% @OMA.S_mo_130337.main :=
  ⟨OMA.P_mo_130337.part1_koszul,
   OMA.P_mo_130337.part2_koszulTate,
   OMA.P_mo_130337.part3_cycleKilling,
   OMA.P_mo_130337.part4_indec⟩
