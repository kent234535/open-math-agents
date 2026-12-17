import OMAStatements.S_mo_424855
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Proof of MathOverflow 424855

Proves `OMA.S_mo_424855.main`: for a Hecke newform of prime level `N` and a primitive character
of coprime square-free conductor `M`, the tame Weil–Deligne conductor of `L(s, sym² f ⊗ χ)` is
`N^2 * M^3` (and strictly not `N * M^3`) in the trivial-nebentypus (Steinberg) case, and equals
`N * M^3` in the nontrivial principal-series case `PS(1, ψ)` if and only if `ψ` is quadratic.
-/

open scoped TensorProduct
open OMA.S_mo_424855

namespace OMA.P_mo_424855

private noncomputable def e0 : Fin 2 → ℂ := ![1, 0]

private noncomputable def e1 : Fin 2 → ℂ := ![0, 1]

private lemma vec_decomp (v : Fin 2 → ℂ) : v = v 0 • e0 + v 1 • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

private noncomputable def tensorToMat :
    ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v i j => u i * v j
          map_add' := fun v w => by ext i j; simp [mul_add]
          map_smul' := fun c v => by ext i j; simp [mul_left_comm] }
      map_add' := fun u w => by ext v i j; simp [add_mul]
      map_smul' := fun c u => by ext v i j; simp [mul_assoc] }

private noncomputable def matToTensor :
    (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) where
  toFun A :=
    A 0 0 • (e0 ⊗ₜ[ℂ] e0) + A 0 1 • (e0 ⊗ₜ[ℂ] e1) +
    A 1 0 • (e1 ⊗ₜ[ℂ] e0) + A 1 1 • (e1 ⊗ₜ[ℂ] e1)
  map_add' A B := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c A := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

private lemma tensorToMat_tmul (u v : Fin 2 → ℂ) (i j : Fin 2) :
    tensorToMat (u ⊗ₜ[ℂ] v) i j = u i * v j := rfl

private noncomputable def tensorEquiv :
    ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  LinearEquiv.ofLinearMap tensorToMat matToTensor
    (LinearMap.ext fun A => by
      ext i j
      simp only [LinearMap.comp_apply, LinearMap.id_apply, matToTensor, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        tensorToMat_tmul]
      fin_cases i <;> fin_cases j <;> simp [e0, e1])
    (by
      apply TensorProduct.ext'
      intro u v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, matToTensor, LinearMap.coe_mk,
        AddHom.coe_mk, tensorToMat_tmul]
      conv_rhs => rw [vec_decomp u, vec_decomp v]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_smul, mul_comm]
      abel)

private lemma tensorEquiv_tmul (u v : Fin 2 → ℂ) (i j : Fin 2) :
    tensorEquiv (u ⊗ₜ[ℂ] v) i j = u i * v j := rfl

private lemma tensorEquiv_comm (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) (i j : Fin 2) :
    tensorEquiv (TensorProduct.comm ℂ (Fin 2 → ℂ) (Fin 2 → ℂ) t) i j = tensorEquiv t j i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [TensorProduct.comm_tmul, tensorEquiv_tmul, tensorEquiv_tmul]
    exact mul_comm _ _
  | add x y hx hy =>
    simp [hx, hy]

private lemma mem_sym2Space_iff (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    t ∈ sym2Space ↔ tensorEquiv t 0 1 = tensorEquiv t 1 0 := by
  rw [sym2Space, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h
    have h01 := congr_fun (congr_fun (congr_arg tensorEquiv h) 0) 1
    rw [LinearEquiv.coe_coe, tensorEquiv_comm] at h01
    exact h01.symm
  · intro h
    apply tensorEquiv.injective
    ext i j
    rw [LinearEquiv.coe_coe, tensorEquiv_comm]
    fin_cases i <;> fin_cases j
    · rfl
    · exact h.symm
    · exact h
    · rfl

private lemma finrank_sym2Space : Module.finrank ℂ sym2Space = 3 := by
  let e : sym2Space ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun t => ![tensorEquiv t.1 0 0, tensorEquiv t.1 0 1, tensorEquiv t.1 1 1]
      invFun := fun c =>
        ⟨tensorEquiv.symm (fun i j =>
          match i, j with
          | 0, 0 => c 0
          | 0, 1 => c 1
          | 1, 0 => c 1
          | 1, 1 => c 2),
         by
           rw [mem_sym2Space_iff, LinearEquiv.apply_symm_apply]⟩
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨t, ht⟩ => by
        ext1
        apply tensorEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        ext i j
        have h01 : tensorEquiv t 0 1 = tensorEquiv t 1 0 := (mem_sym2Space_iff t).mp ht
        fin_cases i <;> fin_cases j
        · rfl
        · rfl
        · exact h01
        · rfl
      right_inv := fun c => by
        ext i
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma tensorEquiv_steinberg_sym2 (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    tensorEquiv (sym2Monodromy steinbergMonodromy t) 0 0 =
      tensorEquiv t 1 0 + tensorEquiv t 0 1 ∧
    tensorEquiv (sym2Monodromy steinbergMonodromy t) 0 1 = tensorEquiv t 1 1 ∧
    tensorEquiv (sym2Monodromy steinbergMonodromy t) 1 0 = tensorEquiv t 1 1 ∧
    tensorEquiv (sym2Monodromy steinbergMonodromy t) 1 1 = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [sym2Monodromy, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, Pi.add_apply, steinbergMonodromy, LinearMap.coe_mk, AddHom.coe_mk,
      tensorEquiv_tmul]
    simp
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2,
      hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    refine ⟨by ring, trivial, trivial, by simp⟩

private lemma tensorEquiv_ps_sym2 {I : Type*} [Group I] (ψ : I →* ℂ) (g : I)
    (t : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :
    tensorEquiv (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) t) 0 0 =
      tensorEquiv t 0 0 ∧
    tensorEquiv (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) t) 0 1 =
      ψ g * tensorEquiv t 0 1 ∧
    tensorEquiv (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) t) 1 0 =
      ψ g * tensorEquiv t 1 0 ∧
    tensorEquiv (TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) t) 1 1 =
      ψ g ^ 2 * tensorEquiv t 1 1 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [TensorProduct.map_tmul, principalSeriesInertia, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, tensorEquiv_tmul]
    refine ⟨by simp, by simp [mul_left_comm], by simp [mul_assoc], by simp [sq]; ring⟩
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2,
      hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    refine ⟨trivial, by ring, by ring, by ring⟩

private lemma localConductor2_steinberg (I : Type*) [Group I] :
    localConductor2 (trivialInertia I) steinbergMonodromy = 1 := by
  unfold localConductor2
  rw [Module.finrank_fin_fun]
  let S : Submodule ℂ (Fin 2 → ℂ) :=
    LinearMap.ker steinbergMonodromy ⊓ ⨅ g : I, LinearMap.ker (trivialInertia I g - LinearMap.id)
  have hS : ∀ v : Fin 2 → ℂ, v ∈ S ↔ v 1 = 0 := by
    intro v
    simp only [S, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_iInf,
      trivialInertia, MonoidHom.one_apply, LinearMap.sub_apply, LinearMap.id_apply,
      steinbergMonodromy, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨h, _⟩
      have h0 := congr_fun h 0
      simpa using h0
    · intro h
      refine ⟨?_, fun _ => sub_self _⟩
      ext i
      fin_cases i <;> simp [h]
  let e : ↥S ≃ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 0
      invFun := fun c => ⟨![c, 0], (hS _).mpr rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨v, hv⟩ => by
        ext i
        have h1 : v 1 = 0 := (hS v).mp hv
        fin_cases i <;> simp [h1]
      right_inv := fun _ => rfl }
  have hdim : Module.finrank ℂ ↥S = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  change 2 - Module.finrank ℂ ↥S = 1
  rw [hdim]

private lemma localConductor2_ps {I : Type*} [Group I] (ψ : I →* ℂ) (hψ : ∃ g, ψ g ≠ 1) :
    localConductor2 (principalSeriesInertia ψ) 0 = 1 := by
  unfold localConductor2
  rw [Module.finrank_fin_fun]
  let S : Submodule ℂ (Fin 2 → ℂ) :=
    LinearMap.ker (0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) ⊓
      ⨅ g : I, LinearMap.ker (principalSeriesInertia ψ g - LinearMap.id)
  have hS : ∀ v : Fin 2 → ℂ, v ∈ S ↔ v 1 = 0 := by
    intro v
    simp only [S, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.zero_apply, true_and,
      Submodule.mem_iInf, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    constructor
    · intro h
      rcases hψ with ⟨g, hg⟩
      have h1 := congr_fun (h g) 1
      simp only [principalSeriesInertia, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hmul : (ψ g - 1) * v 1 = 0 := by
        rw [sub_mul, one_mul, h1, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg)
    · intro hv1 g
      ext i
      fin_cases i
      · simp [principalSeriesInertia]
      · simp [principalSeriesInertia, hv1]
  let e : ↥S ≃ₗ[ℂ] ℂ :=
    { toFun := fun v => v.1 0
      invFun := fun c => ⟨![c, 0], (hS _).mpr rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨v, hv⟩ => by
        ext i
        have h1 : v 1 = 0 := (hS v).mp hv
        fin_cases i <;> simp [h1]
      right_inv := fun _ => rfl }
  have hdim : Module.finrank ℂ ↥S = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  change 2 - Module.finrank ℂ ↥S = 1
  rw [hdim]

private lemma sym2Conductor_steinberg {I : Type*} [Group I]
    (χ : I →* ℂ) (hχ : ∀ g, χ g = 1) :
    sym2Conductor (trivialInertia I) steinbergMonodromy χ = 2 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  let S : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
    sym2Space ⊓ LinearMap.ker (sym2Monodromy steinbergMonodromy) ⊓
      ⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (trivialInertia I g) (trivialInertia I g) -
        LinearMap.id)
  have hS : ∀ t, t ∈ S ↔
      tensorEquiv t 0 1 = 0 ∧ tensorEquiv t 1 0 = 0 ∧ tensorEquiv t 1 1 = 0 := by
    intro t
    have htriv : ∀ g : I,
        χ g • TensorProduct.map (trivialInertia I g) (trivialInertia I g) = LinearMap.id := by
      intro g
      rw [hχ g, one_smul, trivialInertia, MonoidHom.one_apply]
      exact TensorProduct.map_id
    simp only [S, Submodule.mem_inf, mem_sym2Space_iff, LinearMap.mem_ker, Submodule.mem_iInf,
      htriv]
    constructor
    · rintro ⟨⟨h01, hker⟩, _⟩
      have hst := tensorEquiv_steinberg_sym2 t
      have h00 : tensorEquiv (sym2Monodromy steinbergMonodromy t) 0 0 = 0 := by
        rw [hker]; simp
      have h01' : tensorEquiv (sym2Monodromy steinbergMonodromy t) 0 1 = 0 := by
        rw [hker]; simp
      rw [hst.1, ← h01] at h00
      rw [hst.2.1] at h01'
      have ht01 : tensorEquiv t 0 1 = 0 := by
        have h2 : (2 : ℂ) * tensorEquiv t 0 1 = 0 := by
          rw [two_mul]
          exact h00
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact ⟨ht01, h01.symm.trans ht01, h01'⟩
    · rintro ⟨h01, h10, h11⟩
      refine ⟨⟨h01.trans h10.symm, ?_⟩, fun _ => by simp⟩
      apply tensorEquiv.injective
      ext i j
      have hst := tensorEquiv_steinberg_sym2 t
      fin_cases i <;> fin_cases j
      · simp [hst.1, h01, h10]
      · simp [hst.2.1, h11]
      · simp [hst.2.2.1, h11]
      · simp [hst.2.2.2]
  let e : ↥S ≃ₗ[ℂ] ℂ :=
    { toFun := fun t => tensorEquiv t.1 0 0
      invFun := fun c =>
        ⟨tensorEquiv.symm (fun i j =>
          match i, j with
          | 0, 0 => c
          | _, _ => 0),
         by
           rw [hS]
           simp [LinearEquiv.apply_symm_apply]⟩
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      left_inv := fun ⟨t, ht⟩ => by
        ext1
        apply tensorEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        rcases (hS t).mp ht with ⟨h01, h10, h11⟩
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact h01.symm
        · exact h10.symm
        · exact h11.symm
      right_inv := fun c => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        rfl }
  have hdim : Module.finrank ℂ ↥S = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  change 3 - Module.finrank ℂ ↥S = 2
  rw [hdim]

private lemma sym2Conductor_ramified_twist {I : Type*} [Group I]
    (χ : I →* ℂ) (hχ : ∃ g, χ g ≠ 1) :
    sym2Conductor (trivialInertia I) 0 χ = 3 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  let S : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
    sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
      ⨅ g : I, LinearMap.ker (χ g • TensorProduct.map (trivialInertia I g) (trivialInertia I g) -
        LinearMap.id)
  have hzero : ∀ t : ↥S, t = 0 := by
    rintro ⟨t, ht⟩
    ext1
    rcases hχ with ⟨g, hg⟩
    simp only [S, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at ht
    have hg_mem := ht.2 g
    rw [LinearMap.sub_apply, LinearMap.smul_apply, trivialInertia, MonoidHom.one_apply] at hg_mem
    change χ g • TensorProduct.map LinearMap.id LinearMap.id t - LinearMap.id t = 0 at hg_mem
    rw [TensorProduct.map_id, LinearMap.id_apply] at hg_mem
    have hsmul : (χ g - 1) • t = 0 := by
      calc
        (χ g - 1) • t = χ g • t - (1 : ℂ) • t := sub_smul (χ g) 1 t
        _ = χ g • t - t := by rw [one_smul]
        _ = 0 := hg_mem
    exact (smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hg)
  let e : ↥S ≃ₗ[ℂ] (Fin 0 → ℂ) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      map_add' := fun _ _ => by ext i; exact Fin.elim0 i
      map_smul' := fun _ _ => by ext i; exact Fin.elim0 i
      left_inv := fun t => (hzero t).symm
      right_inv := fun _ => by ext i; exact Fin.elim0 i }
  have hdim : Module.finrank ℂ ↥S = 0 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  change 3 - Module.finrank ℂ ↥S = 3
  rw [hdim]

private lemma sym2Conductor_ps_quad {I : Type*} [Group I]
    (ψ χ : I →* ℂ) (hχ : ∀ g, χ g = 1) (hψ : ∃ g, ψ g ≠ 1) (hψ2 : ∀ g, ψ g ^ 2 = 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ = 1 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  let S : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
    sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
      ⨅ g : I, LinearMap.ker
        (χ g • TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) -
          LinearMap.id)
  have hN0 : sym2Monodromy 0 = 0 := by
    simp [sym2Monodromy]
  have hS : ∀ t, t ∈ S ↔ tensorEquiv t 0 1 = 0 ∧ tensorEquiv t 1 0 = 0 := by
    intro t
    simp only [S, hN0, LinearMap.ker_zero, inf_top_eq, Submodule.mem_inf, mem_sym2Space_iff,
      Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨h01, hinv⟩
      rcases hψ with ⟨g, hg⟩
      have htg := congr_fun (congr_fun (congr_arg tensorEquiv (hinv g)) 0) 1
      rw [hχ g, one_smul, (tensorEquiv_ps_sym2 ψ g t).2.1] at htg
      have hmul : (ψ g - 1) * tensorEquiv t 0 1 = 0 := by
        rw [sub_mul, one_mul, htg, sub_self]
      have ht01 : tensorEquiv t 0 1 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg)
      exact ⟨ht01, h01.symm.trans ht01⟩
    · rintro ⟨h01, h10⟩
      refine ⟨h01.trans h10.symm, fun g => ?_⟩
      rw [hχ g, one_smul]
      apply tensorEquiv.injective
      ext i j
      have hps := tensorEquiv_ps_sym2 ψ g t
      fin_cases i <;> fin_cases j
      · exact hps.1
      · simp [hps.2.1, h01]
      · simp [hps.2.2.1, h10]
      · simp [hps.2.2.2, hψ2 g]
  let e : ↥S ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun t => ![tensorEquiv t.1 0 0, tensorEquiv t.1 1 1]
      invFun := fun c =>
        ⟨tensorEquiv.symm (fun i j =>
          match i, j with
          | 0, 0 => c 0
          | 1, 1 => c 1
          | _, _ => 0),
         by
           rw [hS]
           simp [LinearEquiv.apply_symm_apply]⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨t, ht⟩ => by
        ext1
        apply tensorEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        rcases (hS t).mp ht with ⟨h01, h10⟩
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact h01.symm
        · exact h10.symm
        · rfl
      right_inv := fun c => by
        ext i
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        fin_cases i <;> rfl }
  have hdim : Module.finrank ℂ ↥S = 2 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  change 3 - Module.finrank ℂ ↥S = 1
  rw [hdim]

private lemma sym2Conductor_ps_nonquad {I : Type*} [Group I]
    (ψ χ : I →* ℂ) (hχ : ∀ g, χ g = 1) (hψ : ∃ g, ψ g ≠ 1) (hψ2 : ∃ g, ψ g ^ 2 ≠ 1) :
    sym2Conductor (principalSeriesInertia ψ) 0 χ = 2 := by
  unfold sym2Conductor
  rw [finrank_sym2Space]
  let S : Submodule ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) :=
    sym2Space ⊓ LinearMap.ker (sym2Monodromy 0) ⊓
      ⨅ g : I, LinearMap.ker
        (χ g • TensorProduct.map (principalSeriesInertia ψ g) (principalSeriesInertia ψ g) -
          LinearMap.id)
  have hN0 : sym2Monodromy 0 = 0 := by
    simp [sym2Monodromy]
  have hS : ∀ t, t ∈ S ↔
      tensorEquiv t 0 1 = 0 ∧ tensorEquiv t 1 0 = 0 ∧ tensorEquiv t 1 1 = 0 := by
    intro t
    simp only [S, hN0, LinearMap.ker_zero, inf_top_eq, Submodule.mem_inf, mem_sym2Space_iff,
      Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨h01, hinv⟩
      rcases hψ with ⟨g1, hg1⟩
      have htg1 := congr_fun (congr_fun (congr_arg tensorEquiv (hinv g1)) 0) 1
      rw [hχ g1, one_smul, (tensorEquiv_ps_sym2 ψ g1 t).2.1] at htg1
      have hmul1 : (ψ g1 - 1) * tensorEquiv t 0 1 = 0 := by
        rw [sub_mul, one_mul, htg1, sub_self]
      have ht01 : tensorEquiv t 0 1 = 0 :=
        (mul_eq_zero.mp hmul1).resolve_left (sub_ne_zero.mpr hg1)
      rcases hψ2 with ⟨g2, hg2⟩
      have htg2 := congr_fun (congr_fun (congr_arg tensorEquiv (hinv g2)) 1) 1
      rw [hχ g2, one_smul, (tensorEquiv_ps_sym2 ψ g2 t).2.2.2] at htg2
      have hmul2 : (ψ g2 ^ 2 - 1) * tensorEquiv t 1 1 = 0 := by
        rw [sub_mul, one_mul, htg2, sub_self]
      have ht11 : tensorEquiv t 1 1 = 0 :=
        (mul_eq_zero.mp hmul2).resolve_left (sub_ne_zero.mpr hg2)
      exact ⟨ht01, h01.symm.trans ht01, ht11⟩
    · rintro ⟨h01, h10, h11⟩
      refine ⟨h01.trans h10.symm, fun g => ?_⟩
      rw [hχ g, one_smul]
      apply tensorEquiv.injective
      ext i j
      have hps := tensorEquiv_ps_sym2 ψ g t
      fin_cases i <;> fin_cases j
      · exact hps.1
      · simp [hps.2.1, h01]
      · simp [hps.2.2.1, h10]
      · simp [hps.2.2.2, h11]
  let e : ↥S ≃ₗ[ℂ] ℂ :=
    { toFun := fun t => tensorEquiv t.1 0 0
      invFun := fun c =>
        ⟨tensorEquiv.symm (fun i j =>
          match i, j with
          | 0, 0 => c
          | _, _ => 0),
         by
           rw [hS]
           simp [LinearEquiv.apply_symm_apply]⟩
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      left_inv := fun ⟨t, ht⟩ => by
        ext1
        apply tensorEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        rcases (hS t).mp ht with ⟨h01, h10, h11⟩
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact h01.symm
        · exact h10.symm
        · exact h11.symm
      right_inv := fun c => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        rfl }
  have hdim : Module.finrank ℂ ↥S = 1 := by
    rw [e.finrank_eq, Module.finrank_self]
  change 3 - Module.finrank ℂ ↥S = 2
  rw [hdim]

private lemma globalConductor_eq (N M a_N a_M : ℕ)
    (hN : Nat.Prime N) (hM : Squarefree M) (hNM : Nat.Coprime N M) :
    globalConductor N M a_N a_M = N ^ a_N * M ^ a_M := by
  unfold globalConductor
  have hN0 : N ≠ 0 := hN.ne_zero
  have hM0 : M ≠ 0 := hM.ne_zero
  have hpf : (N * M).primeFactors = insert N M.primeFactors := by
    rw [Nat.primeFactors_mul hN0 hM0, hN.primeFactors, Finset.singleton_union]
  have hN_not_mem : N ∉ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨_, hdiv, _⟩
    exact (hN.coprime_iff_not_dvd.mp hNM) hdiv
  rw [hpf, Finset.prod_insert hN_not_mem, if_pos rfl]
  have hprod : ∏ p ∈ M.primeFactors, p ^ (if p = N then a_N else a_M) =
      ∏ p ∈ M.primeFactors, p ^ a_M := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpN : p ≠ N := fun h => hN_not_mem (h ▸ hp)
    rw [if_neg hpN]
  rw [hprod, Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hM]

private lemma sq_mul_ne_mul (N M : ℕ) (hN : Nat.Prime N) (hM : Squarefree M) :
    N ^ 2 * M ^ 3 ≠ N * M ^ 3 := by
  intro h
  have hM3 : 0 < M ^ 3 := Nat.pow_pos (Nat.pos_of_ne_zero hM.ne_zero)
  have hN0 : 0 < N := hN.pos
  have h1 : N * (N * M ^ 3) = 1 * (N * M ^ 3) := by
    calc
      N * (N * M ^ 3) = N ^ 2 * M ^ 3 := by ring
      _ = N * M ^ 3 := h
      _ = 1 * (N * M ^ 3) := (one_mul _).symm
  exact hN.ne_one (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hN0 hM3) h1)

end OMA.P_mo_424855

open OMA.P_mo_424855 in
theorem OMA.solution : type_of% @OMA.S_mo_424855.main := by
  intro N M hN hM hNM I_N I_M _ _ χ_N hχN χ_M hχM ψ hψ
  have h1 : localConductor2 (trivialInertia I_N) steinbergMonodromy = 1 :=
    localConductor2_steinberg I_N
  have h2 : sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N = 2 :=
    sym2Conductor_steinberg χ_N hχN
  have h2' : sym2Conductor (trivialInertia I_N) steinbergMonodromy (1 : I_N →* ℂ) = 2 :=
    sym2Conductor_steinberg 1 (fun _ => rfl)
  have h3 : sym2Conductor (trivialInertia I_M) 0 χ_M = 3 :=
    sym2Conductor_ramified_twist χ_M hχM
  have h4 : globalConductor N 1
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy (1 : I_N →* ℂ))
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 := by
    rw [h2', h3, globalConductor_eq N 1 2 3 hN squarefree_one (Nat.coprime_one_right N),
      one_pow, mul_one]
  have h5 : globalConductor N M
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 * M ^ 3 := by
    rw [h2, h3, globalConductor_eq N M 2 3 hN hM hNM]
  have h6 : globalConductor N M
      (sym2Conductor (trivialInertia I_N) steinbergMonodromy χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) ≠ N * M ^ 3 := by
    rw [h5]
    exact sq_mul_ne_mul N M hN hM
  have h7 : localConductor2 (principalSeriesInertia ψ) 0 = 1 :=
    localConductor2_ps ψ hψ
  have h8 : globalConductor N M
      (sym2Conductor (principalSeriesInertia ψ) 0 χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N * M ^ 3 ↔ ∀ g, ψ g ^ 2 = 1 := by
    constructor
    · intro hEq
      by_contra hnot
      push Not at hnot
      have hps := sym2Conductor_ps_nonquad ψ χ_N hχN hψ hnot
      rw [hps, h3, globalConductor_eq N M 2 3 hN hM hNM] at hEq
      exact sq_mul_ne_mul N M hN hM hEq
    · intro hquad
      have hps := sym2Conductor_ps_quad ψ χ_N hχN hψ hquad
      rw [hps, h3, globalConductor_eq N M 1 3 hN hM hNM, pow_one]
  have h9 : globalConductor N M
      (sym2Conductor (principalSeriesInertia ψ) 0 χ_N)
      (sym2Conductor (trivialInertia I_M) 0 χ_M) = N ^ 2 * M ^ 3 ↔ ∃ g, ψ g ^ 2 ≠ 1 := by
    constructor
    · intro hEq
      by_contra hnot
      push Not at hnot
      have hps := sym2Conductor_ps_quad ψ χ_N hχN hψ hnot
      rw [hps, h3, globalConductor_eq N M 1 3 hN hM hNM, pow_one] at hEq
      exact sq_mul_ne_mul N M hN hM hEq.symm
    · intro hnonquad
      have hps := sym2Conductor_ps_nonquad ψ χ_N hχN hψ hnonquad
      rw [hps, h3, globalConductor_eq N M 2 3 hN hM hNM]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
