import OMAStatements.S_mo_319429

/-!
# Proof of all-degrees Amitsur exactness and fppf/etale cohomology comparison

Source: https://mathoverflow.net/questions/319429
-/

namespace OMA.P_mo_319429

open OMA.S_mo_319429
open scoped TensorProduct

private theorem amitsurDiff_comp_self (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    ∀ n : ℕ, (amitsurDiff A B M (n + 1)).comp (amitsurDiff A B M n) = 0
  | 0 => by
    apply LinearMap.ext
    intro m
    change ((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m : B ⊗[A] M) -
      (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m : B ⊗[A] M) : B ⊗[A] amitsurObj A B M 1) = 0
    exact sub_self _
  | n + 1 => by
    have ih := amitsurDiff_comp_self A B M n
    apply TensorProduct.ext'
    intro b w
    have ihw : amitsurDiff A B M (n + 1) (amitsurDiff A B M n w) = 0 :=
      LinearMap.congr_fun ih w
    let bw : amitsurObj A B M (n + 1) := (b ⊗ₜ[A] w : B ⊗[A] amitsurObj A B M n)
    let p₁ : amitsurObj A B M (n + 2) := (1 : B) ⊗ₜ[A] bw
    let p₂ : amitsurObj A B M (n + 2) := b ⊗ₜ[A] amitsurDiff A B M n w
    change amitsurDiff A B M (n + 2) (p₁ - p₂) = 0
    rw [map_sub]
    change (((1 : B) ⊗ₜ[A] p₁ - (1 : B) ⊗ₜ[A] amitsurDiff A B M (n + 1) bw) -
        ((1 : B) ⊗ₜ[A] p₂ - b ⊗ₜ[A] amitsurDiff A B M (n + 1) (amitsurDiff A B M n w)) :
        B ⊗[A] amitsurObj A B M (n + 2)) = 0
    rw [ihw, TensorProduct.tmul_zero, sub_zero]
    change (((1 : B) ⊗ₜ[A] p₁ - (1 : B) ⊗ₜ[A] (p₁ - p₂)) - (1 : B) ⊗ₜ[A] p₂ :
        B ⊗[A] amitsurObj A B M (n + 2)) = 0
    rw [TensorProduct.tmul_sub, sub_sub_cancel, sub_self]

private noncomputable def amitsurH (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (n : ℕ) :
    (B ⊗[A] amitsurObj A B M (n + 1)) →ₗ[A] (B ⊗[A] amitsurObj A B M n) :=
  (LinearMap.rTensor (amitsurObj A B M n) (LinearMap.mul' A B)).comp
    (TensorProduct.assoc A B B (amitsurObj A B M n)).symm.toLinearMap

private theorem amitsurH_zero_lTensor (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    (amitsurH A B M 0).comp (LinearMap.lTensor B (amitsurDiff A B M 0)) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x m
  change (x * 1) ⊗ₜ[A] m = x ⊗ₜ[A] m
  rw [mul_one]

private theorem amitsurH_homotopy (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (n : ℕ) :
    (amitsurH A B M (n + 1)).comp (LinearMap.lTensor B (amitsurDiff A B M (n + 1))) +
      (LinearMap.lTensor B (amitsurDiff A B M n)).comp (amitsurH A B M n) = LinearMap.id := by
  apply TensorProduct.ext'
  intro x w
  suffices h :
      (((amitsurH A B M (n + 1)).comp (LinearMap.lTensor B (amitsurDiff A B M (n + 1))) +
        (LinearMap.lTensor B (amitsurDiff A B M n)).comp (amitsurH A B M n)).comp
          (TensorProduct.mk A B (amitsurObj A B M (n + 1)) x)) =
      TensorProduct.mk A B (amitsurObj A B M (n + 1)) x by
    exact LinearMap.congr_fun h w
  apply TensorProduct.ext'
  intro y v
  let yv : amitsurObj A B M (n + 1) := (y ⊗ₜ[A] v : B ⊗[A] amitsurObj A B M n)
  let q₁ : amitsurObj A B M (n + 2) := (1 : B) ⊗ₜ[A] yv
  let q₂ : amitsurObj A B M (n + 2) := y ⊗ₜ[A] amitsurDiff A B M n v
  change amitsurH A B M (n + 1) (x ⊗ₜ[A] (q₁ - q₂)) +
      ((x * y) ⊗ₜ[A] amitsurDiff A B M n v : B ⊗[A] amitsurObj A B M (n + 1)) =
    x ⊗ₜ[A] yv
  rw [TensorProduct.tmul_sub, map_sub]
  change ((x * 1) ⊗ₜ[A] yv - (x * y) ⊗ₜ[A] amitsurDiff A B M n v) +
      (x * y) ⊗ₜ[A] amitsurDiff A B M n v = x ⊗ₜ[A] yv
  rw [mul_one, sub_add_cancel]

private theorem amitsur_exact_all (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M] :
    Function.Injective (amitsurDiff A B M 0) ∧
    ∀ n : ℕ, Function.Exact (amitsurDiff A B M n) (amitsurDiff A B M (n + 1)) := by
  have hex0 : Function.Exact (0 : amitsurObj A B M 0 →ₗ[A] amitsurObj A B M 0)
      (amitsurDiff A B M 0) := by
    rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact A B]
    intro t
    constructor
    · intro ht
      have h0t : t = 0 := by
        have h := LinearMap.congr_fun (amitsurH_zero_lTensor A B M) t
        rw [LinearMap.comp_apply, LinearMap.id_apply, ht, map_zero] at h
        exact h.symm
      exact ⟨0, by simp [h0t]⟩
    · rintro ⟨s, rfl⟩
      simp
  have hinj : Function.Injective (amitsurDiff A B M 0) := by
    intro m₁ m₂ hm
    have hdiff : amitsurDiff A B M 0 (m₁ - m₂) = 0 := by
      rw [map_sub, hm, sub_self]
    rcases (hex0 (m₁ - m₂)).mp hdiff with ⟨x, hx⟩
    have hsub : m₁ - m₂ = 0 := by
      simpa using hx.symm
    exact sub_eq_zero.mp hsub
  have hex : ∀ n : ℕ, Function.Exact (amitsurDiff A B M n) (amitsurDiff A B M (n + 1)) := by
    intro n
    rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact A B]
    intro t
    constructor
    · intro ht
      refine ⟨amitsurH A B M n t, ?_⟩
      have h := LinearMap.congr_fun (amitsurH_homotopy A B M n) t
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.id_apply, ht, map_zero, zero_add] at h
      exact h
    · rintro ⟨s, rfl⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        amitsurDiff_comp_self A B M n, LinearMap.lTensor_zero, LinearMap.zero_apply]
  exact ⟨hinj, hex⟩

private theorem amitsur_cohomology_vanishing (A B M : Type 0) [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M] :
    Nonempty (LinearMap.ker (amitsurDiff A B M 1) ≃ₗ[A] M) ∧
    ∀ n : ℕ, LinearMap.ker (amitsurDiff A B M (n + 2)) =
      LinearMap.range (amitsurDiff A B M (n + 1)) := by
  rcases amitsur_exact_all A B M with ⟨hinj, hex⟩
  have hker1 : LinearMap.range (amitsurDiff A B M 0) = LinearMap.ker (amitsurDiff A B M 1) := by
    ext x
    exact (hex 0 x).symm
  refine ⟨⟨((LinearEquiv.ofInjective (amitsurDiff A B M 0) hinj).trans
      (LinearEquiv.ofEq _ _ hker1)).symm⟩, fun n => ?_⟩
  ext x
  exact hex (n + 1) x

private theorem amitsur_cohomology_iso (A B₁ B₂ M : Type 0) [CommRing A] [CommRing B₁]
    [CommRing B₂] [Algebra A B₁] [Algebra A B₂] [Module.FaithfullyFlat A B₁]
    [Module.FaithfullyFlat A B₂] [AddCommGroup M] [Module A M] :
    Nonempty (LinearMap.ker (amitsurDiff A B₁ M 1) ≃ₗ[A]
      LinearMap.ker (amitsurDiff A B₂ M 1)) ∧
    ∀ n : ℕ,
      Nonempty
        ((LinearMap.ker (amitsurDiff A B₁ M (n + 2)) ⧸
            (LinearMap.range (amitsurDiff A B₁ M (n + 1))).comap
              (LinearMap.ker (amitsurDiff A B₁ M (n + 2))).subtype) ≃ₗ[A]
         (LinearMap.ker (amitsurDiff A B₂ M (n + 2)) ⧸
            (LinearMap.range (amitsurDiff A B₂ M (n + 1))).comap
              (LinearMap.ker (amitsurDiff A B₂ M (n + 2))).subtype)) := by
  rcases amitsur_cohomology_vanishing A B₁ M with ⟨⟨e₁⟩, hv₁⟩
  rcases amitsur_cohomology_vanishing A B₂ M with ⟨⟨e₂⟩, hv₂⟩
  refine ⟨⟨e₁.trans e₂.symm⟩, fun n => ?_⟩
  have htop₁ :
      (LinearMap.range (amitsurDiff A B₁ M (n + 1))).comap
        (LinearMap.ker (amitsurDiff A B₁ M (n + 2))).subtype = ⊤ := by
    rw [← hv₁ n]
    ext x
    simp
  have htop₂ :
      (LinearMap.range (amitsurDiff A B₂ M (n + 1))).comap
        (LinearMap.ker (amitsurDiff A B₂ M (n + 2))).subtype = ⊤ := by
    rw [← hv₂ n]
    ext x
    simp
  have hsub₁ : Subsingleton
      (LinearMap.ker (amitsurDiff A B₁ M (n + 2)) ⧸
        (LinearMap.range (amitsurDiff A B₁ M (n + 1))).comap
          (LinearMap.ker (amitsurDiff A B₁ M (n + 2))).subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr htop₁
  have hsub₂ : Subsingleton
      (LinearMap.ker (amitsurDiff A B₂ M (n + 2)) ⧸
        (LinearMap.range (amitsurDiff A B₂ M (n + 1))).comap
          (LinearMap.ker (amitsurDiff A B₂ M (n + 2))).subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr htop₂
  exact ⟨{
    toFun := fun _ => 0
    invFun := fun _ => 0
    map_add' := fun _ _ => (add_zero 0).symm
    map_smul' := fun _ _ => (smul_zero _).symm
    left_inv := fun _ => hsub₁.elim _ _
    right_inv := fun _ => hsub₂.elim _ _
  }⟩

end OMA.P_mo_319429

theorem OMA.solution : type_of% @OMA.S_mo_319429.main :=
  ⟨OMA.P_mo_319429.amitsur_exact_all,
   OMA.P_mo_319429.amitsur_cohomology_vanishing,
   OMA.P_mo_319429.amitsur_cohomology_iso⟩
