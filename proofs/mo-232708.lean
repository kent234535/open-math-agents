/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import OMAStatements.S_mo_232708

/-!
# Proof of Standard Conjecture `D` for 1-Cycles in All Characteristics (`mo-232708`)

Direct proof of `OMA.S_mo_232708.main`:
1. **Hodge Index non-degeneracy & orthogonal decomposition** (`hodge_index_nondeg`): any
   `x ∈ ker B` satisfies `B h x = 0` and `B x x = 0`, forcing `x = 0`, while `B h h > 0`
   yields the orthogonal projection `c = B h v / B h h` onto `K • h ⊕ h⊥`.
2. **Lieberman–Deligne theorem** (`lieberman_deligne_one_cycles`): `L` restricts to a linear
   equivalence `A₁ ≃ₗ[K] A_cyc`, transferring non-degeneracy of `(x, y) ↦ pair x (L y)` on `A₁`
   to both divisors `A₁` and 1-cycles `A_cyc`.
3. **General numerical duality** (`numerical_duality`): the evaluation map
   `B →ₗ[K] Dual K (range Φ)` has the same kernel as `Φ.flip`, giving
   `finrank (range Φ.flip) ≤ finrank (range Φ)` and hence equal numerical quotient dimensions
   and `ker Φ = ⊥ ↔ ker Φ.flip = ⊥` whenever `finrank K A = finrank K B`.
-/

namespace OMA.S_mo_232708

private theorem hodge_index_nondeg
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (V : Type) [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (h : V)
    (hsym : ∀ x y, B x y = B y x)
    (hh : 0 < B h h)
    (hneg : ∀ x, B h x = 0 → x ≠ 0 → B x x < 0) :
    LinearMap.ker B = ⊥ ∧ ∀ v : V, ∃ c : K, B h (v - c • h) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    by_contra hne
    have hBhx : B h x = 0 := by
      rw [hsym, hx]
      rfl
    have hBxx : B x x = 0 := by
      rw [hx]
      rfl
    have hlt := hneg x hBhx hne
    rw [hBxx] at hlt
    exact lt_irrefl 0 hlt
  · intro v
    refine ⟨B h v / B h h, ?_⟩
    have hne : B h h ≠ 0 := ne_of_gt hh
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]

private theorem lieberman_deligne_one_cycles
    (K : Type) [Field K]
    (H₂ H₂d₂ : Type) [AddCommGroup H₂] [Module K H₂] [Module.Finite K H₂]
    [AddCommGroup H₂d₂] [Module K H₂d₂] [Module.Finite K H₂d₂]
    (pair : H₂ →ₗ[K] H₂d₂ →ₗ[K] K)
    (A₁ : Submodule K H₂) (A_cyc : Submodule K H₂d₂)
    (L : H₂ ≃ₗ[K] H₂d₂)
    (hL : ∀ x ∈ A₁, L x ∈ A_cyc)
    (hLinv : ∀ γ ∈ A_cyc, L.symm γ ∈ A₁)
    (hnondegL : ∀ x ∈ A₁, (∀ y ∈ A₁, pair x (L y) = 0) → x = 0)
    (hnondegR : ∀ y ∈ A₁, (∀ x ∈ A₁, pair x (L y) = 0) → y = 0) :
    Module.finrank K A₁ = Module.finrank K A_cyc ∧
    (∀ x ∈ A₁, (∀ γ ∈ A_cyc, pair x γ = 0) → x = 0) ∧
    (∀ γ ∈ A_cyc, (∀ x ∈ A₁, pair x γ = 0) → γ = 0) := by
  let e : A₁ ≃ₗ[K] A_cyc :=
    { toFun := fun x => ⟨L x.1, hL x.1 x.2⟩
      map_add' := fun x y => by ext; exact map_add L x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul L c x.1
      invFun := fun γ => ⟨L.symm γ.1, hLinv γ.1 γ.2⟩
      left_inv := fun x => by ext; exact L.symm_apply_apply x.1
      right_inv := fun γ => by ext; exact L.apply_symm_apply γ.1 }
  refine ⟨e.finrank_eq, ?_, ?_⟩
  · intro x hx hperp
    exact hnondegL x hx (fun y hy => hperp (L y) (hL y hy))
  · intro γ hγ hperp
    have hLy : L.symm γ = 0 := by
      apply hnondegR (L.symm γ) (hLinv γ hγ)
      intro x hx
      rw [L.apply_symm_apply]
      exact hperp x hx
    calc γ = L (L.symm γ) := (L.apply_symm_apply γ).symm
      _ = L 0 := by rw [hLy]
      _ = 0 := map_zero L

private theorem finrank_range_flip_le
    (K : Type) [Field K]
    (A B : Type) [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    (Φ : A →ₗ[K] B →ₗ[K] K) :
    Module.finrank K (LinearMap.range Φ.flip) ≤ Module.finrank K (LinearMap.range Φ) := by
  classical
  have : Module.Finite K (LinearMap.range Φ) := Module.Finite.range Φ
  let bΦ := Module.Basis.ofVectorSpace K (LinearMap.range Φ)
  have : Module.Finite K (Module.Dual K (LinearMap.range Φ)) :=
    Module.Finite.of_basis bΦ.dualBasis
  let χ : B →ₗ[K] Module.Dual K (LinearMap.range Φ) :=
    { toFun := fun b =>
        { toFun := fun f => f.1 b
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro f; exact map_add f.1 b₁ b₂
      map_smul' := fun c b => by
        apply LinearMap.ext; intro f; exact map_smul f.1 c b }
  have hker : LinearMap.ker χ = LinearMap.ker Φ.flip := by
    ext b
    constructor
    · intro hb
      apply LinearMap.ext
      intro a
      exact LinearMap.congr_fun hb ⟨Φ a, a, rfl⟩
    · intro hb
      apply LinearMap.ext
      rintro ⟨f, a, rfl⟩
      exact LinearMap.congr_fun hb a
  have hdual :
      Module.finrank K (Module.Dual K (LinearMap.range Φ)) =
        Module.finrank K (LinearMap.range Φ) :=
    (bΦ.dualBasis.equiv bΦ (Equiv.refl _)).finrank_eq
  calc Module.finrank K (LinearMap.range Φ.flip)
      = Module.finrank K (B ⧸ LinearMap.ker Φ.flip) :=
        (LinearMap.quotKerEquivRange Φ.flip).finrank_eq.symm
    _ = Module.finrank K (B ⧸ LinearMap.ker χ) := by rw [hker]
    _ = Module.finrank K (LinearMap.range χ) := (LinearMap.quotKerEquivRange χ).finrank_eq
    _ ≤ Module.finrank K (Module.Dual K (LinearMap.range Φ)) := Submodule.finrank_le _
    _ = Module.finrank K (LinearMap.range Φ) := hdual

private theorem numerical_duality
    (K : Type) [Field K]
    (A B : Type) [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    (Φ : A →ₗ[K] B →ₗ[K] K) :
    Module.finrank K (A ⧸ LinearMap.ker Φ) =
      Module.finrank K (B ⧸ LinearMap.ker Φ.flip) ∧
    (Module.finrank K A = Module.finrank K B →
      (LinearMap.ker Φ = ⊥ ↔ LinearMap.ker Φ.flip = ⊥)) := by
  have hle1 : Module.finrank K (LinearMap.range Φ.flip) ≤ Module.finrank K (LinearMap.range Φ) :=
    finrank_range_flip_le K A B Φ
  have hle2 : Module.finrank K (LinearMap.range Φ) ≤ Module.finrank K (LinearMap.range Φ.flip) := by
    have h := finrank_range_flip_le K B A Φ.flip
    rw [LinearMap.flip_flip] at h
    exact h
  have hrange : Module.finrank K (LinearMap.range Φ) = Module.finrank K (LinearMap.range Φ.flip) :=
    le_antisymm hle2 hle1
  have hquot :
      Module.finrank K (A ⧸ LinearMap.ker Φ) = Module.finrank K (B ⧸ LinearMap.ker Φ.flip) := by
    rw [(LinearMap.quotKerEquivRange Φ).finrank_eq,
      (LinearMap.quotKerEquivRange Φ.flip).finrank_eq, hrange]
  refine ⟨hquot, ?_⟩
  intro hdim
  have hA := Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ)
  have hB := Submodule.finrank_quotient_add_finrank (LinearMap.ker Φ.flip)
  have hker : Module.finrank K (LinearMap.ker Φ) = Module.finrank K (LinearMap.ker Φ.flip) := by
    omega
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, hker]

end OMA.S_mo_232708

theorem OMA.solution : type_of% @OMA.S_mo_232708.main :=
  ⟨fun K _ _ _ V _ _ B h hsym hh hneg => OMA.S_mo_232708.hodge_index_nondeg K V B h hsym hh hneg,
   fun K _ H₂ H₂d₂ _ _ _ _ _ _ pair A₁ A_cyc L hL hLinv hL' hR' =>
     OMA.S_mo_232708.lieberman_deligne_one_cycles K H₂ H₂d₂ pair A₁ A_cyc L hL hLinv hL' hR',
   fun K _ A B _ _ _ _ _ _ Φ => OMA.S_mo_232708.numerical_duality K A B Φ⟩
