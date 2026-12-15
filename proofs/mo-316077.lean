import OMAStatements.S_mo_316077

namespace OMA.P_mo_316077

open OMA.S_mo_316077

section HermitianHelpers

private lemma herm_add_right {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (u v w : V) :
    H u (v + w) = H u v + H u w := by
  rw [hH.2.2 (v + w) u, hH.1 v w u, map_add, ← hH.2.2 v u, ← hH.2.2 w u]

private lemma herm_smul_right {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (c : ℂ) (u v : V) :
    H u (c • v) = starRingEnd ℂ c * H u v := by
  rw [hH.2.2 (c • v) u, hH.2.1 c v u, map_mul, ← hH.2.2 v u]

private lemma herm_zero_left {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (v : V) : H 0 v = 0 := by
  have h := hH.2.1 0 0 v
  rw [zero_smul, zero_mul] at h
  exact h

private lemma herm_zero_right {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (u : V) : H u 0 = 0 := by
  rw [hH.2.2 0 u, herm_zero_left hH u, map_zero]

private lemma herm_zsmul_left {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (n : ℤ) (u v : V) : H (n • u) v = (n : ℂ) * H u v := by
  rw [← Int.cast_smul_eq_zsmul ℂ n u, hH.2.1]

private lemma herm_zsmul_right {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (n : ℤ) (u v : V) : H u (n • v) = (n : ℂ) * H u v := by
  rw [← Int.cast_smul_eq_zsmul ℂ n v, herm_smul_right hH, map_intCast]

private lemma herm_rsmul_right {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (t : ℝ) (u v : V) : H u (t • v) = (t : ℂ) * H u v := by
  have hsm : t • v = (t : ℂ) • v := by
    rw [← smul_one_smul ℂ t v, Complex.real_smul, mul_one]
  rw [hsm, herm_smul_right hH, Complex.conj_ofReal]

private lemma herm_sum_left {V ι : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (s : Finset ι) (f : ι → V) (w : V) :
    H (∑ i ∈ s, f i) w = ∑ i ∈ s, H (f i) w := by
  classical
  induction s using Finset.induction with
  | empty => simp [herm_zero_left hH]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hH.1, ih]

private lemma herm_sum_right {V ι : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (u : V) (s : Finset ι) (f : ι → V) :
    H u (∑ i ∈ s, f i) = ∑ i ∈ s, H u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [herm_zero_right hH]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, herm_add_right hH, ih]

private lemma herm_symm_im {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (u v : V) : (H v u).im = -(H u v).im := by
  rw [hH.2.2 u v]
  exact Complex.conj_im (H u v)

private lemma herm_self_im {V : Type} [AddCommGroup V] [Module ℂ V] {H : V → V → ℂ}
    (hH : IsHermitianForm H) (u : V) : (H u u).im = 0 := by
  have h := herm_symm_im hH u u
  linarith

end HermitianHelpers

section Part1

private lemma part1 (V : Type) [AddCommGroup V] [Module ℂ V] (Λ : AddSubgroup V) :
    (IsRiemannForm Λ (fun _ _ => 0) ∧ IsSemicharacter Λ (fun _ _ => 0) (fun _ => 1)) ∧
    (∀ (H₁ H₂ : V → V → ℂ) (α₁ α₂ : Λ → ℂ),
      IsRiemannForm Λ H₁ → IsSemicharacter Λ H₁ α₁ →
      IsRiemannForm Λ H₂ → IsSemicharacter Λ H₂ α₂ →
      IsRiemannForm Λ (fun u v => H₁ u v + H₂ u v) ∧
      IsSemicharacter Λ (fun u v => H₁ u v + H₂ u v) (fun x => α₁ x * α₂ x) ∧
      IsRiemannForm Λ (fun u v => -H₁ u v) ∧
      IsSemicharacter Λ (fun u v => -H₁ u v) (fun x => (α₁ x)⁻¹)) ∧
    (∀ (H : V → V → ℂ) (α : Λ → ℂ),
      IsRiemannForm Λ H → IsSemicharacter Λ H α →
      (∀ (x : Λ) (v : V), canonicalFactor H α x v ≠ 0) ∧
      (∀ (x y : Λ) (v : V),
        canonicalFactor H α (x + y) v =
          canonicalFactor H α x (v + y.1) * canonicalFactor H α y v)) ∧
    (∀ (H₁ H₂ : V → V → ℂ) (α₁ α₂ : Λ → ℂ) (x : Λ) (v : V),
      canonicalFactor (fun u w => H₁ u w + H₂ u w) (fun z => α₁ z * α₂ z) x v =
        canonicalFactor H₁ α₁ x v * canonicalFactor H₂ α₂ x v) ∧
    (∀ [Module ℝ V] [IsScalarTower ℝ ℂ V] (m : ℕ) (b : Fin m → V), IsFullLattice m b Λ →
      ∀ (H₁ H₂ : V → V → ℂ) (α₁ α₂ : Λ → ℂ) (L : V →ₗ[ℂ] ℂ),
        IsRiemannForm Λ H₁ → IsSemicharacter Λ H₁ α₁ →
        IsRiemannForm Λ H₂ → IsSemicharacter Λ H₂ α₂ →
        (∀ (x : Λ) (v : V),
          canonicalFactor H₁ α₁ x v = canonicalFactor H₂ α₂ x v * Complex.exp (L x.1)) →
        H₁ = H₂ ∧ α₁ = α₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun _ _ _ => (add_zero 0).symm, fun _ _ _ => (mul_zero _).symm,
        fun _ _ => (map_zero (starRingEnd ℂ)).symm⟩, fun _ _ _ _ => ⟨0, by simp⟩⟩,
      ⟨fun _ => norm_one, fun _ _ => by simp⟩⟩
  · intro H₁ H₂ α₁ α₂ hR₁ hS₁ hR₂ hS₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⟨fun u v w => by dsimp only; rw [hR₁.1.1, hR₂.1.1]; ring,
          fun c u v => by dsimp only; rw [hR₁.1.2.1, hR₂.1.2.1]; ring,
          fun u v => by dsimp only; rw [hR₁.1.2.2, hR₂.1.2.2, map_add]⟩, ?_⟩
      intro x hx y hy
      rcases hR₁.2 x hx y hy with ⟨n₁, hn₁⟩
      rcases hR₂.2 x hx y hy with ⟨n₂, hn₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      simp [Complex.add_im, hn₁, hn₂]
    · refine ⟨fun x => by dsimp only; rw [norm_mul, hS₁.1 x, hS₂.1 x, mul_one], fun x y => ?_⟩
      dsimp only
      rw [hS₁.2 x y, hS₂.2 x y]
      have hcast : ((H₁ x.1 y.1 + H₂ x.1 y.1).im : ℂ) =
          ((H₁ x.1 y.1).im : ℂ) + ((H₂ x.1 y.1).im : ℂ) := by
        rw [Complex.add_im, Complex.ofReal_add]
      rw [hcast, mul_add, Complex.exp_add]
      ring
    · refine ⟨⟨fun u v w => by dsimp only; rw [hR₁.1.1]; ring,
          fun c u v => by dsimp only; rw [hR₁.1.2.1]; ring,
          fun u v => by dsimp only; rw [hR₁.1.2.2, map_neg]⟩, ?_⟩
      intro x hx y hy
      rcases hR₁.2 x hx y hy with ⟨n₁, hn₁⟩
      refine ⟨-n₁, ?_⟩
      simp [Complex.neg_im, hn₁]
    · refine ⟨fun x => by dsimp only; rw [norm_inv, hS₁.1 x, inv_one], fun x y => ?_⟩
      dsimp only
      rw [hS₁.2 x y, mul_inv, mul_inv, ← Complex.exp_neg]
      have hcast : ((-H₁ x.1 y.1).im : ℂ) = -((H₁ x.1 y.1).im : ℂ) := by
        rw [Complex.neg_im, Complex.ofReal_neg]
      rw [hcast, mul_neg]
  · intro H α hR hS
    refine ⟨?_, ?_⟩
    · intro x v
      have hα : α x ≠ 0 := by
        intro h0
        have := hS.1 x
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      exact mul_ne_zero hα (Complex.exp_ne_zero _)
    · intro x y v
      rcases hR.2 x.1 x.2 y.1 y.2 with ⟨n, hn⟩
      unfold canonicalFactor
      rw [hS.2 x y]
      change α x * α y * Complex.exp ((Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * H v (x.1 + y.1) +
            ((Real.pi : ℂ) / 2) * H (x.1 + y.1) (x.1 + y.1)) =
        α x * Complex.exp ((Real.pi : ℂ) * H (v + y.1) x.1 + ((Real.pi : ℂ) / 2) * H x.1 x.1) *
          (α y * Complex.exp ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1))
      have hxy : H x.1 y.1 - H y.1 x.1 = 2 * ((H x.1 y.1).im : ℂ) * Complex.I := by
        rw [hR.1.2.2 x.1 y.1]
        rw [Complex.sub_conj (H x.1 y.1), Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hexp :
          (Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ) +
            ((Real.pi : ℂ) * H v (x.1 + y.1) +
              ((Real.pi : ℂ) / 2) * H (x.1 + y.1) (x.1 + y.1)) =
          ((Real.pi : ℂ) * H (v + y.1) x.1 + ((Real.pi : ℂ) / 2) * H x.1 x.1) +
            ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1) +
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [herm_add_right hR.1, hR.1.1 x.1 y.1, herm_add_right hR.1, herm_add_right hR.1,
          hR.1.1 v y.1 x.1]
        have hdiff : ((Real.pi : ℂ) / 2) * (H x.1 y.1 - H y.1 x.1) =
            (Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ) := by
          rw [hxy]; ring
        have hnC : ((H x.1 y.1).im : ℂ) = (n : ℂ) := by
          rw [hn, Complex.ofReal_intCast]
        calc
          (Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ) +
              ((Real.pi : ℂ) * (H v x.1 + H v y.1) +
                ((Real.pi : ℂ) / 2) * (H x.1 x.1 + H x.1 y.1 + (H y.1 x.1 + H y.1 y.1))) =
            ((Real.pi : ℂ) * (H v x.1 + H y.1 x.1) + ((Real.pi : ℂ) / 2) * H x.1 x.1) +
              ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1) +
              ((Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ) +
                ((Real.pi : ℂ) / 2) * (H x.1 y.1 - H y.1 x.1)) := by ring
          _ = ((Real.pi : ℂ) * (H v x.1 + H y.1 x.1) + ((Real.pi : ℂ) / 2) * H x.1 x.1) +
              ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1) +
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            rw [hdiff, hnC]; ring
      calc
        α x * α y * Complex.exp ((Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ)) *
            Complex.exp ((Real.pi : ℂ) * H v (x.1 + y.1) +
              ((Real.pi : ℂ) / 2) * H (x.1 + y.1) (x.1 + y.1)) =
          α x * α y * Complex.exp ((Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ) +
            ((Real.pi : ℂ) * H v (x.1 + y.1) +
              ((Real.pi : ℂ) / 2) * H (x.1 + y.1) (x.1 + y.1))) := by
          rw [mul_assoc, ← Complex.exp_add]
        _ = α x * α y * Complex.exp (
            ((Real.pi : ℂ) * H (v + y.1) x.1 + ((Real.pi : ℂ) / 2) * H x.1 x.1) +
            ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1) +
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by rw [hexp]
        _ = α x * α y * (Complex.exp ((Real.pi : ℂ) * H (v + y.1) x.1 +
              ((Real.pi : ℂ) / 2) * H x.1 x.1) *
            Complex.exp ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1) *
            Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
          rw [Complex.exp_add, Complex.exp_add]
        _ = α x * Complex.exp ((Real.pi : ℂ) * H (v + y.1) x.1 + ((Real.pi : ℂ) / 2) * H x.1 x.1) *
            (α y * Complex.exp ((Real.pi : ℂ) * H v y.1 + ((Real.pi : ℂ) / 2) * H y.1 y.1)) := by
          rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]; ring
  · intro H₁ H₂ α₁ α₂ x v
    unfold canonicalFactor
    have hexp :
        (Real.pi : ℂ) * (H₁ v x.1 + H₂ v x.1) +
          ((Real.pi : ℂ) / 2) * (H₁ x.1 x.1 + H₂ x.1 x.1) =
        ((Real.pi : ℂ) * H₁ v x.1 + ((Real.pi : ℂ) / 2) * H₁ x.1 x.1) +
          ((Real.pi : ℂ) * H₂ v x.1 + ((Real.pi : ℂ) / 2) * H₂ x.1 x.1) := by ring
    rw [hexp, Complex.exp_add]
    ring
  · intro _ _ m b hLat H₁ H₂ α₁ α₂ L hR₁ hS₁ hR₂ hS₂ hEq
    have hH_lat : ∀ (x : Λ) (v : V), H₁ v x.1 = H₂ v x.1 := by
      intro x v
      have hfactor : ∀ (H : V → V → ℂ) (α : Λ → ℂ) (hH : IsHermitianForm H) (w : V),
          canonicalFactor H α x w =
            canonicalFactor H α x 0 * Complex.exp ((Real.pi : ℂ) * H w x.1) := by
        intro H α hH w
        unfold canonicalFactor
        rw [herm_zero_left hH, mul_zero, zero_add, mul_assoc, ← Complex.exp_add, add_comm]
      have hre_zero : ∀ w : V, (H₁ w x.1 - H₂ w x.1).re = 0 := by
        intro w
        have hv := hEq x w
        have h0 := hEq x 0
        rw [hfactor H₁ α₁ hR₁.1 w, hfactor H₂ α₂ hR₂.1 w] at hv
        rw [h0] at hv
        have hne : canonicalFactor H₂ α₂ x 0 * Complex.exp (L x.1) ≠ 0 := by
          have hα2 : α₂ x ≠ 0 := by
            intro hzero
            have := hS₂.1 x
            rw [hzero, norm_zero] at this
            exact zero_ne_one this
          exact mul_ne_zero (mul_ne_zero hα2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
        have hexp_eq : Complex.exp ((Real.pi : ℂ) * H₁ w x.1) =
            Complex.exp ((Real.pi : ℂ) * H₂ w x.1) := by
          apply mul_left_cancel₀ hne
          calc
            canonicalFactor H₂ α₂ x 0 * Complex.exp (L x.1) *
                Complex.exp ((Real.pi : ℂ) * H₁ w x.1) =
              canonicalFactor H₂ α₂ x 0 * Complex.exp ((Real.pi : ℂ) * H₂ w x.1) *
                Complex.exp (L x.1) := hv
            _ = canonicalFactor H₂ α₂ x 0 * Complex.exp (L x.1) *
                Complex.exp ((Real.pi : ℂ) * H₂ w x.1) := by ring
        have hnorm := congrArg (fun z : ℂ => ‖z‖) hexp_eq
        rw [Complex.norm_exp, Complex.norm_exp] at hnorm
        have hre := Real.exp_injective hnorm
        have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have h1 : ((Real.pi : ℂ) * H₁ w x.1).re = Real.pi * (H₁ w x.1).re := by
          simp [Complex.mul_re]
        have h2 : ((Real.pi : ℂ) * H₂ w x.1).re = Real.pi * (H₂ w x.1).re := by
          simp [Complex.mul_re]
        rw [h1, h2] at hre
        have hsub : (H₁ w x.1).re = (H₂ w x.1).re := mul_left_cancel₀ hpi hre
        simp [Complex.sub_re, hsub]
      have hre := hre_zero v
      have him := hre_zero (Complex.I • v)
      rw [hR₁.1.2.1 Complex.I v x.1, hR₂.1.2.1 Complex.I v x.1, ← mul_sub] at him
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
        neg_eq_zero] at him
      apply sub_eq_zero.mp
      exact Complex.ext hre him
    have hH_eq : H₁ = H₂ := by
      funext v w
      have hw : w ∈ Submodule.span ℝ (Set.range b) := by rw [hLat.2.1]; trivial
      refine Submodule.span_induction (p := fun u _ => H₁ v u = H₂ v u) ?_ ?_ ?_ ?_ hw
      · rintro u ⟨i, rfl⟩
        have hbmem : b i ∈ Λ := by
          rw [hLat.2.2]
          exact AddSubgroup.subset_closure ⟨i, rfl⟩
        exact hH_lat ⟨b i, hbmem⟩ v
      · rw [herm_zero_right hR₁.1, herm_zero_right hR₂.1]
      · intro u₁ u₂ _ _ h₁ h₂
        rw [herm_add_right hR₁.1, herm_add_right hR₂.1, h₁, h₂]
      · intro t u _ hu
        rw [herm_rsmul_right hR₁.1, herm_rsmul_right hR₂.1, hu]
    subst hH_eq
    have hL_re_lat : ∀ x : Λ, (L x.1).re = 0 := by
      intro x
      have h0 := hEq x 0
      unfold canonicalFactor at h0
      have hαeq : α₁ x = α₂ x * Complex.exp (L x.1) := by
        apply mul_right_cancel₀ (Complex.exp_ne_zero _)
        calc
          α₁ x * Complex.exp ((Real.pi : ℂ) * H₁ 0 x.1 + ((Real.pi : ℂ) / 2) * H₁ x.1 x.1) =
            α₂ x * Complex.exp ((Real.pi : ℂ) * H₁ 0 x.1 + ((Real.pi : ℂ) / 2) * H₁ x.1 x.1) *
              Complex.exp (L x.1) := h0
          _ = α₂ x * Complex.exp (L x.1) *
              Complex.exp ((Real.pi : ℂ) * H₁ 0 x.1 + ((Real.pi : ℂ) / 2) * H₁ x.1 x.1) := by ring
      have hnorm := congrArg (fun z : ℂ => ‖z‖) hαeq
      rw [norm_mul, hS₁.1 x, hS₂.1 x, one_mul, Complex.norm_exp] at hnorm
      exact Real.exp_injective (by rw [Real.exp_zero]; exact hnorm.symm)
    have hL_re_all : ∀ v : V, (L v).re = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range b) := by rw [hLat.2.1]; trivial
      refine Submodule.span_induction (p := fun u _ => (L u).re = 0) ?_ ?_ ?_ ?_ hv
      · rintro u ⟨i, rfl⟩
        have hbmem : b i ∈ Λ := by
          rw [hLat.2.2]
          exact AddSubgroup.subset_closure ⟨i, rfl⟩
        exact hL_re_lat ⟨b i, hbmem⟩
      · rw [map_zero, Complex.zero_re]
      · intro u₁ u₂ _ _ h₁ h₂
        rw [map_add, Complex.add_re, h₁, h₂, add_zero]
      · intro t u _ hu
        have hsm : t • u = (t : ℂ) • u := by
          rw [← smul_one_smul ℂ t u, Complex.real_smul, mul_one]
        rw [hsm, L.map_smul]
        simp [Complex.mul_re, hu]
    have hL_zero : ∀ v : V, L v = 0 := by
      intro v
      have hre := hL_re_all v
      have him := hL_re_all (Complex.I • v)
      rw [L.map_smul] at him
      simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
        zero_sub, neg_eq_zero] at him
      exact Complex.ext hre him
    refine ⟨rfl, ?_⟩
    funext x
    have h0 := hEq x 0
    unfold canonicalFactor at h0
    rw [hL_zero x.1, Complex.exp_zero, mul_one] at h0
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h0

end Part1

section LatticeCoords

private lemma lattice_coords_exists {V : Type} [AddCommGroup V] {m : ℕ} (b : Fin m → V)
    {x : V} (hx : x ∈ AddSubgroup.closure (Set.range b)) :
    ∃ c : Fin m → ℤ, x = ∑ i : Fin m, c i • b i := by
  classical
  refine AddSubgroup.closure_induction
    (p := fun u _ => ∃ c : Fin m → ℤ, u = ∑ i : Fin m, c i • b i) ?_ ?_ ?_ ?_ hx
  · rintro u ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · exact ⟨0, by simp⟩
  · rintro u₁ u₂ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (add_zsmul (b i) (c₁ i) (c₂ i)).symm
  · rintro u _ ⟨c, rfl⟩
    refine ⟨-c, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (neg_zsmul (b i) (c i)).symm

private lemma lattice_coords_unique {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {b : Fin m → V} (hLI : LinearIndependent ℝ b) {c₁ c₂ : Fin m → ℤ}
    (heq : ∑ i : Fin m, c₁ i • b i = ∑ i : Fin m, c₂ i • b i) :
    c₁ = c₂ := by
  have hsub : ∑ i : Fin m, ((c₁ i - c₂ i : ℤ) : ℝ) • b i = 0 := by
    have h1 : ∀ c : Fin m → ℤ, ∑ i : Fin m, c i • b i = ∑ i : Fin m, (c i : ℝ) • b i := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Int.cast_smul_eq_zsmul ℝ (c i) (b i)).symm
    have hdiff : (∑ i : Fin m, (c₁ i : ℝ) • b i) - ∑ i : Fin m, (c₂ i : ℝ) • b i = 0 := by
      rw [← h1 c₁, ← h1 c₂, heq, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 2 with i
    rw [Int.cast_sub, sub_smul]
  have hzero := (Fintype.linearIndependent_iff.mp hLI) (fun i => ((c₁ i - c₂ i : ℤ) : ℝ)) hsub
  funext i
  have hi : ((c₁ i - c₂ i : ℤ) : ℝ) = 0 := hzero i
  exact sub_eq_zero.mp (Int.cast_eq_zero.mp hi)

private noncomputable def latCoords {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {b : Fin m → V} {Λ : AddSubgroup V} (hLat : IsFullLattice m b Λ) (x : Λ) : Fin m → ℤ :=
  Classical.choose (lattice_coords_exists b (by rw [← hLat.2.2]; exact x.2))

private lemma latCoords_spec {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {b : Fin m → V} {Λ : AddSubgroup V} (hLat : IsFullLattice m b Λ) (x : Λ) :
    x.1 = ∑ i : Fin m, latCoords hLat x i • b i :=
  Classical.choose_spec (lattice_coords_exists b (by rw [← hLat.2.2]; exact x.2))

private lemma latCoords_add {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {b : Fin m → V} {Λ : AddSubgroup V} (hLat : IsFullLattice m b Λ) (x y : Λ) :
    latCoords hLat (x + y) = latCoords hLat x + latCoords hLat y := by
  apply lattice_coords_unique hLat.1
  rw [← latCoords_spec hLat (x + y)]
  change x.1 + y.1 = ∑ i : Fin m, (latCoords hLat x i + latCoords hLat y i) • b i
  rw [latCoords_spec hLat x, latCoords_spec hLat y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (add_zsmul (b i) (latCoords hLat x i) (latCoords hLat y i)).symm

private lemma latCoords_basis {V : Type} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {b : Fin m → V} {Λ : AddSubgroup V} (hLat : IsFullLattice m b Λ) (i : Fin m) :
    latCoords hLat ⟨b i, hLat.2.2.symm ▸ AddSubgroup.subset_closure ⟨i, rfl⟩⟩ i = 1 := by
  classical
  have heq : latCoords hLat ⟨b i, hLat.2.2.symm ▸ AddSubgroup.subset_closure ⟨i, rfl⟩⟩ =
      fun j => if j = i then 1 else 0 := by
    apply lattice_coords_unique hLat.1
    rw [← latCoords_spec hLat]
    change b i = ∑ j : Fin m, (if j = i then (1 : ℤ) else 0) • b j
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [heq]
  simp

end LatticeCoords

section Part2

private lemma part2 (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    (m : ℕ) (b : Fin m → V) (Λ : AddSubgroup V) (hLat : IsFullLattice m b Λ) :
    (∀ H : V → V → ℂ, IsRiemannForm Λ H → ∃ α : Λ → ℂ, IsSemicharacter Λ H α) ∧
    (∀ α : Λ → ℂ,
      IsSemicharacter Λ (fun _ _ => 0) α ↔
        (∀ x : Λ, ‖α x‖ = 1) ∧ ∀ x y : Λ, α (x + y) = α x * α y) := by
  constructor
  · intro H hR
    have hbmem : ∀ i : Fin m, b i ∈ Λ := fun i =>
      hLat.2.2.symm ▸ AddSubgroup.subset_closure ⟨i, rfl⟩
    let E : Fin m → Fin m → ℤ := fun i j => Classical.choose (hR.2 (b i) (hbmem i) (b j) (hbmem j))
    have hE : ∀ i j : Fin m, (H (b i) (b j)).im = (E i j : ℝ) := fun i j =>
      Classical.choose_spec (hR.2 (b i) (hbmem i) (b j) (hbmem j))
    have hE_diag : ∀ i : Fin m, E i i = 0 := by
      intro i
      have h : (E i i : ℝ) = 0 := by rw [← hE i i, herm_self_im hR.1]
      exact Int.cast_eq_zero.mp h
    have hE_skew : ∀ i j : Fin m, E j i = -E i j := by
      intro i j
      have h : (E j i : ℝ) = (-E i j : ℤ) := by
        rw [← hE j i, Int.cast_neg, ← hE i j, herm_symm_im hR.1]
      exact Int.cast_injective h
    let Q : (Fin m → ℤ) → ℤ := fun c =>
      ∑ i : Fin m, ∑ j : Fin m, if i < j then c i * c j * E i j else 0
    let α : Λ → ℂ := fun x =>
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((Q (latCoords hLat x) : ℤ) : ℂ))
    refine ⟨α, ?_, ?_⟩
    · intro x
      have harg : (Real.pi : ℂ) * Complex.I * ((Q (latCoords hLat x) : ℤ) : ℂ) =
          (((Real.pi * (Q (latCoords hLat x) : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [show α x = Complex.exp _ from rfl, harg]
      exact Complex.norm_exp_ofReal_mul_I _
    · intro x y
      let c := latCoords hLat x
      let d := latCoords hLat y
      have hcd : latCoords hLat (x + y) = c + d := latCoords_add hLat x y
      have hIm : (H x.1 y.1).im =
          ((∑ i : Fin m, ∑ j : Fin m, c i * d j * E i j : ℤ) : ℝ) := by
        have hx := latCoords_spec hLat x
        have hy := latCoords_spec hLat y
        change x.1 = ∑ i : Fin m, c i • b i at hx
        change y.1 = ∑ j : Fin m, d j • b j at hy
        rw [hx, hy, herm_sum_left hR.1]
        simp_rw [herm_sum_right hR.1, herm_zsmul_left hR.1, herm_zsmul_right hR.1]
        rw [Complex.im_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ((c i : ℂ) * ((d j : ℂ) * H (b i) (b j))).im =
            (c i : ℝ) * (d j : ℝ) * (H (b i) (b j)).im := by
          have : (c i : ℂ) * ((d j : ℂ) * H (b i) (b j)) =
              (((c i : ℝ) * (d j : ℝ) : ℝ) : ℂ) * H (b i) (b j) := by push_cast; ring
          rw [this, Complex.im_ofReal_mul]
        rw [h1, hE i j]
      have hQ_diff : Q (c + d) - Q c - Q d =
          (∑ i : Fin m, ∑ j : Fin m, c i * d j * E i j) +
            2 * (∑ i : Fin m, ∑ j : Fin m, if i < j then d i * c j * E i j else 0) := by
        have h1 : Q (c + d) - Q c - Q d =
            ∑ i : Fin m, ∑ j : Fin m, if i < j then (c i * d j + d i * c j) * E i j else 0 := by
          simp only [Q, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · change (c i + d i) * (c j + d j) * E i j - c i * c j * E i j - d i * d j * E i j = _
            ring
          · ring
        have h2 : ∑ i : Fin m, ∑ j : Fin m, c i * d j * E i j =
            (∑ i : Fin m, ∑ j : Fin m, if i < j then c i * d j * E i j else 0) +
            (∑ i : Fin m, ∑ j : Fin m, if j < i then c i * d j * E i j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [if_pos hij, if_neg (not_lt.mpr (le_of_lt hij)), add_zero]
          · rw [if_neg (lt_irrefl i), add_zero, hE_diag i, mul_zero]
          · rw [if_neg (not_lt.mpr (le_of_lt hji)), if_pos hji, zero_add]
        have h3 : (∑ i : Fin m, ∑ j : Fin m, if j < i then c i * d j * E i j else 0) =
            -(∑ i : Fin m, ∑ j : Fin m, if i < j then d i * c j * E i j else 0) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [hE_skew i j]; ring
          · simp
        rw [h1, h2, h3]
        have h4 : (∑ i : Fin m, ∑ j : Fin m, if i < j then (c i * d j + d i * c j) * E i j else 0) =
            (∑ i : Fin m, ∑ j : Fin m, if i < j then c i * d j * E i j else 0) +
            (∑ i : Fin m, ∑ j : Fin m, if i < j then d i * c j * E i j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        rw [h4]; ring
      let K : ℤ := ∑ i : Fin m, ∑ j : Fin m, if i < j then d i * c j * E i j else 0
      have hQ_eq : (Q (c + d) : ℂ) =
          (Q c : ℂ) + (Q d : ℂ) + ((H x.1 y.1).im : ℂ) + 2 * (K : ℂ) := by
        have hInt : Q (c + d) = Q c + Q d + (∑ i : Fin m, ∑ j : Fin m, c i * d j * E i j) + 2 * K := by
          linarith [hQ_diff]
        rw [hIm, Complex.ofReal_intCast]
        exact_mod_cast hInt
      change Complex.exp ((Real.pi : ℂ) * Complex.I * ((Q (latCoords hLat (x + y)) : ℤ) : ℂ)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((Q c : ℤ) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((Q d : ℤ) : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ))
      rw [hcd, hQ_eq]
      have hexp :
          (Real.pi : ℂ) * Complex.I * ((Q c : ℂ) + (Q d : ℂ) + ((H x.1 y.1).im : ℂ) + 2 * (K : ℂ)) =
          ((Real.pi : ℂ) * Complex.I * (Q c : ℂ) + (Real.pi : ℂ) * Complex.I * (Q d : ℂ)) +
            (Real.pi : ℂ) * Complex.I * ((H x.1 y.1).im : ℂ) +
            (K : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro α
    constructor
    · intro ⟨hn, hm⟩
      refine ⟨hn, fun x y => ?_⟩
      have h := hm x y
      simp at h
      exact h
    · intro ⟨hn, hm⟩
      refine ⟨hn, fun x y => ?_⟩
      simp [hm x y]

end Part2

section Irrationality

private lemma dvd_two_of_sq_dvd {a : ℤ} (h : (2 : ℤ) ∣ a ^ 2) : (2 : ℤ) ∣ a := by
  rcases h with ⟨k, hk⟩
  have hmod : (a * a) % 2 = 0 := by
    have : a * a = 2 * k := by rw [← sq]; exact hk
    rw [this]; omega
  rw [Int.mul_emod] at hmod
  have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hcases with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · rw [h1] at hmod; omega

private lemma dvd_three_of_sq_dvd {a : ℤ} (h : (3 : ℤ) ∣ a ^ 2) : (3 : ℤ) ∣ a := by
  rcases h with ⟨k, hk⟩
  have hmod : (a * a) % 3 = 0 := by
    have : a * a = 3 * k := by rw [← sq]; exact hk
    rw [this]; omega
  rw [Int.mul_emod] at hmod
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Int.dvd_of_emod_eq_zero h0
  · rw [h1] at hmod; omega
  · rw [h2] at hmod; omega

private lemma sq_eq_mul_sq_zero {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 6) :
    ∀ (n : ℕ) (a b : ℤ), a.natAbs ≤ n → a ^ 2 = (p : ℤ) * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b ha hsq
    have ha0 : a = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    subst ha0
    have hp0 : (p : ℤ) ≠ 0 := by rcases hp with rfl | rfl | rfl <;> decide
    have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hp0
    exact ⟨rfl, sq_eq_zero_iff.mp hb2⟩
  | succ k ih =>
    intro a b ha hsq
    by_cases ha0 : a = 0
    · subst ha0
      have hp0 : (p : ℤ) ≠ 0 := by rcases hp with rfl | rfl | rfl <;> decide
      have hb2 : b ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hp0
      exact ⟨rfl, sq_eq_zero_iff.mp hb2⟩
    · rcases hp with rfl | rfl | rfl
      · rcases dvd_two_of_sq_dvd (a := a) ⟨b ^ 2, by simpa using hsq⟩ with ⟨a', rfl⟩
        have hsq' : b ^ 2 = 2 * a' ^ 2 := by push_cast at hsq; nlinarith
        rcases dvd_two_of_sq_dvd (a := b) ⟨a' ^ 2, hsq'⟩ with ⟨b', rfl⟩
        have hsq2 : a' ^ 2 = 2 * b' ^ 2 := by nlinarith
        have ha'le : a'.natAbs ≤ k := by
          have hne : a'.natAbs ≠ 0 := fun h0 => ha0 (by rw [Int.natAbs_eq_zero.mp h0, mul_zero])
          have hmul : (2 * a').natAbs = 2 * a'.natAbs := Int.natAbs_mul 2 a'
          omega
        rcases ih a' b' ha'le hsq2 with ⟨rfl, rfl⟩
        exact ⟨by ring, by ring⟩
      · rcases dvd_three_of_sq_dvd (a := a) ⟨b ^ 2, by simpa using hsq⟩ with ⟨a', rfl⟩
        have hsq' : b ^ 2 = 3 * a' ^ 2 := by push_cast at hsq; nlinarith
        rcases dvd_three_of_sq_dvd (a := b) ⟨a' ^ 2, hsq'⟩ with ⟨b', rfl⟩
        have hsq2 : a' ^ 2 = 3 * b' ^ 2 := by nlinarith
        have ha'le : a'.natAbs ≤ k := by
          have hne : a'.natAbs ≠ 0 := fun h0 => ha0 (by rw [Int.natAbs_eq_zero.mp h0, mul_zero])
          have hmul : (3 * a').natAbs = 3 * a'.natAbs := Int.natAbs_mul 3 a'
          omega
        rcases ih a' b' ha'le hsq2 with ⟨rfl, rfl⟩
        exact ⟨by ring, by ring⟩
      · rcases dvd_two_of_sq_dvd (a := a) ⟨3 * b ^ 2, by push_cast at hsq; linarith⟩ with ⟨a', rfl⟩
        have hsq' : 3 * b ^ 2 = 2 * a' ^ 2 := by push_cast at hsq; nlinarith
        rcases dvd_two_of_sq_dvd (a := b) ⟨a' ^ 2 - b ^ 2, by nlinarith⟩ with ⟨b', rfl⟩
        have hsq2 : a' ^ 2 = 6 * b' ^ 2 := by nlinarith
        have ha'le : a'.natAbs ≤ k := by
          have hne : a'.natAbs ≠ 0 := fun h0 => ha0 (by rw [Int.natAbs_eq_zero.mp h0, mul_zero])
          have hmul : (2 * a').natAbs = 2 * a'.natAbs := Int.natAbs_mul 2 a'
          omega
        rcases ih a' b' ha'le hsq2 with ⟨rfl, rfl⟩
        exact ⟨by ring, by ring⟩

private lemma int_sqrt_zero {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 6) (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt (p : ℝ) = 0) : a = 0 ∧ b = 0 := by
  have hsqR : ((a : ℝ)) ^ 2 = (p : ℝ) * ((b : ℝ)) ^ 2 := by
    have h1 : (a : ℝ) = -((b : ℝ) * Real.sqrt (p : ℝ)) := by linarith
    have h2 : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 * (Real.sqrt (p : ℝ)) ^ 2 := by rw [h1]; ring
    rw [Real.sq_sqrt (Nat.cast_nonneg p)] at h2
    linarith
  have hsq : a ^ 2 = (p : ℤ) * b ^ 2 := by exact_mod_cast hsqR
  exact sq_eq_mul_sq_zero hp a.natAbs a b le_rfl hsq

private lemma linIndep_sqrt236 (a b c d : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 + (d : ℝ) * Real.sqrt 6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_cases hcd : c = 0 ∧ d = 0
  · rcases hcd with ⟨rfl, rfl⟩
    simp only [Int.cast_zero, zero_mul, add_zero] at h
    rcases int_sqrt_zero (Or.inl rfl) a b h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exfalso
    let P : ℤ := a * c - 2 * b * d
    let Q : ℤ := b * c - a * d
    let R : ℤ := c ^ 2 - 2 * d ^ 2
    have hRne : R ≠ 0 := by
      intro hR0
      have hsq : c ^ 2 = 2 * d ^ 2 := by linarith [hR0]
      exact hcd (sq_eq_mul_sq_zero (Or.inl rfl) c.natAbs c d le_rfl hsq)
    have hPQR : (P : ℝ) + (Q : ℝ) * Real.sqrt 2 = -(R : ℝ) * Real.sqrt 3 := by
      have h1 : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) =
          -(((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) := by
        rw [h6] at h; linarith
      have hmul := congrArg (fun z : ℝ => z * ((c : ℝ) - (d : ℝ) * Real.sqrt 2)) h1
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hL : ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((c : ℝ) - (d : ℝ) * Real.sqrt 2) =
          (P : ℝ) + (Q : ℝ) * Real.sqrt 2 := by
        push_cast [P, Q]
        calc
          ((a : ℝ) + (b : ℝ) * Real.sqrt 2) * ((c : ℝ) - (d : ℝ) * Real.sqrt 2) =
            (a : ℝ) * c - (b : ℝ) * d * (Real.sqrt 2 * Real.sqrt 2) +
              ((b : ℝ) * c - (a : ℝ) * d) * Real.sqrt 2 := by ring
          _ = (a : ℝ) * c - 2 * (b : ℝ) * d + ((b : ℝ) * c - (a : ℝ) * d) * Real.sqrt 2 := by
            rw [hs2]; ring
      have hR : -(((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) *
          ((c : ℝ) - (d : ℝ) * Real.sqrt 2) = -(R : ℝ) * Real.sqrt 3 := by
        push_cast [R]
        calc
          -(((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3) *
              ((c : ℝ) - (d : ℝ) * Real.sqrt 2) =
            -(((c : ℝ) ^ 2 - (d : ℝ) ^ 2 * (Real.sqrt 2 * Real.sqrt 2)) * Real.sqrt 3) := by ring
          _ = -(((c : ℝ) ^ 2 - 2 * (d : ℝ) ^ 2) * Real.sqrt 3) := by rw [hs2]; ring
          _ = -((c : ℝ) ^ 2 - 2 * (d : ℝ) ^ 2) * Real.sqrt 3 := by ring
      rw [hL, hR] at hmul
      exact hmul
    have hsqR : ((P ^ 2 + 2 * Q ^ 2 - 3 * R ^ 2 : ℤ) : ℝ) +
        ((2 * P * Q : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
      have hsq := congrArg (fun z : ℝ => z ^ 2) hPQR
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      push_cast
      nlinarith [hsq, hs2, hs3]
    rcases int_sqrt_zero (Or.inl rfl) (P ^ 2 + 2 * Q ^ 2 - 3 * R ^ 2) (2 * P * Q) hsqR with
      ⟨hsum, hprod⟩
    have hPQ : P = 0 ∨ Q = 0 := by
      have : P * Q = 0 := by linarith
      exact mul_eq_zero.mp this
    rcases hPQ with hP0 | hQ0
    · have h2Q : (2 * Q) ^ 2 = 6 * R ^ 2 := by rw [hP0] at hsum; linarith
      exact hRne (sq_eq_mul_sq_zero (Or.inr (Or.inr rfl)) (2 * Q).natAbs (2 * Q) R le_rfl h2Q).2
    · have hP3 : P ^ 2 = 3 * R ^ 2 := by rw [hQ0] at hsum; linarith
      exact hRne (sq_eq_mul_sq_zero (Or.inr (Or.inl rfl)) P.natAbs P R le_rfl hP3).2

end Irrationality

section Torus2Examples

private def triBasis (x2 y1 y2 : ℝ) : Fin 4 → (Fin 2 → ℂ)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![Complex.I, (x2 : ℂ)]
  | 3 => ![(y1 : ℂ), (y2 : ℂ) + Complex.I]

private lemma triBasis_full (x2 y1 y2 : ℝ) :
    IsFullLattice 4 (triBasis x2 y1 y2) (AddSubgroup.closure (Set.range (triBasis x2 y1 y2))) := by
  refine ⟨?_, ?_, rfl⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, triBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at h0 h1
    have hc2 : g 2 = 0 := by
      have := congrArg Complex.im h0
      simp at this
      exact this
    have hc3 : g 3 = 0 := by
      have := congrArg Complex.im h1
      simp at this
      exact this
    have hc0 : g 0 = 0 := by
      have := congrArg Complex.re h0
      simp [hc2, hc3] at this
      exact this
    have hc1 : g 1 = 0 := by
      have := congrArg Complex.re h1
      simp [hc2, hc3] at this
      exact this
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  · rw [eq_top_iff]
    intro v _
    let c2 : ℝ := (v 0).im
    let c3 : ℝ := (v 1).im
    let c0 : ℝ := (v 0).re - c3 * y1
    let c1 : ℝ := (v 1).re - c2 * x2 - c3 * y2
    have hv : v = c0 • triBasis x2 y1 y2 0 + c1 • triBasis x2 y1 y2 1 +
        c2 • triBasis x2 y1 y2 2 + c3 • triBasis x2 y1 y2 3 := by
      ext j
      fin_cases j
      · apply Complex.ext <;>
          simp [triBasis, Complex.real_smul, c0, c1, c2, c3]
      · apply Complex.ext
        · simp [triBasis, Complex.real_smul, c0, c1, c2, c3]; ring
        · simp [triBasis, Complex.real_smul, c0, c1, c2, c3]
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)

private lemma herm_C2_expand {H : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ} (hH : IsHermitianForm H)
    (z w : Fin 2 → ℂ) :
    H z w =
      z 0 * starRingEnd ℂ (w 0) * H ![1, 0] ![1, 0] +
      z 0 * starRingEnd ℂ (w 1) * H ![1, 0] ![0, 1] +
      z 1 * starRingEnd ℂ (w 0) * H ![0, 1] ![1, 0] +
      z 1 * starRingEnd ℂ (w 1) * H ![0, 1] ![0, 1] := by
  have hz : z = z 0 • (![1, 0] : Fin 2 → ℂ) + z 1 • (![0, 1] : Fin 2 → ℂ) := by
    ext j; fin_cases j <;> simp
  have hw : w = w 0 • (![1, 0] : Fin 2 → ℂ) + w 1 • (![0, 1] : Fin 2 → ℂ) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hz, hw]
  rw [hH.1, herm_add_right hH, herm_add_right hH,
    hH.2.1, hH.2.1, hH.2.1, hH.2.1,
    herm_smul_right hH, herm_smul_right hH, herm_smul_right hH, herm_smul_right hH]
  ring

private lemma triBasis_riemann_eqs {x2 y1 y2 : ℝ}
    {H : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ}
    (hR : IsRiemannForm (AddSubgroup.closure (Set.range (triBasis x2 y1 y2))) H) :
    let a := (H ![1, 0] ![1, 0]).re
    let d := (H ![0, 1] ![0, 1]).re
    let p := (H ![1, 0] ![0, 1]).re
    let q := (H ![1, 0] ![0, 1]).im
    ∃ m₁ m₂ m₃ m₄ m₅ m₆ : ℤ,
      q = (m₁ : ℝ) ∧
      q * x2 - a = (m₂ : ℝ) ∧
      -p = (m₃ : ℝ) ∧
      q * y2 - p = (m₄ : ℝ) ∧
      -q * y1 - d = (m₅ : ℝ) ∧
      (q = 0 → (m₆ : ℝ) + (m₂ : ℝ) * y1 + (m₃ : ℝ) * y2 - (m₅ : ℝ) * x2 = 0) := by
  have hmem : ∀ i : Fin 4,
      triBasis x2 y1 y2 i ∈ AddSubgroup.closure (Set.range (triBasis x2 y1 y2)) := fun i =>
    AddSubgroup.subset_closure ⟨i, rfl⟩
  rcases hR.2 _ (hmem 0) _ (hmem 1) with ⟨m₁, hm₁⟩
  rcases hR.2 _ (hmem 0) _ (hmem 2) with ⟨m₂, hm₂⟩
  rcases hR.2 _ (hmem 1) _ (hmem 2) with ⟨m₃, hm₃⟩
  rcases hR.2 _ (hmem 0) _ (hmem 3) with ⟨m₄, hm₄⟩
  rcases hR.2 _ (hmem 1) _ (hmem 3) with ⟨m₅, hm₅⟩
  rcases hR.2 _ (hmem 2) _ (hmem 3) with ⟨m₆, hm₆⟩
  have h00_im : (H ![1, 0] ![1, 0]).im = 0 := herm_self_im hR.1 _
  have h11_im : (H ![0, 1] ![0, 1]).im = 0 := herm_self_im hR.1 _
  have h10 : H ![0, 1] ![1, 0] = starRingEnd ℂ (H ![1, 0] ![0, 1]) := hR.1.2.2 _ _
  refine ⟨m₁, m₂, m₃, m₄, m₅, m₆, hm₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [herm_C2_expand hR.1] at hm₂
    simp [triBasis, h00_im] at hm₂
    linarith
  · rw [herm_C2_expand hR.1] at hm₃
    simp [triBasis, h10, h11_im] at hm₃
    linarith
  · rw [herm_C2_expand hR.1] at hm₄
    simp [triBasis, h00_im] at hm₄
    linarith
  · rw [herm_C2_expand hR.1] at hm₅
    simp [triBasis, h10, h11_im] at hm₅
    linarith
  · intro hq0
    rw [herm_C2_expand hR.1] at hm₂ hm₃ hm₅ hm₆
    simp [triBasis, h00_im, hq0] at hm₂
    simp [triBasis, h10, h11_im] at hm₃
    simp [triBasis, h10, h11_im, hq0] at hm₅
    simp [triBasis, h10, h00_im, h11_im, hq0] at hm₆
    rw [← hm₂, ← hm₃, ← hm₅, ← hm₆]
    ring

private lemma part3 :
    ∃ (b : Fin 4 → (Fin 2 → ℂ)) (Λ : AddSubgroup (Fin 2 → ℂ)),
      IsFullLattice 4 b Λ ∧
      (∀ H : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ, IsRiemannForm Λ H → H = fun _ _ => 0) ∧
      ∃ α : Λ → ℂ, IsSemicharacter Λ (fun _ _ => 0) α ∧ ∃ x : Λ, α x ≠ 1 := by
  let b := triBasis (Real.sqrt 6) (Real.sqrt 2) (Real.sqrt 3)
  let Λ := AddSubgroup.closure (Set.range b)
  have hLat : IsFullLattice 4 b Λ := triBasis_full (Real.sqrt 6) (Real.sqrt 2) (Real.sqrt 3)
  refine ⟨b, Λ, hLat, ?_, ?_⟩
  · intro H hR
    rcases triBasis_riemann_eqs hR with ⟨m₁, m₂, m₃, m₄, m₅, m₆, hm₁, hm₂, hm₃, hm₄, hm₅, hm₆⟩
    have hq3 : ((m₃ - m₄ : ℤ) : ℝ) + (m₁ : ℝ) * Real.sqrt 3 = 0 := by
      rw [hm₁] at hm₄
      push_cast; linarith
    have hm10 : m₁ = 0 := (int_sqrt_zero (Or.inr (Or.inl rfl)) (m₃ - m₄) m₁ hq3).2
    have hq0 : (H ![1, 0] ![0, 1]).im = 0 := by rw [hm₁, hm10, Int.cast_zero]
    have hlin : (m₆ : ℝ) + (m₂ : ℝ) * Real.sqrt 2 + (m₃ : ℝ) * Real.sqrt 3 +
        ((-m₅ : ℤ) : ℝ) * Real.sqrt 6 = 0 := by
      have := hm₆ hq0
      push_cast; linarith
    rcases linIndep_sqrt236 m₆ m₂ m₃ (-m₅) hlin with ⟨_, rfl, rfl, hm5⟩
    have hm50 : m₅ = 0 := by linarith
    have ha0 : (H ![1, 0] ![1, 0]).re = 0 := by
      rw [hq0, zero_mul, zero_sub, Int.cast_zero] at hm₂; linarith
    have hp0 : (H ![1, 0] ![0, 1]).re = 0 := by
      rw [Int.cast_zero] at hm₃; linarith
    have hd0 : (H ![0, 1] ![0, 1]).re = 0 := by
      rw [hq0, neg_zero, zero_mul, zero_sub, hm50, Int.cast_zero] at hm₅; linarith
    have h00 : H ![1, 0] ![1, 0] = 0 := Complex.ext ha0 (herm_self_im hR.1 _)
    have h11 : H ![0, 1] ![0, 1] = 0 := Complex.ext hd0 (herm_self_im hR.1 _)
    have h01 : H ![1, 0] ![0, 1] = 0 := Complex.ext hp0 hq0
    have h10 : H ![0, 1] ![1, 0] = 0 := by rw [hR.1.2.2, h01, map_zero]
    funext z w
    rw [herm_C2_expand hR.1, h00, h11, h01, h10]
    ring
  · let α : Λ → ℂ := fun x => Complex.exp ((Real.pi : ℂ) * Complex.I * (latCoords hLat x 0 : ℂ))
    refine ⟨α, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x
        have harg : (Real.pi : ℂ) * Complex.I * (latCoords hLat x 0 : ℂ) =
            (((Real.pi * (latCoords hLat x 0 : ℝ) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [show α x = Complex.exp _ from rfl, harg]
        exact Complex.norm_exp_ofReal_mul_I _
      · intro x y
        change Complex.exp ((Real.pi : ℂ) * Complex.I * (latCoords hLat (x + y) 0 : ℂ)) =
          Complex.exp ((Real.pi : ℂ) * Complex.I * (latCoords hLat x 0 : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (latCoords hLat y 0 : ℂ)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((0 : ℂ).im : ℂ))
        rw [latCoords_add hLat x y]
        simp only [Pi.add_apply, Int.cast_add, mul_add, Complex.exp_add, Complex.zero_im,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    · let x0 : Λ := ⟨b 0, AddSubgroup.subset_closure ⟨0, rfl⟩⟩
      refine ⟨x0, ?_⟩
      change Complex.exp ((Real.pi : ℂ) * Complex.I * (latCoords hLat x0 0 : ℂ)) ≠ 1
      rw [latCoords_basis hLat 0, Int.cast_one, mul_one, Complex.exp_pi_mul_I]
      norm_num

private lemma part4 :
    ∃ (b : Fin 4 → (Fin 2 → ℂ)) (Λ : AddSubgroup (Fin 2 → ℂ)),
      IsFullLattice 4 b Λ ∧
      (∀ H : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
        IsRiemannForm Λ H → IsPosSemidef H → H = fun _ _ => 0) ∧
      ∃ (H₀ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ) (α₀ : Λ → ℂ),
        IsRiemannForm Λ H₀ ∧
        IsSemicharacter Λ H₀ α₀ ∧
        H₀ ≠ (fun _ _ => 0) ∧
        ¬ ∃ (H₁ H₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ),
            IsRiemannForm Λ H₁ ∧ IsPosSemidef H₁ ∧
            IsRiemannForm Λ H₂ ∧ IsPosSemidef H₂ ∧
            ∀ u v : Fin 2 → ℂ, H₀ u v = H₁ u v - H₂ u v := by
  let b := triBasis (-Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 3)
  let Λ := AddSubgroup.closure (Set.range b)
  have hLat : IsFullLattice 4 b Λ := triBasis_full (-Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 3)
  have hPSD_zero : ∀ H : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ,
      IsRiemannForm Λ H → IsPosSemidef H → H = fun _ _ => 0 := by
    intro H hR hPSD
    rcases triBasis_riemann_eqs hR with ⟨m₁, m₂, m₃, m₄, m₅, m₆, hm₁, hm₂, hm₃, hm₄, hm₅, hm₆⟩
    have hq3 : ((m₃ - m₄ : ℤ) : ℝ) + (m₁ : ℝ) * Real.sqrt 3 = 0 := by
      rw [hm₁] at hm₄
      push_cast; linarith
    have hm10 : m₁ = 0 := (int_sqrt_zero (Or.inr (Or.inl rfl)) (m₃ - m₄) m₁ hq3).2
    have hq0 : (H ![1, 0] ![0, 1]).im = 0 := by rw [hm₁, hm10, Int.cast_zero]
    have hlin : (m₆ : ℝ) + ((m₂ + m₅ : ℤ) : ℝ) * Real.sqrt 2 + (m₃ : ℝ) * Real.sqrt 3 +
        ((0 : ℤ) : ℝ) * Real.sqrt 6 = 0 := by
      have := hm₆ hq0
      push_cast; linarith
    rcases linIndep_sqrt236 m₆ (m₂ + m₅) m₃ 0 hlin with ⟨_, hm25, rfl, _⟩
    have ha_nonneg : 0 ≤ (H ![1, 0] ![1, 0]).re := hPSD ![1, 0]
    have hd_nonneg : 0 ≤ (H ![0, 1] ![0, 1]).re := hPSD ![0, 1]
    have ha_eq : (H ![1, 0] ![1, 0]).re = -(m₂ : ℝ) := by
      rw [hq0, zero_mul, zero_sub] at hm₂; linarith
    have hd_eq : (H ![0, 1] ![0, 1]).re = -(m₅ : ℝ) := by
      rw [hq0, neg_zero, zero_mul, zero_sub] at hm₅; linarith
    have had_zero : (H ![1, 0] ![1, 0]).re + (H ![0, 1] ![0, 1]).re = 0 := by
      have hcast : (m₂ : ℝ) + (m₅ : ℝ) = 0 := by exact_mod_cast hm25
      linarith
    have ha0 : (H ![1, 0] ![1, 0]).re = 0 := by linarith
    have hd0 : (H ![0, 1] ![0, 1]).re = 0 := by linarith
    have hp0 : (H ![1, 0] ![0, 1]).re = 0 := by
      rw [Int.cast_zero] at hm₃; linarith
    have h00 : H ![1, 0] ![1, 0] = 0 := Complex.ext ha0 (herm_self_im hR.1 _)
    have h11 : H ![0, 1] ![0, 1] = 0 := Complex.ext hd0 (herm_self_im hR.1 _)
    have h01 : H ![1, 0] ![0, 1] = 0 := Complex.ext hp0 hq0
    have h10 : H ![0, 1] ![1, 0] = 0 := by rw [hR.1.2.2, h01, map_zero]
    funext z w
    rw [herm_C2_expand hR.1, h00, h11, h01, h10]
    ring
  let H₀ : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ := fun z w =>
    z 0 * starRingEnd ℂ (w 0) - z 1 * starRingEnd ℂ (w 1)
  have hH₀_herm : IsHermitianForm H₀ := by
    refine ⟨fun u v w => by simp [H₀]; ring, fun c u v => by simp [H₀]; ring, fun u v => ?_⟩
    simp only [H₀, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hH₀_R : IsRiemannForm Λ H₀ := by
    refine ⟨hH₀_herm, ?_⟩
    have hbas : ∀ i j : Fin 4, ∃ n : ℤ, (H₀ (b i) (b j)).im = (n : ℝ) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [H₀, b, triBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_zero, map_one, map_add, Complex.conj_I, Complex.conj_ofReal, zero_mul,
          one_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, mul_neg,
          neg_neg, Complex.sub_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_im, Complex.zero_im]
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by ring⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by ring⟩
      · exact ⟨0, by norm_num⟩
    intro x hx y hy
    rcases lattice_coords_exists b hx with ⟨cx, rfl⟩
    rcases lattice_coords_exists b hy with ⟨cy, rfl⟩
    rw [herm_sum_left hH₀_herm]
    simp_rw [herm_sum_right hH₀_herm, herm_zsmul_left hH₀_herm, herm_zsmul_right hH₀_herm]
    let E : Fin 4 → Fin 4 → ℤ := fun i j => Classical.choose (hbas i j)
    have hE : ∀ i j : Fin 4, (H₀ (b i) (b j)).im = (E i j : ℝ) := fun i j =>
      Classical.choose_spec (hbas i j)
    refine ⟨∑ i : Fin 4, ∑ j : Fin 4, cx i * cy j * E i j, ?_⟩
    rw [Complex.im_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((cx i : ℂ) * ((cy j : ℂ) * H₀ (b i) (b j))).im =
        (cx i : ℝ) * (cy j : ℝ) * (H₀ (b i) (b j)).im := by
      have : (cx i : ℂ) * ((cy j : ℂ) * H₀ (b i) (b j)) =
          (((cx i : ℝ) * (cy j : ℝ) : ℝ) : ℂ) * H₀ (b i) (b j) := by push_cast; ring
      rw [this, Complex.im_ofReal_mul]
    rw [h1, hE i j]
  rcases (part2 (Fin 2 → ℂ) 4 b Λ hLat).1 H₀ hH₀_R with ⟨α₀, hα₀⟩
  have hH₀_ne : H₀ ≠ (fun _ _ => 0) := by
    intro heq
    have h1 := congrFun (congrFun heq ![1, 0]) ![1, 0]
    simp [H₀] at h1
  refine ⟨b, Λ, hLat, hPSD_zero, H₀, α₀, hH₀_R, hα₀, hH₀_ne, ?_⟩
  rintro ⟨H₁, H₂, hR₁, hP₁, hR₂, hP₂, hdiff⟩
  have h1 : H₁ = fun _ _ => 0 := hPSD_zero H₁ hR₁ hP₁
  have h2 : H₂ = fun _ _ => 0 := hPSD_zero H₂ hR₂ hP₂
  apply hH₀_ne
  funext u v
  rw [hdiff u v, h1, h2, sub_self]

end Torus2Examples

end OMA.P_mo_316077

theorem OMA.solution : type_of% @OMA.S_mo_316077.main :=
  ⟨OMA.P_mo_316077.part1, OMA.P_mo_316077.part2, OMA.P_mo_316077.part3, OMA.P_mo_316077.part4⟩
