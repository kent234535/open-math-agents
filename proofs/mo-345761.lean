import OMAStatements.S_mo_345761

open scoped DirectSum MatrixGroups

namespace OMA.P_mo_345761

open OMA.S_mo_345761

private theorem directSum_of_mul_of_eq {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {a b c : ℤ} (hab : a + b = c) (f : ModularForm Γ a) (g : ModularForm Γ b) :
    DirectSum.of (ModularForm Γ) a f * DirectSum.of (ModularForm Γ) b g =
      DirectSum.of (ModularForm Γ) c (ModularForm.mcast hab (f.mul g)) := by
  subst hab
  rw [DirectSum.of_mul_of]
  rfl

private theorem directSum_mul_of_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    {m : ℤ} (x : ⨁ n : ℤ, ModularForm Γ n) (h : ModularForm Γ m) (k : ℤ) :
    (x * DirectSum.of (ModularForm Γ) m h) k =
      (DirectSum.of (ModularForm Γ) (k - m) (x (k - m)) * DirectSum.of (ModularForm Γ) m h) k := by
  induction x using DirectSum.induction_on with
  | zero =>
    simp
  | of r a =>
    by_cases hr : r = k - m
    · subst hr
      simp
    · have hrm : k ≠ r + m := fun hEq => hr (eq_sub_of_add_eq hEq.symm)
      rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ hrm]
      have h0 : (DirectSum.of (ModularForm Γ) r a) (k - m) = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hr)
      rw [h0, map_zero, zero_mul]
      simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [add_mul, DFinsupp.add_apply, DFinsupp.add_apply, map_add, add_mul, DFinsupp.add_apply]
    exact congrArg₂ (· + ·) ih₁ ih₂

private theorem congModForm_algebra {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k m : ℤ) (h : ModularForm Γ m) :
    Equivalence (fun f g : ModularForm Γ k => CongModForm f g h) ∧
    (∀ f₁ g₁ f₂ g₂ : ModularForm Γ k,
      CongModForm f₁ g₁ h → CongModForm f₂ g₂ h →
      CongModForm (f₁ + f₂) (g₁ + g₂) h) ∧
    (∀ (a : ℂ) (f g : ModularForm Γ k),
      CongModForm f g h → CongModForm (a • f) (a • g) h) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f
    refine ⟨0, ?_⟩
    simp
  · intro f g ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    have hneg : g - f = -(f - g) := (neg_sub f g).symm
    rw [hneg, map_neg, map_neg, neg_mul, hc]
  · intro f₁ f₂ f₃ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    have hsplit : f₁ - f₃ = (f₁ - f₂) + (f₂ - f₃) := by abel
    rw [hsplit, map_add, map_add, add_mul, hc₁, hc₂]
  · intro f₁ g₁ f₂ g₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    have hsplit : (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by abel
    rw [hsplit, map_add, map_add, add_mul, hc₁, hc₂]
  · intro a f g ⟨c, hc⟩
    refine ⟨a • c, ?_⟩
    rw [← smul_sub, DirectSum.of_smul, DirectSum.of_smul, smul_mul_assoc, hc]

private theorem congModForm_iff_mem_span {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k m : ℤ) (f g : ModularForm Γ k) (h : ModularForm Γ m) :
    CongModForm f g h ↔
      DirectSum.of (ModularForm Γ) k (f - g) ∈
        Ideal.span ({DirectSum.of (ModularForm Γ) m h} : Set (⨁ n : ℤ, ModularForm Γ n)) := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨DirectSum.of (ModularForm Γ) (k - m) c, by rw [hc, mul_comm]⟩
  · rintro ⟨x, hx⟩
    refine ⟨x (k - m), ?_⟩
    have hx' : DirectSum.of (ModularForm Γ) k (f - g) = x * DirectSum.of (ModularForm Γ) m h := by
      rw [hx, mul_comm]
    have hmul := directSum_of_mul_of_eq (sub_add_cancel k m) (x (k - m)) h
    rw [hmul]
    congr 1
    have hval := congrArg (fun y : ⨁ n : ℤ, ModularForm Γ n => y k) hx'
    rw [DirectSum.of_eq_same, directSum_mul_of_apply, hmul, DirectSum.of_eq_same] at hval
    exact hval

private theorem cross_weight_mem_span_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k ℓ m : ℤ) (hkl : k ≠ ℓ)
    (f : ModularForm Γ k) (g : ModularForm Γ ℓ) (h : ModularForm Γ m) :
    DirectSum.of (ModularForm Γ) k f - DirectSum.of (ModularForm Γ) ℓ g ∈
      Ideal.span ({DirectSum.of (ModularForm Γ) m h} : Set (⨁ n : ℤ, ModularForm Γ n)) ↔
    CongModForm f 0 h ∧ CongModForm g 0 h := by
  constructor
  · intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨x, hx⟩
    have hx' :
        DirectSum.of (ModularForm Γ) k f - DirectSum.of (ModularForm Γ) ℓ g =
          x * DirectSum.of (ModularForm Γ) m h := by
      rw [hx, mul_comm]
    constructor
    · refine ⟨x (k - m), ?_⟩
      rw [sub_zero]
      have hmul := directSum_of_mul_of_eq (sub_add_cancel k m) (x (k - m)) h
      rw [hmul]
      congr 1
      have hk := congrArg (fun y : ⨁ n : ℤ, ModularForm Γ n => y k) hx'
      rw [DFinsupp.sub_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hkl, sub_zero,
        directSum_mul_of_apply, hmul, DirectSum.of_eq_same] at hk
      exact hk
    · refine ⟨-(x (ℓ - m)), ?_⟩
      rw [sub_zero]
      have hmul := directSum_of_mul_of_eq (sub_add_cancel ℓ m) (-(x (ℓ - m))) h
      rw [hmul]
      congr 1
      have hℓ := congrArg (fun y : ⨁ n : ℤ, ModularForm Γ n => y ℓ) hx'
      rw [DFinsupp.sub_apply, DirectSum.of_eq_of_ne _ _ _ hkl.symm, DirectSum.of_eq_same, zero_sub,
        directSum_mul_of_apply] at hℓ
      have hmul' := directSum_of_mul_of_eq (sub_add_cancel ℓ m) (x (ℓ - m)) h
      rw [hmul', DirectSum.of_eq_same] at hℓ
      have hneg : DirectSum.of (ModularForm Γ) (ℓ - m) (-(x (ℓ - m))) * DirectSum.of (ModularForm Γ) m h =
          -(DirectSum.of (ModularForm Γ) (ℓ - m) (x (ℓ - m)) * DirectSum.of (ModularForm Γ) m h) := by
        rw [map_neg, neg_mul]
      rw [hmul, hmul', ← map_neg] at hneg
      have hneg_val := congrArg (fun y : ⨁ n : ℤ, ModularForm Γ n => y ℓ) hneg
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same] at hneg_val
      rw [hneg_val, ← hℓ, neg_neg]
  · rintro ⟨hf, hg⟩
    rw [congModForm_iff_mem_span, sub_zero] at hf hg
    exact Ideal.sub_mem _ hf hg

private theorem low_weight_rigidity (k m : ℤ) (hkm : k < m)
    (f g : ModularForm 𝒮ℒ k) (h : ModularForm 𝒮ℒ m) :
    CongModForm f g h ↔ f = g := by
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c = 0 := by
      ext z
      have hfun : (c : UpperHalfPlane → ℂ) = 0 :=
        ModularFormClass.levelOne_neg_weight_eq_zero (sub_neg.mpr hkm) c
      exact congrFun hfun z
    rw [hc0, map_zero, zero_mul] at hc
    have hfg0 : f - g = 0 := by
      have hval := congrArg (fun y : ⨁ n : ℤ, ModularForm 𝒮ℒ n => y k) hc
      simpa using hval
    exact sub_eq_zero.mp hfg0
  · rintro rfl
    exact (congModForm_algebra k m h).1.1 f

private theorem congMod_discriminant_iff (k : ℤ) (f g : ModularForm 𝒮ℒ k) :
    (CongModForm f g (CuspForm.discriminant : ModularForm 𝒮ℒ 12) ↔
      ModularForm.IsCuspForm (f - g)) ∧
    (ModularForm.IsCuspForm (f - g) ↔
      (UpperHalfPlane.qExpansion 1 f).coeff 0 = (UpperHalfPlane.qExpansion 1 g).coeff 0) := by
  constructor
  · constructor
    · rintro ⟨c, hc⟩
      have hmul := directSum_of_mul_of_eq (sub_add_cancel k 12) c
        (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
      rw [hmul] at hc
      have hfg : f - g = ModularForm.mcast (sub_add_cancel k 12)
          (c.mul (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) := by
        have hval := congrArg (fun y : ⨁ n : ℤ, ModularForm 𝒮ℒ n => y k) hc
        simpa using hval
      refine ⟨CuspForm.ofMulDiscriminant c, ?_⟩
      rw [hfg]
      ext z
      change (CuspForm.ofMulDiscriminant c) z =
        c z * (CuspForm.discriminant : ModularForm 𝒮ℒ 12) z
      rw [CuspForm.ofMulDiscriminant_apply, mul_comm]
      rfl
    · rintro ⟨u, hu⟩
      refine ⟨CuspForm.discriminantEquiv u, ?_⟩
      have hmul := directSum_of_mul_of_eq (sub_add_cancel k 12)
        (CuspForm.discriminantEquiv u) (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
      rw [hmul]
      congr 1
      rw [← hu]
      ext z
      change u z = (CuspForm.discriminantEquiv u) z * ModularForm.discriminant z
      rw [mul_comm, ModularForm.discriminant_mul_discriminantEquiv_apply]
  · rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g, map_sub, sub_eq_zero]

private theorem weight12_congruences :
    CongModForm
      (ModularForm.mcast (by decide : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3))
      (ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 6 = 12) (ModularForm.E₆.pow 2))
      (CuspForm.discriminant : ModularForm 𝒮ℒ 12) ∧
    CongModForm
      ((1728 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12))
      (-(ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 6 = 12) (ModularForm.E₆.pow 2)))
      ModularForm.E₄ ∧
    CongModForm
      ((1728 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12))
      (ModularForm.mcast (by decide : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3))
      ModularForm.E₆ := by
  have hrel :
      DirectSum.of (ModularForm 𝒮ℒ) 12
          ((1728 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) =
        DirectSum.of (ModularForm 𝒮ℒ) 12
            (ModularForm.mcast (by decide : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3)) -
          DirectSum.of (ModularForm 𝒮ℒ) 12
            (ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 6 = 12) (ModularForm.E₆.pow 2)) := by
    rw [← map_sub]
    congr 1
    ext z
    simp only [FunLike.coe_smul, FunLike.coe_sub, ModularForm.coe_mcast,
      ModularForm.coe_pow, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul]
    have hpt := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
    change (1728 : ℂ) * ModularForm.discriminant z = ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2
    rw [hpt]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨ModularForm.const (1728 : ℂ), ?_⟩
    rw [map_sub, ← hrel]
    have hmul := directSum_of_mul_of_eq (by decide : (12 : ℤ) - 12 + 12 = 12)
      (ModularForm.const (1728 : ℂ)) (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
    rw [hmul]
    congr 1
  · refine ⟨ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 4 = 12 - 4) (ModularForm.E₄.pow 2), ?_⟩
    rw [sub_neg_eq_add, map_add, hrel, sub_add_cancel]
    have hmul := directSum_of_mul_of_eq (by decide : (12 : ℤ) - 4 + 4 = 12)
      (ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 4 = 12 - 4) (ModularForm.E₄.pow 2))
      ModularForm.E₄
    rw [hmul]
    congr 1
  · refine ⟨ModularForm.mcast (by decide : (6 : ℤ) = 12 - 6) (-ModularForm.E₆), ?_⟩
    rw [map_sub, hrel]
    have hsimp :
        DirectSum.of (ModularForm 𝒮ℒ) 12
            (ModularForm.mcast (by decide : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3)) -
          DirectSum.of (ModularForm 𝒮ℒ) 12
            (ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 6 = 12) (ModularForm.E₆.pow 2)) -
          DirectSum.of (ModularForm 𝒮ℒ) 12
            (ModularForm.mcast (by decide : ((3 : ℕ) : ℤ) * 4 = 12) (ModularForm.E₄.pow 3)) =
        DirectSum.of (ModularForm 𝒮ℒ) 12
            (-(ModularForm.mcast (by decide : ((2 : ℕ) : ℤ) * 6 = 12) (ModularForm.E₆.pow 2))) := by
      rw [map_neg]
      abel
    rw [hsimp]
    have hmul := directSum_of_mul_of_eq (by decide : (12 : ℤ) - 6 + 6 = 12)
      (ModularForm.mcast (by decide : (6 : ℤ) = 12 - 6) (-ModularForm.E₆))
      ModularForm.E₆
    rw [hmul]
    congr 1
    ext z
    simp only [FunLike.coe_neg, ModularForm.coe_mcast, ModularForm.coe_mul,
      ModularForm.coe_pow, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    ring

private theorem inhomogeneous_ideal_contrast {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (k m : ℤ) (f : ModularForm Γ k) (h : ModularForm Γ m) :
    DirectSum.of (ModularForm Γ) k f * DirectSum.of (ModularForm Γ) m h -
      DirectSum.of (ModularForm Γ) k f ∈
      Ideal.span
        ({DirectSum.of (ModularForm Γ) m h - 1} : Set (⨁ n : ℤ, ModularForm Γ n)) := by
  rw [Ideal.mem_span_singleton]
  refine ⟨DirectSum.of (ModularForm Γ) k f, ?_⟩
  ring

private theorem main_proof : type_of% @OMA.S_mo_345761.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ _ k m h
    exact congModForm_algebra k m h
  · intro Γ _ k m f g h
    exact congModForm_iff_mem_span k m f g h
  · intro Γ _ k ℓ m hkl f g h
    exact cross_weight_mem_span_iff k ℓ m hkl f g h
  · intro k m hkm f g h
    exact low_weight_rigidity k m hkm f g h
  · intro k f g
    exact congMod_discriminant_iff k f g
  · exact weight12_congruences
  · intro Γ _ k m f h
    exact inhomogeneous_ideal_contrast k m f h

end OMA.P_mo_345761

theorem OMA.solution : type_of% @OMA.S_mo_345761.main :=
  OMA.P_mo_345761.main_proof
