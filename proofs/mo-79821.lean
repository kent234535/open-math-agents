import OMAStatements.S_mo_79821

namespace OMA.P_mo_79821

open OMA.S_mo_79821

/-! ### Part 0: Ring, `∗`-Algebra, and Linear Functional Helpers -/

private theorem ring_add_left_cancel {R : CommRingData} {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (fun u => R.add (R.neg a) u) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_sub_eq_zero {R : CommRingData} {a b : R.Carrier}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h1 := congrArg (fun u => R.add u b) h
  rw [R.add_assoc, R.add_comm (R.neg b) b, R.add_neg, R.add_zero, R.zero_add] at h1
  exact h1

private theorem ring_zero_mul {R : CommRingData} (a : R.Carrier) :
    R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, R.add_zero]
  exact ring_add_left_cancel h

private theorem ring_neg_eq_neg_one_mul {R : CommRingData} (a : R.Carrier) :
    R.neg a = R.mul (R.neg R.one) a := by
  have h0 : R.add (R.mul R.one a) (R.mul (R.neg R.one) a) = R.zero := by
    rw [← R.right_distrib, R.add_neg, ring_zero_mul]
  rw [R.one_mul] at h0
  have h : R.add a (R.mul (R.neg R.one) a) = R.add a (R.neg a) := by
    rw [h0, R.add_neg]
  exact (ring_add_left_cancel h).symm

private theorem alg_add_left_cancel {R : CommRingData} {M : StarAlg R} {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (fun u => M.add (M.neg x) u) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem alg_sub_eq_zero {R : CommRingData} {M : StarAlg R} {x y : M.Carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun u => M.add u y) h
  rw [M.add_assoc, M.add_comm (M.neg y) y, M.add_neg, M.add_zero, M.zero_add] at h1
  exact h1

private theorem alg_zero_smul {R : CommRingData} {M : StarAlg R} (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, M.add_zero]
  exact alg_add_left_cancel h

private theorem alg_neg_one_smul {R : CommRingData} {M : StarAlg R} (x : M.Carrier) :
    M.smul (R.neg R.one) x = M.neg x := by
  have h0 : M.add (M.smul R.one x) (M.smul (R.neg R.one) x) = M.zero := by
    rw [← M.add_smul, R.add_neg, alg_zero_smul]
  rw [M.one_smul] at h0
  have h : M.add x (M.smul (R.neg R.one) x) = M.add x (M.neg x) := by
    rw [h0, M.add_neg]
  exact alg_add_left_cancel h

private theorem alg_mul_neg {R : CommRingData} {M : StarAlg R} (x y : M.Carrier) :
    M.mul x (M.neg y) = M.neg (M.mul x y) := by
  rw [← alg_neg_one_smul y, M.smul_mul_right, alg_neg_one_smul]

private theorem func_map_neg {R : CommRingData} {M : StarAlg R} (φ : LinearFunc M) (x : M.Carrier) :
    φ.toFun (M.neg x) = R.neg (φ.toFun x) := by
  rw [← alg_neg_one_smul x, φ.map_smul, ← ring_neg_eq_neg_one_mul]

private theorem faithful_eq {R : CommRingData} {M : StarAlg R} {φ : LinearFunc M}
    (hφ : IsFaithful φ) {x₁ x₂ : M.Carrier}
    (h : ∀ y, φ.toFun (M.mul (M.star y) x₁) = φ.toFun (M.mul (M.star y) x₂)) :
    x₁ = x₂ := by
  apply alg_sub_eq_zero
  apply hφ
  intro y
  rw [M.left_distrib, alg_mul_neg, φ.map_add, func_map_neg, h y, R.add_neg]

private theorem faithfulOn_eq {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    {φ : LinearFunc M} (hφ : IsFaithfulOn A φ) {a₁ a₂ : M.Carrier}
    (ha₁ : A.mem a₁) (ha₂ : A.mem a₂)
    (h : ∀ b, A.mem b → φ.toFun (M.mul (M.star b) a₁) = φ.toFun (M.mul (M.star b) a₂)) :
    a₁ = a₂ := by
  apply alg_sub_eq_zero
  apply hφ _ (A.add_mem ha₁ (A.neg_mem ha₂))
  intro b hb
  rw [M.left_distrib, alg_mul_neg, φ.map_add, func_map_neg, h b hb, R.add_neg]

/-! ### Part 1: Takesaki Necessity, Uniqueness, and Centralizer Characterization -/

private theorem condExp_unique {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    {φ : LinearFunc M} (hφ : IsFaithful φ)
    (E₁ E₂ : CondExp M A) (h₁ : PreservesState E₁ φ) (h₂ : PreservesState E₂ φ) :
    ∀ x, E₁.toFun x = E₂.toFun x := by
  intro x
  apply faithful_eq hφ
  intro y
  have hA : A.mem (E₁.toFun (M.star y)) := E₁.range_mem (M.star y)
  have lhs_eq : φ.toFun (M.mul (M.star y) (E₁.toFun x)) =
      φ.toFun (M.mul (E₁.toFun (M.star y)) x) := by
    rw [← h₁ (M.mul (M.star y) (E₁.toFun x)),
        E₁.bimod_right (M.star y) (E₁.toFun x) (E₁.range_mem x),
        ← E₁.bimod_left (E₁.toFun (M.star y)) x hA, h₁]
  have rhs_eq : φ.toFun (M.mul (M.star y) (E₂.toFun x)) =
      φ.toFun (M.mul (E₁.toFun (M.star y)) x) := by
    rw [← h₁ (M.mul (M.star y) (E₂.toFun x)),
        E₁.bimod_right (M.star y) (E₂.toFun x) (E₂.range_mem x),
        ← E₂.bimod_left (E₁.toFun (M.star y)) x hA, h₂]
  rw [lhs_eq, rhs_eq]

private theorem condExp_mem_centralizer {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    (hAb : IsAbelianSub A) {φ : LinearFunc M}
    (E : CondExp M A) (hE : PreservesState E φ) :
    ∀ a, A.mem a → InCentralizer φ a := by
  intro a ha x
  rw [← hE (M.mul a x), E.bimod_left a x ha,
      hAb a (E.toFun x) ha (E.range_mem x),
      ← E.bimod_right x a ha, hE]

private theorem inCentralizer_iff_modAut_fix {R : CommRingData} {M : StarAlg R}
    {φ : LinearFunc M} (hφ : IsFaithful φ) (σ : ModularAut M φ) (a : M.Carrier) :
    InCentralizer φ a ↔ σ.toFun a = a := by
  constructor
  · intro hcent
    apply faithful_eq hφ
    intro y
    rw [← σ.kms a (M.star y), hcent (M.star y)]
  · intro hfix x
    rw [σ.kms a x, hfix]

private theorem condExp_comp_modAut {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    (hAb : IsAbelianSub A) {φ : LinearFunc M} (hφ : IsFaithful φ) (σ : ModularAut M φ)
    (E : CondExp M A) (hE : PreservesState E φ) :
    ∀ x, E.toFun (σ.toFun x) = E.toFun x := by
  intro x
  have hcent := condExp_mem_centralizer hAb E hE
  apply faithful_eq hφ
  intro y
  have hA : A.mem (E.toFun (M.star y)) := E.range_mem (M.star y)
  have h1 : φ.toFun (M.mul (M.star y) (E.toFun (σ.toFun x))) =
      φ.toFun (M.mul (E.toFun (M.star y)) (σ.toFun x)) := by
    rw [← hE (M.mul (M.star y) (E.toFun (σ.toFun x))),
        E.bimod_right (M.star y) (E.toFun (σ.toFun x)) (E.range_mem (σ.toFun x)),
        ← E.bimod_left (E.toFun (M.star y)) (σ.toFun x) hA, hE]
  have h2 : φ.toFun (M.mul (E.toFun (M.star y)) (σ.toFun x)) =
      φ.toFun (M.mul x (E.toFun (M.star y))) := (σ.kms x (E.toFun (M.star y))).symm
  have h3 : φ.toFun (M.mul x (E.toFun (M.star y))) =
      φ.toFun (M.mul (E.toFun (M.star y)) x) := (hcent (E.toFun (M.star y)) hA x).symm
  have h4 : φ.toFun (M.mul (E.toFun (M.star y)) x) =
      φ.toFun (M.mul (M.star y) (E.toFun x)) := by
    rw [← hE (M.mul (E.toFun (M.star y)) x),
        E.bimod_left (E.toFun (M.star y)) x hA,
        ← E.bimod_right (M.star y) (E.toFun x) (E.range_mem x), hE]
  rw [h1, h2, h3, h4]

private theorem pullback_state_exists {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    (hAb : IsAbelianSub A) (E : CondExp M A) (ψ : LinearFunc M)
    (hE : IsFaithfulCondExp E) (hψ : IsFaithfulOn A ψ) :
    ∃ φ : LinearFunc M,
      IsFaithful φ ∧ PreservesState E φ ∧ ∀ a, A.mem a → InCentralizer φ a := by
  let φ : LinearFunc M :=
    { toFun := fun x => ψ.toFun (E.toFun x)
      map_add := fun x y => by rw [E.map_add, ψ.map_add]
      map_smul := fun r x => by rw [E.map_smul, ψ.map_smul] }
  have hφ_pres : PreservesState E φ := fun x => by
    change ψ.toFun (E.toFun (E.toFun x)) = ψ.toFun (E.toFun x)
    rw [E.idemp (E.toFun x) (E.range_mem x)]
  have hφ_faith : IsFaithful φ := by
    intro x hx
    apply hE x
    intro z
    apply hψ (E.toFun (M.mul (M.star z) x)) (E.range_mem _)
    intro b hb
    have hsb : A.mem (M.star b) := A.star_mem hb
    have h1 : ψ.toFun (M.mul (M.star b) (E.toFun (M.mul (M.star z) x))) =
        ψ.toFun (E.toFun (M.mul (M.star (M.mul z b)) x)) := by
      rw [← E.bimod_left (M.star b) (M.mul (M.star z) x) hsb,
          ← M.mul_assoc, ← M.star_mul z b]
    rw [h1]
    exact hx (M.mul z b)
  exact ⟨φ, hφ_faith, hφ_pres, condExp_mem_centralizer hAb E hφ_pres⟩

private theorem pillar1_takesaki_necessity :
    ∀ (R : CommRingData) (M : StarAlg R) (A : SubStarAlg M), IsAbelianSub A →
      (∀ (φ : LinearFunc M), IsFaithful φ →
        (∀ E₁ E₂ : CondExp M A, PreservesState E₁ φ → PreservesState E₂ φ →
          ∀ x, E₁.toFun x = E₂.toFun x) ∧
        (∀ E : CondExp M A, PreservesState E φ →
          ∀ a, A.mem a → InCentralizer φ a) ∧
        (∀ σ : ModularAut M φ,
          (∀ a, InCentralizer φ a ↔ σ.toFun a = a) ∧
          (∀ E : CondExp M A, PreservesState E φ →
            (∀ a, A.mem a → σ.toFun a = a) ∧
            (∀ x, E.toFun (σ.toFun x) = E.toFun x)))) ∧
      (∀ (E : CondExp M A) (ψ : LinearFunc M),
        IsFaithfulCondExp E → IsFaithfulOn A ψ →
        ∃ φ : LinearFunc M,
          IsFaithful φ ∧ PreservesState E φ ∧ ∀ a, A.mem a → InCentralizer φ a) := by
  intro R M A hAb
  refine ⟨fun φ hφ => ⟨condExp_unique hφ, condExp_mem_centralizer hAb, fun σ => ?_⟩,
          fun E ψ hE hψ => pullback_state_exists hAb E ψ hE hψ⟩
  refine ⟨inCentralizer_iff_modAut_fix hφ σ, fun E hE => ⟨?_, condExp_comp_modAut hAb hφ σ E hE⟩⟩
  intro a ha
  exact (inCentralizer_iff_modAut_fix hφ σ a).1 (condExp_mem_centralizer hAb E hE a ha)

/-! ### Part 2: Type `II_1` Tracial Contrast -/

private theorem pillar2_tracial_contrast :
    ∀ (R : CommRingData) (M : StarAlg R) (τ : LinearFunc M),
      IsFaithful τ → IsTracial τ →
      (∀ σ : ModularAut M τ, ∀ x, σ.toFun x = x) ∧
      (∀ A : SubStarAlg M, IsMasa A → ∀ a, A.mem a → InCentralizer τ a) := by
  intro R M τ hτ htr
  refine ⟨fun σ x => (inCentralizer_iff_modAut_fix hτ σ x).1 (fun y => htr x y),
          fun A _ a _ x => htr a x⟩

/-! ### Part 3: Takesaki Sufficiency via `φ`-Orthogonal Projection -/

private theorem proj_orth_eq {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    {φ : LinearFunc M} (P : OrthProjData M A φ) (x b : M.Carrier) (hb : A.mem b) :
    φ.toFun (M.mul (M.star b) (P.proj x)) = φ.toFun (M.mul (M.star b) x) := by
  have h := P.orth x b hb
  rw [M.left_distrib, alg_mul_neg, φ.map_add, func_map_neg] at h
  exact (ring_sub_eq_zero h).symm

private theorem proj_unique_char {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    {φ : LinearFunc M} (hφA : IsFaithfulOn A φ) (P : OrthProjData M A φ)
    {x a : M.Carrier} (ha : A.mem a)
    (h : ∀ b, A.mem b → φ.toFun (M.mul (M.star b) a) = φ.toFun (M.mul (M.star b) x)) :
    P.proj x = a := by
  apply faithfulOn_eq hφA (P.proj_mem x) ha
  intro b hb
  rw [proj_orth_eq P x b hb, h b hb]

private theorem pillar3_takesaki_sufficiency :
    ∀ (R : CommRingData) (M : StarAlg R) (A : SubStarAlg M) (φ : LinearFunc M),
      IsAbelianSub A → IsFaithful φ → IsFaithfulOn A φ → IsHermitian φ →
      (∀ a, A.mem a → InCentralizer φ a) →
      ∀ P : OrthProjData M A φ,
        ∃ E : CondExp M A,
          PreservesState E φ ∧ (∀ x, E.toFun x = P.proj x) ∧
          (∀ E' : CondExp M A, PreservesState E' φ → ∀ x, E'.toFun x = E.toFun x) := by
  intro R M A φ _ hφ hφA hHerm hCent P
  let E : CondExp M A :=
    { toFun := P.proj
      map_add := fun x y => by
        apply proj_unique_char hφA P (A.add_mem (P.proj_mem x) (P.proj_mem y))
        intro b hb
        rw [M.left_distrib, M.left_distrib, φ.map_add, φ.map_add,
            proj_orth_eq P x b hb, proj_orth_eq P y b hb]
      map_smul := fun r x => by
        apply proj_unique_char hφA P (A.smul_mem r (P.proj_mem x))
        intro b hb
        rw [M.smul_mul_right, M.smul_mul_right, φ.map_smul, φ.map_smul,
            proj_orth_eq P x b hb]
      range_mem := P.proj_mem
      idemp := fun a ha => proj_unique_char hφA P ha (fun _ _ => rfl)
      bimod_left := fun a x ha => by
        apply proj_unique_char hφA P (A.mul_mem ha (P.proj_mem x))
        intro b hb
        have hba : A.mem (M.mul (M.star a) b) := A.mul_mem (A.star_mem ha) hb
        have hst : M.star (M.mul (M.star a) b) = M.mul (M.star b) a := by
          rw [M.star_mul, M.star_star]
        rw [← M.mul_assoc, ← M.mul_assoc, ← hst, proj_orth_eq P x _ hba]
      bimod_right := fun x a ha => by
        apply proj_unique_char hφA P (A.mul_mem (P.proj_mem x) ha)
        intro b hb
        have hba : A.mem (M.mul b (M.star a)) := A.mul_mem hb (A.star_mem ha)
        have hst : M.star (M.mul b (M.star a)) = M.mul a (M.star b) := by
          rw [M.star_mul, M.star_star]
        rw [← M.mul_assoc, ← M.mul_assoc,
            (hCent a ha (M.mul (M.star b) (P.proj x))).symm,
            (hCent a ha (M.mul (M.star b) x)).symm,
            ← M.mul_assoc, ← M.mul_assoc, ← hst, proj_orth_eq P x _ hba]
      preserves_star := fun x => by
        apply proj_unique_char hφA P (A.star_mem (P.proj_mem x))
        intro b hb
        have h1 : φ.toFun (M.mul (M.star b) (M.star (P.proj x))) =
            φ.toFun (M.mul (P.proj x) b) := by
          rw [← M.star_mul (P.proj x) b, hHerm]
        have h2 : φ.toFun (M.mul (P.proj x) b) =
            φ.toFun (M.mul (M.star (M.star b)) (P.proj x)) := by
          rw [M.star_star, (hCent b hb (P.proj x)).symm]
        have h3 : φ.toFun (M.mul (M.star (M.star b)) (P.proj x)) =
            φ.toFun (M.mul (M.star (M.star b)) x) := proj_orth_eq P x (M.star b) (A.star_mem hb)
        have h4 : φ.toFun (M.mul (M.star (M.star b)) x) =
            φ.toFun (M.mul (M.star b) (M.star x)) := by
          rw [M.star_star, hCent b hb x, ← hHerm (M.mul x b), M.star_mul]
        rw [h1, h2, h3, h4] }
  have hE_pres : PreservesState E φ := fun x => by
    have h := proj_orth_eq P x M.one A.one_mem
    rw [M.star_one, M.one_mul, M.one_mul] at h
    exact h
  exact ⟨E, hE_pres, fun _ => rfl, fun E' hE' => condExp_unique hφ E' E hE' hE_pres⟩

/-! ### Part 4: Concrete Non-Degenerate Realization on `M_2(ℚ)` -/

private theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  rw [Rat.add_def]
  decide

private theorem rat_half_mul_two : (1 / 2 : Rat) * 2 = 1 := by
  rw [Rat.mul_comm, Rat.div_def, Rat.one_mul]
  exact Rat.mul_inv_cancel 2 (by decide)

private theorem rat_third_mul_three : (1 / 3 : Rat) * 3 = 1 := by
  rw [Rat.mul_comm, Rat.div_def, Rat.one_mul]
  exact Rat.mul_inv_cancel 3 (by decide)

private theorem rat_two_thirds_mul_three : (2 / 3 : Rat) * 3 = 2 := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 3 (by decide), Rat.mul_one]

private theorem rat_half_ne_zero : (1 / 2 : Rat) ≠ 0 := by
  intro h
  have h1 := congrArg (fun u => u * (2 : Rat)) h
  rw [rat_half_mul_two, Rat.zero_mul] at h1
  exact (by decide : (1 : Rat) ≠ 0) h1

private theorem rat_third_ne_zero : (1 / 3 : Rat) ≠ 0 := by
  intro h
  have h1 := congrArg (fun u => u * (3 : Rat)) h
  rw [rat_third_mul_three, Rat.zero_mul] at h1
  exact (by decide : (1 : Rat) ≠ 0) h1

private theorem rat_two_thirds_ne_zero : (2 / 3 : Rat) ≠ 0 := by
  intro h
  have h1 := congrArg (fun u => u * (3 : Rat)) h
  rw [rat_two_thirds_mul_three, Rat.zero_mul] at h1
  exact (by decide : (2 : Rat) ≠ 0) h1

private theorem rat_third_ne_two_thirds : (1 / 3 : Rat) ≠ (2 / 3 : Rat) := by
  intro h
  have h1 := congrArg (fun u => u * (3 : Rat)) h
  rw [rat_third_mul_three, rat_two_thirds_mul_three] at h1
  exact (by decide : (1 : Rat) ≠ 2) h1

private theorem rat_half_ne_two : (1 / 2 : Rat) ≠ (2 : Rat) := by
  intro h
  have h1 := congrArg (fun u => u * (2 : Rat)) h
  rw [rat_half_mul_two] at h1
  have h22 : (2 : Rat) * 2 = 4 := by
    rw [Rat.mul_def]
    decide
  rw [h22] at h1
  exact (by decide : (1 : Rat) ≠ 4) h1

private theorem rat_half_double (t : Rat) : (1 / 2 : Rat) * (t + t) = t := by
  have ht : t + t = (2 : Rat) * t := by
    conv => lhs; rw [← Rat.one_mul t]
    rw [← Rat.add_mul, rat_one_add_one]
  rw [ht, ← Rat.mul_assoc, rat_half_mul_two, Rat.one_mul]

private theorem rat_eq_zero_of_mul_const {c x : Rat} (hc : c ≠ 0) (h : c * x = 0) : x = 0 := by
  have h1 := congrArg (fun u => c⁻¹ * u) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel c hc, Rat.one_mul, Rat.mul_zero] at h1
  exact h1

private theorem diagSub_isMasa : IsMasa diagSub := by
  refine ⟨fun a b ha hb => ?_, fun x hx => ?_⟩
  · cases a with | mk aa ab ac ad =>
    cases b with | mk ba bb bc bd =>
    simp only [diagSub] at ha hb
    simp only [mat2Alg, mat2Mul, ha.1, ha.2, hb.1, hb.2,
               Rat.mul_zero, Rat.zero_mul, Rat.add_zero, Rat.zero_add, Mat2.mk.injEq]
    exact ⟨Rat.mul_comm aa ba, trivial, trivial, Rat.mul_comm ad bd⟩
  · have hcomm := hx ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
    cases x with | mk xa xb xc xd =>
    have h1 := congrArg Mat2.b hcomm
    have h2 := congrArg Mat2.c hcomm
    simp only [mat2Alg, mat2Mul, Rat.one_mul, Rat.mul_one, Rat.zero_mul, Rat.mul_zero,
               Rat.add_zero] at h1 h2
    exact ⟨h1, h2.symm⟩

private theorem symOffSub_isMasa : IsMasa symOffSub := by
  refine ⟨fun a b ha hb => ?_, fun x hx => ?_⟩
  · cases a with | mk aa ab ac ad =>
    cases b with | mk ba bb bc bd =>
    simp only [symOffSub] at ha hb
    simp only [mat2Alg, mat2Mul, ha.1, ha.2, hb.1, hb.2, Mat2.mk.injEq]
    exact ⟨by rw [Rat.mul_comm ad bd, Rat.mul_comm ac bc],
           by rw [Rat.mul_comm ad bc, Rat.mul_comm ac bd, Rat.add_comm],
           by rw [Rat.mul_comm ac bd, Rat.mul_comm ad bc, Rat.add_comm],
           by rw [Rat.mul_comm ac bc, Rat.mul_comm ad bd]⟩
  · have hcomm := hx ⟨0, 1, 1, 0⟩ ⟨rfl, rfl⟩
    cases x with | mk xa xb xc xd =>
    have h1 := congrArg Mat2.a hcomm
    have h2 := congrArg Mat2.b hcomm
    simp only [mat2Alg, mat2Mul, Rat.one_mul, Rat.mul_one, Rat.zero_mul, Rat.mul_zero,
               Rat.add_zero, Rat.zero_add] at h1 h2
    exact ⟨h2.symm, h1.symm⟩

private theorem trState_faithful : IsFaithful trState := by
  intro x hx
  cases x with | mk xa xb xc xd =>
  have ha0 := hx ⟨1, 0, 0, 0⟩
  have hb0 := hx ⟨0, 0, 1, 0⟩
  have hc0 := hx ⟨0, 1, 0, 0⟩
  have hd0 := hx ⟨0, 0, 0, 1⟩
  simp only [trState, mat2Alg, mat2Star, mat2Mul, ratRing,
             Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add] at ha0 hb0 hc0 hd0
  have ha : xa = 0 := rat_eq_zero_of_mul_const rat_half_ne_zero ha0
  have hb : xb = 0 := rat_eq_zero_of_mul_const rat_half_ne_zero hc0
  have hc : xc = 0 := rat_eq_zero_of_mul_const rat_half_ne_zero hb0
  have hd : xd = 0 := rat_eq_zero_of_mul_const rat_half_ne_zero hd0
  simp [mat2Alg, mat2Zero, ha, hb, hc, hd]

private theorem trState_tracial : IsTracial trState := by
  intro x y
  cases x with | mk xa xb xc xd =>
  cases y with | mk ya yb yc yd =>
  simp only [trState, mat2Alg, mat2Mul]
  congr 1
  rw [Rat.mul_comm xa ya, Rat.mul_comm xb yc, Rat.mul_comm xc yb, Rat.mul_comm xd yd,
      Rat.add_assoc, ← Rat.add_assoc (yc * xb), Rat.add_comm (yc * xb), Rat.add_assoc, ← Rat.add_assoc]

private theorem powersState_faithful : IsFaithful powersState := by
  intro x hx
  cases x with | mk xa xb xc xd =>
  have ha0 := hx ⟨1, 0, 0, 0⟩
  have hb0 := hx ⟨0, 0, 1, 0⟩
  have hc0 := hx ⟨0, 1, 0, 0⟩
  have hd0 := hx ⟨0, 0, 0, 1⟩
  simp only [powersState, mat2Alg, mat2Star, mat2Mul, ratRing,
             Rat.one_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add] at ha0 hb0 hc0 hd0
  have ha : xa = 0 := rat_eq_zero_of_mul_const rat_third_ne_zero ha0
  have hb : xb = 0 := rat_eq_zero_of_mul_const rat_two_thirds_ne_zero hc0
  have hc : xc = 0 := rat_eq_zero_of_mul_const rat_third_ne_zero hb0
  have hd : xd = 0 := rat_eq_zero_of_mul_const rat_two_thirds_ne_zero hd0
  simp [mat2Alg, mat2Zero, ha, hb, hc, hd]

private theorem powersState_not_tracial : ¬ IsTracial powersState := by
  intro htr
  have h := htr ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  simp only [powersState, mat2Alg, mat2Mul, Rat.mul_zero,
             Rat.mul_one, Rat.add_zero, Rat.zero_add] at h
  exact rat_third_ne_two_thirds h

private def diagCondExp : CondExp mat2Alg diagSub where
  toFun := fun x => ⟨x.a, 0, 0, x.d⟩
  map_add := fun x y => by cases x; cases y; simp [mat2Alg, mat2Add, Rat.add_zero]
  map_smul := fun (r : Rat) x => by cases x; simp [mat2Alg, mat2Smul, Rat.mul_zero]
  range_mem := fun _ => ⟨rfl, rfl⟩
  idemp := fun a ha => by cases a; simp only [diagSub] at ha; simp only [ha.1, ha.2]; rfl
  bimod_left := fun a x ha => by
    cases a; cases x; simp only [diagSub] at ha
    simp [mat2Alg, mat2Mul, ha.1, ha.2, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  bimod_right := fun x a ha => by
    cases a; cases x; simp only [diagSub] at ha
    simp [mat2Alg, mat2Mul, ha.1, ha.2, Rat.zero_mul, Rat.mul_zero, Rat.add_zero, Rat.zero_add]
  preserves_star := fun x => by cases x; rfl

private theorem diagCondExp_faithful : IsFaithfulCondExp diagCondExp := by
  intro x hx
  cases x with | mk xa xb xc xd =>
  have ha := congrArg Mat2.a (hx ⟨1, 0, 0, 0⟩)
  have hb := congrArg Mat2.d (hx ⟨0, 1, 0, 0⟩)
  have hc := congrArg Mat2.a (hx ⟨0, 0, 1, 0⟩)
  have hd := congrArg Mat2.d (hx ⟨0, 0, 0, 1⟩)
  simp only [diagCondExp, mat2Alg, mat2Star, mat2Mul, mat2Zero,
             Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.zero_add] at ha hb hc hd
  simp [mat2Alg, mat2Zero, ha, hb, hc, hd]

private def symOffCondExp : CondExp mat2Alg symOffSub where
  toFun := fun x =>
    ⟨(1 / 2 : Rat) * (x.a + x.d), (1 / 2 : Rat) * (x.b + x.c),
     (1 / 2 : Rat) * (x.b + x.c), (1 / 2 : Rat) * (x.a + x.d)⟩
  map_add := fun x y => by
    cases x with | mk xa xb xc xd =>
    cases y with | mk ya yb yc yd =>
    have h4 : ∀ p q r s : Rat, (1 / 2 : Rat) * ((p + q) + (r + s)) =
        (1 / 2 : Rat) * (p + r) + (1 / 2 : Rat) * (q + s) := fun p q r s => by
      rw [← Rat.mul_add, Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r,
          Rat.add_assoc r q s, ← Rat.add_assoc]
    simp only [mat2Alg, mat2Add, Mat2.mk.injEq]
    exact ⟨h4 xa ya xd yd, h4 xb yb xc yc, h4 xb yb xc yc, h4 xa ya xd yd⟩
  map_smul := fun (r : Rat) x => by
    cases x with | mk xa xb xc xd =>
    have h : ∀ p q : Rat, (1 / 2 : Rat) * (r * p + r * q) = r * ((1 / 2 : Rat) * (p + q)) :=
      fun p q => by rw [← Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat) r, Rat.mul_assoc]
    simp only [mat2Alg, mat2Smul, Mat2.mk.injEq]
    exact ⟨h xa xd, h xb xc, h xb xc, h xa xd⟩
  range_mem := fun _ => ⟨rfl, rfl⟩
  idemp := fun a ha => by
    cases a with | mk aa ab ac ad =>
    simp only [symOffSub] at ha
    change Mat2.mk ((1 / 2 : Rat) * (aa + ad)) ((1 / 2 : Rat) * (ab + ac))
      ((1 / 2 : Rat) * (ab + ac)) ((1 / 2 : Rat) * (aa + ad)) = Mat2.mk aa ab ac ad
    rw [ha.1, ha.2, rat_half_double ad, rat_half_double ac]
  bimod_left := fun a x ha => by
    cases a with | mk aa ab ac ad =>
    cases x with | mk xa xb xc xd =>
    simp only [symOffSub] at ha
    have hlin : ∀ u v p q r s : Rat,
        (1 / 2 : Rat) * ((u * p + v * q) + (v * r + u * s)) =
        u * ((1 / 2 : Rat) * (p + s)) + v * ((1 / 2 : Rat) * (q + r)) := fun u v p q r s => by
      rw [← Rat.mul_assoc u (1 / 2 : Rat), Rat.mul_comm u (1 / 2 : Rat), Rat.mul_assoc (1 / 2 : Rat) u,
          ← Rat.mul_assoc v (1 / 2 : Rat), Rat.mul_comm v (1 / 2 : Rat), Rat.mul_assoc (1 / 2 : Rat) v,
          ← Rat.mul_add, Rat.mul_add u p s, Rat.mul_add v q r]
      congr 1
      rw [Rat.add_assoc, ← Rat.add_assoc (v * q), Rat.add_comm (v * q) (v * r),
          Rat.add_assoc (v * r), Rat.add_comm (v * q) (u * s), ← Rat.add_assoc (v * r),
          Rat.add_comm (v * r) (u * s), Rat.add_assoc (u * s), ← Rat.add_assoc]
    have hdiag : (1 / 2 : Rat) * ((ad * xa + ac * xc) + (ac * xb + ad * xd)) =
        ad * ((1 / 2 : Rat) * (xa + xd)) + ac * ((1 / 2 : Rat) * (xb + xc)) := by
      rw [hlin ad ac xa xc xb xd, Rat.add_comm xc xb]
    have hoff : (1 / 2 : Rat) * ((ad * xb + ac * xd) + (ac * xa + ad * xc)) =
        ad * ((1 / 2 : Rat) * (xb + xc)) + ac * ((1 / 2 : Rat) * (xa + xd)) := by
      rw [hlin ad ac xb xd xa xc, Rat.add_comm xd xa]
    simp only [mat2Alg, mat2Mul, ha.1, ha.2, Mat2.mk.injEq]
    exact ⟨hdiag, hoff,
           by rw [hoff, Rat.add_comm],
           by rw [hdiag, Rat.add_comm]⟩
  bimod_right := fun x a ha => by
    cases a with | mk aa ab ac ad =>
    cases x with | mk xa xb xc xd =>
    simp only [symOffSub] at ha
    have hlin : ∀ u v p q r s : Rat,
        (1 / 2 : Rat) * ((p * u + q * v) + (r * v + s * u)) =
        (1 / 2 : Rat) * (p + s) * u + (1 / 2 : Rat) * (q + r) * v := fun u v p q r s => by
      rw [Rat.mul_assoc (1 / 2 : Rat), Rat.mul_assoc (1 / 2 : Rat), ← Rat.mul_add,
          Rat.add_mul p s u, Rat.add_mul q r v]
      congr 1
      rw [Rat.add_assoc, ← Rat.add_assoc (q * v), Rat.add_comm (q * v) (r * v),
          Rat.add_assoc (r * v), Rat.add_comm (q * v) (s * u), ← Rat.add_assoc (r * v),
          Rat.add_comm (r * v) (s * u), Rat.add_assoc (s * u), ← Rat.add_assoc]
    have hdiag : (1 / 2 : Rat) * ((xa * ad + xb * ac) + (xc * ac + xd * ad)) =
        (1 / 2 : Rat) * (xa + xd) * ad + (1 / 2 : Rat) * (xb + xc) * ac :=
      hlin ad ac xa xb xc xd
    have hoff : (1 / 2 : Rat) * ((xa * ac + xb * ad) + (xc * ad + xd * ac)) =
        (1 / 2 : Rat) * (xa + xd) * ac + (1 / 2 : Rat) * (xb + xc) * ad :=
      hlin ac ad xa xb xc xd
    simp only [mat2Alg, mat2Mul, ha.1, ha.2, Mat2.mk.injEq]
    exact ⟨hdiag, hoff,
           by rw [hoff, Rat.add_comm],
           by rw [hdiag, Rat.add_comm]⟩
  preserves_star := fun x => by
    cases x
    simp [mat2Alg, mat2Star, Rat.add_comm]

private theorem symOffCondExp_preserves_tr : PreservesState symOffCondExp trState := by
  intro x
  cases x with | mk xa xb xc xd =>
  change (1 / 2 : Rat) * ((1 / 2 : Rat) * (xa + xd) + (1 / 2 : Rat) * (xa + xd)) =
    (1 / 2 : Rat) * (xa + xd)
  exact rat_half_double ((1 / 2 : Rat) * (xa + xd))

private theorem symOffSub_not_modAut_inv :
    ∃ a, symOffSub.mem a ∧ ¬ symOffSub.mem (powersModAut.toFun a) := by
  refine ⟨⟨0, 1, 1, 0⟩, ⟨rfl, rfl⟩, fun h => ?_⟩
  have h2 := h.2
  simp only [powersModAut, Rat.mul_one] at h2
  exact rat_half_ne_two h2

private theorem symOffSub_no_powers_condExp :
    ¬ (∃ E : CondExp mat2Alg symOffSub, PreservesState E powersState) := by
  rintro ⟨E, hE⟩
  have hcent := condExp_mem_centralizer symOffSub_isMasa.1 E hE ⟨0, 1, 1, 0⟩ ⟨rfl, rfl⟩
  have h := hcent ⟨0, 1, 0, 0⟩
  simp only [powersState, mat2Alg, mat2Mul, Rat.mul_zero,
             Rat.mul_one, Rat.add_zero, Rat.zero_add] at h
  exact rat_third_ne_two_thirds h.symm

private theorem pillar4_concrete :
    IsMasa diagSub ∧ IsMasa symOffSub ∧
    IsFaithful trState ∧ IsTracial trState ∧
    (∃ E : CondExp mat2Alg diagSub, PreservesState E trState) ∧
    (∃ E : CondExp mat2Alg symOffSub, PreservesState E trState) ∧
    IsFaithful powersState ∧ ¬ IsTracial powersState ∧
    (∀ a, diagSub.mem a → InCentralizer powersState a) ∧
    (∃ E : CondExp mat2Alg diagSub, IsFaithfulCondExp E ∧ PreservesState E powersState) ∧
    (∃ a, symOffSub.mem a ∧ ¬ symOffSub.mem (powersModAut.toFun a)) ∧
    ¬ (∃ E : CondExp mat2Alg symOffSub, PreservesState E powersState) :=
  ⟨diagSub_isMasa,
   symOffSub_isMasa,
   trState_faithful,
   trState_tracial,
   ⟨diagCondExp, fun _ => rfl⟩,
   ⟨symOffCondExp, symOffCondExp_preserves_tr⟩,
   powersState_faithful,
   powersState_not_tracial,
   condExp_mem_centralizer diagSub_isMasa.1 diagCondExp (fun _ => rfl),
   ⟨diagCondExp, diagCondExp_faithful, fun _ => rfl⟩,
   symOffSub_not_modAut_inv,
   symOffSub_no_powers_condExp⟩

end OMA.P_mo_79821

theorem OMA.solution : type_of% @OMA.S_mo_79821.main :=
  ⟨OMA.P_mo_79821.pillar1_takesaki_necessity,
   OMA.P_mo_79821.pillar2_tracial_contrast,
   OMA.P_mo_79821.pillar3_takesaki_sufficiency,
   OMA.P_mo_79821.pillar4_concrete⟩
