import OMAStatements.S_mo_119582

/-!
# Proof of `mo-119582`: Enriques Involution on the Kummer K3 Surface of `ℂ² / (ℤ + iℤ)²`

We construct the explicit holomorphic affine automorphism
`φ(z₁, z₂) = (-z₁ + 1/2, z₂ + 1/2)` of `A = ℂ² / (ℤ + iℤ)²`, verify that it preserves
`Λ²`, commutes with `±1`, is an involution on `A`, acts with neither fixed points nor
anti-fixed points on `A` (hence induces a fixed-point-free involution on the entire
Kummer K3 resolution `Km(A) = Bl_{A[2]}(A) / ⟨±1⟩`), and has complex determinant
`det_ℂ L = -1` (hence acts anti-symplectically on `dz₁ ∧ dz₂`).
-/

namespace OMA.S_mo_119582

private lemma mem_gaussianLattice_re_int {z : ℂ} (hz : z ∈ gaussianLattice) :
    ∃ m : ℤ, z.re = m := by
  refine AddSubgroup.closure_induction
    (p := fun w _ ↦ ∃ m : ℤ, w.re = (m : ℝ)) ?_ ?_ ?_ ?_ hz
  · intro w hw
    rcases hw with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩
    exact ⟨mx + my, by simp [hmx, hmy]⟩
  · rintro x _ ⟨mx, hmx⟩
    exact ⟨-mx, by simp [hmx]⟩

private lemma half_not_mem_gaussianLattice : (1 / 2 : ℂ) ∉ gaussianLattice := by
  intro h
  rcases mem_gaussianLattice_re_int h with ⟨m, hm⟩
  have hre : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by simp
  rw [hre] at hm
  have h2 : (2 : ℝ) * (m : ℝ) = (1 : ℝ) := by
    rw [← hm]
    norm_num
  have h2z : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    exact h2
  have h2int : (2 * m : ℤ) = 1 := Int.cast_inj.mp h2z
  omega

private lemma one_mem_gaussianLattice : (1 : ℂ) ∈ gaussianLattice :=
  AddSubgroup.subset_closure (Or.inl rfl)

private def enriquesLinear : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun z := (-z.1, z.2)
  invFun z := (-z.1, z.2)
  map_add' z w := by
    ext
    · exact neg_add z.1 w.1
    · rfl
  map_smul' c z := by
    ext <;> simp
  left_inv z := by
    ext <;> simp
  right_inv z := by
    ext <;> simp

private noncomputable def enriquesAut : AffineAutA where
  linear := enriquesLinear
  preserves_lattice := by
    intro v
    change (v.1 ∈ gaussianLattice ∧ v.2 ∈ gaussianLattice) ↔
      (-v.1 ∈ gaussianLattice ∧ v.2 ∈ gaussianLattice)
    simp only [AddSubgroup.neg_mem_iff]
  trans := ((1 / 2 : ℂ), (1 / 2 : ℂ))

private lemma enriquesAut_toFun_mk (z : ℂ × ℂ) :
    enriquesAut.toFun (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (-z.1 + (1 / 2 : ℂ), z.2 + (1 / 2 : ℂ)) :=
  rfl

private lemma enriquesAut_comm (p : AbelianSurface) :
    enriquesAut.toFun (-p) = -enriquesAut.toFun p := by
  refine QuotientAddGroup.induction_on p (fun z ↦ ?_)
  change enriquesAut.toFun (QuotientAddGroup.mk (-z)) =
    QuotientAddGroup.mk (-(enriquesAut.linear z + enriquesAut.trans))
  rw [enriquesAut_toFun_mk, QuotientAddGroup.eq]
  have hdiff :
      -(-(-z).1 + (1 / 2 : ℂ), (-z).2 + (1 / 2 : ℂ)) + -(enriquesAut.linear z + enriquesAut.trans) =
        ((-1 : ℂ), (-1 : ℂ)) := by
    ext
    · simp only [Prod.fst_add, Prod.fst_neg, enriquesAut, enriquesLinear, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    · simp only [Prod.snd_add, Prod.snd_neg, enriquesAut, enriquesLinear, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
  rw [hdiff]
  exact ⟨AddSubgroup.neg_mem _ one_mem_gaussianLattice,
    AddSubgroup.neg_mem _ one_mem_gaussianLattice⟩

private lemma enriquesAut_inv (p : AbelianSurface) :
    enriquesAut.toFun (enriquesAut.toFun p) = p := by
  refine QuotientAddGroup.induction_on p (fun z ↦ ?_)
  rw [enriquesAut_toFun_mk, enriquesAut_toFun_mk, QuotientAddGroup.eq]
  have hdiff :
      -(-(-z.1 + (1 / 2 : ℂ)) + (1 / 2 : ℂ), z.2 + (1 / 2 : ℂ) + (1 / 2 : ℂ)) + z =
        ((0 : ℂ), (-1 : ℂ)) := by
    ext
    · simp only [Prod.fst_add, Prod.fst_neg]
      ring
    · simp only [Prod.snd_add, Prod.snd_neg]
      ring
  rw [hdiff]
  exact ⟨AddSubgroup.zero_mem _, AddSubgroup.neg_mem _ one_mem_gaussianLattice⟩

private lemma enriquesAut_ne_self (p : AbelianSurface) :
    enriquesAut.toFun p ≠ p := by
  refine QuotientAddGroup.induction_on p (fun z h ↦ ?_)
  rw [enriquesAut_toFun_mk, QuotientAddGroup.eq] at h
  have h2 : (-(z.2 + (1 / 2 : ℂ)) + z.2) ∈ gaussianLattice := h.2
  have hval : -(z.2 + (1 / 2 : ℂ)) + z.2 = -(1 / 2 : ℂ) := by ring
  rw [hval, AddSubgroup.neg_mem_iff] at h2
  exact half_not_mem_gaussianLattice h2

private lemma enriquesAut_ne_neg (p : AbelianSurface) :
    enriquesAut.toFun p ≠ -p := by
  refine QuotientAddGroup.induction_on p (fun z h ↦ ?_)
  change enriquesAut.toFun (QuotientAddGroup.mk z) = QuotientAddGroup.mk (-z) at h
  rw [enriquesAut_toFun_mk, QuotientAddGroup.eq] at h
  have h1 : (-(-z.1 + (1 / 2 : ℂ)) + (-z).1) ∈ gaussianLattice := h.1
  have hval : -(-z.1 + (1 / 2 : ℂ)) + (-z).1 = -(1 / 2 : ℂ) := by
    simp only [Prod.fst_neg]
    ring
  rw [hval, AddSubgroup.neg_mem_iff] at h1
  exact half_not_mem_gaussianLattice h1

private lemma enriquesLinear_det :
    LinearMap.det enriquesAut.linear.toLinearMap = (-1 : ℂ) := by
  have hprod : enriquesAut.linear.toLinearMap =
      (-LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    ext <;> rfl
  rw [hprod, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  let b : Module.Basis Unit ℂ ℂ := Module.Basis.singleton Unit ℂ
  rw [← LinearMap.det_toMatrix b, Matrix.det_unique]
  simp [b, LinearMap.toMatrix_apply]

end OMA.S_mo_119582

theorem OMA.solution : type_of% @OMA.S_mo_119582.main := by
  refine ⟨OMA.S_mo_119582.enriquesAut, OMA.S_mo_119582.enriquesAut_comm,
    OMA.S_mo_119582.enriquesAut_inv, ?_, ?_, OMA.S_mo_119582.enriquesLinear_det⟩
  · intro x
    rcases x with q | ⟨p, ℓ⟩
    · refine Quotient.inductionOn q (fun a ↦ ?_)
      dsimp only [OMA.S_mo_119582.AffineAutA.inducedOnKummer]
      congr 1
      apply Quotient.sound
      exact Or.inl (OMA.S_mo_119582.enriquesAut_inv a.1)
    · dsimp only [OMA.S_mo_119582.AffineAutA.inducedOnKummer]
      congr 1
      apply Prod.ext
      · exact Subtype.ext (OMA.S_mo_119582.enriquesAut_inv p.1)
      · have hcomp :
            OMA.S_mo_119582.enriquesAut.linear.toLinearMap.comp
              OMA.S_mo_119582.enriquesAut.linear.toLinearMap =
              (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) := by
          ext <;> simp [OMA.S_mo_119582.enriquesAut, OMA.S_mo_119582.enriquesLinear]
        have hmap := congrArg (fun f ↦ f ℓ)
          (Projectivization.map_comp
            OMA.S_mo_119582.enriquesAut.linear.toLinearMap
            OMA.S_mo_119582.enriquesAut.linear.injective
            OMA.S_mo_119582.enriquesAut.linear.toLinearMap
            OMA.S_mo_119582.enriquesAut.linear.injective)
        dsimp only [Function.comp_apply] at hmap
        rw [← hmap]
        have hmk : Projectivization.map
            (OMA.S_mo_119582.enriquesAut.linear.toLinearMap.comp
              OMA.S_mo_119582.enriquesAut.linear.toLinearMap)
            (OMA.S_mo_119582.enriquesAut.linear.injective.comp
              OMA.S_mo_119582.enriquesAut.linear.injective) ℓ =
            Projectivization.map (LinearMap.id : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
              (LinearEquiv.refl ℂ (ℂ × ℂ)).injective ℓ := by
          congr 1
        rw [hmk, Projectivization.map_id]
        rfl
  · intro x hx
    rcases x with q | ⟨p, ℓ⟩
    · refine Quotient.inductionOn q (fun a ha ↦ ?_) hx
      dsimp only [OMA.S_mo_119582.AffineAutA.inducedOnKummer] at ha
      have hq := Sum.inl.inj ha
      rcases Quotient.exact hq with h | h
      · exact OMA.S_mo_119582.enriquesAut_ne_self a.1 h
      · exact OMA.S_mo_119582.enriquesAut_ne_neg a.1 h
    · have hp := congrArg (fun z ↦ z.1.1) (Sum.inr.inj hx)
      exact OMA.S_mo_119582.enriquesAut_ne_self p.1 hp
