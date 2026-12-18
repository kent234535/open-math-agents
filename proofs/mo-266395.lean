import OMAStatements.S_mo_266395

namespace OMA.S_mo_266395

private abbrev K4 := ℤˣ × ℤˣ

private noncomputable def negOne : Circle :=
  ⟨-1, by show (-1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1; simp⟩

private noncomputable def k4Cocycle (a b : K4) : Circle :=
  if a.1 = -1 ∧ b.2 = -1 then negOne else 1

private theorem negOne_mul_negOne : negOne * negOne = 1 := by
  ext
  change ((-1 : ℂ) * (-1 : ℂ)) = (1 : ℂ)
  norm_num

private theorem negOne_ne_one : negOne ≠ 1 := by
  intro h
  have hc : (-1 : ℂ) = (1 : ℂ) := congrArg Subtype.val h
  norm_num at hc

private theorem k4Cocycle_isCocycle2 : IsCocycle2 K4 k4Cocycle := by
  intro a b d
  rcases Int.units_eq_one_or a.1 with ha | ha <;>
    rcases Int.units_eq_one_or b.1 with hb1 | hb1 <;>
    rcases Int.units_eq_one_or b.2 with hb2 | hb2 <;>
    rcases Int.units_eq_one_or d.2 with hd | hd <;>
    simp [k4Cocycle, ha, hb1, hb2, hd, negOne_mul_negOne]

private theorem slant3_one_formula {G : Type*} [Group G]
    (ω : G → G → G → Circle) (hω : IsCocycle3 G ω) (a b : G) :
    slant3 (1 : G) ω a b =
      ω 1 1 (a * b) * (ω 1 1 a)⁻¹ * (ω (a * b) 1 1 * (ω b 1 1)⁻¹) *
        ((ω 1 1 b)⁻¹ * (ω a 1 1)⁻¹) := by
  have h1 : ω 1 a b = ω 1 1 (a * b) * (ω 1 1 a)⁻¹ := by
    have eq := hω 1 1 a b
    simp only [one_mul] at eq
    have hmul : ω 1 a b * ω 1 1 a = ω 1 1 (a * b) :=
      mul_left_cancel (a := ω 1 a b) (by rw [← mul_assoc]; exact eq)
    exact eq_mul_inv_of_mul_eq hmul
  have h2 : ω a 1 b = ω 1 1 b * ω a 1 1 := by
    have eq := hω a 1 1 b
    simp only [one_mul, mul_one] at eq
    exact mul_right_cancel (b := ω a 1 b) (by
      calc ω a 1 b * ω a 1 b = ω 1 1 b * ω a 1 b * ω a 1 1 := eq.symm
        _ = ω 1 1 b * ω a 1 1 * ω a 1 b := by ac_rfl)
  have h3 : ω a b 1 = ω (a * b) 1 1 * (ω b 1 1)⁻¹ := by
    have eq := hω a b 1 1
    simp only [mul_one] at eq
    have hmul : ω a b 1 * ω b 1 1 = ω (a * b) 1 1 :=
      mul_right_cancel (b := ω a b 1) (by
        calc ω a b 1 * ω b 1 1 * ω a b 1 = ω b 1 1 * ω a b 1 * ω a b 1 := by ac_rfl
          _ = ω (a * b) 1 1 * ω a b 1 := eq)
    exact eq_mul_inv_of_mul_eq hmul
  simp only [slant3, h1, h2, h3, div_eq_mul_inv, mul_inv]

private theorem slant3_one_symm {G : Type*} [CommGroup G]
    (ω : G → G → G → Circle) (hω : IsCocycle3 G ω) (a b : G) :
    slant3 (1 : G) ω a b = slant3 (1 : G) ω b a := by
  rw [slant3_one_formula ω hω a b, slant3_one_formula ω hω b a, mul_comm b a]
  ac_rfl

end OMA.S_mo_266395

theorem OMA.solution : type_of% @OMA.S_mo_266395.main := by
  refine ⟨OMA.S_mo_266395.K4, inferInstance, inferInstance, 1, OMA.S_mo_266395.k4Cocycle,
    Subgroup.one_mem _, OMA.S_mo_266395.k4Cocycle_isCocycle2, ?_, ?_⟩
  · intro a
    simp [OMA.S_mo_266395.slant2, OMA.S_mo_266395.k4Cocycle]
  · intro ω hω ⟨f, hf⟩
    let a : OMA.S_mo_266395.K4 := (-1, 1)
    let b : OMA.S_mo_266395.K4 := (1, -1)
    have hab := hf a b
    have hba := hf b a
    have hsymm := OMA.S_mo_266395.slant3_one_symm ω hω a b
    have hfab : f a * f b / f (a * b) = f b * f a / f (b * a) := by
      rw [mul_comm (f a) (f b), mul_comm a b]
    have hceq : OMA.S_mo_266395.k4Cocycle a b = OMA.S_mo_266395.k4Cocycle b a := by
      apply mul_right_cancel (b := f a * f b / f (a * b))
      rw [hab, hsymm, hfab, ← hba]
    have hca : OMA.S_mo_266395.k4Cocycle a b = OMA.S_mo_266395.negOne := by
      simp [OMA.S_mo_266395.k4Cocycle, a, b]
    have hcb : OMA.S_mo_266395.k4Cocycle b a = 1 := by
      simp [OMA.S_mo_266395.k4Cocycle, a, b]
    rw [hca, hcb] at hceq
    exact OMA.S_mo_266395.negOne_ne_one hceq
