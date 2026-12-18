import OMAStatements.S_mo_360295

open OMA.S_mo_360295

private def commutatorPath : EdgeMap
  | 0 => FreeGroup.of false
  | 1 => FreeGroup.of true
  | 2 => (FreeGroup.of false)⁻¹
  | 3 => (FreeGroup.of true)⁻¹

private def primitive (w : Bool → ℤ) : Fin 4 → ℤ
  | 0 => 0
  | 1 => w false
  | 2 => w false + w true
  | 3 => w true

private def homotopy : (Bool → ℤ) →+ (Fin 4 → ℤ) where
  toFun := primitive
  map_zero' := by
    funext i
    have hv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hv with rfl | rfl | rfl | rfl <;> simp [primitive]
  map_add' := by
    intro a b
    funext i
    have hv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hv with rfl | rfl | rfl | rfl <;> simp [primitive]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_360295.main := by
  refine ⟨commutatorPath, fun _ => 1, homotopy, ?_, ?_, ?_⟩
  · intro c
    rw [map_zero]
    exact sub_self (fun _ : Fin 4 => c)
  · intro w
    funext i
    change pull₁ commutatorPath w i - pull₁ (fun _ => 1) w i =
      primitive w (i + 1) - primitive w i
    have hv : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hv with rfl | rfl | rfl | rfl <;> simp [pull₁, commutatorPath, primitive]
  · change ¬ IsConj (FreeGroup.of false * FreeGroup.of true *
      (FreeGroup.of false)⁻¹ * (FreeGroup.of true)⁻¹) (1 * 1 * 1 * 1)
    simp only [one_mul, isConj_one_left]
    intro eq
    let σ : Bool → Equiv.Perm (Fin 3) :=
      fun b => if b then Equiv.swap 1 2 else Equiv.swap 0 1
    have h := congrArg (FreeGroup.lift σ) eq
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, map_one] at h
    have hn : (σ false * σ true * (σ false)⁻¹ * (σ true)⁻¹) (0 : Fin 3) ≠ 0 := by unfold σ; decide
    exact hn (congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h)
