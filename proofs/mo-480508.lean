import OMAStatements.S_mo_480508

open Matrix OMA.S_mo_480508
open scoped Kronecker

private theorem ad_det {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (g : (Matrix I I F)ˣ) : (adjoint g).det = 1 := by
  rw [adjoint, det_kronecker, det_transpose, ← mul_pow, ← det_mul, Units.inv_mul,
    det_one, one_pow]

private theorem ad_id {I F : Type} [Fintype I] [DecidableEq I] [Field F]
    (g : (Matrix I I F)ˣ) :
    adjoint g *ᵥ vec (1 : Matrix I I F) = vec (1 : Matrix I I F) := by
  rw [adjoint, kronecker_mulVec_vec, transpose_transpose, Matrix.mul_one, Units.mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O h0 h1 deg hd n hn g
  constructor
  · intro hs
    by_contra hn1
    let I := Fin n
    let a : I := ⟨0, hn⟩
    let B : Matrix (I × I) (Fin 1) K := Matrix.of fun p _ => if p.2 = p.1 then 1 else 0
    have hr : 1 < Fintype.card (Fin n × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.lt_of_lt_of_le (by omega : 1 < n) (Nat.le_mul_of_pos_right n hn)
    have hh := hs 1 (by decide) hr B (fun _ => 1) (by
      intro x
      let C : Matrix (I × I) (Fin 1) (L x) := Matrix.of fun p _ => if p.2 = p.1 then 1 else 0
      let D : Matrix (Fin 1) (I × I) (L x) := Matrix.of fun _ p => if p = (a,a) then 1 else 0
      refine ⟨C, D, ?_, ?_, ?_, ?_⟩
      · intro p j
        simp only [C, Matrix.of_apply]
        split <;> first | exact h0 x | exact h1 x
      · intro i p
        simp only [D, Matrix.of_apply]
        split <;> first | exact h0 x | exact h1 x
      · ext i j
        have hij := Subsingleton.elim i j
        rw [Matrix.mul_apply, Finset.sum_eq_single (a,a)]
        · simp [D, C, Matrix.one_apply, hij]
        · intro b _ hb
          simp [D, hb]
        · simp
      · rw [Units.val_one, Matrix.mul_one]
        ext p j
        change (adjoint (g x) *ᵥ vec (1 : Matrix I I (L x))) p = _
        rw [ad_id]
        simp [Matrix.vec, Matrix.one_apply, B, apply_ite (ι x)])
    simp [ad_det, hd] at hh
  · rintro rfl r hpos hlt
    simp at hlt
    omega
