import OMAStatements.S_mo_191050

open OMA.S_mo_191050

private def evaluation {n d : ℕ} (v : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun A := stressForm A v
  map_add' A B := by
    simp only [stressForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a A := by
    simp only [stressForm, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro c _
    ring

theorem OMA.solution : type_of% @OMA.S_mo_191050.main := by
  classical
  intro W _ _ s n d hs b V rigid L
  constructor
  · intro pointwise v vanish
    have zero : (evaluation v.val).comp L = 0 := by
      apply b.ext
      intro i
      change stressForm (L (b i)) v.val = 0
      exact vanish i
    obtain ⟨w, _, hRigid⟩ := pointwise v
    apply hRigid
    have h := DFunLike.congr_fun zero w
    change stressForm (L w) v.val = 0 at h
    exact h
  · intro test v
    by_cases hRigid : v.val ∈ rigid
    · refine ⟨0, ?_, fun _ => hRigid⟩
      simp [stressForm]
    · have hsome : ∃ i : Fin s, stressForm (L (b i)) v.val ≠ 0 := by
        by_contra h
        push Not at h
        exact hRigid (test v h)
      obtain ⟨i, hi⟩ := hsome
      rcases lt_or_gt_of_ne hi with hneg | hpos
      · have hp : 0 < stressForm (L (-b i)) v.val := by
          change 0 < ((evaluation v.val).comp L) (-b i)
          rw [map_neg]
          exact neg_pos.mpr hneg
        exact ⟨-b i, hp.le, fun h => (ne_of_gt hp h).elim⟩
      · exact ⟨b i, hpos.le, fun h => (ne_of_gt hpos h).elim⟩
