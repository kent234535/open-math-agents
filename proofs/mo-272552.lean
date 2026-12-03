import OMAStatements.S_mo_272552

open Matrix OMA.S_mo_272552
open scoped BigOperators Matrix

private noncomputable def M₀ : Mat 3 := !![4, 1, 1; 1, 2, 1; 1, 1, 7]
private noncomputable def A : Mat 3 := !![5/6, 0, 1/6; 0, 2/3, 1/3; 1/6, 1/3, 1/2]
private noncomputable def B : Mat 3 := !![1/2, 1/6, 1/3; 1/6, 2/3, 1/6; 1/3, 1/6, 1/2]
private noncomputable def x : Fin 3 → ℝ := ![1, 0, 0]

private noncomputable def q (D : Mat 3) (a b c : ℝ) : ℝ :=
  ![a, b, c] ⬝ᵥ (D *ᵥ ![a, b, c])

private lemma pdFromCoords (D : Mat 3) (hs : D.IsHermitian)
    (hq : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 → 0 < q D a b c) : D.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro u hu
  have hrepr : (![u 0, u 1, u 2] : Fin 3 → ℝ) = u := by
    ext i
    fin_cases i <;> rfl
  have hn : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra! hn
    apply hu
    ext i
    fin_cases i
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2
  simpa only [q, hrepr, star_trivial] using hq _ _ _ hn

private lemma mPD : M₀.PosDef := by
  apply pdFromCoords
  · change M₀.conjTranspose = M₀
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro a b c hn
    have hq : q M₀ a b c = 3*a^2 + b^2 + 6*c^2 + (a+b+c)^2 := by
      simp [q, M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
    rw [hq]
    rcases hn with ha | hb | hc
    · nlinarith only [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg c, sq_nonneg (a+b+c)]
    · nlinarith only [sq_nonneg a, sq_pos_of_ne_zero hb, sq_nonneg c, sq_nonneg (a+b+c)]
    · nlinarith only [sq_nonneg a, sq_nonneg b, sq_pos_of_ne_zero hc, sq_nonneg (a+b+c)]

private lemma aPD : A.PosDef := by
  apply pdFromCoords
  · change A.conjTranspose = A
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro a b c hn
    have hq : q A a b c = (4*a^2 + 2*b^2 + (a+c)^2 + 2*(b+c)^2)/6 := by
      simp [q, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
    rw [hq]
    apply div_pos _ (by norm_num)
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hc := (hn.resolve_left (not_not_intro ha)).resolve_left (not_not_intro hb)
        rw [ha, hb]
        nlinarith only [sq_pos_of_ne_zero hc]
      · nlinarith only [sq_nonneg a, sq_pos_of_ne_zero hb, sq_nonneg (a+c), sq_nonneg (b+c)]
    · nlinarith only [sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg (a+c), sq_nonneg (b+c)]

private lemma bPD : B.PosDef := by
  apply pdFromCoords
  · change B.conjTranspose = B
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro a b c hn
    have hq : q B a b c = (2*b^2 + (a+b)^2 + 2*(a+c)^2 + (b+c)^2)/6 := by
      simp [q, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
    rw [hq]
    apply div_pos _ (by norm_num)
    have hsel : b ≠ 0 ∨ a+b ≠ 0 ∨ b+c ≠ 0 := by
      by_contra! h
      exact hn.elim (fun ha => ha (by linarith [h.1, h.2.1]))
        (fun hbc => hbc.elim (fun hb => hb h.1) (fun hc => hc (by linarith [h.1, h.2.2])))
    rcases hsel with hb | hab | hbc
    · nlinarith only [sq_pos_of_ne_zero hb, sq_nonneg (a+b), sq_nonneg (a+c), sq_nonneg (b+c)]
    · nlinarith only [sq_nonneg b, sq_pos_of_ne_zero hab, sq_nonneg (a+c), sq_nonneg (b+c)]
    · nlinarith only [sq_nonneg b, sq_nonneg (a+b), sq_nonneg (a+c), sq_pos_of_ne_zero hbc]

private lemma aFeasible (spd : Bool) : A ∈ feasible M₀ x spd := by
  refine ⟨?_, ?_, isUnit_iff_ne_zero.mpr ?_, fun _ => aPD, ![11/3, 1/6, 8/3], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · intro j
    fin_cases j <;> norm_num [A, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · norm_num [A, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ext i
    fin_cases i <;> norm_num [A, M₀, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma bFeasible (spd : Bool) : B ∈ feasible M₀ x spd := by
  refine ⟨?_, ?_, isUnit_iff_ne_zero.mpr ?_, fun _ => bPD, ![16/9, 1/9, 43/9], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · intro j
    fin_cases j <;> norm_num [B, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · norm_num [B, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · intro i
    fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · ext i
    fin_cases i <;> norm_num [B, M₀, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma midpointInfeasible (spd : Bool) :
    (1/2 : ℝ) • A + (1/2 : ℝ) • B ∉ feasible M₀ x spd := by
  rintro ⟨_, _, _, _, y, hy, hyEq⟩
  have h₀ := congrFun hyEq (0 : Fin 3)
  have h₁ := congrFun hyEq (1 : Fin 3)
  have h₂ := congrFun hyEq (2 : Fin 3)
  norm_num [A, B, M₀, x, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    at h₀ h₁ h₂
  linarith only [hy 1, h₀, h₁, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := by
  refine ⟨3, M₀, x, ?_, mPD, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M₀, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · intro i
    fin_cases i <;> norm_num [x, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · norm_num [x, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · intro spd E _ _ C f hC heq
    have hconv : Convex ℝ (feasible M₀ x spd) := heq ▸ (hC.affine_image f)
    exact midpointInfeasible spd
      (hconv (aFeasible spd) (bFeasible spd) (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
