import OMAStatements.S_mo_444617

namespace OMA.P_mo_444617

open Polynomial OMA.S_mo_444617

private noncomputable def p : ℂ[X] := X + X ^ 2
private noncomputable def q : ℂ[X] := X + C 2 * X ^ 2 + C 2 * X ^ 3 + X ^ 4

private theorem comp_eq : p.comp p = q := by
  simp only [p, q, add_comp, X_comp, pow_comp, C_ofNat]
  ring

private theorem coeff_p_one : p.coeff 1 = 1 := by
  norm_num [p, coeff_add, coeff_X, coeff_X_pow]

private theorem coeff_p_two : p.coeff 2 = 1 := by
  norm_num [p, coeff_add, coeff_X, coeff_X_pow]

private theorem coeff_p_support {n : ℕ} (hn : p.coeff n ≠ 0) : n = 1 ∨ n = 2 := by
  by_cases h₁ : n = 1
  · exact Or.inl h₁
  by_cases h₂ : n = 2
  · exact Or.inr h₂
  exact False.elim (hn (by simp [p, coeff_add, coeff_X, coeff_X_pow, Ne.symm h₁, h₂]))

private theorem coeff_q_two : q.coeff 2 = 2 := by
  norm_num [q, coeff_add, coeff_X, coeff_X_pow, coeff_C_mul]

private theorem coeff_q_values {n : ℕ} (hn : q.coeff n ≠ 0) :
    q.coeff n = 1 ∨ q.coeff n = 2 := by
  by_cases h₁ : n = 1
  · subst n
    left
    norm_num [q, coeff_add, coeff_X, coeff_X_pow, coeff_C_mul]
  by_cases h₂ : n = 2
  · subst n
    exact Or.inr coeff_q_two
  by_cases h₃ : n = 3
  · subst n
    right
    norm_num [q, coeff_add, coeff_X, coeff_X_pow, coeff_C_mul]
  by_cases h₄ : n = 4
  · subst n
    left
    norm_num [q, coeff_add, coeff_X, coeff_X_pow, coeff_C_mul]
  exact False.elim (hn (by
    simp [q, coeff_add, coeff_X, coeff_X_pow, coeff_C_mul, Ne.symm h₁, h₂, h₃, h₄]))

private theorem height_p (w : ℂ → ℝ) (x : ℝ) (hx : 0 ≤ x) :
    Height w p x (w 1 + 2 * x) := by
  refine ⟨⟨2, by simp [coeff_p_two], by simp [coeff_p_two]⟩, ?_⟩
  intro a ha
  rcases ha with ⟨n, hn, rfl⟩
  rcases coeff_p_support hn with (rfl | rfl)
  · rw [coeff_p_one]
    norm_num
    linarith
  · simp [coeff_p_two]

private theorem height_q (w : ℂ → ℝ) (hw : w 1 ≤ w 2) :
    Height w (p.comp p) 0 (w 2) := by
  rw [comp_eq]
  refine ⟨⟨2, by norm_num [coeff_q_two], by simp [coeff_q_two]⟩, ?_⟩
  intro a ha
  rcases ha with ⟨n, hn, rfl⟩
  rcases coeff_q_values hn with h | h
  · simpa [h] using hw
  · simp [h]

end OMA.P_mo_444617

open Polynomial OMA.S_mo_444617 OMA.P_mo_444617 in
theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  have hp₀ : p.coeff 0 = 0 := by norm_num [p, coeff_add, coeff_X, coeff_X_pow]
  refine ⟨p, p, hp₀, hp₀, ?_, ?_, ?_⟩
  · intro f hf n hn
    have h : f = p := by simpa using hf
    subst f
    rcases coeff_p_support hn with (rfl | rfl)
    · simp [coeff_p_one]
    · simp [coeff_p_two]
  · have hr : (1 : ℂ).re + 2 * (1 : ℝ) = 3 := by norm_num
    have htwo : (2 : ℂ).re = (2 : ℝ) := Complex.natCast_re 2
    refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
    · simpa using height_p Complex.re 0 le_rfl
    · simpa only [hr] using height_p Complex.re 1 (by norm_num)
    · simpa only [htwo] using height_q Complex.re (by norm_num [htwo])
  · let w : ℂ → ℝ := fun c => Real.log ‖c‖
    have h₁ : w 1 = 0 := by simp [w]
    have h₂ : w 2 = Real.log 2 := by
      simp [w]
    have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, ne_of_lt hl⟩
    · simpa [h₁] using height_p w 0 le_rfl
    · simpa [h₁] using height_p w 0 le_rfl
    · simpa [h₂] using height_q w (by simpa [h₁, h₂] using hl.le)
