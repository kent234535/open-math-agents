import OMAStatements.S_mo_495297

/-!
Disproof of `OMA.S_mo_495297.main`:
Take `p = X ^ 2 - 1 : ℚ[X]` (degree `2`) and basepoint `b = 0 : ℂ`.
The only finite critical value of `p` is `-1`, so `0 ∉ critVal p`.
The loop `γ(t) = exp(2πit) - 1` avoids `-1` and lifts along `p` to paths switching the two
points `1` and `-1` in `Fiber p 0`, producing a nontrivial element `σ ≠ 1` in
`monodromyGroup p 0`. Meanwhile `p` already splits over `ℚ` (its roots in `SplittingField p`
are `±1`), so `p.Gal` is trivial (`Subsingleton`), ruling out any group isomorphism
`monodromyGroup p 0 ≃* p.Gal`.
-/

namespace OMA.Proof_mo_495297

open Polynomial OMA.S_mo_495297

private noncomputable def pEx : ℚ[X] := X ^ 2 - 1

private theorem pc_pEx : pc pEx = X ^ 2 - 1 := by
  simp [pc, pEx]

private theorem eval_pc_pEx (w : ℂ) : (pc pEx).eval w = w ^ 2 - 1 := by
  rw [pc_pEx]
  simp

private theorem deg_pEx : 1 ≤ pEx.natDegree := by
  have hlt : (1 : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by simp
  have hdeg : pEx.natDegree = (X ^ 2 : ℚ[X]).natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt hlt
  simp [hdeg]

private theorem zero_not_mem_critVal : (0 : ℂ) ∉ critVal pEx := by
  rintro ⟨z, hz1, hz2⟩
  rw [pc_pEx] at hz1
  rw [eval_pc_pEx] at hz2
  have hz : z = 0 := by
    have : (2 : ℂ) * z = 0 := by simpa using hz1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [hz] at hz2
  norm_num at hz2

private theorem gal_pEx_subsingleton : Subsingleton pEx.Gal := by
  refine ⟨fun g h => ?_⟩
  suffices h1 : ∀ f : pEx.Gal, f = 1 by rw [h1 g, h1 h]
  intro f
  ext r
  have hr : r ∈ pEx.rootSet pEx.SplittingField := by assumption
  have haev : aeval r pEx = 0 := (mem_rootSet.mp hr).2
  have haev2 : aeval r (X ^ 2 - 1 : ℚ[X]) = 0 := haev
  simp only [map_sub, map_pow, aeval_X, map_one] at haev2
  have hr2 : (r - 1) * (r + 1) = 0 := by linear_combination haev2
  rcases mul_eq_zero.mp hr2 with hr1 | hr1
  · have h1 : r = 1 := sub_eq_zero.mp hr1
    simp [h1]
  · have h1 : r = -1 := eq_neg_of_add_eq_zero_left hr1
    simp [h1]

private noncomputable def negFiber : Equiv.Perm (Fiber pEx 0) where
  toFun z := ⟨-z.1, by
    have hz := z.2
    rw [eval_pc_pEx] at hz ⊢
    simpa using hz⟩
  invFun z := ⟨-z.1, by
    have hz := z.2
    rw [eval_pc_pEx] at hz ⊢
    simpa using hz⟩
  left_inv z := Subtype.ext (neg_neg z.1)
  right_inv z := Subtype.ext (neg_neg z.1)

private theorem negFiber_ne_one : negFiber ≠ 1 := by
  intro h
  let z1 : Fiber pEx 0 := ⟨1, by rw [eval_pc_pEx]; norm_num⟩
  have h1 : (negFiber z1).1 = ((1 : Equiv.Perm (Fiber pEx 0)) z1).1 :=
    congrArg Subtype.val (DFunLike.congr_fun h z1)
  simp [negFiber, z1] at h1
  norm_num at h1

private theorem negFiber_isMonodromy : IsMonodromy pEx 0 negFiber := by
  let γ : Path (0 : ℂ) 0 :=
    { toFun := fun t => Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) - 1
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Complex.exp_two_pi_mul_I] }
  refine ⟨γ, ?_, ?_⟩
  · intro t hmem
    obtain ⟨z, hz1, hz2⟩ := hmem
    rw [pc_pEx] at hz1
    rw [eval_pc_pEx] at hz2
    have hz : z = 0 := by
      have : (2 : ℂ) * z = 0 := by simpa using hz1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hz] at hz2
    have hγ : γ t = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) - 1 := rfl
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) = 0 := by
      calc Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
          = (Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) - 1) + 1 := by ring
        _ = γ t + 1 := by rw [← hγ]
        _ = (0 ^ 2 - 1) + 1 := by rw [← hz2]
        _ = 0 := by ring
    exact Complex.exp_ne_zero _ h1
  · intro z
    let Γ : Path z.1 (negFiber z).1 :=
      { toFun := fun t => z.1 * Complex.exp (Real.pi * Complex.I * (t : ℝ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [negFiber, Complex.exp_pi_mul_I] }
    refine ⟨Γ, fun t => ?_⟩
    have hz0 := z.2
    rw [eval_pc_pEx] at hz0
    have hz : z.1 ^ 2 = 1 := sub_eq_zero.mp hz0
    rw [eval_pc_pEx]
    dsimp only [Γ, γ]
    calc (z.1 * Complex.exp (Real.pi * Complex.I * (t : ℝ))) ^ 2 - 1
        = z.1 ^ 2 * (Complex.exp (Real.pi * Complex.I * (t : ℝ)) *
            Complex.exp (Real.pi * Complex.I * (t : ℝ))) - 1 := by ring
      _ = 1 * Complex.exp (Real.pi * Complex.I * (t : ℝ) + Real.pi * Complex.I * (t : ℝ)) - 1 := by
            rw [hz, ← Complex.exp_add]
      _ = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) - 1 := by
            congr 2; ring

end OMA.Proof_mo_495297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297.main) := by
  intro hmain
  obtain ⟨e⟩ := hmain OMA.Proof_mo_495297.pEx OMA.Proof_mo_495297.deg_pEx 0
    OMA.Proof_mo_495297.zero_not_mem_critVal
  let σ : OMA.S_mo_495297.monodromyGroup OMA.Proof_mo_495297.pEx 0 :=
    ⟨OMA.Proof_mo_495297.negFiber, Subgroup.subset_closure OMA.Proof_mo_495297.negFiber_isMonodromy⟩
  have : Subsingleton OMA.Proof_mo_495297.pEx.Gal := OMA.Proof_mo_495297.gal_pEx_subsingleton
  have heq : e σ = e 1 := Subsingleton.elim _ _
  have hσ1 : σ = 1 := e.injective heq
  exact OMA.Proof_mo_495297.negFiber_ne_one (congrArg Subtype.val hσ1)
