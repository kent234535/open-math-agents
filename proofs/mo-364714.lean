import OMAStatements.S_mo_364714

open OMA.S_mo_364714 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  classical
  let f (i : Fin 3) : Polynomial ℝ :=
    C (e i 0) + C (e i 1) * X + C (e i 2) * X ^ 2
  have hfnz (i : Fin 3) : f i ≠ 0 := by
    intro hf
    have hzero := congrArg (fun p : Polynomial ℝ => p.eval 0) hf
    have hone := congrArg (fun p : Polynomial ℝ => p.eval 1) hf
    have hneg := congrArg (fun p : Polynomial ℝ => p.eval (-1)) hf
    simp [f] at hzero hone hneg
    have he₀ : e i 0 = 0 := by linarith
    have he₁ : e i 1 = 0 := by linarith
    have he₂ : e i 2 = 0 := by linarith
    simpa [dotProduct, Fin.sum_univ_three, he₀, he₁, he₂] using he i
  let F := f 0 * f 1 * f 2
  have hF : F ≠ 0 := mul_ne_zero (mul_ne_zero (hfnz 0) (hfnz 1)) (hfnz 2)
  obtain ⟨t, _, ht⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset
    F.roots.toFinset
  have hEval : F.eval t ≠ 0 := by
    intro h
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr h))
  have hEach (i : Fin 3) : (f i).eval t ≠ 0 := by
    have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    intro h
    apply hEval
    rcases cases i with rfl | rfl | rfl <;> simp [F, h]
  let z : Vec := ![1, t, t ^ 2]
  have hz : 0 < dotProduct z z := by
    norm_num [dotProduct, Fin.sum_univ_three, z]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  let r := Real.sqrt (dotProduct z z)
  have hr : r ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hsq : r ^ 2 = dotProduct z z := Real.sq_sqrt hz.le
  let u : Vec := fun i => z i / r
  have hunorm : dotProduct u u = 1 := by
    calc
      dotProduct u u = dotProduct z z / r ^ 2 := by
        simp [dotProduct, Fin.sum_univ_three, u]
        ring
      _ = 1 := by rw [hsq, div_self hz.ne']
  have hu (i : Fin 3) : dotProduct (e i) u ≠ 0 := by
    have h : dotProduct (e i) u = (f i).eval t / r := by
      simp [dotProduct, Fin.sum_univ_three, u, z, f]
      ring
    rw [h]
    exact div_ne_zero (hEach i) hr
  have hnegNorm : dotProduct (-u) (-u) = 1 := by
    simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hunorm
  have hneg (i : Fin 3) : dotProduct (e i) (-u) ≠ 0 := by
    have h : dotProduct (e i) (-u) = -dotProduct (e i) u := dotProduct_neg _ _
    rw [h]
    exact neg_ne_zero.mpr (hu i)
  refine ⟨fun _ => 0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun x : ℝ × Vec × Vec => x.2.1 0) heq
    have h' : (1 : ℝ) / r = -(1 / r) := by simpa [u, z] using h
    exact (div_ne_zero one_ne_zero hr) (by linarith)
  · simpa [IsSolution, hunorm] using hu
  · simpa [IsSolution, hnegNorm] using hneg
