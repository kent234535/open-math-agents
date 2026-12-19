import OMAStatements.S_mo_270481

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_270481.main := by
  classical
  intro K _ _ p _ _
  have finite_chart (A B : K[X]) :
      {x : K | B.eval (x^p) ≠ 0 ∧ A.eval (x^p) = x * B.eval (x^p)}.Finite := by
    by_contra h
    have hi : Set.Infinite {x : K | B.eval (x^p) ≠ 0 ∧ A.eval (x^p) = x * B.eval (x^p)} := h
    have eq : A.comp (X^p) = X * B.comp (X^p) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply hi.mono
      intro x hx
      change (A.comp (X^p)).eval x = (X * B.comp (X^p)).eval x
      simpa only [eval_mul, eval_comp, eval_pow, eval_X] using hx.2
    have deq := congrArg derivative eq
    have hzero : derivative (X^p : K[X]) = 0 := by
      rw [derivative_X_pow, CharP.cast_eq_zero K p, map_zero, zero_mul]
    have hb : (0 : K[X]) = B.comp (X^p) := by
      simpa only [derivative_comp, derivative_mul, hzero, derivative_X, zero_mul,
        one_mul, mul_zero, add_zero, zero_add] using deq
    obtain ⟨x, hx⟩ := hi.nonempty
    apply hx.1
    simpa only [eval_comp, eval_pow, eval_X, eval_zero] using
      congrArg (Polynomial.eval x) hb.symm
  refine ⟨⟨PerfectRing.bijective_frobenius, finite_chart, ?_⟩, ?_⟩
  · intro n A B
    have hf := Set.finite_iUnion (fun i : Fin n => finite_chart (A i) (B i))
    obtain ⟨x, hx⟩ := hf.exists_notMem
    refine ⟨x, ?_⟩
    intro i
    by_cases h : (B i).eval (x^p) = 0
    · exact Or.inl h
    · exact Or.inr (fun e => hx (Set.mem_iUnion.mpr ⟨i, h, e⟩))
  · intro hK
    obtain ⟨c,hc⟩ := exists_surjective_nat K
    refine ⟨c, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨i, hi⟩ := hc (a 0)
      exact ⟨i, hi.symm⟩
    · intro s
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (s.image c)
      exact ⟨fun _ => x, fun i hi he => hx (Finset.mem_image.mpr ⟨i,hi,he.symm⟩)⟩
    · refine ⟨fun _ => RatFunc.X, ?_⟩
      intro i he
      have tr : Transcendental K (RatFunc.X : RatFunc K) := RatFunc.transcendental_X
      change (RatFunc.X : RatFunc K) = algebraMap K (RatFunc K) (c i) at he
      rw [he] at tr
      exact tr (isAlgebraic_algebraMap (c i))
