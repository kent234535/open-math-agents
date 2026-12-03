import OMAStatements.S_mo_507706

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  classical
  have three : (3 : K) = 0 := CharP.ofNat_eq_zero K 3
  let value : Fin 3 → K := fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 2
  have value_zero : value 0 = 0 := by simp [value]
  have value_one : value 1 = 1 := by simp [value]
  have value_two : value 2 = 2 := by simp [value]
  have vertex (i : Fin 3) : value i ^ 3 - value i = 0 := by
    fin_cases i <;> simp [value] <;> linear_combination 2 * three
  have edge (i j : Fin 3) (hij : i ≠ j) :
      (value i - value j - 1) * (value i - value j - 2) = 0 := by
    have threeLabels : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases threeLabels i with rfl | rfl | rfl <;> rcases threeLabels j with rfl | rfl | rfl
    all_goals
      first
      | exact (hij rfl).elim
      | apply mul_eq_zero.mpr
        simp only [value_zero, value_one, value_two]
        first
        | left; ring; done
        | right; ring; done
        | left; linear_combination -three; done
        | right; linear_combination -three; done
  constructor
  · rintro ⟨x, hxEdge, hxVertex⟩
    have roots (v : V) : ∃ i, value i = x v := by
      have hroot := hxVertex v
      have hfact : x v * (x v - 1) * (x v - 2) = 0 := by
        linear_combination hroot + (x v - x v ^ 2) * three
      rcases mul_eq_zero.mp hfact with h | h
      · rcases mul_eq_zero.mp h with hz | ho
        · exact ⟨0, value_zero.trans hz.symm⟩
        · exact ⟨1, value_one.trans (sub_eq_zero.mp ho).symm⟩
      · exact ⟨2, value_two.trans (sub_eq_zero.mp h).symm⟩
    choose c hc using roots
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro u v huv hsame
    have hval : x u = x v := (hc u).symm.trans ((congrArg value hsame).trans (hc v))
    have he := hxEdge u v huv
    rw [hval, sub_self] at he
    have htwo : (2 : K) ≠ 0 := by
      intro hz
      have hone : (1 : K) = 0 := by linear_combination three - hz
      exact one_ne_zero hone
    exact (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr htwo))
      (by simpa only [zero_sub] using he)
  · rintro ⟨c⟩
    exact ⟨fun v => value (c v), fun u v huv => edge (c u) (c v) (c.valid huv),
      fun v => vertex (c v)⟩
