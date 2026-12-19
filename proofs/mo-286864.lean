import OMAStatements.S_mo_286864

open OMA.S_mo_286864

private def translate (x : D dualF2Alg) : D dualF2Alg :=
  (dualF2Alg.add x.1 (dualF2Alg.mul dualEps x.2), x.2)

private def translation : Auto dualF2Alg where
  f := translate
  inv := translate
  left := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  right := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  scalar := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  add := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases e <;> cases f <;> cases g <;> cases h <;> rfl
  mul := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_286864.main := by
  refine ⟨?_, ?_, ⟨translation, ?_⟩⟩
  · intro A g
    have h : times A (gen A) (gen A) = (A.zero, A.zero) := by
      have hz : A.mul A.zero A.zero = A.zero := by
        have he := A.left_distrib A.zero A.zero A.zero
        rw [A.zero_add, A.add_self] at he
        exact he
      unfold times gen
      simp only [hz, A.mul_comm A.zero A.one, A.add_self]
    have he := g.mul (gen A) (gen A)
    rw [h, g.scalar] at he
    exact congrArg Prod.fst he.symm
  · intro A B u g h hc
    have he := hc (gen A)
    unfold gen at he
    simp only [u.zero, u.one] at he
    exact congrArg Prod.fst he.symm
  · intro h
    have hn : true = false := congrArg DualF2.c1 h
    contradiction
