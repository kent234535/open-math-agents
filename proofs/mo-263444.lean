import OMAStatements.S_mo_263444

theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K instK instChar V q _hlin hker hq
  rintro ⟨f, hf, htwist⟩
  -- Factor f as coordinatewise Frobenius followed by an ordinary linear map.
  let b := Pi.basisFun K (Fin (p - 1))
  let g : V →ₗ[K] V := b.constr K (fun i => f (b i))
  let F : V → V := fun x i => x i ^ p
  have factor (x : V) : f x = g (F x) := by
    have expand : (∑ i, x i • b i) = x := by
      simpa only [b, Pi.basisFun_repr] using b.sum_repr x
    calc
      f x = f (∑ i, x i • b i) := congrArg f expand.symm
      _ = ∑ i, (x i ^ p) • f (b i) := by simp only [map_sum, htwist]
      _ = g (∑ i, x i ^ p • b i) := by
        simp only [map_sum, map_smul, g, Module.Basis.constr_basis]
      _ = g (F x) := by
        apply congrArg g
        simpa only [b, Pi.basisFun_repr, F] using b.sum_repr (F x)
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hf y
    exact ⟨F x, (factor x).symm.trans hx⟩
  have inj : Function.Injective g := LinearMap.injective_iff_surjective.mpr onto
  -- A preimage of each constant vector supplies a p-th root in K.
  let i : Fin (p - 1) := ⟨0, by omega⟩
  have everyPower (a : K) : ∃ t : K, t ^ p = a := by
    obtain ⟨x, hx⟩ := hf (g (fun _ => a))
    have heq : F x = fun _ => a := inj ((factor x).symm.trans hx)
    exact ⟨x i, congrFun heq i⟩
  -- Exactness would force q to vanish, although its image contains a unit vector.
  obtain ⟨a, ha⟩ := hq (fun _ => (1 : K))
  have hzero : q a = 0 := (hker a).mpr (everyPower a)
  exact (one_ne_zero : (1 : K) ≠ 0) (congrFun (ha.symm.trans hzero) i)
