import OMAStatements.S_mo_332691

open OMA.S_mo_332691
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  classical
  intro k X _ _ x _ h
  obtain ⟨mX, mI, e, hu, hz, hn⟩ := h
  let _ : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := exists_ne (Path.Homotopic.Quotient.refl x)
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  let f : H0 k x x := fun q => if q = Path.Homotopic.Quotient.refl x then 1 else 0
  have hzero : pull p p.source.symm p.target.symm f = 0 := by
    funext q
    let seg : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
    rw [Subsingleton.elim q (Path.Homotopic.Quotient.mk seg)]
    change (if Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.refl x
      then (1 : k) else 0) = 0
    exact if_neg hc
  have hcomp := hn p f e
  rw [hu, hzero, hz] at hcomp
  have hv := congrFun hcomp (Path.Homotopic.Quotient.refl (0 : I))
  change (if Path.Homotopic.Quotient.mk ((Path.refl (0 : I) |>.map p.continuous).cast
    p.source.symm p.source.symm) = Path.Homotopic.Quotient.refl x then (1 : k) else 0) = 0 at hv
  have hr : ((Path.refl (0 : I)).map p.continuous).cast p.source.symm p.source.symm =
      Path.refl x := by
    ext t
    exact p.source
  rw [hr, Path.Homotopic.Quotient.refl, if_pos rfl] at hv
  exact one_ne_zero hv
