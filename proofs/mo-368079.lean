import OMAStatements.S_mo_368079

namespace OMA.P_mo_368079

open OMA.S_mo_368079

/-! ## Part 1: Representable Smooth Surjective Presentation Is an Etale Epimorphism -/

private theorem presentation_etale_epi_aux (C : EtaleStackContext) (U : C.Sch.Obj)
    (x : C.StackVal U) :
    ∃ (U' : C.Sch.Obj) (g : C.Sch.Hom U' U) (u' : C.Sch.Hom U' C.X),
      C.Sch.IsEtale g ∧ C.Sch.IsSurj g ∧ C.Eqv (C.P U' u') (C.pull g x) := by
  rcases C.rep_smooth_surj U x with ⟨W, p1, p2, hsm, hsurj, hpb⟩
  rcases C.smooth_surj_etale_section p1 hsm hsurj with ⟨U', g, s, het, hgsurj, hsec⟩
  refine ⟨U', g, C.Sch.comp p2 s, het, hgsurj, ?_⟩
  have h1 : C.Eqv (C.P U' (C.Sch.comp p2 s)) (C.pull s (C.P W p2)) :=
    C.eqv_symm (C.P_nat s p2)
  have h2 : C.Eqv (C.pull s (C.P W p2)) (C.pull s (C.pull p1 x)) :=
    C.pull_eqv s hpb
  have h3 : C.Eqv (C.pull s (C.pull p1 x)) (C.pull (C.Sch.comp p1 s) x) :=
    C.pull_comp p1 s x
  have h4 : C.Eqv (C.pull (C.Sch.comp p1 s) x) (C.pull g x) := by
    rw [hsec]
    exact C.eqv_refl (C.pull g x)
  exact C.eqv_trans h1 (C.eqv_trans h2 (C.eqv_trans h3 h4))

private theorem part1_proof : part1_presentation_is_etale_epi :=
  fun C U x => presentation_etale_epi_aux C U x

/-! ## Part 2: Transverse Slice Pullback Yields an Etale-Local Section -/

private theorem part2_proof : part2_smooth_local_slice_gives_etale_section := by
  intro Sch D
  refine ⟨D.etale_base_change D.h_etale D.pb_comm, ?_⟩
  rw [← D.factor, Sch.assoc, D.pb_comm, ← Sch.assoc, D.sigma_sec, Sch.id_comp]

/-! ## Part 3: Concrete Non-Degenerate Etale Stack Model -/

/-- Finite discrete schemes (`Fin n`) with surjective maps as smooth/etale covers. -/
private def finSchemeCat : SchemeCat.{0} where
  Obj := Nat
  Hom m n := Fin m → Fin n
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  IsSmooth _ := True
  IsEtale _ := True
  IsSurj {m n} f := ∀ y : Fin n, ∃ x : Fin m, f x = y

/-- Concrete `EtaleStackContext` with `X = Fin 2` (2-element cover of the stack of
`Bool`-valued sections on `Fin n`, where `P : (Fin n → Fin 2) → (Fin n → Bool)` maps
`0 ↦ false, 1 ↦ true`). -/
private def concreteEtaleStack : EtaleStackContext where
  Sch := finSchemeCat
  X := (2 : Nat)
  StackVal n := Fin n → Bool
  Eqv x y := ∀ i, x i = y i
  eqv_refl _ _ := rfl
  eqv_symm h i := (h i).symm
  eqv_trans h1 h2 i := (h1 i).trans (h2 i)
  pull f x i := x (f i)
  pull_comp _ _ _ _ := rfl
  pull_eqv {V U} f {_ _} h i := h (f i)
  P _ u i := decide ((u i).val = 1)
  P_nat _ _ _ := rfl
  rep_smooth_surj n x := by
    refine ⟨n, fun i => i,
      fun i => if x i then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩,
      trivial, fun i => ⟨i, rfl⟩, fun i => ?_⟩
    exact Bool.casesOn (motive := fun b => decide ((if b = true then (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) else ⟨0, Nat.zero_lt_succ 1⟩).val = 1) = b) (x i) rfl rfl
  smooth_surj_etale_section {m n} p _ hsurj :=
    ⟨m, p, fun i => i, trivial, hsurj, rfl⟩

private theorem part3_proof : part3_concrete_etale_stack_model := by
  refine ⟨concreteEtaleStack, (1 : Nat), fun _ => true, fun _ => false, ?_,
    presentation_etale_epi_aux concreteEtaleStack (1 : Nat) (fun _ => true)⟩
  intro heq
  have h0 : true = false := heq ⟨0, Nat.zero_lt_succ 0⟩
  exact Bool.noConfusion h0

end OMA.P_mo_368079

theorem OMA.solution : type_of% @OMA.S_mo_368079.main :=
  ⟨OMA.P_mo_368079.part1_proof,
   OMA.P_mo_368079.part2_proof,
   OMA.P_mo_368079.part3_proof⟩
