import OMAStatements.S_mo_483928

namespace OMA.P_mo_483928

open OMA.S_mo_483928

/-! ## 1. Abelian Group and Chain-Complex Foundations -/

private theorem ab_add_left_cancel (M : AbGroup) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem abHom_map_zero {M N : AbGroup} (f : AbHom M N) :
    f.toFun M.zero = N.zero := by
  apply ab_add_left_cancel N (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

private theorem chain_foundations (C D : ChainComplex) (φ : ChainMap C D) (k : Nat) :
    (∀ z : (C.obj (k + 1)).Carrier, IsBoundary C k z → IsCycle C k z) ∧
    (∀ z : (C.obj (k + 1)).Carrier, IsCycle C k z → IsCycle D k ((φ.f (k + 1)).toFun z)) ∧
    (∀ z : (C.obj (k + 1)).Carrier, IsBoundary C k z → IsBoundary D k ((φ.f (k + 1)).toFun z)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨w, hw⟩
    rw [← hw]
    exact C.d_comp_d k w
  · intro z hz
    change (D.d k).toFun ((φ.f (k + 1)).toFun z) = (D.obj k).zero
    rw [φ.comm k z, hz, abHom_map_zero]
  · rintro z ⟨w, hw⟩
    refine ⟨(φ.f (k + 2)).toFun w, ?_⟩
    rw [φ.comm (k + 1) w, hw]

/-! ## 2. Rational Vanishing (Positive Answer over `ℚ`) -/

private theorem rational_homology_vanishing (C D : ChainComplex) (φ : ChainMap C D) (k : Nat)
    (htf : IsTorsionFree (C.obj k)) (hzero : InducedHomologyZero φ k)
    (z : (C.obj (k + 1)).Carrier) (hrc : IsRationalCycle C k z) :
    IsRationalBoundary D k ((φ.f (k + 1)).toFun z) := by
  obtain ⟨m, hm, hmd⟩ := hrc
  have hcyc : IsCycle C k z := htf m hm ((C.d k).toFun z) hmd
  obtain ⟨w, hw⟩ := hzero z hcyc
  refine ⟨1, Nat.le_refl 1, w, ?_⟩
  change (D.d (k + 1)).toFun w = (D.obj (k + 1)).add (D.obj (k + 1)).zero ((φ.f (k + 1)).toFun z)
  rw [(D.obj (k + 1)).zero_add, hw]

/-! ## 3. Integral Counterexample `f : ℝP² → S²` (Zero on `H_{≥1}(−; ℤ)`, Isomorphism on `H_2(−; ℤ/2ℤ)`) -/

private theorem pinch_integral_zero (k : Nat) : InducedHomologyZero pinchIntMap k := by
  cases k with
  | zero =>
    intro _ _
    exact ⟨(0 : Int), rfl⟩
  | succ k =>
    cases k with
    | zero =>
      intro (z : Int) hz
      have hz' : z + z = 0 := hz
      have hz0 : z = 0 := by omega
      refine ⟨PUnit.unit, ?_⟩
      change (0 : Int) = z
      exact hz0.symm
    | succ k =>
      cases k with
      | zero => intro _ _; exact ⟨PUnit.unit, rfl⟩
      | succ k => intro _ _; exact ⟨PUnit.unit, rfl⟩

private theorem rp2_mod2_all_deg2_cycles (x : (rp2Mod2Chain.obj 2).Carrier) :
    IsCycle rp2Mod2Chain 1 x := by
  change z2Group.add x x = z2Group.zero
  apply Fin.ext
  show (x.val + x.val) % 2 = 0
  omega

private theorem pinch_mod2_counterexample :
    (∀ k : Nat, InducedHomologyZero pinchIntMap k) ∧
    (¬ InducedHomologyZero pinchMod2Map 1) ∧
    (let g : (rp2Mod2Chain.obj 2).Carrier := ⟨1, by decide⟩
     IsCycle rp2Mod2Chain 1 g ∧
     ¬ IsBoundary s2Mod2Chain 1 ((pinchMod2Map.f 2).toFun g)) ∧
    (∀ y : (s2Mod2Chain.obj 2).Carrier,
      ∃ x : (rp2Mod2Chain.obj 2).Carrier,
        IsCycle rp2Mod2Chain 1 x ∧ (pinchMod2Map.f 2).toFun x = y ∧
        ∀ x' : (rp2Mod2Chain.obj 2).Carrier, (pinchMod2Map.f 2).toFun x' = y → x' = x) := by
  let g : (rp2Mod2Chain.obj 2).Carrier := ⟨1, by decide⟩
  have hg_cyc : IsCycle rp2Mod2Chain 1 g := rp2_mod2_all_deg2_cycles g
  have hg_not_bd : ¬ IsBoundary s2Mod2Chain 1 ((pinchMod2Map.f 2).toFun g) := by
    rintro ⟨w, hw⟩
    change z2Group.zero = g at hw
    have hval : (0 : Nat) = 1 := congrArg Fin.val hw
    omega
  refine ⟨pinch_integral_zero, ?_, ⟨hg_cyc, hg_not_bd⟩, ?_⟩
  · intro hzero
    exact hg_not_bd (hzero g hg_cyc)
  · intro y
    exact ⟨y, rp2_mod2_all_deg2_cycles y, rfl, fun _ hx => hx⟩

/-! ## 4. AHSS Filtration-Jump Nilpotence and Non-Zero Single-Step Witness -/

private theorem iterEndo_lowers (A : FilteredAbGroup) (F : AbHom A.grp A.grp)
    (hlow : LowersFiltration A A F) :
    ∀ (k p : Nat) (x : A.grp.Carrier), A.mem (p + k) x → A.mem p (iterEndo F k x)
  | 0, _, _, hx => hx
  | k + 1, p, x, hx => by
    have h1 : A.mem (p + 1) (iterEndo F k x) :=
      iterEndo_lowers A F hlow k (p + 1) x (by
        have heq : (p + 1) + k = p + (k + 1) := by omega
        rw [heq]; exact hx)
    exact hlow p (iterEndo F k x) h1

private theorem filtration_nilpotence_and_jump :
    (∀ (A : FilteredAbGroup) (F : AbHom A.grp A.grp),
      LowersFiltration A A F →
      ∀ x : A.grp.Carrier, iterEndo F A.level x = A.grp.zero) ∧
    (∃ (A : FilteredAbGroup) (F : AbHom A.grp A.grp),
      A.level = 2 ∧
      LowersFiltration A A F ∧
      ∃ x : A.grp.Carrier, F.toFun x ≠ A.grp.zero) := by
  constructor
  · intro A F hlow x
    have h0 : A.mem 0 (iterEndo F A.level x) :=
      iterEndo_lowers A F hlow A.level 0 x (by rw [Nat.zero_add]; exact A.mem_top x)
    exact A.mem_bottom _ h0
  · let z4 : AbGroup := zmodAbGroup 4 (by decide)
    let A : FilteredAbGroup := {
      grp := z4
      level := 2
      mem := fun p x =>
        match p with
        | 0 => x = z4.zero
        | 1 => x.val % 2 = 0
        | _ + 2 => True
      mem_bottom := fun _ hx => hx
      mem_top := fun _ => trivial
    }
    let F : AbHom z4 z4 := {
      toFun := fun x => z4.add x x
      map_add := fun a b => by
        rw [z4.add_assoc, z4.add_assoc, ← z4.add_assoc b a b,
          z4.add_comm b a, z4.add_assoc a]
    }
    have hlow : LowersFiltration A A F := by
      intro p x hx
      cases p with
      | zero =>
        change z4.add x x = z4.zero
        apply Fin.ext
        show (x.val + x.val) % 4 = 0
        have heven : x.val % 2 = 0 := hx
        omega
      | succ p =>
        cases p with
        | zero =>
          show ((x.val + x.val) % 4) % 2 = 0
          omega
        | succ _ => trivial
    refine ⟨A, F, rfl, hlow, ⟨1, by decide⟩, ?_⟩
    intro heq
    have hval : (2 : Nat) = 0 := congrArg Fin.val heq
    omega

end OMA.P_mo_483928

theorem OMA.solution : type_of% @OMA.S_mo_483928.main :=
  ⟨OMA.P_mo_483928.chain_foundations,
   OMA.P_mo_483928.rational_homology_vanishing,
   OMA.P_mo_483928.pinch_mod2_counterexample,
   OMA.P_mo_483928.filtration_nilpotence_and_jump⟩
