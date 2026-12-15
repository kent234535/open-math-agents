import OMAStatements.S_mo_368909

namespace OMA.P_mo_368909

open OMA.S_mo_368909

section AbGrpHelpers

variable {G : Type} (g : AddAbGrp G)

private lemma add_zero (a : G) : g.add a g.zero = a := by
  rw [g.add_comm, g.zero_add]

private lemma add_neg_cancel (a : G) : g.add a (g.neg a) = g.zero := by
  rw [g.add_comm, g.neg_add_cancel]

private lemma add_left_cancel {a b c : G} (h : g.add a b = g.add a c) : b = c := by
  have h1 := congrArg (g.add (g.neg a)) h
  rw [← g.add_assoc, ← g.add_assoc, g.neg_add_cancel, g.zero_add, g.zero_add] at h1
  exact h1

private lemma add_right_cancel {a b c : G} (h : g.add a c = g.add b c) : a = b := by
  rw [g.add_comm a c, g.add_comm b c] at h
  exact add_left_cancel g h

private lemma eq_of_add_neg_eq_zero {a b : G} (h : g.add a (g.neg b) = g.zero) : a = b := by
  have h1 : g.add a (g.neg b) = g.add b (g.neg b) := by
    rw [h, add_neg_cancel]
  exact add_right_cancel g h1

private lemma eq_zero_of_add_eq_self {a b : G} (h : g.add a b = a) : b = g.zero := by
  have h1 : g.add a b = g.add a g.zero := by
    rw [h, add_zero]
  exact add_left_cancel g h1

private lemma neg_add (a b : G) : g.neg (g.add a b) = g.add (g.neg a) (g.neg b) := by
  have h : g.add (g.add a b) (g.neg (g.add a b)) =
      g.add (g.add a b) (g.add (g.neg a) (g.neg b)) := by
    rw [add_neg_cancel]
    calc
      g.zero = g.add g.zero g.zero := (g.zero_add g.zero).symm
      _ = g.add (g.add a (g.neg a)) (g.add b (g.neg b)) := by
            rw [add_neg_cancel, add_neg_cancel]
      _ = g.add a (g.add (g.neg a) (g.add b (g.neg b))) := by rw [g.add_assoc]
      _ = g.add a (g.add (g.add (g.neg a) b) (g.neg b)) := by rw [← g.add_assoc (g.neg a) b]
      _ = g.add a (g.add (g.add b (g.neg a)) (g.neg b)) := by rw [g.add_comm (g.neg a) b]
      _ = g.add a (g.add b (g.add (g.neg a) (g.neg b))) := by rw [g.add_assoc b (g.neg a)]
      _ = g.add (g.add a b) (g.add (g.neg a) (g.neg b)) := by rw [← g.add_assoc]
  exact add_left_cancel g h

private lemma add4_swap (a b c d : G) :
    g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
  calc
    g.add (g.add a b) (g.add c d)
        = g.add a (g.add b (g.add c d)) := by rw [g.add_assoc]
    _ = g.add a (g.add (g.add b c) d) := by rw [← g.add_assoc b c d]
    _ = g.add a (g.add (g.add c b) d) := by rw [g.add_comm b c]
    _ = g.add a (g.add c (g.add b d)) := by rw [g.add_assoc c b d]
    _ = g.add (g.add a c) (g.add b d) := by rw [← g.add_assoc]

private lemma add_neg_add_cancel (a b : G) : g.add b (g.add a (g.neg b)) = a := by
  calc
    g.add b (g.add a (g.neg b)) = g.add b (g.add (g.neg b) a) := by rw [g.add_comm a (g.neg b)]
    _ = g.add (g.add b (g.neg b)) a := by rw [← g.add_assoc]
    _ = a := by rw [add_neg_cancel, g.zero_add]

private lemma add_add_neg_cancel (a b : G) : g.add (g.add a b) (g.neg a) = b := by
  calc
    g.add (g.add a b) (g.neg a) = g.add (g.add b a) (g.neg a) := by rw [g.add_comm a b]
    _ = g.add b (g.add a (g.neg a)) := by rw [g.add_assoc]
    _ = b := by rw [add_neg_cancel, add_zero]

private lemma hom_map_zero {H : Type} {gH : AddAbGrp H} (f : AddHom g gH) :
    f.toFun g.zero = gH.zero := by
  have h : gH.add (f.toFun g.zero) (f.toFun g.zero) = gH.add (f.toFun g.zero) gH.zero := by
    rw [← f.map_add, g.zero_add, add_zero]
  exact add_left_cancel gH h

private lemma hom_map_neg {H : Type} {gH : AddAbGrp H} (f : AddHom g gH) (a : G) :
    f.toFun (g.neg a) = gH.neg (f.toFun a) := by
  have h : gH.add (f.toFun a) (f.toFun (g.neg a)) = gH.add (f.toFun a) (gH.neg (f.toFun a)) := by
    rw [← f.map_add, add_neg_cancel, hom_map_zero g f, add_neg_cancel]
  exact add_left_cancel gH h

private lemma hom_map_nsmul {H : Type} {gH : AddAbGrp H} (f : AddHom g gH) (n : Nat) (a : G) :
    f.toFun (nsmul g n a) = nsmul gH n (f.toFun a) := by
  induction n with
  | zero => exact hom_map_zero g f
  | succ k ih =>
    change f.toFun (g.add a (nsmul g k a)) = gH.add (f.toFun a) (nsmul gH k (f.toFun a))
    rw [f.map_add, ih]

end AbGrpHelpers

section MonodromyObstruction

variable (S : RelHomSeq)

private def varMap (Φ : UnipotentMonodromy S) : FactorHom S where
  hom := {
    toFun := fun z => S.gHrel.add (Φ.aut.toFun z) (S.gHrel.neg z)
    map_add := fun a b => by
      rw [Φ.aut.map_add, neg_add, add4_swap]
  }
  vanish_j := fun x => by
    dsimp only
    rw [Φ.fix_j, add_neg_cancel]
  land_ker_d := fun z => by
    dsimp only
    rw [S.d.map_add, hom_map_neg S.gHrel S.d, Φ.fix_d, add_neg_cancel]

private lemma factorHom_sq_zero (Δ : FactorHom S) (z : S.Hrel) :
    Δ.hom.toFun (Δ.hom.toFun z) = S.gHrel.zero := by
  rcases (S.exact_Hrel (Δ.hom.toFun z)).mp (Δ.land_ker_d z) with ⟨x, hx⟩
  rw [← hx, Δ.vanish_j]

private def fromVar (Δ : FactorHom S) : UnipotentMonodromy S where
  aut := {
    toFun := fun z => S.gHrel.add z (Δ.hom.toFun z)
    invFun := fun z => S.gHrel.add z (S.gHrel.neg (Δ.hom.toFun z))
    left_inv := fun z => by
      rw [Δ.hom.map_add, factorHom_sq_zero S Δ z, add_zero, S.gHrel.add_assoc,
          add_neg_cancel, add_zero]
    right_inv := fun z => by
      rw [Δ.hom.map_add, hom_map_neg S.gHrel Δ.hom, factorHom_sq_zero S Δ z]
      have hneg0 : S.gHrel.neg S.gHrel.zero = S.gHrel.zero := by
        have h : S.gHrel.add S.gHrel.zero (S.gHrel.neg S.gHrel.zero) =
            S.gHrel.add S.gHrel.zero S.gHrel.zero := by
          rw [add_neg_cancel, S.gHrel.zero_add]
        exact add_left_cancel S.gHrel h
      rw [hneg0, add_zero, S.gHrel.add_assoc, S.gHrel.neg_add_cancel, add_zero]
    map_add := fun a b => by
      rw [Δ.hom.map_add, add4_swap]
  }
  fix_j := fun x => by
    dsimp only
    rw [Δ.vanish_j, add_zero]
  fix_d := fun z => by
    dsimp only
    rw [S.d.map_add, Δ.land_ker_d, add_zero]

private lemma fromVar_varMap (Φ : UnipotentMonodromy S) (z : S.Hrel) :
    (fromVar S (varMap S Φ)).aut.toFun z = Φ.aut.toFun z :=
  add_neg_add_cancel S.gHrel (Φ.aut.toFun z) z

private lemma varMap_fromVar (Δ : FactorHom S) (z : S.Hrel) :
    (varMap S (fromVar S Δ)).hom.toFun z = Δ.hom.toFun z :=
  add_add_neg_cancel S.gHrel z (Δ.hom.toFun z)

private lemma varMap_comp (Φ Ψ : UnipotentMonodromy S) (z : S.Hrel) :
    S.gHrel.add (Φ.aut.toFun (Ψ.aut.toFun z)) (S.gHrel.neg z) =
      S.gHrel.add ((varMap S Φ).hom.toFun z) ((varMap S Ψ).hom.toFun z) := by
  have hΨ : Ψ.aut.toFun z = S.gHrel.add z ((varMap S Ψ).hom.toFun z) :=
    (fromVar_varMap S Ψ z).symm
  rcases (S.exact_Hrel ((varMap S Ψ).hom.toFun z)).mp ((varMap S Ψ).land_ker_d z) with ⟨x, hx⟩
  have hΦfix : Φ.aut.toFun ((varMap S Ψ).hom.toFun z) = (varMap S Ψ).hom.toFun z := by
    rw [← hx, Φ.fix_j]
  calc
    S.gHrel.add (Φ.aut.toFun (Ψ.aut.toFun z)) (S.gHrel.neg z)
        = S.gHrel.add (Φ.aut.toFun (S.gHrel.add z ((varMap S Ψ).hom.toFun z))) (S.gHrel.neg z) := by
            rw [hΨ]
    _ = S.gHrel.add (S.gHrel.add (Φ.aut.toFun z) (Φ.aut.toFun ((varMap S Ψ).hom.toFun z)))
          (S.gHrel.neg z) := by rw [Φ.aut.map_add]
    _ = S.gHrel.add (S.gHrel.add (Φ.aut.toFun z) ((varMap S Ψ).hom.toFun z))
          (S.gHrel.neg z) := by rw [hΦfix]
    _ = S.gHrel.add (S.gHrel.add (Φ.aut.toFun z) (S.gHrel.neg z))
          ((varMap S Ψ).hom.toFun z) := by
            rw [S.gHrel.add_assoc, S.gHrel.add_comm ((varMap S Ψ).hom.toFun z) (S.gHrel.neg z),
                ← S.gHrel.add_assoc]

private lemma varMap_sq_zero (Φ : UnipotentMonodromy S) (z : S.Hrel) :
    (varMap S Φ).hom.toFun ((varMap S Φ).hom.toFun z) = S.gHrel.zero :=
  factorHom_sq_zero S (varMap S Φ) z

private lemma iter_unipotent_formula (Φ : UnipotentMonodromy S) (n : Nat) (z : S.Hrel) :
    iter Φ.aut.toFun n z = S.gHrel.add z (nsmul S.gHrel n ((varMap S Φ).hom.toFun z)) := by
  induction n with
  | zero => exact (add_zero S.gHrel z).symm
  | succ k ih =>
    change Φ.aut.toFun (iter Φ.aut.toFun k z) =
      S.gHrel.add z (S.gHrel.add ((varMap S Φ).hom.toFun z)
        (nsmul S.gHrel k ((varMap S Φ).hom.toFun z)))
    rw [ih, Φ.aut.map_add]
    rcases (S.exact_Hrel ((varMap S Φ).hom.toFun z)).mp ((varMap S Φ).land_ker_d z) with ⟨x, hx⟩
    have hfix_nsmul : Φ.aut.toFun (nsmul S.gHrel k ((varMap S Φ).hom.toFun z)) =
        nsmul S.gHrel k ((varMap S Φ).hom.toFun z) := by
      rw [← hx, ← hom_map_nsmul S.gHX S.j k x, Φ.fix_j]
    rw [hfix_nsmul, ← fromVar_varMap S Φ z]
    exact S.gHrel.add_assoc z ((varMap S Φ).hom.toFun z)
      (nsmul S.gHrel k ((varMap S Φ).hom.toFun z))

private lemma necessary_rho_trivial (Φ : AddAut S.gHrel) (ρ : AddHom S.gHA1 S.gHA1)
    (hcompat : ∀ z : S.Hrel, S.d.toFun (Φ.toFun z) = ρ.toFun (S.d.toFun z))
    (htriv : ∀ z : S.Hrel, Φ.toFun z = z)
    (w : S.HA1) (hw : ∃ z : S.Hrel, S.d.toFun z = w) :
    ρ.toFun w = w := by
  rcases hw with ⟨z, rfl⟩
  rw [← hcompat z, htriv z]

private lemma trivial_of_inj_i' (Φ : AddAut S.gHrel)
    (hinj : ∀ w : S.HA1, S.i'.toFun w = S.gHX1.zero → w = S.gHA1.zero)
    (hfix_j : ∀ x : S.HX, Φ.toFun (S.j.toFun x) = S.j.toFun x)
    (z : S.Hrel) : Φ.toFun z = z := by
  have hi' : S.i'.toFun (S.d.toFun z) = S.gHX1.zero :=
    (S.exact_HA1 (S.d.toFun z)).mpr ⟨z, rfl⟩
  have hd0 : S.d.toFun z = S.gHA1.zero := hinj (S.d.toFun z) hi'
  rcases (S.exact_Hrel z).mp hd0 with ⟨x, hx⟩
  rw [← hx, hfix_j]

private lemma trivial_of_surj_i (Φ : AddAut S.gHrel)
    (hsurj : ∀ x : S.HX, ∃ a : S.HA, S.i.toFun a = x)
    (hfix_d : ∀ z : S.Hrel, S.d.toFun (Φ.toFun z) = S.d.toFun z)
    (z : S.Hrel) : Φ.toFun z = z := by
  have hd0 : S.d.toFun (S.gHrel.add (Φ.toFun z) (S.gHrel.neg z)) = S.gHA1.zero := by
    rw [S.d.map_add, hom_map_neg S.gHrel S.d, hfix_d, add_neg_cancel]
  rcases (S.exact_Hrel _).mp hd0 with ⟨x, hx⟩
  have hj0 : S.j.toFun x = S.gHrel.zero := (S.exact_HX x).mpr (hsurj x)
  rw [hj0] at hx
  exact eq_of_add_neg_eq_zero S.gHrel hx.symm

private lemma trivial_of_finite_order (Φ : UnipotentMonodromy S) (m : Nat)
    (hord : ∀ z : S.Hrel, iter Φ.aut.toFun m z = z)
    (htf : ∀ y : S.Hrel, (∃ x : S.HX, S.j.toFun x = y) →
      nsmul S.gHrel m y = S.gHrel.zero → y = S.gHrel.zero)
    (z : S.Hrel) : Φ.aut.toFun z = z := by
  have hit := iter_unipotent_formula S Φ m z
  rw [hord z] at hit
  have hns : nsmul S.gHrel m ((varMap S Φ).hom.toFun z) = S.gHrel.zero :=
    eq_zero_of_add_eq_self S.gHrel hit.symm
  have him : ∃ x : S.HX, S.j.toFun x = (varMap S Φ).hom.toFun z :=
    (S.exact_Hrel _).mp ((varMap S Φ).land_ker_d z)
  have hvar0 : (varMap S Φ).hom.toFun z = S.gHrel.zero := htf _ him hns
  exact eq_of_add_neg_eq_zero S.gHrel hvar0

private lemma trivial_of_torsion_imD (Φ : UnipotentMonodromy S)
    (htors : ∀ w : S.HA1, (∃ z : S.Hrel, S.d.toFun z = w) →
      ∃ m : Nat, m ≥ 1 ∧ nsmul S.gHA1 m w = S.gHA1.zero)
    (htf : ∀ (y : S.Hrel) (m : Nat), m ≥ 1 → (∃ x : S.HX, S.j.toFun x = y) →
      nsmul S.gHrel m y = S.gHrel.zero → y = S.gHrel.zero)
    (z : S.Hrel) : Φ.aut.toFun z = z := by
  rcases htors (S.d.toFun z) ⟨z, rfl⟩ with ⟨m, hm, hmw⟩
  have hd_ns : S.d.toFun (nsmul S.gHrel m z) = S.gHA1.zero := by
    rw [hom_map_nsmul S.gHrel S.d m z, hmw]
  rcases (S.exact_Hrel (nsmul S.gHrel m z)).mp hd_ns with ⟨x, hx⟩
  have hns_var : nsmul S.gHrel m ((varMap S Φ).hom.toFun z) = S.gHrel.zero := by
    rw [← hom_map_nsmul S.gHrel (varMap S Φ).hom m z, ← hx, (varMap S Φ).vanish_j]
  have him : ∃ x0 : S.HX, S.j.toFun x0 = (varMap S Φ).hom.toFun z :=
    (S.exact_Hrel _).mp ((varMap S Φ).land_ker_d z)
  have hvar0 : (varMap S Φ).hom.toFun z = S.gHrel.zero := htf _ m hm him hns_var
  exact eq_of_add_neg_eq_zero S.gHrel hvar0

end MonodromyObstruction

section SharpnessExample

private def unitAbGrp : AddAbGrp Unit where
  add := fun _ _ => ()
  zero := ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl

private def z2AbGrp : AddAbGrp Bool where
  add := xor
  zero := false
  neg := fun b => b
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  neg_add_cancel := fun a => by cases a <;> rfl

private def z2PairAbGrp : AddAbGrp (Bool × Bool) where
  add := fun p q => (xor p.1 q.1, xor p.2 q.2)
  zero := (false, false)
  neg := fun p => p
  add_assoc := fun a b c =>
    Prod.ext (z2AbGrp.add_assoc a.1 b.1 c.1) (z2AbGrp.add_assoc a.2 b.2 c.2)
  zero_add := fun a =>
    Prod.ext (z2AbGrp.zero_add a.1) (z2AbGrp.zero_add a.2)
  add_comm := fun a b =>
    Prod.ext (z2AbGrp.add_comm a.1 b.1) (z2AbGrp.add_comm a.2 b.2)
  neg_add_cancel := fun a =>
    Prod.ext (z2AbGrp.neg_add_cancel a.1) (z2AbGrp.neg_add_cancel a.2)

private def splitSeq : RelHomSeq where
  HA := Unit
  HX := Bool
  Hrel := Bool × Bool
  HA1 := Bool
  HX1 := Unit
  gHA := unitAbGrp
  gHX := z2AbGrp
  gHrel := z2PairAbGrp
  gHA1 := z2AbGrp
  gHX1 := unitAbGrp
  i := { toFun := fun _ => false, map_add := fun _ _ => rfl }
  j := { toFun := fun x => (x, false), map_add := fun _ _ => rfl }
  d := { toFun := fun p => p.2, map_add := fun _ _ => rfl }
  i' := { toFun := fun _ => (), map_add := fun _ _ => rfl }
  exact_HX := fun x => by
    constructor
    · intro h
      have h1 := congrArg Prod.fst h
      exact ⟨(), h1.symm⟩
    · rintro ⟨_, rfl⟩
      rfl
  exact_Hrel := fun z => by
    constructor
    · intro h
      exact ⟨z.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  exact_HA1 := fun w => by
    constructor
    · intro _
      exact ⟨(false, w), rfl⟩
    · intro _
      rfl

private def shearMonodromy : UnipotentMonodromy splitSeq where
  aut := {
    toFun := fun p => (xor p.1 p.2, p.2)
    invFun := fun p => (xor p.1 p.2, p.2)
    left_inv := fun p => by
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    right_inv := fun p => by
      rcases p with ⟨a, b⟩
      cases a <;> cases b <;> rfl
    map_add := fun a b => by
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  }
  fix_j := fun x => by cases x <;> rfl
  fix_d := fun _ => rfl

private lemma sharpness_witness :
    ∃ (S : RelHomSeq) (Φ : UnipotentMonodromy S), ¬ (∀ z : S.Hrel, Φ.aut.toFun z = z) := by
  refine ⟨splitSeq, shearMonodromy, ?_⟩
  intro h
  have h1 := congrArg Prod.fst (h (false, true))
  exact Bool.noConfusion h1

end SharpnessExample

end OMA.P_mo_368909

theorem OMA.solution : type_of% @OMA.S_mo_368909.main := by
  refine ⟨?_, OMA.P_mo_368909.sharpness_witness⟩
  intro S
  refine ⟨?_,
    OMA.P_mo_368909.necessary_rho_trivial S,
    OMA.P_mo_368909.trivial_of_inj_i' S,
    OMA.P_mo_368909.trivial_of_surj_i S,
    OMA.P_mo_368909.trivial_of_finite_order S,
    OMA.P_mo_368909.trivial_of_torsion_imD S⟩
  exact ⟨OMA.P_mo_368909.varMap S,
    OMA.P_mo_368909.fromVar S,
    fun _ _ => rfl,
    fun _ _ => rfl,
    OMA.P_mo_368909.fromVar_varMap S,
    OMA.P_mo_368909.varMap_fromVar S,
    OMA.P_mo_368909.varMap_comp S,
    OMA.P_mo_368909.varMap_sq_zero S,
    OMA.P_mo_368909.iter_unipotent_formula S⟩
