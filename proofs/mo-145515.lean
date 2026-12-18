import OMAStatements.S_mo_145515

namespace OMA.S_mo_145515

section Helpers

/-! ### 1. First-Principles Commutative Ring and Module Helpers -/

private theorem rm_add_zero {R : CommRing0} (M : RMod R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem rm_add_neg {R : CommRing0} (M : RMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

private theorem rm_neg_zero {R : CommRing0} (M : RMod R) :
    M.neg M.zero = M.zero := by
  have h := M.neg_add_cancel M.zero
  rw [rm_add_zero] at h
  exact h

private theorem rm_neg_neg {R : CommRing0} (M : RMod R) (x : M.Carrier) :
    M.neg (M.neg x) = x := by
  have h := congrArg (fun z => M.add z x) (M.neg_add_cancel (M.neg x))
  rw [M.add_assoc, M.neg_add_cancel, rm_add_zero, M.zero_add] at h
  exact h

private theorem rm_neg_add {R : CommRing0} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h1 : M.add (M.add (M.neg x) (M.neg y)) (M.add x y) = M.zero := by
    calc M.add (M.add (M.neg x) (M.neg y)) (M.add x y)
        = M.add (M.neg x) (M.add (M.neg y) (M.add x y)) := M.add_assoc _ _ _
      _ = M.add (M.neg x) (M.add (M.add (M.neg y) x) y) := by rw [← M.add_assoc (M.neg y) x y]
      _ = M.add (M.neg x) (M.add (M.add x (M.neg y)) y) := by rw [M.add_comm (M.neg y) x]
      _ = M.add (M.neg x) (M.add x (M.add (M.neg y) y)) := by rw [M.add_assoc x (M.neg y) y]
      _ = M.add (M.neg x) x := by rw [M.neg_add_cancel, rm_add_zero]
      _ = M.zero := M.neg_add_cancel x
  have h2 := congrArg (fun z => M.add z (M.neg (M.add x y))) h1
  rw [M.add_assoc, rm_add_neg, rm_add_zero, M.zero_add] at h2
  exact h2.symm

private theorem rm_four {R : CommRing0} (M : RMod R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc M.add (M.add a b) (M.add c d)
      = M.add a (M.add b (M.add c d)) := M.add_assoc a b _
    _ = M.add a (M.add (M.add b c) d) := by rw [← M.add_assoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.add_comm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.add_assoc c b d]
    _ = M.add (M.add a c) (M.add b d) := (M.add_assoc a c _).symm

private theorem rm_sub_eq_zero_iff {R : CommRing0} (M : RMod R) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun z => M.add z y) h
    rw [M.add_assoc, M.neg_add_cancel, rm_add_zero, M.zero_add] at h2
    exact h2
  · intro h
    rw [h, rm_add_neg]

private theorem rm_add_cancel_eq {R : CommRing0} (M : RMod R) (a b c d : M.Carrier) :
    M.add a b = M.add c d ↔ M.add c (M.neg b) = M.add a (M.neg d) := by
  constructor
  · intro h
    have h1 := congrArg (fun z => M.add z (M.neg d)) h
    rw [M.add_assoc c d (M.neg d), rm_add_neg, rm_add_zero] at h1
    have h2 := congrArg (fun z => M.add z (M.neg b)) h1
    rw [M.add_assoc a b (M.neg d), M.add_assoc a (M.add b (M.neg d)) (M.neg b),
        M.add_comm b (M.neg d), M.add_assoc (M.neg d) b (M.neg b),
        rm_add_neg, rm_add_zero] at h2
    exact h2.symm
  · intro h
    have h1 := congrArg (fun z => M.add z b) h
    rw [M.add_assoc c (M.neg b) b, M.neg_add_cancel, rm_add_zero] at h1
    have h2 := congrArg (fun z => M.add z d) h1
    rw [M.add_assoc a (M.neg d) b, M.add_assoc a (M.add (M.neg d) b) d,
        M.add_comm (M.neg d) b, M.add_assoc b (M.neg d) d,
        M.neg_add_cancel, rm_add_zero] at h2
    exact h2.symm

private theorem rm_telescope {R : CommRing0} (M : RMod R) (a b c : M.Carrier) :
    M.add (M.add (M.add a (M.neg b)) (M.add b (M.neg c))) (M.neg (M.add a (M.neg c))) = M.zero := by
  have h1 : M.add (M.add a (M.neg b)) (M.add b (M.neg c)) = M.add a (M.neg c) := by
    calc M.add (M.add a (M.neg b)) (M.add b (M.neg c))
        = M.add a (M.add (M.neg b) (M.add b (M.neg c))) := M.add_assoc _ _ _
      _ = M.add a (M.add (M.add (M.neg b) b) (M.neg c)) := by rw [← M.add_assoc (M.neg b) b _]
      _ = M.add a (M.neg c) := by rw [M.neg_add_cancel, M.zero_add]
  rw [h1, rm_add_neg]

private theorem rl_map_neg {R : CommRing0} {M N : RMod R} (f : RLin R M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h1 : N.add (f.toFun (M.neg x)) (f.toFun x) = N.zero := by
    rw [← f.map_add, M.neg_add_cancel, f.map_zero]
  have h2 := congrArg (fun z => N.add z (N.neg (f.toFun x))) h1
  rw [N.add_assoc, rm_add_neg, rm_add_zero, N.zero_add] at h2
  exact h2

private def rLinIso_comp {R : CommRing0} {M N K : RMod R}
    (f : RLinIso R M N) (g : RLinIso R N K) : RLinIso R M K where
  toLin :=
    { toFun := fun x => g.toLin.toFun (f.toLin.toFun x)
      map_zero := by rw [f.toLin.map_zero, g.toLin.map_zero]
      map_add := fun x y => by rw [f.toLin.map_add, g.toLin.map_add]
      map_smul := fun c x => by rw [f.toLin.map_smul, g.toLin.map_smul] }
  invLin :=
    { toFun := fun z => f.invLin.toFun (g.invLin.toFun z)
      map_zero := by rw [g.invLin.map_zero, f.invLin.map_zero]
      map_add := fun x y => by rw [g.invLin.map_add, f.invLin.map_add]
      map_smul := fun c x => by rw [g.invLin.map_smul, f.invLin.map_smul] }
  left_inv := fun x => by dsimp only; rw [g.left_inv, f.left_inv]
  right_inv := fun z => by dsimp only; rw [f.right_inv, g.right_inv]

private theorem r_add_zero (R : CommRing0) (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

private theorem r_add_neg (R : CommRing0) (x : R.Carrier) : R.add x (R.neg x) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

private theorem r_neg_zero (R : CommRing0) : R.neg R.zero = R.zero := by
  have h := R.neg_add_cancel R.zero
  rw [r_add_zero] at h
  exact h

private theorem r_neg_neg (R : CommRing0) (x : R.Carrier) : R.neg (R.neg x) = x := by
  have h := congrArg (fun z => R.add z x) (R.neg_add_cancel (R.neg x))
  rw [R.add_assoc, R.neg_add_cancel, r_add_zero, R.zero_add] at h
  exact h

private theorem r_neg_add (R : CommRing0) (x y : R.Carrier) :
    R.neg (R.add x y) = R.add (R.neg x) (R.neg y) := by
  have h1 : R.add (R.add (R.neg x) (R.neg y)) (R.add x y) = R.zero := by
    calc R.add (R.add (R.neg x) (R.neg y)) (R.add x y)
        = R.add (R.neg x) (R.add (R.neg y) (R.add x y)) := R.add_assoc _ _ _
      _ = R.add (R.neg x) (R.add (R.add (R.neg y) x) y) := by rw [← R.add_assoc (R.neg y) x y]
      _ = R.add (R.neg x) (R.add (R.add x (R.neg y)) y) := by rw [R.add_comm (R.neg y) x]
      _ = R.add (R.neg x) (R.add x (R.add (R.neg y) y)) := by rw [R.add_assoc x (R.neg y) y]
      _ = R.add (R.neg x) x := by rw [R.neg_add_cancel, r_add_zero]
      _ = R.zero := R.neg_add_cancel x
  have h2 := congrArg (fun z => R.add z (R.neg (R.add x y))) h1
  rw [R.add_assoc, r_add_neg, r_add_zero, R.zero_add] at h2
  exact h2.symm

private theorem r_four (R : CommRing0) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  calc R.add (R.add a b) (R.add c d)
      = R.add a (R.add b (R.add c d)) := R.add_assoc a b _
    _ = R.add a (R.add (R.add b c) d) := by rw [← R.add_assoc b c d]
    _ = R.add a (R.add (R.add c b) d) := by rw [R.add_comm b c]
    _ = R.add a (R.add c (R.add b d)) := by rw [R.add_assoc c b d]
    _ = R.add (R.add a c) (R.add b d) := (R.add_assoc a c _).symm

private theorem r_mul_one (R : CommRing0) (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (R : CommRing0) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (R : CommRing0) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun z => R.add (R.neg (R.mul a R.zero)) z) h
  rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h2
  exact h2

private theorem r_zero_mul (R : CommRing0) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (R : CommRing0) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a (R.neg b)) (R.mul a b) = R.zero := by
    rw [← R.left_distrib, R.neg_add_cancel, r_mul_zero]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h1
  rw [R.add_assoc, r_add_neg, r_add_zero, R.zero_add] at h2
  exact h2

private theorem r_neg_mul (R : CommRing0) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_mul_neg (R : CommRing0) (a b : R.Carrier) :
    R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

private theorem delta1_comp_delta0 {R : CommRing0} {I : Type 0}
    (D : CoverGroupData R I) (P : PrincipalBundle D) (β : (AdC0 D).Carrier) :
    (adDelta1 D P).toFun ((adDelta0 D P).toFun β) = (AdC2 D).zero := by
  funext i j k
  dsimp only [adDelta1, adDelta0, AdC2]
  rw [(D.res23_01 i j k).lieHom.toLin.map_add,
      rl_map_neg (D.res23_01 i j k).lieHom.toLin,
      (D.res23_01 i j k).ad_compat,
      (D.res23_12 i j k).lieHom.toLin.map_add,
      rl_map_neg (D.res23_12 i j k).lieHom.toLin,
      (D.res23_12 i j k).ad_compat,
      ((D.G3 i j k).ad _).toLin.map_add,
      rl_map_neg ((D.G3 i j k).ad _).toLin,
      ← (D.G3 i j k).ad_mul,
      P.cocycle i j k,
      (D.res23_02 i j k).lieHom.toLin.map_add,
      rl_map_neg (D.res23_02 i j k).lieHom.toLin,
      (D.res23_02 i j k).ad_compat,
      D.compat_0_lie i j k (β i),
      D.compat_1_lie i j k (β j),
      D.compat_2_lie i j k (β k)]
  exact rm_telescope (D.G3 i j k).lie.mod _ _ _

private def defToZ1 {R : CommRing0} {I : Type 0} (D : CoverGroupData R I)
    (P : PrincipalBundle D) (d : FirstOrderDef D P) : (AdZ1 D P).Carrier :=
  ⟨fun i j => (d.lift i j).2, funext fun i => funext fun j => funext fun k => by
    have hc := congrArg Prod.snd (d.cocycle i j k)
    dsimp only [DualNumGrp, dualNumHom] at hc
    rw [d.reduces i j] at hc
    dsimp only [adDelta1, AdC2]
    exact (rm_sub_eq_zero_iff (D.G3 i j k).lie.mod _ _).2 hc⟩

private theorem defEquiv_to_cobound {R : CommRing0} {I : Type 0} (D : CoverGroupData R I)
    (P : PrincipalBundle D) {d₁ d₂ : FirstOrderDef D P}
    (h : DefEquiv D P d₁ d₂) : CoboundEquiv D P (defToZ1 D P d₁) (defToZ1 D P d₂) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨β, funext fun i => funext fun j => ?_⟩
  have h2 := congrArg Prod.snd (hβ i j)
  dsimp only [DualNumGrp, dualNumHom] at h2
  rw [(D.res12L i j).grpHom.map_one, (D.G2 i j).ad_one, d₂.reduces i j] at h2
  exact (rm_add_cancel_eq (D.G2 i j).lie.mod _ _ _ _).1 h2

private def z1ToDef {R : CommRing0} {I : Type 0} (D : CoverGroupData R I)
    (P : PrincipalBundle D) (α : (AdZ1 D P).Carrier) : FirstOrderDef D P where
  lift := fun i j => (P.trans i j, α.1 i j)
  reduces := fun _ _ => rfl
  cocycle := fun i j k => Prod.ext (P.cocycle i j k) (by
    have hα : (adDelta1 D P).toFun α.1 i j k = (D.G3 i j k).lie.mod.zero :=
      congrFun (congrFun (congrFun α.2 i) j) k
    dsimp only [DualNumGrp, dualNumHom]
    exact (rm_sub_eq_zero_iff (D.G3 i j k).lie.mod _ _).1 hα)

private theorem cobound_to_defEquiv {R : CommRing0} {I : Type 0} (D : CoverGroupData R I)
    (P : PrincipalBundle D) {a₁ a₂ : (AdZ1 D P).Carrier}
    (h : CoboundEquiv D P a₁ a₂) : DefEquiv D P (z1ToDef D P a₁) (z1ToDef D P a₂) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨β, fun i j => Prod.ext ?_ ?_⟩
  · dsimp only [DualNumGrp, dualNumHom, z1ToDef]
    rw [(D.res12L i j).grpHom.map_one, (D.res12R i j).grpHom.map_one,
        (D.G2 i j).grp.one_mul, (D.G2 i j).grp.mul_one]
  · have h2 : (D.G2 i j).lie.mod.add (a₂.1 i j) ((D.G2 i j).lie.mod.neg (a₁.1 i j)) =
        (adDelta0 D P).toFun β i j := congrFun (congrFun hβ i) j
    dsimp only [DualNumGrp, dualNumHom, z1ToDef]
    rw [(D.res12L i j).grpHom.map_one, (D.G2 i j).ad_one]
    exact (rm_add_cancel_eq (D.G2 i j).lie.mod _ _ _ _).2 h2

private def ksIso {R : CommRing0} {I : Type 0} (D : CoverGroupData R I)
    (P : PrincipalBundle D) : RLinIso R (TangentSpace D P) (AdH1 D P) where
  toLin :=
    { toFun := Quot.lift (fun d => Quot.mk _ (defToZ1 D P d))
        (fun _ _ h => Quot.sound (defEquiv_to_cobound D P h))
      map_zero := rfl
      map_add := fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        rfl
      map_smul := fun c a => by
        induction a using Quot.ind with | _ x =>
        rfl }
  invLin :=
    { toFun := Quot.lift (fun α => Quot.mk _ (z1ToDef D P α))
        (fun _ _ h => Quot.sound (cobound_to_defEquiv D P h))
      map_zero := rfl
      map_add := fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        rfl
      map_smul := fun c a => by
        induction a using Quot.ind with | _ x =>
        rfl }
  left_inv := fun a => by
    induction a using Quot.ind with | _ d =>
    apply congrArg (Quot.mk _)
    have hext : ∀ {d₁ d₂ : FirstOrderDef D P}, d₁.lift = d₂.lift → d₁ = d₂ := by
      intro d₁ d₂ h; cases d₁; cases d₂; dsimp only at h; cases h; rfl
    exact hext (funext fun i => funext fun j => Prod.ext (d.reduces i j).symm rfl)
  right_inv := fun a => by
    induction a using Quot.ind with | _ α =>
    rfl

private def infAutIso {R : CommRing0} {I : Type 0} (D : CoverGroupData R I)
    (P : PrincipalBundle D) : RLinIso R (InfAutMod D P) (AdH0 D P) where
  toLin :=
    { toFun := fun a => ⟨a.1, funext fun i => funext fun j => by
        have h2 := congrArg Prod.snd (a.2 i j)
        dsimp only [DualNumGrp, dualNumHom] at h2
        rw [(D.res12L i j).grpHom.map_one, (D.G2 i j).ad_one,
            rm_add_zero, (D.G2 i j).lie.mod.zero_add] at h2
        dsimp only [adDelta0, AdC1]
        exact (rm_sub_eq_zero_iff (D.G2 i j).lie.mod _ _).2 h2⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  invLin :=
    { toFun := fun b => ⟨b.1, fun i j => Prod.ext
        (by
          dsimp only [DualNumGrp, dualNumHom]
          rw [(D.res12L i j).grpHom.map_one, (D.res12R i j).grpHom.map_one,
              (D.G2 i j).grp.one_mul, (D.G2 i j).grp.mul_one])
        (by
          have h2 : (adDelta0 D P).toFun b.1 i j = (D.G2 i j).lie.mod.zero :=
            congrFun (congrFun b.2 i) j
          dsimp only [DualNumGrp, dualNumHom]
          rw [(D.res12L i j).grpHom.map_one, (D.G2 i j).ad_one,
              rm_add_zero, (D.G2 i j).lie.mod.zero_add]
          exact (rm_sub_eq_zero_iff (D.G2 i j).lie.mod _ _).1 h2)⟩
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem fullDefEquiv_iff_defEquiv {R : CommRing0} {I : Type 0}
    (D : CoverGroupData R I) (P : PrincipalBundle D) (hC : IsCentralAut D P)
    (d₁ d₂ : FirstOrderDef D P) : FullDefEquiv D P d₁ d₂ ↔ DefEquiv D P d₁ d₂ := by
  constructor
  · rintro ⟨h, β, hβ⟩
    refine ⟨β, fun i j => Prod.ext ?_ ?_⟩
    · dsimp only [DualNumGrp, dualNumHom]
      rw [(D.res12L i j).grpHom.map_one, (D.res12R i j).grpHom.map_one,
          (D.G2 i j).grp.one_mul, (D.G2 i j).grp.mul_one, d₁.reduces i j, d₂.reduces i j]
    · have h2 := congrArg Prod.snd (hβ i j)
      dsimp only [DualNumGrp, dualNumHom] at h2 ⊢
      rw [hC h i j (d₁.lift i j).2] at h2
      rw [(D.res12L i j).grpHom.map_one, (D.G2 i j).ad_one]
      exact h2
  · rintro ⟨β, hβ⟩
    refine ⟨⟨fun i => (D.G1 i).grp.one, fun i j => by
      rw [(D.res12L i j).grpHom.map_one, (D.res12R i j).grpHom.map_one,
          (D.G2 i j).grp.one_mul, (D.G2 i j).grp.mul_one]⟩, β, hβ⟩

private theorem pillar1_general_ks :
    ∀ (R : CommRing0) (I : Type 0) (D : CoverGroupData R I) (P : PrincipalBundle D),
      (∀ β : (AdC0 D).Carrier, (adDelta1 D P).toFun ((adDelta0 D P).toFun β) = (AdC2 D).zero) ∧
      Nonempty (RLinIso R (TangentSpace D P) (AdH1 D P)) ∧
      Nonempty (RLinIso R (InfAutMod D P) (AdH0 D P)) ∧
      (IsCentralAut D P → ∀ d₁ d₂, FullDefEquiv D P d₁ d₂ ↔ DefEquiv D P d₁ d₂) :=
  fun _ _ D P =>
    ⟨delta1_comp_delta0 D P, ⟨ksIso D P⟩, ⟨infAutIso D P⟩, fullDefEquiv_iff_defEquiv D P⟩

/-! ### 3. Pillar 2: Concrete `SL_2(R)`, `sl_2(R)`, `SL_2(R[ε]/(ε²))`, and 3-Arc Cover of `S¹` -/

private theorem mat2_ext {R : CommRing0} {X Y : Mat2 R}
    (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) : X = Y := by
  cases X; cases Y; cases ha; cases hb; cases hc; cases hd; rfl

private def mat2Zero (R : CommRing0) : Mat2 R := ⟨R.zero, R.zero, R.zero, R.zero⟩
private def mat2One (R : CommRing0) : Mat2 R := ⟨R.one, R.zero, R.zero, R.one⟩
private def mat2Smul {R : CommRing0} (s : R.Carrier) (X : Mat2 R) : Mat2 R :=
  ⟨R.mul s X.a, R.mul s X.b, R.mul s X.c, R.mul s X.d⟩

private theorem mat2Add_assoc {R : CommRing0} (X Y Z : Mat2 R) :
    mat2Add (mat2Add X Y) Z = mat2Add X (mat2Add Y Z) :=
  mat2_ext (R.add_assoc _ _ _) (R.add_assoc _ _ _) (R.add_assoc _ _ _) (R.add_assoc _ _ _)

private theorem mat2Add_comm {R : CommRing0} (X Y : Mat2 R) :
    mat2Add X Y = mat2Add Y X :=
  mat2_ext (R.add_comm _ _) (R.add_comm _ _) (R.add_comm _ _) (R.add_comm _ _)

private theorem mat2Zero_add {R : CommRing0} (X : Mat2 R) :
    mat2Add (mat2Zero R) X = X :=
  mat2_ext (R.zero_add _) (R.zero_add _) (R.zero_add _) (R.zero_add _)

private theorem mat2Add_zero {R : CommRing0} (X : Mat2 R) :
    mat2Add X (mat2Zero R) = X :=
  mat2_ext (r_add_zero R _) (r_add_zero R _) (r_add_zero R _) (r_add_zero R _)

private theorem mat2Neg_add_cancel {R : CommRing0} (X : Mat2 R) :
    mat2Add (mat2Neg X) X = mat2Zero R :=
  mat2_ext (R.neg_add_cancel _) (R.neg_add_cancel _) (R.neg_add_cancel _) (R.neg_add_cancel _)

private theorem mat2Add_neg_cancel {R : CommRing0} (X : Mat2 R) :
    mat2Add X (mat2Neg X) = mat2Zero R :=
  mat2_ext (r_add_neg R _) (r_add_neg R _) (r_add_neg R _) (r_add_neg R _)

private theorem mat2Neg_add {R : CommRing0} (X Y : Mat2 R) :
    mat2Neg (mat2Add X Y) = mat2Add (mat2Neg X) (mat2Neg Y) :=
  mat2_ext (r_neg_add R _ _) (r_neg_add R _ _) (r_neg_add R _ _) (r_neg_add R _ _)

private theorem mat2Neg_neg {R : CommRing0} (X : Mat2 R) :
    mat2Neg (mat2Neg X) = X :=
  mat2_ext (r_neg_neg R _) (r_neg_neg R _) (r_neg_neg R _) (r_neg_neg R _)

private theorem r_mul_assoc_entry (R : CommRing0) (x₁ x₂ y₁ y₂ y₃ y₄ z₁ z₂ : R.Carrier) :
    R.add (R.mul (R.add (R.mul x₁ y₁) (R.mul x₂ y₃)) z₁)
      (R.mul (R.add (R.mul x₁ y₂) (R.mul x₂ y₄)) z₂) =
    R.add (R.mul x₁ (R.add (R.mul y₁ z₁) (R.mul y₂ z₂)))
      (R.mul x₂ (R.add (R.mul y₃ z₁) (R.mul y₄ z₂))) := by
  rw [r_right_distrib, r_right_distrib, R.left_distrib, R.left_distrib,
      R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc, r_four]

private theorem mat2Mul_assoc {R : CommRing0} (X Y Z : Mat2 R) :
    mat2Mul (mat2Mul X Y) Z = mat2Mul X (mat2Mul Y Z) :=
  mat2_ext
    (r_mul_assoc_entry R X.a X.b Y.a Y.b Y.c Y.d Z.a Z.c)
    (r_mul_assoc_entry R X.a X.b Y.a Y.b Y.c Y.d Z.b Z.d)
    (r_mul_assoc_entry R X.c X.d Y.a Y.b Y.c Y.d Z.a Z.c)
    (r_mul_assoc_entry R X.c X.d Y.a Y.b Y.c Y.d Z.b Z.d)

private theorem mat2One_mul {R : CommRing0} (X : Mat2 R) :
    mat2Mul (mat2One R) X = X :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2One]; rw [R.one_mul, r_zero_mul, r_add_zero])
    (by dsimp only [mat2Mul, mat2One]; rw [R.one_mul, r_zero_mul, r_add_zero])
    (by dsimp only [mat2Mul, mat2One]; rw [r_zero_mul, R.one_mul, R.zero_add])
    (by dsimp only [mat2Mul, mat2One]; rw [r_zero_mul, R.one_mul, R.zero_add])

private theorem mat2Mul_one {R : CommRing0} (X : Mat2 R) :
    mat2Mul X (mat2One R) = X :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2One]; rw [r_mul_one, r_mul_zero, r_add_zero])
    (by dsimp only [mat2Mul, mat2One]; rw [r_mul_zero, r_mul_one, R.zero_add])
    (by dsimp only [mat2Mul, mat2One]; rw [r_mul_one, r_mul_zero, r_add_zero])
    (by dsimp only [mat2Mul, mat2One]; rw [r_mul_zero, r_mul_one, R.zero_add])

private theorem mat2Mul_zero {R : CommRing0} (X : Mat2 R) :
    mat2Mul X (mat2Zero R) = mat2Zero R :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_mul_zero, r_mul_zero, R.zero_add])
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_mul_zero, r_mul_zero, R.zero_add])
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_mul_zero, r_mul_zero, R.zero_add])
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_mul_zero, r_mul_zero, R.zero_add])

private theorem mat2Zero_mul {R : CommRing0} (X : Mat2 R) :
    mat2Mul (mat2Zero R) X = mat2Zero R :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_zero_mul, r_zero_mul, R.zero_add])
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_zero_mul, r_zero_mul, R.zero_add])
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_zero_mul, r_zero_mul, R.zero_add])
    (by dsimp only [mat2Mul, mat2Zero]; rw [r_zero_mul, r_zero_mul, R.zero_add])

private theorem mat2Mul_add_left {R : CommRing0} (X Y Z : Mat2 R) :
    mat2Mul (mat2Add X Y) Z = mat2Add (mat2Mul X Z) (mat2Mul Y Z) :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Add]; rw [r_right_distrib, r_right_distrib, r_four])
    (by dsimp only [mat2Mul, mat2Add]; rw [r_right_distrib, r_right_distrib, r_four])
    (by dsimp only [mat2Mul, mat2Add]; rw [r_right_distrib, r_right_distrib, r_four])
    (by dsimp only [mat2Mul, mat2Add]; rw [r_right_distrib, r_right_distrib, r_four])

private theorem mat2Mul_add_right {R : CommRing0} (X Y Z : Mat2 R) :
    mat2Mul X (mat2Add Y Z) = mat2Add (mat2Mul X Y) (mat2Mul X Z) :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Add]; rw [R.left_distrib, R.left_distrib, r_four])
    (by dsimp only [mat2Mul, mat2Add]; rw [R.left_distrib, R.left_distrib, r_four])
    (by dsimp only [mat2Mul, mat2Add]; rw [R.left_distrib, R.left_distrib, r_four])
    (by dsimp only [mat2Mul, mat2Add]; rw [R.left_distrib, R.left_distrib, r_four])

private theorem mat2Mul_neg_left {R : CommRing0} (X Y : Mat2 R) :
    mat2Mul (mat2Neg X) Y = mat2Neg (mat2Mul X Y) :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_neg_mul, r_neg_mul, r_neg_add])
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_neg_mul, r_neg_mul, r_neg_add])
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_neg_mul, r_neg_mul, r_neg_add])
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_neg_mul, r_neg_mul, r_neg_add])

private theorem mat2Mul_neg_right {R : CommRing0} (X Y : Mat2 R) :
    mat2Mul X (mat2Neg Y) = mat2Neg (mat2Mul X Y) :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_mul_neg, r_mul_neg, r_neg_add])
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_mul_neg, r_mul_neg, r_neg_add])
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_mul_neg, r_mul_neg, r_neg_add])
    (by dsimp only [mat2Mul, mat2Neg]; rw [r_mul_neg, r_mul_neg, r_neg_add])

private theorem mat2Mul_smul_left {R : CommRing0} (s : R.Carrier) (X Y : Mat2 R) :
    mat2Mul (mat2Smul s X) Y = mat2Smul s (mat2Mul X Y) :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Smul]; rw [R.left_distrib, R.mul_assoc, R.mul_assoc])
    (by dsimp only [mat2Mul, mat2Smul]; rw [R.left_distrib, R.mul_assoc, R.mul_assoc])
    (by dsimp only [mat2Mul, mat2Smul]; rw [R.left_distrib, R.mul_assoc, R.mul_assoc])
    (by dsimp only [mat2Mul, mat2Smul]; rw [R.left_distrib, R.mul_assoc, R.mul_assoc])

private theorem r_mul_smul_r {R : CommRing0} (a s b : R.Carrier) :
    R.mul a (R.mul s b) = R.mul s (R.mul a b) := by
  rw [← R.mul_assoc, R.mul_comm a s, R.mul_assoc]

private theorem mat2Mul_smul_right {R : CommRing0} (s : R.Carrier) (X Y : Mat2 R) :
    mat2Mul X (mat2Smul s Y) = mat2Smul s (mat2Mul X Y) :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Smul]; rw [r_mul_smul_r X.a s Y.a, r_mul_smul_r X.b s Y.c, ← R.left_distrib])
    (by dsimp only [mat2Mul, mat2Smul]; rw [r_mul_smul_r X.a s Y.b, r_mul_smul_r X.b s Y.d, ← R.left_distrib])
    (by dsimp only [mat2Mul, mat2Smul]; rw [r_mul_smul_r X.c s Y.a, r_mul_smul_r X.d s Y.c, ← R.left_distrib])
    (by dsimp only [mat2Mul, mat2Smul]; rw [r_mul_smul_r X.c s Y.b, r_mul_smul_r X.d s Y.d, ← R.left_distrib])

private theorem mat2Det_one (R : CommRing0) : mat2Det (mat2One R) = R.one := by
  dsimp only [mat2Det, mat2One]
  rw [R.one_mul, r_mul_zero, r_neg_zero, r_add_zero]

private theorem mat2Det_adj {R : CommRing0} (A : Mat2 R) : mat2Det (mat2Adj A) = mat2Det A := by
  dsimp only [mat2Det, mat2Adj]
  rw [R.mul_comm A.d A.a, r_neg_mul_neg]

private theorem mat2Adj_one (R : CommRing0) : mat2Adj (mat2One R) = mat2One R :=
  mat2_ext rfl (r_neg_zero R) (r_neg_zero R) rfl

private theorem mat2Adj_adj {R : CommRing0} (A : Mat2 R) : mat2Adj (mat2Adj A) = A :=
  mat2_ext rfl (r_neg_neg R _) (r_neg_neg R _) rfl

private theorem mat2Adj_mul {R : CommRing0} (A B : Mat2 R) :
    mat2Adj (mat2Mul A B) = mat2Mul (mat2Adj B) (mat2Adj A) :=
  mat2_ext
    (by dsimp only [mat2Adj, mat2Mul]; rw [r_neg_mul_neg, R.mul_comm A.c B.b, R.mul_comm A.d B.d, R.add_comm])
    (by dsimp only [mat2Adj, mat2Mul]; rw [r_neg_add, r_mul_neg, r_neg_mul, R.mul_comm B.d A.b, R.mul_comm B.b A.a, R.add_comm])
    (by dsimp only [mat2Adj, mat2Mul]; rw [r_neg_add, r_neg_mul, r_mul_neg, R.mul_comm B.c A.d, R.mul_comm B.a A.c, R.add_comm])
    (by dsimp only [mat2Adj, mat2Mul]; rw [r_neg_mul_neg, R.mul_comm B.c A.b, R.mul_comm B.a A.a, R.add_comm])

private theorem mat2Mul_adj_right {R : CommRing0} (A : Mat2 R) (h : mat2Det A = R.one) :
    mat2Mul A (mat2Adj A) = mat2One R :=
  mat2_ext
    (by dsimp only [mat2Mul, mat2Adj, mat2One]; rw [r_mul_neg]; exact h)
    (by dsimp only [mat2Mul, mat2Adj, mat2One]; rw [r_mul_neg, R.mul_comm A.b A.a, R.neg_add_cancel])
    (by dsimp only [mat2Mul, mat2Adj, mat2One]; rw [r_mul_neg, R.mul_comm A.d A.c, r_add_neg])
    (by dsimp only [mat2Mul, mat2Adj, mat2One]; rw [r_mul_neg, R.mul_comm A.c A.b, R.mul_comm A.d A.a, R.add_comm]; exact h)

private theorem mat2Mul_adj_left {R : CommRing0} (A : Mat2 R) (h : mat2Det A = R.one) :
    mat2Mul (mat2Adj A) A = mat2One R := by
  have h' : mat2Det (mat2Adj A) = R.one := (mat2Det_adj A).trans h
  have hm := mat2Mul_adj_right (mat2Adj A) h'
  rw [mat2Adj_adj] at hm
  exact hm

private theorem r_mul4_comm (R : CommRing0) (p q r s : R.Carrier) :
    R.mul (R.mul p q) (R.mul r s) = R.mul (R.mul p r) (R.mul q s) := by
  calc R.mul (R.mul p q) (R.mul r s)
      = R.mul p (R.mul q (R.mul r s)) := R.mul_assoc _ _ _
    _ = R.mul p (R.mul (R.mul q r) s) := by rw [← R.mul_assoc q r s]
    _ = R.mul p (R.mul (R.mul r q) s) := by rw [R.mul_comm q r]
    _ = R.mul p (R.mul r (R.mul q s)) := by rw [R.mul_assoc r q s]
    _ = R.mul (R.mul p r) (R.mul q s) := (R.mul_assoc p r _).symm

private theorem r_cancel_pair (R : CommRing0) (u v x : R.Carrier) :
    R.add (R.add u x) (R.neg (R.add v x)) = R.add u (R.neg v) := by
  rw [r_neg_add, r_four, r_add_neg, r_add_zero]

private theorem mat2Det_mul {R : CommRing0} (A B : Mat2 R) :
    mat2Det (mat2Mul A B) = R.mul (mat2Det A) (mat2Det B) := by
  dsimp only [mat2Det, mat2Mul]
  have h1 : R.mul (R.add (R.mul A.a B.a) (R.mul A.b B.c))
      (R.add (R.mul A.c B.b) (R.mul A.d B.d)) =
      R.add (R.add (R.mul (R.mul A.a A.d) (R.mul B.a B.d))
                   (R.mul (R.mul A.b A.c) (R.mul B.b B.c)))
            (R.add (R.mul (R.mul A.a A.c) (R.mul B.a B.b))
                   (R.mul (R.mul A.b A.d) (R.mul B.c B.d))) := by
    rw [R.left_distrib, r_right_distrib, r_right_distrib,
        r_mul4_comm R A.a B.a A.c B.b, r_mul4_comm R A.b B.c A.c B.b,
        r_mul4_comm R A.a B.a A.d B.d, r_mul4_comm R A.b B.c A.d B.d,
        R.mul_comm B.c B.b,
        R.add_comm (R.mul (R.mul A.a A.c) (R.mul B.a B.b)) (R.mul (R.mul A.b A.c) (R.mul B.b B.c)),
        r_four,
        R.add_comm (R.mul (R.mul A.b A.c) (R.mul B.b B.c)) (R.mul (R.mul A.a A.d) (R.mul B.a B.d))]
  have h2 : R.mul (R.add (R.mul A.a B.b) (R.mul A.b B.d))
      (R.add (R.mul A.c B.a) (R.mul A.d B.c)) =
      R.add (R.add (R.mul (R.mul A.a A.d) (R.mul B.b B.c))
                   (R.mul (R.mul A.b A.c) (R.mul B.a B.d)))
            (R.add (R.mul (R.mul A.a A.c) (R.mul B.a B.b))
                   (R.mul (R.mul A.b A.d) (R.mul B.c B.d))) := by
    rw [R.left_distrib, r_right_distrib, r_right_distrib,
        r_mul4_comm R A.a B.b A.c B.a, r_mul4_comm R A.b B.d A.c B.a,
        r_mul4_comm R A.a B.b A.d B.c, r_mul4_comm R A.b B.d A.d B.c,
        R.mul_comm B.b B.a, R.mul_comm B.d B.a, R.mul_comm B.d B.c,
        R.add_comm (R.mul (R.mul A.a A.c) (R.mul B.a B.b)) (R.mul (R.mul A.b A.c) (R.mul B.a B.d)),
        r_four,
        R.add_comm (R.mul (R.mul A.b A.c) (R.mul B.a B.d)) (R.mul (R.mul A.a A.d) (R.mul B.b B.c))]
  rw [h1, h2, r_cancel_pair R, r_neg_add, r_four]
  rw [r_right_distrib, R.left_distrib, R.left_distrib,
      r_mul_neg, r_neg_mul, r_neg_mul, r_mul_neg, r_neg_neg,
      R.add_comm (R.neg (R.mul (R.mul A.b A.c) (R.mul B.a B.d))) (R.mul (R.mul A.b A.c) (R.mul B.b B.c))]

private theorem mat2Tr_zero (R : CommRing0) : mat2Tr (mat2Zero R) = R.zero :=
  R.zero_add R.zero

private theorem mat2Tr_add {R : CommRing0} (X Y : Mat2 R) :
    mat2Tr (mat2Add X Y) = R.add (mat2Tr X) (mat2Tr Y) :=
  r_four R X.a Y.a X.d Y.d

private theorem mat2Tr_neg {R : CommRing0} (X : Mat2 R) :
    mat2Tr (mat2Neg X) = R.neg (mat2Tr X) :=
  (r_neg_add R X.a X.d).symm

private theorem mat2Tr_smul {R : CommRing0} (s : R.Carrier) (X : Mat2 R) :
    mat2Tr (mat2Smul s X) = R.mul s (mat2Tr X) :=
  (R.left_distrib s X.a X.d).symm

private theorem mat2Tr_mul_comm {R : CommRing0} (X Y : Mat2 R) :
    mat2Tr (mat2Mul X Y) = mat2Tr (mat2Mul Y X) := by
  dsimp only [mat2Tr, mat2Mul]
  rw [r_four, R.mul_comm X.a Y.a, R.mul_comm X.b Y.c, R.mul_comm X.c Y.b, R.mul_comm X.d Y.d,
      R.add_comm (R.mul Y.c X.b), r_four]

private theorem mat2Tr_conj {R : CommRing0} (A X : Mat2 R) (hA : mat2Det A = R.one) :
    mat2Tr (mat2Mul (mat2Mul A X) (mat2Adj A)) = mat2Tr X := by
  rw [mat2Tr_mul_comm, ← mat2Mul_assoc, mat2Mul_adj_left A hA, mat2One_mul]

private theorem mat2_comm_jacobi {R : CommRing0} (X Y Z : Mat2 R) :
    let br (U V : Mat2 R) := mat2Add (mat2Mul U V) (mat2Neg (mat2Mul V U))
    mat2Add (mat2Add (br X (br Y Z)) (br Y (br Z X))) (br Z (br X Y)) = mat2Zero R := by
  intro br
  have h4 : ∀ p q r s : Mat2 R,
      mat2Add (mat2Add p q) (mat2Add r s) = mat2Add (mat2Add p r) (mat2Add q s) := fun p q r s =>
    mat2_ext (r_four R _ _ _ _) (r_four R _ _ _ _) (r_four R _ _ _ _) (r_four R _ _ _ _)
  have hexp : ∀ U V W : Mat2 R,
      br U (br V W) =
        mat2Add
          (mat2Add (mat2Mul (mat2Mul U V) W) (mat2Neg (mat2Mul (mat2Mul V W) U)))
          (mat2Add (mat2Neg (mat2Mul (mat2Mul U W) V)) (mat2Mul (mat2Mul W V) U)) := by
    intro U V W
    dsimp only [br]
    rw [mat2Mul_add_right, mat2Mul_neg_right, mat2Mul_add_left, mat2Mul_neg_left,
        mat2Neg_add, mat2Neg_neg, ← mat2Mul_assoc U V W, ← mat2Mul_assoc U W V, h4]
  have hpair : ∀ (a b c d e f : Mat2 R),
      mat2Add (mat2Add (mat2Add (mat2Add a (mat2Neg b)) (mat2Add (mat2Neg c) d))
                       (mat2Add (mat2Add b (mat2Neg e)) (mat2Add (mat2Neg f) c)))
              (mat2Add (mat2Add e (mat2Neg a)) (mat2Add (mat2Neg d) f)) = mat2Zero R := by
    intro a b c d e f
    have hcancel : ∀ p q r : Mat2 R,
        mat2Add (mat2Add p (mat2Neg q)) (mat2Add q (mat2Neg r)) = mat2Add p (mat2Neg r) := by
      intro p q r
      rw [mat2Add_assoc, ← mat2Add_assoc (mat2Neg q) q, mat2Neg_add_cancel, mat2Zero_add]
    have hcancel2 : ∀ p q r : Mat2 R,
        mat2Add (mat2Add (mat2Neg p) q) (mat2Add (mat2Neg q) r) = mat2Add (mat2Neg p) r := by
      intro p q r
      rw [mat2Add_assoc, ← mat2Add_assoc q (mat2Neg q), mat2Add_neg_cancel, mat2Zero_add]
    rw [h4 (mat2Add a (mat2Neg b)) (mat2Add (mat2Neg c) d)
           (mat2Add b (mat2Neg e)) (mat2Add (mat2Neg f) c),
        hcancel a b e,
        mat2Add_comm (mat2Add (mat2Neg c) d) (mat2Add (mat2Neg f) c),
        hcancel2 f c d,
        h4 (mat2Add a (mat2Neg e)) (mat2Add (mat2Neg f) d)
           (mat2Add e (mat2Neg a)) (mat2Add (mat2Neg d) f),
        hcancel a e a, mat2Add_neg_cancel, hcancel2 f d f, mat2Neg_add_cancel, mat2Zero_add]
  rw [hexp X Y Z, hexp Y Z X, hexp Z X Y]
  exact hpair (mat2Mul (mat2Mul X Y) Z) (mat2Mul (mat2Mul Y Z) X)
    (mat2Mul (mat2Mul X Z) Y) (mat2Mul (mat2Mul Z Y) X)
    (mat2Mul (mat2Mul Z X) Y) (mat2Mul (mat2Mul Y X) Z)

private def sl2Grp (R : CommRing0) : Grp0 where
  Carrier := { A : Mat2 R // mat2Det A = R.one }
  one := ⟨mat2One R, mat2Det_one R⟩
  mul := fun A B => ⟨mat2Mul A.1 B.1, by rw [mat2Det_mul, A.2, B.2, R.one_mul]⟩
  inv := fun A => ⟨mat2Adj A.1, (mat2Det_adj A.1).trans A.2⟩
  mul_assoc := fun A B C => Subtype.ext (mat2Mul_assoc A.1 B.1 C.1)
  one_mul := fun A => Subtype.ext (mat2One_mul A.1)
  mul_one := fun A => Subtype.ext (mat2Mul_one A.1)
  inv_mul_cancel := fun A => Subtype.ext (mat2Mul_adj_left A.1 A.2)
  mul_inv_cancel := fun A => Subtype.ext (mat2Mul_adj_right A.1 A.2)

private def sl2Mod (R : CommRing0) : RMod R where
  Carrier := { X : Mat2 R // mat2Tr X = R.zero }
  zero := ⟨mat2Zero R, mat2Tr_zero R⟩
  add := fun X Y => ⟨mat2Add X.1 Y.1, by rw [mat2Tr_add, X.2, Y.2, R.zero_add]⟩
  neg := fun X => ⟨mat2Neg X.1, by rw [mat2Tr_neg, X.2, r_neg_zero]⟩
  smul := fun s X => ⟨mat2Smul s X.1, by rw [mat2Tr_smul, X.2, r_mul_zero]⟩
  add_assoc := fun X Y Z => Subtype.ext (mat2Add_assoc X.1 Y.1 Z.1)
  add_comm := fun X Y => Subtype.ext (mat2Add_comm X.1 Y.1)
  zero_add := fun X => Subtype.ext (mat2Zero_add X.1)
  neg_add_cancel := fun X => Subtype.ext (mat2Neg_add_cancel X.1)
  one_smul := fun X => Subtype.ext (mat2_ext (R.one_mul _) (R.one_mul _) (R.one_mul _) (R.one_mul _))
  mul_smul := fun a b X => Subtype.ext (mat2_ext (R.mul_assoc a b _) (R.mul_assoc a b _) (R.mul_assoc a b _) (R.mul_assoc a b _))
  smul_add := fun a X Y => Subtype.ext (mat2_ext (R.left_distrib a _ _) (R.left_distrib a _ _) (R.left_distrib a _ _) (R.left_distrib a _ _))
  add_smul := fun a b X => Subtype.ext (mat2_ext (r_right_distrib R a b _) (r_right_distrib R a b _) (r_right_distrib R a b _) (r_right_distrib R a b _))

private def sl2Lie (R : CommRing0) : LieAlg R where
  mod := sl2Mod R
  bracket := fun X Y =>
    ⟨mat2Add (mat2Mul X.1 Y.1) (mat2Neg (mat2Mul Y.1 X.1)), by
      rw [mat2Tr_add, mat2Tr_neg, mat2Tr_mul_comm X.1 Y.1, r_add_neg]⟩
  bracket_add_left := fun X Y Z => Subtype.ext (by
    show mat2Add (mat2Mul (mat2Add X.1 Y.1) Z.1) (mat2Neg (mat2Mul Z.1 (mat2Add X.1 Y.1))) = _
    rw [mat2Mul_add_left, mat2Mul_add_right, mat2Neg_add]
    exact mat2_ext (r_four R _ _ _ _) (r_four R _ _ _ _) (r_four R _ _ _ _) (r_four R _ _ _ _))
  bracket_add_right := fun X Y Z => Subtype.ext (by
    show mat2Add (mat2Mul X.1 (mat2Add Y.1 Z.1)) (mat2Neg (mat2Mul (mat2Add Y.1 Z.1) X.1)) = _
    rw [mat2Mul_add_right, mat2Mul_add_left, mat2Neg_add]
    exact mat2_ext (r_four R _ _ _ _) (r_four R _ _ _ _) (r_four R _ _ _ _) (r_four R _ _ _ _))
  bracket_smul_left := fun s X Y => Subtype.ext (by
    show mat2Add (mat2Mul (mat2Smul s X.1) Y.1) (mat2Neg (mat2Mul Y.1 (mat2Smul s X.1))) =
      mat2Smul s (mat2Add (mat2Mul X.1 Y.1) (mat2Neg (mat2Mul Y.1 X.1)))
    rw [mat2Mul_smul_left, mat2Mul_smul_right]
    exact mat2_ext
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg])
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg])
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg])
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg]))
  bracket_smul_right := fun s X Y => Subtype.ext (by
    show mat2Add (mat2Mul X.1 (mat2Smul s Y.1)) (mat2Neg (mat2Mul (mat2Smul s Y.1) X.1)) =
      mat2Smul s (mat2Add (mat2Mul X.1 Y.1) (mat2Neg (mat2Mul Y.1 X.1)))
    rw [mat2Mul_smul_right, mat2Mul_smul_left]
    exact mat2_ext
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg])
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg])
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg])
      (by dsimp only [mat2Add, mat2Neg, mat2Smul]; rw [R.left_distrib, r_mul_neg]))
  bracket_self := fun X => Subtype.ext (mat2Add_neg_cancel (mat2Mul X.1 X.1))
  jacobi := fun X Y Z => Subtype.ext (mat2_comm_jacobi X.1 Y.1 Z.1)

private def sl2GrpWithAd (R : CommRing0) : GrpWithAd R where
  grp := sl2Grp R
  lie := sl2Lie R
  ad := fun A =>
    { toLin :=
        { toFun := fun X => ⟨mat2Mul (mat2Mul A.1 X.1) (mat2Adj A.1),
            (mat2Tr_conj A.1 X.1 A.2).trans X.2⟩
          map_zero := Subtype.ext (by show mat2Mul (mat2Mul A.1 (mat2Zero R)) (mat2Adj A.1) = mat2Zero R; rw [mat2Mul_zero, mat2Zero_mul])
          map_add := fun X Y => Subtype.ext (by
            show mat2Mul (mat2Mul A.1 (mat2Add X.1 Y.1)) (mat2Adj A.1) =
              mat2Add (mat2Mul (mat2Mul A.1 X.1) (mat2Adj A.1)) (mat2Mul (mat2Mul A.1 Y.1) (mat2Adj A.1))
            rw [mat2Mul_add_right, mat2Mul_add_left])
          map_smul := fun s X => Subtype.ext (by
            show mat2Mul (mat2Mul A.1 (mat2Smul s X.1)) (mat2Adj A.1) =
              mat2Smul s (mat2Mul (mat2Mul A.1 X.1) (mat2Adj A.1))
            rw [mat2Mul_smul_right, mat2Mul_smul_left]) }
      map_bracket := fun X Y => Subtype.ext (by
        show mat2Mul (mat2Mul A.1 (mat2Add (mat2Mul X.1 Y.1) (mat2Neg (mat2Mul Y.1 X.1)))) (mat2Adj A.1) =
          mat2Add (mat2Mul (mat2Mul (mat2Mul A.1 X.1) (mat2Adj A.1)) (mat2Mul (mat2Mul A.1 Y.1) (mat2Adj A.1)))
            (mat2Neg (mat2Mul (mat2Mul (mat2Mul A.1 Y.1) (mat2Adj A.1)) (mat2Mul (mat2Mul A.1 X.1) (mat2Adj A.1))))
        have hconj : ∀ U V : Mat2 R,
            mat2Mul (mat2Mul (mat2Mul A.1 U) (mat2Adj A.1)) (mat2Mul (mat2Mul A.1 V) (mat2Adj A.1)) =
              mat2Mul (mat2Mul A.1 (mat2Mul U V)) (mat2Adj A.1) := by
          intro U V
          rw [mat2Mul_assoc (mat2Mul A.1 U) (mat2Adj A.1),
              ← mat2Mul_assoc (mat2Adj A.1) (mat2Mul A.1 V),
              ← mat2Mul_assoc (mat2Adj A.1) A.1 V,
              mat2Mul_adj_left A.1 A.2, mat2One_mul,
              ← mat2Mul_assoc (mat2Mul A.1 U) V (mat2Adj A.1),
              mat2Mul_assoc A.1 U V]
        rw [hconj X.1 Y.1, hconj Y.1 X.1, mat2Mul_add_right, mat2Mul_neg_right,
            mat2Mul_add_left, mat2Mul_neg_left]) }
  ad_one := fun X => Subtype.ext (by
    show mat2Mul (mat2Mul (mat2One R) X.1) (mat2Adj (mat2One R)) = X.1
    rw [mat2One_mul, mat2Adj_one, mat2Mul_one])
  ad_mul := fun A B X => Subtype.ext (by
    show mat2Mul (mat2Mul (mat2Mul A.1 B.1) X.1) (mat2Adj (mat2Mul A.1 B.1)) =
      mat2Mul (mat2Mul A.1 (mat2Mul (mat2Mul B.1 X.1) (mat2Adj B.1))) (mat2Adj A.1)
    rw [mat2Adj_mul, mat2Mul_assoc A.1 B.1 X.1,
        ← mat2Mul_assoc (mat2Mul A.1 (mat2Mul B.1 X.1)) (mat2Adj B.1) (mat2Adj A.1),
        mat2Mul_assoc A.1 (mat2Mul B.1 X.1) (mat2Adj B.1)])

private theorem sl2_isModel (R : CommRing0) : IsSL2AdModel R (sl2GrpWithAd R) :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

private def sl2LieIsoFree3 (R : CommRing0) : RLinIso R (sl2GrpWithAd R).lie.mod (freeMod3 R) where
  toLin :=
    { toFun := fun X => (X.1.a, X.1.b, X.1.c)
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  invLin :=
    { toFun := fun v => ⟨⟨v.1, v.2.1, v.2.2, R.neg v.1⟩, r_add_neg R v.1⟩
      map_zero := Subtype.ext (mat2_ext rfl rfl rfl (r_neg_zero R))
      map_add := fun x y => Subtype.ext (mat2_ext rfl rfl rfl (r_neg_add R x.1 y.1))
      map_smul := fun s x => Subtype.ext (mat2_ext rfl rfl rfl (r_mul_neg R s x.1).symm) }
  left_inv := fun X => Subtype.ext (mat2_ext rfl rfl rfl (by
    have hx : R.add X.1.a X.1.d = R.zero := X.2
    have h := congrArg (fun z => R.add (R.neg X.1.a) z) hx
    rw [← R.add_assoc, R.neg_add_cancel, R.zero_add, r_add_zero R] at h
    exact h.symm))
  right_inv := fun _ => rfl

private theorem isSL2Dual_iff_tr_adj {R : CommRing0} (A B : Mat2 R) :
    isSL2Dual A B ↔ (mat2Det A = R.one ∧ mat2Tr (mat2Mul B (mat2Adj A)) = R.zero) := by
  dsimp only [isSL2Dual, mat2Tr, mat2Mul, mat2Adj]
  have heq :
      R.add (R.add (R.mul A.a B.d) (R.mul B.a A.d))
        (R.neg (R.add (R.mul A.b B.c) (R.mul B.b A.c))) =
      R.add (R.add (R.mul B.a A.d) (R.mul B.b (R.neg A.c)))
        (R.add (R.mul B.c (R.neg A.b)) (R.mul B.d A.a)) := by
    rw [r_neg_add, r_mul_neg, r_mul_neg, R.mul_comm B.c A.b, R.mul_comm B.d A.a,
        R.add_comm (R.mul A.a B.d) (R.mul B.a A.d),
        R.add_comm (R.neg (R.mul A.b B.c)) (R.neg (R.mul B.b A.c)),
        r_four, R.add_comm (R.mul A.a B.d) (R.neg (R.mul A.b B.c))]
  rw [heq]

private def sl2DualMatGrp (R : CommRing0) : Grp0 where
  Carrier := { p : Mat2 R × Mat2 R // isSL2Dual p.1 p.2 }
  one := ⟨(mat2One R, mat2Zero R), (isSL2Dual_iff_tr_adj _ _).2
    ⟨mat2Det_one R, by rw [mat2Zero_mul, mat2Tr_zero]⟩⟩
  mul := fun p q =>
    ⟨(mat2Mul p.1.1 q.1.1, mat2Add (mat2Mul p.1.1 q.1.2) (mat2Mul p.1.2 q.1.1)), by
      have hp := (isSL2Dual_iff_tr_adj p.1.1 p.1.2).1 p.2
      have hq := (isSL2Dual_iff_tr_adj q.1.1 q.1.2).1 q.2
      apply (isSL2Dual_iff_tr_adj _ _).2
      refine ⟨by rw [mat2Det_mul, hp.1, hq.1, R.one_mul], ?_⟩
      rw [mat2Adj_mul, mat2Mul_add_left, mat2Tr_add,
          ← mat2Mul_assoc (mat2Mul p.1.1 q.1.2) (mat2Adj q.1.1) (mat2Adj p.1.1),
          mat2Mul_assoc p.1.1 q.1.2 (mat2Adj q.1.1),
          mat2Tr_conj p.1.1 (mat2Mul q.1.2 (mat2Adj q.1.1)) hp.1, hq.2,
          ← mat2Mul_assoc (mat2Mul p.1.2 q.1.1) (mat2Adj q.1.1) (mat2Adj p.1.1),
          mat2Mul_assoc p.1.2 q.1.1 (mat2Adj q.1.1),
          mat2Mul_adj_right q.1.1 hq.1, mat2Mul_one, hp.2, R.zero_add]⟩
  inv := fun p =>
    ⟨(mat2Adj p.1.1, mat2Neg (mat2Mul (mat2Mul (mat2Adj p.1.1) p.1.2) (mat2Adj p.1.1))), by
      have hp := (isSL2Dual_iff_tr_adj p.1.1 p.1.2).1 p.2
      apply (isSL2Dual_iff_tr_adj _ _).2
      refine ⟨(mat2Det_adj p.1.1).trans hp.1, ?_⟩
      rw [mat2Adj_adj, mat2Mul_neg_left, mat2Tr_neg,
          mat2Mul_assoc (mat2Mul (mat2Adj p.1.1) p.1.2) (mat2Adj p.1.1) p.1.1,
          mat2Mul_adj_left p.1.1 hp.1, mat2Mul_one,
          mat2Tr_mul_comm (mat2Adj p.1.1) p.1.2, hp.2, r_neg_zero]⟩
  mul_assoc := fun p q r => Subtype.ext (Prod.ext (mat2Mul_assoc p.1.1 q.1.1 r.1.1) (by
    show mat2Add (mat2Mul (mat2Mul p.1.1 q.1.1) r.1.2) (mat2Mul (mat2Add (mat2Mul p.1.1 q.1.2) (mat2Mul p.1.2 q.1.1)) r.1.1) =
      mat2Add (mat2Mul p.1.1 (mat2Add (mat2Mul q.1.1 r.1.2) (mat2Mul q.1.2 r.1.1))) (mat2Mul p.1.2 (mat2Mul q.1.1 r.1.1))
    rw [mat2Mul_add_right, mat2Mul_add_left,
        mat2Mul_assoc, mat2Mul_assoc, mat2Mul_assoc, mat2Add_assoc]))
  one_mul := fun p => Subtype.ext (Prod.ext (mat2One_mul p.1.1) (by
    show mat2Add (mat2Mul (mat2One R) p.1.2) (mat2Mul (mat2Zero R) p.1.1) = p.1.2
    rw [mat2One_mul, mat2Zero_mul, mat2Add_zero]))
  mul_one := fun p => Subtype.ext (Prod.ext (mat2Mul_one p.1.1) (by
    show mat2Add (mat2Mul p.1.1 (mat2Zero R)) (mat2Mul p.1.2 (mat2One R)) = p.1.2
    rw [mat2Mul_zero, mat2Mul_one, mat2Zero_add]))
  inv_mul_cancel := fun p => Subtype.ext (Prod.ext
    (mat2Mul_adj_left p.1.1 p.2.1) (by
      show mat2Add (mat2Mul (mat2Adj p.1.1) p.1.2)
        (mat2Mul (mat2Neg (mat2Mul (mat2Mul (mat2Adj p.1.1) p.1.2) (mat2Adj p.1.1))) p.1.1) = mat2Zero R
      rw [mat2Mul_neg_left, mat2Mul_assoc (mat2Mul (mat2Adj p.1.1) p.1.2) (mat2Adj p.1.1) p.1.1,
          mat2Mul_adj_left p.1.1 p.2.1, mat2Mul_one, mat2Add_neg_cancel]))
  mul_inv_cancel := fun p => Subtype.ext (Prod.ext
    (mat2Mul_adj_right p.1.1 p.2.1) (by
      show mat2Add (mat2Mul p.1.1 (mat2Neg (mat2Mul (mat2Mul (mat2Adj p.1.1) p.1.2) (mat2Adj p.1.1))))
        (mat2Mul p.1.2 (mat2Adj p.1.1)) = mat2Zero R
      rw [mat2Mul_neg_right, ← mat2Mul_assoc p.1.1 (mat2Mul (mat2Adj p.1.1) p.1.2) (mat2Adj p.1.1),
          ← mat2Mul_assoc p.1.1 (mat2Adj p.1.1) p.1.2,
          mat2Mul_adj_right p.1.1 p.2.1, mat2One_mul, mat2Neg_add_cancel]))

private theorem sl2Dual_isModel (R : CommRing0) : IsSL2DualMatGrp R (sl2DualMatGrp R) :=
  ⟨rfl, fun _ _ _ => rfl⟩

private def sl2DualIsoDualNum (R : CommRing0) :
    GrpIso (sl2DualMatGrp R) (DualNumGrp (sl2GrpWithAd R)) where
  toHom :=
    { toFun := fun p =>
        (⟨p.1.1, p.2.1⟩, ⟨mat2Mul p.1.2 (mat2Adj p.1.1), ((isSL2Dual_iff_tr_adj _ _).1 p.2).2⟩)
      map_one := Prod.ext rfl (Subtype.ext (mat2Zero_mul (mat2Adj (mat2One R))))
      map_mul := fun p q => Prod.ext rfl (Subtype.ext (by
        show mat2Mul (mat2Add (mat2Mul p.1.1 q.1.2) (mat2Mul p.1.2 q.1.1))
          (mat2Adj (mat2Mul p.1.1 q.1.1)) =
          mat2Add (mat2Mul p.1.2 (mat2Adj p.1.1))
            (mat2Mul (mat2Mul p.1.1 (mat2Mul q.1.2 (mat2Adj q.1.1))) (mat2Adj p.1.1))
        rw [mat2Adj_mul, mat2Mul_add_left,
            ← mat2Mul_assoc (mat2Mul p.1.1 q.1.2) (mat2Adj q.1.1) (mat2Adj p.1.1),
            mat2Mul_assoc p.1.1 q.1.2 (mat2Adj q.1.1),
            ← mat2Mul_assoc (mat2Mul p.1.2 q.1.1) (mat2Adj q.1.1) (mat2Adj p.1.1),
            mat2Mul_assoc p.1.2 q.1.1 (mat2Adj q.1.1),
            mat2Mul_adj_right q.1.1 q.2.1, mat2Mul_one, mat2Add_comm])) }
  invHom :=
    { toFun := fun q =>
        ⟨(q.1.1, mat2Mul q.2.1 q.1.1), (isSL2Dual_iff_tr_adj _ _).2
          ⟨q.1.2, by rw [mat2Mul_assoc, mat2Mul_adj_right q.1.1 q.1.2, mat2Mul_one]; exact q.2.2⟩⟩
      map_one := Subtype.ext (Prod.ext rfl (mat2Zero_mul (mat2One R)))
      map_mul := fun p q => Subtype.ext (Prod.ext rfl (by
        show mat2Mul (mat2Add p.2.1 (mat2Mul (mat2Mul p.1.1 q.2.1) (mat2Adj p.1.1)))
          (mat2Mul p.1.1 q.1.1) =
          mat2Add (mat2Mul p.1.1 (mat2Mul q.2.1 q.1.1)) (mat2Mul (mat2Mul p.2.1 p.1.1) q.1.1)
        rw [mat2Mul_add_left, mat2Mul_assoc p.2.1 p.1.1 q.1.1,
            ← mat2Mul_assoc (mat2Mul (mat2Mul p.1.1 q.2.1) (mat2Adj p.1.1)) p.1.1 q.1.1,
            mat2Mul_assoc (mat2Mul p.1.1 q.2.1) (mat2Adj p.1.1) p.1.1,
            mat2Mul_adj_left p.1.1 p.1.2, mat2Mul_one,
            mat2Mul_assoc p.1.1 q.2.1 q.1.1, mat2Add_comm])) }
  left_inv := fun p => Subtype.ext (Prod.ext rfl (by
    show mat2Mul (mat2Mul p.1.2 (mat2Adj p.1.1)) p.1.1 = p.1.2
    rw [mat2Mul_assoc, mat2Mul_adj_left p.1.1 p.2.1, mat2Mul_one]))
  right_inv := fun q => Prod.ext rfl (Subtype.ext (by
    show mat2Mul (mat2Mul q.2.1 q.1.1) (mat2Adj q.1.1) = q.2.1
    rw [mat2Mul_assoc, mat2Mul_adj_right q.1.1 q.1.2, mat2Mul_one]))

private def trivialGrpWithAd (R : CommRing0) : GrpWithAd R where
  grp :=
    { Carrier := Unit
      one := ()
      mul := fun _ _ => ()
      inv := fun _ => ()
      mul_assoc := fun _ _ _ => rfl
      one_mul := fun _ => rfl
      mul_one := fun _ => rfl
      inv_mul_cancel := fun _ => rfl
      mul_inv_cancel := fun _ => rfl }
  lie :=
    { mod :=
        { Carrier := Unit
          zero := ()
          add := fun _ _ => ()
          neg := fun _ => ()
          smul := fun _ _ => ()
          add_assoc := fun _ _ _ => rfl
          add_comm := fun _ _ => rfl
          zero_add := fun _ => rfl
          neg_add_cancel := fun _ => rfl
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl
          smul_add := fun _ _ _ => rfl
          add_smul := fun _ _ _ => rfl }
      bracket := fun _ _ => ()
      bracket_add_left := fun _ _ _ => rfl
      bracket_add_right := fun _ _ _ => rfl
      bracket_smul_left := fun _ _ _ => rfl
      bracket_smul_right := fun _ _ _ => rfl
      bracket_self := fun _ => rfl
      jacobi := fun _ _ _ => rfl }
  ad := fun _ =>
    { toLin := { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      map_bracket := fun _ _ => rfl }
  ad_one := fun _ => rfl
  ad_mul := fun _ _ _ => rfl

private def grpWithAdHomId {R : CommRing0} (G : GrpWithAd R) : GrpWithAdHom R G G where
  grpHom := { toFun := fun g => g, map_one := rfl, map_mul := fun _ _ => rfl }
  lieHom :=
    { toLin := { toFun := fun x => x, map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      map_bracket := fun _ _ => rfl }
  ad_compat := fun _ _ => rfl

private def grpWithAdHomToTrivial {R : CommRing0} (G : GrpWithAd R) :
    GrpWithAdHom R G (trivialGrpWithAd R) where
  grpHom := { toFun := fun _ => (), map_one := rfl, map_mul := fun _ _ => rfl }
  lieHom :=
    { toLin := { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      map_bracket := fun _ _ => rfl }
  ad_compat := fun _ _ => rfl

private def isDistinct3 (i j k : Fin 3) : Bool :=
  (i.val != j.val) && (j.val != k.val) && (i.val != k.val)

private def circleG3Bool (R : CommRing0) : Bool → GrpWithAd R
  | true => trivialGrpWithAd R
  | false => sl2GrpWithAd R

private def circleRes23Bool (R : CommRing0) :
    (b : Bool) → GrpWithAdHom R (sl2GrpWithAd R) (circleG3Bool R b)
  | true => grpWithAdHomToTrivial (sl2GrpWithAd R)
  | false => grpWithAdHomId (sl2GrpWithAd R)

private def circleG3 (R : CommRing0) (i j k : Fin 3) : GrpWithAd R :=
  circleG3Bool R (isDistinct3 i j k)

private def circleRes23 (R : CommRing0) (i j k : Fin 3) :
    GrpWithAdHom R (sl2GrpWithAd R) (circleG3 R i j k) :=
  circleRes23Bool R (isDistinct3 i j k)

private def sl2CircleCover (R : CommRing0) : CoverGroupData R (Fin 3) where
  G1 := fun _ => sl2GrpWithAd R
  G2 := fun _ _ => sl2GrpWithAd R
  G3 := circleG3 R
  res12L := fun _ _ => grpWithAdHomId (sl2GrpWithAd R)
  res12R := fun _ _ => grpWithAdHomId (sl2GrpWithAd R)
  res23_01 := circleRes23 R
  res23_12 := circleRes23 R
  res23_02 := circleRes23 R
  compat_0_grp := fun _ _ _ _ => rfl
  compat_1_grp := fun _ _ _ _ => rfl
  compat_2_grp := fun _ _ _ _ => rfl
  compat_0_lie := fun _ _ _ _ => rfl
  compat_1_lie := fun _ _ _ _ => rfl
  compat_2_lie := fun _ _ _ _ => rfl

private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private def sl2CircleBundle (R : CommRing0) : PrincipalBundle (sl2CircleCover R) where
  trans := fun _ _ => (sl2GrpWithAd R).grp.one
  cocycle := by
    refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    all_goals
      first | rfl | exact (sl2GrpWithAd R).grp.one_mul _

private theorem sl2_ad_one_mod (R : CommRing0) (x : (sl2Mod R).Carrier) :
    ((sl2GrpWithAd R).ad (sl2GrpWithAd R).grp.one).toLin.toFun x = x :=
  (sl2GrpWithAd R).ad_one x

private theorem circle_delta1_non_distinct {R : CommRing0}
    (f : Fin 3 → Fin 3 → (sl2Mod R).Carrier) (i j k : Fin 3)
    (hnd : isDistinct3 i j k = false) :
    ((adDelta1 (sl2CircleCover R) (sl2CircleBundle R)).toFun f i j k =
        (AdC2 (sl2CircleCover R)).zero i j k) ↔
      ((sl2Mod R).add ((sl2Mod R).add (f i j) (f j k)) ((sl2Mod R).neg (f i k)) =
        (sl2Mod R).zero) := by
  dsimp only [adDelta1, AdC2, sl2CircleCover, sl2CircleBundle, circleG3, circleRes23]
  generalize isDistinct3 i j k = b at hnd ⊢
  subst hnd
  dsimp only [circleG3Bool, circleRes23Bool, grpWithAdHomId]
  rw [sl2_ad_one_mod]
  exact Iff.rfl

private theorem circle_cocycle_at {R : CommRing0}
    (α : (AdZ1 (sl2CircleCover R) (sl2CircleBundle R)).Carrier)
    (i j k : Fin 3) (hnd : isDistinct3 i j k = false) :
    (sl2Mod R).add (α.1 i j) (α.1 j k) = α.1 i k := by
  have h := (circle_delta1_non_distinct α.1 i j k hnd).1 (congrFun (congrFun (congrFun α.2 i) j) k)
  exact (rm_sub_eq_zero_iff (sl2Mod R) _ _).1 h

private theorem circle_diag_zero {R : CommRing0}
    (α : (AdZ1 (sl2CircleCover R) (sl2CircleBundle R)).Carrier) (i : Fin 3) :
    α.1 i i = (sl2Mod R).zero := by
  have hnd : isDistinct3 i i i = false :=
    fin3_forall (P := fun x => isDistinct3 x x x = false) rfl rfl rfl i
  let x : (sl2Mod R).Carrier := α.1 i i
  have h : (sl2Mod R).add x x = x := circle_cocycle_at α i i i hnd
  have h2 := congrArg (fun z => (sl2Mod R).add z ((sl2Mod R).neg x)) h
  rw [(sl2Mod R).add_assoc, rm_add_neg, rm_add_zero] at h2
  exact h2

private theorem circle_skew {R : CommRing0}
    (α : (AdZ1 (sl2CircleCover R) (sl2CircleBundle R)).Carrier) (i j : Fin 3) :
    α.1 j i = (sl2Mod R).neg (α.1 i j) := by
  have hnd : isDistinct3 i j i = false := by
    revert i j
    refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall rfl rfl rfl
  let x : (sl2Mod R).Carrier := α.1 i j
  let y : (sl2Mod R).Carrier := α.1 j i
  have h : (sl2Mod R).add x y = (sl2Mod R).zero :=
    (circle_cocycle_at α i j i hnd).trans (circle_diag_zero α i)
  have h2 := congrArg (fun z => (sl2Mod R).add ((sl2Mod R).neg x) z) h
  rw [← (sl2Mod R).add_assoc, (sl2Mod R).neg_add_cancel, (sl2Mod R).zero_add, rm_add_zero] at h2
  exact h2

private def circleHol {R : CommRing0}
    (α : (AdZ1 (sl2CircleCover R) (sl2CircleBundle R)).Carrier) : (sl2Mod R).Carrier :=
  (sl2Mod R).add (α.1 ⟨0, by decide⟩ ⟨1, by decide⟩)
    ((sl2Mod R).add (α.1 ⟨1, by decide⟩ ⟨2, by decide⟩) (α.1 ⟨2, by decide⟩ ⟨0, by decide⟩))

private def circleSecFn {R : CommRing0} (X : (sl2Mod R).Carrier) (i j : Fin 3) :
    (sl2Mod R).Carrier :=
  match i.val, j.val with
  | 2, 0 => X
  | 0, 2 => (sl2Mod R).neg X
  | _, _ => (sl2Mod R).zero

private def circleSec {R : CommRing0} (X : (sl2Mod R).Carrier) :
    (AdZ1 (sl2CircleCover R) (sl2CircleBundle R)).Carrier :=
  ⟨circleSecFn X, funext fun i => funext fun j => funext fun k => by
    revert i j k
    refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    all_goals
      first
      | rfl
      | (refine (circle_delta1_non_distinct (circleSecFn X) _ _ _ rfl).2 ?_
         simp only [circleSecFn]
         try rw [rm_neg_zero]
         try rw [(sl2Mod R).zero_add]
         try rw [rm_add_zero]
         try rw [rm_add_neg]
         try rw [(sl2Mod R).neg_add_cancel]
         try rw [rm_neg_neg]
         try rw [rm_add_neg]
         try rw [(sl2Mod R).neg_add_cancel]
         try rfl)⟩

private def sl2CircleH1Iso (R : CommRing0) :
    RLinIso R (AdH1 (sl2CircleCover R) (sl2CircleBundle R)) (sl2GrpWithAd R).lie.mod where
  toLin :=
    { toFun := Quot.lift circleHol (fun a₁ a₂ h => by
        obtain ⟨β, hβ⟩ := h
        have hsub : ∀ i j,
            (sl2Mod R).add (a₂.1 i j) ((sl2Mod R).neg (a₁.1 i j)) =
              (sl2Mod R).add (β i) ((sl2Mod R).neg (β j)) := fun i j => by
          have hij := congrFun (congrFun hβ i) j
          let b_i : (sl2Mod R).Carrier := β i
          let b_j : (sl2Mod R).Carrier := β j
          let u : (sl2Mod R).Carrier := a₂.1 i j
          let v : (sl2Mod R).Carrier := a₁.1 i j
          change (sl2Mod R).add u ((sl2Mod R).neg v) =
            (sl2Mod R).add b_i ((sl2Mod R).neg (((sl2GrpWithAd R).ad (sl2GrpWithAd R).grp.one).toLin.toFun b_j)) at hij
          rw [sl2_ad_one_mod R b_j] at hij
          exact hij
        let x01 : (sl2Mod R).Carrier := a₁.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        let x12 : (sl2Mod R).Carrier := a₁.1 ⟨1, by decide⟩ ⟨2, by decide⟩
        let x20 : (sl2Mod R).Carrier := a₁.1 ⟨2, by decide⟩ ⟨0, by decide⟩
        let y01 : (sl2Mod R).Carrier := a₂.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        let y12 : (sl2Mod R).Carrier := a₂.1 ⟨1, by decide⟩ ⟨2, by decide⟩
        let y20 : (sl2Mod R).Carrier := a₂.1 ⟨2, by decide⟩ ⟨0, by decide⟩
        let b0 : (sl2Mod R).Carrier := β ⟨0, by decide⟩
        let b1 : (sl2Mod R).Carrier := β ⟨1, by decide⟩
        let b2 : (sl2Mod R).Carrier := β ⟨2, by decide⟩
        have h01 : (sl2Mod R).add y01 ((sl2Mod R).neg x01) = (sl2Mod R).add b0 ((sl2Mod R).neg b1) :=
          hsub ⟨0, by decide⟩ ⟨1, by decide⟩
        have h12 : (sl2Mod R).add y12 ((sl2Mod R).neg x12) = (sl2Mod R).add b1 ((sl2Mod R).neg b2) :=
          hsub ⟨1, by decide⟩ ⟨2, by decide⟩
        have h20 : (sl2Mod R).add y20 ((sl2Mod R).neg x20) = (sl2Mod R).add b2 ((sl2Mod R).neg b0) :=
          hsub ⟨2, by decide⟩ ⟨0, by decide⟩
        apply Eq.symm
        apply (rm_sub_eq_zero_iff (sl2Mod R) _ _).1
        show (sl2Mod R).add ((sl2Mod R).add y01 ((sl2Mod R).add y12 y20))
          ((sl2Mod R).neg ((sl2Mod R).add x01 ((sl2Mod R).add x12 x20))) = (sl2Mod R).zero
        rw [rm_neg_add, rm_neg_add, rm_four (sl2Mod R) y01, rm_four (sl2Mod R) y12, h01, h12, h20]
        let M := sl2Mod R
        have h1 : M.add (M.add b1 (M.neg b2)) (M.add b2 (M.neg b0)) = M.add b1 (M.neg b0) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg b2), M.neg_add_cancel, M.zero_add]
        rw [h1, M.add_assoc, ← M.add_assoc (M.neg b1), M.neg_add_cancel, M.zero_add, rm_add_neg])
      map_zero := by
        show (sl2Mod R).add (sl2Mod R).zero ((sl2Mod R).add (sl2Mod R).zero (sl2Mod R).zero) = (sl2Mod R).zero
        rw [(sl2Mod R).zero_add, (sl2Mod R).zero_add]
      map_add := fun a b => by
        induction a using Quot.ind with | _ x =>
        induction b using Quot.ind with | _ y =>
        let x01 : (sl2Mod R).Carrier := x.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        let x12 : (sl2Mod R).Carrier := x.1 ⟨1, by decide⟩ ⟨2, by decide⟩
        let x20 : (sl2Mod R).Carrier := x.1 ⟨2, by decide⟩ ⟨0, by decide⟩
        let y01 : (sl2Mod R).Carrier := y.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        let y12 : (sl2Mod R).Carrier := y.1 ⟨1, by decide⟩ ⟨2, by decide⟩
        let y20 : (sl2Mod R).Carrier := y.1 ⟨2, by decide⟩ ⟨0, by decide⟩
        show (sl2Mod R).add ((sl2Mod R).add x01 y01)
          ((sl2Mod R).add ((sl2Mod R).add x12 y12) ((sl2Mod R).add x20 y20)) =
          (sl2Mod R).add ((sl2Mod R).add x01 ((sl2Mod R).add x12 x20))
            ((sl2Mod R).add y01 ((sl2Mod R).add y12 y20))
        rw [rm_four (sl2Mod R) x12 y12 x20 y20, rm_four (sl2Mod R) x01 y01]
      map_smul := fun c a => by
        induction a using Quot.ind with | _ x =>
        let x01 : (sl2Mod R).Carrier := x.1 ⟨0, by decide⟩ ⟨1, by decide⟩
        let x12 : (sl2Mod R).Carrier := x.1 ⟨1, by decide⟩ ⟨2, by decide⟩
        let x20 : (sl2Mod R).Carrier := x.1 ⟨2, by decide⟩ ⟨0, by decide⟩
        show (sl2Mod R).add ((sl2Mod R).smul c x01)
          ((sl2Mod R).add ((sl2Mod R).smul c x12) ((sl2Mod R).smul c x20)) =
          (sl2Mod R).smul c ((sl2Mod R).add x01 ((sl2Mod R).add x12 x20))
        rw [(sl2Mod R).smul_add, (sl2Mod R).smul_add] }
  invLin :=
    { toFun := fun X => Quot.mk _ (circleSec X)
      map_zero := congrArg (Quot.mk _) (Subtype.ext (funext fun i => funext fun j => by
        revert i j
        refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
        all_goals
          dsimp only [circleSec, circleSecFn, AdZ1, AdC1, sl2CircleCover, sl2GrpWithAd, sl2Lie]
          first | exact rm_neg_zero (sl2Mod R) | rfl))
      map_add := fun X Y => congrArg (Quot.mk _) (Subtype.ext (funext fun i => funext fun j => by
        revert i j
        refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
        all_goals
          dsimp only [circleSec, circleSecFn, AdZ1, AdC1, sl2CircleCover, sl2GrpWithAd, sl2Lie]
          first | exact rm_neg_add (sl2Mod R) X Y | exact ((sl2Mod R).zero_add _).symm | rfl))
      map_smul := fun s X => congrArg (Quot.mk _) (Subtype.ext (funext fun i => funext fun j => by
        let X' : (sl2Mod R).Carrier := X
        have hsz : (sl2Mod R).smul s (sl2Mod R).zero = (sl2Mod R).zero := by
          have hz : (sl2Mod R).add ((sl2Mod R).smul s (sl2Mod R).zero) ((sl2Mod R).smul s (sl2Mod R).zero) =
              (sl2Mod R).smul s (sl2Mod R).zero := by
            rw [← (sl2Mod R).smul_add, (sl2Mod R).zero_add]
          have hz2 := congrArg (fun z => (sl2Mod R).add ((sl2Mod R).neg ((sl2Mod R).smul s (sl2Mod R).zero)) z) hz
          rw [← (sl2Mod R).add_assoc, (sl2Mod R).neg_add_cancel, (sl2Mod R).zero_add] at hz2
          exact hz2
        have hsneg : (sl2Mod R).neg ((sl2Mod R).smul s X') = (sl2Mod R).smul s ((sl2Mod R).neg X') := by
          have h1 : (sl2Mod R).add ((sl2Mod R).smul s ((sl2Mod R).neg X')) ((sl2Mod R).smul s X') = (sl2Mod R).zero := by
            rw [← (sl2Mod R).smul_add, (sl2Mod R).neg_add_cancel, hsz]
          have h2 := congrArg (fun z => (sl2Mod R).add z ((sl2Mod R).neg ((sl2Mod R).smul s X'))) h1
          rw [(sl2Mod R).add_assoc, rm_add_neg, rm_add_zero, (sl2Mod R).zero_add] at h2
          exact h2.symm
        revert i j
        refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
        all_goals
          dsimp only [circleSec, circleSecFn, AdZ1, AdC1, sl2CircleCover, sl2GrpWithAd, sl2Lie]
          first | exact hsneg | exact hsz.symm | rfl)) }
  left_inv := fun a => by
    induction a using Quot.ind with | _ α =>
    apply Quot.sound
    let M := sl2Mod R
    let a01 : M.Carrier := α.1 ⟨0, by decide⟩ ⟨1, by decide⟩
    let a12 : M.Carrier := α.1 ⟨1, by decide⟩ ⟨2, by decide⟩
    let a20 : M.Carrier := α.1 ⟨2, by decide⟩ ⟨0, by decide⟩
    let β : Fin 3 → M.Carrier := fun i =>
      match i.val with
      | 0 => M.zero
      | 1 => M.neg a01
      | _ => M.neg (M.add a01 a12)
    refine ⟨β, funext fun i => funext fun j => ?_⟩
    show M.add (α.1 i j) (M.neg (circleSecFn (circleHol α) i j)) =
      M.add (β i) (M.neg (((sl2GrpWithAd R).ad (sl2GrpWithAd R).grp.one).toLin.toFun (β j)))
    rw [sl2_ad_one_mod R (β j)]
    revert i j
    refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    · have h00 : α.1 ⟨0, by decide⟩ ⟨0, by decide⟩ = M.zero := circle_diag_zero α ⟨0, by decide⟩
      change M.add (α.1 ⟨0, by decide⟩ ⟨0, by decide⟩) (M.neg M.zero) = M.add M.zero (M.neg M.zero)
      rw [h00]
    · dsimp only [circleSecFn, β]
      change M.add a01 (M.neg M.zero) = M.add M.zero (M.neg (M.neg a01))
      rw [rm_neg_zero, rm_add_zero, rm_neg_neg, M.zero_add]
    · dsimp only [circleSecFn, circleHol, β]
      have h02 : α.1 ⟨0, by decide⟩ ⟨2, by decide⟩ = M.neg a20 := circle_skew α ⟨2, by decide⟩ ⟨0, by decide⟩
      rw [h02]
      change M.add (M.neg a20) (M.neg (M.neg (M.add a01 (M.add a12 a20)))) =
        M.add M.zero (M.neg (M.neg (M.add a01 a12)))
      rw [rm_neg_neg, rm_neg_neg, M.zero_add, M.add_comm (M.neg a20),
          M.add_assoc a01, M.add_assoc a12, rm_add_neg, rm_add_zero]
    · have h10 : α.1 ⟨1, by decide⟩ ⟨0, by decide⟩ = M.neg a01 := circle_skew α ⟨0, by decide⟩ ⟨1, by decide⟩
      change M.add (α.1 ⟨1, by decide⟩ ⟨0, by decide⟩) (M.neg M.zero) = M.add (M.neg a01) (M.neg M.zero)
      rw [h10]
    · have h11 : α.1 ⟨1, by decide⟩ ⟨1, by decide⟩ = M.zero := circle_diag_zero α ⟨1, by decide⟩
      change M.add (α.1 ⟨1, by decide⟩ ⟨1, by decide⟩) (M.neg M.zero) = M.add (M.neg a01) (M.neg (M.neg a01))
      rw [h11, rm_neg_zero, M.zero_add, rm_add_neg]
    · dsimp only [circleSecFn, β]
      change M.add a12 (M.neg M.zero) = M.add (M.neg a01) (M.neg (M.neg (M.add a01 a12)))
      rw [rm_neg_zero, rm_add_zero, rm_neg_neg, ← M.add_assoc, M.neg_add_cancel, M.zero_add]
    · dsimp only [circleSecFn, circleHol, β]
      change M.add a20 (M.neg (M.add a01 (M.add a12 a20))) = M.add (M.neg (M.add a01 a12)) (M.neg M.zero)
      rw [rm_neg_zero, rm_add_zero, rm_neg_add, rm_neg_add, M.add_comm a20,
          M.add_assoc (M.neg a01), M.add_assoc (M.neg a12), M.neg_add_cancel,
          rm_add_zero, rm_neg_add]
    · dsimp only [circleSecFn, β]
      have h21 : α.1 ⟨2, by decide⟩ ⟨1, by decide⟩ = M.neg a12 := circle_skew α ⟨1, by decide⟩ ⟨2, by decide⟩
      rw [h21]
      change M.add (M.neg a12) (M.neg M.zero) = M.add (M.neg (M.add a01 a12)) (M.neg (M.neg a01))
      rw [rm_neg_zero, rm_add_zero, rm_neg_neg, rm_neg_add,
          M.add_comm (M.neg a01), M.add_assoc, M.neg_add_cancel, rm_add_zero]
    · have h22 : α.1 ⟨2, by decide⟩ ⟨2, by decide⟩ = M.zero := circle_diag_zero α ⟨2, by decide⟩
      change M.add (α.1 ⟨2, by decide⟩ ⟨2, by decide⟩) (M.neg M.zero) =
        M.add (M.neg (M.add a01 a12)) (M.neg (M.neg (M.add a01 a12)))
      rw [h22, rm_neg_zero, M.zero_add, rm_add_neg]
  right_inv := fun X => by
    let X' : (sl2Mod R).Carrier := X
    show (sl2Mod R).add (sl2Mod R).zero ((sl2Mod R).add (sl2Mod R).zero X') = X'
    rw [(sl2Mod R).zero_add, (sl2Mod R).zero_add]

private theorem pillar2_concrete_sl2 :
    ∀ (R : CommRing0),
      ∃ (G_SL2 : GrpWithAd R) (H_dual : Grp0)
        (D_circ : CoverGroupData R (Fin 3)) (P_circ : PrincipalBundle D_circ),
        IsSL2AdModel R G_SL2 ∧
        Nonempty (RLinIso R G_SL2.lie.mod (freeMod3 R)) ∧
        IsSL2DualMatGrp R H_dual ∧
        Nonempty (GrpIso H_dual (DualNumGrp G_SL2)) ∧
        (∀ i : Fin 3, D_circ.G1 i = G_SL2) ∧
        Nonempty (RLinIso R (TangentSpace D_circ P_circ) (freeMod3 R)) :=
  fun R =>
    ⟨sl2GrpWithAd R, sl2DualMatGrp R, sl2CircleCover R, sl2CircleBundle R,
     sl2_isModel R, ⟨sl2LieIsoFree3 R⟩, sl2Dual_isModel R, ⟨sl2DualIsoDualNum R⟩,
     fun _ => rfl,
     ⟨rLinIso_comp (ksIso (sl2CircleCover R) (sl2CircleBundle R))
        (rLinIso_comp (sl2CircleH1Iso R) (sl2LieIsoFree3 R))⟩⟩

/-! ### 4. Pillar 3: Riemann–Roch Dimension Consequence -/

private theorem pillar3_riemann_roch :
    ∀ (dimG g h0 h1 : Nat),
      g ≥ 2 → h0 = 0 →
      (Int.ofNat h0 - Int.ofNat h1 = Int.ofNat dimG * (1 - Int.ofNat g)) →
      h1 = dimG * (g - 1) ∧ (dimG = 3 → g = 2 → h1 = 3) := by
  intro dimG g h0 h1 hg hh0 hrr
  subst hh0
  have hsub : (1 : Int) - Int.ofNat g = - Int.ofNat (g - 1) := by
    cases g with
    | zero => omega
    | succ n =>
      change (1 : Int) - Int.ofNat (n + 1) = - Int.ofNat n
      have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [h1]
      omega
  rw [hsub] at hrr
  have hneg : Int.ofNat dimG * (- Int.ofNat (g - 1)) = - Int.ofNat (dimG * (g - 1)) := by
    rw [Int.mul_neg]
    rfl
  rw [hneg] at hrr
  have h0sub : Int.ofNat 0 - Int.ofNat h1 = - Int.ofNat h1 := Int.zero_sub _
  rw [h0sub] at hrr
  have hh1 : h1 = dimG * (g - 1) := Int.ofNat.inj (Int.neg_inj.mp hrr)
  exact ⟨hh1, fun hd hg2 => by subst hd; subst hg2; exact hh1⟩

end Helpers

end OMA.S_mo_145515

theorem OMA.solution : type_of% @OMA.S_mo_145515.main :=
  ⟨OMA.S_mo_145515.pillar1_general_ks,
   OMA.S_mo_145515.pillar2_concrete_sl2,
   OMA.S_mo_145515.pillar3_riemann_roch⟩
