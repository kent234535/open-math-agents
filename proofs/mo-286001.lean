import OMAStatements.S_mo_286001

/-!
# Proof of MathOverflow 286001: Easy Parts for Hilbert Class Field (Hilbert's Satz 94)

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of the main theorem:
1. Cyclic norm multiplicativity, telescoping vanishing on 1-coboundaries, and the abelian group
   structure on `H¹(G, A) = Z¹(G, A) / B¹(G, A)`.
2. Restricted abelian group structure and cyclic action on `U_L = ker(princL)`, well-definedness of
   `clExt : Cl(k) → Cl(L)` and `clKMul`, and the canonical group-isomorphism relation between
   `ker(Cl(k) → Cl(L))` and `H¹(G, U_L)` yielding Hilbert's Satz 94.
3. Explicit bijection `H¹(ℤ/2, ℤ) ≃ Bool` for the sign-inversion action `σ(k) = -k`.
-/

namespace OMA.P_mo_286001

open OMA.S_mo_286001

/-! ## Section 1: Abelian group and homomorphism lemmas -/

private theorem ab_mul_one {G : Type} (A : AbGrpStruct G) (a : G) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private theorem ab_mul_inv_cancel {G : Type} (A : AbGrpStruct G) (a : G) :
    A.mul a (A.inv a) = A.one := by
  rw [A.mul_comm, A.inv_mul_cancel]

private theorem ab_inv_one {G : Type} (A : AbGrpStruct G) : A.inv A.one = A.one := by
  have h := A.inv_mul_cancel A.one
  rw [ab_mul_one] at h
  exact h

private theorem ab_inv_unique {G : Type} (A : AbGrpStruct G) {a b : G}
    (h : A.mul a b = A.one) : b = A.inv a := by
  calc
    b = A.mul A.one b := (A.one_mul b).symm
    _ = A.mul (A.mul (A.inv a) a) b := by rw [A.inv_mul_cancel]
    _ = A.mul (A.inv a) (A.mul a b) := A.mul_assoc _ _ _
    _ = A.mul (A.inv a) A.one := by rw [h]
    _ = A.inv a := ab_mul_one A _

private theorem ab_inv_inv {G : Type} (A : AbGrpStruct G) (a : G) : A.inv (A.inv a) = a :=
  (ab_inv_unique A (A.inv_mul_cancel a)).symm

private theorem ab_mul_four {G : Type} (A : AbGrpStruct G) (a b c d : G) :
    A.mul (A.mul a b) (A.mul c d) = A.mul (A.mul a c) (A.mul b d) := by
  rw [A.mul_assoc, ← A.mul_assoc b c d, A.mul_comm b c, A.mul_assoc c b d, ← A.mul_assoc]

private theorem ab_inv_mul {G : Type} (A : AbGrpStruct G) (a b : G) :
    A.inv (A.mul a b) = A.mul (A.inv a) (A.inv b) := by
  symm
  apply ab_inv_unique A
  rw [ab_mul_four, ab_mul_inv_cancel, ab_mul_inv_cancel, A.one_mul]

private theorem ab_mul_inv_eq_one_iff {G : Type} (A : AbGrpStruct G) (a b : G) :
    A.mul a (A.inv b) = A.one ↔ a = b := by
  constructor
  · intro h
    calc
      a = A.mul a A.one := (ab_mul_one A a).symm
      _ = A.mul a (A.mul (A.inv b) b) := by rw [A.inv_mul_cancel]
      _ = A.mul (A.mul a (A.inv b)) b := (A.mul_assoc _ _ _).symm
      _ = A.mul A.one b := by rw [h]
      _ = b := A.one_mul b
  · intro h
    rw [h, ab_mul_inv_cancel]

private theorem abHom_map_one {G H : Type} {A : AbGrpStruct G} {B : AbGrpStruct H}
    (f : AbHom A B) : f.toFun A.one = B.one := by
  have h : B.mul (f.toFun A.one) (f.toFun A.one) = f.toFun A.one := by
    rw [← f.map_mul, A.one_mul]
  calc
    f.toFun A.one = B.mul (B.inv (f.toFun A.one)) (B.mul (f.toFun A.one) (f.toFun A.one)) := by
          rw [← B.mul_assoc, B.inv_mul_cancel, B.one_mul]
    _ = B.mul (B.inv (f.toFun A.one)) (f.toFun A.one) := by rw [h]
    _ = B.one := B.inv_mul_cancel _

private theorem abHom_map_inv {G H : Type} {A : AbGrpStruct G} {B : AbGrpStruct H}
    (f : AbHom A B) (a : G) : f.toFun (A.inv a) = B.inv (f.toFun a) := by
  apply ab_inv_unique B
  rw [← f.map_mul, ab_mul_inv_cancel, abHom_map_one]

/-! ## Section 2: Cyclic actions, norms, and `H¹(G, A)` -/

private theorem iterFun_map_mul {G : Type} {A : AbGrpStruct G} (f : AbHom A A)
    (k : Nat) (a b : G) :
    iterFun f.toFun k (A.mul a b) = A.mul (iterFun f.toFun k a) (iterFun f.toFun k b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterFun]
    rw [ih, f.map_mul]

private theorem iterFun_map_one {G : Type} {A : AbGrpStruct G} (f : AbHom A A) (k : Nat) :
    iterFun f.toFun k A.one = A.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterFun]
    rw [ih, abHom_map_one]

private theorem iterFun_map_inv {G : Type} {A : AbGrpStruct G} (f : AbHom A A)
    (k : Nat) (a : G) :
    iterFun f.toFun k (A.inv a) = A.inv (iterFun f.toFun k a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterFun]
    rw [ih, abHom_map_inv]

private theorem normMapAux_mul {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (k : Nat) (a b : G) :
    normMapAux act k (A.mul a b) = A.mul (normMapAux act k a) (normMapAux act k b) := by
  induction k with
  | zero => exact (A.one_mul A.one).symm
  | succ k ih =>
    simp only [normMapAux]
    rw [ih, iterFun_map_mul, ab_mul_four]

private theorem normMap_mul {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (a b : G) :
    normMap act (A.mul a b) = A.mul (normMap act a) (normMap act b) :=
  normMapAux_mul act n a b

private theorem normMapAux_one {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (k : Nat) : normMapAux act k A.one = A.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [normMapAux]
    rw [ih, iterFun_map_one, A.one_mul]

private theorem normMap_one {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A) :
    normMap act A.one = A.one :=
  normMapAux_one act n

private theorem normMapAux_inv {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (k : Nat) (a : G) :
    normMapAux act k (A.inv a) = A.inv (normMapAux act k a) := by
  induction k with
  | zero => exact (ab_inv_one A).symm
  | succ k ih =>
    simp only [normMapAux]
    rw [ih, iterFun_map_inv, ab_inv_mul]

private theorem normMap_inv {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (a : G) : normMap act (A.inv a) = A.inv (normMap act a) :=
  normMapAux_inv act n a

private theorem normMapAux_coboundary {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) (k : Nat) (b : G) :
    normMapAux act k (A.mul (act.sigma.toFun b) (A.inv b)) =
    A.mul (iterFun act.sigma.toFun k b) (A.inv b) := by
  induction k with
  | zero =>
    simp only [normMapAux, iterFun]
    exact (ab_mul_inv_cancel A b).symm
  | succ k ih =>
    simp only [normMapAux]
    rw [ih, iterFun_map_mul, iterFun_map_inv]
    have hshift : iterFun act.sigma.toFun k (act.sigma.toFun b) =
                  iterFun act.sigma.toFun (k + 1) b := by
      clear ih
      induction k with
      | zero => rfl
      | succ j ihj =>
        simp only [iterFun]
        exact congrArg act.sigma.toFun ihj
    rw [hshift, ab_mul_four, A.mul_comm (iterFun act.sigma.toFun k b) (iterFun act.sigma.toFun (k + 1) b),
        A.mul_assoc, A.mul_comm (A.inv b) (A.inv (iterFun act.sigma.toFun k b)),
        ← A.mul_assoc (iterFun act.sigma.toFun k b), ab_mul_inv_cancel, A.one_mul]

private theorem coboundary_isCocycle {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) (a : G) (h : IsCoboundary act a) : IsCocycle act a := by
  rcases h with ⟨b, rfl⟩
  show normMapAux act n (A.mul (act.sigma.toFun b) (A.inv b)) = A.one
  rw [normMapAux_coboundary, act.sigma_pow_n, ab_mul_inv_cancel]

private theorem coboundary_one {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) : IsCoboundary act A.one :=
  ⟨A.one, by rw [abHom_map_one, ab_inv_one, A.one_mul]⟩

private theorem coboundary_mul {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) {a b : G} (ha : IsCoboundary act a) (hb : IsCoboundary act b) :
    IsCoboundary act (A.mul a b) := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  refine ⟨A.mul x y, ?_⟩
  rw [act.sigma.map_mul, ab_inv_mul, ab_mul_four]

private theorem coboundary_inv {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) {a : G} (ha : IsCoboundary act a) :
    IsCoboundary act (A.inv a) := by
  rcases ha with ⟨x, rfl⟩
  refine ⟨A.inv x, ?_⟩
  rw [abHom_map_inv, ab_inv_inv, ab_inv_mul, ab_inv_inv]

private theorem h1Rel_refl {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) (x : Cocycle act) : H1Rel act x x := by
  show IsCoboundary act (A.mul x.1 (A.inv x.1))
  rw [ab_mul_inv_cancel]
  exact coboundary_one act

private theorem h1Rel_symm {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) {x y : Cocycle act} (h : H1Rel act x y) : H1Rel act y x := by
  have hinv := coboundary_inv act h
  show IsCoboundary act (A.mul y.1 (A.inv x.1))
  have heq : A.inv (A.mul x.1 (A.inv y.1)) = A.mul y.1 (A.inv x.1) := by
    rw [ab_inv_mul, ab_inv_inv, A.mul_comm]
  rw [heq] at hinv
  exact hinv

private theorem h1Rel_trans {n : Nat} {G : Type} {A : AbGrpStruct G}
    (act : CyclicAct n A) {x y z : Cocycle act}
    (h1 : H1Rel act x y) (h2 : H1Rel act y z) : H1Rel act x z := by
  have hm := coboundary_mul act h1 h2
  have heq : A.mul (A.mul x.1 (A.inv y.1)) (A.mul y.1 (A.inv z.1)) = A.mul x.1 (A.inv z.1) := by
    rw [A.mul_assoc, ← A.mul_assoc (A.inv y.1) y.1, A.inv_mul_cancel, A.one_mul]
  rw [heq] at hm
  exact hm

private def cocycleOne {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A) :
    Cocycle act :=
  ⟨A.one, normMap_one act⟩

private def cocycleMul {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (x y : Cocycle act) : Cocycle act :=
  ⟨A.mul x.1 y.1, by
    show normMap act (A.mul x.1 y.1) = A.one
    rw [normMap_mul, x.2, y.2, A.one_mul]⟩

private def cocycleInv {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (x : Cocycle act) : Cocycle act :=
  ⟨A.inv x.1, by
    show normMap act (A.inv x.1) = A.one
    rw [normMap_inv, x.2, ab_inv_one]⟩

private def h1MulAux {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A)
    (x : Cocycle act) : H1 act → H1 act :=
  Quot.lift (fun y => Quot.mk (H1Rel act) (cocycleMul act x y)) (by
    intro y₁ y₂ hy
    apply Quot.sound
    show IsCoboundary act (A.mul (A.mul x.1 y₁.1) (A.inv (A.mul x.1 y₂.1)))
    rw [ab_inv_mul, ab_mul_four, ab_mul_inv_cancel, A.one_mul]
    exact hy)

private def h1Mul {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A) :
    H1 act → H1 act → H1 act :=
  Quot.lift (h1MulAux act) (by
    intro x₁ x₂ hx
    funext q
    refine Quot.inductionOn q (fun y => ?_)
    apply Quot.sound
    show IsCoboundary act (A.mul (A.mul x₁.1 y.1) (A.inv (A.mul x₂.1 y.1)))
    rw [ab_inv_mul, ab_mul_four, ab_mul_inv_cancel, ab_mul_one]
    exact hx)

private def h1Inv {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A) :
    H1 act → H1 act :=
  Quot.lift (fun x => Quot.mk (H1Rel act) (cocycleInv act x)) (by
    intro x₁ x₂ hx
    apply Quot.sound
    show IsCoboundary act (A.mul (A.inv x₁.1) (A.inv (A.inv x₂.1)))
    rw [ab_inv_inv, A.mul_comm]
    exact h1Rel_symm act hx)

private def h1Grp {n : Nat} {G : Type} {A : AbGrpStruct G} (act : CyclicAct n A) :
    AbGrpStruct (H1 act) where
  mul := h1Mul act
  one := Quot.mk (H1Rel act) (cocycleOne act)
  inv := h1Inv act
  mul_assoc := fun x y z => by
    refine Quot.inductionOn x (fun a => ?_)
    refine Quot.inductionOn y (fun b => ?_)
    refine Quot.inductionOn z (fun c => ?_)
    apply Quot.sound
    show IsCoboundary act (A.mul (A.mul (A.mul a.1 b.1) c.1) (A.inv (A.mul a.1 (A.mul b.1 c.1))))
    rw [A.mul_assoc a.1 b.1 c.1, ab_mul_inv_cancel]
    exact coboundary_one act
  one_mul := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    show IsCoboundary act (A.mul (A.mul A.one a.1) (A.inv a.1))
    rw [A.one_mul, ab_mul_inv_cancel]
    exact coboundary_one act
  mul_comm := fun x y => by
    refine Quot.inductionOn x (fun a => ?_)
    refine Quot.inductionOn y (fun b => ?_)
    apply Quot.sound
    show IsCoboundary act (A.mul (A.mul a.1 b.1) (A.inv (A.mul b.1 a.1)))
    rw [A.mul_comm a.1 b.1, ab_mul_inv_cancel]
    exact coboundary_one act
  inv_mul_cancel := fun x => by
    refine Quot.inductionOn x (fun a => ?_)
    apply Quot.sound
    show IsCoboundary act (A.mul (A.mul (A.inv a.1) a.1) (A.inv A.one))
    rw [A.inv_mul_cancel, ab_inv_one, A.one_mul]
    exact coboundary_one act

/-! ## Section 3: Hilbert's Satz 94 (`ker(Cl(k) → Cl(L)) ≅ H¹(G, U_L)`) -/

private def unitGrp {n : Nat} (E : UnramifiedCyclicExtData n) : AbGrpStruct (UnitL E) where
  mul := fun x y => ⟨E.Lmul.mul x.1 y.1, by rw [E.princL.map_mul, x.2, y.2, E.IL.one_mul]⟩
  one := ⟨E.Lmul.one, abHom_map_one E.princL⟩
  inv := fun x => ⟨E.Lmul.inv x.1, by rw [abHom_map_inv, x.2, ab_inv_one]⟩
  mul_assoc := fun a b c => Subtype.ext (E.Lmul.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (E.Lmul.one_mul a.1)
  mul_comm := fun a b => Subtype.ext (E.Lmul.mul_comm a.1 b.1)
  inv_mul_cancel := fun a => Subtype.ext (E.Lmul.inv_mul_cancel a.1)

private def unitAct {n : Nat} (E : UnramifiedCyclicExtData n) : CyclicAct n (unitGrp E) where
  sigma :=
    { toFun := fun x =>
        ⟨E.actL.sigma.toFun x.1, by rw [E.princL_equiv, x.2, abHom_map_one]⟩
      map_mul := fun a b => Subtype.ext (E.actL.sigma.map_mul a.1 b.1) }
  sigma_pow_n := fun a => by
    apply Subtype.ext
    have hiter : ∀ k : Nat, (iterFun (fun x : UnitL E =>
        (⟨E.actL.sigma.toFun x.1, by rw [E.princL_equiv, x.2, abHom_map_one]⟩ : UnitL E)) k a).1 =
        iterFun E.actL.sigma.toFun k a.1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [iterFun]
        exact congrArg E.actL.sigma.toFun ih
    rw [hiter n]
    exact E.actL.sigma_pow_n a.1

private theorem unit_iterFun_val {n : Nat} (E : UnramifiedCyclicExtData n)
    (k : Nat) (u : UnitL E) :
    (iterFun (unitAct E).sigma.toFun k u).1 = iterFun E.actL.sigma.toFun k u.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterFun]
    exact congrArg E.actL.sigma.toFun ih

private theorem unit_normMapAux_val {n : Nat} (E : UnramifiedCyclicExtData n)
    (k : Nat) (u : UnitL E) :
    (normMapAux (unitAct E) k u).1 = normMapAux E.actL k u.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [normMapAux]
    change E.Lmul.mul (normMapAux (unitAct E) k u).1 (iterFun (unitAct E).sigma.toFun k u).1 =
           E.Lmul.mul (normMapAux E.actL k u.1) (iterFun E.actL.sigma.toFun k u.1)
    rw [ih, unit_iterFun_val]

private theorem unit_isCocycle_iff {n : Nat} (E : UnramifiedCyclicExtData n) (u : UnitL E) :
    IsCocycle (unitAct E) u ↔ IsCocycle E.actL u.1 := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change (normMapAux (unitAct E) n u).1 = E.Lmul.one at hv
    rw [unit_normMapAux_val] at hv
    exact hv
  · intro h
    apply Subtype.ext
    show (normMapAux (unitAct E) n u).1 = E.Lmul.one
    rw [unit_normMapAux_val]
    exact h

private theorem clLRel_symm {n : Nat} (E : UnramifiedCyclicExtData n)
    {I J : E.ILCarrier} (h : ClLRel E I J) : ClLRel E J I := by
  rcases h with ⟨α, hα⟩
  refine ⟨E.Lmul.inv α, ?_⟩
  rw [abHom_map_inv, ← hα, ab_inv_mul, ab_inv_inv, E.IL.mul_comm]

private def clExt {n : Nat} (E : UnramifiedCyclicExtData n) : ClK E → ClL E :=
  Quot.lift (fun a => Quot.mk (ClLRel E) (E.extI.toFun a)) (by
    intro a b hab
    rcases hab with ⟨x, _, hx⟩
    apply Quot.sound
    refine ⟨x, ?_⟩
    rw [← hx, E.extI.map_mul, abHom_map_inv])

private def clLIsTriv {n : Nat} (E : UnramifiedCyclicExtData n) : ClL E → Prop :=
  Quot.lift (fun J => ∃ α : E.LCarrier, J = E.princL.toFun α) (by
    intro I J hIJ
    apply propext
    constructor
    · intro ⟨α, hα⟩
      rcases clLRel_symm E hIJ with ⟨β, hβ⟩
      refine ⟨E.Lmul.mul β α, ?_⟩
      rw [E.princL.map_mul, ← hβ, ← hα, E.IL.mul_assoc, E.IL.inv_mul_cancel, ab_mul_one]
    · intro ⟨β, hβ⟩
      rcases hIJ with ⟨α, hα⟩
      refine ⟨E.Lmul.mul α β, ?_⟩
      rw [E.princL.map_mul, ← hα, ← hβ, E.IL.mul_assoc, E.IL.inv_mul_cancel, ab_mul_one])

private def clKMulAux {n : Nat} (E : UnramifiedCyclicExtData n) (a : E.IkCarrier) :
    ClK E → ClK E :=
  Quot.lift (fun b => Quot.mk (ClKRel E) (E.Ik.mul a b)) (by
    intro b₁ b₂ hb
    apply Quot.sound
    show IsPrincipalK E (E.Ik.mul (E.Ik.mul a b₁) (E.Ik.inv (E.Ik.mul a b₂)))
    rw [ab_inv_mul, ab_mul_four, ab_mul_inv_cancel, E.Ik.one_mul]
    exact hb)

private def clKMul {n : Nat} (E : UnramifiedCyclicExtData n) : ClK E → ClK E → ClK E :=
  Quot.lift (clKMulAux E) (by
    intro a₁ a₂ ha
    funext q
    refine Quot.inductionOn q (fun b => ?_)
    apply Quot.sound
    show IsPrincipalK E (E.Ik.mul (E.Ik.mul a₁ b) (E.Ik.inv (E.Ik.mul a₂ b)))
    rw [ab_inv_mul, ab_mul_four, ab_mul_inv_cancel, ab_mul_one]
    exact ha)

private def capUnit {n : Nat} (E : UnramifiedCyclicExtData n)
    (a : E.IkCarrier) (α : E.LCarrier) (hα : E.extI.toFun a = E.princL.toFun α) :
    Cocycle (unitAct E) :=
  ⟨⟨E.Lmul.mul (E.actL.sigma.toFun α) (E.Lmul.inv α), by
      rw [E.princL.map_mul, E.princL_equiv, abHom_map_inv, ← hα, E.extI_inv, ab_mul_inv_cancel]⟩,
   (unit_isCocycle_iff E _).mpr (coboundary_isCocycle E.actL _ ⟨α, rfl⟩)⟩

private def satz94Raw {n : Nat} (E : UnramifiedCyclicExtData n)
    (a : E.IkCarrier) (u : Cocycle (unitAct E)) : Prop :=
  ∃ (α : E.LCarrier) (hα : E.extI.toFun a = E.princL.toFun α),
    H1Rel (unitAct E) (capUnit E a α hα) u

private theorem capUnit_rel_of_eq {n : Nat} (E : UnramifiedCyclicExtData n)
    (a : E.IkCarrier) (α₁ α₂ : E.LCarrier)
    (h₁ : E.extI.toFun a = E.princL.toFun α₁)
    (h₂ : E.extI.toFun a = E.princL.toFun α₂) :
    H1Rel (unitAct E) (capUnit E a α₁ h₁) (capUnit E a α₂ h₂) := by
  let v : UnitL E :=
    ⟨E.Lmul.mul α₁ (E.Lmul.inv α₂), by
      rw [E.princL.map_mul, abHom_map_inv, ← h₁, ← h₂, ab_mul_inv_cancel]⟩
  refine ⟨v, ?_⟩
  apply Subtype.ext
  change E.Lmul.mul (E.Lmul.mul (E.actL.sigma.toFun α₁) (E.Lmul.inv α₁))
           (E.Lmul.inv (E.Lmul.mul (E.actL.sigma.toFun α₂) (E.Lmul.inv α₂))) =
         E.Lmul.mul (E.actL.sigma.toFun (E.Lmul.mul α₁ (E.Lmul.inv α₂)))
           (E.Lmul.inv (E.Lmul.mul α₁ (E.Lmul.inv α₂)))
  rw [E.actL.sigma.map_mul, abHom_map_inv, ab_inv_mul, ab_inv_mul, ab_mul_four]

private def satz94RelAux {n : Nat} (E : UnramifiedCyclicExtData n) (a : E.IkCarrier) :
    H1 (unitAct E) → Prop :=
  Quot.lift (satz94Raw E a) (by
    intro u₁ u₂ hu
    apply propext
    constructor
    · intro ⟨α, hα, hrel⟩
      exact ⟨α, hα, h1Rel_trans (unitAct E) hrel hu⟩
    · intro ⟨α, hα, hrel⟩
      exact ⟨α, hα, h1Rel_trans (unitAct E) hrel (h1Rel_symm (unitAct E) hu)⟩)

private def satz94Rel {n : Nat} (E : UnramifiedCyclicExtData n) :
    ClK E → H1 (unitAct E) → Prop :=
  Quot.lift (satz94RelAux E) (by
    intro a₁ a₂ ha
    rcases ha with ⟨x, hx_fix, hx_princ⟩
    funext h
    refine Quot.inductionOn h (fun u => ?_)
    apply propext
    constructor
    · intro ⟨α₁, hα₁, hrel⟩
      let α₂ := E.Lmul.mul α₁ (E.Lmul.inv x)
      have hα₂ : E.extI.toFun a₂ = E.princL.toFun α₂ := by
        rw [E.princL.map_mul, abHom_map_inv, ← hα₁, ← hx_princ,
            E.extI.map_mul, abHom_map_inv, ab_inv_mul, ab_inv_inv,
            E.IL.mul_comm (E.IL.inv (E.extI.toFun a₁)),
            ← E.IL.mul_assoc, E.IL.mul_comm (E.extI.toFun a₁) (E.extI.toFun a₂),
            E.IL.mul_assoc, ab_mul_inv_cancel, ab_mul_one]
      refine ⟨α₂, hα₂, ?_⟩
      have heq : capUnit E a₂ α₂ hα₂ = capUnit E a₁ α₁ hα₁ := by
        apply Subtype.ext
        apply Subtype.ext
        change E.Lmul.mul (E.actL.sigma.toFun (E.Lmul.mul α₁ (E.Lmul.inv x)))
                 (E.Lmul.inv (E.Lmul.mul α₁ (E.Lmul.inv x))) =
               E.Lmul.mul (E.actL.sigma.toFun α₁) (E.Lmul.inv α₁)
        rw [E.actL.sigma.map_mul, abHom_map_inv, hx_fix, ab_inv_mul, ab_inv_inv,
            ab_mul_four, E.Lmul.inv_mul_cancel, ab_mul_one]
      rw [heq]
      exact hrel
    · intro ⟨α₂, hα₂, hrel⟩
      let α₁ := E.Lmul.mul α₂ x
      have hα₁ : E.extI.toFun a₁ = E.princL.toFun α₁ := by
        rw [E.princL.map_mul, ← hα₂, ← hx_princ, E.extI.map_mul, abHom_map_inv,
            E.IL.mul_comm (E.extI.toFun a₁), ← E.IL.mul_assoc, ab_mul_inv_cancel, E.IL.one_mul]
      refine ⟨α₁, hα₁, ?_⟩
      have heq : capUnit E a₁ α₁ hα₁ = capUnit E a₂ α₂ hα₂ := by
        apply Subtype.ext
        apply Subtype.ext
        change E.Lmul.mul (E.actL.sigma.toFun (E.Lmul.mul α₂ x))
                 (E.Lmul.inv (E.Lmul.mul α₂ x)) =
               E.Lmul.mul (E.actL.sigma.toFun α₂) (E.Lmul.inv α₂)
        rw [E.actL.sigma.map_mul, hx_fix, ab_inv_mul, ab_mul_four, ab_mul_inv_cancel, ab_mul_one]
      rw [heq]
      exact hrel)

/-! ## Section 4: Explicit bijection `H¹(ℤ/2, ℤ) ≃ Bool` -/

private theorem intSign_isCocycle (k : Int) : IsCocycle intSignAct k := by
  show (0 + k) + (-k) = 0
  omega

private theorem intSign_coboundary_iff (a : Int) :
    IsCoboundary intSignAct a ↔ a % 2 = 0 := by
  constructor
  · intro ⟨b, hb⟩
    change a = (-b) + (-b) at hb
    omega
  · intro ha
    refine ⟨-(a / 2), ?_⟩
    change a = (-(-(a / 2))) + (-(-(a / 2)))
    omega

private def h1IntToBool : H1 intSignAct → Bool :=
  Quot.lift (fun x => x.1 % 2 != 0) (by
    intro x y hxy
    have heven : (x.1 + (-y.1)) % 2 = 0 := (intSign_coboundary_iff _).mp hxy
    cases hx : (x.1 % 2 == 0) <;> cases hy : (y.1 % 2 == 0)
    · simp [bne, hx, hy]
    · exfalso
      have h1 : x.1 % 2 ≠ 0 := by intro h; rw [h] at hx; exact Bool.noConfusion hx
      have h2 : y.1 % 2 = 0 := beq_iff_eq.mp hy
      omega
    · exfalso
      have h1 : x.1 % 2 = 0 := beq_iff_eq.mp hx
      have h2 : y.1 % 2 ≠ 0 := by intro h; rw [h] at hy; exact Bool.noConfusion hy
      omega
    · simp [bne, hx, hy])

private def h1IntOfBool : Bool → H1 intSignAct
  | false => Quot.mk (H1Rel intSignAct) ⟨0, intSign_isCocycle 0⟩
  | true => Quot.mk (H1Rel intSignAct) ⟨1, intSign_isCocycle 1⟩

end OMA.P_mo_286001

/-- Complete constructive proof of the main theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_286001.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n G A act
    refine ⟨OMA.P_mo_286001.normMap_mul act, OMA.P_mo_286001.coboundary_isCocycle act, ?_⟩
    exact ⟨OMA.P_mo_286001.h1Grp act, OMA.P_mo_286001.cocycleOne act, rfl, rfl,
      fun x y => ⟨OMA.P_mo_286001.cocycleMul act x y, rfl, rfl⟩⟩
  · intro n E h90
    let uGrp := OMA.P_mo_286001.unitGrp E
    let uAct := OMA.P_mo_286001.unitAct E
    let h1G := OMA.P_mo_286001.h1Grp uAct
    refine ⟨uGrp, uAct, h1G, OMA.P_mo_286001.clKMul E, OMA.P_mo_286001.clExt E,
      OMA.P_mo_286001.satz94Rel E,
      fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Support equals ker(clExt)
      intro c
      refine Quot.inductionOn c (fun a => ?_)
      constructor
      · intro ⟨h, hR⟩
        refine Quot.inductionOn h (fun u hRu => ?_) hR
        rcases hRu with ⟨α, hα, _⟩
        apply Quot.sound
        refine ⟨α, ?_⟩
        rw [OMA.P_mo_286001.ab_inv_one, OMA.P_mo_286001.ab_mul_one, hα]
      · intro hker
        have htriv : OMA.P_mo_286001.clLIsTriv E (OMA.P_mo_286001.clExt E (Quot.mk _ a)) := by
          rw [hker]
          exact ⟨E.Lmul.one, (OMA.P_mo_286001.abHom_map_one E.princL).symm⟩
        rcases htriv with ⟨α, hα⟩
        exact ⟨Quot.mk (OMA.S_mo_286001.H1Rel uAct) (OMA.P_mo_286001.capUnit E a α hα),
          ⟨α, hα, OMA.P_mo_286001.h1Rel_refl uAct _⟩⟩
    · -- Single-valuedness
      intro c h₁ h₂ hR₁ hR₂
      refine Quot.inductionOn c (fun a hR₁ hR₂ => ?_) hR₁ hR₂
      refine Quot.inductionOn h₁ (fun u₁ hR₁ => ?_) hR₁
      refine Quot.inductionOn h₂ (fun u₂ hR₂ => ?_) hR₂
      rcases hR₁ with ⟨α₁, hα₁, hrel₁⟩
      rcases hR₂ with ⟨α₂, hα₂, hrel₂⟩
      apply Quot.sound
      exact OMA.P_mo_286001.h1Rel_trans uAct
        (OMA.P_mo_286001.h1Rel_symm uAct hrel₁)
        (OMA.P_mo_286001.h1Rel_trans uAct
          (OMA.P_mo_286001.capUnit_rel_of_eq E a α₁ α₂ hα₁ hα₂) hrel₂)
    · -- Injectivity
      intro c₁ c₂ h hR₁ hR₂
      refine Quot.inductionOn c₁ (fun a₁ hR₁ => ?_) hR₁
      refine Quot.inductionOn c₂ (fun a₂ hR₂ => ?_) hR₂
      refine Quot.inductionOn h (fun u hR₁ hR₂ => ?_) hR₁ hR₂
      rcases hR₁ with ⟨α₁, hα₁, hrel₁⟩
      rcases hR₂ with ⟨α₂, hα₂, hrel₂⟩
      have hrel12 : OMA.S_mo_286001.H1Rel uAct
          (OMA.P_mo_286001.capUnit E a₁ α₁ hα₁)
          (OMA.P_mo_286001.capUnit E a₂ α₂ hα₂) :=
        OMA.P_mo_286001.h1Rel_trans uAct hrel₁ (OMA.P_mo_286001.h1Rel_symm uAct hrel₂)
      rcases hrel12 with ⟨v, hv⟩
      have hv_val := congrArg Subtype.val hv
      change E.Lmul.mul (E.Lmul.mul (E.actL.sigma.toFun α₁) (E.Lmul.inv α₁))
               (E.Lmul.inv (E.Lmul.mul (E.actL.sigma.toFun α₂) (E.Lmul.inv α₂))) =
             E.Lmul.mul (E.actL.sigma.toFun v.1) (E.Lmul.inv v.1) at hv_val
      apply Quot.sound
      let x := E.Lmul.mul (E.Lmul.mul α₁ (E.Lmul.inv α₂)) (E.Lmul.inv v.1)
      refine ⟨x, ?_, ?_⟩
      · have hmul : E.Lmul.mul (E.actL.sigma.toFun x) (E.Lmul.inv x) = E.Lmul.one := by
          change E.Lmul.mul
            (E.actL.sigma.toFun (E.Lmul.mul (E.Lmul.mul α₁ (E.Lmul.inv α₂)) (E.Lmul.inv v.1)))
            (E.Lmul.inv (E.Lmul.mul (E.Lmul.mul α₁ (E.Lmul.inv α₂)) (E.Lmul.inv v.1))) =
            E.Lmul.one
          rw [E.actL.sigma.map_mul, E.actL.sigma.map_mul,
              OMA.P_mo_286001.abHom_map_inv, OMA.P_mo_286001.abHom_map_inv,
              OMA.P_mo_286001.ab_inv_mul, OMA.P_mo_286001.ab_inv_mul]
          rw [OMA.P_mo_286001.ab_mul_four E.Lmul
                (E.Lmul.mul (E.actL.sigma.toFun α₁) (E.Lmul.inv (E.actL.sigma.toFun α₂)))
                (E.Lmul.inv (E.actL.sigma.toFun v.1))
                (E.Lmul.mul (E.Lmul.inv α₁) (E.Lmul.inv (E.Lmul.inv α₂)))
                (E.Lmul.inv (E.Lmul.inv v.1))]
          rw [OMA.P_mo_286001.ab_mul_four E.Lmul
                (E.actL.sigma.toFun α₁) (E.Lmul.inv (E.actL.sigma.toFun α₂))
                (E.Lmul.inv α₁) (E.Lmul.inv (E.Lmul.inv α₂))]
          rw [← OMA.P_mo_286001.ab_inv_mul E.Lmul (E.actL.sigma.toFun α₂) (E.Lmul.inv α₂),
              hv_val,
              ← OMA.P_mo_286001.ab_inv_mul E.Lmul (E.actL.sigma.toFun v.1) (E.Lmul.inv v.1),
              OMA.P_mo_286001.ab_mul_inv_cancel]
        exact (OMA.P_mo_286001.ab_mul_inv_eq_one_iff E.Lmul _ _).mp hmul
      · rw [E.extI.map_mul, OMA.P_mo_286001.abHom_map_inv,
            E.princL.map_mul, E.princL.map_mul,
            OMA.P_mo_286001.abHom_map_inv, OMA.P_mo_286001.abHom_map_inv,
            v.2, OMA.P_mo_286001.ab_inv_one, OMA.P_mo_286001.ab_mul_one, hα₁, hα₂]
    · -- Surjectivity (using Hilbert's Theorem 90 + unramifiedness)
      intro h
      refine Quot.inductionOn h (fun u => ?_)
      have hcoc : OMA.S_mo_286001.IsCocycle E.actL u.1.1 :=
        (OMA.P_mo_286001.unit_isCocycle_iff E u.1).mp u.2
      rcases h90 u.1.1 hcoc with ⟨α, hα_eq⟩
      have hinv : E.actI.sigma.toFun (E.princL.toFun α) = E.princL.toFun α := by
        rw [← E.princL_equiv]
        have hmul : E.actL.sigma.toFun α = E.Lmul.mul u.1.1 α := by
          rw [hα_eq, E.Lmul.mul_assoc, E.Lmul.inv_mul_cancel, OMA.P_mo_286001.ab_mul_one]
        rw [hmul, E.princL.map_mul, u.1.2, E.IL.one_mul]
      rcases E.unramified (E.princL.toFun α) hinv with ⟨a, ha⟩
      refine ⟨Quot.mk (OMA.S_mo_286001.ClKRel E) a, ⟨α, ha, ?_⟩⟩
      have heq : OMA.P_mo_286001.capUnit E a α ha = u := by
        apply Subtype.ext
        apply Subtype.ext
        exact hα_eq.symm
      rw [heq]
      exact OMA.P_mo_286001.h1Rel_refl uAct u
    · -- Multiplicativity
      intro c₁ c₂ h₁ h₂ hR₁ hR₂
      refine Quot.inductionOn c₁ (fun a₁ hR₁ => ?_) hR₁
      refine Quot.inductionOn c₂ (fun a₂ hR₂ => ?_) hR₂
      refine Quot.inductionOn h₁ (fun u₁ hR₁ => ?_) hR₁
      refine Quot.inductionOn h₂ (fun u₂ hR₂ => ?_) hR₂
      rcases hR₁ with ⟨α₁, hα₁, hrel₁⟩
      rcases hR₂ with ⟨α₂, hα₂, hrel₂⟩
      have hα12 : E.extI.toFun (E.Ik.mul a₁ a₂) = E.princL.toFun (E.Lmul.mul α₁ α₂) := by
        rw [E.extI.map_mul, E.princL.map_mul, hα₁, hα₂]
      refine ⟨E.Lmul.mul α₁ α₂, hα12, ?_⟩
      have heq : OMA.P_mo_286001.capUnit E (E.Ik.mul a₁ a₂) (E.Lmul.mul α₁ α₂) hα12 =
                 OMA.P_mo_286001.cocycleMul uAct
                   (OMA.P_mo_286001.capUnit E a₁ α₁ hα₁)
                   (OMA.P_mo_286001.capUnit E a₂ α₂ hα₂) := by
        apply Subtype.ext
        apply Subtype.ext
        change E.Lmul.mul (E.actL.sigma.toFun (E.Lmul.mul α₁ α₂))
                 (E.Lmul.inv (E.Lmul.mul α₁ α₂)) =
               E.Lmul.mul (E.Lmul.mul (E.actL.sigma.toFun α₁) (E.Lmul.inv α₁))
                 (E.Lmul.mul (E.actL.sigma.toFun α₂) (E.Lmul.inv α₂))
        rw [E.actL.sigma.map_mul, OMA.P_mo_286001.ab_inv_mul, OMA.P_mo_286001.ab_mul_four]
      rw [heq]
      show OMA.S_mo_286001.IsCoboundary uAct
        (uGrp.mul (uGrp.mul (OMA.P_mo_286001.capUnit E a₁ α₁ hα₁).1 (OMA.P_mo_286001.capUnit E a₂ α₂ hα₂).1)
          (uGrp.inv (uGrp.mul u₁.1 u₂.1)))
      rw [OMA.P_mo_286001.ab_inv_mul, OMA.P_mo_286001.ab_mul_four]
      exact OMA.P_mo_286001.coboundary_mul uAct hrel₁ hrel₂
    · -- Principal class maps to trivial cohomology class
      have h1 : E.extI.toFun E.Ik.one = E.princL.toFun E.Lmul.one := by
        rw [OMA.P_mo_286001.abHom_map_one, OMA.P_mo_286001.abHom_map_one]
      refine ⟨E.Lmul.one, h1, ?_⟩
      have heq : OMA.P_mo_286001.capUnit E E.Ik.one E.Lmul.one h1 =
                 OMA.P_mo_286001.cocycleOne uAct := by
        apply Subtype.ext
        apply Subtype.ext
        change E.Lmul.mul (E.actL.sigma.toFun E.Lmul.one) (E.Lmul.inv E.Lmul.one) = E.Lmul.one
        rw [OMA.P_mo_286001.abHom_map_one, OMA.P_mo_286001.ab_inv_one, E.Lmul.one_mul]
      rw [heq]
      exact OMA.P_mo_286001.h1Rel_refl uAct _
    · -- Satz 94 consequence: nontrivial H¹(G, U_L) yields a nonprincipal ideal that capitulates
      intro u hcoc hncob
      have hcocL : OMA.S_mo_286001.IsCocycle E.actL u.1 :=
        (OMA.P_mo_286001.unit_isCocycle_iff E u).mp hcoc
      rcases h90 u.1 hcocL with ⟨α, hα_eq⟩
      have hinv : E.actI.sigma.toFun (E.princL.toFun α) = E.princL.toFun α := by
        rw [← E.princL_equiv]
        have hmul : E.actL.sigma.toFun α = E.Lmul.mul u.1 α := by
          rw [hα_eq, E.Lmul.mul_assoc, E.Lmul.inv_mul_cancel, OMA.P_mo_286001.ab_mul_one]
        rw [hmul, E.princL.map_mul, u.2, E.IL.one_mul]
      rcases E.unramified (E.princL.toFun α) hinv with ⟨a, ha⟩
      refine ⟨a, ?_, ⟨α, ha⟩⟩
      intro hprinc
      rcases hprinc with ⟨x, hx_fix, hx_princ⟩
      let v : OMA.S_mo_286001.UnitL E :=
        ⟨E.Lmul.mul α (E.Lmul.inv x), by
          rw [E.princL.map_mul, OMA.P_mo_286001.abHom_map_inv, ← ha, ← hx_princ,
              OMA.P_mo_286001.ab_mul_inv_cancel]⟩
      apply hncob
      refine ⟨v, ?_⟩
      apply Subtype.ext
      change u.1 = E.Lmul.mul (E.actL.sigma.toFun (E.Lmul.mul α (E.Lmul.inv x)))
                     (E.Lmul.inv (E.Lmul.mul α (E.Lmul.inv x)))
      rw [E.actL.sigma.map_mul, OMA.P_mo_286001.abHom_map_inv, hx_fix,
          OMA.P_mo_286001.ab_inv_mul, OMA.P_mo_286001.ab_inv_inv,
          OMA.P_mo_286001.ab_mul_four, E.Lmul.inv_mul_cancel, OMA.P_mo_286001.ab_mul_one]
      exact hα_eq
  · -- Part 3: H¹(ℤ/2, ℤ) ≃ Bool
    refine ⟨OMA.P_mo_286001.h1IntToBool, OMA.P_mo_286001.h1IntOfBool, ?_, ?_, ?_⟩
    · intro h
      refine Quot.inductionOn h (fun x => ?_)
      change OMA.P_mo_286001.h1IntOfBool (x.1 % 2 != 0) =
             Quot.mk (OMA.S_mo_286001.H1Rel OMA.S_mo_286001.intSignAct) x
      cases hb : (x.1 % 2 == 0)
      · have hne : (x.1 % 2 != 0) = true := by simp [bne, hb]
        rw [hne]
        apply Quot.sound
        have h1 : x.1 % 2 ≠ 0 := by intro h; rw [h] at hb; exact Bool.noConfusion hb
        exact (OMA.P_mo_286001.intSign_coboundary_iff (1 + (-x.1))).mpr (by omega)
      · have hne : (x.1 % 2 != 0) = false := by simp [bne, hb]
        rw [hne]
        apply Quot.sound
        have h0 : x.1 % 2 = 0 := beq_iff_eq.mp hb
        exact (OMA.P_mo_286001.intSign_coboundary_iff (0 + (-x.1))).mpr (by omega)
    · intro b
      cases b <;> rfl
    · intro heq
      have h := congrArg OMA.P_mo_286001.h1IntToBool heq
      exact Bool.noConfusion h
