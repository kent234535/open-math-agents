import OMAStatements.S_mo_460837

/-!
# Proof for MathOverflow 460837: The algebras and coalgebras of the homology functor

First-principles proof of:
1. Self-duality of `H_*(S^d; -)` (`d ≥ 1`) algebras and coalgebras via explicit
   homology isomorphism `H_0(S^d; A) ⊕ H_d(S^d; A) ≅ A ⊕ A`;
2. Characterization of `H_1(ℝP^2; -)`-algebras and `2`-torsion of `H_2(ℝP^2; -)`-algebras;
3. Strict torsion asymmetry on `ℤ` (`H_1(ℝP^2; -)` has unique algebra `0` on `ℤ`,
   but two distinct coalgebras separated by mod-2 parity);
4. Universal Coefficient Hom-fiber exactness for split short exact sequences;
5. Lambek's Lemma and zero-object initiality/terminality for `S^d` and `ℝP^2`.
-/

open OMA.S_mo_460837

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private theorem ab_add_zero (A : AbGroup) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_eq_of_add_neg_eq_zero (A : AbGroup) (a b : A.carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun t => A.add t b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h0 : f.toFun A.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    rw [← f.map_add, A.zero_add]
  have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h0
  rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1.symm

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h0 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, abHom_map_zero]
  have h1 := congrArg (fun t => B.add t (B.neg (f.toFun a))) h0
  rw [B.add_assoc, ab_add_right_neg, ab_add_zero, B.zero_add] at h1
  exact h1

private def abIso_comp {A B C : AbGroup} (J : AbIso B C) (I : AbIso A B) : AbIso A C :=
  { toHom := AbHom.comp J.toHom I.toHom,
    invHom := AbHom.comp I.invHom J.invHom,
    left_inv := fun a => by
      change I.invHom.toFun (J.invHom.toFun (J.toHom.toFun (I.toHom.toFun a))) = a
      rw [J.left_inv, I.left_inv],
    right_inv := fun c => by
      change J.toHom.toFun (I.toHom.toFun (I.invHom.toFun (J.invHom.toFun c))) = c
      rw [I.right_inv, J.right_inv] }

private def mkProd {A B : AbGroup} (a : A.carrier) (b : B.carrier) : (AbProd A B).carrier :=
  (a, b)

/-! ### Part 1: Self-duality of `sphereTotalHomology d` -/

private def sphereObjTrueIso (b : Bool) (hb : b = true) (A : AbGroup) :
    AbIso (sphereObj b A) A := by
  cases hb
  exact { toHom := AbHom.id A,
          invHom := AbHom.id A,
          left_inv := fun _ => rfl,
          right_inv := fun _ => rfl }

private theorem sphereCycleMem (d n : Nat) (A : AbGroup)
    (a : ((sphereComplex d A).obj n).carrier) :
    (CycleSubgroup (sphereComplex d A) n).mem a := by
  cases n with
  | zero => trivial
  | succ _ => rfl

private def sphereHomologyObjIso (d n : Nat) (A : AbGroup) :
    AbIso (Homology (sphereComplex d A) n) ((sphereComplex d A).obj n) :=
  { toHom :=
      { toFun := Quot.lift (fun z => z.1) (fun z1 z2 ⟨_, hy⟩ => by
          have h0 : ((sphereComplex d A).obj n).add z1.1
              (((sphereComplex d A).obj n).neg z2.1) = ((sphereComplex d A).obj n).zero :=
            hy.symm
          exact ab_eq_of_add_neg_eq_zero ((sphereComplex d A).obj n) z1.1 z2.1 h0),
        map_add := fun x y => by
          induction x using Quot.ind with | _ z1 =>
          induction y using Quot.ind with | _ z2 =>
          rfl },
    invHom :=
      { toFun := fun a =>
          Quot.mk (QuotRel (BoundarySubgroup (sphereComplex d A) n))
            ⟨a, sphereCycleMem d n A a⟩,
        map_add := fun _ _ => rfl },
    left_inv := fun x => by
      induction x using Quot.ind with | _ z =>
      exact congrArg (Quot.mk (QuotRel (BoundarySubgroup (sphereComplex d A) n)))
        (Subtype.ext rfl),
    right_inv := fun _ => rfl }

private def sphereHomologyIso (d n : Nat) (hn : (n == 0 || n == d) = true) (A : AbGroup) :
    AbIso (Homology (sphereComplex d A) n) A :=
  abIso_comp (sphereObjTrueIso (n == 0 || n == d) hn A) (sphereHomologyObjIso d n A)

private def sphereTotalIso (d : Nat) (A : AbGroup) :
    AbIso ((sphereTotalHomology d).obj A) (AbProd A A) :=
  let I0 := sphereHomologyIso d 0 (by simp) A
  let Id := sphereHomologyIso d d (by simp) A
  { toHom :=
      { toFun := fun p => (I0.toHom.toFun p.1, Id.toHom.toFun p.2),
        map_add := fun x y => Prod.ext (I0.toHom.map_add x.1 y.1) (Id.toHom.map_add x.2 y.2) },
    invHom :=
      { toFun := fun p => (I0.invHom.toFun p.1, Id.invHom.toFun p.2),
        map_add := fun x y => Prod.ext (I0.invHom.map_add x.1 y.1) (Id.invHom.map_add x.2 y.2) },
    left_inv := fun p => Prod.ext (I0.left_inv p.1) (Id.left_inv p.2),
    right_inv := fun p => Prod.ext (I0.right_inv p.1) (Id.right_inv p.2) }

private theorem part1_sphere_self_duality :
    ∀ (d : Nat), 0 < d → ∀ (A : AbGroup),
      (∃ (toPair : AbHom ((sphereTotalHomology d).obj A) A → AbHom A A × AbHom A A)
         (ofPair : AbHom A A × AbHom A A → AbHom ((sphereTotalHomology d).obj A) A),
         (∀ α, ofPair (toPair α) = α) ∧ (∀ p, toPair (ofPair p) = p)) ∧
      (∃ (toPair : AbHom A ((sphereTotalHomology d).obj A) → AbHom A A × AbHom A A)
         (ofPair : AbHom A A × AbHom A A → AbHom A ((sphereTotalHomology d).obj A)),
         (∀ γ, ofPair (toPair γ) = γ) ∧ (∀ p, toPair (ofPair p) = p)) := by
  intro d _ A
  let I := sphereTotalIso d A
  constructor
  · refine ⟨
      fun α =>
        ({ toFun := fun a => α.toFun (I.invHom.toFun (mkProd a A.zero)),
           map_add := fun a b => by
             have hpair : mkProd (A.add a b) A.zero =
                 (AbProd A A).add (mkProd a A.zero) (mkProd b A.zero) :=
               Prod.ext rfl (A.zero_add A.zero).symm
             rw [hpair, I.invHom.map_add (mkProd a A.zero) (mkProd b A.zero), α.map_add] },
         { toFun := fun a => α.toFun (I.invHom.toFun (mkProd A.zero a)),
           map_add := fun a b => by
             have hpair : mkProd A.zero (A.add a b) =
                 (AbProd A A).add (mkProd A.zero a) (mkProd A.zero b) :=
               Prod.ext (A.zero_add A.zero).symm rfl
             rw [hpair, I.invHom.map_add (mkProd A.zero a) (mkProd A.zero b), α.map_add] }),
      fun p =>
        { toFun := fun x =>
            A.add (p.1.toFun (I.toHom.toFun x).1) (p.2.toFun (I.toHom.toFun x).2),
          map_add := fun x y => by
            have h1 : (I.toHom.toFun (((sphereTotalHomology d).obj A).add x y)).1 =
                A.add (I.toHom.toFun x).1 (I.toHom.toFun y).1 :=
              congrArg Prod.fst (I.toHom.map_add x y)
            have h2 : (I.toHom.toFun (((sphereTotalHomology d).obj A).add x y)).2 =
                A.add (I.toHom.toFun x).2 (I.toHom.toFun y).2 :=
              congrArg Prod.snd (I.toHom.map_add x y)
            rw [h1, h2, p.1.map_add, p.2.map_add]
            rw [A.add_assoc, ← A.add_assoc (p.1.toFun (I.toHom.toFun y).1),
                A.add_comm (p.1.toFun (I.toHom.toFun y).1) (p.2.toFun (I.toHom.toFun x).2),
                A.add_assoc (p.2.toFun (I.toHom.toFun x).2), ← A.add_assoc] },
      ?_, ?_⟩
    · intro α
      apply abHom_ext
      intro x
      dsimp only
      let u1 : A.carrier := (I.toHom.toFun x).1
      let u2 : A.carrier := (I.toHom.toFun x).2
      change A.add (α.toFun (I.invHom.toFun (mkProd u1 A.zero)))
          (α.toFun (I.invHom.toFun (mkProd A.zero u2))) = α.toFun x
      rw [← α.map_add, ← I.invHom.map_add (mkProd u1 A.zero) (mkProd A.zero u2)]
      have hsum : (AbProd A A).add (mkProd u1 A.zero) (mkProd A.zero u2) =
          I.toHom.toFun x :=
        Prod.ext (ab_add_zero A u1) (A.zero_add u2)
      rw [hsum, I.left_inv]
    · intro p
      rcases p with ⟨f0, fd⟩
      apply Prod.ext
      · apply abHom_ext; intro a; dsimp only
        have hr : I.toHom.toFun (I.invHom.toFun (mkProd a A.zero)) = mkProd a A.zero :=
          I.right_inv (mkProd a A.zero)
        rw [hr]
        change A.add (f0.toFun a) (fd.toFun A.zero) = f0.toFun a
        rw [abHom_map_zero fd, ab_add_zero]
      · apply abHom_ext; intro a; dsimp only
        have hr : I.toHom.toFun (I.invHom.toFun (mkProd A.zero a)) = mkProd A.zero a :=
          I.right_inv (mkProd A.zero a)
        rw [hr]
        change A.add (f0.toFun A.zero) (fd.toFun a) = fd.toFun a
        rw [abHom_map_zero f0, A.zero_add]
  · refine ⟨
      fun γ =>
        ({ toFun := fun a => (I.toHom.toFun (γ.toFun a)).1,
           map_add := fun a b => by
             rw [γ.map_add]
             exact congrArg Prod.fst (I.toHom.map_add (γ.toFun a) (γ.toFun b)) },
         { toFun := fun a => (I.toHom.toFun (γ.toFun a)).2,
           map_add := fun a b => by
             rw [γ.map_add]
             exact congrArg Prod.snd (I.toHom.map_add (γ.toFun a) (γ.toFun b)) }),
      fun p =>
        { toFun := fun a => I.invHom.toFun (mkProd (p.1.toFun a) (p.2.toFun a)),
          map_add := fun a b => by
            have hpair : mkProd (p.1.toFun (A.add a b)) (p.2.toFun (A.add a b)) =
                (AbProd A A).add (mkProd (p.1.toFun a) (p.2.toFun a))
                  (mkProd (p.1.toFun b) (p.2.toFun b)) :=
              Prod.ext (p.1.map_add a b) (p.2.map_add a b)
            rw [hpair, I.invHom.map_add (mkProd (p.1.toFun a) (p.2.toFun a))
                  (mkProd (p.1.toFun b) (p.2.toFun b))] },
      ?_, ?_⟩
    · intro γ
      apply abHom_ext; intro a; dsimp only
      exact I.left_inv (γ.toFun a)
    · intro p
      rcases p with ⟨g0, gd⟩
      apply Prod.ext
      · apply abHom_ext; intro a; dsimp only
        exact congrArg Prod.fst (I.right_inv (mkProd (g0.toFun a) (gd.toFun a)))
      · apply abHom_ext; intro a; dsimp only
        exact congrArg Prod.snd (I.right_inv (mkProd (g0.toFun a) (gd.toFun a)))

/-! ### Part 2: Torsion characterization for `ℝP^2` -/

private theorem rp2H1_mk_two_eq_zero (A : AbGroup) (a : A.carrier) :
    Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 1)) ⟨A.add a a, rfl⟩ =
      (rp2H1Functor.obj A).zero := by
  apply Quot.sound
  refine ⟨a, ?_⟩
  show A.add a a = A.add (A.add a a) (A.neg A.zero)
  rw [ab_neg_zero, ab_add_zero]

private theorem part2_rp2_torsion :
    ∀ (A : AbGroup),
      (∃ (toEnd : AbHom (rp2H1Functor.obj A) A →
            { f : AbHom A A // ∀ a, f.toFun (A.add a a) = A.zero })
         (ofEnd : { f : AbHom A A // ∀ a, f.toFun (A.add a a) = A.zero } →
            AbHom (rp2H1Functor.obj A) A),
         (∀ α, ofEnd (toEnd α) = α) ∧ (∀ f, toEnd (ofEnd f) = f)) ∧
      (∀ (α : AbHom (rp2H2Functor.obj A) A) (x : (rp2H2Functor.obj A).carrier),
         A.add (α.toFun x) (α.toFun x) = A.zero) := by
  intro A
  constructor
  · refine ⟨
      fun α =>
        ⟨{ toFun := fun a =>
             α.toFun (Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 1)) ⟨a, rfl⟩),
           map_add := fun a b =>
             α.map_add
               (Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 1)) ⟨a, rfl⟩)
               (Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 1)) ⟨b, rfl⟩) },
         fun a => by
           dsimp only
           rw [rp2H1_mk_two_eq_zero, abHom_map_zero]⟩,
      fun f =>
        { toFun := Quot.lift (fun z => f.1.toFun z.1) (fun z1 z2 ⟨y, hy⟩ => by
            let a1 : A.carrier := z1.1
            let a2 : A.carrier := z2.1
            let y' : A.carrier := y
            have hy' : A.add a1 (A.neg a2) = A.add y' y' := hy.symm
            have h0 : A.add (f.1.toFun a1) (A.neg (f.1.toFun a2)) = A.zero := by
              rw [← abHom_map_neg f.1 a2, ← f.1.map_add a1 (A.neg a2), hy']
              exact f.2 y'
            exact ab_eq_of_add_neg_eq_zero A (f.1.toFun a1) (f.1.toFun a2) h0),
          map_add := fun x y => by
            induction x using Quot.ind with | _ z1 =>
            induction y using Quot.ind with | _ z2 =>
            exact f.1.map_add z1.1 z2.1 },
      ?_, ?_⟩
    · intro α
      apply abHom_ext; intro x
      induction x using Quot.ind with | _ z =>
      rfl
    · intro f
      apply Subtype.ext
      apply abHom_ext; intro a
      rfl
  · intro α x
    induction x using Quot.ind with
    | _ z =>
      let q : (rp2H2Functor.obj A).carrier :=
        Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 2)) z
      change A.add (α.toFun q) (α.toFun q) = A.zero
      rw [← α.map_add q q]
      have hzz : (rp2H2Functor.obj A).add q q = (rp2H2Functor.obj A).zero := by
        exact congrArg (Quot.mk (QuotRel (BoundarySubgroup (rp2Complex A) 2)))
          (Subtype.ext z.2)
      rw [hzz, abHom_map_zero]

/-! ### Part 3: Strict torsion asymmetry on `ℤ` -/

private theorem part3_int_asymmetry :
    (∀ α : AbHom (rp2H1Functor.obj intAb) intAb,
      α = AbHom.zero (rp2H1Functor.obj intAb) intAb) ∧
    (∃ γ1 γ2 : AbHom intAb (rp2H1Functor.obj intAb), γ1 ≠ γ2) := by
  constructor
  · intro α
    apply abHom_ext; intro x
    induction x using Quot.ind with
    | _ z =>
      let q : (rp2H1Functor.obj intAb).carrier :=
        Quot.mk (QuotRel (BoundarySubgroup (rp2Complex intAb) 1)) z
      have h2 : intAb.add (α.toFun q) (α.toFun q) = intAb.zero := by
        rw [← α.map_add q q]
        have hmk : (rp2H1Functor.obj intAb).add q q = (rp2H1Functor.obj intAb).zero :=
          rp2H1_mk_two_eq_zero intAb z.1
        rw [hmk, abHom_map_zero]
      have hzero : ∀ (v : Int), v + v = 0 → v = 0 := fun v hv => by
        cases v with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ k => cases hv
        | negSucc k => cases hv
      exact hzero (α.toFun q) h2
  · refine ⟨
      AbHom.zero intAb (rp2H1Functor.obj intAb),
      { toFun := fun k => Quot.mk (QuotRel (BoundarySubgroup (rp2Complex intAb) 1)) ⟨k, rfl⟩,
        map_add := fun _ _ => rfl },
      ?_⟩
    intro hEq
    have h1 : (AbHom.zero intAb (rp2H1Functor.obj intAb)).toFun (1 : Int) =
        Quot.mk (QuotRel (BoundarySubgroup (rp2Complex intAb) 1)) ⟨(1 : Int), rfl⟩ :=
      congrArg (fun f : AbHom intAb (rp2H1Functor.obj intAb) => f.toFun (1 : Int)) hEq
    let parity : (rp2H1Functor.obj intAb).carrier → Int :=
      Quot.lift (fun z => let k : Int := z.1; k % 2) (fun z1 z2 ⟨y, hy⟩ => by
        let k1 : Int := z1.1
        let k2 : Int := z2.1
        let y' : Int := y
        have hy' : y' + y' = k1 + (-k2) := hy
        have hk1 : k1 = k2 + 2 * y' := by
          have hadd := congrArg (fun t => t + k2) hy'
          rw [Int.add_assoc k1, Int.add_left_neg, Int.add_zero] at hadd
          rw [← hadd, Int.add_comm, Int.two_mul]
        show k1 % 2 = k2 % 2
        rw [hk1, Int.add_mul_emod_self_left])
    have hp := congrArg parity h1
    have hp' : (0 : Int) % 2 = (1 : Int) % 2 := hp
    exact absurd hp' (by decide)

/-! ### Part 4: Universal Coefficient Hom-fiber exactness -/

private theorem part4_uct_hom_exactness :
    ∀ (K E Q A : AbGroup) (S : SplitShortExact K E Q),
      (∀ β1 β2 : AbHom Q A, AbHom.comp β1 S.π = AbHom.comp β2 S.π → β1 = β2) ∧
      (∀ φ : AbHom K A, ∃ α : AbHom E A, AbHom.comp α S.ι = φ) ∧
      (∀ α : AbHom E A, AbHom.comp α S.ι = AbHom.zero K A ↔
        ∃ β : AbHom Q A, α = AbHom.comp β S.π) := by
  intro K E Q A S
  refine ⟨?_, ?_, ?_⟩
  · intro β1 β2 hEq
    apply abHom_ext; intro q
    have h1 := congrArg (fun f : AbHom E A => f.toFun (S.sect.toFun q)) hEq
    change β1.toFun (S.π.toFun (S.sect.toFun q)) = β2.toFun (S.π.toFun (S.sect.toFun q)) at h1
    rw [S.π_sect] at h1
    exact h1
  · intro φ
    refine ⟨AbHom.comp φ S.retr, ?_⟩
    apply abHom_ext; intro k
    change φ.toFun (S.retr.toFun (S.ι.toFun k)) = φ.toFun k
    rw [S.retr_ι]
  · intro α
    constructor
    · intro hzero
      refine ⟨AbHom.comp α S.sect, ?_⟩
      apply abHom_ext; intro e
      let d := E.add e (E.neg (S.sect.toFun (S.π.toFun e)))
      have hπd : S.π.toFun d = Q.zero := by
        show S.π.toFun (E.add e (E.neg (S.sect.toFun (S.π.toFun e)))) = Q.zero
        rw [S.π.map_add, abHom_map_neg S.π, S.π_sect, ab_add_right_neg]
      rcases (S.exact_mid d).mp hπd with ⟨k, hk⟩
      have hαd : α.toFun d = A.zero := by
        rw [← hk]
        exact congrArg (fun f : AbHom K A => f.toFun k) hzero
      have hsub : A.add (α.toFun e) (A.neg (α.toFun (S.sect.toFun (S.π.toFun e)))) = A.zero := by
        rw [← abHom_map_neg α, ← α.map_add]
        exact hαd
      exact ab_eq_of_add_neg_eq_zero A _ _ hsub
    · rintro ⟨β, rfl⟩
      apply abHom_ext; intro k
      change β.toFun (S.π.toFun (S.ι.toFun k)) = A.zero
      have hπi : S.π.toFun (S.ι.toFun k) = Q.zero := (S.exact_mid (S.ι.toFun k)).mpr ⟨k, rfl⟩
      rw [hπi, abHom_map_zero]

/-! ### Part 5: Lambek's Lemma and zero-object initiality/terminality -/

private theorem part5_lambek_alg (F : AbEndofunctor) (I : EndoAlg F) (hI : IsInitialAlg I) :
    Nonempty (AbIso (F.obj I.carrier) I.carrier) := by
  let FI : EndoAlg F := { carrier := F.obj I.carrier, alg := F.map I.alg }
  rcases hI FI with ⟨f, _⟩
  let compHom : EndoAlgHom I I :=
    { hom := AbHom.comp I.alg f.hom,
      comm := fun x => by
        change I.alg.toFun (f.hom.toFun (I.alg.toFun x)) =
          I.alg.toFun ((F.map (AbHom.comp I.alg f.hom)).toFun x)
        rw [f.comm, F.map_comp] }
  let idHom : EndoAlgHom I I :=
    { hom := AbHom.id I.carrier,
      comm := fun x => by
        change I.alg.toFun x = I.alg.toFun ((F.map (AbHom.id I.carrier)).toFun x)
        rw [F.map_id] }
  rcases hI I with ⟨u, hu⟩
  have hRight : ∀ a, I.alg.toFun (f.hom.toFun a) = a := fun a => by
    have h1 := hu compHom a
    have h2 := hu idHom a
    exact h1.trans h2.symm
  have hLeft : ∀ x, f.hom.toFun (I.alg.toFun x) = x := fun x => by
    rw [f.comm]
    change (F.map I.alg).toFun ((F.map f.hom).toFun x) = x
    rw [← F.map_comp]
    have heq : AbHom.comp I.alg f.hom = AbHom.id I.carrier := abHom_ext hRight
    rw [heq, F.map_id]
  exact ⟨{ toHom := I.alg, invHom := f.hom, left_inv := hLeft, right_inv := hRight }⟩

private theorem part5_lambek_coalg (F : AbEndofunctor) (T : EndoCoalg F) (hT : IsTerminalCoalg T) :
    Nonempty (AbIso T.carrier (F.obj T.carrier)) := by
  let FT : EndoCoalg F := { carrier := F.obj T.carrier, coalg := F.map T.coalg }
  rcases hT FT with ⟨f, _⟩
  let compHom : EndoCoalgHom T T :=
    { hom := AbHom.comp f.hom T.coalg,
      comm := fun a => by
        change (F.map (AbHom.comp f.hom T.coalg)).toFun (T.coalg.toFun a) =
          T.coalg.toFun (f.hom.toFun (T.coalg.toFun a))
        rw [F.map_comp, ← f.comm] }
  let idHom : EndoCoalgHom T T :=
    { hom := AbHom.id T.carrier,
      comm := fun a => by
        change (F.map (AbHom.id T.carrier)).toFun (T.coalg.toFun a) = T.coalg.toFun a
        rw [F.map_id] }
  rcases hT T with ⟨u, hu⟩
  have hLeft : ∀ a, f.hom.toFun (T.coalg.toFun a) = a := fun a => by
    have h1 := hu compHom a
    have h2 := hu idHom a
    exact h1.trans h2.symm
  have hRight : ∀ x, T.coalg.toFun (f.hom.toFun x) = x := fun x => by
    rw [← f.comm]
    change (F.map f.hom).toFun ((F.map T.coalg).toFun x) = x
    rw [← F.map_comp]
    have heq : AbHom.comp f.hom T.coalg = AbHom.id T.carrier := abHom_ext hLeft
    rw [heq, F.map_id]
  exact ⟨{ toHom := T.coalg, invHom := f.hom, left_inv := hLeft, right_inv := hRight }⟩

private theorem zero_preserving_initial_terminal (F : AbEndofunctor)
    (h0 : ∀ x : (F.obj zeroAb).carrier, x = (F.obj zeroAb).zero) :
    ∃ (I : EndoAlg F) (T : EndoCoalg F),
      I.carrier = zeroAb ∧ T.carrier = zeroAb ∧ IsInitialAlg I ∧ IsTerminalCoalg T := by
  let I : EndoAlg F := { carrier := zeroAb, alg := AbHom.zero (F.obj zeroAb) zeroAb }
  let T : EndoCoalg F := { carrier := zeroAb, coalg := AbHom.zero zeroAb (F.obj zeroAb) }
  refine ⟨I, T, rfl, rfl, ?_, ?_⟩
  · intro X
    refine ⟨
      { hom := AbHom.zero zeroAb X.carrier,
        comm := fun x => by
          change X.carrier.zero = X.alg.toFun ((F.map (AbHom.zero zeroAb X.carrier)).toFun x)
          rw [h0 x, abHom_map_zero (F.map (AbHom.zero zeroAb X.carrier)), abHom_map_zero X.alg] },
      fun g a => by
        cases a
        exact abHom_map_zero g.hom⟩
  · intro X
    refine ⟨
      { hom := AbHom.zero X.carrier zeroAb,
        comm := fun a => by
          rw [h0 ((F.map (AbHom.zero X.carrier zeroAb)).toFun (X.coalg.toFun a)),
              h0 (T.coalg.toFun ((AbHom.zero X.carrier zeroAb).toFun a))] },
      fun g a => by
        cases g.hom.toFun a
        rfl⟩

private theorem sphere_zero_obj_trivial (d : Nat) :
    ∀ x : ((sphereTotalHomology d).obj zeroAb).carrier,
      x = ((sphereTotalHomology d).obj zeroAb).zero := by
  intro x
  rcases x with ⟨p1, p2⟩
  apply Prod.ext
  · induction p1 using Quot.ind with
    | _ z =>
      apply congrArg (Quot.mk (QuotRel (BoundarySubgroup (sphereComplex d zeroAb) 0)))
      apply Subtype.ext
      cases z.1
      rfl
  · induction p2 using Quot.ind with
    | _ z =>
      apply congrArg (Quot.mk (QuotRel (BoundarySubgroup (sphereComplex d zeroAb) d)))
      apply Subtype.ext
      have htriv : ∀ (b : Bool) (u : (sphereObj b zeroAb).carrier),
          u = (sphereObj b zeroAb).zero := fun b u => by
        cases b <;> cases u <;> rfl
      exact htriv (d == 0 || d == d) z.1

private theorem rp2H1_zero_obj_trivial :
    ∀ x : (rp2H1Functor.obj zeroAb).carrier, x = (rp2H1Functor.obj zeroAb).zero := by
  intro x
  induction x using Quot.ind with
  | _ z =>
    apply congrArg (Quot.mk (QuotRel (BoundarySubgroup (rp2Complex zeroAb) 1)))
    apply Subtype.ext
    cases z.1
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_460837.main := by
  refine ⟨part1_sphere_self_duality, part2_rp2_torsion, part3_int_asymmetry,
    part4_uct_hom_exactness, ?_⟩
  refine ⟨part5_lambek_alg, part5_lambek_coalg, ?_, ?_⟩
  · intro d
    exact zero_preserving_initial_terminal (sphereTotalHomology d) (sphere_zero_obj_trivial d)
  · exact zero_preserving_initial_terminal rp2H1Functor rp2H1_zero_obj_trivial
