import OMAStatements.S_mo_314295

/-!
# Proof of `mo-314295`: Gerbes in Cobordism Theory

Constructive, zero-`Classical.choice` (`[propext, Quot.sound]`) proof of all four
pillars of `OMA.S_mo_314295.main`. All helper lemmas and definitions are `private`.
-/

open OMA.S_mo_314295

/-! ### Core Abelian Group & Group Helpers -/

private theorem ab_add_right_neg (A : AbGrp) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have hsum : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
        A.add_assoc x (A.neg y) y, A.add_left_neg, A.add_zero, A.add_left_neg]
  have hl : A.add (A.add (A.neg x) (A.neg y)) (A.add (A.add x y) (A.neg (A.add x y))) =
            A.add A.zero (A.neg (A.add x y)) := by
    rw [← A.add_assoc, hsum]
  rw [ab_add_right_neg, A.add_zero, A.zero_add] at hl
  exact hl.symm

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have hl : A.add (A.neg (A.neg x)) (A.add (A.neg x) x) = A.add A.zero x := by
    rw [← A.add_assoc, A.add_left_neg]
  rw [A.add_left_neg, A.add_zero, A.zero_add] at hl
  exact hl

private theorem ab_sub_self (A : AbGrp) (x : A.Carrier) : A.sub x x = A.zero :=
  ab_add_right_neg A x

private theorem ab_sub_zero (A : AbGrp) (x : A.Carrier) : A.sub x A.zero = x := by
  unfold AbGrp.sub
  rw [ab_neg_zero, A.add_zero]

private theorem ab_neg_sub (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.sub x y) = A.sub y x := by
  unfold AbGrp.sub
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private theorem ab_swap4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem ab_eq_of_sub_eq_zero (A : AbGrp) {x y : A.Carrier}
    (h : A.sub x y = A.zero) : x = y := by
  have h1 : A.add (A.sub x y) y = A.add A.zero y := congrArg (fun z => A.add z y) h
  unfold AbGrp.sub at h1
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_sub_add_sub (A : AbGrp) (x y z : A.Carrier) :
    A.add (A.sub x y) (A.sub y z) = A.sub x z := by
  unfold AbGrp.sub
  rw [A.add_assoc, ← A.add_assoc (A.neg y) y (A.neg z), A.add_left_neg, A.zero_add]

private theorem ab_add_sub_add (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.sub a b) (A.sub c d) = A.sub (A.add a c) (A.add b d) := by
  unfold AbGrp.sub
  rw [ab_neg_add, ab_swap4]

private theorem ab_delta1_add (A : AbGrp) {I : Type}
    (g1 g2 : I -> I -> A.Carrier) (i j k : I) :
    cechDelta1 A (fun u v => A.add (g1 u v) (g2 u v)) i j k =
    A.add (cechDelta1 A g1 i j k) (cechDelta1 A g2 i j k) := by
  unfold cechDelta1 AbGrp.sub
  dsimp only
  rw [ab_neg_add, ab_swap4 A (g1 j k) (g2 j k) (A.neg (g1 i k)) (A.neg (g2 i k)), ab_swap4]

private theorem ab_delta1_neg (A : AbGrp) {I : Type}
    (g : I -> I -> A.Carrier) (i j k : I) :
    cechDelta1 A (fun u v => A.neg (g u v)) i j k = A.neg (cechDelta1 A g i j k) := by
  unfold cechDelta1 AbGrp.sub
  rw [ab_neg_add, ab_neg_add]

private theorem ab_delta1_sub (A : AbGrp) {I : Type}
    (g1 g2 : I -> I -> A.Carrier) (i j k : I) :
    cechDelta1 A (fun u v => A.sub (g1 u v) (g2 u v)) i j k =
    A.sub (cechDelta1 A g1 i j k) (cechDelta1 A g2 i j k) := by
  unfold AbGrp.sub
  rw [ab_delta1_add, ab_delta1_neg]

private theorem ab_delta1_zero (A : AbGrp) {I : Type} (i j k : I) :
    cechDelta1 A (fun _ _ => A.zero) i j k = A.zero := by
  unfold cechDelta1 AbGrp.sub
  rw [ab_neg_zero, A.add_zero, A.add_zero]

private theorem grp_mul_right_cancel (G : Grp) {x y z : G.Carrier}
    (h : G.mul x z = G.mul y z) : x = y := by
  have h1 : G.mul (G.mul x z) (G.inv z) = G.mul (G.mul y z) (G.inv z) :=
    congrArg (fun u => G.mul u (G.inv z)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem grp_pi_inv {A : AbGrp} {Ghat G : Grp} (E : CentralExt A Ghat G)
    (x : Ghat.Carrier) : E.pi (Ghat.inv x) = G.inv (E.pi x) := by
  have h1 : G.mul (E.pi (Ghat.inv x)) (E.pi x) = G.one := by
    rw [← E.pi_mul, Ghat.mul_left_inv, E.pi_one]
  have h2 : G.mul (G.mul (E.pi (Ghat.inv x)) (E.pi x)) (G.inv (E.pi x)) =
            G.mul G.one (G.inv (E.pi x)) :=
    congrArg (fun u => G.mul u (G.inv (E.pi x))) h1
  rw [G.mul_assoc, G.mul_right_inv, G.mul_one, G.one_mul] at h2
  exact h2

/-! ### Pillar 1 Proofs: Cech Cochain Complex & Abelian Bundle Gerbes -/

private theorem p1_delta1_delta0 (A : AbGrp) (I : Type) (f : I -> A.Carrier) (i j k : I) :
    cechDelta1 A (cechDelta0 A f) i j k = A.zero := by
  unfold cechDelta1 cechDelta0 AbGrp.sub
  rw [ab_neg_add, ab_neg_neg]
  rw [A.add_assoc (f k) (A.neg (f j)), ← A.add_assoc (A.neg (f j)) (A.neg (f k)) (f i)]
  rw [A.add_comm (A.neg (f j)) (A.neg (f k)), A.add_assoc (A.neg (f k)) (A.neg (f j)) (f i)]
  rw [← A.add_assoc (f k) (A.neg (f k)), ab_add_right_neg, A.zero_add]
  rw [A.add_assoc (A.neg (f j)) (f i), A.add_comm (f i) (A.add (f j) (A.neg (f i)))]
  rw [← A.add_assoc (A.neg (f j)) (A.add (f j) (A.neg (f i))) (f i)]
  rw [← A.add_assoc (A.neg (f j)) (f j) (A.neg (f i)), A.add_left_neg, A.zero_add, A.add_left_neg]

private theorem p1_delta2_delta1 (A : AbGrp) (I : Type) (g : I -> I -> A.Carrier)
    (i j k l : I) :
    cechDelta2 A (cechDelta1 A g) i j k l = A.zero := by
  unfold cechDelta2 cechDelta1 AbGrp.sub
  -- Expand all negations of sums
  rw [ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_add, ab_neg_add, ab_neg_neg]
  -- Cancel g k l and -g k l in the first two brackets
  have h12 :
      A.add
        (A.add (A.add (g k l) (A.neg (g j l))) (g j k))
        (A.add (A.add (A.neg (g k l)) (g i l)) (A.neg (g i k))) =
      A.add (A.add (A.neg (g j l)) (g i l)) (A.add (g j k) (A.neg (g i k))) := by
    rw [ab_swap4]
    have hc : A.add (A.add (g k l) (A.neg (g j l))) (A.add (A.neg (g k l)) (g i l)) =
              A.add (A.neg (g j l)) (g i l) := by
      rw [ab_swap4, ab_add_right_neg, A.zero_add]
    rw [hc]
  rw [h12]
  -- Add the third bracket (g j l - g i l + g i j)
  have h123 :
      A.add
        (A.add (A.add (A.neg (g j l)) (g i l)) (A.add (g j k) (A.neg (g i k))))
        (A.add (A.add (g j l) (A.neg (g i l))) (g i j)) =
      A.add (A.add (g j k) (A.neg (g i k))) (g i j) := by
    rw [ab_swap4]
    have hc : A.add (A.add (A.neg (g j l)) (g i l)) (A.add (g j l) (A.neg (g i l))) = A.zero := by
      rw [ab_swap4, A.add_left_neg, ab_add_right_neg, A.add_zero]
    rw [hc, A.zero_add]
  rw [h123]
  -- Cancel with the fourth bracket (-g j k + g i k - g i j)
  rw [ab_swap4]
  have hc1 : A.add (A.add (g j k) (A.neg (g i k))) (A.add (A.neg (g j k)) (g i k)) = A.zero := by
    rw [ab_swap4, ab_add_right_neg, A.add_left_neg, A.add_zero]
  rw [hc1, ab_add_right_neg, A.add_zero]

private theorem pillar1_proof : Pillar1CechGerbes := by
  refine ⟨p1_delta1_delta0, p1_delta2_delta1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- GerbeEquiv reflexive
    intro A C G
    refine ⟨fun _ _ => A.zero, fun i j k _ => ?_⟩
    rw [ab_delta1_zero, ab_sub_self]
  · -- GerbeEquiv symmetric
    intro A C G1 G2 ⟨alpha, halpha⟩
    refine ⟨fun i j => A.neg (alpha i j), fun i j k hov => ?_⟩
    rw [ab_delta1_neg, halpha i j k hov, ab_neg_sub]
  · -- GerbeEquiv transitive
    intro A C G1 G2 G3 ⟨a1, h1⟩ ⟨a2, h2⟩
    refine ⟨fun i j => A.add (a1 i j) (a2 i j), fun i j k hov => ?_⟩
    rw [ab_delta1_add, h1 i j k hov, h2 i j k hov, ab_sub_add_sub]
  · -- GerbeEquiv compatible with gerbeTensor
    intro A C G1 G1' G2 G2' ⟨a1, h1⟩ ⟨a2, h2⟩
    refine ⟨fun i j => A.add (a1 i j) (a2 i j), fun i j k hov => ?_⟩
    rw [ab_delta1_add, h1 i j k hov, h2 i j k hov]
    exact ab_add_sub_add A (G1.val i j k) (G1'.val i j k) (G2.val i j k) (G2'.val i j k)
  · -- gerbeTensor G (gerbeDual G) ~ trivialGerbe
    intro A C G
    refine ⟨fun _ _ => A.zero, fun i j k _ => ?_⟩
    rw [ab_delta1_zero]
    change A.zero = A.sub (A.add (G.val i j k) (A.neg (G.val i j k))) A.zero
    rw [ab_sub_zero, ab_add_right_neg]
  · -- Trivialization torsor theorem
    intro A C G alpha1 alpha2 h1 h2
    let L : CechBundle A C :=
      { val := fun i j => A.sub (alpha1 i j) (alpha2 i j)
        cocycle := fun i j k hov => by
          rw [ab_delta1_sub, h1 i j k hov, h2 i j k hov, ab_sub_self] }
    refine ⟨L, fun _ _ => rfl, ?_⟩
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, fun i j hov => (hf i j hov).symm⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, fun i j hov => (hf i j hov).symm⟩

/-! ### Pillar 2 Proofs: Lifting Gerbes & Tangential Obstructions -/

private theorem extCocycle_spec {A : AbGrp} {Ghat G : Grp}
    (E : CentralExt A Ghat G) (g1 g2 : G.Carrier) :
    Ghat.mul (E.iota (extCocycle E g1 g2)) (E.sec (G.mul g1 g2)) =
    Ghat.mul (E.sec g1) (E.sec g2) := by
  unfold extCocycle
  rw [E.iota_kerExtract, Ghat.mul_assoc, Ghat.mul_left_inv, Ghat.mul_one]

private theorem p2_extCocycle_cocycle (A : AbGrp) (Ghat G : Grp)
    (E : CentralExt A Ghat G) (g1 g2 g3 : G.Carrier) :
    A.add (extCocycle E g1 g2) (extCocycle E (G.mul g1 g2) g3) =
    A.add (extCocycle E g2 g3) (extCocycle E g1 (G.mul g2 g3)) := by
  have hlhs :
      Ghat.mul (E.iota (A.add (extCocycle E g1 g2) (extCocycle E (G.mul g1 g2) g3)))
        (E.sec (G.mul (G.mul g1 g2) g3)) =
      Ghat.mul (Ghat.mul (E.sec g1) (E.sec g2)) (E.sec g3) := by
    rw [E.iota_add, Ghat.mul_assoc, extCocycle_spec, ← Ghat.mul_assoc, extCocycle_spec]
  have hrhs :
      Ghat.mul (E.iota (A.add (extCocycle E g2 g3) (extCocycle E g1 (G.mul g2 g3))))
        (E.sec (G.mul g1 (G.mul g2 g3))) =
      Ghat.mul (E.sec g1) (Ghat.mul (E.sec g2) (E.sec g3)) := by
    rw [E.iota_add, Ghat.mul_assoc, extCocycle_spec, ← Ghat.mul_assoc,
        E.iota_central, Ghat.mul_assoc, extCocycle_spec]
  rw [← G.mul_assoc g1 g2 g3] at hrhs
  have heq :
      Ghat.mul (E.iota (A.add (extCocycle E g1 g2) (extCocycle E (G.mul g1 g2) g3)))
        (E.sec (G.mul (G.mul g1 g2) g3)) =
      Ghat.mul (E.iota (A.add (extCocycle E g2 g3) (extCocycle E g1 (G.mul g2 g3))))
        (E.sec (G.mul (G.mul g1 g2) g3)) := by
    rw [hlhs, hrhs, Ghat.mul_assoc]
  exact E.iota_inj _ _ (grp_mul_right_cancel Ghat heq)

private theorem p2_liftingGerbe_cocycle (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G) :
    ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E P) i j k l = A.zero := by
  intro i j k l hov
  have h12 := P.cocycle i j k (C.ov4_d3 i j k l hov)
  have h23 := P.cocycle j k l (C.ov4_d0 i j k l hov)
  have hcoc := p2_extCocycle_cocycle A Ghat G E (P.trans i j) (P.trans j k) (P.trans k l)
  rw [h12, h23] at hcoc
  unfold cechDelta2 liftingGerbeRaw AbGrp.sub
  -- We need: ((w j k l + (- w i k l)) + w i j l) + (- w i j k) = 0
  -- From hcoc: w i j k + w i k l = w j k l + w i j l
  have hrearr :
      A.add (A.add (A.add (extCocycle E (P.trans j k) (P.trans k l))
        (A.neg (extCocycle E (P.trans i k) (P.trans k l))))
        (extCocycle E (P.trans i j) (P.trans j l)))
        (A.neg (extCocycle E (P.trans i j) (P.trans j k))) =
      A.add
        (A.add (extCocycle E (P.trans j k) (P.trans k l))
          (extCocycle E (P.trans i j) (P.trans j l)))
        (A.neg (A.add (extCocycle E (P.trans i j) (P.trans j k))
          (extCocycle E (P.trans i k) (P.trans k l)))) := by
    rw [ab_neg_add]
    rw [A.add_assoc (extCocycle E (P.trans j k) (P.trans k l))
        (A.neg (extCocycle E (P.trans i k) (P.trans k l)))]
    rw [A.add_comm (A.neg (extCocycle E (P.trans i k) (P.trans k l)))
        (extCocycle E (P.trans i j) (P.trans j l))]
    rw [← A.add_assoc (extCocycle E (P.trans j k) (P.trans k l))
        (extCocycle E (P.trans i j) (P.trans j l))]
    rw [A.add_assoc, A.add_comm (A.neg (extCocycle E (P.trans i k) (P.trans k l)))
        (A.neg (extCocycle E (P.trans i j) (P.trans j k)))]
  rw [hrearr, hcoc, ab_add_right_neg]

private theorem p2_lifting_iff_trivial (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G)
    (hG : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E P) i j k l = A.zero) :
    HasBundleLift E P ↔ GerbeTrivial A C ⟨liftingGerbeRaw E P, hG⟩ := by
  constructor
  · rintro ⟨L⟩
    have hker : ∀ i j, E.pi (Ghat.mul (L.liftTrans i j) (Ghat.inv (E.sec (P.trans i j)))) = G.one := by
      intro i j
      rw [E.pi_mul, grp_pi_inv, L.proj, E.pi_sec, G.mul_right_inv]
    let beta : C.Idx -> C.Idx -> A.Carrier := fun i j =>
      E.kerExtract (Ghat.mul (L.liftTrans i j) (Ghat.inv (E.sec (P.trans i j)))) (hker i j)
    have hL : ∀ i j, L.liftTrans i j = Ghat.mul (E.iota (beta i j)) (E.sec (P.trans i j)) := by
      intro i j
      show L.liftTrans i j = Ghat.mul (E.iota (E.kerExtract _ (hker i j))) (E.sec (P.trans i j))
      rw [E.iota_kerExtract, Ghat.mul_assoc, Ghat.mul_left_inv, Ghat.mul_one]
    refine ⟨fun i j => A.neg (beta i j), fun i j k hov => ?_⟩
    have hcocL := L.cocycle i j k hov
    have hcocP := P.cocycle i j k hov
    rw [hL i j, hL j k, hL i k] at hcocL
    have hlhs :
        Ghat.mul (Ghat.mul (E.iota (beta i j)) (E.sec (P.trans i j)))
          (Ghat.mul (E.iota (beta j k)) (E.sec (P.trans j k))) =
        Ghat.mul (E.iota (A.add (A.add (beta i j) (beta j k)) (liftingGerbeRaw E P i j k)))
          (E.sec (P.trans i k)) := by
      rw [Ghat.mul_assoc, ← Ghat.mul_assoc (E.sec (P.trans i j)) (E.iota (beta j k)),
          ← E.iota_central (beta j k) (E.sec (P.trans i j)),
          Ghat.mul_assoc (E.iota (beta j k)), ← Ghat.mul_assoc (E.iota (beta i j)),
          ← E.iota_add, ← extCocycle_spec E (P.trans i j) (P.trans j k), hcocP,
          ← Ghat.mul_assoc, ← E.iota_add]
      rfl
    rw [hlhs] at hcocL
    have hbeta : A.add (A.add (beta i j) (beta j k)) (liftingGerbeRaw E P i j k) = beta i k :=
      E.iota_inj _ _ (grp_mul_right_cancel Ghat hcocL)
    -- cechDelta1 A (-beta) i j k = (-beta j k - (-beta i k)) + (-beta i j) = beta i k - beta i j - beta j k
    unfold cechDelta1 AbGrp.sub
    rw [ab_neg_neg]
    have hgoal :
        A.add (A.add (A.neg (beta j k)) (beta i k)) (A.neg (beta i j)) =
        A.add (beta i k) (A.neg (A.add (beta i j) (beta j k))) := by
      rw [ab_neg_add, A.add_comm (A.neg (beta j k)) (beta i k),
          A.add_assoc, A.add_comm (A.neg (beta j k)) (A.neg (beta i j))]
    rw [hgoal, ← hbeta, A.add_comm (A.add (beta i j) (beta j k)) (liftingGerbeRaw E P i j k),
        A.add_assoc, ab_add_right_neg, A.add_zero]
  · rintro ⟨alpha, halpha⟩
    let liftT : C.Idx -> C.Idx -> Ghat.Carrier := fun i j =>
      Ghat.mul (E.iota (A.neg (alpha i j))) (E.sec (P.trans i j))
    refine ⟨⟨liftT, ?_, ?_⟩⟩
    · intro i j
      change E.pi (Ghat.mul (E.iota (A.neg (alpha i j))) (E.sec (P.trans i j))) = P.trans i j
      rw [E.pi_mul, E.pi_iota, E.pi_sec, G.one_mul]
    · intro i j k hov
      change Ghat.mul (Ghat.mul (E.iota (A.neg (alpha i j))) (E.sec (P.trans i j)))
               (Ghat.mul (E.iota (A.neg (alpha j k))) (E.sec (P.trans j k))) =
             Ghat.mul (E.iota (A.neg (alpha i k))) (E.sec (P.trans i k))
      have hcocP := P.cocycle i j k hov
      have ha := halpha i j k hov
      rw [Ghat.mul_assoc, ← Ghat.mul_assoc (E.sec (P.trans i j)) (E.iota (A.neg (alpha j k))),
          ← E.iota_central (A.neg (alpha j k)) (E.sec (P.trans i j)),
          Ghat.mul_assoc (E.iota (A.neg (alpha j k))), ← Ghat.mul_assoc (E.iota (A.neg (alpha i j))),
          ← E.iota_add, ← extCocycle_spec E (P.trans i j) (P.trans j k), hcocP,
          ← Ghat.mul_assoc, ← E.iota_add]
      have hsum :
          A.add (A.add (A.neg (alpha i j)) (A.neg (alpha j k)))
            (extCocycle E (P.trans i j) (P.trans j k)) = A.neg (alpha i k) := by
        change A.add (A.add (A.neg (alpha i j)) (A.neg (alpha j k)))
          (liftingGerbeRaw E P i j k) = A.neg (alpha i k)
        dsimp only at ha
        rw [← ha]
        unfold cechDelta1 AbGrp.sub
        rw [A.add_comm (A.add (alpha j k) (A.neg (alpha i k))) (alpha i j)]
        rw [← A.add_assoc (A.add (A.neg (alpha i j)) (A.neg (alpha j k))) (alpha i j)]
        rw [A.add_assoc (A.neg (alpha i j)) (A.neg (alpha j k)) (alpha i j),
            A.add_comm (A.neg (alpha j k)) (alpha i j),
            ← A.add_assoc (A.neg (alpha i j)) (alpha i j) (A.neg (alpha j k)),
            A.add_left_neg, A.zero_add, ← A.add_assoc, A.add_left_neg, A.zero_add]
      rw [hsum]

private theorem p2_lift_torsor (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E : CentralExt A Ghat G) (P : PrincipalGBundle C G)
    (L1 L2 : BundleLift E P) :
    ∃ B : CechBundle A C, ∀ i j,
      L1.liftTrans i j = Ghat.mul (E.iota (B.val i j)) (L2.liftTrans i j) := by
  have hker : ∀ i j, E.pi (Ghat.mul (L1.liftTrans i j) (Ghat.inv (L2.liftTrans i j))) = G.one := by
    intro i j
    rw [E.pi_mul, grp_pi_inv, L1.proj, L2.proj, G.mul_right_inv]
  let b : C.Idx -> C.Idx -> A.Carrier := fun i j =>
    E.kerExtract (Ghat.mul (L1.liftTrans i j) (Ghat.inv (L2.liftTrans i j))) (hker i j)
  have hb : ∀ i j, L1.liftTrans i j = Ghat.mul (E.iota (b i j)) (L2.liftTrans i j) := by
    intro i j
    show L1.liftTrans i j = Ghat.mul (E.iota (E.kerExtract _ (hker i j))) (L2.liftTrans i j)
    rw [E.iota_kerExtract, Ghat.mul_assoc, Ghat.mul_left_inv, Ghat.mul_one]
  refine ⟨⟨b, fun i j k hov => ?_⟩, hb⟩
  have h1 := L1.cocycle i j k hov
  have h2 := L2.cocycle i j k hov
  rw [hb i j, hb j k, hb i k] at h1
  rw [Ghat.mul_assoc, ← Ghat.mul_assoc (L2.liftTrans i j) (E.iota (b j k)),
      ← E.iota_central (b j k) (L2.liftTrans i j),
      Ghat.mul_assoc (E.iota (b j k)), ← Ghat.mul_assoc (E.iota (b i j)),
      ← E.iota_add, h2] at h1
  have heq : A.add (b i j) (b j k) = b i k :=
    E.iota_inj _ _ (grp_mul_right_cancel Ghat h1)
  unfold cechDelta1 AbGrp.sub
  rw [← heq, A.add_comm (A.add (b j k) (A.neg (A.add (b i j) (b j k)))) (b i j),
      ← A.add_assoc, A.add_comm (b i j) (b j k), A.add_comm (b j k) (b i j),
      ab_add_right_neg]

private theorem p2_section_independence (A : AbGrp) (Ghat G : Grp) (C : CechCover)
    (E1 E2 : CentralExt A Ghat G) (P : PrincipalGBundle C G)
    (h1 : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E1 P) i j k l = A.zero)
    (h2 : ∀ i j k l, C.ov4 i j k l -> cechDelta2 A (liftingGerbeRaw E2 P) i j k l = A.zero)
    (hiota : E1.iota = E2.iota) (hpi : E1.pi = E2.pi) :
    GerbeEquiv A C ⟨liftingGerbeRaw E1 P, h1⟩ ⟨liftingGerbeRaw E2 P, h2⟩ := by
  have hker : ∀ g : G.Carrier, E1.pi (Ghat.mul (E1.sec g) (Ghat.inv (E2.sec g))) = G.one := by
    intro g
    rw [E1.pi_mul, grp_pi_inv E1, E1.pi_sec, hpi, E2.pi_sec, G.mul_right_inv]
  let eta : G.Carrier -> A.Carrier := fun g =>
    E1.kerExtract (Ghat.mul (E1.sec g) (Ghat.inv (E2.sec g))) (hker g)
  have heta : ∀ g, E1.sec g = Ghat.mul (E1.iota (eta g)) (E2.sec g) := by
    intro g
    show E1.sec g = Ghat.mul (E1.iota (E1.kerExtract _ (hker g))) (E2.sec g)
    rw [E1.iota_kerExtract, Ghat.mul_assoc, Ghat.mul_left_inv, Ghat.mul_one]
  refine ⟨fun i j => eta (P.trans i j), fun i j k hov => ?_⟩
  have hcocP := P.cocycle i j k hov
  have hprod :
      Ghat.mul (E1.iota (A.add (extCocycle E1 (P.trans i j) (P.trans j k)) (eta (P.trans i k))))
        (E2.sec (P.trans i k)) =
      Ghat.mul (E1.iota (A.add (A.add (eta (P.trans i j)) (eta (P.trans j k)))
        (extCocycle E2 (P.trans i j) (P.trans j k))))
        (E2.sec (P.trans i k)) := by
    have hl :
        Ghat.mul (E1.iota (A.add (extCocycle E1 (P.trans i j) (P.trans j k)) (eta (P.trans i k))))
          (E2.sec (P.trans i k)) =
        Ghat.mul (E1.sec (P.trans i j)) (E1.sec (P.trans j k)) := by
      rw [E1.iota_add, Ghat.mul_assoc, ← heta (P.trans i k), ← hcocP, extCocycle_spec]
    have hr :
        Ghat.mul (E1.iota (A.add (A.add (eta (P.trans i j)) (eta (P.trans j k)))
          (extCocycle E2 (P.trans i j) (P.trans j k))))
          (E2.sec (P.trans i k)) =
        Ghat.mul (E1.sec (P.trans i j)) (E1.sec (P.trans j k)) := by
      rw [E1.iota_add, Ghat.mul_assoc, hiota, ← hcocP, extCocycle_spec E2,
          ← hiota, E1.iota_add, Ghat.mul_assoc, ← Ghat.mul_assoc (E1.iota (eta (P.trans j k))),
          E1.iota_central (eta (P.trans j k)) (E2.sec (P.trans i j)),
          Ghat.mul_assoc (E2.sec (P.trans i j)), ← Ghat.mul_assoc (E1.iota (eta (P.trans i j))),
          ← heta (P.trans i j), ← heta (P.trans j k)]
    rw [hl, hr]
  have heq :
      A.add (extCocycle E1 (P.trans i j) (P.trans j k)) (eta (P.trans i k)) =
      A.add (A.add (eta (P.trans i j)) (eta (P.trans j k)))
        (extCocycle E2 (P.trans i j) (P.trans j k)) :=
    E1.iota_inj _ _ (grp_mul_right_cancel Ghat hprod)
  change cechDelta1 A (fun u v => eta (P.trans u v)) i j k =
    A.sub (extCocycle E1 (P.trans i j) (P.trans j k)) (extCocycle E2 (P.trans i j) (P.trans j k))
  unfold cechDelta1 AbGrp.sub
  -- Need: (eta j k + (- eta i k)) + eta i j = w1 + (- w2)
  apply ab_eq_of_sub_eq_zero A
  unfold AbGrp.sub
  rw [ab_neg_add, ab_neg_neg]
  have hrw :
      A.add (A.add (A.add (eta (P.trans j k)) (A.neg (eta (P.trans i k)))) (eta (P.trans i j)))
        (A.add (A.neg (extCocycle E1 (P.trans i j) (P.trans j k)))
          (extCocycle E2 (P.trans i j) (P.trans j k))) =
      A.add
        (A.add (A.add (eta (P.trans i j)) (eta (P.trans j k)))
          (extCocycle E2 (P.trans i j) (P.trans j k)))
        (A.neg (A.add (extCocycle E1 (P.trans i j) (P.trans j k)) (eta (P.trans i k)))) := by
    rw [ab_neg_add]
    rw [A.add_assoc (eta (P.trans j k)) (A.neg (eta (P.trans i k))) (eta (P.trans i j)),
        A.add_comm (A.neg (eta (P.trans i k))) (eta (P.trans i j)),
        ← A.add_assoc (eta (P.trans j k)) (eta (P.trans i j)) (A.neg (eta (P.trans i k))),
        A.add_comm (eta (P.trans j k)) (eta (P.trans i j))]
    rw [A.add_comm (A.neg (extCocycle E1 (P.trans i j) (P.trans j k)))
        (extCocycle E2 (P.trans i j) (P.trans j k))]
    rw [ab_swap4]
    rw [A.add_comm (A.neg (eta (P.trans i k)))
        (A.neg (extCocycle E1 (P.trans i j) (P.trans j k)))]
  rw [hrw, heq, ab_add_right_neg]

private theorem pillar2_proof : Pillar2LiftingGerbes :=
  ⟨p2_extCocycle_cocycle, p2_liftingGerbe_cocycle, p2_lifting_iff_trivial,
   p2_lift_torsor, p2_section_independence⟩

/-! ### Pillar 3 Proofs: Bordism Complexes, Gerbe Holonomy & Anomaly Inflow -/

private theorem p3_gauge_invariant (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s : B.ch2.Carrier) (G1 G2 : CechGerbe A C)
    (hclosed : B.bdry2 s = B.ch1.zero) (heq : GerbeEquiv A C G1 G2) :
    B.eval2 s G1.val = B.eval2 s G2.val := by
  rcases heq with ⟨alpha, halpha⟩
  apply ab_eq_of_sub_eq_zero A
  unfold AbGrp.sub
  rw [← B.eval2_neg_right, ← B.eval2_add_right]
  have hcongr :
      B.eval2 s (fun i j k => A.add (G1.val i j k) (A.neg (G2.val i j k))) =
      B.eval2 s (cechDelta1 A alpha) :=
    B.eval2_congr s _ _ (fun i j k hov => (halpha i j k hov).symm)
  rw [hcongr, ← B.stokes2, hclosed, B.eval1_zero_left]

private theorem p3_cobordism_invariant (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s1 s2 : B.ch2.Carrier) (w : B.ch3.Carrier) (G : CechGerbe A C)
    (hbord : B.ch2.sub s1 s2 = B.bdry3 w) :
    B.eval2 s1 G.val = B.eval2 s2 G.val := by
  apply ab_eq_of_sub_eq_zero A
  unfold AbGrp.sub
  rw [← B.eval2_neg_left, ← B.eval2_add_left]
  change B.eval2 (B.ch2.sub s1 s2) G.val = A.zero
  rw [hbord, B.stokes3]
  have hcongr :
      B.eval3 w (cechDelta2 A G.val) = B.eval3 w (fun _ _ _ _ => A.zero) :=
    B.eval3_congr w _ _ (fun i j k l hov => G.cocycle i j k l hov)
  rw [hcongr, B.eval3_zero_right]

private theorem p3_nonNullCobordant (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s : B.ch2.Carrier) (G : CechGerbe A C)
    (hnonzero : B.eval2 s G.val ≠ A.zero) :
    ¬ ∃ w : B.ch3.Carrier, B.bdry3 w = s := by
  rintro ⟨w, hw⟩
  apply hnonzero
  rw [← hw, B.stokes3]
  have hcongr :
      B.eval3 w (cechDelta2 A G.val) = B.eval3 w (fun _ _ _ _ => A.zero) :=
    B.eval3_congr w _ _ (fun i j k l hov => G.cocycle i j k l hov)
  rw [hcongr, B.eval3_zero_right]

private theorem p3_anomaly_inflow (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (w1 w2 : B.ch3.Carrier) (s : B.ch2.Carrier)
    (bfield : C.Idx -> C.Idx -> C.Idx -> A.Carrier)
    (hw1 : B.bdry3 w1 = s) (hw2 : B.bdry3 w2 = s) :
    B.eval2 s bfield = B.eval3 w1 (cechDelta2 A bfield) ∧
    B.eval3 (B.ch3.sub w1 w2) (cechDelta2 A bfield) = A.zero := by
  constructor
  · rw [← hw1, B.stokes3]
  · unfold AbGrp.sub
    rw [B.eval3_add_left, B.eval3_neg_left, ← B.stokes3, ← B.stokes3, hw1, hw2, ab_add_right_neg]

private theorem p3_bihom (A : AbGrp) (C : CechCover) (B : BordismComplex A C)
    (s1 s2 : B.ch2.Carrier) (G1 G2 : CechGerbe A C) :
    B.eval2 (B.ch2.add s1 s2) G1.val = A.add (B.eval2 s1 G1.val) (B.eval2 s2 G1.val) ∧
    B.eval2 s1 (gerbeTensor A C G1 G2).val = A.add (B.eval2 s1 G1.val) (B.eval2 s1 G2.val) :=
  ⟨B.eval2_add_left s1 s2 G1.val, B.eval2_add_right s1 G1.val G2.val⟩

private theorem pillar3_proof : Pillar3CobordismHolonomy :=
  ⟨p3_gauge_invariant, p3_cobordism_invariant, p3_nonNullCobordant,
   p3_anomaly_inflow, p3_bihom⟩

/-! ### Pillar 4 Proofs: Concrete Non-Trivial Lifting Gerbe on RP^2 -/

private theorem xor_elim_pair (a b c : Bool) :
    xor (xor a b) (xor c b) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_pull_right (a b c : Bool) :
    xor (xor a b) c = xor (xor a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_cancel_right (a b : Bool) :
    xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem p4_rp2TriSum_liftingGerbe : rp2TriSum rp2LiftingGerbe.val = true := by
  decide

private theorem p4_rp2TriSum_delta1 (alpha : Fin 6 -> Fin 6 -> Bool) :
    rp2TriSum (cechDelta1 z2AbGrp alpha) = false := by
  -- Expand the 10-triangle fold over RP^2; each of the 15 edges appears twice mod 2
  let e01 := alpha ⟨0, by decide⟩ ⟨1, by decide⟩
  let e02 := alpha ⟨0, by decide⟩ ⟨2, by decide⟩
  let e03 := alpha ⟨0, by decide⟩ ⟨3, by decide⟩
  let e04 := alpha ⟨0, by decide⟩ ⟨4, by decide⟩
  let e05 := alpha ⟨0, by decide⟩ ⟨5, by decide⟩
  let e12 := alpha ⟨1, by decide⟩ ⟨2, by decide⟩
  let e13 := alpha ⟨1, by decide⟩ ⟨3, by decide⟩
  let e14 := alpha ⟨1, by decide⟩ ⟨4, by decide⟩
  let e15 := alpha ⟨1, by decide⟩ ⟨5, by decide⟩
  let e23 := alpha ⟨2, by decide⟩ ⟨3, by decide⟩
  let e24 := alpha ⟨2, by decide⟩ ⟨4, by decide⟩
  let e25 := alpha ⟨2, by decide⟩ ⟨5, by decide⟩
  let e34 := alpha ⟨3, by decide⟩ ⟨4, by decide⟩
  let e35 := alpha ⟨3, by decide⟩ ⟨5, by decide⟩
  let e45 := alpha ⟨4, by decide⟩ ⟨5, by decide⟩
  -- Unfold rp2TriSum on the 10 triangles
  change
    xor (xor (xor (xor (xor (xor (xor (xor (xor (xor false
      (xor (xor e12 e02) e01))
      (xor (xor e23 e03) e02))
      (xor (xor e34 e04) e03))
      (xor (xor e45 e05) e04))
      (xor (xor e15 e05) e01))
      (xor (xor e24 e14) e12))
      (xor (xor e35 e25) e23))
      (xor (xor e34 e14) e13))
      (xor (xor e45 e25) e24))
      (xor (xor e35 e15) e13) = false
  -- First group the 5 triangles around vertex 0 (canceling e01, e02, e03, e04, e05)
  have h5_0 :
      xor (xor (xor (xor (xor false
        (xor (xor e12 e02) e01))
        (xor (xor e23 e03) e02))
        (xor (xor e34 e04) e03))
        (xor (xor e45 e05) e04))
        (xor (xor e15 e05) e01) =
      xor (xor (xor (xor e12 e23) e34) e45) e15 := by
    have step1 : ∀ x y : Bool, xor false x = x := fun x _ => Bool.false_xor x
    rw [step1 _ false]
    -- Cancel e02
    have c02 : xor (xor (xor e12 e02) e01) (xor (xor e23 e03) e02) =
               xor (xor e12 e01) (xor e23 e03) := by
      rw [xor_pull_right e12 e02 e01, xor_elim_pair]
    rw [c02]
    -- Cancel e03
    have c03 : xor (xor (xor e12 e01) (xor e23 e03)) (xor (xor e34 e04) e03) =
               xor (xor (xor e12 e01) e23) (xor e34 e04) := by
      rw [← Bool.xor_assoc (xor e12 e01) e23 e03, xor_elim_pair]
    rw [c03]
    -- Cancel e04
    have c04 : xor (xor (xor (xor e12 e01) e23) (xor e34 e04)) (xor (xor e45 e05) e04) =
               xor (xor (xor (xor e12 e01) e23) e34) (xor e45 e05) := by
      rw [← Bool.xor_assoc (xor (xor e12 e01) e23) e34 e04, xor_elim_pair]
    rw [c04]
    -- Cancel e05 and e01
    have c05 :
        xor (xor (xor (xor (xor e12 e01) e23) e34) (xor e45 e05)) (xor (xor e15 e05) e01) =
        xor (xor (xor (xor e12 e23) e34) e45) e15 := by
      have hpull01 :
          xor (xor (xor (xor e12 e01) e23) e34) (xor e45 e05) =
          xor (xor (xor (xor (xor e12 e23) e34) e45) e05) e01 := by
        rw [xor_pull_right e12 e01 e23, xor_pull_right _ e01 e34,
            xor_pull_right _ e01 (xor e45 e05),
            ← Bool.xor_assoc (xor (xor e12 e23) e34) e45 e05]
      rw [hpull01, xor_elim_pair, xor_elim_pair]
    exact c05
  rw [h5_0]
  -- Now cancel the remaining 5 outer triangles with the 5-cycle boundary (e12, e23, e34, e45, e15)
  -- Group outer triangles:
  -- t6 = e24 ^ e14 ^ e12
  -- t7 = e35 ^ e25 ^ e23
  -- t8 = e34 ^ e14 ^ e13
  -- t9 = e45 ^ e25 ^ e24
  -- t10 = e35 ^ e15 ^ e13
  have h5_outer :
      xor (xor (xor (xor (xor (xor (xor (xor (xor e12 e23) e34) e45) e15)
        (xor (xor e24 e14) e12))
        (xor (xor e35 e25) e23))
        (xor (xor e34 e14) e13))
        (xor (xor e45 e25) e24))
        (xor (xor e35 e15) e13) = false := by
    -- Pair t6 with e12
    have s1 :
        xor (xor (xor (xor (xor e12 e23) e34) e45) e15) (xor (xor e24 e14) e12) =
        xor (xor (xor (xor e23 e34) e45) e15) (xor e24 e14) := by
      rw [Bool.xor_comm e12 e23, xor_pull_right e23 e12 e34, xor_pull_right _ e12 e45,
          xor_pull_right _ e12 e15, xor_elim_pair]
    rw [s1]
    -- Pair t7 with e23
    have s2 :
        xor (xor (xor (xor (xor e23 e34) e45) e15) (xor e24 e14)) (xor (xor e35 e25) e23) =
        xor (xor (xor (xor e34 e45) e15) (xor e24 e14)) (xor e35 e25) := by
      rw [Bool.xor_comm e23 e34, xor_pull_right e34 e23 e45, xor_pull_right _ e23 e15,
          xor_pull_right _ e23 (xor e24 e14), xor_elim_pair]
    rw [s2]
    -- Pair t8 with e34 and e14
    have s3 :
        xor (xor (xor (xor (xor e34 e45) e15) (xor e24 e14)) (xor e35 e25))
          (xor (xor e34 e14) e13) =
        xor (xor (xor (xor e45 e15) e24) (xor e35 e25)) e13 := by
      have hpull :
          xor (xor (xor (xor e34 e45) e15) (xor e24 e14)) (xor e35 e25) =
          xor (xor (xor (xor e45 e15) e24) (xor e35 e25)) (xor e34 e14) := by
        rw [Bool.xor_comm e34 e45, xor_pull_right e45 e34 e15,
            ← Bool.xor_assoc (xor (xor e45 e15) e34) e24 e14,
            xor_pull_right _ e34 e24, Bool.xor_assoc (xor (xor e45 e15) e24) e34 e14,
            xor_pull_right _ (xor e34 e14) (xor e35 e25)]
      rw [hpull, Bool.xor_comm (xor e34 e14) e13, ← Bool.xor_assoc,
          xor_pull_right _ (xor e34 e14) e13, xor_cancel_right]
    rw [s3]
    -- Pair t9 with e45, e25, e24
    have s4 :
        xor (xor (xor (xor (xor e45 e15) e24) (xor e35 e25)) e13)
          (xor (xor e45 e25) e24) =
        xor (xor e15 e35) e13 := by
      have hpull :
          xor (xor (xor (xor e45 e15) e24) (xor e35 e25)) e13 =
          xor (xor (xor e15 e35) e13) (xor (xor e45 e25) e24) := by
        rw [Bool.xor_comm e45 e15, xor_pull_right e15 e45 e24,
            ← Bool.xor_assoc (xor (xor e15 e24) e45) e35 e25,
            xor_pull_right (xor e15 e24) e45 e35,
            Bool.xor_assoc (xor (xor e15 e24) e35) e45 e25,
            xor_pull_right e15 e24 e35,
            Bool.xor_assoc (xor e15 e35) e24 (xor e45 e25),
            Bool.xor_comm e24 (xor e45 e25),
            xor_pull_right (xor e15 e35) (xor (xor e45 e25) e24) e13]
      rw [hpull, xor_cancel_right]
    rw [s4]
    -- Finally cancel t10 = (e35 ^ e15) ^ e13
    rw [Bool.xor_comm e15 e35, Bool.xor_self]
  exact h5_outer

private theorem p4_rp2TriSum_congr {f g : Fin 6 -> Fin 6 -> Fin 6 -> Bool}
    (h : ∀ i j k, isRP2Tri i j k = true -> f i j k = g i j k) :
    rp2TriSum f = rp2TriSum g := by
  unfold rp2TriSum rp2Tris
  simp only [List.foldl]
  rw [h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
      h ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide),
      h ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
      h ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide),
      h ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide),
      h ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide),
      h ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide),
      h ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide),
      h ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide),
      h ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)]

private theorem p4_gerbe_nontrivial :
    ¬ GerbeTrivial z2AbGrp rp2Cover rp2LiftingGerbe := by
  rintro ⟨alpha, halpha⟩
  let alpha' : Fin 6 -> Fin 6 -> Bool := alpha
  have h1 : rp2TriSum (cechDelta1 z2AbGrp alpha') = rp2TriSum rp2LiftingGerbe.val :=
    p4_rp2TriSum_congr halpha
  rw [p4_rp2TriSum_delta1 alpha', p4_rp2TriSum_liftingGerbe] at h1
  exact Bool.noConfusion h1

private theorem p4_no_z4_lift :
    ¬ HasBundleLift z4CentralExt rp2TautBundle := by
  intro hlift
  have htriv : GerbeTrivial z2AbGrp rp2Cover rp2LiftingGerbe :=
    (p2_lifting_iff_trivial z2AbGrp z4Grp z2Grp rp2Cover z4CentralExt rp2TautBundle
      rp2LiftingGerbe.cocycle).mp hlift
  exact p4_gerbe_nontrivial htriv

private theorem pillar4_proof : Pillar4RP2Model := by
  refine ⟨p4_gerbe_nontrivial, p4_no_z4_lift, p4_rp2TriSum_liftingGerbe,
    p4_rp2TriSum_delta1, ?_⟩
  intro B s heval
  apply p3_nonNullCobordant z2AbGrp rp2Cover B s rp2LiftingGerbe
  rw [heval, p4_rp2TriSum_liftingGerbe]
  exact Bool.noConfusion

theorem OMA.solution : type_of% @OMA.S_mo_314295.main :=
  ⟨pillar1_proof, pillar2_proof, pillar3_proof, pillar4_proof⟩
