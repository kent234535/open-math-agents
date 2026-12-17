import OMAStatements.S_mo_471563

namespace OMA.P_mo_471563

open OMA.S_mo_471563

private lemma add_zero {R : CRing} {G : Grp} (M : GModule R G) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma add_right_neg {R : CRing} {G : Grp} (M : GModule R G) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma neg_zero {R : CRing} {G : Grp} (M : GModule R G) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [add_zero] at h
  exact h

private lemma neg_neg {R : CRing} {G : Grp} (M : GModule R G) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  have h := congrArg (M.add (M.neg (M.neg x))) (M.add_left_neg x)
  rw [add_zero, ← M.add_assoc, M.add_left_neg, M.zero_add] at h
  exact h.symm

private lemma neg_add {R : CRing} {G : Grp} (M : GModule R G) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  have h1 : M.add (M.add (M.neg x) (M.neg y)) (M.add x y) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc (M.neg y) x y, M.add_comm (M.neg y) x,
        M.add_assoc x (M.neg y) y, M.add_left_neg, add_zero, M.add_left_neg]
  have h2 := congrArg (M.add (M.neg (M.add x y))) h1
  rw [add_zero, M.add_comm (M.add (M.neg x) (M.neg y)) (M.add x y),
      ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma sub_self {R : CRing} {G : Grp} (M : GModule R G) (x : M.carrier) :
    M.sub x x = M.zero :=
  add_right_neg M x

private lemma sub_zero {R : CRing} {G : Grp} (M : GModule R G) (x : M.carrier) :
    M.sub x M.zero = x := by
  unfold GModule.sub
  rw [neg_zero, add_zero]

private lemma eq_of_sub_eq_zero {R : CRing} {G : Grp} (M : GModule R G) {x y : M.carrier}
    (h : M.sub x y = M.zero) : x = y := by
  have h1 := congrArg (fun z => M.add z y) h
  unfold GModule.sub at h1
  rw [M.zero_add, M.add_assoc, M.add_left_neg, add_zero] at h1
  exact h1

private lemma add_four_swap {R : CRing} {G : Grp} (M : GModule R G)
    (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private lemma smulG_zero {R : CRing} {G : Grp} (M : GModule R G) (g : G.carrier) :
    M.smulG g M.zero = M.zero := by
  have h1 := M.smulG_add g M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smulG g M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma smulG_neg {R : CRing} {G : Grp} (M : GModule R G) (g : G.carrier) (x : M.carrier) :
    M.smulG g (M.neg x) = M.neg (M.smulG g x) := by
  have h1 := M.smulG_add g (M.neg x) x
  rw [M.add_left_neg, smulG_zero] at h1
  have h2 := congrArg (M.add (M.neg (M.smulG g x))) h1
  rw [add_zero, M.add_comm (M.smulG g (M.neg x)) (M.smulG g x),
      ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma smulG_sub {R : CRing} {G : Grp} (M : GModule R G) (g : G.carrier)
    (x y : M.carrier) : M.smulG g (M.sub x y) = M.sub (M.smulG g x) (M.smulG g y) := by
  unfold GModule.sub
  rw [M.smulG_add, smulG_neg]

private lemma smulR_zero {R : CRing} {G : Grp} (M : GModule R G) (r : R.carrier) :
    M.smulR r M.zero = M.zero := by
  have h1 := M.smulR_add r M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smulR r M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma smulR_neg {R : CRing} {G : Grp} (M : GModule R G) (r : R.carrier) (x : M.carrier) :
    M.smulR r (M.neg x) = M.neg (M.smulR r x) := by
  have h1 := M.smulR_add r (M.neg x) x
  rw [M.add_left_neg, smulR_zero] at h1
  have h2 := congrArg (M.add (M.neg (M.smulR r x))) h1
  rw [add_zero, M.add_comm (M.smulR r (M.neg x)) (M.smulR r x),
      ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma smulR_sub {R : CRing} {G : Grp} (M : GModule R G) (r : R.carrier)
    (x y : M.carrier) : M.smulR r (M.sub x y) = M.sub (M.smulR r x) (M.smulR r y) := by
  unfold GModule.sub
  rw [M.smulR_add, smulR_neg]

private lemma zero_smulR {R : CRing} {G : Grp} (M : GModule R G) (x : M.carrier) :
    M.smulR R.zero x = M.zero := by
  have h1 := M.add_smulR R.zero R.zero x
  rw [R.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smulR R.zero x))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

private lemma pair_zero_left {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (w : W.carrier) : P.pair V.zero w = T.zero := by
  have h1 := P.pair_add_left V.zero V.zero w
  rw [V.zero_add] at h1
  have h2 := congrArg (T.add (T.neg (P.pair V.zero w))) h1
  rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
  exact h2.symm

private lemma pair_zero_right {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : V.carrier) : P.pair v W.zero = T.zero := by
  have h1 := P.pair_add_right v W.zero W.zero
  rw [W.zero_add] at h1
  have h2 := congrArg (T.add (T.neg (P.pair v W.zero))) h1
  rw [T.add_left_neg, ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
  exact h2.symm

private lemma pair_neg_left {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : V.carrier) (w : W.carrier) :
    P.pair (V.neg v) w = T.neg (P.pair v w) := by
  have h1 := P.pair_add_left (V.neg v) v w
  rw [V.add_left_neg, pair_zero_left] at h1
  have h2 := congrArg (T.add (T.neg (P.pair v w))) h1
  rw [add_zero, T.add_comm (P.pair (V.neg v) w) (P.pair v w),
      ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
  exact h2.symm

private lemma pair_neg_right {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : V.carrier) (w : W.carrier) :
    P.pair v (W.neg w) = T.neg (P.pair v w) := by
  have h1 := P.pair_add_right v (W.neg w) w
  rw [W.add_left_neg, pair_zero_right] at h1
  have h2 := congrArg (T.add (T.neg (P.pair v w))) h1
  rw [add_zero, T.add_comm (P.pair v (W.neg w)) (P.pair v w),
      ← T.add_assoc, T.add_left_neg, T.zero_add] at h2
  exact h2.symm

private lemma pair_sub_left {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v1 v2 : V.carrier) (w : W.carrier) :
    P.pair (V.sub v1 v2) w = T.sub (P.pair v1 w) (P.pair v2 w) := by
  unfold GModule.sub
  rw [P.pair_add_left, pair_neg_left]

private lemma pair_sub_right {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : V.carrier) (w1 w2 : W.carrier) :
    P.pair v (W.sub w1 w2) = T.sub (P.pair v w1) (P.pair v w2) := by
  unfold GModule.sub
  rw [P.pair_add_right, pair_neg_right]

private lemma d1_d0_zero {R : CRing} {G : Grp} (M : GModule R G)
    (m : M.carrier) (g1 g2 : G.carrier) : d1 M (d0 M m) g1 g2 = M.zero := by
  unfold d1 d0
  rw [smulG_sub, ← M.smulG_mul]
  unfold GModule.sub
  rw [neg_add, neg_neg]
  rw [add_four_swap M (M.smulG (G.mul g1 g2) m) (M.neg (M.smulG g1 m))
        (M.neg (M.smulG (G.mul g1 g2) m)) m,
      add_right_neg, M.zero_add,
      M.add_comm (M.neg (M.smulG g1 m)) m,
      M.add_assoc, M.add_comm (M.neg (M.smulG g1 m)) (M.add (M.smulG g1 m) (M.neg m)),
      M.add_assoc (M.smulG g1 m) (M.neg m) (M.neg (M.smulG g1 m)),
      M.add_comm (M.neg m) (M.neg (M.smulG g1 m)),
      ← M.add_assoc (M.smulG g1 m) (M.neg (M.smulG g1 m)) (M.neg m),
      add_right_neg, M.zero_add, add_right_neg]

private lemma d2_d1_cancel {R : CRing} {G : Grp} (M : GModule R G)
    (a b c d e k : M.carrier) :
    M.sub
      (M.add
        (M.sub (M.add (M.sub a b) c) (M.add (M.sub a d) e))
        (M.add (M.sub b d) k))
      (M.add (M.sub c e) k) = M.zero := by
  unfold GModule.sub
  rw [neg_add, neg_add, neg_neg, neg_add, neg_add, neg_neg]
  have hcancel1 :
      M.add (M.add (M.add a (M.neg b)) c) (M.add (M.add (M.neg a) d) (M.neg e)) =
      M.add (M.add (M.neg b) d) (M.add c (M.neg e)) := by
    rw [add_four_swap M (M.add a (M.neg b)) c (M.add (M.neg a) d) (M.neg e),
        add_four_swap M a (M.neg b) (M.neg a) d,
        add_right_neg, M.zero_add]
  have hcancel2 :
      M.add (M.add (M.add b (M.neg d)) k) (M.add (M.add (M.neg c) e) (M.neg k)) =
      M.add (M.add b (M.neg d)) (M.add (M.neg c) e) := by
    rw [add_four_swap M (M.add b (M.neg d)) k (M.add (M.neg c) e) (M.neg k),
        add_right_neg, add_zero]
  rw [hcancel1, M.add_assoc, hcancel2]
  rw [add_four_swap M (M.add (M.neg b) d) (M.add c (M.neg e))
        (M.add b (M.neg d)) (M.add (M.neg c) e),
      add_four_swap M (M.neg b) d b (M.neg d),
      M.add_left_neg, add_right_neg, M.zero_add, M.zero_add,
      add_four_swap M c (M.neg e) (M.neg c) e,
      add_right_neg, M.add_left_neg, M.zero_add]

private lemma d2_d1_zero {R : CRing} {G : Grp} (M : GModule R G)
    (f : G.carrier → M.carrier) (g1 g2 g3 : G.carrier) :
    d2 M (d1 M f) g1 g2 g3 = M.zero := by
  unfold d2 d1
  rw [M.smulG_add, smulG_sub, ← M.smulG_mul, G.mul_assoc]
  exact d2_d1_cancel M _ _ _ _ _ _

private lemma z0_inv {R : CRing} {G : Grp} {M : GModule R G} (v : Z0 M) (g : G.carrier) :
    M.smulG g v.val = v.val :=
  eq_of_sub_eq_zero M (v.property g)

private lemma z1_cocycle_eq {R : CRing} {G : Grp} {M : GModule R G} (α : Z1 M)
    (g1 g2 : G.carrier) :
    α.val (G.mul g1 g2) = M.add (M.smulG g1 (α.val g2)) (α.val g1) := by
  have h := α.property g1 g2
  unfold d1 GModule.sub at h
  have h1 := congrArg (fun z => M.add z (α.val (G.mul g1 g2))) h
  rw [M.zero_add, M.add_assoc, M.add_comm (α.val g1) (α.val (G.mul g1 g2)),
      ← M.add_assoc, M.add_assoc (M.smulG g1 (α.val g2)),
      M.add_left_neg, add_zero] at h1
  exact h1.symm

private lemma cup0_is_cocycle {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : Z0 V) (β : Z2 W) (g1 g2 g3 : G.carrier) :
    d2 T (cup0Cochain P v.val β.val) g1 g2 g3 = T.zero := by
  unfold d2 cup0Cochain
  rw [P.pair_smulG, z0_inv v g1, ← pair_sub_right, ← P.pair_add_right, ← pair_sub_right]
  change P.pair v.val (d2 W β.val g1 g2 g3) = T.zero
  rw [β.property g1 g2 g3, pair_zero_right]

private lemma cup0_resp {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : Z0 V) {β1 β2 : Z2 W} (hβ : Cohom2 W β1 β2) :
    Cohom2 T
      ⟨cup0Cochain P v.val β1.val, cup0_is_cocycle P v β1⟩
      ⟨cup0Cochain P v.val β2.val, cup0_is_cocycle P v β2⟩ := by
  rcases hβ with ⟨h, hh⟩
  refine ⟨fun g => P.pair v.val (h g), fun g1 g2 => ?_⟩
  change T.sub (P.pair v.val (β1.val g1 g2)) (P.pair v.val (β2.val g1 g2)) =
    d1 T (fun g => P.pair v.val (h g)) g1 g2
  rw [← pair_sub_right, hh g1 g2]
  unfold d1
  rw [P.pair_add_right, pair_sub_right, P.pair_smulG, z0_inv v g1]

private lemma cup2_is_cocycle {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (α : Z2 V) (w : Z0 W) (g1 g2 g3 : G.carrier) :
    d2 T (cup2Cochain P α.val w.val) g1 g2 g3 = T.zero := by
  unfold d2 cup2Cochain
  rw [P.pair_smulG, z0_inv w, z0_inv w, z0_inv w, z0_inv w, z0_inv w]
  rw [← pair_sub_left, ← P.pair_add_left, ← pair_sub_left]
  change P.pair (d2 V α.val g1 g2 g3) w.val = T.zero
  rw [α.property g1 g2 g3, pair_zero_left]

private lemma cup2_resp {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) {α1 α2 : Z2 V} (hα : Cohom2 V α1 α2) (w : Z0 W) :
    Cohom2 T
      ⟨cup2Cochain P α1.val w.val, cup2_is_cocycle P α1 w⟩
      ⟨cup2Cochain P α2.val w.val, cup2_is_cocycle P α2 w⟩ := by
  rcases hα with ⟨h, hh⟩
  refine ⟨fun g => P.pair (h g) w.val, fun g1 g2 => ?_⟩
  change T.sub (P.pair (α1.val g1 g2) (W.smulG (G.mul g1 g2) w.val))
    (P.pair (α2.val g1 g2) (W.smulG (G.mul g1 g2) w.val)) =
    d1 T (fun g => P.pair (h g) w.val) g1 g2
  rw [z0_inv w, ← pair_sub_left, hh g1 g2]
  unfold d1
  rw [P.pair_add_left, pair_sub_left, P.pair_smulG, z0_inv w g1]

private lemma cup1_cocycle_cancel {R : CRing} {G : Grp} (T : GModule R G)
    (p q s : T.carrier) :
    T.sub (T.add (T.sub p (T.add p q)) (T.add q s)) s = T.zero := by
  unfold GModule.sub
  rw [neg_add, ← T.add_assoc p (T.neg p) (T.neg q), add_right_neg, T.zero_add,
      ← T.add_assoc (T.neg q) q s, T.add_left_neg, T.zero_add, add_right_neg]

private lemma cup1_is_cocycle {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (α : Z1 V) (β : Z1 W) (g1 g2 g3 : G.carrier) :
    d2 T (cup1Cochain P α.val β.val) g1 g2 g3 = T.zero := by
  unfold d2 cup1Cochain
  rw [P.pair_smulG, ← W.smulG_mul, z1_cocycle_eq α g1 g2, z1_cocycle_eq β g2 g3]
  rw [P.pair_add_left, W.smulG_add, ← W.smulG_mul, P.pair_add_right]
  exact cup1_cocycle_cancel T _ _ _

private lemma cup1_d0_left_cancel {R : CRing} {G : Grp} (T : GModule R G)
    (a b c : T.carrier) :
    T.sub a b = T.add (T.sub a (T.add b c)) c := by
  unfold GModule.sub
  rw [neg_add, T.add_assoc a (T.add (T.neg b) (T.neg c)) c,
      T.add_assoc (T.neg b) (T.neg c) c, T.add_left_neg, add_zero]

private lemma cup1_d0_left {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (v : V.carrier) (β : Z1 W) (g1 g2 : G.carrier) :
    cup1Cochain P (d0 V v) β.val g1 g2 = d1 T (fun g => P.pair v (β.val g)) g1 g2 := by
  dsimp only [cup1Cochain, d0, d1]
  rw [P.pair_smulG, z1_cocycle_eq β g1 g2, P.pair_add_right, pair_sub_left]
  exact cup1_d0_left_cancel T _ _ _

private lemma cup1_d0_right_cancel {R : CRing} {G : Grp} (T : GModule R G)
    (a b c : T.carrier) :
    T.sub b c = T.add (T.sub (T.neg a) (T.neg (T.add a b))) (T.neg c) := by
  unfold GModule.sub
  rw [neg_neg, ← T.add_assoc (T.neg a) a b, T.add_left_neg, T.zero_add]

private lemma cup1_d0_right {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (α : Z1 V) (w : W.carrier) (g1 g2 : G.carrier) :
    cup1Cochain P α.val (d0 W w) g1 g2 =
      d1 T (fun g => T.neg (P.pair (α.val g) (W.smulG g w))) g1 g2 := by
  dsimp only [cup1Cochain, d0, d1]
  rw [smulG_neg, P.pair_smulG, ← W.smulG_mul, z1_cocycle_eq α g1 g2, P.pair_add_left,
      smulG_sub, ← W.smulG_mul, pair_sub_right]
  exact cup1_d0_right_cancel T _ _ _

private lemma cup1_resp_left {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) {α1 α2 : Z1 V} (hα : Cohom1 V α1 α2) (β : Z1 W) :
    Cohom2 T
      ⟨cup1Cochain P α1.val β.val, cup1_is_cocycle P α1 β⟩
      ⟨cup1Cochain P α2.val β.val, cup1_is_cocycle P α2 β⟩ := by
  rcases hα with ⟨v, hv⟩
  refine ⟨fun g => P.pair v (β.val g), fun g1 g2 => ?_⟩
  change T.sub (cup1Cochain P α1.val β.val g1 g2) (cup1Cochain P α2.val β.val g1 g2) =
    d1 T (fun g => P.pair v (β.val g)) g1 g2
  unfold cup1Cochain
  rw [← pair_sub_left, hv g1]
  exact cup1_d0_left P v β g1 g2

private lemma cup1_resp_right {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) (α : Z1 V) {β1 β2 : Z1 W} (hβ : Cohom1 W β1 β2) :
    Cohom2 T
      ⟨cup1Cochain P α.val β1.val, cup1_is_cocycle P α β1⟩
      ⟨cup1Cochain P α.val β2.val, cup1_is_cocycle P α β2⟩ := by
  rcases hβ with ⟨w, hw⟩
  refine ⟨fun g => T.neg (P.pair (α.val g) (W.smulG g w)), fun g1 g2 => ?_⟩
  change T.sub (cup1Cochain P α.val β1.val g1 g2) (cup1Cochain P α.val β2.val g1 g2) =
    d1 T (fun g => T.neg (P.pair (α.val g) (W.smulG g w))) g1 g2
  unfold cup1Cochain
  rw [← pair_sub_right, ← smulG_sub, hw g2]
  exact cup1_d0_right P α w g1 g2

private lemma cup_products_well_defined {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T) :
    (∃ cup0 : Z0 V → H2 W → H2 T,
      ∀ (v : Z0 V) (β : Z2 W),
        ∃ h : ∀ g1 g2 g3, d2 T (cup0Cochain P v.val β.val) g1 g2 g3 = T.zero,
          cup0 v (Quot.mk (Cohom2 W) β) = Quot.mk (Cohom2 T) ⟨cup0Cochain P v.val β.val, h⟩) ∧
    (∃ cup1 : H1 V → H1 W → H2 T,
      ∀ (α : Z1 V) (β : Z1 W),
        ∃ h : ∀ g1 g2 g3, d2 T (cup1Cochain P α.val β.val) g1 g2 g3 = T.zero,
          cup1 (Quot.mk (Cohom1 V) α) (Quot.mk (Cohom1 W) β) =
            Quot.mk (Cohom2 T) ⟨cup1Cochain P α.val β.val, h⟩) ∧
    (∃ cup2 : H2 V → Z0 W → H2 T,
      ∀ (α : Z2 V) (w : Z0 W),
        ∃ h : ∀ g1 g2 g3, d2 T (cup2Cochain P α.val w.val) g1 g2 g3 = T.zero,
          cup2 (Quot.mk (Cohom2 V) α) w = Quot.mk (Cohom2 T) ⟨cup2Cochain P α.val w.val, h⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun v => Quot.lift
        (fun β => Quot.mk (Cohom2 T) ⟨cup0Cochain P v.val β.val, cup0_is_cocycle P v β⟩)
        (fun _ _ hβ => Quot.sound (cup0_resp P v hβ)), ?_⟩
    intro v β
    exact ⟨cup0_is_cocycle P v β, rfl⟩
  · let cup1Inner : Z1 V → H1 W → H2 T := fun α =>
      Quot.lift
        (fun β => Quot.mk (Cohom2 T) ⟨cup1Cochain P α.val β.val, cup1_is_cocycle P α β⟩)
        (fun _ _ hβ => Quot.sound (cup1_resp_right P α hβ))
    refine ⟨Quot.lift cup1Inner (fun α1 α2 hα => funext fun bw => by
        induction bw using Quot.ind with
        | _ β => exact Quot.sound (cup1_resp_left P hα β)), ?_⟩
    intro α β
    exact ⟨cup1_is_cocycle P α β, rfl⟩
  · refine ⟨fun c w => Quot.lift
        (fun α => Quot.mk (Cohom2 T) ⟨cup2Cochain P α.val w.val, cup2_is_cocycle P α w⟩)
        (fun _ _ hα => Quot.sound (cup2_resp P hα w)) c, ?_⟩
    intro α w
    exact ⟨cup2_is_cocycle P α w, rfl⟩

private def stdBasis (R : CRing) (G : Grp) (d : Nat) (i : Fin d) : Z0 (trivFreeMod R G d) :=
  ⟨fun j => if i.val = j.val then R.one else R.zero, fun _ =>
    funext fun j => sub_self (trivFreeMod R G d) _ |> fun h => congrFun h j⟩

private def coordZ2 {R : CRing} {G : Grp} {d : Nat} (M : GModule R G)
    (c : Z2 (powMod d M)) (i : Fin d) : Z2 M :=
  ⟨fun g1 g2 => c.val g1 g2 i, fun g1 g2 g3 => congrFun (c.property g1 g2 g3) i⟩

private lemma left_free_span (R : CRing) (G : Grp) (d : Nat) (W : GModule R G)
    (c : H2 (powMod d W)) : InCupSpan (leftFreePairing R G d W) c := by
  induction c using Quot.ind with
  | _ f =>
      have hprefix : ∀ k (hk : k ≤ d),
          ∃ s : Z2 (powMod d W),
            InCupSpan (leftFreePairing R G d W) (Quot.mk (Cohom2 (powMod d W)) s) ∧
            (∀ g1 g2 (j : Fin d), s.val g1 g2 j = if j.val < k then f.val g1 g2 j else W.zero) := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨zeroZ2 (powMod d W), InCupSpan.zero, fun _ _ j => ?_⟩
            have hlt : ¬ j.val < 0 := Nat.not_lt_zero j.val
            rw [if_neg hlt]
            rfl
        | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨s, hsSpan, hsVal⟩
            let idx : Fin d := ⟨k, hk⟩
            let v : Z0 (trivFreeMod R G d) := stdBasis R G d idx
            let β : Z2 W := coordZ2 W f idx
            let term : Z2 (powMod d W) :=
              ⟨cup0Cochain (leftFreePairing R G d W) v.val β.val,
                cup0_is_cocycle (leftFreePairing R G d W) v β⟩
            refine ⟨addZ2 (powMod d W) s term,
              InCupSpan.add hsSpan (InCupSpan.of_cup0 v β (cup0_is_cocycle _ v β)),
              fun g1 g2 j => ?_⟩
            change W.add (s.val g1 g2 j) (W.smulR (if k = j.val then R.one else R.zero) (f.val g1 g2 idx)) =
              if j.val < k + 1 then f.val g1 g2 j else W.zero
            rw [hsVal g1 g2 j]
            cases Nat.lt_or_ge j.val k with
            | inl hlt =>
                have hne : k ≠ j.val := by omega
                have hlt1 : j.val < k + 1 := by omega
                rw [if_pos hlt, if_neg hne, if_pos hlt1, zero_smulR, add_zero]
            | inr hge =>
                have hnlt : ¬ j.val < k := by omega
                cases Nat.decEq k j.val with
                | isTrue heq =>
                    have hlt1 : j.val < k + 1 := by omega
                    have hidx : idx = j := Fin.ext heq
                    rw [if_neg hnlt, if_pos heq, if_pos hlt1, W.zero_add, W.smulR_one, hidx]
                | isFalse hne =>
                    have hnlt1 : ¬ j.val < k + 1 := by omega
                    rw [if_neg hnlt, if_neg hne, if_neg hnlt1, W.zero_add, zero_smulR]
      rcases hprefix d (Nat.le_refl d) with ⟨s, hsSpan, hsVal⟩
      have hsf : s = f := by
        apply Subtype.ext
        funext g1 g2 j
        have h := hsVal g1 g2 j
        rw [if_pos j.isLt] at h
        exact h
      rw [← hsf]
      exact hsSpan

private lemma right_free_span (R : CRing) (G : Grp) (d : Nat) (V : GModule R G)
    (c : H2 (powMod d V)) : InCupSpan (rightFreePairing R G d V) c := by
  induction c using Quot.ind with
  | _ f =>
      have hprefix : ∀ k (hk : k ≤ d),
          ∃ s : Z2 (powMod d V),
            InCupSpan (rightFreePairing R G d V) (Quot.mk (Cohom2 (powMod d V)) s) ∧
            (∀ g1 g2 (j : Fin d), s.val g1 g2 j = if j.val < k then f.val g1 g2 j else V.zero) := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨zeroZ2 (powMod d V), InCupSpan.zero, fun _ _ j => ?_⟩
            have hlt : ¬ j.val < 0 := Nat.not_lt_zero j.val
            rw [if_neg hlt]
            rfl
        | succ k ih =>
            intro hk
            rcases ih (Nat.le_of_succ_le hk) with ⟨s, hsSpan, hsVal⟩
            let idx : Fin d := ⟨k, hk⟩
            let w : Z0 (trivFreeMod R G d) := stdBasis R G d idx
            let α : Z2 V := coordZ2 V f idx
            let term : Z2 (powMod d V) :=
              ⟨cup2Cochain (rightFreePairing R G d V) α.val w.val,
                cup2_is_cocycle (rightFreePairing R G d V) α w⟩
            refine ⟨addZ2 (powMod d V) s term,
              InCupSpan.add hsSpan (InCupSpan.of_cup2 α w (cup2_is_cocycle _ α w)),
              fun g1 g2 j => ?_⟩
            change V.add (s.val g1 g2 j) (V.smulR (if k = j.val then R.one else R.zero) (f.val g1 g2 idx)) =
              if j.val < k + 1 then f.val g1 g2 j else V.zero
            rw [hsVal g1 g2 j]
            cases Nat.lt_or_ge j.val k with
            | inl hlt =>
                have hne : k ≠ j.val := by omega
                have hlt1 : j.val < k + 1 := by omega
                rw [if_pos hlt, if_neg hne, if_pos hlt1, zero_smulR, add_zero]
            | inr hge =>
                have hnlt : ¬ j.val < k := by omega
                cases Nat.decEq k j.val with
                | isTrue heq =>
                    have hlt1 : j.val < k + 1 := by omega
                    have hidx : idx = j := Fin.ext heq
                    rw [if_neg hnlt, if_pos heq, if_pos hlt1, V.zero_add, V.smulR_one, hidx]
                | isFalse hne =>
                    have hnlt1 : ¬ j.val < k + 1 := by omega
                    rw [if_neg hnlt, if_neg hne, if_neg hnlt1, V.zero_add, zero_smulR]
      rcases hprefix d (Nat.le_refl d) with ⟨s, hsSpan, hsVal⟩
      have hsf : s = f := by
        apply Subtype.ext
        funext g1 g2 j
        have h := hsVal g1 g2 j
        rw [if_pos j.isLt] at h
        exact h
      rw [← hsf]
      exact hsSpan

private lemma addZ2_resp_left {R : CRing} {G : Grp} (M : GModule R G)
    {f1 f2 : Z2 M} (hf : Cohom2 M f1 f2) (g : Z2 M) :
    Cohom2 M (addZ2 M f1 g) (addZ2 M f2 g) := by
  rcases hf with ⟨h, hh⟩
  refine ⟨h, fun g1 g2 => ?_⟩
  change M.sub (M.add (f1.val g1 g2) (g.val g1 g2)) (M.add (f2.val g1 g2) (g.val g1 g2)) =
    d1 M h g1 g2
  unfold GModule.sub
  rw [neg_add, add_four_swap M (f1.val g1 g2) (g.val g1 g2) (M.neg (f2.val g1 g2)) (M.neg (g.val g1 g2)),
      add_right_neg, add_zero]
  exact hh g1 g2

private lemma addZ2_resp_right {R : CRing} {G : Grp} (M : GModule R G)
    (f : Z2 M) {g1 g2 : Z2 M} (hg : Cohom2 M g1 g2) :
    Cohom2 M (addZ2 M f g1) (addZ2 M f g2) := by
  rcases hg with ⟨h, hh⟩
  refine ⟨h, fun x y => ?_⟩
  change M.sub (M.add (f.val x y) (g1.val x y)) (M.add (f.val x y) (g2.val x y)) =
    d1 M h x y
  unfold GModule.sub
  rw [neg_add, add_four_swap M (f.val x y) (g1.val x y) (M.neg (f.val x y)) (M.neg (g2.val x y)),
      add_right_neg, M.zero_add]
  exact hh x y

private def addH2 {R : CRing} {G : Grp} (M : GModule R G) : H2 M → H2 M → H2 M :=
  Quot.lift
    (fun f => Quot.lift (fun g => Quot.mk (Cohom2 M) (addZ2 M f g))
      (fun _ _ hg => Quot.sound (addZ2_resp_right M f hg)))
    (fun _ _ hf => funext fun cg => by
      induction cg using Quot.ind with
      | _ g => exact Quot.sound (addZ2_resp_left M hf g))

private lemma smulZ2_resp {R : CRing} {G : Grp} (M : GModule R G) (r : R.carrier)
    {f1 f2 : Z2 M} (hf : Cohom2 M f1 f2) :
    Cohom2 M (smulZ2 M r f1) (smulZ2 M r f2) := by
  rcases hf with ⟨h, hh⟩
  refine ⟨fun g => M.smulR r (h g), fun g1 g2 => ?_⟩
  change M.sub (M.smulR r (f1.val g1 g2)) (M.smulR r (f2.val g1 g2)) =
    d1 M (fun g => M.smulR r (h g)) g1 g2
  rw [← smulR_sub, hh g1 g2]
  unfold d1
  rw [M.smulR_add, smulR_sub, M.smulG_smulR]

private def smulH2 {R : CRing} {G : Grp} (M : GModule R G) (r : R.carrier) : H2 M → H2 M :=
  Quot.lift (fun f => Quot.mk (Cohom2 M) (smulZ2 M r f))
    (fun _ _ hf => Quot.sound (smulZ2_resp M r hf))

private lemma cupSpan_zero_of_vanishing {R : CRing} {G : Grp} {V W T : GModule R G}
    (P : GBiPairing V W T)
    (hV0 : ∀ v : Z0 V, v.val = V.zero)
    (hW0 : ∀ w : Z0 W, w.val = W.zero)
    (h1 : (∀ α : Z1 V, ∃ v : V.carrier, ∀ g, α.val g = d0 V v g) ∨
          (∀ β : Z1 W, ∃ w : W.carrier, ∀ g, β.val g = d0 W w g))
    (c : H2 T) (hc : InCupSpan P c) : c = zeroH2 T := by
  induction hc with
  | zero => rfl
  | of_cup0 v β h =>
      have heq : (⟨cup0Cochain P v.val β.val, h⟩ : Z2 T) = zeroZ2 T := by
        apply Subtype.ext
        funext g1 g2
        change P.pair v.val (β.val g1 g2) = T.zero
        rw [hV0 v, pair_zero_left]
      rw [heq]; rfl
  | of_cup2 α w h =>
      have heq : (⟨cup2Cochain P α.val w.val, h⟩ : Z2 T) = zeroZ2 T := by
        apply Subtype.ext
        funext g1 g2
        change P.pair (α.val g1 g2) (W.smulG (G.mul g1 g2) w.val) = T.zero
        rw [hW0 w, smulG_zero, pair_zero_right]
      rw [heq]; rfl
  | of_cup1 α β h =>
      cases h1 with
      | inl hV1 =>
          rcases hV1 α with ⟨v, hv⟩
          refine Quot.sound ⟨fun g => P.pair v (β.val g), fun g1 g2 => ?_⟩
          change T.sub (cup1Cochain P α.val β.val g1 g2) T.zero =
            d1 T (fun g => P.pair v (β.val g)) g1 g2
          rw [sub_zero]
          have hα : cup1Cochain P α.val β.val g1 g2 = cup1Cochain P (d0 V v) β.val g1 g2 := by
            unfold cup1Cochain
            rw [hv g1]
          rw [hα]
          exact cup1_d0_left P v β g1 g2
      | inr hW1 =>
          rcases hW1 β with ⟨w, hw⟩
          refine Quot.sound ⟨fun g => T.neg (P.pair (α.val g) (W.smulG g w)), fun g1 g2 => ?_⟩
          change T.sub (cup1Cochain P α.val β.val g1 g2) T.zero =
            d1 T (fun g => T.neg (P.pair (α.val g) (W.smulG g w))) g1 g2
          rw [sub_zero]
          have hβ : cup1Cochain P α.val β.val g1 g2 = cup1Cochain P α.val (d0 W w) g1 g2 := by
            unfold cup1Cochain
            rw [hw g2]
          rw [hβ]
          exact cup1_d0_right P α w g1 g2
  | @add f g _ _ ihf ihg =>
      change addH2 T (Quot.mk (Cohom2 T) f) (Quot.mk (Cohom2 T) g) = zeroH2 T
      rw [ihf, ihg]
      have h0 : addZ2 T (zeroZ2 T) (zeroZ2 T) = zeroZ2 T := by
        apply Subtype.ext
        funext g1 g2
        exact T.zero_add T.zero
      change Quot.mk (Cohom2 T) (addZ2 T (zeroZ2 T) (zeroZ2 T)) = Quot.mk (Cohom2 T) (zeroZ2 T)
      rw [h0]
  | @smul r f _ ihf =>
      change smulH2 T r (Quot.mk (Cohom2 T) f) = zeroH2 T
      rw [ihf]
      have h0 : smulZ2 T r (zeroZ2 T) = zeroZ2 T := by
        apply Subtype.ext
        funext g1 g2
        exact smulR_zero T r
      change Quot.mk (Cohom2 T) (smulZ2 T r (zeroZ2 T)) = Quot.mk (Cohom2 T) (zeroZ2 T)
      rw [h0]

end OMA.P_mo_471563

theorem OMA.solution : type_of% @OMA.S_mo_471563.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R G M
    exact ⟨OMA.P_mo_471563.d1_d0_zero M, OMA.P_mo_471563.d2_d1_zero M⟩
  · intro R G V W T P
    exact OMA.P_mo_471563.cup_products_well_defined P
  · exact OMA.P_mo_471563.left_free_span
  · exact OMA.P_mo_471563.right_free_span
  · intro R G V W T P hV0 hW0 h1 c hc
    exact OMA.P_mo_471563.cupSpan_zero_of_vanishing P hV0 hW0 h1 c hc
