import OMAStatements.S_mo_120550

open OMA.S_mo_120550

namespace OMA.P_mo_120550

/-! ## General group lemmas -/

private theorem grp_left_cancel (G : SimpleGroup) {c a b : G.carrier}
    (h : G.mul c a = G.mul c b) : a = b := by
  have h1 := congrArg (G.mul (G.inv c)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_inv (G : SimpleGroup) (a : G.carrier) : G.inv (G.inv a) = a := by
  apply grp_left_cancel G (c := G.inv a)
  rw [G.mul_inv_cancel, G.inv_mul_cancel]

private theorem grp_inv_mul (G : SimpleGroup) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_left_cancel G (c := G.mul a b)
  rw [G.mul_inv_cancel, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv_cancel,
    G.one_mul, G.mul_inv_cancel]

private theorem grp_inv_one (G : SimpleGroup) : G.inv G.one = G.one := by
  apply grp_left_cancel G (c := G.one)
  rw [G.mul_inv_cancel, G.one_mul]

private theorem incG_inv {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)
    (n : S.N.carrier) : S.incG (S.N.inv n) = G.inv (S.incG n) := by
  apply grp_left_cancel G (c := S.incG n)
  rw [← S.incG_mul, S.N.mul_inv_cancel, S.incG_one, G.mul_inv_cancel]

/-! ## Quotient characterizations for `OrbitSpace` and `BalancedProd` -/

private theorem orbitRel_refl (G : SimpleGroup) (X : GroupAction G) (x : X.carrier) :
    OrbitRel G X x x :=
  ⟨G.one, X.one_act x⟩

private theorem orbitRel_symm {G : SimpleGroup} {X : GroupAction G} {x1 x2 : X.carrier}
    (h : OrbitRel G X x1 x2) : OrbitRel G X x2 x1 := by
  rcases h with ⟨g, rfl⟩
  exact ⟨G.inv g, by rw [← X.mul_act, G.inv_mul_cancel, X.one_act]⟩

private theorem orbitRel_trans {G : SimpleGroup} {X : GroupAction G} {x1 x2 x3 : X.carrier}
    (h1 : OrbitRel G X x1 x2) (h2 : OrbitRel G X x2 x3) : OrbitRel G X x1 x3 := by
  rcases h1 with ⟨g1, rfl⟩
  rcases h2 with ⟨g2, rfl⟩
  exact ⟨G.mul g2 g1, X.mul_act g2 g1 x1⟩

private theorem orbit_mk_eq_iff {G : SimpleGroup} {X : GroupAction G} {x1 x2 : X.carrier} :
    (Quot.mk (OrbitRel G X) x1 : OrbitSpace G X) = Quot.mk (OrbitRel G X) x2 ↔
      OrbitRel G X x1 x2 := by
  constructor
  · intro h
    have hlift : Quot.lift (OrbitRel G X x1)
        (fun _ _ hxy => propext ⟨fun hax => orbitRel_trans hax hxy,
          fun hay => orbitRel_trans hay (orbitRel_symm hxy)⟩)
        (Quot.mk (OrbitRel G X) x1) := orbitRel_refl G X x1
    rw [h] at hlift
    exact hlift
  · exact Quot.sound

private theorem balancedRel_refl {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)
    (p : G.carrier × S.Y.carrier) : BalancedRel S p p :=
  ⟨S.N.one, by rw [grp_inv_one S.N, S.incG_one, G.mul_one], (S.Y.one_act p.2).symm⟩

private theorem balancedRel_symm {G : SimpleGroup} {X : GroupAction G} {S : SubAction G X}
    {p1 p2 : G.carrier × S.Y.carrier} (h : BalancedRel S p1 p2) : BalancedRel S p2 p1 := by
  rcases h with ⟨n, hg, hy⟩
  refine ⟨S.N.inv n, ?_, ?_⟩
  · rw [hg, grp_inv_inv S.N, G.mul_assoc, ← S.incG_mul, S.N.inv_mul_cancel, S.incG_one, G.mul_one]
  · rw [hy, ← S.Y.mul_act, S.N.inv_mul_cancel, S.Y.one_act]

private theorem balancedRel_trans {G : SimpleGroup} {X : GroupAction G} {S : SubAction G X}
    {p1 p2 p3 : G.carrier × S.Y.carrier}
    (h1 : BalancedRel S p1 p2) (h2 : BalancedRel S p2 p3) : BalancedRel S p1 p3 := by
  rcases h1 with ⟨n1, hg1, hy1⟩
  rcases h2 with ⟨n2, hg2, hy2⟩
  refine ⟨S.N.mul n2 n1, ?_, ?_⟩
  · rw [hg2, hg1, grp_inv_mul S.N, S.incG_mul, G.mul_assoc]
  · rw [hy2, hy1, S.Y.mul_act]

private theorem balanced_mk_eq_iff {G : SimpleGroup} {X : GroupAction G} {S : SubAction G X}
    {p1 p2 : G.carrier × S.Y.carrier} :
    (Quot.mk (BalancedRel S) p1 : BalancedProd S) = Quot.mk (BalancedRel S) p2 ↔
      BalancedRel S p1 p2 := by
  constructor
  · intro h
    have hlift : Quot.lift (BalancedRel S p1)
        (fun _ _ hxy => propext ⟨fun hax => balancedRel_trans hax hxy,
          fun hay => balancedRel_trans hay (balancedRel_symm hxy)⟩)
        (Quot.mk (BalancedRel S) p1) := balancedRel_refl S p1
    rw [h] at hlift
    exact hlift
  · exact Quot.sound

/-! ## Part 1: Main Equivalence Theorem and G-Equivariance -/

private theorem groupoidEquiv_iff_orbit_inertia {G : SimpleGroup} {X : GroupAction G}
    (S : SubAction G X) :
    IsGroupoidEquiv S ↔ (IsBijective (orbitMap S) ∧ InertiaIso S) := by
  constructor
  · rintro ⟨hfaith, hfull, hess⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a1 a2 heq
      rcases Quot.exists_rep a1 with ⟨y1, rfl⟩
      rcases Quot.exists_rep a2 with ⟨y2, rfl⟩
      have horb : OrbitRel G X (S.incX y1) (S.incX y2) :=
        orbit_mk_eq_iff.mp heq
      rcases horb with ⟨g, hg⟩
      rcases hfull y1 y2 ⟨g, hg⟩ with ⟨f, _⟩
      exact Quot.sound ⟨f.val, f.property⟩
    · intro b
      rcases Quot.exists_rep b with ⟨x, rfl⟩
      rcases hess x with ⟨y, ⟨⟨g, hg⟩⟩⟩
      exact ⟨Quot.mk (OrbitRel S.N S.Y) y, Quot.sound ⟨g, hg⟩⟩
    · intro y
      exact ⟨fun f1 f2 h => hfaith y y f1 f2 h, fun h => hfull y y h⟩
  · rintro ⟨⟨horb_inj, horb_surj⟩, hinert⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y1 y2 f1 f2 heq
      apply Subtype.ext
      exact S.incG_inj f1.val f2.val (congrArg (fun x : ActionHom G X _ _ => x.val) heq)
    · intro y1 y2 ⟨g, hg⟩
      have horb_eq : orbitMap S (Quot.mk (OrbitRel S.N S.Y) y1) =
          orbitMap S (Quot.mk (OrbitRel S.N S.Y) y2) :=
        Quot.sound ⟨g, hg⟩
      have hy_rel : OrbitRel S.N S.Y y1 y2 := orbit_mk_eq_iff.mp (horb_inj _ _ horb_eq)
      rcases hy_rel with ⟨n, hn⟩
      have hstab : X.act (G.mul (G.inv (S.incG n)) g) (S.incX y1) = S.incX y1 := by
        rw [X.mul_act, hg, ← hn, S.equivar, ← X.mul_act, G.inv_mul_cancel, X.one_act]
      rcases (hinert y1).2 ⟨G.mul (G.inv (S.incG n)) g, hstab⟩ with ⟨m, hm⟩
      have hm_val : S.incG m.val = G.mul (G.inv (S.incG n)) g := congrArg Subtype.val hm
      refine ⟨⟨S.N.mul n m.val, by rw [S.Y.mul_act, m.property, hn]⟩, ?_⟩
      apply Subtype.ext
      change S.incG (S.N.mul n m.val) = g
      rw [S.incG_mul, hm_val, ← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
    · intro x
      rcases horb_surj (Quot.mk (OrbitRel G X) x) with ⟨q, hq⟩
      rcases Quot.exists_rep q with ⟨y, rfl⟩
      rcases orbit_mk_eq_iff.mp hq with ⟨g, hg⟩
      exact ⟨y, ⟨⟨g, hg⟩⟩⟩

private theorem balAction_iff_groupoidEquiv {G : SimpleGroup} {X : GroupAction G}
    (S : SubAction G X) :
    IsBijective (balActionMap S) ↔ IsGroupoidEquiv S := by
  constructor
  · rintro ⟨hbal_inj, hbal_surj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y1 y2 f1 f2 heq
      apply Subtype.ext
      exact S.incG_inj f1.val f2.val (congrArg (fun x : ActionHom G X _ _ => x.val) heq)
    · intro y1 y2 ⟨g, hg⟩
      have hact : balActionMap S (Quot.mk (BalancedRel S) (g, y1)) =
          balActionMap S (Quot.mk (BalancedRel S) (G.one, y2)) := by
        change X.act g (S.incX y1) = X.act G.one (S.incX y2)
        rw [hg, X.one_act]
      have hrel : BalancedRel S (g, y1) (G.one, y2) :=
        balanced_mk_eq_iff.mp (hbal_inj _ _ hact)
      rcases hrel with ⟨n, hg1, hy2⟩
      have hn_eq : S.incG n = g := by
        have h1 : G.mul G.one (S.incG n) = G.mul (G.mul g (S.incG (S.N.inv n))) (S.incG n) :=
          congrArg (fun z => G.mul z (S.incG n)) hg1
        rw [G.one_mul, G.mul_assoc, ← S.incG_mul, S.N.inv_mul_cancel, S.incG_one, G.mul_one] at h1
        exact h1
      refine ⟨⟨n, hy2.symm⟩, ?_⟩
      apply Subtype.ext
      exact hn_eq
    · intro x
      rcases hbal_surj x with ⟨z, hz⟩
      rcases Quot.exists_rep z with ⟨⟨g, y⟩, rfl⟩
      exact ⟨y, ⟨⟨g, hz⟩⟩⟩
  · rintro ⟨_, hfull, hess⟩
    refine ⟨?_, ?_⟩
    · intro z1 z2 heq
      rcases Quot.exists_rep z1 with ⟨⟨g1, y1⟩, rfl⟩
      rcases Quot.exists_rep z2 with ⟨⟨g2, y2⟩, rfl⟩
      change X.act g1 (S.incX y1) = X.act g2 (S.incX y2) at heq
      have hconj : X.act (G.mul (G.inv g2) g1) (S.incX y1) = S.incX y2 := by
        rw [X.mul_act, heq, ← X.mul_act, G.inv_mul_cancel, X.one_act]
      rcases hfull y1 y2 ⟨G.mul (G.inv g2) g1, hconj⟩ with ⟨f, hf⟩
      have hf_val : S.incG f.val = G.mul (G.inv g2) g1 := congrArg Subtype.val hf
      apply Quot.sound
      refine ⟨f.val, ?_, f.property.symm⟩
      change g2 = G.mul g1 (S.incG (S.N.inv f.val))
      rw [incG_inv S f.val, hf_val, grp_inv_mul G, grp_inv_inv G, ← G.mul_assoc,
        G.mul_inv_cancel, G.one_mul]
    · intro x
      rcases hess x with ⟨y, ⟨⟨g, hg⟩⟩⟩
      exact ⟨Quot.mk (BalancedRel S) (g, y), hg⟩

private theorem part1_main (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X) :
    (IsGroupoidEquiv S ↔ (IsBijective (orbitMap S) ∧ InertiaIso S)) ∧
    (IsBijective (balActionMap S) ↔ (IsBijective (orbitMap S) ∧ InertiaIso S)) ∧
    (∀ h : G.carrier, ∀ z : BalancedProd S,
      balActionMap S (balLeftAct S h z) = X.act h (balActionMap S z)) := by
  have h1 := groupoidEquiv_iff_orbit_inertia S
  have h2 := balAction_iff_groupoidEquiv S
  refine ⟨h1, h2.trans h1, ?_⟩
  intro h z
  rcases Quot.exists_rep z with ⟨⟨g, y⟩, rfl⟩
  exact X.mul_act h g (S.incX y)

/-! ## Part 2: Functoriality / Naturality for Presheaves of Transformation Groupoids -/

private theorem part2_naturality (G1 G2 : SimpleGroup) (X1 : GroupAction G1) (X2 : GroupAction G2)
    (S1 : SubAction G1 X1) (S2 : SubAction G2 X2) (φ : SubActionHom S1 S2)
    (h1 : IsBijective (orbitMap S1) ∧ InertiaIso S1)
    (h2 : IsBijective (orbitMap S2) ∧ InertiaIso S2) :
    IsGroupoidEquiv S1 ∧ IsGroupoidEquiv S2 ∧
    IsBijective (balActionMap S1) ∧ IsBijective (balActionMap S2) ∧
    (∀ z : BalancedProd S1,
      φ.mapX (balActionMap S1 z) = balActionMap S2 (mapBalancedProd φ z)) := by
  have hp1 := part1_main G1 X1 S1
  have hp2 := part1_main G2 X2 S2
  refine ⟨hp1.1.mpr h1, hp2.1.mpr h2, hp1.2.1.mpr h1, hp2.2.1.mpr h2, ?_⟩
  intro z
  rcases Quot.exists_rep z with ⟨⟨g, y⟩, rfl⟩
  change φ.mapX (X1.act g (S1.incX y)) = X2.act (φ.mapG g) (S2.incX (φ.mapY y))
  rw [φ.actX, φ.commX]

/-! ## Part 3: Flagship Lie-Algebra Example `GL_2(K)` on `gl_2(K)_{reg,ss}` -/

section FieldLemmas

private theorem f_add_zero (K : BaseField) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_add_right_neg (K : BaseField) (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem f_add_left_cancel (K : BaseField) {c a b : K.carrier}
    (h : K.add c a = K.add c b) : a = b := by
  have h1 := congrArg (K.add (K.neg c)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_eq_neg_of_add_eq_zero (K : BaseField) {a b : K.carrier}
    (h : K.add a b = K.zero) : a = K.neg b := by
  have h1 : K.add (K.add a b) (K.neg b) = K.add K.zero (K.neg b) :=
    congrArg (fun z => K.add z (K.neg b)) h
  rw [K.add_assoc, f_add_right_neg K, f_add_zero K, K.zero_add] at h1
  exact h1

private theorem f_neg_zero (K : BaseField) : K.neg K.zero = K.zero :=
  (f_eq_neg_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem f_neg_neg (K : BaseField) (a : K.carrier) : K.neg (K.neg a) = a :=
  (f_eq_neg_of_add_eq_zero K (f_add_right_neg K a)).symm

private theorem f_neg_add (K : BaseField) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply f_eq_neg_of_add_eq_zero K
  rw [K.add_assoc (K.neg a) (K.neg b) (K.add a b), K.add_comm a b,
    ← K.add_assoc (K.neg b) b a, K.add_left_neg b, K.zero_add, K.add_left_neg a]

private theorem f_mul_one (K : BaseField) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : BaseField) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_mul_zero (K : BaseField) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, f_add_zero K]
  exact f_add_left_cancel K h

private theorem f_zero_mul (K : BaseField) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero K]

private theorem f_mul_neg (K : BaseField) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_eq_neg_of_add_eq_zero K
  rw [← K.left_distrib, K.add_left_neg, f_mul_zero K]

private theorem f_neg_mul (K : BaseField) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg K, K.mul_comm]

private theorem f_neg_mul_neg (K : BaseField) (a b : K.carrier) :
    K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [f_neg_mul K, f_mul_neg K, f_neg_neg K]

private theorem f_inv_mul_cancel (K : BaseField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem f_eq_zero_of_mul_eq_zero (K : BaseField) {a b : K.carrier}
    (h : K.mul a b = K.zero) : a = K.zero ∨ b = K.zero := by
  by_cases ha : a = K.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (K.mul (K.inv a)) h
    rw [← K.mul_assoc, f_inv_mul_cancel K ha, K.one_mul, f_mul_zero K] at h1
    exact h1

private theorem f_mul_ne_zero (K : BaseField) {a b : K.carrier}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  rcases f_eq_zero_of_mul_eq_zero K h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem f_mul_right_cancel (K : BaseField) {c a b : K.carrier}
    (hc : c ≠ K.zero) (h : K.mul a c = K.mul b c) : a = b := by
  have h1 := congrArg (fun z => K.mul z (K.inv c)) h
  rw [K.mul_assoc, K.mul_assoc, K.mul_inv_cancel c hc, f_mul_one K, f_mul_one K] at h1
  exact h1

private theorem f_eq_of_mul_eq_mul_ne (K : BaseField) {x y z : K.carrier}
    (hz : z ≠ K.zero) (h : K.mul x z = K.mul y z) : x = y :=
  f_mul_right_cancel K hz h

private theorem f_eq_zero_of_mul_eq_mul_of_ne (K : BaseField) {x y z : K.carrier}
    (hxy : x ≠ y) (h : K.mul x z = K.mul y z) : z = K.zero := by
  by_cases hz : z = K.zero
  · exact hz
  · exact False.elim (hxy (f_eq_of_mul_eq_mul_ne K hz h))

private theorem f_add_four (K : BaseField) (a b c d : K.carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc a b (K.add c d), ← K.add_assoc b c d, K.add_comm b c,
    K.add_assoc c b d, ← K.add_assoc a c (K.add b d)]

private theorem f_add_cancel_mid (K : BaseField) (a b c : K.carrier) :
    K.add (K.add a b) (K.add (K.neg b) c) = K.add a c := by
  rw [K.add_assoc a b, ← K.add_assoc b (K.neg b) c, f_add_right_neg K, K.zero_add]

end FieldLemmas

section Mat2Lemmas

open Classical

private theorem mat2_ext (K : BaseField) {M N : Mat2 K}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; simp only at ha hb hc hd; subst ha hb hc hd; rfl

private theorem matMul_assoc (K : BaseField) (A B C : Mat2 K) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  apply mat2_ext K <;>
  · simp only [matMul, f_right_distrib K, K.left_distrib, K.mul_assoc]
    exact f_add_four K _ _ _ _

private theorem matOne_mul (K : BaseField) (A : Mat2 K) : matMul K (matOne K) A = A := by
  apply mat2_ext K <;>
  simp only [matMul, matOne, K.one_mul, f_zero_mul K, f_add_zero K, K.zero_add]

private theorem matMul_one (K : BaseField) (A : Mat2 K) : matMul K A (matOne K) = A := by
  apply mat2_ext K <;>
  simp only [matMul, matOne, f_mul_one K, f_mul_zero K, f_add_zero K, K.zero_add]

private theorem matDet_one (K : BaseField) : matDet K (matOne K) = K.one := by
  simp only [matDet, matOne, K.one_mul, f_mul_zero K, f_neg_zero K, f_add_zero K]

private theorem matDet_mul (K : BaseField) (A B : Mat2 K) :
    matDet K (matMul K A B) = K.mul (matDet K A) (matDet K B) := by
  simp only [matDet, matMul]
  -- Expand LHS: (Aa*Ba + Ab*Bc)(Ac*Bb + Ad*Bd) - (Aa*Bb + Ab*Bd)(Ac*Ba + Ad*Bc)
  rw [f_right_distrib K, K.left_distrib, K.left_distrib,
    f_right_distrib K, K.left_distrib, K.left_distrib,
    f_neg_add K, f_neg_add K, f_neg_add K]
  -- Reorder terms to cancel the 4 cross terms
  have h1 : K.mul (K.mul A.a B.a) (K.mul A.c B.b) = K.mul (K.mul A.a B.b) (K.mul A.c B.a) := by
    rw [K.mul_assoc A.a B.a, ← K.mul_assoc B.a A.c B.b, K.mul_comm B.a A.c,
      K.mul_assoc A.c B.a B.b, K.mul_comm B.a B.b, ← K.mul_assoc A.c B.b B.a,
      K.mul_comm A.c B.b, K.mul_assoc B.b A.c B.a, ← K.mul_assoc A.a B.b]
  have h2 : K.mul (K.mul A.b B.c) (K.mul A.d B.d) = K.mul (K.mul A.b B.d) (K.mul A.d B.c) := by
    rw [K.mul_assoc A.b B.c, ← K.mul_assoc B.c A.d B.d, K.mul_comm B.c A.d,
      K.mul_assoc A.d B.c B.d, K.mul_comm B.c B.d, ← K.mul_assoc A.d B.d B.c,
      K.mul_comm A.d B.d, K.mul_assoc B.d A.d B.c, ← K.mul_assoc A.b B.d]
  rw [h1, h2]
  rw [K.add_comm (K.mul (K.mul A.a B.b) (K.mul A.c B.a)) (K.mul (K.mul A.a B.a) (K.mul A.d B.d))]
  rw [f_add_four K
    (K.add (K.mul (K.mul A.a B.a) (K.mul A.d B.d)) (K.mul (K.mul A.a B.b) (K.mul A.c B.a)))
    (K.add (K.mul (K.mul A.b B.c) (K.mul A.c B.b)) (K.mul (K.mul A.b B.d) (K.mul A.d B.c)))
    (K.add (K.neg (K.mul (K.mul A.a B.b) (K.mul A.c B.a))) (K.neg (K.mul (K.mul A.a B.b) (K.mul A.d B.c))))
    (K.add (K.neg (K.mul (K.mul A.b B.d) (K.mul A.c B.a))) (K.neg (K.mul (K.mul A.b B.d) (K.mul A.d B.c))))]
  rw [f_add_cancel_mid K]
  rw [K.add_comm (K.neg (K.mul (K.mul A.b B.d) (K.mul A.c B.a)))
    (K.neg (K.mul (K.mul A.b B.d) (K.mul A.d B.c)))]
  rw [f_add_cancel_mid K]
  -- Now expand RHS: (Aa*Ad - Ab*Bc)(Ba*Bd - Bb*Bc)
  rw [f_right_distrib K, K.left_distrib, K.left_distrib,
    f_mul_neg K, f_neg_mul K, f_neg_mul_neg K]
  have t1 : K.mul (K.mul A.a B.a) (K.mul A.d B.d) = K.mul (K.mul A.a A.d) (K.mul B.a B.d) := by
    rw [K.mul_assoc A.a B.a, ← K.mul_assoc B.a A.d B.d, K.mul_comm B.a A.d,
      K.mul_assoc A.d B.a B.d, ← K.mul_assoc A.a A.d]
  have t2 : K.mul (K.mul A.b B.c) (K.mul A.c B.b) = K.mul (K.mul A.b A.c) (K.mul B.b B.c) := by
    rw [K.mul_assoc A.b B.c, ← K.mul_assoc B.c A.c B.b, K.mul_comm B.c A.c,
      K.mul_assoc A.c B.c B.b, K.mul_comm B.c B.b, ← K.mul_assoc A.b A.c]
  have t3 : K.mul (K.mul A.a B.b) (K.mul A.d B.c) = K.mul (K.mul A.a A.d) (K.mul B.b B.c) := by
    rw [K.mul_assoc A.a B.b, ← K.mul_assoc B.b A.d B.c, K.mul_comm B.b A.d,
      K.mul_assoc A.d B.b B.c, ← K.mul_assoc A.a A.d]
  have t4 : K.mul (K.mul A.b B.d) (K.mul A.c B.a) = K.mul (K.mul A.b A.c) (K.mul B.a B.d) := by
    rw [K.mul_assoc A.b B.d, ← K.mul_assoc B.d A.c B.a, K.mul_comm B.d A.c,
      K.mul_assoc A.c B.d B.a, K.mul_comm B.d B.a, ← K.mul_assoc A.b A.c]
  rw [t1, t2, t3, t4]
  rw [f_add_four K, K.add_comm (K.neg (K.mul (K.mul A.b A.c) (K.mul B.a B.d)))]
  exact f_add_four K _ _ _ _

private def matInv (K : BaseField) (M : Mat2 K) : Mat2 K :=
  let di := K.inv (matDet K M)
  ⟨K.mul di M.d, K.neg (K.mul di M.b), K.neg (K.mul di M.c), K.mul di M.a⟩

private theorem matMul_inv_cancel (K : BaseField) (M : Mat2 K) (hdet : matDet K M ≠ K.zero) :
    matMul K M (matInv K M) = matOne K := by
  apply mat2_ext K
  · simp only [matMul, matInv, matOne]
    rw [f_mul_neg K, ← K.mul_assoc M.a, K.mul_comm M.a (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.a M.d,
      ← K.mul_assoc M.b, K.mul_comm M.b (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.b M.c, ← f_mul_neg K, ← K.left_distrib]
    exact f_inv_mul_cancel K hdet
  · simp only [matMul, matInv, matOne]
    rw [f_mul_neg K, ← K.mul_assoc M.a, K.mul_comm M.a (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.a M.b,
      ← K.mul_assoc M.b, K.mul_comm M.b (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.b M.a, K.mul_comm M.b M.a, K.add_left_neg]
  · simp only [matMul, matInv, matOne]
    rw [f_mul_neg K, ← K.mul_assoc M.c, K.mul_comm M.c (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.c M.d,
      ← K.mul_assoc M.d, K.mul_comm M.d (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.d M.c, K.mul_comm M.d M.c, f_add_right_neg K]
  · simp only [matMul, matInv, matOne]
    rw [f_mul_neg K, ← K.mul_assoc M.c, K.mul_comm M.c (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.c M.b, K.mul_comm M.c M.b,
      ← K.mul_assoc M.d, K.mul_comm M.d (K.inv (matDet K M)),
      K.mul_assoc (K.inv (matDet K M)) M.d M.a, K.mul_comm M.d M.a,
      K.add_comm, ← f_mul_neg K, ← K.left_distrib]
    exact f_inv_mul_cancel K hdet

private theorem matInv_mul_cancel (K : BaseField) (M : Mat2 K) (hdet : matDet K M ≠ K.zero) :
    matMul K (matInv K M) M = matOne K := by
  apply mat2_ext K
  · simp only [matMul, matInv, matOne]
    rw [f_neg_mul K, K.mul_assoc (K.inv (matDet K M)) M.d M.a, K.mul_comm M.d M.a,
      K.mul_assoc (K.inv (matDet K M)) M.b M.c, ← f_mul_neg K, ← K.left_distrib]
    exact f_inv_mul_cancel K hdet
  · simp only [matMul, matInv, matOne]
    rw [f_neg_mul K, K.mul_assoc (K.inv (matDet K M)) M.d M.b,
      K.mul_assoc (K.inv (matDet K M)) M.b M.d, K.mul_comm M.d M.b, f_add_right_neg K]
  · simp only [matMul, matInv, matOne]
    rw [f_neg_mul K, K.mul_assoc (K.inv (matDet K M)) M.c M.a,
      K.mul_assoc (K.inv (matDet K M)) M.a M.c, K.mul_comm M.c M.a, K.add_left_neg]
  · simp only [matMul, matInv, matOne]
    rw [f_neg_mul K, K.mul_assoc (K.inv (matDet K M)) M.c M.b, K.mul_comm M.c M.b,
      K.mul_assoc (K.inv (matDet K M)) M.a M.d, K.add_comm, ← f_mul_neg K, ← K.left_distrib]
    exact f_inv_mul_cancel K hdet

private theorem matDet_inv_ne_zero (K : BaseField) (M : Mat2 K) (hdet : matDet K M ≠ K.zero) :
    matDet K (matInv K M) ≠ K.zero := by
  intro h
  have h1 := congrArg (matDet K) (matMul_inv_cancel K M hdet)
  rw [matDet_mul K, h, f_mul_zero K, matDet_one K] at h1
  exact K.zero_ne_one h1

private def gl2Group (K : BaseField) : SimpleGroup where
  carrier := { M : Mat2 K // matDet K M ≠ K.zero }
  one := ⟨matOne K, by rw [matDet_one K]; exact K.zero_ne_one.symm⟩
  mul A B := ⟨matMul K A.val B.val, by rw [matDet_mul K]; exact f_mul_ne_zero K A.property B.property⟩
  inv A := ⟨matInv K A.val, matDet_inv_ne_zero K A.val A.property⟩
  mul_assoc A B C := Subtype.ext (matMul_assoc K A.val B.val C.val)
  one_mul A := Subtype.ext (matOne_mul K A.val)
  mul_one A := Subtype.ext (matMul_one K A.val)
  inv_mul_cancel A := Subtype.ext (matInv_mul_cancel K A.val A.property)
  mul_inv_cancel A := Subtype.ext (matMul_inv_cancel K A.val A.property)

private def regSSAction (K : BaseField) : GroupAction (gl2Group K) where
  carrier := { M : Mat2 K //
    ∃ (P : { M : Mat2 K // matDet K M ≠ K.zero }) (l1 l2 : K.carrier),
      l1 ≠ l2 ∧ matMul K M P.val = matMul K P.val (matDiag K l1 l2) }
  act Q M :=
    ⟨matMul K (matMul K Q.val M.val) (matInv K Q.val), by
      rcases M.property with ⟨P, l1, l2, hne, hMP⟩
      refine ⟨(gl2Group K).mul Q P, l1, l2, hne, ?_⟩
      change matMul K (matMul K (matMul K Q.val M.val) (matInv K Q.val)) (matMul K Q.val P.val) =
        matMul K (matMul K Q.val P.val) (matDiag K l1 l2)
      rw [matMul_assoc K (matMul K Q.val M.val), ← matMul_assoc K (matInv K Q.val) Q.val P.val,
        matInv_mul_cancel K Q.val Q.property, matOne_mul K,
        matMul_assoc K Q.val M.val P.val, hMP, ← matMul_assoc K Q.val P.val]⟩
  one_act M := by
    apply Subtype.ext
    change matMul K (matMul K (matOne K) M.val) (matInv K (matOne K)) = M.val
    have hinv1 : matInv K (matOne K) = matOne K := by
      have h := matMul_inv_cancel K (matOne K) (by rw [matDet_one K]; exact K.zero_ne_one.symm)
      rw [matOne_mul K] at h
      exact h
    rw [matOne_mul K, hinv1, matMul_one K]
  mul_act Q1 Q2 M := by
    apply Subtype.ext
    change matMul K (matMul K (matMul K Q1.val Q2.val) M.val) (matInv K (matMul K Q1.val Q2.val)) =
      matMul K (matMul K Q1.val (matMul K (matMul K Q2.val M.val) (matInv K Q2.val))) (matInv K Q1.val)
    have hinv_mul : matInv K (matMul K Q1.val Q2.val) = matMul K (matInv K Q2.val) (matInv K Q1.val) :=
      congrArg Subtype.val (grp_inv_mul (gl2Group K) Q1 Q2)
    rw [hinv_mul, matMul_assoc K Q1.val Q2.val M.val,
      ← matMul_assoc K (matMul K Q1.val (matMul K Q2.val M.val)) (matInv K Q2.val) (matInv K Q1.val),
      matMul_assoc K Q1.val (matMul K Q2.val M.val) (matInv K Q2.val)]

private theorem isMonomial_one (K : BaseField) : IsMonomial K (matOne K) :=
  Or.inl ⟨rfl, rfl⟩

private theorem isMonomial_mul (K : BaseField) {A B : Mat2 K}
    (hA : IsMonomial K A) (hB : IsMonomial K B) : IsMonomial K (matMul K A B) := by
  rcases hA with ⟨hAb, hAc⟩ | ⟨hAa, hAd⟩ <;> rcases hB with ⟨hBb, hBc⟩ | ⟨hBa, hBd⟩
  · left; simp only [matMul, hAb, hAc, hBb, hBc, f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
  · right; simp only [matMul, hAb, hAc, hBa, hBd, f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
  · right; simp only [matMul, hAa, hAd, hBb, hBc, f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
  · left; simp only [matMul, hAa, hAd, hBa, hBd, f_mul_zero K, f_zero_mul K, K.zero_add, and_self]

private theorem isMonomial_inv (K : BaseField) {A : Mat2 K} (hA : IsMonomial K A) :
    IsMonomial K (matInv K A) := by
  rcases hA with ⟨hAb, hAc⟩ | ⟨hAa, hAd⟩
  · left; simp only [matInv, hAb, hAc, f_mul_zero K, f_neg_zero K, and_self]
  · right; simp only [matInv, hAa, hAd, f_mul_zero K, and_self]

private def monomialGroup (K : BaseField) : SimpleGroup where
  carrier := { P : (gl2Group K).carrier // IsMonomial K P.val }
  one := ⟨(gl2Group K).one, isMonomial_one K⟩
  mul A B := ⟨(gl2Group K).mul A.val B.val, isMonomial_mul K A.property B.property⟩
  inv A := ⟨(gl2Group K).inv A.val, isMonomial_inv K A.property⟩
  mul_assoc A B C := Subtype.ext ((gl2Group K).mul_assoc A.val B.val C.val)
  one_mul A := Subtype.ext ((gl2Group K).one_mul A.val)
  mul_one A := Subtype.ext ((gl2Group K).mul_one A.val)
  inv_mul_cancel A := Subtype.ext ((gl2Group K).inv_mul_cancel A.val)
  mul_inv_cancel A := Subtype.ext ((gl2Group K).mul_inv_cancel A.val)

private theorem monomial_not_both (K : BaseField) (P : (gl2Group K).carrier)
    (h1 : P.val.b = K.zero ∧ P.val.c = K.zero)
    (h2 : P.val.a = K.zero ∧ P.val.d = K.zero) : False := by
  apply P.property
  simp only [matDet, h1.1, h2.1, f_zero_mul K, f_neg_zero K, K.zero_add]

private noncomputable def tRegAction (K : BaseField) : GroupAction (monomialGroup K) where
  carrier := { p : K.carrier × K.carrier // p.1 ≠ p.2 }
  act P p :=
    if P.val.val.b = K.zero ∧ P.val.val.c = K.zero then p
    else ⟨(p.val.2, p.val.1), p.property.symm⟩
  one_act p := by
    have h1 : (monomialGroup K).one.val.val.b = K.zero ∧
        (monomialGroup K).one.val.val.c = K.zero := ⟨rfl, rfl⟩
    exact if_pos h1
  mul_act P Q p := by
    rcases P.property with hPd | hPa <;> rcases Q.property with hQd | hQa
    · have hPQd : ((monomialGroup K).mul P Q).val.val.b = K.zero ∧
          ((monomialGroup K).mul P Q).val.val.c = K.zero := by
        simp only [monomialGroup, gl2Group, matMul, hPd.1, hPd.2, hQd.1, hQd.2,
          f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
      rw [if_pos hPQd, if_pos hQd, if_pos hPd]
    · have hQa_not : ¬ (Q.val.val.b = K.zero ∧ Q.val.val.c = K.zero) :=
        fun h => monomial_not_both K Q.val h hQa
      have hPQa : ((monomialGroup K).mul P Q).val.val.a = K.zero ∧
          ((monomialGroup K).mul P Q).val.val.d = K.zero := by
        simp only [monomialGroup, gl2Group, matMul, hPd.1, hPd.2, hQa.1, hQa.2,
          f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
      have hPQ_not : ¬ (((monomialGroup K).mul P Q).val.val.b = K.zero ∧
          ((monomialGroup K).mul P Q).val.val.c = K.zero) :=
        fun h => monomial_not_both K ((monomialGroup K).mul P Q).val h hPQa
      rw [if_neg hPQ_not, if_neg hQa_not, if_pos hPd]
    · have hPa_not : ¬ (P.val.val.b = K.zero ∧ P.val.val.c = K.zero) :=
        fun h => monomial_not_both K P.val h hPa
      have hPQa : ((monomialGroup K).mul P Q).val.val.a = K.zero ∧
          ((monomialGroup K).mul P Q).val.val.d = K.zero := by
        simp only [monomialGroup, gl2Group, matMul, hPa.1, hPa.2, hQd.1, hQd.2,
          f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
      have hPQ_not : ¬ (((monomialGroup K).mul P Q).val.val.b = K.zero ∧
          ((monomialGroup K).mul P Q).val.val.c = K.zero) :=
        fun h => monomial_not_both K ((monomialGroup K).mul P Q).val h hPQa
      rw [if_neg hPQ_not, if_pos hQd, if_neg hPa_not]
    · have hPa_not : ¬ (P.val.val.b = K.zero ∧ P.val.val.c = K.zero) :=
        fun h => monomial_not_both K P.val h hPa
      have hQa_not : ¬ (Q.val.val.b = K.zero ∧ Q.val.val.c = K.zero) :=
        fun h => monomial_not_both K Q.val h hQa
      have hPQd : ((monomialGroup K).mul P Q).val.val.b = K.zero ∧
          ((monomialGroup K).mul P Q).val.val.c = K.zero := by
        simp only [monomialGroup, gl2Group, matMul, hPa.1, hPa.2, hQa.1, hQa.2,
          f_mul_zero K, f_zero_mul K, K.zero_add, and_self]
      rw [if_pos hPQd, if_neg hQa_not, if_neg hPa_not]

private theorem tRegAction_act_diag (K : BaseField) (P : (monomialGroup K).carrier)
    (p : (tRegAction K).carrier) (h : P.val.val.b = K.zero ∧ P.val.val.c = K.zero) :
    (tRegAction K).act P p = p := if_pos h

private theorem tRegAction_act_anti (K : BaseField) (P : (monomialGroup K).carrier)
    (p : (tRegAction K).carrier) (h : ¬ (P.val.val.b = K.zero ∧ P.val.val.c = K.zero)) :
    (tRegAction K).act P p = ⟨(p.val.2, p.val.1), p.property.symm⟩ := if_neg h

private noncomputable def cartanSubAction (K : BaseField) :
    SubAction (gl2Group K) (regSSAction K) where
  N := monomialGroup K
  Y := tRegAction K
  incG := Subtype.val
  incG_inj _ _ h := Subtype.ext h
  incG_one := rfl
  incG_mul _ _ := rfl
  incX p := ⟨matDiag K p.val.1 p.val.2,
    ⟨(gl2Group K).one, p.val.1, p.val.2, p.property,
      by change matMul K (matDiag K p.val.1 p.val.2) (matOne K) = matMul K (matOne K) (matDiag K p.val.1 p.val.2); rw [matMul_one K, matOne_mul K]⟩⟩
  incX_inj p1 p2 h := by
    have hval := congrArg Subtype.val h
    have ha := congrArg Mat2.a hval
    have hd := congrArg Mat2.d hval
    apply Subtype.ext
    exact Prod.ext ha hd
  equivar P p := by
    apply Subtype.ext
    change matDiag K ((tRegAction K).act P p).val.1 ((tRegAction K).act P p).val.2 =
      matMul K (matMul K P.val.val (matDiag K p.val.1 p.val.2)) (matInv K P.val.val)
    -- Multiply both sides on the right by P.val.val; suffices to prove diag(...) * P = P * diag(p)
    have hright : ∀ A B : Mat2 K,
        matMul K A P.val.val = matMul K B P.val.val → A = B := fun A B h => by
      have h1 := congrArg (fun Z => matMul K Z (matInv K P.val.val)) h
      rw [matMul_assoc K A, matMul_assoc K B, matMul_inv_cancel K P.val.val P.val.property,
        matMul_one K, matMul_one K] at h1
      exact h1
    apply hright
    rw [matMul_assoc K (matMul K P.val.val (matDiag K p.val.1 p.val.2)),
      matInv_mul_cancel K P.val.val P.val.property, matMul_one K]
    rcases P.property with hPd | hPa
    · rw [tRegAction_act_diag K P p hPd]
      apply mat2_ext K <;>
      simp only [matMul, matDiag, hPd.1, hPd.2, f_mul_zero K, f_zero_mul K, f_add_zero K,
        K.zero_add, K.mul_comm]
    · have hPa_not : ¬ (P.val.val.b = K.zero ∧ P.val.val.c = K.zero) :=
        fun h => monomial_not_both K P.val h hPa
      rw [tRegAction_act_anti K P p hPa_not]
      apply mat2_ext K <;>
      simp only [matMul, matDiag, hPa.1, hPa.2, f_mul_zero K, f_zero_mul K, f_add_zero K,
        K.zero_add, K.mul_comm]

/-- Key conjugacy lemma for regular semisimple diagonal matrices:
if `P ∈ GL_2(K)` conjugates `diag(l1, l2)` to `diag(m1, m2)` with `l1 ≠ l2` and `m1 ≠ m2`,
then `P` is monomial and acts on `(l1, l2)` to give `(m1, m2)`. -/
private theorem gl2_diag_conj_monomial (K : BaseField) (P : (gl2Group K).carrier)
    (l1 l2 m1 m2 : K.carrier) (hl : l1 ≠ l2)
    (hconj : matMul K (matDiag K m1 m2) P.val = matMul K P.val (matDiag K l1 l2)) :
    IsMonomial K P.val ∧
      ((P.val.b = K.zero ∧ P.val.c = K.zero ∧ m1 = l1 ∧ m2 = l2) ∨
       (P.val.a = K.zero ∧ P.val.d = K.zero ∧ m1 = l2 ∧ m2 = l1)) := by
  have ha : K.mul m1 P.val.a = K.mul l1 P.val.a := by
    have h := congrArg Mat2.a hconj
    simp only [matMul, matDiag, f_zero_mul K, f_mul_zero K, f_add_zero K] at h
    rw [K.mul_comm P.val.a l1] at h
    exact h
  have hb : K.mul m1 P.val.b = K.mul l2 P.val.b := by
    have h := congrArg Mat2.b hconj
    simp only [matMul, matDiag, f_zero_mul K, f_mul_zero K, f_add_zero K, K.zero_add] at h
    rw [K.mul_comm P.val.b l2] at h
    exact h
  have hc : K.mul m2 P.val.c = K.mul l1 P.val.c := by
    have h := congrArg Mat2.c hconj
    simp only [matMul, matDiag, f_zero_mul K, f_mul_zero K, f_add_zero K, K.zero_add] at h
    rw [K.mul_comm P.val.c l1] at h
    exact h
  have hd : K.mul m2 P.val.d = K.mul l2 P.val.d := by
    have h := congrArg Mat2.d hconj
    simp only [matMul, matDiag, f_zero_mul K, f_mul_zero K, f_add_zero K, K.zero_add] at h
    rw [K.mul_comm P.val.d l2] at h
    exact h
  by_cases ha0 : P.val.a = K.zero
  · have hbc : K.mul P.val.b P.val.c ≠ K.zero := by
      intro h0
      apply P.property
      simp only [matDet, ha0, f_zero_mul K, h0, f_neg_zero K, K.zero_add]
    have hb0 : P.val.b ≠ K.zero := fun h => hbc (by rw [h, f_zero_mul K])
    have hc0 : P.val.c ≠ K.zero := fun h => hbc (by rw [h, f_mul_zero K])
    have hm1 : m1 = l2 := f_eq_of_mul_eq_mul_ne K hb0 hb
    have hm2 : m2 = l1 := f_eq_of_mul_eq_mul_ne K hc0 hc
    have hd0 : P.val.d = K.zero :=
      f_eq_zero_of_mul_eq_mul_of_ne K (by rw [hm2]; exact hl) hd
    exact ⟨Or.inr ⟨ha0, hd0⟩, Or.inr ⟨ha0, hd0, hm1, hm2⟩⟩
  · have hm1 : m1 = l1 := f_eq_of_mul_eq_mul_ne K ha0 ha
    have hb0 : P.val.b = K.zero :=
      f_eq_zero_of_mul_eq_mul_of_ne K (by rw [hm1]; exact hl) hb
    have hd0 : P.val.d ≠ K.zero := by
      intro h0
      apply P.property
      simp only [matDet, h0, hb0, f_mul_zero K, f_zero_mul K, f_neg_zero K, K.zero_add]
    have hm2 : m2 = l2 := f_eq_of_mul_eq_mul_ne K hd0 hd
    have hc0 : P.val.c = K.zero :=
      f_eq_zero_of_mul_eq_mul_of_ne K (by rw [hm2]; exact hl.symm) hc
    exact ⟨Or.inl ⟨hb0, hc0⟩, Or.inl ⟨hb0, hc0, hm1, hm2⟩⟩

private theorem part3_gl2_example (K : BaseField) :
    ∃ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X)
      (eG : G.carrier → { M : Mat2 K // matDet K M ≠ K.zero })
      (eX : X.carrier → { M : Mat2 K //
        ∃ (P : { M : Mat2 K // matDet K M ≠ K.zero }) (l1 l2 : K.carrier),
          l1 ≠ l2 ∧ matMul K M P.val = matMul K P.val (matDiag K l1 l2) })
      (eN : S.N.carrier → { P : { M : Mat2 K // matDet K M ≠ K.zero } // IsMonomial K P.val })
      (eY : S.Y.carrier → { p : K.carrier × K.carrier // p.1 ≠ p.2 }),
      IsBijective eG ∧ IsBijective eX ∧ IsBijective eN ∧ IsBijective eY ∧
      (eG G.one).val = matOne K ∧
      (∀ A B, (eG (G.mul A B)).val = matMul K (eG A).val (eG B).val) ∧
      (∀ P M, matMul K (eX (X.act P M)).val (eG P).val = matMul K (eG P).val (eX M).val) ∧
      (∀ n, eG (S.incG n) = (eN n).val) ∧
      (∀ y, (eX (S.incX y)).val = matDiag K (eY y).val.1 (eY y).val.2) ∧
      IsBijective (orbitMap S) ∧ InertiaIso S ∧
      IsGroupoidEquiv S ∧ IsBijective (balActionMap S) := by
  let G := gl2Group K
  let X := regSSAction K
  let S := cartanSubAction K
  have hid : ∀ {α : Type}, IsBijective (fun x : α => x) :=
    fun {_} => ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩
  have hequiv : IsGroupoidEquiv S := by
    refine ⟨?_, ?_, ?_⟩
    · intro y1 y2 f1 f2 heq
      apply Subtype.ext
      exact S.incG_inj f1.val f2.val (congrArg (fun x : ActionHom G X _ _ => x.val) heq)
    · intro y1 y2 ⟨P, hP⟩
      have hconj : matMul K (matDiag K y2.val.1 y2.val.2) P.val =
          matMul K P.val (matDiag K y1.val.1 y1.val.2) := by
        have h1 := congrArg (fun Z => matMul K Z.val P.val) hP
        change matMul K (matMul K (matMul K P.val (matDiag K y1.val.1 y1.val.2))
            (matInv K P.val)) P.val = matMul K (matDiag K y2.val.1 y2.val.2) P.val at h1
        rw [matMul_assoc K (matMul K P.val (matDiag K y1.val.1 y1.val.2)),
          matInv_mul_cancel K P.val P.property, matMul_one K] at h1
        exact h1.symm
      rcases gl2_diag_conj_monomial K P y1.val.1 y1.val.2 y2.val.1 y2.val.2
          y1.property hconj with ⟨hmon, hcase⟩
      let n : S.N.carrier := ⟨P, hmon⟩
      refine ⟨⟨n, ?_⟩, Subtype.ext rfl⟩
      apply Subtype.ext
      rcases hcase with ⟨hb0, hc0, hm1, hm2⟩ | ⟨ha0, hd0, hm1, hm2⟩
      · change ((tRegAction K).act n y1).val = y2.val
        rw [tRegAction_act_diag K n y1 ⟨hb0, hc0⟩]
        exact Prod.ext hm1.symm hm2.symm
      · have hnot : ¬ (P.val.b = K.zero ∧ P.val.c = K.zero) :=
          fun h => monomial_not_both K P h ⟨ha0, hd0⟩
        change ((tRegAction K).act n y1).val = y2.val
        rw [tRegAction_act_anti K n y1 hnot]
        exact Prod.ext hm1.symm hm2.symm
    · intro M
      rcases M.property with ⟨P, l1, l2, hne, hMP⟩
      refine ⟨⟨(l1, l2), hne⟩, ⟨⟨P, ?_⟩⟩⟩
      apply Subtype.ext
      change matMul K (matMul K P.val (matDiag K l1 l2)) (matInv K P.val) = M.val
      rw [← hMP, matMul_assoc K M.val P.val, matMul_inv_cancel K P.val P.property, matMul_one K]
  have hp1 := part1_main G X S
  have horb_in := hp1.1.mp hequiv
  have hbal := hp1.2.1.mpr horb_in
  refine ⟨G, X, S, id, id, id, id, hid, hid, hid, hid, rfl, fun _ _ => rfl, ?_,
    fun _ => rfl, fun _ => rfl, horb_in.1, horb_in.2, hequiv, hbal⟩
  intro P M
  change matMul K (matMul K (matMul K P.val M.val) (matInv K P.val)) P.val = matMul K P.val M.val
  rw [matMul_assoc K (matMul K P.val M.val), matInv_mul_cancel K P.val P.property, matMul_one K]

end Mat2Lemmas

/-! ## Part 4: Sharpness Counterexamples -/

private def boolGroup : SimpleGroup where
  carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

private def unitGroup : SimpleGroup where
  carrier := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul u := by cases u; rfl
  mul_one u := by cases u; rfl
  inv_mul_cancel _ := rfl
  mul_inv_cancel _ := rfl

private theorem part4_sharpness :
    (∃ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X),
      IsBijective (orbitMap S) ∧ ¬ InertiaIso S ∧
      ¬ IsGroupoidEquiv S ∧ ¬ IsBijective (balActionMap S)) ∧
    (∃ (G : SimpleGroup) (X : GroupAction G) (S : SubAction G X),
      InertiaIso S ∧ ¬ IsBijective (orbitMap S) ∧
      ¬ IsGroupoidEquiv S ∧ ¬ IsBijective (balActionMap S)) := by
  constructor
  · -- Counterexample 1: G = Z/2 acting trivially on Unit, N = 1, Y = Unit
    let X : GroupAction boolGroup := {
      carrier := Unit
      act _ _ := ()
      one_act := fun u => by cases u; rfl
      mul_act _ _ _ := rfl
    }
    let Y : GroupAction unitGroup := {
      carrier := Unit
      act _ _ := ()
      one_act := fun u => by cases u; rfl
      mul_act _ _ _ := rfl
    }
    let S : SubAction boolGroup X := {
      N := unitGroup
      Y := Y
      incG _ := false
      incG_inj := fun u1 u2 _ => by cases u1; cases u2; rfl
      incG_one := rfl
      incG_mul _ _ := rfl
      incX _ := ()
      incX_inj := fun u1 u2 _ => by cases u1; cases u2; rfl
      equivar _ _ := rfl
    }
    have horb : IsBijective (orbitMap S) := by
      refine ⟨?_, ?_⟩
      · intro a1 a2 _
        rcases Quot.exists_rep a1 with ⟨u1, rfl⟩
        rcases Quot.exists_rep a2 with ⟨u2, rfl⟩
        cases u1; cases u2; rfl
      · intro b
        rcases Quot.exists_rep b with ⟨u, rfl⟩
        cases u
        exact ⟨Quot.mk (OrbitRel unitGroup Y) (), rfl⟩
    have hno_in : ¬ InertiaIso S := by
      intro hin
      rcases (hin ()).2 ⟨true, rfl⟩ with ⟨f, hf⟩
      have hval : false = true := congrArg Subtype.val hf
      exact Bool.noConfusion hval
    have hp1 := part1_main boolGroup X S
    exact ⟨boolGroup, X, S, horb, hno_in,
      fun h => hno_in (hp1.1.mp h).2,
      fun h => hno_in (hp1.2.1.mp h).2⟩
  · -- Counterexample 2: G = Z/2 acting freely on Bool, N = 1, Y = Bool
    let X : GroupAction boolGroup := {
      carrier := Bool
      act := xor
      one_act x := by cases x <;> rfl
      mul_act g h x := by cases g <;> cases h <;> cases x <;> rfl
    }
    let Y : GroupAction unitGroup := {
      carrier := Bool
      act _ x := x
      one_act _ := rfl
      mul_act _ _ _ := rfl
    }
    let S : SubAction boolGroup X := {
      N := unitGroup
      Y := Y
      incG _ := false
      incG_inj := fun u1 u2 _ => by cases u1; cases u2; rfl
      incG_one := rfl
      incG_mul _ _ := rfl
      incX x := x
      incX_inj _ _ h := h
      equivar _ x := by cases x <;> rfl
    }
    have hin : InertiaIso S := by
      intro y
      refine ⟨?_, ?_⟩
      · intro f1 f2 _
        apply Subtype.ext
        cases f1.val; cases f2.val; rfl
      · rintro ⟨g, hg⟩
        have hgf : g = false := by
          cases g <;> cases y <;> first | rfl | exact Bool.noConfusion hg
        refine ⟨⟨(), rfl⟩, ?_⟩
        apply Subtype.ext
        exact hgf.symm
    have hno_orb : ¬ IsBijective (orbitMap S) := by
      intro horb
      have heq : orbitMap S (Quot.mk (OrbitRel unitGroup Y) false) =
          orbitMap S (Quot.mk (OrbitRel unitGroup Y) true) :=
        Quot.sound ⟨true, rfl⟩
      have hrel : OrbitRel unitGroup Y false true :=
        orbit_mk_eq_iff.mp (horb.1 _ _ heq)
      rcases hrel with ⟨_, hu⟩
      exact Bool.noConfusion hu
    have hp1 := part1_main boolGroup X S
    exact ⟨boolGroup, X, S, hin, hno_orb,
      fun h => hno_orb (hp1.1.mp h).1,
      fun h => hno_orb (hp1.2.1.mp h).1⟩

end OMA.P_mo_120550

theorem OMA.solution : type_of% @OMA.S_mo_120550.main := by
  exact ⟨OMA.P_mo_120550.part1_main, OMA.P_mo_120550.part2_naturality,
    OMA.P_mo_120550.part3_gl2_example, OMA.P_mo_120550.part4_sharpness.1,
    OMA.P_mo_120550.part4_sharpness.2⟩
