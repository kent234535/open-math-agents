import OMAStatements.S_mo_163629

/-!
# Proof of `mo-163629` (*DGBV algebra of symplectic manifold*)

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_163629.main` in pure `Mathlib.Init`.
-/

open OMA.S_mo_163629

/-! ### Part 0: Abelian Group & Commutative Ring Helpers -/

private theorem ab_add_zero {V : Type} (G : AbGroupData V) (a : V) :
    G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add {V : Type} (G : AbGroupData V) (a : V) :
    G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_add_left_cancel {V : Type} (G : AbGroupData V) {a b c : V}
    (h : G.add c a = G.add c b) : a = b := by
  have h1 : G.add (G.neg c) (G.add c a) = G.add (G.neg c) (G.add c b) :=
    congrArg (G.add (G.neg c)) h
  rw [← G.add_assoc, ← G.add_assoc, ab_neg_add, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_eq_neg_of_add_eq_zero {V : Type} (G : AbGroupData V) {a b : V}
    (h : G.add a b = G.zero) : a = G.neg b := by
  apply ab_add_left_cancel G (c := b)
  rw [G.add_comm b a, h, G.add_neg]

private theorem ab_neg_zero {V : Type} (G : AbGroupData V) :
    G.neg G.zero = G.zero :=
  (ab_eq_neg_of_add_eq_zero G (G.zero_add G.zero)).symm

private theorem ab_neg_neg {V : Type} (G : AbGroupData V) (a : V) :
    G.neg (G.neg a) = a :=
  (ab_eq_neg_of_add_eq_zero G (G.add_neg a)).symm

private theorem ab_neg_add_distrib {V : Type} (G : AbGroupData V) (a b : V) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  apply ab_eq_neg_of_add_eq_zero G
  rw [G.add_assoc, ← G.add_assoc (G.neg b) a b, G.add_comm (G.neg b) a,
      G.add_assoc a (G.neg b) b, ab_neg_add, ab_add_zero, ab_neg_add]

private theorem ab_rearr6 {V : Type} (G : AbGroupData V) (a1 a2 b1 b2 c1 c2 : V) :
    G.add (G.add (G.add a1 a2) (G.add b1 b2)) (G.add c1 c2) =
      G.add (G.add (G.add a1 b1) c1) (G.add (G.add a2 b2) c2) := by
  have h1 : G.add (G.add a1 a2) (G.add b1 b2) = G.add (G.add a1 b1) (G.add a2 b2) := by
    rw [G.add_assoc, ← G.add_assoc a2 b1 b2, G.add_comm a2 b1, G.add_assoc b1 a2 b2, ← G.add_assoc]
  rw [h1, G.add_assoc, ← G.add_assoc (G.add a2 b2) c1 c2, G.add_comm (G.add a2 b2) c1,
      G.add_assoc c1 (G.add a2 b2) c2, ← G.add_assoc]

private theorem ab_add_sub_self {V : Type} (G : AbGroupData V) (a b : V) :
    abSub G (G.add a b) a = b := by
  unfold abSub
  rw [G.add_comm a b, G.add_assoc, G.add_neg, ab_add_zero]

private theorem ab_sub_self_sub {V : Type} (G : AbGroupData V) (a b : V) :
    abSub G a (abSub G a b) = b := by
  unfold abSub
  rw [ab_neg_add_distrib, ab_neg_neg, ← G.add_assoc, G.add_neg, G.zero_add]

private theorem cr_add_zero {R : Type} (CR : CommRingData R) (a : R) :
    CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

private theorem cr_mul_one {R : Type} (CR : CommRingData R) (a : R) :
    CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

private theorem cr_right_distrib {R : Type} (CR : CommRingData R) (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

private theorem cr_neg_add {R : Type} (CR : CommRingData R) (a : R) :
    CR.add (CR.neg a) a = CR.zero := by
  rw [CR.add_comm, CR.add_neg]

private theorem cr_add_left_cancel {R : Type} (CR : CommRingData R) {a b c : R}
    (h : CR.add c a = CR.add c b) : a = b := by
  have h1 : CR.add (CR.neg c) (CR.add c a) = CR.add (CR.neg c) (CR.add c b) :=
    congrArg (CR.add (CR.neg c)) h
  rw [← CR.add_assoc, ← CR.add_assoc, cr_neg_add, CR.zero_add, CR.zero_add] at h1
  exact h1

private theorem cr_eq_neg_of_add_eq_zero {R : Type} (CR : CommRingData R) {a b : R}
    (h : CR.add a b = CR.zero) : a = CR.neg b := by
  apply cr_add_left_cancel CR (c := b)
  rw [CR.add_comm b a, h, CR.add_neg]

private theorem cr_mul_zero {R : Type} (CR : CommRingData R) (a : R) :
    CR.mul a CR.zero = CR.zero := by
  apply cr_add_left_cancel CR (c := CR.mul a CR.zero)
  rw [← CR.left_distrib, CR.zero_add, cr_add_zero]

private theorem cr_zero_mul {R : Type} (CR : CommRingData R) (a : R) :
    CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, cr_mul_zero]

private theorem cr_neg_zero {R : Type} (CR : CommRingData R) :
    CR.neg CR.zero = CR.zero :=
  (cr_eq_neg_of_add_eq_zero CR (CR.zero_add CR.zero)).symm

private theorem cr_neg_neg {R : Type} (CR : CommRingData R) (a : R) :
    CR.neg (CR.neg a) = a :=
  (cr_eq_neg_of_add_eq_zero CR (CR.add_neg a)).symm

private theorem cr_neg_add_distrib {R : Type} (CR : CommRingData R) (a b : R) :
    CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  symm
  apply cr_eq_neg_of_add_eq_zero CR
  rw [CR.add_assoc, ← CR.add_assoc (CR.neg b) a b, CR.add_comm (CR.neg b) a,
      CR.add_assoc a (CR.neg b) b, cr_neg_add, cr_add_zero, cr_neg_add]

private theorem cr_mul_neg {R : Type} (CR : CommRingData R) (a b : R) :
    CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  apply cr_eq_neg_of_add_eq_zero CR
  rw [← CR.left_distrib, cr_neg_add, cr_mul_zero]

private theorem cr_neg_mul {R : Type} (CR : CommRingData R) (a b : R) :
    CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, cr_mul_neg, CR.mul_comm]

private theorem cr_sub_zero {R : Type} (CR : CommRingData R) (a : R) :
    crSub CR a CR.zero = a := by
  unfold crSub
  rw [cr_neg_zero, cr_add_zero]

private theorem cr_zero_sub {R : Type} (CR : CommRingData R) (a : R) :
    crSub CR CR.zero a = CR.neg a := by
  unfold crSub
  rw [CR.zero_add]

private theorem cr_neg_sub {R : Type} (CR : CommRingData R) (a b : R) :
    CR.neg (crSub CR a b) = crSub CR b a := by
  unfold crSub
  rw [cr_neg_add_distrib, cr_neg_neg, CR.add_comm]

private theorem cr_mul_sub {R : Type} (CR : CommRingData R) (a b c : R) :
    CR.mul a (crSub CR b c) = crSub CR (CR.mul a b) (CR.mul a c) := by
  unfold crSub
  rw [CR.left_distrib, cr_mul_neg]

private theorem cr_add_sub_cancel_right {R : Type} (CR : CommRingData R) (a b c : R) :
    crSub CR (CR.add a c) (CR.add b c) = crSub CR a b := by
  unfold crSub
  rw [cr_neg_add_distrib, CR.add_assoc, ← CR.add_assoc c (CR.neg b) (CR.neg c),
      CR.add_comm c (CR.neg b), CR.add_assoc (CR.neg b) c (CR.neg c), CR.add_neg, cr_add_zero]

private theorem cr_add4_rearr {R : Type} (CR : CommRingData R) (a b c d : R) :
    CR.add (CR.add a b) (CR.add c d) = CR.add (CR.add a c) (CR.add b d) := by
  rw [CR.add_assoc, ← CR.add_assoc b c d, CR.add_comm b c, CR.add_assoc c b d, ← CR.add_assoc]

private theorem cr_rearr8 {R : Type} (CR : CommRingData R)
    (p1 p2 p3 p4 q1 q2 q3 q4 : R) :
    CR.add
      (CR.add (CR.add p1 q1) (CR.add p4 q4))
      (CR.add (CR.add p2 q2) (CR.add p3 q3)) =
    CR.add
      (CR.add (CR.add p1 p2) (CR.add p3 p4))
      (CR.add (CR.add q1 q2) (CR.add q3 q4)) := by
  rw [cr_add4_rearr CR (CR.add p1 q1) (CR.add p4 q4) (CR.add p2 q2) (CR.add p3 q3),
      cr_add4_rearr CR p1 q1 p2 q2,
      cr_add4_rearr CR p4 q4 p3 q3,
      CR.add_comm p4 p3, CR.add_comm q4 q3,
      cr_add4_rearr CR (CR.add p1 p2) (CR.add q1 q2) (CR.add p3 p4) (CR.add q3 q4)]

private theorem cr_cancel4 {R : Type} (CR : CommRingData R) (x1 x2 x3 x4 : R) :
    CR.add
      (CR.add (CR.add x1 (CR.neg x2)) (CR.add x3 (CR.neg x4)))
      (CR.add (CR.add x4 (CR.neg x1)) (CR.add x2 (CR.neg x3))) = CR.zero := by
  rw [cr_add4_rearr CR (CR.add x1 (CR.neg x2)) (CR.add x3 (CR.neg x4))
        (CR.add x4 (CR.neg x1)) (CR.add x2 (CR.neg x3))]
  have hp1 : CR.add (CR.add x1 (CR.neg x2)) (CR.add x4 (CR.neg x1)) =
      CR.add (CR.neg x2) x4 := by
    rw [CR.add_comm x1 (CR.neg x2), CR.add_assoc, ← CR.add_assoc x1 x4 (CR.neg x1),
        CR.add_comm x1 x4, CR.add_assoc x4 x1 (CR.neg x1), CR.add_neg, cr_add_zero]
  have hp2 : CR.add (CR.add x3 (CR.neg x4)) (CR.add x2 (CR.neg x3)) =
      CR.add (CR.neg x4) x2 := by
    rw [CR.add_comm x3 (CR.neg x4), CR.add_assoc, ← CR.add_assoc x3 x2 (CR.neg x3),
        CR.add_comm x3 x2, CR.add_assoc x2 x3 (CR.neg x3), CR.add_neg, cr_add_zero]
  rw [hp1, hp2, CR.add_assoc, ← CR.add_assoc x4 (CR.neg x4) x2, CR.add_neg, CR.zero_add, cr_neg_add]

private theorem cr_rearr_jac {R : Type} (CR : CommRingData R) (a1 a2 b1 b2 c1 c2 : R) :
    CR.add (CR.add (CR.add b2 c1) (CR.add c2 a1)) (CR.add a2 b1) =
      CR.add (CR.add (CR.add a1 a2) (CR.add b1 b2)) (CR.add c1 c2) := by
  rw [cr_add4_rearr CR b2 c1 c2 a1, CR.add_comm b2 c2, CR.add_comm c1 a1,
      CR.add_assoc, cr_add4_rearr CR a1 c1 a2 b1,
      CR.add_comm (CR.add c2 b2), CR.add_assoc,
      CR.add_comm (CR.add c1 b1) (CR.add c2 b2),
      cr_add4_rearr CR c2 b2 c1 b1,
      CR.add_comm c2 c1, CR.add_comm b2 b1,
      CR.add_comm (CR.add c1 c2) (CR.add b1 b2), ← CR.add_assoc]

/-! ### Part 1: Abstract dGBV Algebra & Koszul-Brylinski BV Bracket -/

private theorem dgbv_d_zero {Ω : Type} (A : DGBVData Ω) :
    A.d A.grp.zero = A.grp.zero := by
  apply ab_add_left_cancel A.grp (c := A.d A.grp.zero)
  rw [← A.d_add, A.grp.zero_add, ab_add_zero]

private theorem dgbv_d_neg {Ω : Type} (A : DGBVData Ω) (x : Ω) :
    A.d (A.grp.neg x) = A.grp.neg (A.d x) := by
  apply ab_eq_neg_of_add_eq_zero A.grp
  rw [← A.d_add, ab_neg_add, dgbv_d_zero]

private theorem dgbv_dStar_zero {Ω : Type} (A : DGBVData Ω) :
    A.dStar A.grp.zero = A.grp.zero := by
  apply ab_add_left_cancel A.grp (c := A.dStar A.grp.zero)
  rw [← A.dStar_add, A.grp.zero_add, ab_add_zero]

private theorem dgbv_tau_zero {Ω : Type} (A : DGBVData Ω) :
    A.tau A.grp.zero = A.grp.zero := by
  apply ab_add_left_cancel A.grp (c := A.tau A.grp.zero)
  rw [← A.tau_add, A.grp.zero_add, ab_add_zero]

private theorem dgbv_wedge_neg_left {Ω : Type} (A : DGBVData Ω) (x y : Ω) :
    A.wedge (A.grp.neg x) y = A.grp.neg (A.wedge x y) := by
  apply ab_eq_neg_of_add_eq_zero A.grp
  rw [← A.wedge_add_left, ab_neg_add, A.wedge_zero_left]

private theorem dgbv_wedge_neg_right {Ω : Type} (A : DGBVData Ω) (x y : Ω) :
    A.wedge x (A.grp.neg y) = A.grp.neg (A.wedge x y) := by
  apply ab_eq_neg_of_add_eq_zero A.grp
  rw [← A.wedge_add_right, ab_neg_add, A.wedge_zero_right]

private theorem dgbv_d_dStar {Ω : Type} (A : DGBVData Ω) (x : Ω) :
    A.d (A.dStar x) = A.grp.neg (A.dStar (A.d x)) :=
  ab_eq_neg_of_add_eq_zero A.grp (A.anticomm x)

private theorem dgbv_d_tau {Ω : Type} (A : DGBVData Ω) (x : Ω) :
    A.d (A.tau x) = A.grp.neg (A.tau (A.d x)) := by
  have h := congrArg A.grp.neg (A.tau_d x)
  rw [ab_neg_neg] at h
  exact h.symm

private theorem dgbv_bvBracket_zero_left {Ω : Type} (A : DGBVData Ω) (y : Ω) :
    bvBracket A A.grp.zero y = A.grp.zero := by
  unfold bvBracket abSub
  rw [A.wedge_zero_left, dgbv_dStar_zero, A.wedge_zero_left, dgbv_tau_zero,
      A.wedge_zero_left, ab_neg_zero, A.grp.zero_add, A.grp.zero_add]

private theorem dgbv_bvBracket_zero_right {Ω : Type} (A : DGBVData Ω) (x : Ω) :
    bvBracket A x A.grp.zero = A.grp.zero := by
  unfold bvBracket abSub
  rw [A.wedge_zero_right, dgbv_dStar_zero, A.wedge_zero_right, A.wedge_zero_right,
      ab_neg_zero, A.grp.zero_add, A.grp.zero_add]

private theorem part1_leibniz {Ω : Type} (A : DGBVData Ω) (x y : Ω) :
    A.d (bvBracket A x y) =
      A.grp.neg (A.grp.add (bvBracket A (A.d x) y) (bvBracket A (A.tau x) (A.d y))) := by
  unfold bvBracket abSub
  simp only [A.d_add, dgbv_d_neg, dgbv_d_dStar, A.d_wedge, A.dStar_add,
             A.tau_dStar, dgbv_d_tau, A.tau_inv, dgbv_wedge_neg_left,
             dgbv_wedge_neg_right, ab_neg_add_distrib, ab_neg_neg]
  exact ab_rearr6 A.grp
    (A.grp.neg (A.dStar (A.wedge (A.d x) y)))
    (A.grp.neg (A.dStar (A.wedge (A.tau x) (A.d y))))
    (A.wedge (A.dStar (A.d x)) y)
    (A.wedge (A.dStar (A.tau x)) (A.d y))
    (A.wedge (A.tau (A.d x)) (A.dStar y))
    (A.wedge x (A.dStar (A.d y)))

private theorem part1_proof : Part1DGBVBracketAndVanishing := by
  intro Ω A
  refine ⟨part1_leibniz A, ?_, ?_, ?_⟩
  · -- (b) Preservation of d-cocycles
    intro x y hdx hdy
    rw [part1_leibniz A x y, hdx, hdy, dgbv_bvBracket_zero_left, dgbv_bvBracket_zero_right,
        A.grp.zero_add, ab_neg_zero]
  · -- (c) Well-definedness on d-cohomology
    intro c y hdy
    have h := part1_leibniz A c y
    rw [hdy, dgbv_bvBracket_zero_right, ab_add_zero] at h
    rw [dgbv_d_neg, h, ab_neg_neg]
  · -- (d) Vanishing under d d⋆-lemma
    intro hdd x y hdx hdy
    have hdxy : A.d (A.wedge x y) = A.grp.zero := by
      rw [A.d_wedge, hdx, hdy, A.wedge_zero_left, A.wedge_zero_right, A.grp.zero_add]
    have h1 : A.d (A.dStar (A.wedge x y)) = A.grp.zero := by
      rw [dgbv_d_dStar, hdxy, dgbv_dStar_zero, ab_neg_zero]
    have h2 : A.d (A.dStar x) = A.grp.zero := by
      rw [dgbv_d_dStar, hdx, dgbv_dStar_zero, ab_neg_zero]
    have h3 : A.d (A.dStar y) = A.grp.zero := by
      rw [dgbv_d_dStar, hdy, dgbv_dStar_zero, ab_neg_zero]
    rcases hdd (A.dStar (A.wedge x y)) h1 ⟨A.wedge x y, rfl⟩ with ⟨u1, hu1⟩
    rcases hdd (A.dStar x) h2 ⟨x, rfl⟩ with ⟨u2, hu2⟩
    rcases hdd (A.dStar y) h3 ⟨y, rfl⟩ with ⟨u3, hu3⟩
    refine ⟨abSub A.grp (abSub A.grp (A.dStar u1) (A.wedge (A.dStar u2) y))
              (A.wedge x (A.dStar u3)), ?_⟩
    unfold bvBracket abSub
    rw [A.d_add, A.d_add, dgbv_d_neg, dgbv_d_neg, ← hu1,
        A.d_wedge, ← hu2, hdy, A.wedge_zero_right, ab_add_zero,
        A.d_wedge, hdx, A.wedge_zero_left, A.grp.zero_add, ← hu3]

/-! ### Part 2: `d d⋆`-Lemma, Symplectic Harmonicity & Tseng-Yau Cohomologies -/

private theorem bc_d_zero {V : Type} (B : BicomplexData V) :
    B.d B.grp.zero = B.grp.zero := by
  apply ab_add_left_cancel B.grp (c := B.d B.grp.zero)
  rw [← B.d_add, B.grp.zero_add, ab_add_zero]

private theorem bc_d_neg {V : Type} (B : BicomplexData V) (x : V) :
    B.d (B.grp.neg x) = B.grp.neg (B.d x) := by
  apply ab_eq_neg_of_add_eq_zero B.grp
  rw [← B.d_add, ab_neg_add, bc_d_zero]

private theorem bc_dStar_zero {V : Type} (B : BicomplexData V) :
    B.dStar B.grp.zero = B.grp.zero := by
  apply ab_add_left_cancel B.grp (c := B.dStar B.grp.zero)
  rw [← B.dStar_add, B.grp.zero_add, ab_add_zero]

private theorem bc_d_dStar {V : Type} (B : BicomplexData V) (x : V) :
    B.d (B.dStar x) = B.grp.neg (B.dStar (B.d x)) :=
  ab_eq_neg_of_add_eq_zero B.grp (B.anticomm x)

private theorem bc_dStar_d {V : Type} (B : BicomplexData V) (x : V) :
    B.dStar (B.d x) = B.grp.neg (B.d (B.dStar x)) := by
  apply ab_eq_neg_of_add_eq_zero B.grp
  rw [B.grp.add_comm]
  exact B.anticomm x

private theorem part2_proof : Part2DDStarLemmaAndTsengYau := by
  intro V B ⟨hImD, hImDS⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Symplectic-harmonic representatives exist
    intro x hdx
    have hddsx : B.d (B.dStar x) = B.grp.zero := by
      rw [bc_d_dStar, hdx, bc_dStar_zero, ab_neg_zero]
    rcases hImDS (B.dStar x) hddsx ⟨x, rfl⟩ with ⟨z, hz⟩
    refine ⟨B.grp.add x (B.d z), ⟨?_, ?_⟩, ⟨z, ?_⟩⟩
    · rw [B.d_add, hdx, B.d_sq, B.grp.zero_add]
    · rw [B.dStar_add, hz, bc_dStar_d, B.grp.add_neg]
    · exact ab_add_sub_self B.grp x (B.d z)
  · -- (b) Harmonic & d-exact ↔ d d⋆-exact
    intro h ⟨_, hdsh⟩
    constructor
    · intro hdex
      exact hImD h hdsh hdex
    · rintro ⟨z, hz⟩
      exact ⟨B.dStar z, hz⟩
  · -- (c) Injectivity of H_d → H_{d d⋆}
    intro x hdx ⟨u, v, huv⟩
    have hdsv : B.d (B.dStar v) = B.grp.zero := by
      have h1 : B.d x = B.grp.add (B.d (B.d u)) (B.d (B.dStar v)) := by
        rw [huv, B.d_add]
      rw [hdx, B.d_sq, B.grp.zero_add] at h1
      exact h1.symm
    rcases hImDS (B.dStar v) hdsv ⟨v, rfl⟩ with ⟨z, hz⟩
    refine ⟨B.grp.add u (B.dStar z), ?_⟩
    rw [B.d_add, ← hz, ← huv]
  · -- (d) Surjectivity of H_d → H_{d d⋆}
    intro w hddsw
    have hdsdw : B.dStar (B.d w) = B.grp.zero := by
      rw [bc_dStar_d, hddsw, ab_neg_zero]
    rcases hImD (B.d w) hdsdw ⟨w, rfl⟩ with ⟨z, hz⟩
    refine ⟨abSub B.grp w (B.dStar z), ?_, ⟨z, ?_⟩⟩
    · unfold abSub
      rw [B.d_add, bc_d_neg, ← hz, B.grp.add_neg]
    · exact ab_sub_self_sub B.grp w (B.dStar z)

/-! ### Part 3: Concrete Kodaira-Thurston 4-Manifold `Λ*(ℤ⁴)` & Sensitivity to `ω` -/

private theorem part3_proof : Part3KodairaThurstonAndSensitivity := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩⟩
  · -- (b) Exact sl₂ Lefschetz relation [L_{ω₁}, Λ_{ω₁}](α) = (k - 2) α
    intro α
    cases α
    simp only [Form4.sub, Form4.wedge, Form4.weightH, omega1, lambda1]
    congr 1 <;> omega
  · -- (c) Exact dGBV bicomplex identities on all of Λ*(ℤ⁴)
    intro α
    cases α
    refine ⟨?_, ?_, ?_⟩
    · simp only [dKT, Form4.zero]
      rfl
    · simp only [dStar1, Form4.sub, dKT, lambda1, Form4.zero,
                 Int.sub_zero, Int.zero_sub, Int.neg_zero, Int.neg_neg]
      rfl
    · simp only [Form4.add, dStar1, Form4.sub, dKT, lambda1, Form4.zero,
                 Int.sub_zero, Int.zero_sub, Int.add_zero, Int.neg_zero, Int.neg_neg]
  · -- (d) Explicit failure of the d d⋆-lemma on KT⁴ witnessed by e¹²
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro h
      cases h
    · intro α hdeg
      rcases hdeg with ⟨_, _, _, _, _, _, _, he134, _, _⟩
      cases α
      simp only [dKT, dStar1, Form4.sub, lambda1, Form4.zero,
                 Int.sub_zero, Int.zero_sub, Int.neg_zero, Int.neg_neg] at *

/-! ### Part 4: Exact Recovery of the Poisson Bivector & Symplectic Form -/

private theorem dr_Dq_neg {R : Type} (DR : DarbouxDiffRing R) (a : R) :
    DR.Dq (DR.ring.neg a) = DR.ring.neg (DR.Dq a) := by
  have h0 : DR.Dq DR.ring.zero = DR.ring.zero := by
    apply cr_add_left_cancel DR.ring (c := DR.Dq DR.ring.zero)
    rw [← DR.Dq_add, DR.ring.zero_add, cr_add_zero]
  apply cr_eq_neg_of_add_eq_zero DR.ring
  rw [← DR.Dq_add, cr_neg_add, h0]

private theorem dr_Dp_neg {R : Type} (DR : DarbouxDiffRing R) (a : R) :
    DR.Dp (DR.ring.neg a) = DR.ring.neg (DR.Dp a) := by
  have h0 : DR.Dp DR.ring.zero = DR.ring.zero := by
    apply cr_add_left_cancel DR.ring (c := DR.Dp DR.ring.zero)
    rw [← DR.Dp_add, DR.ring.zero_add, cr_add_zero]
  apply cr_eq_neg_of_add_eq_zero DR.ring
  rw [← DR.Dp_add, cr_neg_add, h0]

private theorem dr_Dq_sub {R : Type} (DR : DarbouxDiffRing R) (a b : R) :
    DR.Dq (crSub DR.ring a b) = crSub DR.ring (DR.Dq a) (DR.Dq b) := by
  unfold crSub
  rw [DR.Dq_add, dr_Dq_neg]

private theorem dr_Dp_sub {R : Type} (DR : DarbouxDiffRing R) (a b : R) :
    DR.Dp (crSub DR.ring a b) = crSub DR.ring (DR.Dp a) (DR.Dp b) := by
  unfold crSub
  rw [DR.Dp_add, dr_Dp_neg]

/-- Pure 2D Jacobian bracket `J(f, g) = D_q f · D_p g - D_p f · D_q g`. -/
private def jac2 {R : Type} (DR : DarbouxDiffRing R) (f g : R) : R :=
  crSub DR.ring (DR.ring.mul (DR.Dq f) (DR.Dp g)) (DR.ring.mul (DR.Dp f) (DR.Dq g))

/-- Second-derivative-of-`a` contribution from `J(b, J(c, a))`. -/
private def jacS1 {R : Type} (DR : DarbouxDiffRing R) (a b c : R) : R :=
  DR.ring.add
    (crSub DR.ring
      (DR.ring.mul (DR.Dq b) (DR.ring.mul (DR.Dq c) (DR.Dp (DR.Dp a))))
      (DR.ring.mul (DR.Dq b) (DR.ring.mul (DR.Dp c) (DR.Dp (DR.Dq a)))))
    (crSub DR.ring
      (DR.ring.mul (DR.Dp b) (DR.ring.mul (DR.Dp c) (DR.Dq (DR.Dq a))))
      (DR.ring.mul (DR.Dp b) (DR.ring.mul (DR.Dq c) (DR.Dq (DR.Dp a)))))

/-- Second-derivative-of-`a` contribution from `J(c, J(a, b))`. -/
private def jacS2 {R : Type} (DR : DarbouxDiffRing R) (a b c : R) : R :=
  DR.ring.add
    (crSub DR.ring
      (DR.ring.mul (DR.Dq c) (DR.ring.mul (DR.Dp (DR.Dq a)) (DR.Dp b)))
      (DR.ring.mul (DR.Dq c) (DR.ring.mul (DR.Dp (DR.Dp a)) (DR.Dq b))))
    (crSub DR.ring
      (DR.ring.mul (DR.Dp c) (DR.ring.mul (DR.Dq (DR.Dp a)) (DR.Dq b)))
      (DR.ring.mul (DR.Dp c) (DR.ring.mul (DR.Dq (DR.Dq a)) (DR.Dp b))))

private theorem jac2_nested {R : Type} (DR : DarbouxDiffRing R) (a b c : R) :
    jac2 DR a (jac2 DR b c) = DR.ring.add (jacS2 DR b c a) (jacS1 DR c a b) := by
  unfold jac2 jacS2 jacS1
  rw [dr_Dp_sub, dr_Dq_sub, DR.Dp_mul, DR.Dp_mul, DR.Dq_mul, DR.Dq_mul]
  unfold crSub
  simp only [cr_neg_add_distrib, DR.ring.left_distrib, cr_mul_neg, cr_neg_neg]
  rw [cr_add4_rearr]
  exact cr_rearr8 DR.ring
    (DR.ring.mul (DR.Dq a) (DR.ring.mul (DR.Dp (DR.Dq b)) (DR.Dp c)))
    (DR.ring.neg (DR.ring.mul (DR.Dq a) (DR.ring.mul (DR.Dp (DR.Dp b)) (DR.Dq c))))
    (DR.ring.mul (DR.Dp a) (DR.ring.mul (DR.Dq (DR.Dp b)) (DR.Dq c)))
    (DR.ring.neg (DR.ring.mul (DR.Dp a) (DR.ring.mul (DR.Dq (DR.Dq b)) (DR.Dp c))))
    (DR.ring.mul (DR.Dq a) (DR.ring.mul (DR.Dq b) (DR.Dp (DR.Dp c))))
    (DR.ring.neg (DR.ring.mul (DR.Dq a) (DR.ring.mul (DR.Dp b) (DR.Dp (DR.Dq c)))))
    (DR.ring.mul (DR.Dp a) (DR.ring.mul (DR.Dp b) (DR.Dq (DR.Dq c))))
    (DR.ring.neg (DR.ring.mul (DR.Dp a) (DR.ring.mul (DR.Dq b) (DR.Dq (DR.Dp c)))))

private theorem jacS1_add_jacS2 {R : Type} (DR : DarbouxDiffRing R) (a b c : R) :
    DR.ring.add (jacS1 DR a b c) (jacS2 DR a b c) = DR.ring.zero := by
  unfold jacS1 jacS2 crSub
  have ht1 : DR.ring.mul (DR.Dq b) (DR.ring.mul (DR.Dq c) (DR.Dp (DR.Dp a))) =
      DR.ring.mul (DR.Dq c) (DR.ring.mul (DR.Dp (DR.Dp a)) (DR.Dq b)) := by
    rw [← DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dq b) (DR.Dq c),
        DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dq b) (DR.Dp (DR.Dp a))]
  have ht2 : DR.ring.mul (DR.Dq b) (DR.ring.mul (DR.Dp c) (DR.Dp (DR.Dq a))) =
      DR.ring.mul (DR.Dp c) (DR.ring.mul (DR.Dq (DR.Dp a)) (DR.Dq b)) := by
    rw [DR.comm_deriv a, ← DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dq b) (DR.Dp c),
        DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dq b) (DR.Dp (DR.Dq a))]
  have ht3 : DR.ring.mul (DR.Dp b) (DR.ring.mul (DR.Dp c) (DR.Dq (DR.Dq a))) =
      DR.ring.mul (DR.Dp c) (DR.ring.mul (DR.Dq (DR.Dq a)) (DR.Dp b)) := by
    rw [← DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dp b) (DR.Dp c),
        DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dp b) (DR.Dq (DR.Dq a))]
  have ht4 : DR.ring.mul (DR.Dp b) (DR.ring.mul (DR.Dq c) (DR.Dq (DR.Dp a))) =
      DR.ring.mul (DR.Dq c) (DR.ring.mul (DR.Dp (DR.Dq a)) (DR.Dp b)) := by
    rw [DR.comm_deriv a, ← DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dp b) (DR.Dq c),
        DR.ring.mul_assoc, DR.ring.mul_comm (DR.Dp b) (DR.Dp (DR.Dq a))]
  rw [ht1, ht2, ht3, ht4]
  exact cr_cancel4 DR.ring
    (DR.ring.mul (DR.Dq c) (DR.ring.mul (DR.Dp (DR.Dp a)) (DR.Dq b)))
    (DR.ring.mul (DR.Dp c) (DR.ring.mul (DR.Dq (DR.Dp a)) (DR.Dq b)))
    (DR.ring.mul (DR.Dp c) (DR.ring.mul (DR.Dq (DR.Dq a)) (DR.Dp b)))
    (DR.ring.mul (DR.Dq c) (DR.ring.mul (DR.Dp (DR.Dq a)) (DR.Dp b)))

private theorem part4_poisson_formula {R : Type} (DR : DarbouxDiffRing R) (c f g : R) :
    poissonFromDGBV DR c f g = DR.ring.mul c (jac2 DR f g) := by
  unfold poissonFromDGBV darbouxDStar DarbouxForm.sub darbouxD darbouxLambda
    DarbouxForm.smul DarbouxForm.ofFn jac2
  dsimp only
  rw [cr_zero_sub, cr_neg_neg, DR.Dq_mul, DR.Dp_mul, DR.comm_deriv g,
      cr_add_sub_cancel_right]

private theorem part4_proof : Part4PoissonRecovery := by
  intro R DR c
  have hform := part4_poisson_formula DR c
  refine ⟨hform, ?_, ?_, ?_, ?_, ?_⟩
  · -- (b) Skew-symmetry
    intro f g
    rw [hform f g, hform g f]
    unfold jac2
    rw [← cr_mul_neg, cr_neg_sub, DR.ring.mul_comm (DR.Dp g) (DR.Dq f),
        DR.ring.mul_comm (DR.Dq g) (DR.Dp f)]
  · -- (c) Leibniz derivation rule
    intro f g h
    rw [hform f (DR.ring.mul g h), hform f g, hform f h]
    unfold jac2
    rw [DR.Dp_mul, DR.Dq_mul, DR.ring.left_distrib, DR.ring.left_distrib]
    unfold crSub
    rw [cr_neg_add_distrib, cr_add4_rearr, DR.ring.left_distrib]
    have hL : DR.ring.mul (DR.ring.mul c
        (DR.ring.add (DR.ring.mul (DR.Dq f) (DR.Dp g))
          (DR.ring.neg (DR.ring.mul (DR.Dp f) (DR.Dq g))))) h =
      DR.ring.mul c (DR.ring.add
        (DR.ring.mul (DR.Dq f) (DR.ring.mul (DR.Dp g) h))
        (DR.ring.neg (DR.ring.mul (DR.Dp f) (DR.ring.mul (DR.Dq g) h)))) := by
      rw [DR.ring.mul_assoc, cr_right_distrib, cr_neg_mul, DR.ring.mul_assoc, DR.ring.mul_assoc]
    have hR : DR.ring.mul g (DR.ring.mul c
        (DR.ring.add (DR.ring.mul (DR.Dq f) (DR.Dp h))
          (DR.ring.neg (DR.ring.mul (DR.Dp f) (DR.Dq h))))) =
      DR.ring.mul c (DR.ring.add
        (DR.ring.mul (DR.Dq f) (DR.ring.mul g (DR.Dp h)))
        (DR.ring.neg (DR.ring.mul (DR.Dp f) (DR.ring.mul g (DR.Dq h))))) := by
      rw [← DR.ring.mul_assoc, DR.ring.mul_comm g c, DR.ring.mul_assoc,
          DR.ring.left_distrib, cr_mul_neg,
          ← DR.ring.mul_assoc g (DR.Dq f) (DR.Dp h), DR.ring.mul_comm g (DR.Dq f),
          DR.ring.mul_assoc,
          ← DR.ring.mul_assoc g (DR.Dp f) (DR.Dq h), DR.ring.mul_comm g (DR.Dp f),
          DR.ring.mul_assoc]
    rw [hL, hR]
  · -- (d) Jacobi identity for constant symplectic parameter c
    intro hDqc hDpc f g h
    have hpull : ∀ a b : R,
        jac2 DR a (DR.ring.mul c b) = DR.ring.mul c (jac2 DR a b) := by
      intro a b
      unfold jac2
      rw [DR.Dp_mul, DR.Dq_mul, hDpc, hDqc, cr_zero_mul, DR.ring.zero_add, DR.ring.zero_add,
          ← DR.ring.mul_assoc (DR.Dq a) c (DR.Dp b), DR.ring.mul_comm (DR.Dq a) c,
          DR.ring.mul_assoc,
          ← DR.ring.mul_assoc (DR.Dp a) c (DR.Dq b), DR.ring.mul_comm (DR.Dp a) c,
          DR.ring.mul_assoc, ← cr_mul_sub]
    rw [hform f (poissonFromDGBV DR c g h), hform g h, hpull f (jac2 DR g h),
        hform g (poissonFromDGBV DR c h f), hform h f, hpull g (jac2 DR h f),
        hform h (poissonFromDGBV DR c f g), hform f g, hpull h (jac2 DR f g),
        ← DR.ring.left_distrib, ← DR.ring.left_distrib,
        ← DR.ring.left_distrib, ← DR.ring.left_distrib]
    have hjac : DR.ring.add
        (DR.ring.add (jac2 DR f (jac2 DR g h)) (jac2 DR g (jac2 DR h f)))
        (jac2 DR h (jac2 DR f g)) = DR.ring.zero := by
      rw [jac2_nested DR f g h, jac2_nested DR g h f, jac2_nested DR h f g,
          cr_rearr_jac DR.ring (jacS1 DR f g h) (jacS2 DR f g h)
            (jacS1 DR g h f) (jacS2 DR g h f) (jacS1 DR h f g) (jacS2 DR h f g),
          jacS1_add_jacS2 DR f g h, jacS1_add_jacS2 DR g h f, jacS1_add_jacS2 DR h f g,
          DR.ring.zero_add, DR.ring.zero_add]
    rw [hjac, cr_mul_zero, cr_mul_zero]
  · -- (e1) {q, p}_c = c
    rw [hform DR.q DR.p]
    unfold jac2
    rw [DR.Dq_q, DR.Dp_p, DR.Dp_q, DR.Dq_p, DR.ring.one_mul, cr_mul_zero,
        cr_sub_zero, cr_mul_one]
  · -- (e2) Unique recovery of c from d⋆_c
    intro c2 heq
    have h1 : poissonFromDGBV DR c DR.q DR.p = c := by
      rw [hform DR.q DR.p]
      unfold jac2
      rw [DR.Dq_q, DR.Dp_p, DR.Dp_q, DR.Dq_p, DR.ring.one_mul, cr_mul_zero,
          cr_sub_zero, cr_mul_one]
    have h2 : poissonFromDGBV DR c2 DR.q DR.p = c2 := by
      rw [part4_poisson_formula DR c2 DR.q DR.p]
      unfold jac2
      rw [DR.Dq_q, DR.Dp_p, DR.Dp_q, DR.Dq_p, DR.ring.one_mul, cr_mul_zero,
          cr_sub_zero, cr_mul_one]
    have h3 : poissonFromDGBV DR c DR.q DR.p = poissonFromDGBV DR c2 DR.q DR.p := by
      unfold poissonFromDGBV
      rw [heq (DarbouxForm.smul DR DR.q (darbouxD DR (DarbouxForm.ofFn DR DR.p)))]
    rw [← h1, h3, h2]

private theorem pointwise_proof : PointwiseTensorRecovery := by
  intro F A B V K D
  have form (L : TensorContraction D K) (f g : F) :
      minusDStarAt D L (D.mul f (D.df g)) =
        L.bivector (D.value (D.df f)) (D.value (D.df g)) := by
    unfold minusDStarAt
    rw [D.leibniz, D.d_sq, D.scale_zero, D.add_zero, L.wedge_eval]
  refine ⟨form, ?_⟩
  intro L M h u v
  obtain ⟨f, hf⟩ := D.exactAt u
  obtain ⟨g, hg⟩ := D.exactAt v
  have he := h (D.mul f (D.df g))
  rw [form L f g, form M f g, hf, hg] at he
  exact he

theorem OMA.solution : type_of% @OMA.S_mo_163629.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof, pointwise_proof⟩
