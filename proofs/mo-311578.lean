import OMAStatements.S_mo_311578

/-!
# Proof of mo-311578: Algebraic Intersection Form vs Topological Cup Product on Surfaces

Constructively proves all four parts of the statement with zero extra imports beyond
`OMAStatements.S_mo_311578` and zero `Classical.choice`:
1. Symmetry, transverse-curve exact-sequence formula, and biadditivity of Beauville's
   Euler-characteristic pairing `B_χ` under `IsQuadraticOn G chi`.
2. Global equality of any two biadditive pairings agreeing on a difference-generating
   very ample subset `V ⊆ G` (Serre's Fact 1.7 + Bertini reduction).
3. Exact `4 × 4` determinant factorization `complexBasisDet4 = detCRe^2 + detCIm^2` via
   Brahmagupta–Fibonacci identities, establishing strict positivity (`+1` sign) for every
   complex transverse intersection.
4. Explicit verification of `beauvillePair` on `P^2` and `P^1 × P^1`.
-/

namespace OMA.P_mo_311578

open OMA.S_mo_311578

-- ============================================================================
-- Section 1: Abelian Group Helpers and Beauville Pairing Properties
-- ============================================================================

private theorem ab_neg_add (G : AbGroup) (a : G.carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_add_right_cancel (G : AbGroup) {a b c : G.carrier}
    (h : G.add a c = G.add b c) : a = b := by
  have h1 := congrArg (fun u => G.add u (G.neg c)) h
  rw [G.add_assoc, G.add_assoc, G.add_neg, G.add_zero, G.add_zero] at h1
  exact h1

private theorem ab_neg_add_distrib (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_right_cancel G (c := G.add a b)
  rw [ab_neg_add G (G.add a b)]
  symm
  calc G.add (G.add (G.neg a) (G.neg b)) (G.add a b)
      = G.add (G.neg a) (G.add (G.neg b) (G.add a b)) := G.add_assoc _ _ _
    _ = G.add (G.neg a) (G.add (G.neg b) (G.add b a)) := by rw [G.add_comm a b]
    _ = G.add (G.neg a) (G.add (G.add (G.neg b) b) a) := by rw [← G.add_assoc (G.neg b) b a]
    _ = G.add (G.neg a) (G.add G.zero a) := by rw [ab_neg_add G b]
    _ = G.add (G.neg a) a := by rw [G.zero_add]
    _ = G.zero := ab_neg_add G a

private theorem beauvillePair_symm (G : AbGroup) (chi : G.carrier → Int) (x y : G.carrier) :
    beauvillePair G chi x y = beauvillePair G chi y x := by
  unfold beauvillePair
  rw [G.add_comm x y]
  omega

private theorem beauvillePair_biadditive (G : AbGroup) (chi : G.carrier → Int)
    (hQ : IsQuadraticOn G chi) : IsBiadditive G (beauvillePair G chi) := by
  have hleft : ∀ x1 x2 y,
      beauvillePair G chi (G.add x1 x2) y =
        beauvillePair G chi x1 y + beauvillePair G chi x2 y := by
    intro x1 x2 y
    unfold beauvillePair
    have hq := hQ (G.neg x1) (G.neg x2) (G.neg y)
    have h12 : G.neg (G.add x1 x2) = G.add (G.neg x1) (G.neg x2) := ab_neg_add_distrib G x1 x2
    have h1y : G.neg (G.add x1 y) = G.add (G.neg x1) (G.neg y) := ab_neg_add_distrib G x1 y
    have h2y : G.neg (G.add x2 y) = G.add (G.neg x2) (G.neg y) := ab_neg_add_distrib G x2 y
    have h12y : G.neg (G.add (G.add x1 x2) y) = G.add (G.add (G.neg x1) (G.neg x2)) (G.neg y) := by
      rw [ab_neg_add_distrib, ab_neg_add_distrib]
    rw [h12, h1y, h2y, h12y]
    omega
  refine ⟨hleft, ?_⟩
  intro x y1 y2
  rw [beauvillePair_symm G chi x (G.add y1 y2), hleft y1 y2 x,
      beauvillePair_symm G chi y1 x, beauvillePair_symm G chi y2 x]

private theorem part1_beauville (G : AbGroup) (chi : G.carrier → Int) :
    (∀ x y, beauvillePair G chi x y = beauvillePair G chi y x) ∧
    (∀ (x y : G.carrier) (chiD chiDD' chiInter : Int),
      chi G.zero - chi (G.neg x) = chiD →
      chi (G.neg y) - chi (G.neg (G.add x y)) = chiDD' →
      chiD - chiDD' = chiInter →
      beauvillePair G chi x y = chiInter) ∧
    (IsQuadraticOn G chi → IsBiadditive G (beauvillePair G chi)) := by
  refine ⟨beauvillePair_symm G chi, ?_, beauvillePair_biadditive G chi⟩
  intro x y chiD chiDD' chiInter h1 h2 h3
  unfold beauvillePair
  omega

-- ============================================================================
-- Section 2: Serre's Fact 1.7 + Bertini Global Agreement
-- ============================================================================

private theorem biadditive_zero_left (G : AbGroup) (I : G.carrier → G.carrier → Int)
    (hI : IsBiadditive G I) (y : G.carrier) : I G.zero y = 0 := by
  have h := hI.1 G.zero G.zero y
  rw [G.zero_add] at h
  omega

private theorem biadditive_zero_right (G : AbGroup) (I : G.carrier → G.carrier → Int)
    (hI : IsBiadditive G I) (x : G.carrier) : I x G.zero = 0 := by
  have h := hI.2 x G.zero G.zero
  rw [G.zero_add] at h
  omega

private theorem biadditive_neg_left (G : AbGroup) (I : G.carrier → G.carrier → Int)
    (hI : IsBiadditive G I) (x y : G.carrier) : I (G.neg x) y = -I x y := by
  have h := hI.1 x (G.neg x) y
  rw [G.add_neg, biadditive_zero_left G I hI y] at h
  omega

private theorem biadditive_neg_right (G : AbGroup) (I : G.carrier → G.carrier → Int)
    (hI : IsBiadditive G I) (x y : G.carrier) : I x (G.neg y) = -I x y := by
  have h := hI.2 x y (G.neg y)
  rw [G.add_neg, biadditive_zero_right G I hI x] at h
  omega

private theorem part2_serre_agreement (G : AbGroup) (I_alg I_top : G.carrier → G.carrier → Int)
    (V : G.carrier → Prop)
    (hAlg : IsBiadditive G I_alg) (hTop : IsBiadditive G I_top)
    (hSerre : ∀ x : G.carrier, ∃ a b : G.carrier, V a ∧ V b ∧ x = G.add a (G.neg b))
    (hAgree : ∀ a b : G.carrier, V a → V b → I_alg a b = I_top a b) :
    ∀ x y : G.carrier, I_alg x y = I_top x y := by
  intro x y
  rcases hSerre x with ⟨a1, b1, ha1, hb1, rfl⟩
  rcases hSerre y with ⟨a2, b2, ha2, hb2, rfl⟩
  rw [hAlg.1, hAlg.2, hAlg.2,
      biadditive_neg_left G I_alg hAlg, biadditive_neg_left G I_alg hAlg,
      biadditive_neg_right G I_alg hAlg, biadditive_neg_right G I_alg hAlg]
  rw [hTop.1, hTop.2, hTop.2,
      biadditive_neg_left G I_top hTop, biadditive_neg_left G I_top hTop,
      biadditive_neg_right G I_top hTop, biadditive_neg_right G I_top hTop]
  rw [hAgree a1 a2 ha1 ha2, hAgree a1 b2 ha1 hb2,
      hAgree b1 a2 hb1 ha2, hAgree b1 b2 hb1 hb2]

-- ============================================================================
-- Section 3: Complex Transverse Intersection Orientation Positivity (det4 = |det_C|^2)
-- ============================================================================

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  have hnn := int_sq_nonneg x
  if hpos : 0 < x * x then
    exact hpos
  else
    have hz : x * x = 0 := by omega
    exact False.elim (hx ((Int.mul_eq_zero.mp hz).elim id id))

private theorem brahmagupta (a b c d : Int) :
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
      (a * a + b * b) * (c * c + d * d) := by
  have h1 : (a * c - b * d) * (a * c - b * d) =
      (a * a) * (c * c) - 2 * ((a * b) * (c * d)) + (b * b) * (d * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : (a * c) * (a * c) = (a * a) * (c * c) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c a c, Int.mul_comm c a, Int.mul_assoc a c c, ← Int.mul_assoc]
    have e2 : (b * d) * (b * d) = (b * b) * (d * d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc b d d, ← Int.mul_assoc]
    have e3 : (a * c) * (b * d) = (a * b) * (c * d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc b c d, ← Int.mul_assoc]
    have e4 : (b * d) * (a * c) = (a * b) * (c * d) := by
      rw [Int.mul_comm (b * d) (a * c), e3]
    rw [e1, e2, e3, e4]
    omega
  have h2 : (a * d + b * c) * (a * d + b * c) =
      (a * a) * (d * d) + 2 * ((a * b) * (c * d)) + (b * b) * (c * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : (a * d) * (a * d) = (a * a) * (d * d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc a d d, ← Int.mul_assoc]
    have e2 : (b * c) * (b * c) = (b * b) * (c * c) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc b c c, ← Int.mul_assoc]
    have e3 : (a * d) * (b * c) = (a * b) * (c * d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d b c, Int.mul_comm d b, Int.mul_assoc b d c,
          Int.mul_comm d c, ← Int.mul_assoc]
    have e4 : (b * c) * (a * d) = (a * b) * (c * d) := by
      rw [Int.mul_comm (b * c) (a * d), e3]
    rw [e1, e2, e3, e4]
    omega
  have h3 : (a * a + b * b) * (c * c + d * d) =
      (a * a) * (c * c) + (a * a) * (d * d) + (b * b) * (c * c) + (b * b) * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega

private theorem complexBasisDet4_eq (a1 b1 a2 b2 c1 d1 c2 d2 : Int) :
    complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
      detCRe a1 b1 a2 b2 c1 d1 c2 d2 * detCRe a1 b1 a2 b2 c1 d1 c2 d2 +
      detCIm a1 b1 a2 b2 c1 d1 c2 d2 * detCIm a1 b1 a2 b2 c1 d1 c2 d2 := by
  let u1 := a1 * c2 - b1 * d2
  let u2 := a2 * c1 - b2 * d1
  let v1 := a1 * d2 + b1 * c2
  let v2 := a2 * d1 + b2 * c1
  have hC : -(a2 * u1) - b2 * v1 =
      -(a1 * (b2 * d2 + a2 * c2)) + b1 * (a2 * d2 - b2 * c2) := by
    dsimp only [u1, v1]
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub]
    have e1 : a2 * (a1 * c2) = a1 * (a2 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 a1, Int.mul_assoc]
    have e2 : a2 * (b1 * d2) = b1 * (a2 * d2) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 b1, Int.mul_assoc]
    have e3 : b2 * (a1 * d2) = a1 * (b2 * d2) := by
      rw [← Int.mul_assoc, Int.mul_comm b2 a1, Int.mul_assoc]
    have e4 : b2 * (b1 * c2) = b1 * (b2 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm b2 b1, Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  have hD : b2 * u1 - a2 * v1 =
      a1 * (b2 * c2 - a2 * d2) - b1 * (a2 * c2 + b2 * d2) := by
    dsimp only [u1, v1]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
    have e1 : b2 * (a1 * c2) = a1 * (b2 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm b2 a1, Int.mul_assoc]
    have e2 : b2 * (b1 * d2) = b1 * (b2 * d2) := by
      rw [← Int.mul_assoc, Int.mul_comm b2 b1, Int.mul_assoc]
    have e3 : a2 * (a1 * d2) = a1 * (a2 * d2) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 a1, Int.mul_assoc]
    have e4 : a2 * (b1 * c2) = b1 * (a2 * c2) := by
      rw [← Int.mul_assoc, Int.mul_comm a2 b1, Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  have hcross : -(u1 * u2 + v1 * v2) = c1 * (-(a2 * u1) - b2 * v1) + d1 * (b2 * u1 - a2 * v1) := by
    have hu : u1 * u2 = u1 * (a2 * c1) - u1 * (b2 * d1) := Int.mul_sub u1 (a2 * c1) (b2 * d1)
    have hv : v1 * v2 = v1 * (a2 * d1) + v1 * (b2 * c1) := Int.mul_add v1 (a2 * d1) (b2 * c1)
    have hc : c1 * (-(a2 * u1) - b2 * v1) = -(c1 * (a2 * u1)) - c1 * (b2 * v1) := by
      rw [Int.mul_sub, Int.mul_neg]
    have hd : d1 * (b2 * u1 - a2 * v1) = d1 * (b2 * u1) - d1 * (a2 * v1) :=
      Int.mul_sub d1 (b2 * u1) (a2 * v1)
    have e1 : u1 * (a2 * c1) = c1 * (a2 * u1) := by
      rw [Int.mul_comm u1 (a2 * c1), Int.mul_comm a2 c1, Int.mul_assoc]
    have e2 : u1 * (b2 * d1) = d1 * (b2 * u1) := by
      rw [Int.mul_comm u1 (b2 * d1), Int.mul_comm b2 d1, Int.mul_assoc]
    have e3 : v1 * (a2 * d1) = d1 * (a2 * v1) := by
      rw [Int.mul_comm v1 (a2 * d1), Int.mul_comm a2 d1, Int.mul_assoc]
    have e4 : v1 * (b2 * c1) = c1 * (b2 * v1) := by
      rw [Int.mul_comm v1 (b2 * c1), Int.mul_comm b2 c1, Int.mul_assoc]
    rw [hu, hv, hc, hd, e1, e2, e3, e4]
    omega
  have ht1 : a1 * det3 a1 d1 c1 (-b2) c2 (-d2) a2 d2 c2 =
      (a1 * a1) * (c2 * c2 + d2 * d2) + d1 * (a1 * (b2 * c2 - a2 * d2)) +
      c1 * (-(a1 * (b2 * d2 + a2 * c2))) := by
    unfold det3
    have s1 : c2 * c2 - -d2 * d2 = c2 * c2 + d2 * d2 := by rw [Int.neg_mul]; omega
    have s2 : -b2 * c2 - -d2 * a2 = -(b2 * c2 - a2 * d2) := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_comm d2 a2]; omega
    have s3 : -b2 * d2 - c2 * a2 = -(b2 * d2 + a2 * c2) := by
      rw [Int.neg_mul, Int.mul_comm c2 a2]; omega
    rw [s1, s2, s3, Int.mul_add, Int.mul_sub]
    have e1 : a1 * (a1 * (c2 * c2 + d2 * d2)) = (a1 * a1) * (c2 * c2 + d2 * d2) :=
      (Int.mul_assoc a1 a1 _).symm
    have e2 : a1 * (d1 * -(b2 * c2 - a2 * d2)) = -(d1 * (a1 * (b2 * c2 - a2 * d2))) := by
      rw [Int.mul_neg, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm a1 d1, Int.mul_assoc]
    have e3 : a1 * (c1 * -(b2 * d2 + a2 * c2)) = c1 * -(a1 * (b2 * d2 + a2 * c2)) := by
      rw [Int.mul_neg, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm a1 c1, Int.mul_assoc, Int.mul_neg]
    rw [e1, e2, e3]
    omega
  have ht2 : -((-b1) * det3 b1 d1 c1 a2 c2 (-d2) b2 d2 c2) =
      (b1 * b1) * (c2 * c2 + d2 * d2) - d1 * (b1 * (a2 * c2 + b2 * d2)) +
      c1 * (b1 * (a2 * d2 - b2 * c2)) := by
    unfold det3
    rw [Int.neg_mul, Int.neg_neg]
    have s1 : c2 * c2 - -d2 * d2 = c2 * c2 + d2 * d2 := by rw [Int.neg_mul]; omega
    have s2 : a2 * c2 - -d2 * b2 = a2 * c2 + b2 * d2 := by
      rw [Int.neg_mul, Int.mul_comm d2 b2]; omega
    have s3 : a2 * d2 - c2 * b2 = a2 * d2 - b2 * c2 := by rw [Int.mul_comm c2 b2]
    rw [s1, s2, s3, Int.mul_add, Int.mul_sub]
    have e1 : b1 * (b1 * (c2 * c2 + d2 * d2)) = (b1 * b1) * (c2 * c2 + d2 * d2) :=
      (Int.mul_assoc b1 b1 _).symm
    have e2 : b1 * (d1 * (a2 * c2 + b2 * d2)) = d1 * (b1 * (a2 * c2 + b2 * d2)) := by
      rw [← Int.mul_assoc, Int.mul_comm b1 d1, Int.mul_assoc]
    have e3 : b1 * (c1 * (a2 * d2 - b2 * c2)) = c1 * (b1 * (a2 * d2 - b2 * c2)) := by
      rw [← Int.mul_assoc, Int.mul_comm b1 c1, Int.mul_assoc]
    rw [e1, e2, e3]
  have ht3 : c1 * det3 b1 a1 c1 a2 (-b2) (-d2) b2 a2 c2 =
      (c1 * c1) * (a2 * a2 + b2 * b2) + c1 * (-(a2 * u1) - b2 * v1) := by
    unfold det3
    have s1 : -b2 * c2 - -d2 * a2 = a2 * d2 - b2 * c2 := by
      rw [Int.neg_mul, Int.neg_mul, Int.mul_comm d2 a2]; omega
    have s2 : a2 * c2 - -d2 * b2 = b2 * d2 + a2 * c2 := by
      rw [Int.neg_mul, Int.mul_comm d2 b2]; omega
    have s3 : a2 * a2 - -b2 * b2 = a2 * a2 + b2 * b2 := by rw [Int.neg_mul]; omega
    rw [s1, s2, s3, Int.mul_add]
    have e1 : c1 * (c1 * (a2 * a2 + b2 * b2)) = (c1 * c1) * (a2 * a2 + b2 * b2) :=
      (Int.mul_assoc c1 c1 _).symm
    have e2 : b1 * (a2 * d2 - b2 * c2) - a1 * (b2 * d2 + a2 * c2) = -(a2 * u1) - b2 * v1 := by
      rw [hC]; omega
    rw [e1, e2]
    omega
  have ht4 : -((-d1) * det3 b1 a1 d1 a2 (-b2) c2 b2 a2 d2) =
      (d1 * d1) * (a2 * a2 + b2 * b2) + d1 * (b2 * u1 - a2 * v1) := by
    unfold det3
    rw [Int.neg_mul, Int.neg_neg]
    have s1 : -b2 * d2 - c2 * a2 = -(a2 * c2 + b2 * d2) := by
      rw [Int.neg_mul, Int.mul_comm c2 a2]; omega
    have s2 : a2 * d2 - c2 * b2 = -(b2 * c2 - a2 * d2) := by
      rw [Int.mul_comm c2 b2]; omega
    have s3 : a2 * a2 - -b2 * b2 = a2 * a2 + b2 * b2 := by rw [Int.neg_mul]; omega
    rw [s1, s2, s3, Int.mul_add]
    have e1 : d1 * (d1 * (a2 * a2 + b2 * b2)) = (d1 * d1) * (a2 * a2 + b2 * b2) :=
      (Int.mul_assoc d1 d1 _).symm
    have e2 : b1 * -(a2 * c2 + b2 * d2) - a1 * -(b2 * c2 - a2 * d2) = b2 * u1 - a2 * v1 := by
      rw [Int.mul_neg, Int.mul_neg, hD]; omega
    rw [e1, e2]
    omega
  have h12 : (a1 * a1) * (c2 * c2 + d2 * d2) + (b1 * b1) * (c2 * c2 + d2 * d2) =
      (a1 * a1 + b1 * b1) * (c2 * c2 + d2 * d2) := (Int.add_mul _ _ _).symm
  have h34 : (c1 * c1) * (a2 * a2 + b2 * b2) + (d1 * d1) * (a2 * a2 + b2 * b2) =
      (c1 * c1 + d1 * d1) * (a2 * a2 + b2 * b2) := (Int.add_mul _ _ _).symm
  have hCmul : c1 * (-(a2 * u1) - b2 * v1) =
      c1 * (-(a1 * (b2 * d2 + a2 * c2))) + c1 * (b1 * (a2 * d2 - b2 * c2)) := by
    rw [hC, Int.mul_add]
  have hDmul : d1 * (b2 * u1 - a2 * v1) =
      d1 * (a1 * (b2 * c2 - a2 * d2)) - d1 * (b1 * (a2 * c2 + b2 * d2)) := by
    rw [hD, Int.mul_sub]
  have hbrah1 : u1 * u1 + v1 * v1 = (a1 * a1 + b1 * b1) * (c2 * c2 + d2 * d2) :=
    brahmagupta a1 b1 c2 d2
  have hbrah2 : u2 * u2 + v2 * v2 = (c1 * c1 + d1 * d1) * (a2 * a2 + b2 * b2) := by
    rw [Int.mul_comm (c1 * c1 + d1 * d1) (a2 * a2 + b2 * b2)]
    exact brahmagupta a2 b2 c1 d1
  have hrhs1 := int_sq_sub u1 u2
  have hrhs2 := int_sq_sub v1 v2
  have hdef : complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
      a1 * det3 a1 d1 c1 (-b2) c2 (-d2) a2 d2 c2 +
      -((-b1) * det3 b1 d1 c1 a2 c2 (-d2) b2 d2 c2) +
      c1 * det3 b1 a1 c1 a2 (-b2) (-d2) b2 a2 c2 +
      -((-d1) * det3 b1 a1 d1 a2 (-b2) c2 b2 a2 d2) := by
    unfold complexBasisDet4
    omega
  change complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 = (u1 - u2) * (u1 - u2) + (v1 - v2) * (v1 - v2)
  rw [hdef, ht1, ht2, ht3, ht4, hrhs1, hrhs2]
  omega

private theorem part3_orientation (a1 b1 a2 b2 c1 d1 c2 d2 : Int) :
    complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
      detCRe a1 b1 a2 b2 c1 d1 c2 d2 * detCRe a1 b1 a2 b2 c1 d1 c2 d2 +
      detCIm a1 b1 a2 b2 c1 d1 c2 d2 * detCIm a1 b1 a2 b2 c1 d1 c2 d2 ∧
    ((detCRe a1 b1 a2 b2 c1 d1 c2 d2 ≠ 0 ∨ detCIm a1 b1 a2 b2 c1 d1 c2 d2 ≠ 0) →
      0 < complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2) := by
  have heq := complexBasisDet4_eq a1 b1 a2 b2 c1 d1 c2 d2
  refine ⟨heq, ?_⟩
  intro hne
  rw [heq]
  have hnn1 := int_sq_nonneg (detCRe a1 b1 a2 b2 c1 d1 c2 d2)
  have hnn2 := int_sq_nonneg (detCIm a1 b1 a2 b2 c1 d1 c2 d2)
  rcases hne with hre | him
  · have hpos := int_sq_pos_of_ne_zero hre
    omega
  · have hpos := int_sq_pos_of_ne_zero him
    omega

-- ============================================================================
-- Section 4: Explicit Verification on P^2 and P^1 × P^1
-- ============================================================================

private theorem two_mul_chiP2 (d : Int) : 2 * chiP2 d = (d + 1) * (d + 2) := by
  unfold chiP2
  have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hd : d + 2 = 2 * (d / 2 + 1) := by omega
    have hev : (d + 1) * (d + 2) = 2 * ((d + 1) * (d / 2 + 1)) := by
      calc (d + 1) * (d + 2) = (d + 1) * (2 * (d / 2 + 1)) := by rw [hd]
        _ = ((d + 1) * 2) * (d / 2 + 1) := (Int.mul_assoc _ _ _).symm
        _ = (2 * (d + 1)) * (d / 2 + 1) := by rw [Int.mul_comm (d + 1) 2]
        _ = 2 * ((d + 1) * (d / 2 + 1)) := Int.mul_assoc _ _ _
    omega
  · have hd : d + 1 = 2 * (d / 2 + 1) := by omega
    have hev : (d + 1) * (d + 2) = 2 * ((d / 2 + 1) * (d + 2)) := by
      calc (d + 1) * (d + 2) = (2 * (d / 2 + 1)) * (d + 2) := by rw [hd]
        _ = 2 * ((d / 2 + 1) * (d + 2)) := Int.mul_assoc _ _ _
    omega

private theorem part4_explicit_surfaces :
    (∀ d1 d2 : Int, beauvillePair picP2 chiP2 d1 d2 = d1 * d2) ∧
    (∀ p1 p2 : Int × Int, beauvillePair picP1P1 chiP1P1 p1 p2 = p1.1 * p2.2 + p1.2 * p2.1) := by
  constructor
  · intro d1 d2
    change chiP2 0 - chiP2 (-d1) - chiP2 (-d2) + chiP2 (-(d1 + d2)) = d1 * d2
    have h0 : 2 * chiP2 0 = 2 := by
      have := two_mul_chiP2 0
      omega
    have h1 := two_mul_chiP2 (-d1)
    have h2 := two_mul_chiP2 (-d2)
    have h12 := two_mul_chiP2 (-(d1 + d2))
    have e1 : (-d1 + 1) * (-d1 + 2) = d1 * d1 - 3 * d1 + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul_neg, Int.neg_mul]
      omega
    have e2 : (-d2 + 1) * (-d2 + 2) = d2 * d2 - 3 * d2 + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul_neg, Int.neg_mul]
      omega
    have e12 : (-(d1 + d2) + 1) * (-(d1 + d2) + 2) =
        d1 * d1 + 2 * (d1 * d2) + d2 * d2 - 3 * d1 - 3 * d2 + 2 := by
      have hsq : (-(d1 + d2)) * (-(d1 + d2)) = d1 * d1 + 2 * (d1 * d2) + d2 * d2 := by
        rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d2 d1]
        omega
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hsq]
      omega
    omega
  · intro p1 p2
    change (0 + 1) * (0 + 1) - (-p1.1 + 1) * (-p1.2 + 1) - (-p2.1 + 1) * (-p2.2 + 1) +
      (-(p1.1 + p2.1) + 1) * (-(p1.2 + p2.2) + 1) = p1.1 * p2.2 + p1.2 * p2.1
    have e1 : (-p1.1 + 1) * (-p1.2 + 1) = p1.1 * p1.2 - p1.1 - p1.2 + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul_neg, Int.mul_one, Int.one_mul]
      omega
    have e2 : (-p2.1 + 1) * (-p2.2 + 1) = p2.1 * p2.2 - p2.1 - p2.2 + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul_neg, Int.mul_one, Int.one_mul]
      omega
    have e12 : (-(p1.1 + p2.1) + 1) * (-(p1.2 + p2.2) + 1) =
        p1.1 * p1.2 + p1.1 * p2.2 + p2.1 * p1.2 + p2.1 * p2.2 -
        p1.1 - p2.1 - p1.2 - p2.2 + 1 := by
      have hmul : (-(p1.1 + p2.1)) * (-(p1.2 + p2.2)) =
          p1.1 * p1.2 + p1.1 * p2.2 + p2.1 * p1.2 + p2.1 * p2.2 := by
        rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hmul, Int.mul_one, Int.one_mul]
      omega
    rw [e1, e2, e12, Int.mul_comm p2.1 p1.2]
    omega

-- ============================================================================
-- Section 5: Main Solution
-- ============================================================================

theorem solution :
    (∀ (G : AbGroup) (chi : G.carrier → Int),
      (∀ x y, beauvillePair G chi x y = beauvillePair G chi y x) ∧
      (∀ (x y : G.carrier) (chiD chiDD' chiInter : Int),
        chi G.zero - chi (G.neg x) = chiD →
        chi (G.neg y) - chi (G.neg (G.add x y)) = chiDD' →
        chiD - chiDD' = chiInter →
        beauvillePair G chi x y = chiInter) ∧
      (IsQuadraticOn G chi → IsBiadditive G (beauvillePair G chi))) ∧
    (∀ (G : AbGroup) (I_alg I_top : G.carrier → G.carrier → Int) (V : G.carrier → Prop),
      IsBiadditive G I_alg →
      IsBiadditive G I_top →
      (∀ x : G.carrier, ∃ a b : G.carrier, V a ∧ V b ∧ x = G.add a (G.neg b)) →
      (∀ a b : G.carrier, V a → V b → I_alg a b = I_top a b) →
      ∀ x y : G.carrier, I_alg x y = I_top x y) ∧
    (∀ a1 b1 a2 b2 c1 d1 c2 d2 : Int,
      complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
        detCRe a1 b1 a2 b2 c1 d1 c2 d2 * detCRe a1 b1 a2 b2 c1 d1 c2 d2 +
        detCIm a1 b1 a2 b2 c1 d1 c2 d2 * detCIm a1 b1 a2 b2 c1 d1 c2 d2 ∧
      ((detCRe a1 b1 a2 b2 c1 d1 c2 d2 ≠ 0 ∨ detCIm a1 b1 a2 b2 c1 d1 c2 d2 ≠ 0) →
        0 < complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2)) ∧
    ((∀ d1 d2 : Int, beauvillePair picP2 chiP2 d1 d2 = d1 * d2) ∧
     (∀ p1 p2 : Int × Int, beauvillePair picP1P1 chiP1P1 p1 p2 = p1.1 * p2.2 + p1.2 * p2.1)) :=
  ⟨part1_beauville, part2_serre_agreement, part3_orientation, part4_explicit_surfaces⟩

end OMA.P_mo_311578

theorem OMA.solution : type_of% @OMA.S_mo_311578.main :=
  OMA.P_mo_311578.solution
