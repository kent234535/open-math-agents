import OMAStatements.S_mo_232846

/-!
# Proof of `mo-232846` (When Does an `E_∞`-Algebra Come from a Commutative DG Algebra?)

All helper definitions and lemmas are `private`. The proof is completely constructive
(depends only on `[propext, Quot.sound]`, zero `Classical.choice`).
-/

namespace OMA.S_mo_232846

/-! ## Section 1: Basic `𝔽_2`-Algebra and Cochain Lemmas for `CupIAlg` -/

private theorem f2_add_zero (K : CupIAlg) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f2_add_cancel_left (K : CupIAlg) (a b : K.Carrier) :
    K.add a (K.add a b) = b := by
  rw [← K.add_assoc, K.add_self, K.zero_add]

private theorem f2_add_cancel_mid (K : CupIAlg) (a b c : K.Carrier) :
    K.add (K.add a b) (K.add c b) = K.add a c := by
  calc K.add (K.add a b) (K.add c b)
      = K.add (K.add a c) (K.add b b) := by
        rw [K.add_assoc a b (K.add c b), K.add_comm b (K.add c b),
            K.add_assoc c b b, ← K.add_assoc a c (K.add b b)]
    _ = K.add a c := by rw [K.add_self, f2_add_zero]

private theorem f2_d_zero (K : CupIAlg) : K.d K.zero = K.zero := by
  have h := K.d_add K.zero K.zero
  rw [K.zero_add, K.add_self] at h
  exact h

private theorem f2_cup_zero_left (K : CupIAlg) (i : Nat) (b : K.Carrier) :
    K.cup i K.zero b = K.zero := by
  have h := K.cup_add_left i K.zero K.zero b
  rw [K.zero_add, K.add_self] at h
  exact h

private theorem f2_cup_zero_right (K : CupIAlg) (i : Nat) (a : K.Carrier) :
    K.cup i a K.zero = K.zero := by
  have h := K.cup_add_right i a K.zero K.zero
  rw [K.zero_add, K.add_self] at h
  exact h

private theorem f2_coboundary_zero (K : CupIAlg) : IsCoboundary K K.zero :=
  ⟨K.zero, f2_d_zero K⟩

private theorem f2_coboundary_add (K : CupIAlg) (x y : K.Carrier)
    (hx : IsCoboundary K x) (hy : IsCoboundary K y) :
    IsCoboundary K (K.add x y) := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  exact ⟨K.add u v, by rw [K.d_add, hu, hv]⟩

private theorem f2_cohom_add_eq (K : CupIAlg) (x y u : K.Carrier)
    (h : K.d u = K.add x y) : y = K.add x (K.d u) := by
  rw [h, f2_add_cancel_left]

/-! ## Section 2: Well-Definedness of Steenrod Operations `Q_i` (Part 1) -/

/-- For any cocycle `x` (`d x = 0`), `x ⌣_i x` is a cocycle for every `i ≥ 0`. -/
private theorem cup_self_cocycle (K : CupIAlg) (i : Nat) (x : K.Carrier) (hx : IsCocycle K x) :
    IsCocycle K (K.cup i x x) := by
  unfold IsCocycle at hx ⊢
  cases i with
  | zero =>
    rw [K.d_cup_zero, hx, f2_cup_zero_left, f2_cup_zero_right, K.zero_add]
  | succ i =>
    rw [K.d_cup_succ, hx, f2_cup_zero_left, f2_cup_zero_right, K.zero_add, K.add_self, K.zero_add]

/-- For any element `u`, `d(u ⌣_i u) = du ⌣_i u + u ⌣_i du` for every `i ≥ 0`. -/
private theorem d_cup_self (K : CupIAlg) (i : Nat) (u : K.Carrier) :
    K.d (K.cup i u u) = K.add (K.cup i (K.d u) u) (K.cup i u (K.d u)) := by
  cases i with
  | zero => exact K.d_cup_zero u u
  | succ i =>
    rw [K.d_cup_succ, K.add_self, f2_add_zero]

/-- Explicit coboundary formula for `Q_0`:
if `dx = 0` and `y = x + du`, then `x ⌣_0 x + y ⌣_0 y = d(u ⌣_0 x + x ⌣_0 u + u ⌣_0 du)`. -/
private theorem cup_zero_cohom (K : CupIAlg) (x u : K.Carrier) (hx : IsCocycle K x) :
    Cohomologous K (K.cup 0 x x) (K.cup 0 (K.add x (K.d u)) (K.add x (K.d u))) := by
  unfold IsCocycle at hx
  refine ⟨K.add (K.add (K.cup 0 u x) (K.cup 0 x u)) (K.cup 0 u (K.d u)), ?_⟩
  have h1 : K.d (K.cup 0 u x) = K.cup 0 (K.d u) x := by
    rw [K.d_cup_zero, hx, f2_cup_zero_right, f2_add_zero]
  have h2 : K.d (K.cup 0 x u) = K.cup 0 x (K.d u) := by
    rw [K.d_cup_zero, hx, f2_cup_zero_left, K.zero_add]
  have h3 : K.d (K.cup 0 u (K.d u)) = K.cup 0 (K.d u) (K.d u) := by
    rw [K.d_cup_zero, K.d_d, f2_cup_zero_right, f2_add_zero]
  have hlhs : K.d (K.add (K.add (K.cup 0 u x) (K.cup 0 x u)) (K.cup 0 u (K.d u))) =
      K.add (K.add (K.cup 0 (K.d u) x) (K.cup 0 x (K.d u))) (K.cup 0 (K.d u) (K.d u)) := by
    rw [K.d_add, K.d_add, h1, h2, h3]
  rw [hlhs]
  rw [K.cup_add_left, K.cup_add_right, K.cup_add_right]
  rw [← K.add_assoc (K.cup 0 x x) (K.add (K.cup 0 x x) (K.cup 0 x (K.d u))),
      ← K.add_assoc (K.cup 0 x x) (K.cup 0 x x) (K.cup 0 x (K.d u)),
      K.add_self, K.zero_add]
  rw [← K.add_assoc (K.cup 0 x (K.d u)) (K.cup 0 (K.d u) x) (K.cup 0 (K.d u) (K.d u)),
      K.add_comm (K.cup 0 x (K.d u)) (K.cup 0 (K.d u) x)]

/-- Explicit coboundary formula for `Q_{i+1}` (`i ≥ 0`):
if `dx = 0` and `y = x + du`, then
`x ⌣_{i+1} x + y ⌣_{i+1} y = d(u ⌣_{i+1} x + x ⌣_{i+1} u + u ⌣_{i+1} du + u ⌣_i u)`. -/
private theorem cup_succ_cohom (K : CupIAlg) (i : Nat) (x u : K.Carrier) (hx : IsCocycle K x) :
    Cohomologous K (K.cup (i + 1) x x) (K.cup (i + 1) (K.add x (K.d u)) (K.add x (K.d u))) := by
  unfold IsCocycle at hx
  let w1 := K.add (K.cup (i + 1) u x) (K.cup (i + 1) x u)
  let w2 := K.add (K.cup (i + 1) u (K.d u)) (K.cup i u u)
  refine ⟨K.add w1 w2, ?_⟩
  have hw1 : K.d w1 = K.add (K.cup (i + 1) (K.d u) x) (K.cup (i + 1) x (K.d u)) := by
    show K.d (K.add (K.cup (i + 1) u x) (K.cup (i + 1) x u)) = _
    rw [K.d_add, K.d_cup_succ, K.d_cup_succ, hx,
        f2_cup_zero_right, f2_add_zero, f2_cup_zero_left, K.zero_add,
        K.add_comm (K.cup i x u) (K.cup i u x)]
    exact f2_add_cancel_mid K (K.cup (i + 1) (K.d u) x)
      (K.add (K.cup i u x) (K.cup i x u)) (K.cup (i + 1) x (K.d u))
  have hw2 : K.d w2 = K.cup (i + 1) (K.d u) (K.d u) := by
    show K.d (K.add (K.cup (i + 1) u (K.d u)) (K.cup i u u)) = _
    rw [K.d_add, K.d_cup_succ, K.d_d, f2_cup_zero_right, f2_add_zero, d_cup_self,
        K.add_comm (K.cup i (K.d u) u) (K.cup i u (K.d u)),
        K.add_assoc, K.add_self, f2_add_zero]
  rw [K.d_add, hw1, hw2]
  rw [K.cup_add_left, K.cup_add_right, K.cup_add_right]
  rw [← K.add_assoc (K.cup (i + 1) x x) (K.add (K.cup (i + 1) x x) (K.cup (i + 1) x (K.d u))),
      ← K.add_assoc (K.cup (i + 1) x x) (K.cup (i + 1) x x) (K.cup (i + 1) x (K.d u)),
      K.add_self, K.zero_add]
  rw [← K.add_assoc (K.cup (i + 1) x (K.d u)) (K.cup (i + 1) (K.d u) x) (K.cup (i + 1) (K.d u) (K.d u)),
      K.add_comm (K.cup (i + 1) x (K.d u)) (K.cup (i + 1) (K.d u) x)]

private theorem cup_cohom_inv (K : CupIAlg) (i : Nat) (x y : K.Carrier)
    (hx : IsCocycle K x) (hxy : Cohomologous K x y) :
    Cohomologous K (K.cup i x x) (K.cup i y y) := by
  rcases hxy with ⟨u, hu⟩
  have hy : y = K.add x (K.d u) := f2_cohom_add_eq K x y u hu
  rw [hy]
  cases i with
  | zero => exact cup_zero_cohom K x u hx
  | succ i => exact cup_succ_cohom K i x u hx

private theorem part1_proof : Part1SteenrodOpsWellDefined := by
  intro K i
  refine ⟨fun x hx => cup_self_cocycle K i x hx,
          fun x y hx _ hxy => cup_cohom_inv K i x y hx hxy⟩

/-! ## Section 3: Quasi-Isomorphism Invariance & Necessary CDGA Criterion (Part 2) -/

private theorem map_zero {K L : CupIAlg} (f : CupIMap K L) : f.fn K.zero = L.zero := by
  have h := f.map_add K.zero K.zero
  rw [K.zero_add, L.add_self] at h
  exact h

private theorem map_cocycle {K L : CupIAlg} (f : CupIMap K L) (x : K.Carrier)
    (hx : IsCocycle K x) : IsCocycle L (f.fn x) := by
  unfold IsCocycle at hx ⊢
  rw [← f.map_d, hx, map_zero]

private theorem map_coboundary {K L : CupIAlg} (f : CupIMap K L) (x : K.Carrier)
    (hx : IsCoboundary K x) : IsCoboundary L (f.fn x) := by
  rcases hx with ⟨u, hu⟩
  exact ⟨f.fn u, by rw [← f.map_d, hu]⟩

private theorem strict_cdga_vanishing (A : CupIAlg) (hA : StrictBinaryData A) :
    HasVanishingHigherOps A := by
  intro i x _
  rw [hA.2 i x x]
  exact f2_coboundary_zero A

private theorem quasiIso_preserves_vanishing {K L : CupIAlg} (f : CupIMap K L)
    (hf : IsQuasiIso f) :
    HasVanishingHigherOps K ↔ HasVanishingHigherOps L := by
  constructor
  · intro hK i y hy
    rcases hf.2 y hy with ⟨x, hx, hfx_y⟩
    have hKx : IsCoboundary K (K.cup (i + 1) x x) := hK i x hx
    have hLfx : IsCoboundary L (L.cup (i + 1) (f.fn x) (f.fn x)) := by
      rw [← f.map_cup]
      exact map_coboundary f _ hKx
    have hcohom : Cohomologous L (L.cup (i + 1) (f.fn x) (f.fn x)) (L.cup (i + 1) y y) :=
      cup_cohom_inv L (i + 1) (f.fn x) y (map_cocycle f x hx) hfx_y
    have hsum := f2_coboundary_add L _ _ hLfx hcohom
    rw [f2_add_cancel_left] at hsum
    exact hsum
  · intro hL i x hx
    have hfx : IsCocycle L (f.fn x) := map_cocycle f x hx
    have hLfx : IsCoboundary L (f.fn (K.cup (i + 1) x x)) := by
      rw [f.map_cup]
      exact hL i (f.fn x) hfx
    exact hf.1 (K.cup (i + 1) x x) (cup_self_cocycle K (i + 1) x hx) hLfx

private theorem zigzag_preserves_vanishing {K L : CupIAlg} (hz : ZigzagQuasiIso K L) :
    HasVanishingHigherOps K ↔ HasVanishingHigherOps L := by
  induction hz with
  | refl _ => exact Iff.rfl
  | fwd f hf _ ih => exact (quasiIso_preserves_vanishing f hf).trans ih
  | bwd f hf _ ih => exact (quasiIso_preserves_vanishing f hf).symm.trans ih

private theorem part2_proof : Part2NecessaryCriterion := by
  refine ⟨strict_cdga_vanishing, fun _ _ hz => zigzag_preserves_vanishing hz, ?_⟩
  intro K A hA hz
  exact (zigzag_preserves_vanishing hz).2 (strict_cdga_vanishing A hA)


/-- The monomials t^i in the integral polynomial cdga with |t|=2. -/
private def polyMul : CoeffMul := fun _ _ a b => a * b

private theorem poly_top (i : Nat) (a : Int) :
    square polyMul i (2*i) a = (a*a) % 2 := by
  simp [square, reducedCup, polyMul]

private theorem poly_lower (i k : Nat) (a : Int) (h : k < 2*i) :
    square polyMul i k a = 0 := by
  unfold square
  rw [if_pos (Nat.le_of_lt h)]
  cases he : 2*i-k with
  | zero => omega
  | succ _ => rfl

private theorem integral_witness : IntegralWitness := by
  refine ⟨polyMul, ?_, ?_, poly_lower, ?_⟩
  · exact ⟨fun _ a => Int.one_mul a, fun _ a => Int.mul_one a,
      fun _ _ a b => Int.mul_comm a b, fun _ _ _ a b c => Int.mul_assoc a b c,
      fun _ _ a b c => Int.add_mul a b c, fun _ _ a b c => Int.mul_add a b c⟩
  · intro i k a b hab
    unfold SameClass at hab
    by_cases hk : k = 2*i
    · subst k
      rw [poly_top, poly_top, Int.mul_emod a a, hab, ← Int.mul_emod b b]
    · by_cases hlt : k < 2*i
      · rw [poly_lower i k a hlt, poly_lower i k b hlt]
      · have hgt : ¬ k ≤ 2*i := by omega
        simp [square, hgt]
  · intro i _
    refine ⟨1, by unfold SameClass; decide, ?_⟩
    rw [poly_top]
    unfold SameClass; decide

end OMA.S_mo_232846

theorem OMA.solution : type_of% @OMA.S_mo_232846.main :=
  ⟨OMA.S_mo_232846.part1_proof, OMA.S_mo_232846.part2_proof,
    OMA.S_mo_232846.integral_witness⟩
