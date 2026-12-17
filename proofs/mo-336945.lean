import OMAStatements.S_mo_336945

/-!
# Complete Constructive Proof for mo-336945

Pure constructive Lean 4 proof (axioms `[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_336945.main`:
1. Normal-form and Riccati equivalence (Kovacic Case 1) over any differential field `L`;
2. `Sym^2` closure, constancy of the Wronskian square `W_2(P, R)`, and Case 2 Riccati
   reconstruction `w_+- = (P' +- W) / (2 P)` over any differential field `L`;
3. Concrete quadratic algebraic curve extension `L = K[y]/(y^2 - g)`, uniqueness of the
   derivation lift `qDeriv K g`, and exact equivalence with the coupled base system over `K`;
4. Concrete construction of the rational function field `Q(x)` as the field of fractions of
   `Z[x]`, proof that `x` is a non-square by degree parity, and verification of both
   genuinely algebraic Case 1 and Case 2 witnesses in `Q(x)[y]/(y^2 - x)`.
-/

namespace OMA.P_mo_336945

open OMA.S_mo_336945

/-! ## Section 1: Elementary Differential Field Algebra -/

private theorem add_zero (L : DiffField) (a : L.F) : L.add a L.zero = a := by
  rw [L.add_comm, L.zero_add]

private theorem neg_add (L : DiffField) (a : L.F) : L.add (L.neg a) a = L.zero := by
  rw [L.add_comm, L.add_neg]

private theorem add_left_comm (L : DiffField) (a b c : L.F) :
    L.add a (L.add b c) = L.add b (L.add a c) := by
  rw [← L.add_assoc, L.add_comm a b, L.add_assoc]


private theorem add_left_cancel (L : DiffField) {a b c : L.F} (h : L.add a b = L.add a c) :
    b = c := by
  have h1 := congrArg (L.add (L.neg a)) h
  rw [← L.add_assoc, ← L.add_assoc, neg_add, L.zero_add, L.zero_add] at h1
  exact h1

private theorem add_right_cancel (L : DiffField) {a b c : L.F} (h : L.add a c = L.add b c) :
    a = b := by
  rw [L.add_comm a c, L.add_comm b c] at h
  exact add_left_cancel L h

private theorem neg_eq_of_add_eq_zero (L : DiffField) {a b : L.F} (h : L.add a b = L.zero) :
    b = L.neg a := by
  apply add_left_cancel L (a := a)
  rw [h, L.add_neg]

private theorem neg_zero (L : DiffField) : L.neg L.zero = L.zero :=
  (neg_eq_of_add_eq_zero L (L.zero_add L.zero)).symm

private theorem neg_neg (L : DiffField) (a : L.F) : L.neg (L.neg a) = a :=
  (neg_eq_of_add_eq_zero L (neg_add L a)).symm

private theorem neg_add_distrib (L : DiffField) (a b : L.F) :
    L.neg (L.add a b) = L.add (L.neg a) (L.neg b) := by
  apply (neg_eq_of_add_eq_zero L ?_).symm
  rw [L.add_assoc, add_left_comm L b (L.neg a), L.add_neg, add_zero, L.add_neg]

private theorem sub_self (L : DiffField) (a : L.F) : subF L a a = L.zero :=
  L.add_neg a

private theorem sub_eq_zero_iff (L : DiffField) (a b : L.F) : subF L a b = L.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => L.add x b) h
    unfold subF at h1
    rw [L.add_assoc, neg_add, add_zero, L.zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self L a

private theorem add_sub_cancel (L : DiffField) (a b : L.F) : subF L (L.add a b) b = a := by
  unfold subF; rw [L.add_assoc, L.add_neg, add_zero]

private theorem sub_add_cancel (L : DiffField) (a b : L.F) : L.add (subF L a b) b = a := by
  unfold subF; rw [L.add_assoc, neg_add, add_zero]

private theorem mul_one (L : DiffField) (a : L.F) : L.mul a L.one = a := by
  rw [L.mul_comm, L.one_mul]

private theorem mul_left_comm (L : DiffField) (a b c : L.F) :
    L.mul a (L.mul b c) = L.mul b (L.mul a c) := by
  rw [← L.mul_assoc, L.mul_comm a b, L.mul_assoc]


private theorem add_mul (L : DiffField) (a b c : L.F) :
    L.mul (L.add a b) c = L.add (L.mul a c) (L.mul b c) := by
  rw [L.mul_comm, L.mul_add, L.mul_comm c a, L.mul_comm c b]

private theorem mul_zero (L : DiffField) (a : L.F) : L.mul a L.zero = L.zero := by
  have h : L.add (L.mul a L.zero) (L.mul a L.zero) = L.add (L.mul a L.zero) L.zero := by
    rw [← L.mul_add, L.zero_add, add_zero]
  exact add_left_cancel L h

private theorem zero_mul (L : DiffField) (a : L.F) : L.mul L.zero a = L.zero := by
  rw [L.mul_comm, mul_zero]

private theorem mul_neg (L : DiffField) (a b : L.F) : L.mul a (L.neg b) = L.neg (L.mul a b) := by
  apply neg_eq_of_add_eq_zero L
  rw [← L.mul_add, L.add_neg, mul_zero]

private theorem neg_mul (L : DiffField) (a b : L.F) : L.mul (L.neg a) b = L.neg (L.mul a b) := by
  rw [L.mul_comm, mul_neg, L.mul_comm]

private theorem neg_mul_neg (L : DiffField) (a b : L.F) :
    L.mul (L.neg a) (L.neg b) = L.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

private theorem mul_sub (L : DiffField) (a b c : L.F) :
    L.mul a (subF L b c) = subF L (L.mul a b) (L.mul a c) := by
  unfold subF; rw [L.mul_add, mul_neg]


private theorem inv_mul (L : DiffField) {a : L.F} (ha : a ≠ L.zero) :
    L.mul (L.inv a) a = L.one := by
  rw [L.mul_comm, L.mul_inv a ha]

private theorem mul_ne_zero (L : DiffField) {a b : L.F} (ha : a ≠ L.zero) (hb : b ≠ L.zero) :
    L.mul a b ≠ L.zero := by
  intro h
  have h1 := congrArg (fun x => L.mul (L.inv a) x) h
  rw [← L.mul_assoc, inv_mul L ha, L.one_mul, mul_zero] at h1
  exact hb h1

private theorem mul_left_cancel (L : DiffField) {a b c : L.F} (ha : a ≠ L.zero)
    (h : L.mul a b = L.mul a c) : b = c := by
  have h1 := congrArg (L.mul (L.inv a)) h
  rw [← L.mul_assoc, ← L.mul_assoc, inv_mul L ha, L.one_mul, L.one_mul] at h1
  exact h1

private theorem inv_ne_zero (L : DiffField) {a : L.F} (ha : a ≠ L.zero) :
    L.inv a ≠ L.zero := by
  intro h
  have h1 := L.mul_inv a ha
  rw [h, mul_zero] at h1
  exact L.one_ne_zero h1.symm

private theorem four_ne_zero (L : DiffField) : fourF L ≠ L.zero :=
  mul_ne_zero L L.two_ne_zero L.two_ne_zero

private theorem div_mul_cancel (L : DiffField) (a : L.F) {b : L.F} (hb : b ≠ L.zero) :
    L.mul (divF L a b) b = a := by
  unfold divF; rw [L.mul_assoc, inv_mul L hb, mul_one]

private theorem mul_div_cancel (L : DiffField) {b : L.F} (hb : b ≠ L.zero) (a : L.F) :
    L.mul b (divF L a b) = a := by
  rw [L.mul_comm, div_mul_cancel L a hb]

private theorem inv_mul_eq (L : DiffField) {a b : L.F} (ha : a ≠ L.zero) (hb : b ≠ L.zero) :
    L.inv (L.mul a b) = L.mul (L.inv a) (L.inv b) := by
  apply mul_left_cancel L (mul_ne_zero L ha hb)
  rw [L.mul_inv _ (mul_ne_zero L ha hb)]
  rw [L.mul_assoc, mul_left_comm L b (L.inv a), L.mul_inv b hb, mul_one, L.mul_inv a ha]

private theorem two_mul_eq_add (L : DiffField) (a : L.F) : L.mul (twoF L) a = L.add a a := by
  unfold twoF; rw [add_mul, L.one_mul]

private theorem D_zero (L : DiffField) : L.D L.zero = L.zero := by
  have h : L.add (L.D L.zero) (L.D L.zero) = L.add (L.D L.zero) L.zero := by
    rw [← L.D_add, L.zero_add, add_zero]
  exact add_left_cancel L h

private theorem D_one (L : DiffField) : L.D L.one = L.zero := by
  have h : L.add (L.D L.one) (L.D L.one) = L.add (L.D L.one) L.zero := by
    have h1 := L.D_mul L.one L.one
    rw [L.one_mul, mul_one, L.one_mul] at h1
    rw [← h1, add_zero]
  exact add_left_cancel L h

private theorem D_two (L : DiffField) : L.D (twoF L) = L.zero := by
  unfold twoF; rw [L.D_add, D_one, L.zero_add]

private theorem D_four (L : DiffField) : L.D (fourF L) = L.zero := by
  unfold fourF; rw [L.D_mul, D_two, zero_mul, mul_zero, L.zero_add]

private theorem D_neg (L : DiffField) (a : L.F) : L.D (L.neg a) = L.neg (L.D a) := by
  apply neg_eq_of_add_eq_zero L
  rw [← L.D_add, L.add_neg, D_zero]

private theorem D_sub (L : DiffField) (a b : L.F) :
    L.D (subF L a b) = subF L (L.D a) (L.D b) := by
  unfold subF; rw [L.D_add, D_neg]

private theorem D_const_mul (L : DiffField) {c : L.F} (hc : L.D c = L.zero) (a : L.F) :
    L.D (L.mul c a) = L.mul c (L.D a) := by
  rw [L.D_mul, hc, zero_mul, L.zero_add]

private theorem D_inv (L : DiffField) {a : L.F} (ha : a ≠ L.zero) :
    L.D (L.inv a) = L.neg (L.mul (L.D a) (L.mul (L.inv a) (L.inv a))) := by
  have h0 : L.add (L.mul (L.D a) (L.inv a)) (L.mul a (L.D (L.inv a))) = L.zero := by
    rw [← L.D_mul, L.mul_inv a ha, D_one]
  have h1 := neg_eq_of_add_eq_zero L h0
  apply mul_left_cancel L ha
  rw [h1, mul_neg, ← L.mul_assoc, L.mul_comm a (L.D a), L.mul_assoc (L.D a),
      ← L.mul_assoc a (L.inv a), L.mul_inv a ha, L.one_mul]

private theorem D_div_mul (L : DiffField) (a : L.F) {b : L.F} (hb : b ≠ L.zero) :
    L.mul (L.mul b b) (L.D (divF L a b)) = subF L (L.mul (L.D a) b) (L.mul a (L.D b)) := by
  unfold divF
  rw [L.D_mul, D_inv L hb, L.mul_add, mul_neg, mul_neg]
  have t1 : L.mul (L.mul b b) (L.mul (L.D a) (L.inv b)) = L.mul (L.D a) b := by
    rw [mul_left_comm L (L.mul b b) (L.D a), L.mul_assoc b b (L.inv b), L.mul_inv b hb, mul_one]
  have t2 : L.mul (L.mul b b) (L.mul a (L.mul (L.D b) (L.mul (L.inv b) (L.inv b)))) =
            L.mul a (L.D b) := by
    rw [mul_left_comm L (L.mul b b) a, mul_left_comm L (L.mul b b) (L.D b)]
    have hbb : L.mul (L.mul b b) (L.mul (L.inv b) (L.inv b)) = L.one := by
      rw [L.mul_assoc b b, mul_left_comm L b (L.inv b), L.mul_inv b hb, mul_one, L.mul_inv b hb]
    rw [hbb, mul_one]
  rw [t1, t2]
  rfl

/-! ## Section 2: Part 1 (Normal Form & Riccati Equivalence) and Part 2 (`Sym^2` Reconstruction) -/

private theorem prove_part1 :
    ∀ (L : DiffField) (a b r : L.F), r ≠ L.zero →
      (IsODE2Sol L a b r ↔
        IsRiccatiSol L (normalFormR L a b)
          (L.add (divF L (L.D r) r) (divF L a (twoF L)))) := by
  intro L a b r hr
  let u := divF L (L.D r) r
  let a2 := divF L a (twoF L)
  have hu_ric : L.mul r (L.add (L.add (L.D u) (L.mul u u)) (L.add (L.mul a u) b)) =
      L.add (L.add (L.D (L.D r)) (L.mul a (L.D r))) (L.mul b r) := by
    have hdu : L.mul r (L.add (L.D u) (L.mul u u)) = L.D (L.D r) := by
      apply mul_left_cancel L hr
      rw [← L.mul_assoc, L.mul_add]
      have h1 := D_div_mul L (L.D r) hr
      have h2 : L.mul (L.mul r r) (L.mul u u) = L.mul (L.D r) (L.D r) := by
        dsimp only [u]
        rw [L.mul_assoc r r, mul_left_comm L r (divF L (L.D r) r),
            L.mul_comm (divF L (L.D r) r) (L.mul r _),
            mul_div_cancel L hr, L.mul_comm r, L.mul_assoc,
            L.mul_comm (divF L (L.D r) r) r, mul_div_cancel L hr]
      rw [h1, h2]
      unfold subF
      rw [L.add_assoc, neg_add, add_zero, L.mul_comm]
    rw [L.mul_add, hdu, L.mul_add, mul_left_comm L r a u, mul_div_cancel L hr, L.mul_comm r b,
        ← L.add_assoc]
  have hode_iff : IsODE2Sol L a b r ↔
      L.add (L.add (L.D u) (L.mul u u)) (L.add (L.mul a u) b) = L.zero := by
    unfold IsODE2Sol
    constructor
    · intro h
      apply mul_left_cancel L hr
      rw [hu_ric, h, mul_zero]
    · intro h
      rw [← hu_ric, h, mul_zero]
  -- Relate w = u + a/2 to u' + u^2 + a u + b
  have hshift :
      L.add (L.D (L.add u a2)) (L.mul (L.add u a2) (L.add u a2)) =
      L.add (L.add (L.add (L.D u) (L.mul u u)) (L.add (L.mul a u) b)) (normalFormR L a b) := by
    have h2ne : twoF L ≠ L.zero := L.two_ne_zero
    have hda2 : L.D a2 = divF L (L.D a) (twoF L) := by
      dsimp only [a2, divF]
      rw [L.D_mul, D_inv L h2ne, D_two, zero_mul, neg_zero, mul_zero, add_zero]
    have ha2_sq : L.mul a2 a2 = divF L (L.mul a a) (fourF L) := by
      dsimp only [a2, divF, fourF]
      rw [inv_mul_eq L h2ne h2ne, L.mul_assoc a, mul_left_comm L (L.inv (twoF L)) a, ← L.mul_assoc a a]
    have hcross : L.add (L.mul u a2) (L.mul a2 u) = L.mul a u := by
      rw [L.mul_comm u a2, ← two_mul_eq_add L, ← L.mul_assoc, mul_div_cancel L h2ne]
    rw [L.D_add, hda2, L.mul_add, add_mul, add_mul, ha2_sq]
    have hquad : L.add (L.add (L.mul u u) (L.mul a2 u)) (L.add (L.mul u a2) (divF L (L.mul a a) (fourF L))) =
                 L.add (L.mul u u) (L.add (L.mul a u) (divF L (L.mul a a) (fourF L))) := by
      rw [L.add_assoc (L.mul u u), ← L.add_assoc (L.mul a2 u), L.add_comm (L.mul a2 u), hcross]
    rw [hquad]
    unfold normalFormR
    have hsub : L.add b (subF L (L.add (divF L (L.mul a a) (fourF L)) (divF L (L.D a) (twoF L))) b) =
                L.add (divF L (L.mul a a) (fourF L)) (divF L (L.D a) (twoF L)) := by
      rw [L.add_comm, sub_add_cancel]
    -- Rearrange both sides to match
    calc L.add (L.add (L.D u) (divF L (L.D a) (twoF L)))
               (L.add (L.mul u u) (L.add (L.mul a u) (divF L (L.mul a a) (fourF L))))
        = L.add (L.add (L.D u) (L.mul u u))
                (L.add (L.mul a u) (L.add (divF L (L.mul a a) (fourF L)) (divF L (L.D a) (twoF L)))) := by
          rw [L.add_assoc (L.D u), ← L.add_assoc (divF L (L.D a) (twoF L)),
              L.add_comm (divF L (L.D a) (twoF L)) (L.mul u u),
              L.add_assoc (L.mul u u), ← L.add_assoc (L.D u) (L.mul u u)]
          congr 1
          rw [add_left_comm L (divF L (L.D a) (twoF L)) (L.mul a u), L.add_comm (divF L (L.D a) (twoF L))]
      _ = L.add (L.add (L.D u) (L.mul u u))
                (L.add (L.mul a u) (L.add b (normalFormR L a b))) := by
          unfold normalFormR; rw [hsub]
      _ = L.add (L.add (L.add (L.D u) (L.mul u u)) (L.add (L.mul a u) b)) (normalFormR L a b) := by
          rw [← L.add_assoc (L.mul a u), ← L.add_assoc]
  rw [hode_iff]
  unfold IsRiccatiSol
  rw [hshift]
  constructor
  · intro h; rw [h, L.zero_add]
  · intro h
    apply add_right_cancel L (c := normalFormR L a b)
    rw [h, L.zero_add]

private theorem prove_part2 :
    ∀ (L : DiffField) (R : L.F),
      (∀ z1 z2 : L.F,
        IsODE2Sol L L.zero (L.neg R) z1 →
        IsODE2Sol L L.zero (L.neg R) z2 →
        IsSym2Sol L R (L.mul z1 z2)) ∧
      (∀ P : L.F, IsSym2Sol L R P →
        L.D (wronskianSq L R P) = L.zero ∧
        ∀ W : L.F, P ≠ L.zero → L.mul W W = wronskianSq L R P → L.D W = L.zero →
          IsRiccatiSol L R (divF L (L.add (L.D P) W) (L.mul (twoF L) P)) ∧
          IsRiccatiSol L R (divF L (subF L (L.D P) W) (L.mul (twoF L) P))) := by
  intro L R
  constructor
  · -- Forward: Sym^2 closure
    intro z1 z2 hz1 hz2
    have h1 : L.D (L.D z1) = L.mul R z1 := by
      unfold IsODE2Sol at hz1
      rw [zero_mul, add_zero, neg_mul] at hz1
      exact (sub_eq_zero_iff L _ _).mp hz1
    have h2 : L.D (L.D z2) = L.mul R z2 := by
      unfold IsODE2Sol at hz2
      rw [zero_mul, add_zero, neg_mul] at hz2
      exact (sub_eq_zero_iff L _ _).mp hz2
    let P := L.mul z1 z2
    have hP1 : L.D P = L.add (L.mul (L.D z1) z2) (L.mul z1 (L.D z2)) := L.D_mul z1 z2
    have hP2 : L.D (L.D P) = L.add (L.mul (twoF L) (L.mul R P))
        (L.mul (twoF L) (L.mul (L.D z1) (L.D z2))) := by
      rw [hP1, L.D_add, L.D_mul, L.D_mul, h1, h2]
      rw [L.mul_assoc R z1 z2, mul_left_comm L z1 R z2, two_mul_eq_add L, two_mul_eq_add L]
      rw [L.add_assoc (L.mul R P), ← L.add_assoc (L.mul (L.D z1) (L.D z2)),
          L.add_comm (L.mul (L.D z1) (L.D z2)) (L.mul (L.D z1) (L.D z2)),
          L.add_assoc (L.mul (L.D z1) (L.D z2)),
          L.add_comm (L.mul (L.D z1) (L.D z2)) (L.mul R P),
          ← L.add_assoc (L.mul (L.D z1) (L.D z2)),
          L.add_comm (L.mul (L.D z1) (L.D z2)) (L.mul R P),
          L.add_assoc (L.mul R P), ← L.add_assoc (L.mul R P) (L.mul R P)]
    have hP3 : L.D (L.D (L.D P)) =
        L.add (L.mul (fourF L) (L.mul R (L.D P))) (L.mul (twoF L) (L.mul (L.D R) P)) := by
      rw [hP2, L.D_add, D_const_mul L (D_two L), D_const_mul L (D_two L),
          L.D_mul R P, L.D_mul (L.D z1) (L.D z2), h1, h2]
      have hcross : L.add (L.mul (L.mul R z1) (L.D z2)) (L.mul (L.D z1) (L.mul R z2)) =
                    L.mul R (L.D P) := by
        rw [hP1, L.mul_add, L.mul_assoc R z1, mul_left_comm L (L.D z1) R z2, L.add_comm]
      rw [hcross, L.mul_add]
      have h4 : L.add (L.mul (twoF L) (L.mul R (L.D P))) (L.mul (twoF L) (L.mul R (L.D P))) =
                L.mul (fourF L) (L.mul R (L.D P)) := by
        unfold fourF; rw [← two_mul_eq_add L, ← L.mul_assoc]
      rw [L.add_assoc (L.mul (twoF L) (L.mul (L.D R) P)), h4, L.add_comm]
    unfold IsSym2Sol
    rw [hP3, L.add_comm, add_sub_cancel L, sub_self L]
  · -- Converse: Wronskian constancy & Case 2 Riccati reconstruction
    intro P hP
    have hP3 : L.D (L.D (L.D P)) =
        L.add (L.mul (fourF L) (L.mul R (L.D P))) (L.mul (twoF L) (L.mul (L.D R) P)) := by
      unfold IsSym2Sol at hP
      have h1 := (sub_eq_zero_iff L _ _).mp hP
      have h2 := congrArg (fun x => L.add x (L.mul (fourF L) (L.mul R (L.D P)))) h1
      rw [sub_add_cancel L, L.add_comm] at h2
      exact h2
    have hDW : L.D (wronskianSq L R P) = L.zero := by
      unfold wronskianSq
      rw [L.D_add, D_sub, L.D_mul (L.D P) (L.D P),
          D_const_mul L (D_two L), L.D_mul P (L.D (L.D P)),
          D_const_mul L (D_four L), L.D_mul R (L.mul P P), L.D_mul P P]
      rw [L.mul_comm (L.D (L.D P)) (L.D P), ← two_mul_eq_add L, L.mul_add (twoF L)]
      have hcancel1 : subF L (L.mul (twoF L) (L.mul (L.D P) (L.D (L.D P))))
                             (L.add (L.mul (twoF L) (L.mul (L.D P) (L.D (L.D P))))
                                    (L.mul (twoF L) (L.mul P (L.D (L.D (L.D P)))))) =
                      L.neg (L.mul (twoF L) (L.mul P (L.D (L.D (L.D P))))) := by
        unfold subF; rw [neg_add_distrib, ← L.add_assoc, L.add_neg, L.zero_add]
      rw [hcancel1, hP3, L.mul_add P, L.mul_add (twoF L)]
      -- Match the positive term 4 * (R' * P^2 + R * (2 P' P)) with 2 * P * (4 R P' + 2 R' P)
      have hpos : L.mul (fourF L) (L.add (L.mul (L.D R) (L.mul P P))
                    (L.mul R (L.add (L.mul (L.D P) P) (L.mul P (L.D P))))) =
                  L.add (L.mul (twoF L) (L.mul P (L.mul (fourF L) (L.mul R (L.D P)))))
                        (L.mul (twoF L) (L.mul P (L.mul (twoF L) (L.mul (L.D R) P)))) := by
        rw [L.mul_comm (L.D P) P, ← two_mul_eq_add L, L.mul_add (fourF L), L.add_comm]
        congr 1
        · rw [mul_left_comm L R (twoF L), mul_left_comm L (fourF L) (twoF L)]
          congr 1
          rw [mul_left_comm L R P, mul_left_comm L (fourF L) P]
        · unfold fourF
          rw [L.mul_assoc (twoF L) (twoF L), mul_left_comm L (L.D R) P,
              mul_left_comm L (twoF L) P]
      rw [hpos, neg_add]
    refine ⟨hDW, ?_⟩
    -- Unified helper for w = (P' + W) / (2 P)
    have hric : ∀ W : L.F, P ≠ L.zero → L.mul W W = wronskianSq L R P → L.D W = L.zero →
        IsRiccatiSol L R (divF L (L.add (L.D P) W) (L.mul (twoF L) P)) := by
      intro W hP0 hWsq hDW0
      unfold IsRiccatiSol
      have h2P0 : L.mul (twoF L) P ≠ L.zero := mul_ne_zero L L.two_ne_zero hP0
      have h4P20 : L.mul (L.mul (twoF L) P) (L.mul (twoF L) P) ≠ L.zero :=
        mul_ne_zero L h2P0 h2P0
      apply mul_left_cancel L h4P20
      rw [L.mul_add, D_div_mul L (L.add (L.D P) W) h2P0]
      rw [L.D_add, hDW0, add_zero, D_const_mul L (D_two L)]
      have hsq_term : L.mul (L.mul (L.mul (twoF L) P) (L.mul (twoF L) P))
          (L.mul (divF L (L.add (L.D P) W) (L.mul (twoF L) P))
                 (divF L (L.add (L.D P) W) (L.mul (twoF L) P))) =
          L.mul (L.add (L.D P) W) (L.add (L.D P) W) := by
        let d := L.mul (twoF L) P
        let n := L.add (L.D P) W
        change L.mul (L.mul d d) (L.mul (divF L n d) (divF L n d)) = L.mul n n
        rw [L.mul_assoc d d, mul_left_comm L d (divF L n d),
            L.mul_comm (divF L n d) (L.mul d _),
            mul_div_cancel L h2P0, L.mul_comm d, L.mul_assoc,
            L.mul_comm (divF L n d) d, mul_div_cancel L h2P0]
      rw [hsq_term]
      have hlhs : L.add (subF L (L.mul (L.D (L.D P)) (L.mul (twoF L) P))
                                (L.mul (L.add (L.D P) W) (L.mul (twoF L) (L.D P))))
                        (L.mul (L.add (L.D P) W) (L.add (L.D P) W)) =
                  L.mul (fourF L) (L.mul R (L.mul P P)) := by
        rw [L.mul_add (L.add (L.D P) W) (L.D P) W,
            add_mul L (L.D P) W (L.D P), add_mul L (L.D P) W W, hWsq]
        have hcross : L.add (L.mul W (L.D P)) (L.mul (L.D P) W) =
                      L.mul (twoF L) (L.mul W (L.D P)) := by
          rw [L.mul_comm (L.D P) W, two_mul_eq_add L]
        have hsub2 : L.mul (L.add (L.D P) W) (L.mul (twoF L) (L.D P)) =
                     L.add (L.mul (twoF L) (L.mul (L.D P) (L.D P)))
                           (L.mul (twoF L) (L.mul W (L.D P))) := by
          rw [add_mul, mul_left_comm L (L.D P) (twoF L), mul_left_comm L W (twoF L)]
        have h2PP'' : L.mul (L.D (L.D P)) (L.mul (twoF L) P) =
                      L.mul (twoF L) (L.mul P (L.D (L.D P))) := by
          rw [L.mul_comm (L.D (L.D P)), L.mul_assoc, L.mul_comm P]
        rw [hsub2, h2PP'']
        -- Expand everything into terms A = 2 P P'', B = (P')^2, C = 2 W P', Q = 4 R P^2
        let A := L.mul (twoF L) (L.mul P (L.D (L.D P)))
        let B := L.mul (L.D P) (L.D P)
        let C := L.mul (twoF L) (L.mul W (L.D P))
        let T := L.mul (fourF L) (L.mul R (L.mul P P))
        have hquad : L.add (L.add B (L.mul W (L.D P))) (L.add (L.mul (L.D P) W) (wronskianSq L R P)) =
                     L.add (L.add B C) (L.add (subF L B A) T) := by
          rw [L.add_assoc B, ← L.add_assoc (L.mul W (L.D P)), hcross, ← L.add_assoc B C]
          rfl
        change L.add (subF L A (L.add (L.mul (twoF L) B) C))
                     (L.add (L.add B (L.mul W (L.D P))) (L.add (L.mul (L.D P) W) (wronskianSq L R P))) = T
        rw [hquad, two_mul_eq_add L B]
        unfold subF
        rw [neg_add_distrib, neg_add_distrib]
        -- Goal: (A + ((-B + -B) + -C)) + ((B + C) + ((B + -A) + T)) = T
        calc L.add (L.add A (L.add (L.add (L.neg B) (L.neg B)) (L.neg C)))
                   (L.add (L.add B C) (L.add (L.add B (L.neg A)) T))
            = L.add (L.add (L.add A (L.neg A))
                           (L.add (L.add (L.add (L.neg B) B) (L.add (L.neg B) B))
                                  (L.add (L.neg C) C))) T := by
              rw [← L.add_assoc (L.add B C) (L.add B (L.neg A)) T, ← L.add_assoc _ _ T]
              congr 1
              have h1 : L.add (L.add (L.add (L.neg B) (L.neg B)) (L.neg C)) (L.add B C) =
                        L.add (L.add (L.neg B) (L.add (L.neg B) B)) (L.add (L.neg C) C) := by
                rw [L.add_assoc (L.add (L.neg B) (L.neg B)) (L.neg C),
                    add_left_comm L (L.neg C) B, ← L.add_assoc (L.add (L.neg B) (L.neg B)) B,
                    L.add_assoc (L.neg B) (L.neg B) B]
              rw [L.add_assoc A, ← L.add_assoc (L.add (L.add (L.neg B) (L.neg B)) (L.neg C)) (L.add B C),
                  h1, L.add_assoc (L.add (L.neg B) (L.add (L.neg B) B)) (L.add (L.neg C) C),
                  L.add_comm (L.add (L.neg C) C) (L.add B (L.neg A)),
                  ← L.add_assoc (L.add (L.neg B) (L.add (L.neg B) B)),
                  ← L.add_assoc A _ (L.add (L.neg C) C)]
              have h2 : L.add (L.add (L.neg B) (L.add (L.neg B) B)) (L.add B (L.neg A)) =
                        L.add (L.neg A) (L.add (L.add (L.neg B) B) (L.add (L.neg B) B)) := by
                rw [← L.add_assoc _ B (L.neg A), L.add_comm _ (L.neg A)]
                congr 1
                rw [L.add_assoc (L.neg B), L.add_comm (L.add (L.neg B) B) B, ← L.add_assoc (L.neg B) B]
              rw [h2, ← L.add_assoc A (L.neg A), L.add_assoc (L.add A (L.neg A))]
          _ = T := by
              rw [L.add_neg, neg_add, neg_add, L.zero_add, L.zero_add, L.zero_add, L.zero_add]
      rw [hlhs]
      unfold fourF
      rw [L.mul_assoc (twoF L) P, mul_left_comm L P (twoF L) P, ← L.mul_assoc (twoF L) (twoF L),
          L.mul_comm R (L.mul P P), ← L.mul_assoc]
    intro W hP0 hWsq hDW0
    refine ⟨hric W hP0 hWsq hDW0, ?_⟩
    have hnegWsq : L.mul (L.neg W) (L.neg W) = wronskianSq L R P := by
      rw [neg_mul_neg]; exact hWsq
    have hDnegW : L.D (L.neg W) = L.zero := by rw [D_neg, hDW0, neg_zero]
    exact hric (L.neg W) hP0 hnegWsq hDnegW

/-! ## Section 3: Part 3 (Quadratic Algebraic Curve Extension `K[y]/(y^2 - g)`) -/

private def qInv (K : DiffField) (g : K.F) (u : K.F × K.F) : K.F × K.F :=
  let d := subF K (K.mul u.1 u.1) (K.mul g (K.mul u.2 u.2))
  (divF K u.1 d, divF K (K.neg u.2) d)

private theorem qNorm_ne_zero (K : DiffField) (g : K.F)
    (hnsq : ∀ s : K.F, K.mul s s ≠ g) {u : K.F × K.F} (hu : u ≠ (K.zero, K.zero)) :
    subF K (K.mul u.1 u.1) (K.mul g (K.mul u.2 u.2)) ≠ K.zero := by
  intro h0
  have heq := (sub_eq_zero_iff K _ _).mp h0
  -- Case split on whether u.2 = 0 (constructively via contradiction? Wait: we only need a contradiction!)
  have hu2 : u.2 ≠ K.zero := by
    intro h2
    rw [h2, mul_zero, mul_zero] at heq
    have hu1 : u.1 = K.zero := by
      -- If u.1 ≠ 0 then u.1 * u.1 ≠ 0
      -- Use hu directly!
      exfalso
      have h1ne : u.1 ≠ K.zero := fun h1 => hu (Prod.ext h1 h2)
      exact mul_ne_zero K h1ne h1ne heq
    exact hu (Prod.ext hu1 h2)
  apply hnsq (divF K u.1 u.2)
  apply mul_left_cancel K (mul_ne_zero K hu2 hu2)
  have hlhs : K.mul (K.mul u.2 u.2) (K.mul (divF K u.1 u.2) (divF K u.1 u.2)) = K.mul u.1 u.1 := by
    rw [K.mul_assoc u.2 u.2, mul_left_comm K u.2 (divF K u.1 u.2),
        K.mul_comm (divF K u.1 u.2) (K.mul u.2 _),
        mul_div_cancel K hu2, K.mul_comm u.2, K.mul_assoc,
        K.mul_comm (divF K u.1 u.2) u.2, mul_div_cancel K hu2]
  rw [hlhs, heq, K.mul_comm]

private def quadDiffField (K : DiffField) (g : K.F)
    (hg0 : g ≠ K.zero) (hnsq : ∀ s : K.F, K.mul s s ≠ g) : DiffField where
  F := K.F × K.F
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add := qAdd K
  neg := qNeg K
  mul := qMul K g
  inv := qInv K g
  D := qDeriv K g
  add_assoc := fun a b c => Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
  add_comm := fun a b => Prod.ext (K.add_comm _ _) (K.add_comm _ _)
  zero_add := fun a => Prod.ext (K.zero_add _) (K.zero_add _)
  add_neg := fun a => Prod.ext (K.add_neg _) (K.add_neg _)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · dsimp only [qMul]
      rw [add_mul, add_mul, K.mul_add, K.mul_add, K.mul_add, K.mul_add]
      have t1 : K.mul (K.mul a.1 b.1) c.1 = K.mul a.1 (K.mul b.1 c.1) := K.mul_assoc _ _ _
      have t2 : K.mul (K.mul g (K.mul a.2 b.2)) c.1 = K.mul g (K.mul a.2 (K.mul b.2 c.1)) := by
        rw [K.mul_assoc, K.mul_assoc]
      have t3 : K.mul g (K.mul (K.mul a.1 b.2) c.2) = K.mul a.1 (K.mul g (K.mul b.2 c.2)) := by
        rw [K.mul_assoc, mul_left_comm K g a.1]
      have t4 : K.mul g (K.mul (K.mul a.2 b.1) c.2) = K.mul g (K.mul a.2 (K.mul b.1 c.2)) := by
        rw [K.mul_assoc]
      rw [t1, t2, t3, t4, K.add_assoc, K.add_assoc]
      congr 1
      rw [add_left_comm K (K.mul g (K.mul a.2 (K.mul b.2 c.1))) (K.mul a.1 (K.mul g (K.mul b.2 c.2)))]
      congr 1
      rw [K.add_comm]
    · dsimp only [qMul]
      rw [add_mul, add_mul, K.mul_add, K.mul_add]
      have t1 : K.mul (K.mul a.1 b.1) c.2 = K.mul a.1 (K.mul b.1 c.2) := K.mul_assoc _ _ _
      have t2 : K.mul (K.mul g (K.mul a.2 b.2)) c.2 = K.mul a.2 (K.mul g (K.mul b.2 c.2)) := by
        rw [K.mul_assoc, K.mul_assoc, mul_left_comm K g a.2]
      have t3 : K.mul (K.mul a.1 b.2) c.1 = K.mul a.1 (K.mul b.2 c.1) := K.mul_assoc _ _ _
      have t4 : K.mul (K.mul a.2 b.1) c.1 = K.mul a.2 (K.mul b.1 c.1) := K.mul_assoc _ _ _
      rw [t1, t2, t3, t4, K.add_assoc, K.add_assoc]
      congr 1
      rw [add_left_comm K (K.mul a.2 (K.mul g (K.mul b.2 c.2))) (K.mul a.1 (K.mul b.2 c.1))]
      congr 1
      rw [K.add_comm]
  mul_comm := fun a b => by
    apply Prod.ext
    · dsimp only [qMul]; rw [K.mul_comm a.1 b.1, K.mul_comm a.2 b.2]
    · dsimp only [qMul]; rw [K.mul_comm a.1 b.2, K.mul_comm a.2 b.1, K.add_comm]
  one_mul := fun a => by
    apply Prod.ext
    · dsimp only [qMul]; rw [K.one_mul, zero_mul, mul_zero, add_zero]
    · dsimp only [qMul]; rw [K.one_mul, zero_mul, add_zero]
  mul_add := fun a b c => by
    apply Prod.ext
    · dsimp only [qMul, qAdd]
      rw [K.mul_add, K.mul_add, K.mul_add, K.add_assoc,
          add_left_comm K (K.mul a.1 c.1) (K.mul g (K.mul a.2 b.2)), ← K.add_assoc]
    · dsimp only [qMul, qAdd]
      rw [K.mul_add, K.mul_add, K.add_assoc,
          add_left_comm K (K.mul a.1 c.2) (K.mul a.2 b.1), ← K.add_assoc]
  mul_inv := fun a ha => by
    have hd : subF K (K.mul a.1 a.1) (K.mul g (K.mul a.2 a.2)) ≠ K.zero :=
      qNorm_ne_zero K g hnsq ha
    let d := subF K (K.mul a.1 a.1) (K.mul g (K.mul a.2 a.2))
    apply Prod.ext
    · dsimp only [qMul, qInv, divF]
      rw [← K.mul_assoc a.1 a.1, neg_mul K a.2, mul_neg, mul_neg, ← K.mul_assoc a.2 a.2,
          ← K.mul_assoc g (K.mul a.2 a.2), ← neg_mul, ← add_mul]
      exact K.mul_inv d hd
    · dsimp only [qMul, qInv, divF]
      rw [neg_mul K a.2, mul_neg, ← K.mul_assoc a.1 a.2, ← K.mul_assoc a.2 a.1, K.mul_comm a.2 a.1,
          ← neg_mul, ← add_mul, neg_add, zero_mul]
  one_ne_zero := fun h => K.one_ne_zero (congrArg Prod.fst h)
  two_ne_zero := fun h => K.two_ne_zero (congrArg Prod.fst h)
  D_add := fun a b => by
    apply Prod.ext
    · dsimp only [qDeriv, qAdd]; exact K.D_add a.1 b.1
    · dsimp only [qDeriv, qAdd]
      rw [K.D_add, K.mul_add, K.add_assoc,
          add_left_comm K (K.D b.2) (K.mul _ a.2), ← K.add_assoc]
  D_mul := fun a b => by
    let α := divF K (K.D g) (K.mul (twoF K) g)
    have h2g : K.mul (twoF K) g ≠ K.zero := mul_ne_zero K K.two_ne_zero hg0
    have h2ga : K.mul g (K.add α α) = K.D g := by
      rw [← two_mul_eq_add K α, mul_left_comm K g (twoF K), ← K.mul_assoc]
      exact mul_div_cancel K h2g (K.D g)
    apply Prod.ext
    · dsimp only [qDeriv, qMul]
      rw [K.D_add, K.D_mul, K.D_mul, K.D_mul, K.mul_add, K.mul_add, K.mul_add, add_mul,
          K.mul_add g]
      have hα_sum : K.add (K.mul g (K.mul (K.mul α a.2) b.2))
                          (K.mul g (K.mul a.2 (K.mul α b.2))) =
                    K.mul (K.D g) (K.mul a.2 b.2) := by
        rw [← K.mul_add g, K.mul_assoc α a.2 b.2, mul_left_comm K a.2 α b.2,
            ← add_mul K α α, ← K.mul_assoc g, h2ga]
      let t1 := K.mul (K.D a.1) b.1
      let t2 := K.mul a.1 (K.D b.1)
      let t3 := K.mul (K.D g) (K.mul a.2 b.2)
      let t4 := K.mul g (K.mul (K.D a.2) b.2)
      let t5 := K.mul g (K.mul a.2 (K.D b.2))
      let s1 := K.mul g (K.mul (K.mul α a.2) b.2)
      let s2 := K.mul g (K.mul a.2 (K.mul α b.2))
      change K.add (K.add t1 t2) (K.add t3 (K.add t4 t5)) =
             K.add (K.add t1 (K.add t4 s1)) (K.add t2 (K.add t5 s2))
      rw [K.add_assoc t1 t2, K.add_assoc t1 (K.add t4 s1)]
      congr 1
      rw [K.add_assoc t4 s1, add_left_comm K s1 t2, add_left_comm K t4 t2]
      congr 1
      rw [K.add_comm t5 s2, ← K.add_assoc s1 s2 t5, hα_sum, add_left_comm K t4 t3]
    · dsimp only [qDeriv, qMul, qAdd]
      rw [K.D_add, K.D_mul, K.D_mul, K.mul_add, K.mul_add, add_mul]
      rw [mul_left_comm K α a.1 b.2, K.mul_assoc α a.2 b.1]
      let u1 := K.mul (K.D a.1) b.2
      let u2 := K.mul a.1 (K.D b.2)
      let u3 := K.mul (K.D a.2) b.1
      let u4 := K.mul a.2 (K.D b.1)
      let v1 := K.mul a.1 (K.mul α b.2)
      let v2 := K.mul α (K.mul a.2 b.1)
      change K.add (K.add (K.add u1 u2) (K.add u3 u4)) (K.add v1 v2) =
             K.add (K.add u1 (K.add u3 v2)) (K.add (K.add u2 v1) u4)
      rw [K.add_assoc u1 u2, K.add_assoc u1, K.add_assoc u1]
      congr 1
      rw [K.add_assoc u2 (K.add u3 u4), K.add_assoc u3 u4, add_left_comm K u2 u3, K.add_assoc u3 v2]
      congr 1
      rw [K.add_comm v1 v2, add_left_comm K u4 v2, add_left_comm K u2 v2]
      congr 1
      rw [K.add_comm u4 v1, ← K.add_assoc u2 v1 u4]

private theorem prove_part3 :
    ∀ (K : DiffField) (g : K.F), g ≠ K.zero → (∀ s : K.F, K.mul s s ≠ g) →
      ∃ L : DiffField,
        L.F = (K.F × K.F) ∧
        (∃ hF : L.F = (K.F × K.F),
          let cast := fun u : K.F × K.F => hF ▸ u
          cast (K.zero, K.zero) = L.zero ∧
          cast (K.one, K.zero) = L.one ∧
          (∀ u v, cast (qAdd K u v) = L.add (cast u) (cast v)) ∧
          (∀ u, cast (qNeg K u) = L.neg (cast u)) ∧
          (∀ u v, cast (qMul K g u v) = L.mul (cast u) (cast v)) ∧
          (∀ u, cast (qDeriv K g u) = L.D (cast u)) ∧
          (∀ a b r, IsODE2Sol L (cast a) (cast b) (cast r) ↔ IsCoupledODESol K g a b r)) ∧
        (∀ D' : K.F × K.F → K.F × K.F,
          (∀ u v, D' (qAdd K u v) = qAdd K (D' u) (D' v)) →
          (∀ u v, D' (qMul K g u v) = qAdd K (qMul K g (D' u) v) (qMul K g u (D' v))) →
          (∀ c, D' (c, K.zero) = (K.D c, K.zero)) →
          ∀ u, D' u = qDeriv K g u) := by
  intro K g hg0 hnsq
  let L := quadDiffField K g hg0 hnsq
  refine ⟨L, rfl, ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro a b r
    unfold IsODE2Sol IsCoupledODESol
    exact Prod.ext_iff
  · intro D' hadd hmul hbase u
    let y : K.F × K.F := (K.zero, K.one)
    have hy2 : qMul K g y y = (g, K.zero) := by
      apply Prod.ext
      · dsimp only [qMul, y]; rw [zero_mul, K.one_mul, mul_one, K.zero_add]
      · dsimp only [qMul, y]; rw [zero_mul, mul_zero, K.zero_add]
    have hDy_eq : qAdd K (qMul K g (D' y) y) (qMul K g y (D' y)) = (K.D g, K.zero) := by
      rw [← hmul y y, hy2, hbase g]
    have hDy1 : (D' y).1 = K.zero := by
      have h2 := congrArg Prod.snd hDy_eq
      dsimp only [qAdd, qMul, y] at h2
      rw [mul_one, mul_zero, add_zero, zero_mul, K.one_mul, K.zero_add, ← two_mul_eq_add K] at h2
      have h2ne : twoF K ≠ K.zero := K.two_ne_zero
      apply mul_left_cancel K h2ne
      rw [h2, mul_zero]
    have hDy2 : (D' y).2 = divF K (K.D g) (K.mul (twoF K) g) := by
      have h1 := congrArg Prod.fst hDy_eq
      dsimp only [qAdd, qMul, y] at h1
      rw [mul_zero, K.zero_add, mul_one, zero_mul, K.zero_add, K.one_mul, ← two_mul_eq_add K,
          ← K.mul_assoc] at h1
      have h2g : K.mul (twoF K) g ≠ K.zero := mul_ne_zero K K.two_ne_zero hg0
      apply mul_left_cancel K h2g
      rw [h1, mul_div_cancel K h2g]
    have hu_split : u = qAdd K (u.1, K.zero) (qMul K g (u.2, K.zero) y) := by
      apply Prod.ext
      · dsimp only [qAdd, qMul, y]; rw [mul_zero, zero_mul, mul_zero, K.zero_add, add_zero]
      · dsimp only [qAdd, qMul, y]; rw [mul_one, zero_mul, add_zero, K.zero_add]
    have hstep : D' u = qAdd K (K.D u.1, K.zero)
        (qAdd K (qMul K g (K.D u.2, K.zero) y) (qMul K g (u.2, K.zero) (D' y))) := by
      have h0 : D' u = D' (qAdd K (u.1, K.zero) (qMul K g (u.2, K.zero) y)) := congrArg D' hu_split
      rw [h0, hadd, hbase u.1, hmul (u.2, K.zero) y, hbase u.2]
    rw [hstep]
    apply Prod.ext
    · dsimp only [qAdd, qMul, qDeriv, y]
      rw [hDy1, mul_zero, zero_mul, mul_zero, K.zero_add, mul_zero, zero_mul, mul_zero,
          K.zero_add, K.zero_add, add_zero]
    · dsimp only [qAdd, qMul, qDeriv, y]
      rw [hDy1, hDy2]
      simp only [mul_one, add_zero, mul_zero, K.zero_add]
      rw [K.mul_comm u.2]

/-! ## Section 4: Concrete Rational Function Field `Q(x)` and Part 4 Algebraic Witnesses -/

private abbrev PolyZ := List Int

private def getC (p : PolyZ) (k : Nat) : Int :=
  p.getD k 0

private def polyTrim : PolyZ → PolyZ
  | [] => []
  | a :: as =>
    let t := polyTrim as
    if t = [] ∧ a = 0 then [] else a :: t

private def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

private def polyNeg (p : PolyZ) : PolyZ :=
  p.map (fun a => -a)

private def polyScale (c : Int) (p : PolyZ) : PolyZ :=
  p.map (fun a => c * a)

private def polyMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

private def polyDerivAux (k : Nat) : PolyZ → PolyZ
  | [] => []
  | a :: ps => ((k : Int) * a) :: polyDerivAux (k + 1) ps

private def polyDeriv : PolyZ → PolyZ
  | [] => []
  | _ :: ps => polyDerivAux 1 ps

private theorem getC_nil (k : Nat) : getC [] k = 0 := rfl

private theorem getC_cons_zero (a : Int) (ps : PolyZ) : getC (a :: ps) 0 = a := rfl

private theorem getC_cons_succ (a : Int) (ps : PolyZ) (k : Nat) :
    getC (a :: ps) (k + 1) = getC ps k := rfl

private theorem getC_of_ge (p : PolyZ) (k : Nat) (h : p.length ≤ k) : getC p k = 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a ps ih =>
    cases k with
    | zero => simp at h
    | succ k' => exact ih k' (by simp at h; omega)

private theorem getC_polyTrim (p : PolyZ) (k : Nat) : getC (polyTrim p) k = getC p k := by
  induction p generalizing k with
  | nil => rfl
  | cons a ps ih =>
    unfold polyTrim
    dsimp only
    if h : polyTrim ps = [] ∧ a = 0 then
      rw [if_pos h]
      cases k with
      | zero => exact h.2.symm
      | succ k' =>
        have := ih k'
        rw [h.1] at this
        exact this
    else
      rw [if_neg h]
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

private theorem polyTrim_eq_nil_iff (p : PolyZ) : polyTrim p = [] ↔ ∀ k, getC p k = 0 := by
  constructor
  · intro h k
    rw [← getC_polyTrim, h]; rfl
  · intro h
    induction p with
    | nil => rfl
    | cons a ps ih =>
      have ha : a = 0 := h 0
      have hps : polyTrim ps = [] := ih (fun k => h (k + 1))
      unfold polyTrim
      dsimp only
      rw [if_pos ⟨hps, ha⟩]

private theorem polyTrim_eq_iff (p q : PolyZ) :
    polyTrim p = polyTrim q ↔ ∀ k, getC p k = getC q k := by
  constructor
  · intro h k
    rw [← getC_polyTrim p k, ← getC_polyTrim q k, h]
  · intro h
    induction p generalizing q with
    | nil =>
      exact (polyTrim_eq_nil_iff q).mpr (fun k => (h k).symm) |>.symm
    | cons a ps ih =>
      cases q with
      | nil =>
        exact (polyTrim_eq_nil_iff (a :: ps)).mpr h
      | cons b qs =>
        have hab : a = b := h 0
        have htail : polyTrim ps = polyTrim qs := ih qs (fun k => h (k + 1))
        unfold polyTrim
        dsimp only
        rw [hab, htail]

private theorem getC_polyAdd (p q : PolyZ) (k : Nat) :
    getC (polyAdd p q) k = getC p k + getC q k := by
  induction p generalizing q k with
  | nil => simp [polyAdd, getC_nil]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, getC_nil]
    | cons b qs =>
      cases k with
      | zero => rfl
      | succ k' => exact ih qs k'

private theorem getC_polyNeg (p : PolyZ) (k : Nat) :
    getC (polyNeg p) k = -(getC p k) := by
  induction p generalizing k with
  | nil => rfl
  | cons a ps ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem getC_polyScale (c : Int) (p : PolyZ) (k : Nat) :
    getC (polyScale c p) k = c * getC p k := by
  induction p generalizing k with
  | nil => simp [polyScale, getC_nil]
  | cons a ps ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

private theorem sumNat_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

private theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

private theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun i => c * f i) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp only [sumNat, ih, Int.mul_add]


private theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

private theorem sumNat_shift (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    change sumNat (n + 1) f + f (n + 1) = f 0 + (sumNat n (fun i => f (i + 1)) + f (n + 1))
    rw [ih]
    omega

private theorem sumNat_rev (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) (fun i => f (n - i)) = sumNat (n + 1) f := by
  induction n generalizing f with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat_shift (n + 1) (fun i => f (n + 1 - i))]
    have h0 : n + 1 - 0 = n + 1 := by omega
    rw [h0]
    have hrest : sumNat (n + 1) (fun i => f (n + 1 - (i + 1))) =
                 sumNat (n + 1) (fun i => f (n - i)) := by
      apply sumNat_congr
      intro i _
      have : n + 1 - (i + 1) = n - i := by omega
      rw [this]
    rw [hrest, ih f]
    simp only [sumNat]
    omega

private theorem getC_polyMul (p q : PolyZ) (k : Nat) :
    getC (polyMul p q) k = sumNat (k + 1) (fun i => getC p i * getC q (k - i)) := by
  induction p generalizing k with
  | nil =>
    simp only [polyMul, getC_nil]
    have h0 : sumNat (k + 1) (fun i => 0 * getC q (k - i)) =
              sumNat (k + 1) (fun _ => 0) :=
      sumNat_congr (fun _ _ => Int.zero_mul _)
    rw [h0, sumNat_zero]
  | cons a ps ih =>
    unfold polyMul
    rw [getC_polyAdd, getC_polyScale]
    cases k with
    | zero => simp [sumNat, getC_cons_zero]
    | succ k' =>
      rw [getC_cons_succ, ih k', sumNat_shift (k' + 1)]
      have h0 : getC (a :: ps) 0 * getC q (k' + 1 - 0) = a * getC q (k' + 1) := rfl
      rw [h0]
      congr 1
      apply sumNat_congr
      intro i _
      have : k' + 1 - (i + 1) = k' - i := by omega
      rw [this, getC_cons_succ]

private theorem getC_polyDerivAux (m : Nat) (p : PolyZ) (k : Nat) :
    getC (polyDerivAux m p) k = ((m + k : Nat) : Int) * getC p k := by
  induction p generalizing m k with
  | nil => simp [polyDerivAux, getC_nil]
  | cons a ps ih =>
    cases k with
    | zero => simp [polyDerivAux, getC_cons_zero]
    | succ k' =>
      rw [polyDerivAux, getC_cons_succ, ih (m + 1) k', getC_cons_succ]
      have : m + 1 + k' = m + (k' + 1) := by omega
      rw [this]

private theorem getC_polyDeriv (p : PolyZ) (k : Nat) :
    getC (polyDeriv p) k = ((k + 1 : Nat) : Int) * getC p (k + 1) := by
  cases p with
  | nil => simp [polyDeriv, getC_nil]
  | cons a ps =>
    unfold polyDeriv
    rw [getC_polyDerivAux, getC_cons_succ]
    have : 1 + k = k + 1 := by omega
    rw [this]

private theorem poly_mul_comm (p q : PolyZ) :
    polyTrim (polyMul p q) = polyTrim (polyMul q p) := by
  rw [polyTrim_eq_iff]
  intro k
  rw [getC_polyMul, getC_polyMul, ← sumNat_rev k (fun i => getC p i * getC q (k - i))]
  apply sumNat_congr
  intro i hi
  have hsub : k - (k - i) = i := by omega
  rw [hsub, Int.mul_comm]

private theorem poly_mul_add (p q r : PolyZ) :
    polyTrim (polyMul p (polyAdd q r)) = polyTrim (polyAdd (polyMul p q) (polyMul p r)) := by
  rw [polyTrim_eq_iff]
  intro k
  rw [getC_polyMul, getC_polyAdd, getC_polyMul, getC_polyMul, ← sumNat_add]
  apply sumNat_congr
  intro i _
  rw [getC_polyAdd, Int.mul_add]

private theorem poly_mul_assoc (p q r : PolyZ) :
    polyTrim (polyMul (polyMul p q) r) = polyTrim (polyMul p (polyMul q r)) := by
  induction p with
  | nil => rfl
  | cons a ps ih =>
    have h1 : ∀ x y z : PolyZ, polyTrim (polyAdd x y) = polyTrim (polyAdd x z) ↔
              polyTrim y = polyTrim z := by
      intro x y z
      simp only [polyTrim_eq_iff, getC_polyAdd]
      constructor <;> intro h k <;> have := h k <;> omega
    -- Direct induction on p using polyMul definition!
    rw [polyTrim_eq_iff]
    intro k
    have hstep : ∀ (x y : PolyZ), polyTrim x = polyTrim y →
        ∀ z k, getC (polyMul x z) k = getC (polyMul y z) k := by
      intro x y hxy z m
      rw [getC_polyMul, getC_polyMul]
      apply sumNat_congr
      intro i _
      rw [(polyTrim_eq_iff x y).mp hxy i]
    have hadd_mul : ∀ x y z : PolyZ,
        polyTrim (polyMul (polyAdd x y) z) = polyTrim (polyAdd (polyMul x z) (polyMul y z)) := by
      intro x y z
      rw [poly_mul_comm, poly_mul_add]
      rw [polyTrim_eq_iff]; intro m
      rw [getC_polyAdd, getC_polyAdd,
          (polyTrim_eq_iff _ _).mp (poly_mul_comm z x) m,
          (polyTrim_eq_iff _ _).mp (poly_mul_comm z y) m]
    have hscale_mul : ∀ (c : Int) (x z : PolyZ) (m : Nat),
        getC (polyMul (polyScale c x) z) m = c * getC (polyMul x z) m := by
      intro c x z m
      rw [getC_polyMul, getC_polyMul, ← sumNat_mul_left]
      apply sumNat_congr; intro i _; rw [getC_polyScale, Int.mul_assoc]
    have hshift_mul : ∀ (x z : PolyZ) (m : Nat),
        getC (polyMul (0 :: x) z) m = getC (0 :: polyMul x z) m := by
      intro x z m
      change getC (polyAdd (polyScale 0 z) (0 :: polyMul x z)) m = getC (0 :: polyMul x z) m
      rw [getC_polyAdd, getC_polyScale, Int.zero_mul, Int.zero_add]
    change getC (polyMul (polyAdd (polyScale a q) (0 :: polyMul ps q)) r) k =
           getC (polyAdd (polyScale a (polyMul q r)) (0 :: polyMul ps (polyMul q r))) k
    rw [(polyTrim_eq_iff _ _).mp (hadd_mul _ _ _) k, getC_polyAdd, getC_polyAdd,
        hscale_mul, getC_polyScale, hshift_mul]
    congr 1
    cases k with
    | zero => rfl
    | succ k' =>
      rw [getC_cons_succ, getC_cons_succ]
      exact (polyTrim_eq_iff _ _).mp ih k'

private theorem poly_deriv_add (p q : PolyZ) :
    polyTrim (polyDeriv (polyAdd p q)) = polyTrim (polyAdd (polyDeriv p) (polyDeriv q)) := by
  rw [polyTrim_eq_iff]
  intro k
  rw [getC_polyDeriv, getC_polyAdd, getC_polyAdd, getC_polyDeriv, getC_polyDeriv, Int.mul_add]

private theorem poly_deriv_mul (p q : PolyZ) :
    polyTrim (polyDeriv (polyMul p q)) =
    polyTrim (polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q))) := by
  rw [polyTrim_eq_iff]
  intro k
  rw [getC_polyDeriv, getC_polyMul, getC_polyAdd, getC_polyMul, getC_polyMul]
  -- Split RHS into two shifted sums of length k + 2 matching LHS
  have h1 : sumNat (k + 1) (fun i => getC (polyDeriv p) i * getC q (k - i)) =
            sumNat (k + 2) (fun j => ((j : Int) * getC p j) * getC q (k + 1 - j)) := by
    rw [sumNat_shift (k + 1)]
    have h0 : ((0 : Nat) : Int) * getC p 0 * getC q (k + 1 - 0) = 0 := by simp
    rw [h0, Int.zero_add]
    apply sumNat_congr
    intro i _
    rw [getC_polyDeriv]
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub]
  have h2 : sumNat (k + 1) (fun i => getC p i * getC (polyDeriv q) (k - i)) =
            sumNat (k + 2) (fun j => getC p j * (((k + 1 - j : Nat) : Int) * getC q (k + 1 - j))) := by
    change sumNat (k + 1) (fun i => getC p i * getC (polyDeriv q) (k - i)) =
           sumNat (k + 1) (fun j => getC p j * (((k + 1 - j : Nat) : Int) * getC q (k + 1 - j))) +
           getC p (k + 1) * (((k + 1 - (k + 1) : Nat) : Int) * getC q (k + 1 - (k + 1)))
    have hlast : getC p (k + 1) * (((k + 1 - (k + 1) : Nat) : Int) * getC q (k + 1 - (k + 1))) = 0 := by
      simp
    rw [hlast, Int.add_zero]
    apply sumNat_congr
    intro i hi
    rw [getC_polyDeriv]
    have hsub : k - i + 1 = k + 1 - i := by omega
    rw [hsub]
  rw [h1, h2, ← sumNat_add, ← sumNat_mul_left]
  apply sumNat_congr
  intro j hj
  have hcast : ((j : Nat) : Int) + ((k + 1 - j : Nat) : Int) = ((k + 1 : Nat) : Int) := by omega
  calc ((k + 1 : Nat) : Int) * (getC p j * getC q (k + 1 - j))
      = (((j : Nat) : Int) + ((k + 1 - j : Nat) : Int)) * (getC p j * getC q (k + 1 - j)) := by
          rw [hcast]
    _ = ((j : Nat) : Int) * (getC p j * getC q (k + 1 - j)) +
        ((k + 1 - j : Nat) : Int) * (getC p j * getC q (k + 1 - j)) := Int.add_mul _ _ _
    _ = ((j : Nat) : Int) * getC p j * getC q (k + 1 - j) +
        getC p j * (((k + 1 - j : Nat) : Int) * getC q (k + 1 - j)) := by
          rw [Int.mul_assoc, Int.mul_left_comm ((k + 1 - j : Nat) : Int)]

private theorem polyTrim_last_ne_zero (p : PolyZ) (h : polyTrim p ≠ []) :
    getC p ((polyTrim p).length - 1) ≠ 0 := by
  induction p with
  | nil => exact absurd rfl h
  | cons a ps ih =>
    unfold polyTrim at h ⊢
    dsimp only at h ⊢
    if h0 : polyTrim ps = [] ∧ a = 0 then
      rw [if_pos h0] at h
      exact absurd rfl h
    else
      rw [if_neg h0] at h ⊢
      cases hps : polyTrim ps with
      | nil =>
        have ha : a ≠ 0 := fun ha0 => h0 ⟨hps, ha0⟩
        simp [getC_cons_zero, ha]
      | cons b bs =>
        have hps_ne : polyTrim ps ≠ [] := by rw [hps]; intro hc; cases hc
        have hrec := ih hps_ne
        rw [hps] at hrec
        simp only [List.length_cons] at hrec ⊢
        have hsub1 : bs.length + 1 + 1 - 1 = bs.length + 1 := by omega
        have hsub2 : bs.length + 1 - 1 = bs.length := by omega
        rw [hsub1, getC_cons_succ]
        rw [hsub2] at hrec
        exact hrec

private theorem poly_getC_gt_deg (p : PolyZ) (k : Nat) (hk : (polyTrim p).length ≤ k) :
    getC p k = 0 := by
  rw [← getC_polyTrim]
  exact getC_of_ge (polyTrim p) k hk

private theorem poly_mul_lead (p q : PolyZ) (hp : polyTrim p ≠ []) (hq : polyTrim q ≠ []) :
    getC (polyMul p q) (((polyTrim p).length - 1) + ((polyTrim q).length - 1)) =
    getC p ((polyTrim p).length - 1) * getC q ((polyTrim q).length - 1) := by
  let dp := (polyTrim p).length - 1
  let dq := (polyTrim q).length - 1
  have hplen : (polyTrim p).length = dp + 1 := by
    cases h : polyTrim p with
    | nil => exact absurd h hp
    | cons _ _ => dsimp only [dp]; rw [h]; simp
  have hqlen : (polyTrim q).length = dq + 1 := by
    cases h : polyTrim q with
    | nil => exact absurd h hq
    | cons _ _ => dsimp only [dq]; rw [h]; simp
  rw [getC_polyMul]
  have hsingle : ∀ (n m : Nat) (f : Nat → Int), m < n →
      (∀ i, i < n → i ≠ m → f i = 0) → sumNat n f = f m := by
    intro n
    induction n with
    | zero => intro m _ hm _; omega
    | succ n ih =>
      intro m f hm hzero
      simp only [sumNat]
      if hmn : m < n then
        rw [ih m f hmn (fun i hi hne => hzero i (by omega) hne),
            hzero n (Nat.lt_succ_self n) (by omega), Int.add_zero]
      else
        have hmeq : m = n := by omega
        rw [hmeq]
        have hz : sumNat n f = 0 := by
          rw [sumNat_congr (fun i hi => hzero i (by omega) (by omega)), sumNat_zero]
        rw [hz, Int.zero_add]
  have hres := hsingle (dp + dq + 1) dp (fun i => getC p i * getC q (dp + dq - i)) (by omega) ?_
  · have hsub : dp + dq - dp = dq := by omega
    rw [hres, hsub]
  · intro i hi hne
    if hlt : i < dp then
      have hge : (polyTrim q).length ≤ dp + dq - i := by omega
      rw [poly_getC_gt_deg q (dp + dq - i) hge, Int.mul_zero]
    else
      have hge : (polyTrim p).length ≤ i := by omega
      rw [poly_getC_gt_deg p i hge, Int.zero_mul]

private theorem poly_mul_ne_zero (p q : PolyZ) (hp : polyTrim p ≠ []) (hq : polyTrim q ≠ []) :
    polyTrim (polyMul p q) ≠ [] := by
  intro h0
  have hlead := poly_mul_lead p q hp hq
  have hz : getC (polyMul p q) (((polyTrim p).length - 1) + ((polyTrim q).length - 1)) = 0 :=
    (polyTrim_eq_nil_iff _).mp h0 _
  rw [hz] at hlead
  have hp0 := polyTrim_last_ne_zero p hp
  have hq0 := polyTrim_last_ne_zero q hq
  rcases Int.mul_eq_zero.mp hlead.symm with h1 | h2
  · exact hp0 h1
  · exact hq0 h2

private theorem poly_mul_deg (p q : PolyZ) (hp : polyTrim p ≠ []) (hq : polyTrim q ≠ []) :
    (polyTrim (polyMul p q)).length - 1 =
    ((polyTrim p).length - 1) + ((polyTrim q).length - 1) := by
  let dp := (polyTrim p).length - 1
  let dq := (polyTrim q).length - 1
  have hplen : (polyTrim p).length = dp + 1 := by
    cases h : polyTrim p with
    | nil => exact absurd h hp
    | cons _ _ => dsimp only [dp]; rw [h]; simp
  have hqlen : (polyTrim q).length = dq + 1 := by
    cases h : polyTrim q with
    | nil => exact absurd h hq
    | cons _ _ => dsimp only [dq]; rw [h]; simp
  have hlead_ne : getC (polyMul p q) (dp + dq) ≠ 0 := by
    rw [poly_mul_lead p q hp hq]
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact polyTrim_last_ne_zero p hp h1
    · exact polyTrim_last_ne_zero q hq h2
  have hge : dp + dq + 1 ≤ (polyTrim (polyMul p q)).length := by
    if hlt : (polyTrim (polyMul p q)).length ≤ dp + dq then
      exact absurd (poly_getC_gt_deg (polyMul p q) (dp + dq) hlt) hlead_ne
    else
      omega
  have hle : (polyTrim (polyMul p q)).length ≤ dp + dq + 1 := by
    have hgt0 : ∀ k, dp + dq + 1 ≤ k → getC (polyMul p q) k = 0 := by
      intro k hk
      rw [getC_polyMul]
      rw [sumNat_congr (fun i _ => ?_), sumNat_zero]
      if hi : i ≤ dp then
        have hqge : (polyTrim q).length ≤ k - i := by omega
        rw [poly_getC_gt_deg q (k - i) hqge, Int.mul_zero]
      else
        have hpge : (polyTrim p).length ≤ i := by omega
        rw [poly_getC_gt_deg p i hpge, Int.zero_mul]
    have hne := poly_mul_ne_zero p q hp hq
    have hlast := polyTrim_last_ne_zero (polyMul p q) hne
    if hgt : dp + dq + 1 ≤ (polyTrim (polyMul p q)).length - 1 then
      exact absurd (hgt0 _ hgt) hlast
    else
      omega
  omega

private theorem poly_mul_cancel_right {p q r : PolyZ} (hr : polyTrim r ≠ [])
    (h : polyTrim (polyMul p r) = polyTrim (polyMul q r)) :
    polyTrim p = polyTrim q := by
  have hsub0 : polyTrim (polyMul (polyAdd p (polyNeg q)) r) = [] := by
    rw [polyTrim_eq_nil_iff]
    intro k
    have hadd : getC (polyMul (polyAdd p (polyNeg q)) r) k =
                getC (polyMul p r) k - getC (polyMul q r) k := by
      rw [getC_polyMul, getC_polyMul, getC_polyMul]
      have hneg : -(sumNat (k + 1) (fun i => getC q i * getC r (k - i))) =
                  sumNat (k + 1) (fun i => (-(getC q i)) * getC r (k - i)) := by
        have h1 : sumNat (k + 1) (fun i => (-(getC q i)) * getC r (k - i)) =
                  sumNat (k + 1) (fun i => (-1) * (getC q i * getC r (k - i))) := by
          apply sumNat_congr; intro i _; rw [Int.neg_mul, Int.neg_mul, Int.one_mul]
        rw [h1, sumNat_mul_left, Int.neg_mul, Int.one_mul]
      have hsub_eq : sumNat (k + 1) (fun i => getC p i * getC r (k - i)) -
                     sumNat (k + 1) (fun i => getC q i * getC r (k - i)) =
                     sumNat (k + 1) (fun i => getC p i * getC r (k - i)) +
                     -(sumNat (k + 1) (fun i => getC q i * getC r (k - i))) := by omega
      rw [hsub_eq, hneg, ← sumNat_add]
      apply sumNat_congr
      intro i _
      rw [getC_polyAdd, getC_polyNeg, Int.add_mul]
    rw [hadd, (polyTrim_eq_iff _ _).mp h k]
    omega
  have hpq : polyTrim (polyAdd p (polyNeg q)) = [] := by
    if hne : polyTrim (polyAdd p (polyNeg q)) = [] then exact hne
    else exact absurd hsub0 (poly_mul_ne_zero _ r hne hr)
  rw [polyTrim_eq_iff]
  intro k
  have hk := (polyTrim_eq_nil_iff _).mp hpq k
  rw [getC_polyAdd, getC_polyNeg] at hk
  omega

/-! ### Field of Fractions `RatFunc` = `Q(x)` -/

private abbrev RFPair := PolyZ × { q : PolyZ // polyTrim q ≠ [] }

private def rfRel (a b : RFPair) : Prop :=
  polyTrim (polyMul a.1 b.2.1) = polyTrim (polyMul b.1 a.2.1)

private def rfSetoid : Setoid RFPair where
  r := rfRel
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun {a b c} hab hbc => by
      unfold rfRel at *
      apply poly_mul_cancel_right b.2.2
      calc polyTrim (polyMul (polyMul a.1 c.2.1) b.2.1)
          = polyTrim (polyMul a.1 (polyMul c.2.1 b.2.1)) := poly_mul_assoc _ _ _
        _ = polyTrim (polyMul a.1 (polyMul b.2.1 c.2.1)) := by
            rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyMul]
            exact sumNat_congr (fun i _ => by rw [(polyTrim_eq_iff _ _).mp (poly_mul_comm c.2.1 b.2.1) (k - i)])
        _ = polyTrim (polyMul (polyMul a.1 b.2.1) c.2.1) := (poly_mul_assoc _ _ _).symm
        _ = polyTrim (polyMul (polyMul b.1 a.2.1) c.2.1) := by
            rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyMul]
            exact sumNat_congr (fun i _ => by rw [(polyTrim_eq_iff _ _).mp hab i])
        _ = polyTrim (polyMul b.1 (polyMul a.2.1 c.2.1)) := poly_mul_assoc _ _ _
        _ = polyTrim (polyMul b.1 (polyMul c.2.1 a.2.1)) := by
            rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyMul]
            exact sumNat_congr (fun i _ => by rw [(polyTrim_eq_iff _ _).mp (poly_mul_comm a.2.1 c.2.1) (k - i)])
        _ = polyTrim (polyMul (polyMul b.1 c.2.1) a.2.1) := (poly_mul_assoc _ _ _).symm
        _ = polyTrim (polyMul (polyMul c.1 b.2.1) a.2.1) := by
            rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyMul]
            exact sumNat_congr (fun i _ => by rw [(polyTrim_eq_iff _ _).mp hbc i])
        _ = polyTrim (polyMul c.1 (polyMul b.2.1 a.2.1)) := poly_mul_assoc _ _ _
        _ = polyTrim (polyMul c.1 (polyMul a.2.1 b.2.1)) := by
            rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyMul]
            exact sumNat_congr (fun i _ => by rw [(polyTrim_eq_iff _ _).mp (poly_mul_comm b.2.1 a.2.1) (k - i)])
        _ = polyTrim (polyMul (polyMul c.1 a.2.1) b.2.1) := (poly_mul_assoc _ _ _).symm
  }

private def RatFunc : Type := Quotient rfSetoid

private theorem poly_congr_mul {p1 p2 q1 q2 : PolyZ}
    (hp : polyTrim p1 = polyTrim p2) (hq : polyTrim q1 = polyTrim q2) :
    polyTrim (polyMul p1 q1) = polyTrim (polyMul p2 q2) := by
  rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyMul]
  exact sumNat_congr (fun i _ => by rw [(polyTrim_eq_iff _ _).mp hp i, (polyTrim_eq_iff _ _).mp hq (k - i)])

private theorem poly_congr_add {p1 p2 q1 q2 : PolyZ}
    (hp : polyTrim p1 = polyTrim p2) (hq : polyTrim q1 = polyTrim q2) :
    polyTrim (polyAdd p1 q1) = polyTrim (polyAdd p2 q2) := by
  rw [polyTrim_eq_iff]; intro k; rw [getC_polyAdd, getC_polyAdd,
    (polyTrim_eq_iff _ _).mp hp k, (polyTrim_eq_iff _ _).mp hq k]

private theorem poly_congr_deriv {p1 p2 : PolyZ} (hp : polyTrim p1 = polyTrim p2) :
    polyTrim (polyDeriv p1) = polyTrim (polyDeriv p2) := by
  rw [polyTrim_eq_iff]; intro k; rw [getC_polyDeriv, getC_polyDeriv, (polyTrim_eq_iff _ _).mp hp (k + 1)]

private theorem poly_add_mul (p q r : PolyZ) :
    polyTrim (polyMul (polyAdd p q) r) = polyTrim (polyAdd (polyMul p r) (polyMul q r)) := by
  calc polyTrim (polyMul (polyAdd p q) r)
      = polyTrim (polyMul r (polyAdd p q)) := poly_mul_comm _ _
    _ = polyTrim (polyAdd (polyMul r p) (polyMul r q)) := poly_mul_add _ _ _
    _ = polyTrim (polyAdd (polyMul p r) (polyMul q r)) :=
        poly_congr_add (poly_mul_comm r p) (poly_mul_comm r q)

private theorem poly_neg_mul (p q : PolyZ) :
    polyTrim (polyMul (polyNeg p) q) = polyTrim (polyNeg (polyMul p q)) := by
  rw [polyTrim_eq_iff]; intro k; rw [getC_polyMul, getC_polyNeg, getC_polyMul]
  have h1 : sumNat (k + 1) (fun i => getC (polyNeg p) i * getC q (k - i)) =
            sumNat (k + 1) (fun i => (-1) * (getC p i * getC q (k - i))) := by
    apply sumNat_congr; intro i _; rw [getC_polyNeg, Int.neg_mul, Int.neg_mul, Int.one_mul]
  rw [h1, sumNat_mul_left, Int.neg_mul, Int.one_mul]

private theorem poly_congr_neg {p1 p2 : PolyZ} (h : polyTrim p1 = polyTrim p2) :
    polyTrim (polyNeg p1) = polyTrim (polyNeg p2) := by
  rw [polyTrim_eq_iff]; intro k
  rw [getC_polyNeg, getC_polyNeg, (polyTrim_eq_iff _ _).mp h k]

private theorem poly_mul_left_comm (p q r : PolyZ) :
    polyTrim (polyMul p (polyMul q r)) = polyTrim (polyMul q (polyMul p r)) := by
  rw [← poly_mul_assoc, poly_congr_mul (poly_mul_comm p q) rfl, poly_mul_assoc]

private theorem poly_one_mul (p : PolyZ) : polyTrim (polyMul [1] p) = polyTrim p := by
  rw [polyTrim_eq_iff]; intro m
  rw [getC_polyMul, sumNat_shift m, getC_cons_zero, Int.one_mul, Nat.sub_zero]
  have h0 : sumNat m (fun i => getC [1] (i + 1) * getC p (m - (i + 1))) = sumNat m (fun _ => 0) :=
    sumNat_congr (fun i _ => by rw [getC_cons_succ, getC_nil, Int.zero_mul])
  rw [h0, sumNat_zero, Int.add_zero]

private def rfZero : RatFunc := Quotient.mk rfSetoid ([], ⟨[1], by decide⟩)
private def rfOne : RatFunc := Quotient.mk rfSetoid ([1], ⟨[1], by decide⟩)
private def rfX : RatFunc := Quotient.mk rfSetoid ([0, 1], ⟨[1], by decide⟩)

private def rfAdd : RatFunc → RatFunc → RatFunc :=
  Quotient.lift₂
    (fun a b => Quotient.mk rfSetoid
      (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1),
       ⟨polyMul a.2.1 b.2.1, poly_mul_ne_zero a.2.1 b.2.1 a.2.2 b.2.2⟩))
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      change polyTrim (polyMul (polyAdd (polyMul a1.1 b1.2.1) (polyMul b1.1 a1.2.1)) (polyMul a2.2.1 b2.2.1)) =
             polyTrim (polyMul (polyAdd (polyMul a2.1 b2.2.1) (polyMul b2.1 a2.2.1)) (polyMul a1.2.1 b1.2.1))
      rw [poly_add_mul, poly_add_mul]
      apply poly_congr_add
      · calc polyTrim (polyMul (polyMul a1.1 b1.2.1) (polyMul a2.2.1 b2.2.1))
            = polyTrim (polyMul (polyMul a1.1 a2.2.1) (polyMul b1.2.1 b2.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm b1.2.1 a2.2.1) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
          _ = polyTrim (polyMul (polyMul a2.1 a1.2.1) (polyMul b2.2.1 b1.2.1)) :=
                poly_congr_mul ha (poly_mul_comm b1.2.1 b2.2.1)
          _ = polyTrim (polyMul (polyMul a2.1 b2.2.1) (polyMul a1.2.1 b1.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a1.2.1 b2.2.1) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
      · calc polyTrim (polyMul (polyMul b1.1 a1.2.1) (polyMul a2.2.1 b2.2.1))
            = polyTrim (polyMul (polyMul b1.1 b2.2.1) (polyMul a1.2.1 a2.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_comm a1.2.1 _),
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a2.2.1 b2.2.1) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _),
                    poly_congr_mul rfl (poly_congr_mul rfl (poly_mul_comm a2.2.1 a1.2.1)),
                    ← poly_mul_assoc]
          _ = polyTrim (polyMul (polyMul b2.1 b1.2.1) (polyMul a2.2.1 a1.2.1)) :=
                poly_congr_mul hb (poly_mul_comm a1.2.1 a2.2.1)
          _ = polyTrim (polyMul (polyMul b2.1 a2.2.1) (polyMul a1.2.1 b1.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm b1.2.1 a2.2.1) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _),
                    poly_congr_mul rfl (poly_congr_mul rfl (poly_mul_comm b1.2.1 a1.2.1)),
                    ← poly_mul_assoc])

private def rfNeg : RatFunc → RatFunc :=
  Quotient.lift
    (fun a => Quotient.mk rfSetoid (polyNeg a.1, a.2))
    (fun a1 a2 ha => by
      apply Quotient.sound
      change polyTrim (polyMul (polyNeg a1.1) a2.2.1) = polyTrim (polyMul (polyNeg a2.1) a1.2.1)
      rw [poly_neg_mul, poly_neg_mul]
      rw [polyTrim_eq_iff]; intro k; rw [getC_polyNeg, getC_polyNeg, (polyTrim_eq_iff _ _).mp ha k])

private def rfMul : RatFunc → RatFunc → RatFunc :=
  Quotient.lift₂
    (fun a b => Quotient.mk rfSetoid
      (polyMul a.1 b.1, ⟨polyMul a.2.1 b.2.1, poly_mul_ne_zero a.2.1 b.2.1 a.2.2 b.2.2⟩))
    (fun a1 b1 a2 b2 ha hb => by
      apply Quotient.sound
      change polyTrim (polyMul (polyMul a1.1 b1.1) (polyMul a2.2.1 b2.2.1)) =
             polyTrim (polyMul (polyMul a2.1 b2.1) (polyMul a1.2.1 b1.2.1))
      calc polyTrim (polyMul (polyMul a1.1 b1.1) (polyMul a2.2.1 b2.2.1))
          = polyTrim (polyMul (polyMul a1.1 a2.2.1) (polyMul b1.1 b2.2.1)) := by
              rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                  poly_congr_mul rfl (poly_congr_mul (poly_mul_comm b1.1 a2.2.1) rfl),
                  poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
        _ = polyTrim (polyMul (polyMul a2.1 a1.2.1) (polyMul b2.1 b1.2.1)) :=
              poly_congr_mul ha hb
        _ = polyTrim (polyMul (polyMul a2.1 b2.1) (polyMul a1.2.1 b1.2.1)) := by
              rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                  poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a1.2.1 b2.1) rfl),
                  poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc])

private def rfInv : RatFunc → RatFunc :=
  Quotient.lift
    (fun a => if h : polyTrim a.1 = [] then rfZero else Quotient.mk rfSetoid (a.2.1, ⟨a.1, h⟩))
    (fun a1 a2 ha => by
      have heq_zero : polyTrim a1.1 = [] ↔ polyTrim a2.1 = [] := by
        constructor
        · intro h1
          have h0 : polyTrim (polyMul a2.1 a1.2.1) = [] := by
            rw [← ha]; rw [polyTrim_eq_nil_iff]; intro k
            rw [getC_polyMul]; rw [sumNat_congr (fun i _ => by rw [(polyTrim_eq_nil_iff _).mp h1 i, Int.zero_mul]), sumNat_zero]
          if h2 : polyTrim a2.1 = [] then exact h2
          else exact absurd h0 (poly_mul_ne_zero a2.1 a1.2.1 h2 a1.2.2)
        · intro h2
          have h0 : polyTrim (polyMul a1.1 a2.2.1) = [] := by
            rw [ha]; rw [polyTrim_eq_nil_iff]; intro k
            rw [getC_polyMul]; rw [sumNat_congr (fun i _ => by rw [(polyTrim_eq_nil_iff _).mp h2 i, Int.zero_mul]), sumNat_zero]
          if h1 : polyTrim a1.1 = [] then exact h1
          else exact absurd h0 (poly_mul_ne_zero a1.1 a2.2.1 h1 a2.2.2)
      if h1 : polyTrim a1.1 = [] then
        have h2 : polyTrim a2.1 = [] := heq_zero.mp h1
        simp only [h1, h2, ↓reduceDIte]
      else
        have h2 : polyTrim a2.1 ≠ [] := fun h => h1 (heq_zero.mpr h)
        simp only [h1, h2, ↓reduceDIte]
        apply Quotient.sound
        change polyTrim (polyMul a1.2.1 a2.1) = polyTrim (polyMul a2.2.1 a1.1)
        rw [poly_mul_comm a1.2.1 a2.1, poly_mul_comm a2.2.1 a1.1]
        exact ha.symm)

private def rfD : RatFunc → RatFunc :=
  Quotient.lift
    (fun a => Quotient.mk rfSetoid
      (polyAdd (polyMul (polyDeriv a.1) a.2.1) (polyNeg (polyMul a.1 (polyDeriv a.2.1))),
       ⟨polyMul a.2.1 a.2.1, poly_mul_ne_zero a.2.1 a.2.1 a.2.2 a.2.2⟩))
    (fun a1 a2 ha => by
      apply Quotient.sound
      change polyTrim (polyMul (polyAdd (polyMul (polyDeriv a1.1) a1.2.1) (polyNeg (polyMul a1.1 (polyDeriv a1.2.1))))
                               (polyMul a2.2.1 a2.2.1)) =
             polyTrim (polyMul (polyAdd (polyMul (polyDeriv a2.1) a2.2.1) (polyNeg (polyMul a2.1 (polyDeriv a2.2.1))))
                               (polyMul a1.2.1 a1.2.1))
      -- Differentiate a1.1 * a2.2 = a2.1 * a1.2, multiply by a1.2 * a2.2, and substitute a1.1 * a2.2 = a2.1 * a1.2!
      have hd : polyTrim (polyAdd (polyMul (polyDeriv a1.1) a2.2.1) (polyMul a1.1 (polyDeriv a2.2.1))) =
                polyTrim (polyAdd (polyMul (polyDeriv a2.1) a1.2.1) (polyMul a2.1 (polyDeriv a1.2.1))) := by
        rw [← poly_deriv_mul, ← poly_deriv_mul]
        exact poly_congr_deriv ha
      -- Multiply hd by a1.2.1 * a2.2.1 and simplify using ha
      have hdm := poly_congr_mul hd (rfl : polyTrim (polyMul a1.2.1 a2.2.1) = polyTrim (polyMul a1.2.1 a2.2.1))
      rw [poly_add_mul, poly_add_mul] at hdm
      rw [poly_add_mul, poly_add_mul,
          poly_congr_add rfl (poly_neg_mul _ _),
          poly_congr_add rfl (poly_neg_mul _ _)]
      -- Show LHS - RHS = 0 via pointwise getC
      rw [polyTrim_eq_iff]
      intro k
      have hk := (polyTrim_eq_iff _ _).mp hdm k
      rw [getC_polyAdd, getC_polyAdd] at hk
      rw [getC_polyAdd, getC_polyAdd, getC_polyNeg, getC_polyNeg]
      -- Identify the four products pairwise
      have e1 : getC (polyMul (polyMul (polyDeriv a1.1) a1.2.1) (polyMul a2.2.1 a2.2.1)) k =
                getC (polyMul (polyMul (polyDeriv a1.1) a2.2.1) (polyMul a1.2.1 a2.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        rw [poly_mul_assoc, poly_mul_assoc]
        apply poly_congr_mul rfl
        rw [← poly_mul_assoc, poly_congr_mul (poly_mul_comm a1.2.1 a2.2.1) rfl, poly_mul_assoc]
      have e2 : getC (polyMul (polyMul (polyDeriv a2.1) a2.2.1) (polyMul a1.2.1 a1.2.1)) k =
                getC (polyMul (polyMul (polyDeriv a2.1) a1.2.1) (polyMul a1.2.1 a2.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        rw [poly_mul_assoc, poly_mul_assoc]
        apply poly_congr_mul rfl
        rw [← poly_mul_assoc, poly_congr_mul (poly_mul_comm a2.2.1 a1.2.1) rfl, poly_mul_assoc,
            poly_congr_mul rfl (poly_mul_comm a2.2.1 a1.2.1)]
      have e3 : getC (polyMul (polyMul a1.1 (polyDeriv a1.2.1)) (polyMul a2.2.1 a2.2.1)) k =
                getC (polyMul (polyMul a2.1 (polyDeriv a1.2.1)) (polyMul a1.2.1 a2.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        calc polyTrim (polyMul (polyMul a1.1 (polyDeriv a1.2.1)) (polyMul a2.2.1 a2.2.1))
            = polyTrim (polyMul (polyMul a1.1 a2.2.1) (polyMul (polyDeriv a1.2.1) a2.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm _ a2.2.1) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
          _ = polyTrim (polyMul (polyMul a2.1 a1.2.1) (polyMul (polyDeriv a1.2.1) a2.2.1)) :=
                poly_congr_mul ha rfl
          _ = polyTrim (polyMul (polyMul a2.1 (polyDeriv a1.2.1)) (polyMul a1.2.1 a2.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a1.2.1 _) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
      have e4 : getC (polyMul (polyMul a2.1 (polyDeriv a2.2.1)) (polyMul a1.2.1 a1.2.1)) k =
                getC (polyMul (polyMul a1.1 (polyDeriv a2.2.1)) (polyMul a1.2.1 a2.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        calc polyTrim (polyMul (polyMul a2.1 (polyDeriv a2.2.1)) (polyMul a1.2.1 a1.2.1))
            = polyTrim (polyMul (polyMul a2.1 a1.2.1) (polyMul (polyDeriv a2.2.1) a1.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm _ a1.2.1) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
          _ = polyTrim (polyMul (polyMul a1.1 a2.2.1) (polyMul (polyDeriv a2.2.1) a1.2.1)) :=
                poly_congr_mul ha.symm rfl
          _ = polyTrim (polyMul (polyMul a1.1 (polyDeriv a2.2.1)) (polyMul a1.2.1 a2.2.1)) := by
                rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
                    poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a2.2.1 _) rfl),
                    poly_congr_mul rfl (poly_mul_assoc _ _ _),
                    poly_congr_mul rfl (poly_congr_mul rfl (poly_mul_comm a2.2.1 a1.2.1)),
                    ← poly_mul_assoc]
      rw [e1, e2, e3, e4]
      omega)

private def ratFuncField : DiffField where
  F := RatFunc
  zero := rfZero
  one := rfOne
  add := rfAdd
  neg := rfNeg
  mul := rfMul
  inv := rfInv
  D := rfD
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun a b c => by
    apply Quotient.sound
    change polyTrim (polyMul (polyAdd (polyMul (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1)) c.2.1)
                                      (polyMul c.1 (polyMul a.2.1 b.2.1)))
                             (polyMul a.2.1 (polyMul b.2.1 c.2.1))) =
           polyTrim (polyMul (polyAdd (polyMul a.1 (polyMul b.2.1 c.2.1))
                                      (polyMul (polyAdd (polyMul b.1 c.2.1) (polyMul c.1 b.2.1)) a.2.1))
                             (polyMul (polyMul a.2.1 b.2.1) c.2.1))
    apply poly_congr_mul _ (poly_mul_assoc _ _ _).symm
    rw [poly_congr_add (poly_add_mul _ _ _) rfl, poly_congr_add rfl (poly_add_mul _ _ _)]
    rw [polyTrim_eq_iff]; intro k
    simp only [getC_polyAdd]
    have h1 := (polyTrim_eq_iff _ _).mp (poly_mul_assoc a.1 b.2.1 c.2.1) k
    have h2 : getC (polyMul (polyMul b.1 a.2.1) c.2.1) k = getC (polyMul (polyMul b.1 c.2.1) a.2.1) k := by
      apply (polyTrim_eq_iff _ _).mp
      rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_comm a.2.1 c.2.1), ← poly_mul_assoc]
    have h3 : getC (polyMul c.1 (polyMul a.2.1 b.2.1)) k = getC (polyMul (polyMul c.1 b.2.1) a.2.1) k := by
      apply (polyTrim_eq_iff _ _).mp
      rw [poly_congr_mul rfl (poly_mul_comm a.2.1 b.2.1), ← poly_mul_assoc]
    omega)
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun a b => by
    apply Quotient.sound
    change polyTrim (polyMul (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1)) (polyMul b.2.1 a.2.1)) =
           polyTrim (polyMul (polyAdd (polyMul b.1 a.2.1) (polyMul a.1 b.2.1)) (polyMul a.2.1 b.2.1))
    apply poly_congr_mul _ (poly_mul_comm b.2.1 a.2.1)
    rw [polyTrim_eq_iff]; intro k; simp only [getC_polyAdd]; omega)
  zero_add := fun a => Quotient.inductionOn a (fun a => by
    apply Quotient.sound
    change polyTrim (polyMul (polyAdd (polyMul [] a.2.1) (polyMul a.1 [1])) a.2.1) =
           polyTrim (polyMul a.1 (polyMul [1] a.2.1))
    rw [polyTrim_eq_iff]; intro k
    have h1 : polyTrim (polyMul [1] a.2.1) = polyTrim a.2.1 := poly_one_mul a.2.1
    have h2 : polyTrim (polyMul a.1 [1]) = polyTrim a.1 := by rw [poly_mul_comm]; exact poly_one_mul a.1
    have h3 : polyTrim (polyAdd (polyMul [] a.2.1) (polyMul a.1 [1])) = polyTrim a.1 := by
      rw [polyTrim_eq_iff]; intro m; rw [getC_polyAdd]; simp [polyMul, getC_nil, (polyTrim_eq_iff _ _).mp h2 m]
    exact (polyTrim_eq_iff _ _).mp (poly_congr_mul h3 h1.symm) k)
  add_neg := fun a => Quotient.inductionOn a (fun a => by
    apply Quotient.sound
    change polyTrim (polyMul (polyAdd (polyMul a.1 a.2.1) (polyMul (polyNeg a.1) a.2.1)) [1]) =
           polyTrim (polyMul [] (polyMul a.2.1 a.2.1))
    have h0 : polyTrim (polyAdd (polyMul a.1 a.2.1) (polyMul (polyNeg a.1) a.2.1)) = [] := by
      rw [polyTrim_eq_nil_iff]; intro k
      rw [getC_polyAdd, (polyTrim_eq_iff _ _).mp (poly_neg_mul a.1 a.2.1) k, getC_polyNeg]; omega
    rw [polyTrim_eq_iff]; intro k
    rw [getC_polyMul, getC_polyMul]
    have hs1 : sumNat (k + 1) (fun i => getC (polyAdd (polyMul a.1 a.2.1) (polyMul (polyNeg a.1) a.2.1)) i * getC [1] (k - i)) =
               sumNat (k + 1) (fun _ => 0) :=
      sumNat_congr (fun i _ => by rw [(polyTrim_eq_nil_iff _).mp h0 i, Int.zero_mul])
    have hs2 : sumNat (k + 1) (fun i => getC [] i * getC (polyMul a.2.1 a.2.1) (k - i)) =
               sumNat (k + 1) (fun _ => 0) :=
      sumNat_congr (fun i _ => by rw [getC_nil, Int.zero_mul])
    rw [hs1, hs2])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun a b c => by
    apply Quotient.sound
    change polyTrim (polyMul (polyMul (polyMul a.1 b.1) c.1) (polyMul a.2.1 (polyMul b.2.1 c.2.1))) =
           polyTrim (polyMul (polyMul a.1 (polyMul b.1 c.1)) (polyMul (polyMul a.2.1 b.2.1) c.2.1))
    exact poly_congr_mul (poly_mul_assoc _ _ _) (poly_mul_assoc _ _ _).symm)
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun a b => by
    apply Quotient.sound
    change polyTrim (polyMul (polyMul a.1 b.1) (polyMul b.2.1 a.2.1)) =
           polyTrim (polyMul (polyMul b.1 a.1) (polyMul a.2.1 b.2.1))
    exact poly_congr_mul (poly_mul_comm _ _) (poly_mul_comm _ _))
  one_mul := fun a => Quotient.inductionOn a (fun a => by
    apply Quotient.sound
    change polyTrim (polyMul (polyMul [1] a.1) a.2.1) = polyTrim (polyMul a.1 (polyMul [1] a.2.1))
    have h1 : ∀ p : PolyZ, polyTrim (polyMul [1] p) = polyTrim p := poly_one_mul
    exact poly_congr_mul (h1 a.1) (h1 a.2.1).symm)
  mul_add := fun a b c => Quotient.inductionOn₃ a b c (fun a b c => by
    apply Quotient.sound
    change polyTrim (polyMul (polyMul a.1 (polyAdd (polyMul b.1 c.2.1) (polyMul c.1 b.2.1)))
                             (polyMul (polyMul a.2.1 b.2.1) (polyMul a.2.1 c.2.1))) =
           polyTrim (polyMul (polyAdd (polyMul (polyMul a.1 b.1) (polyMul a.2.1 c.2.1))
                                      (polyMul (polyMul a.1 c.1) (polyMul a.2.1 b.2.1)))
                             (polyMul a.2.1 (polyMul b.2.1 c.2.1)))
    rw [poly_congr_mul (poly_mul_add _ _ _) rfl, poly_add_mul, poly_add_mul]
    apply poly_congr_add
    · rw [poly_congr_mul (poly_mul_assoc a.1 b.1 c.2.1).symm rfl,
          poly_mul_assoc (polyMul a.1 b.1), poly_mul_assoc (polyMul a.1 b.1)]
      apply poly_congr_mul rfl
      rw [poly_congr_mul rfl (poly_mul_comm (polyMul a.2.1 b.2.1) (polyMul a.2.1 c.2.1)),
          ← poly_mul_assoc c.2.1 (polyMul a.2.1 c.2.1),
          poly_congr_mul (poly_mul_comm c.2.1 (polyMul a.2.1 c.2.1)) rfl,
          poly_mul_assoc (polyMul a.2.1 c.2.1)]
      apply poly_congr_mul rfl
      rw [poly_mul_comm c.2.1, poly_mul_assoc a.2.1 b.2.1 c.2.1]
    · rw [poly_congr_mul (poly_mul_assoc a.1 c.1 b.2.1).symm rfl,
          poly_mul_assoc (polyMul a.1 c.1), poly_mul_assoc (polyMul a.1 c.1)]
      apply poly_congr_mul rfl
      rw [← poly_mul_assoc b.2.1 (polyMul a.2.1 b.2.1),
          poly_congr_mul (poly_mul_comm b.2.1 (polyMul a.2.1 b.2.1)) rfl,
          poly_mul_assoc (polyMul a.2.1 b.2.1)]
      apply poly_congr_mul rfl
      rw [poly_mul_comm b.2.1, poly_mul_assoc a.2.1 c.2.1 b.2.1,
          poly_congr_mul rfl (poly_mul_comm c.2.1 b.2.1)])
  mul_inv := fun a ha => Quotient.inductionOn a (fun a ha => by
    have hne : polyTrim a.1 ≠ [] := by
      intro h0
      apply ha
      apply Quotient.sound
      change polyTrim (polyMul a.1 [1]) = polyTrim (polyMul [] a.2.1)
      rw [polyTrim_eq_iff]; intro k
      rw [getC_polyMul, getC_polyMul]
      have hs1 : sumNat (k + 1) (fun i => getC a.1 i * getC [1] (k - i)) = sumNat (k + 1) (fun _ => 0) :=
        sumNat_congr (fun i _ => by rw [(polyTrim_eq_nil_iff _).mp h0 i, Int.zero_mul])
      have hs2 : sumNat (k + 1) (fun i => getC [] i * getC a.2.1 (k - i)) = sumNat (k + 1) (fun _ => 0) :=
        sumNat_congr (fun i _ => by rw [getC_nil, Int.zero_mul])
      rw [hs1, hs2]
    change rfMul (Quotient.mk rfSetoid a)
                 (if h : polyTrim a.1 = [] then rfZero else Quotient.mk rfSetoid (a.2.1, ⟨a.1, h⟩)) = rfOne
    simp only [hne, ↓reduceDIte]
    apply Quotient.sound
    change polyTrim (polyMul (polyMul a.1 a.2.1) [1]) = polyTrim (polyMul [1] (polyMul a.2.1 a.1))
    rw [poly_mul_comm (polyMul a.1 a.2.1) [1]]
    exact poly_congr_mul rfl (poly_mul_comm a.1 a.2.1)) ha
  one_ne_zero := by
    intro h
    have hr := Quotient.exact h
    have h0 := (polyTrim_eq_iff _ _).mp hr 0
    have hl : getC (polyMul [1] [1]) 0 = 1 := rfl
    have hr0 : getC (polyMul [] [1]) 0 = 0 := rfl
    change getC (polyMul [1] [1]) 0 = getC (polyMul [] [1]) 0 at h0
    omega
  two_ne_zero := by
    intro h
    have hr := Quotient.exact h
    have h0 := (polyTrim_eq_iff _ _).mp hr 0
    change getC (polyMul (polyAdd (polyMul [1] [1]) (polyMul [1] [1])) [1]) 0 =
           getC (polyMul [] (polyMul [1] [1])) 0 at h0
    have hl : getC (polyMul (polyAdd (polyMul [1] [1]) (polyMul [1] [1])) [1]) 0 = 2 := rfl
    have hr0 : getC (polyMul [] (polyMul [1] [1])) 0 = 0 := rfl
    omega
  D_add := fun a b => Quotient.inductionOn₂ a b (fun a b => by
    apply Quotient.sound
    -- D(a/b + c/d) = D(a/b) + D(c/d): direct polynomial identity via getC
    change polyTrim (polyMul
             (polyAdd (polyMul (polyDeriv (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1)))
                               (polyMul a.2.1 b.2.1))
                      (polyNeg (polyMul (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1))
                                        (polyDeriv (polyMul a.2.1 b.2.1)))))
             (polyMul (polyMul a.2.1 a.2.1) (polyMul b.2.1 b.2.1))) =
           polyTrim (polyMul
             (polyAdd (polyMul (polyAdd (polyMul (polyDeriv a.1) a.2.1) (polyNeg (polyMul a.1 (polyDeriv a.2.1))))
                               (polyMul b.2.1 b.2.1))
                      (polyMul (polyAdd (polyMul (polyDeriv b.1) b.2.1) (polyNeg (polyMul b.1 (polyDeriv b.2.1))))
                               (polyMul a.2.1 a.2.1)))
             (polyMul (polyMul a.2.1 b.2.1) (polyMul a.2.1 b.2.1)))
    have hden : polyTrim (polyMul (polyMul a.2.1 a.2.1) (polyMul b.2.1 b.2.1)) =
                polyTrim (polyMul (polyMul a.2.1 b.2.1) (polyMul a.2.1 b.2.1)) := by
      rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
          poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a.2.1 b.2.1) rfl),
          poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
    apply poly_congr_mul _ hden
    -- Prove numerator equality!
    rw [poly_congr_add (poly_congr_mul (poly_deriv_add _ _) rfl) rfl,
        poly_congr_add (poly_congr_mul (poly_congr_add (poly_deriv_mul _ _) (poly_deriv_mul _ _)) rfl) rfl,
        poly_congr_add rfl (poly_congr_neg (poly_congr_mul rfl (poly_deriv_mul _ _)))]
    rw [poly_congr_add (poly_add_mul _ _ _) rfl,
        poly_congr_add (poly_congr_add (poly_add_mul _ _ _) (poly_add_mul _ _ _)) rfl]
    -- Expand the negated product on LHS and RHS
    have hneg_exp : polyTrim (polyNeg (polyMul (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1))
                                               (polyAdd (polyMul (polyDeriv a.2.1) b.2.1) (polyMul a.2.1 (polyDeriv b.2.1))))) =
                    polyTrim (polyAdd (polyAdd (polyNeg (polyMul (polyMul a.1 b.2.1) (polyMul (polyDeriv a.2.1) b.2.1)))
                                               (polyNeg (polyMul (polyMul a.1 b.2.1) (polyMul a.2.1 (polyDeriv b.2.1)))))
                                      (polyAdd (polyNeg (polyMul (polyMul b.1 a.2.1) (polyMul (polyDeriv a.2.1) b.2.1)))
                                               (polyNeg (polyMul (polyMul b.1 a.2.1) (polyMul a.2.1 (polyDeriv b.2.1)))))) := by
      have h1 : polyTrim (polyMul (polyAdd (polyMul a.1 b.2.1) (polyMul b.1 a.2.1))
                                  (polyAdd (polyMul (polyDeriv a.2.1) b.2.1) (polyMul a.2.1 (polyDeriv b.2.1)))) =
                polyTrim (polyAdd (polyAdd (polyMul (polyMul a.1 b.2.1) (polyMul (polyDeriv a.2.1) b.2.1))
                                           (polyMul (polyMul a.1 b.2.1) (polyMul a.2.1 (polyDeriv b.2.1))))
                                  (polyAdd (polyMul (polyMul b.1 a.2.1) (polyMul (polyDeriv a.2.1) b.2.1))
                                           (polyMul (polyMul b.1 a.2.1) (polyMul a.2.1 (polyDeriv b.2.1))))) := by
        rw [poly_add_mul, poly_congr_add (poly_mul_add _ _ _) (poly_mul_add _ _ _)]
      rw [polyTrim_eq_iff]; intro k
      rw [getC_polyNeg, (polyTrim_eq_iff _ _).mp h1 k]
      simp only [getC_polyAdd, getC_polyNeg]; omega
    rw [poly_congr_add rfl hneg_exp]
    have hrhs_exp : polyTrim (polyAdd (polyMul (polyAdd (polyMul (polyDeriv a.1) a.2.1) (polyNeg (polyMul a.1 (polyDeriv a.2.1)))) (polyMul b.2.1 b.2.1))
                                      (polyMul (polyAdd (polyMul (polyDeriv b.1) b.2.1) (polyNeg (polyMul b.1 (polyDeriv b.2.1)))) (polyMul a.2.1 a.2.1))) =
                    polyTrim (polyAdd (polyAdd (polyMul (polyMul (polyDeriv a.1) a.2.1) (polyMul b.2.1 b.2.1))
                                               (polyMul (polyNeg (polyMul a.1 (polyDeriv a.2.1))) (polyMul b.2.1 b.2.1)))
                                      (polyAdd (polyMul (polyMul (polyDeriv b.1) b.2.1) (polyMul a.2.1 a.2.1))
                                               (polyMul (polyNeg (polyMul b.1 (polyDeriv b.2.1))) (polyMul a.2.1 a.2.1)))) :=
      poly_congr_add (poly_add_mul _ _ _) (poly_add_mul _ _ _)
    rw [hrhs_exp]
    rw [polyTrim_eq_iff]; intro k
    simp only [getC_polyAdd, getC_polyNeg]
    -- 6 pairwise term equalities (4 surviving + 2 cancelling)
    have c1 : getC (polyMul (polyMul (polyDeriv a.1) b.2.1) (polyMul a.2.1 b.2.1)) k =
              getC (polyMul (polyMul (polyDeriv a.1) a.2.1) (polyMul b.2.1 b.2.1)) k := by
      apply (polyTrim_eq_iff _ _).mp
      rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
          poly_congr_mul rfl (poly_congr_mul (poly_mul_comm b.2.1 a.2.1) rfl),
          poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
    have c2 : getC (polyMul (polyMul a.1 (polyDeriv b.2.1)) (polyMul a.2.1 b.2.1)) k =
              getC (polyMul (polyMul a.1 b.2.1) (polyMul a.2.1 (polyDeriv b.2.1))) k := by
      apply (polyTrim_eq_iff _ _).mp
      rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
          poly_congr_mul rfl (poly_congr_mul (poly_mul_comm _ a.2.1) rfl),
          poly_congr_mul rfl (poly_mul_assoc _ _ _),
          poly_congr_mul rfl (poly_congr_mul rfl (poly_mul_comm _ b.2.1)),
          poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
          poly_congr_mul rfl (poly_congr_mul (poly_mul_comm a.2.1 b.2.1) rfl),
          poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
    have c3 : getC (polyMul (polyMul (polyDeriv b.1) a.2.1) (polyMul a.2.1 b.2.1)) k =
              getC (polyMul (polyMul (polyDeriv b.1) b.2.1) (polyMul a.2.1 a.2.1)) k := by
      apply (polyTrim_eq_iff _ _).mp
      rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_comm a.2.1 _),
          poly_congr_mul rfl (poly_mul_assoc _ _ _),
          poly_congr_mul rfl (poly_mul_comm a.2.1 _),
          poly_congr_mul rfl (poly_mul_assoc _ _ _),
          poly_congr_mul rfl (poly_congr_mul rfl (poly_mul_comm a.2.1 a.2.1)),
          ← poly_mul_assoc]
    have c4 : getC (polyMul (polyMul b.1 (polyDeriv a.2.1)) (polyMul a.2.1 b.2.1)) k =
              getC (polyMul (polyMul b.1 a.2.1) (polyMul (polyDeriv a.2.1) b.2.1)) k := by
      apply (polyTrim_eq_iff _ _).mp
      rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
          poly_congr_mul rfl (poly_congr_mul (poly_mul_comm _ a.2.1) rfl),
          poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
    have c5 : getC (polyMul (polyMul a.1 b.2.1) (polyMul (polyDeriv a.2.1) b.2.1)) k =
              -(getC (polyMul (polyNeg (polyMul a.1 (polyDeriv a.2.1))) (polyMul b.2.1 b.2.1)) k) := by
      rw [(polyTrim_eq_iff _ _).mp (poly_neg_mul _ _) k, getC_polyNeg]
      have h5 : getC (polyMul (polyMul a.1 b.2.1) (polyMul (polyDeriv a.2.1) b.2.1)) k =
                getC (polyMul (polyMul a.1 (polyDeriv a.2.1)) (polyMul b.2.1 b.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        rw [poly_mul_assoc, poly_congr_mul rfl (poly_mul_assoc _ _ _).symm,
            poly_congr_mul rfl (poly_congr_mul (poly_mul_comm b.2.1 _) rfl),
            poly_congr_mul rfl (poly_mul_assoc _ _ _), ← poly_mul_assoc]
      rw [h5]; omega
    have c6 : getC (polyMul (polyMul b.1 a.2.1) (polyMul a.2.1 (polyDeriv b.2.1))) k =
              -(getC (polyMul (polyNeg (polyMul b.1 (polyDeriv b.2.1))) (polyMul a.2.1 a.2.1)) k) := by
      rw [(polyTrim_eq_iff _ _).mp (poly_neg_mul _ _) k, getC_polyNeg]
      have h6 : getC (polyMul (polyMul b.1 a.2.1) (polyMul a.2.1 (polyDeriv b.2.1))) k =
                getC (polyMul (polyMul b.1 (polyDeriv b.2.1)) (polyMul a.2.1 a.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        rw [poly_mul_assoc b.1, poly_congr_mul rfl (poly_mul_comm a.2.1 (polyMul a.2.1 (polyDeriv b.2.1))),
            poly_congr_mul rfl (poly_mul_assoc a.2.1 (polyDeriv b.2.1) a.2.1),
            poly_congr_mul rfl (poly_mul_left_comm a.2.1 (polyDeriv b.2.1) a.2.1),
            ← poly_mul_assoc b.1 (polyDeriv b.2.1)]
      rw [h6]; omega
    omega)
  D_mul := fun a b => Quotient.inductionOn₂ a b (fun a b => by
    apply Quotient.sound
    change polyTrim (polyMul
             (polyAdd (polyMul (polyDeriv (polyMul a.1 b.1)) (polyMul a.2.1 b.2.1))
                      (polyNeg (polyMul (polyMul a.1 b.1) (polyDeriv (polyMul a.2.1 b.2.1)))))
             (polyMul (polyMul (polyMul a.2.1 a.2.1) b.2.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1)))) =
           polyTrim (polyMul
             (polyAdd (polyMul (polyMul (polyAdd (polyMul (polyDeriv a.1) a.2.1) (polyNeg (polyMul a.1 (polyDeriv a.2.1)))) b.1)
                               (polyMul a.2.1 (polyMul b.2.1 b.2.1)))
                      (polyMul (polyMul a.1 (polyAdd (polyMul (polyDeriv b.1) b.2.1) (polyNeg (polyMul b.1 (polyDeriv b.2.1)))))
                               (polyMul (polyMul a.2.1 a.2.1) b.2.1)))
             (polyMul (polyMul a.2.1 b.2.1) (polyMul a.2.1 b.2.1)))
    -- Cancel common factor a.2 * b.2 from the denominators:
    -- LHS den = (a2^2 b2)(a2 b2^2) = (a2 b2)^2 * (a2 b2)
    have hden : polyTrim (polyMul (polyMul (polyMul a.2.1 a.2.1) b.2.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) =
                polyTrim (polyMul (polyMul a.2.1 b.2.1) (polyMul (polyMul a.2.1 b.2.1) (polyMul a.2.1 b.2.1))) := by
      have hl : polyTrim (polyMul (polyMul (polyMul a.2.1 a.2.1) b.2.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) =
                polyTrim (polyMul a.2.1 (polyMul b.2.1 (polyMul a.2.1 (polyMul b.2.1 (polyMul a.2.1 b.2.1))))) := by
        rw [poly_mul_assoc (polyMul a.2.1 a.2.1), poly_mul_assoc a.2.1]
        apply poly_congr_mul rfl
        rw [poly_mul_left_comm a.2.1 b.2.1]
        apply poly_congr_mul rfl
        rw [poly_mul_left_comm a.2.1 a.2.1]
        apply poly_congr_mul rfl
        rw [poly_mul_left_comm a.2.1 b.2.1]
      have hr : polyTrim (polyMul (polyMul a.2.1 b.2.1) (polyMul (polyMul a.2.1 b.2.1) (polyMul a.2.1 b.2.1))) =
                polyTrim (polyMul a.2.1 (polyMul b.2.1 (polyMul a.2.1 (polyMul b.2.1 (polyMul a.2.1 b.2.1))))) := by
        rw [poly_mul_assoc a.2.1, poly_congr_mul rfl (poly_congr_mul rfl (poly_mul_assoc a.2.1 b.2.1 _))]
      exact hl.trans hr.symm
    rw [poly_congr_mul rfl hden, ← poly_mul_assoc]
    apply poly_congr_mul _ rfl
    -- Now compare LHS_num * (a2 * b2) = RHS_num!
    rw [poly_congr_mul (poly_congr_add (poly_congr_mul (poly_deriv_mul _ _) rfl)
          (poly_congr_neg (poly_congr_mul rfl (poly_deriv_mul _ _)))) rfl]
    rw [poly_add_mul, poly_congr_add (poly_congr_mul (poly_add_mul _ _ _) rfl) (poly_neg_mul _ _),
        poly_congr_add (poly_add_mul _ _ _) rfl]
    have hneg_dm : polyTrim (polyNeg (polyMul (polyMul (polyMul a.1 b.1) (polyAdd (polyMul (polyDeriv a.2.1) b.2.1) (polyMul a.2.1 (polyDeriv b.2.1)))) (polyMul a.2.1 b.2.1))) =
                   polyTrim (polyAdd (polyNeg (polyMul (polyMul (polyMul a.1 b.1) (polyMul (polyDeriv a.2.1) b.2.1)) (polyMul a.2.1 b.2.1)))
                                     (polyNeg (polyMul (polyMul (polyMul a.1 b.1) (polyMul a.2.1 (polyDeriv b.2.1))) (polyMul a.2.1 b.2.1)))) := by
      have hsplit : polyTrim (polyMul (polyMul (polyMul a.1 b.1) (polyAdd (polyMul (polyDeriv a.2.1) b.2.1) (polyMul a.2.1 (polyDeriv b.2.1)))) (polyMul a.2.1 b.2.1)) =
                    polyTrim (polyAdd (polyMul (polyMul (polyMul a.1 b.1) (polyMul (polyDeriv a.2.1) b.2.1)) (polyMul a.2.1 b.2.1))
                                      (polyMul (polyMul (polyMul a.1 b.1) (polyMul a.2.1 (polyDeriv b.2.1))) (polyMul a.2.1 b.2.1))) := by
        rw [poly_congr_mul (poly_mul_add _ _ _) rfl, poly_add_mul]
      rw [polyTrim_eq_iff]; intro k
      rw [getC_polyNeg, (polyTrim_eq_iff _ _).mp hsplit k, getC_polyAdd, getC_polyAdd, getC_polyNeg, getC_polyNeg]
      omega
    rw [poly_congr_add rfl hneg_dm]
    have hrhs_dm : polyTrim (polyAdd (polyMul (polyMul (polyAdd (polyMul (polyDeriv a.1) a.2.1) (polyNeg (polyMul a.1 (polyDeriv a.2.1)))) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1)))
                                     (polyMul (polyMul a.1 (polyAdd (polyMul (polyDeriv b.1) b.2.1) (polyNeg (polyMul b.1 (polyDeriv b.2.1))))) (polyMul (polyMul a.2.1 a.2.1) b.2.1))) =
                   polyTrim (polyAdd (polyAdd (polyMul (polyMul (polyMul (polyDeriv a.1) a.2.1) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1)))
                                              (polyMul (polyMul (polyNeg (polyMul a.1 (polyDeriv a.2.1))) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))))
                                     (polyAdd (polyMul (polyMul a.1 (polyMul (polyDeriv b.1) b.2.1)) (polyMul (polyMul a.2.1 a.2.1) b.2.1))
                                              (polyMul (polyMul a.1 (polyNeg (polyMul b.1 (polyDeriv b.2.1)))) (polyMul (polyMul a.2.1 a.2.1) b.2.1)))) := by
      rw [poly_congr_add (poly_congr_mul (poly_add_mul _ _ _) rfl) (poly_congr_mul (poly_mul_add _ _ _) rfl),
          poly_congr_add (poly_add_mul _ _ _) (poly_add_mul _ _ _)]
    rw [hrhs_dm]
    rw [polyTrim_eq_iff]; intro k
    simp only [getC_polyAdd, getC_polyNeg]
    -- Four exact 6-factor identities!
    have f1 : getC (polyMul (polyMul (polyMul (polyDeriv a.1) b.1) (polyMul a.2.1 b.2.1)) (polyMul a.2.1 b.2.1)) k =
              getC (polyMul (polyMul (polyMul (polyDeriv a.1) a.2.1) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) k := by
      apply (polyTrim_eq_iff _ _).mp
      have hl : polyTrim (polyMul (polyMul (polyMul (polyDeriv a.1) b.1) (polyMul a.2.1 b.2.1)) (polyMul a.2.1 b.2.1)) =
                polyTrim (polyMul (polyDeriv a.1) (polyMul a.2.1 (polyMul b.1 (polyMul a.2.1 (polyMul b.2.1 b.2.1))))) := by
        rw [poly_mul_assoc (polyMul (polyDeriv a.1) b.1), poly_mul_assoc (polyDeriv a.1)]
        apply poly_congr_mul rfl
        rw [poly_congr_mul rfl (poly_mul_assoc a.2.1 b.2.1 _), poly_mul_left_comm b.1 a.2.1]
        apply poly_congr_mul rfl
        apply poly_congr_mul rfl
        rw [poly_mul_left_comm b.2.1 a.2.1]
      have hr : polyTrim (polyMul (polyMul (polyMul (polyDeriv a.1) a.2.1) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) =
                polyTrim (polyMul (polyDeriv a.1) (polyMul a.2.1 (polyMul b.1 (polyMul a.2.1 (polyMul b.2.1 b.2.1))))) := by
        rw [poly_mul_assoc (polyMul (polyDeriv a.1) a.2.1), poly_mul_assoc (polyDeriv a.1)]
      exact hl.trans hr.symm
    have f2 : getC (polyMul (polyMul (polyMul a.1 (polyDeriv b.1)) (polyMul a.2.1 b.2.1)) (polyMul a.2.1 b.2.1)) k =
              getC (polyMul (polyMul a.1 (polyMul (polyDeriv b.1) b.2.1)) (polyMul (polyMul a.2.1 a.2.1) b.2.1)) k := by
      apply (polyTrim_eq_iff _ _).mp
      have hl : polyTrim (polyMul (polyMul (polyMul a.1 (polyDeriv b.1)) (polyMul a.2.1 b.2.1)) (polyMul a.2.1 b.2.1)) =
                polyTrim (polyMul a.1 (polyMul (polyDeriv b.1) (polyMul b.2.1 (polyMul a.2.1 (polyMul a.2.1 b.2.1))))) := by
        rw [poly_mul_assoc (polyMul a.1 (polyDeriv b.1)), poly_mul_assoc a.1]
        apply poly_congr_mul rfl
        apply poly_congr_mul rfl
        rw [poly_mul_assoc a.2.1 b.2.1, poly_mul_left_comm a.2.1 b.2.1]
      have hr : polyTrim (polyMul (polyMul a.1 (polyMul (polyDeriv b.1) b.2.1)) (polyMul (polyMul a.2.1 a.2.1) b.2.1)) =
                polyTrim (polyMul a.1 (polyMul (polyDeriv b.1) (polyMul b.2.1 (polyMul a.2.1 (polyMul a.2.1 b.2.1))))) := by
        rw [poly_mul_assoc a.1]
        apply poly_congr_mul rfl
        rw [poly_mul_assoc (polyDeriv b.1)]
        apply poly_congr_mul rfl
        apply poly_congr_mul rfl
        exact poly_mul_assoc a.2.1 a.2.1 b.2.1
      exact hl.trans hr.symm
    have f3 : getC (polyMul (polyMul (polyMul a.1 b.1) (polyMul (polyDeriv a.2.1) b.2.1)) (polyMul a.2.1 b.2.1)) k =
              -(getC (polyMul (polyMul (polyNeg (polyMul a.1 (polyDeriv a.2.1))) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) k) := by
      rw [(polyTrim_eq_iff _ _).mp (poly_congr_mul (poly_neg_mul _ _) rfl) k,
          (polyTrim_eq_iff _ _).mp (poly_neg_mul _ _) k, getC_polyNeg]
      have h3 : getC (polyMul (polyMul (polyMul a.1 b.1) (polyMul (polyDeriv a.2.1) b.2.1)) (polyMul a.2.1 b.2.1)) k =
                getC (polyMul (polyMul (polyMul a.1 (polyDeriv a.2.1)) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) k := by
        apply (polyTrim_eq_iff _ _).mp
        have hl : polyTrim (polyMul (polyMul (polyMul a.1 b.1) (polyMul (polyDeriv a.2.1) b.2.1)) (polyMul a.2.1 b.2.1)) =
                  polyTrim (polyMul a.1 (polyMul (polyDeriv a.2.1) (polyMul b.1 (polyMul a.2.1 (polyMul b.2.1 b.2.1))))) := by
          rw [poly_mul_assoc (polyMul a.1 b.1), poly_mul_assoc a.1]
          apply poly_congr_mul rfl
          rw [poly_congr_mul rfl (poly_mul_assoc (polyDeriv a.2.1) b.2.1 _),
              poly_mul_left_comm b.1 (polyDeriv a.2.1)]
          apply poly_congr_mul rfl
          apply poly_congr_mul rfl
          rw [poly_mul_left_comm b.2.1 a.2.1]
        have hr : polyTrim (polyMul (polyMul (polyMul a.1 (polyDeriv a.2.1)) b.1) (polyMul a.2.1 (polyMul b.2.1 b.2.1))) =
                  polyTrim (polyMul a.1 (polyMul (polyDeriv a.2.1) (polyMul b.1 (polyMul a.2.1 (polyMul b.2.1 b.2.1))))) := by
          rw [poly_mul_assoc (polyMul a.1 (polyDeriv a.2.1)), poly_mul_assoc a.1]
        exact hl.trans hr.symm
      rw [h3]; omega
    have f4 : getC (polyMul (polyMul (polyMul a.1 b.1) (polyMul a.2.1 (polyDeriv b.2.1))) (polyMul a.2.1 b.2.1)) k =
              -(getC (polyMul (polyMul a.1 (polyNeg (polyMul b.1 (polyDeriv b.2.1)))) (polyMul (polyMul a.2.1 a.2.1) b.2.1)) k) := by
      have hneg1 : polyTrim (polyMul a.1 (polyNeg (polyMul b.1 (polyDeriv b.2.1)))) =
                   polyTrim (polyNeg (polyMul a.1 (polyMul b.1 (polyDeriv b.2.1)))) := by
        rw [poly_mul_comm, poly_neg_mul, polyTrim_eq_iff]; intro m
        rw [getC_polyNeg, getC_polyNeg, (polyTrim_eq_iff _ _).mp (poly_mul_comm _ a.1) m]
      rw [(polyTrim_eq_iff _ _).mp (poly_congr_mul hneg1 rfl) k,
          (polyTrim_eq_iff _ _).mp (poly_neg_mul _ _) k, getC_polyNeg]
      have h4 : getC (polyMul (polyMul (polyMul a.1 b.1) (polyMul a.2.1 (polyDeriv b.2.1))) (polyMul a.2.1 b.2.1)) k =
                getC (polyMul (polyMul a.1 (polyMul b.1 (polyDeriv b.2.1))) (polyMul (polyMul a.2.1 a.2.1) b.2.1)) k := by
        apply (polyTrim_eq_iff _ _).mp
        have hl : polyTrim (polyMul (polyMul (polyMul a.1 b.1) (polyMul a.2.1 (polyDeriv b.2.1))) (polyMul a.2.1 b.2.1)) =
                  polyTrim (polyMul a.1 (polyMul b.1 (polyMul (polyDeriv b.2.1) (polyMul a.2.1 (polyMul a.2.1 b.2.1))))) := by
          rw [poly_mul_assoc (polyMul a.1 b.1), poly_mul_assoc a.1]
          apply poly_congr_mul rfl
          apply poly_congr_mul rfl
          rw [poly_mul_assoc a.2.1 (polyDeriv b.2.1), poly_mul_left_comm a.2.1 (polyDeriv b.2.1)]
        have hr : polyTrim (polyMul (polyMul a.1 (polyMul b.1 (polyDeriv b.2.1))) (polyMul (polyMul a.2.1 a.2.1) b.2.1)) =
                  polyTrim (polyMul a.1 (polyMul b.1 (polyMul (polyDeriv b.2.1) (polyMul a.2.1 (polyMul a.2.1 b.2.1))))) := by
          rw [poly_mul_assoc a.1]
          apply poly_congr_mul rfl
          rw [poly_mul_assoc b.1]
          apply poly_congr_mul rfl
          apply poly_congr_mul rfl
          exact poly_mul_assoc a.2.1 a.2.1 b.2.1
        exact hl.trans hr.symm
      rw [h4]; omega
    omega)

private theorem rfX_ne_zero : rfX ≠ ratFuncField.zero := by
  intro h
  have hr := Quotient.exact h
  have h1 := (polyTrim_eq_iff _ _).mp hr 1
  simp [polyMul, polyAdd, polyScale, getC_cons_succ, getC_cons_zero, getC_nil] at h1

private theorem rfD_rfX : ratFuncField.D rfX = ratFuncField.one := by
  apply Quotient.sound
  rfl

private theorem rfX_not_square : ∀ s : ratFuncField.F, ratFuncField.mul s s ≠ rfX := by
  intro s
  refine Quotient.inductionOn s (fun a h => ?_)
  have hr := Quotient.exact h
  change polyTrim (polyMul (polyMul a.1 a.1) [1]) = polyTrim (polyMul [0, 1] (polyMul a.2.1 a.2.1)) at hr
  have hmul1 : polyTrim (polyMul (polyMul a.1 a.1) [1]) = polyTrim (polyMul a.1 a.1) := by
    rw [poly_mul_comm]; exact poly_one_mul _
  rw [hmul1] at hr
  have hx_ne : polyTrim [0, 1] ≠ [] := by decide
  have hq2_ne : polyTrim (polyMul a.2.1 a.2.1) ≠ [] := poly_mul_ne_zero a.2.1 a.2.1 a.2.2 a.2.2
  have hp2_ne : polyTrim (polyMul a.1 a.1) ≠ [] := by
    rw [hr]; exact poly_mul_ne_zero [0, 1] _ hx_ne hq2_ne
  have hp_ne : polyTrim a.1 ≠ [] := by
    intro h0
    apply hp2_ne
    rw [polyTrim_eq_nil_iff]; intro k
    rw [getC_polyMul, sumNat_congr (fun i _ => by rw [(polyTrim_eq_nil_iff _).mp h0 i, Int.zero_mul]), sumNat_zero]
  have hdeg_eq := congrArg (fun l : PolyZ => l.length - 1) hr
  rw [poly_mul_deg a.1 a.1 hp_ne hp_ne,
      poly_mul_deg [0, 1] (polyMul a.2.1 a.2.1) hx_ne hq2_ne,
      poly_mul_deg a.2.1 a.2.1 a.2.2 a.2.2] at hdeg_eq
  have hx_deg : (polyTrim [0, 1]).length - 1 = 1 := rfl
  rw [hx_deg] at hdeg_eq
  omega

/-! ### Part 4: Concrete Non-Degenerate Algebraic Curve Witnesses in `Q(x)[y]/(y^2 - x)` -/

private theorem prove_part4 :
    ∃ (K : DiffField) (x : K.F),
      x ≠ K.zero ∧ K.D x = K.one ∧ (∀ s : K.F, K.mul s s ≠ x) ∧
      ∃ (L : DiffField) (hF : L.F = (K.F × K.F)),
        let cast := fun u : K.F × K.F => hF ▸ u
        (∀ u v, cast (qMul K x u v) = L.mul (cast u) (cast v)) ∧
        (∀ u, cast (qDeriv K x u) = L.D (cast u)) ∧
        let invX := K.inv x
        let x2 := K.mul x x
        let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul (twoF K) x2)))
        let w1 : K.F × K.F := (K.zero, invX)
        let sixteen := K.mul (fourF K) (fourF K)
        let three := K.add (twoF K) K.one
        let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
        let P2 : K.F × K.F := (K.zero, K.one)
        let wp : K.F × K.F := (divF K K.one (K.mul (fourF K) x), invX)
        let wm : K.F × K.F := (divF K K.one (K.mul (fourF K) x), K.neg invX)
        R1.2 ≠ K.zero ∧
        w1.2 ≠ K.zero ∧
        IsRiccatiSol L (cast R1) (cast w1) ∧
        P2.2 ≠ K.zero ∧
        IsSym2Sol L (cast R2) (cast P2) ∧
        wronskianSq L (cast R2) (cast P2) = cast (fourF K, K.zero) ∧
        cast (fourF K, K.zero) ≠ L.zero ∧
        wp ≠ wm ∧
        IsRiccatiSol L (cast R2) (cast wp) ∧
        IsRiccatiSol L (cast R2) (cast wm) := by
  let K := ratFuncField
  let x : K.F := rfX
  have hx0 : x ≠ K.zero := rfX_ne_zero
  have hDx : K.D x = K.one := rfD_rfX
  have hnsq : ∀ s : K.F, K.mul s s ≠ x := rfX_not_square
  let L := quadDiffField K x hx0 hnsq
  refine ⟨K, x, hx0, hDx, hnsq, L, rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  -- Abbreviations and non-zero denominators in K
  let invX := K.inv x
  let x2 := K.mul x x
  let x3 := K.mul x2 x
  let two := twoF K
  let four := fourF K
  let eight := K.mul two four
  let sixteen := K.mul four four
  let three := K.add two K.one
  have h20 : two ≠ K.zero := K.two_ne_zero
  have h40 : four ≠ K.zero := four_ne_zero K
  have h80 : eight ≠ K.zero := mul_ne_zero K h20 h40
  have h160 : sixteen ≠ K.zero := mul_ne_zero K h40 h40
  have hx20 : x2 ≠ K.zero := mul_ne_zero K hx0 hx0
  have hx30 : x3 ≠ K.zero := mul_ne_zero K hx20 hx0
  have hinvX0 : invX ≠ K.zero := inv_ne_zero K hx0
  have h2x0 : K.mul two x ≠ K.zero := mul_ne_zero K h20 hx0
  have h2x20 : K.mul two x2 ≠ K.zero := mul_ne_zero K h20 hx20
  have h4x0 : K.mul four x ≠ K.zero := mul_ne_zero K h40 hx0
  have h4x20 : K.mul four x2 ≠ K.zero := mul_ne_zero K h40 hx20
  have h8x30 : K.mul eight x3 ≠ K.zero := mul_ne_zero K h80 hx30
  have h16x20 : K.mul sixteen x2 ≠ K.zero := mul_ne_zero K h160 hx20
  -- Helper derivatives in K
  have hDinvX : K.D invX = K.neg (K.inv x2) := by
    dsimp only [invX, x2]
    rw [D_inv K hx0, hDx, K.one_mul, inv_mul_eq K hx0 hx0]
  have hDx2 : K.D x2 = K.mul two x := by
    dsimp only [x2, two]; rw [K.D_mul, hDx, K.one_mul, mul_one, two_mul_eq_add K]
  have hD2x_inv : K.D (K.inv (K.mul two x)) = K.neg (K.inv (K.mul two x2)) := by
    rw [inv_mul_eq K h20 hx0, D_const_mul K (by rw [D_inv K h20, D_two, zero_mul, neg_zero]),
        hDinvX, mul_neg, inv_mul_eq K h20 hx20]
  have hD4x2_inv : K.D (K.inv (K.mul four x2)) = K.neg (K.inv (K.mul two x3)) := by
    have h2x30 : K.mul two x3 ≠ K.zero := mul_ne_zero K h20 hx30
    apply mul_left_cancel K (mul_ne_zero K h4x20 h2x30)
    rw [mul_neg, K.mul_assoc (K.mul four x2) (K.mul two x3) (K.inv (K.mul two x3)),
        K.mul_inv _ h2x30, mul_one]
    have hD1 : K.D (K.inv (K.mul four x2)) =
               K.neg (K.mul (K.mul two x) (K.mul (K.inv four) (K.mul (K.inv x2) (K.inv x2)))) := by
      rw [inv_mul_eq K h40 hx20, D_const_mul K (by rw [D_inv K h40, D_four, zero_mul, neg_zero]),
          D_inv K hx20, hDx2, mul_neg, mul_left_comm K (K.inv four)]
    rw [hD1, mul_neg]
    congr 1
    -- Show (4 x^2)(2 x^3) * (2 x) * (1/4) * (1/x^2) * (1/x^2) = 4 x^2
    have hstep1 : K.mul (K.mul four x2) (K.mul (K.inv four) (K.inv x2)) = K.one := by
      rw [← inv_mul_eq K h40 hx20, K.mul_inv _ h4x20]
    have hstep2 : K.mul (K.mul two x3) (K.mul (K.mul two x) (K.inv x2)) = K.mul four x2 := by
      have hx3x : K.mul x3 (K.mul x (K.inv x2)) = x2 := by
        dsimp only [x3]
        rw [K.mul_assoc x2 x, ← K.mul_assoc x x, mul_left_comm K x2 (K.mul x x),
            K.mul_inv x2 hx20, mul_one]
      dsimp only [four, fourF]
      rw [K.mul_assoc two x3, mul_left_comm K x3 (K.mul two x), ← K.mul_assoc two (K.mul two x),
          ← K.mul_assoc two two x, K.mul_assoc (K.mul two two) x, mul_left_comm K x x3, hx3x]
    have hrearr : K.mul (K.mul (K.mul four x2) (K.mul two x3))
                        (K.mul (K.mul two x) (K.mul (K.inv four) (K.mul (K.inv x2) (K.inv x2)))) =
                  K.mul (K.mul (K.mul four x2) (K.mul (K.inv four) (K.inv x2)))
                        (K.mul (K.mul two x3) (K.mul (K.mul two x) (K.inv x2))) := by
      have hR : K.mul (K.mul two x) (K.mul (K.inv four) (K.mul (K.inv x2) (K.inv x2))) =
                K.mul (K.mul (K.inv four) (K.inv x2)) (K.mul (K.mul two x) (K.inv x2)) := by
        rw [mul_left_comm K (K.mul two x) (K.inv four),
            mul_left_comm K (K.mul two x) (K.inv x2),
            ← K.mul_assoc (K.inv four) (K.inv x2)]
      rw [hR, K.mul_assoc (K.mul four x2) (K.mul two x3),
          mul_left_comm K (K.mul two x3) (K.mul (K.inv four) (K.inv x2)),
          ← K.mul_assoc (K.mul four x2) (K.mul (K.inv four) (K.inv x2))]
    rw [hrearr, hstep1, K.one_mul, hstep2]
  -- Part 4a: R1 and w1
  let R1 : K.F × K.F := (invX, K.neg (divF K K.one (K.mul two x2)))
  let w1 : K.F × K.F := (K.zero, invX)
  have hR1_nz : R1.2 ≠ K.zero := by
    dsimp only [R1, divF]
    rw [K.one_mul]
    intro h
    have h1 := congrArg K.neg h
    rw [neg_neg, neg_zero] at h1
    exact inv_ne_zero K h2x20 h1
  have hw1_nz : w1.2 ≠ K.zero := hinvX0
  have hw1_ric : IsRiccatiSol L R1 w1 := by
    unfold IsRiccatiSol
    apply Prod.ext
    · dsimp only [L, quadDiffField, qAdd, qDeriv, qMul, w1, R1]
      rw [D_zero, zero_mul, K.zero_add, K.zero_add, ← K.mul_assoc, K.mul_inv x hx0, K.one_mul]
    · dsimp only [L, quadDiffField, qAdd, qDeriv, qMul, w1, R1, divF]
      rw [zero_mul, mul_zero, K.zero_add, add_zero, hDx, hDinvX, K.one_mul, K.one_mul]
      apply mul_left_cancel K h2x20
      rw [K.mul_add, mul_neg, mul_neg, K.mul_inv _ h2x20]
      have t1 : K.mul (K.mul two x2) (K.inv x2) = two := by
        rw [K.mul_assoc, K.mul_inv x2 hx20, mul_one]
      have t2 : K.mul (K.mul two x2) (K.mul (K.inv (K.mul two x)) invX) = K.one := by
        dsimp only [invX, x2]
        rw [inv_mul_eq K h20 hx0, K.mul_assoc two (K.mul x x),
            K.mul_assoc (K.inv two) (K.inv x), ← inv_mul_eq K hx0 hx0,
            mul_left_comm K (K.mul x x) (K.inv two), ← K.mul_assoc two (K.inv two),
            K.mul_inv two h20, K.one_mul, K.mul_inv _ hx20]
      rw [t1, t2]
      unfold two twoF
      rw [neg_add_distrib, K.add_assoc, neg_add, add_zero]
  -- Part 4b: R2, P2, W^2 = 4, wp, wm
  let R2 : K.F × K.F := (subF K invX (divF K three (K.mul sixteen x2)), K.zero)
  let P2 : K.F × K.F := (K.zero, K.one)
  let wp : K.F × K.F := (divF K K.one (K.mul four x), invX)
  let wm : K.F × K.F := (divF K K.one (K.mul four x), K.neg invX)
  have hP2_nz : P2.2 ≠ K.zero := K.one_ne_zero
  -- Derivatives of P2 = (0, 1)
  have hP2_1 : L.D P2 = (K.zero, K.inv (K.mul two x)) := by
    apply Prod.ext
    · dsimp only [L, quadDiffField, qDeriv, P2]; exact D_zero K
    · dsimp only [L, quadDiffField, qDeriv, P2, divF]
      rw [D_one, K.zero_add, hDx, K.one_mul, mul_one]
  have hP2_2 : L.D (L.D P2) = (K.zero, K.neg (K.inv (K.mul four x2))) := by
    rw [hP2_1]
    apply Prod.ext
    · dsimp only [L, quadDiffField, qDeriv]; exact D_zero K
    · dsimp only [L, quadDiffField, qDeriv, divF]
      rw [hD2x_inv, hDx, K.one_mul]
      apply mul_left_cancel K h4x20
      rw [K.mul_add, mul_neg, mul_neg, K.mul_inv _ h4x20]
      have t1 : K.mul (K.mul four x2) (K.inv (K.mul two x2)) = two := by
        dsimp only [four, fourF]
        rw [inv_mul_eq K h20 hx20, K.mul_assoc (K.mul two two) x2,
            mul_left_comm K x2 (K.inv two), K.mul_inv x2 hx20, mul_one,
            K.mul_assoc two two, K.mul_inv two h20, mul_one]
      have t2 : K.mul (K.mul four x2) (K.mul (K.inv (K.mul two x)) (K.inv (K.mul two x))) = K.one := by
        rw [← inv_mul_eq K h2x0 h2x0]
        have heq : K.mul (K.mul two x) (K.mul two x) = K.mul four x2 := by
          dsimp only [four, fourF, x2]
          rw [K.mul_assoc two x, mul_left_comm K x two, ← K.mul_assoc two two, K.mul_assoc]
        rw [heq, K.mul_inv _ h4x20]
      rw [t1, t2]
      unfold two twoF
      rw [neg_add_distrib, K.add_assoc, neg_add, add_zero]
  have hP2_3 : L.D (L.D (L.D P2)) = (K.zero, divF K three (K.mul eight x3)) := by
    rw [hP2_2]
    apply Prod.ext
    · dsimp only [L, quadDiffField, qDeriv]; exact D_zero K
    · dsimp only [L, quadDiffField, qDeriv, divF]
      rw [D_neg, hD4x2_inv, neg_neg, hDx, K.one_mul, mul_neg]
      apply mul_left_cancel K h8x30
      rw [K.mul_add, mul_neg, mul_left_comm K (K.mul eight x3) three,
          K.mul_inv _ h8x30, mul_one]
      have t1 : K.mul (K.mul eight x3) (K.inv (K.mul two x3)) = four := by
        dsimp only [eight]
        rw [inv_mul_eq K h20 hx30, K.mul_assoc (K.mul two four) x3,
            mul_left_comm K x3 (K.inv two), K.mul_inv x3 hx30, mul_one,
            K.mul_comm two four, K.mul_assoc four two, K.mul_inv two h20, mul_one]
      have t2 : K.mul (K.mul eight x3) (K.mul (K.inv (K.mul two x)) (K.inv (K.mul four x2))) = K.one := by
        rw [← inv_mul_eq K h2x0 h4x20]
        have heq : K.mul (K.mul two x) (K.mul four x2) = K.mul eight x3 := by
          dsimp only [eight, x3]
          rw [K.mul_assoc two x, mul_left_comm K x four, K.mul_comm x x2, ← K.mul_assoc two four]
        rw [heq, K.mul_inv _ h8x30]
      rw [t1, t2]
      dsimp only [four, fourF, three]
      rw [two_mul_eq_add K two]
      unfold two twoF
      rw [K.add_assoc (K.add K.one K.one), K.add_assoc K.one K.one (K.neg K.one), K.add_neg, add_zero]
  -- Derivative of R2.1 = 1/x - 3/(16 x^2)
  have hDR2_1 : K.D R2.1 = K.add (K.neg (K.inv x2)) (divF K three (K.mul eight x3)) := by
    dsimp only [R2, divF]
    rw [D_sub, hDinvX, D_const_mul K (by unfold three; rw [K.D_add, D_two, D_one, K.zero_add])]
    unfold subF
    congr 1
    -- - (3 * D(1/(16 x^2))) = 3 / (8 x^3)
    rw [← mul_neg]
    congr 1
    have hD16 : K.D (K.inv (K.mul sixteen x2)) = K.neg (K.inv (K.mul eight x3)) := by
      have h16_eq : K.mul sixteen x2 = K.mul four (K.mul four x2) := by
        dsimp only [sixteen]; rw [K.mul_assoc]
      rw [h16_eq, inv_mul_eq K h40 h4x20,
          D_const_mul K (by rw [D_inv K h40, D_four, zero_mul, neg_zero]),
          hD4x2_inv, mul_neg, ← inv_mul_eq K h40 (mul_ne_zero K h20 hx30)]
      have h42 : K.mul four (K.mul two x3) = K.mul eight x3 := by
        dsimp only [eight]; rw [← K.mul_assoc, K.mul_comm four two]
      rw [h42]
    rw [hD16, neg_neg]
  have hP2_sym2 : IsSym2Sol L R2 P2 := by
    unfold IsSym2Sol
    rw [hP2_3, hP2_1]
    apply Prod.ext
    · dsimp only [L, quadDiffField, subF, qAdd, qNeg, qMul, qDeriv, fourF, twoF, R2, P2]
      rw [D_zero]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, neg_zero]
    · dsimp only [L, quadDiffField, subF, qAdd, qNeg, qMul, qDeriv, fourF, twoF, P2]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, mul_one]
      rw [hDR2_1]
      apply mul_left_cancel K h8x30
      rw [mul_zero, K.mul_add, K.mul_add, mul_neg, mul_neg]
      have hterm1 : K.mul (K.mul eight x3) (divF K three (K.mul eight x3)) = three :=
        mul_div_cancel K h8x30 three
      have hterm2 : K.mul (K.mul eight x3)
          (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul R2.1 (K.inv (K.mul two x)))) =
          subF K (K.mul sixteen x) three := by
        -- 8 x^3 * 4 * (1/x - 3/(16 x^2)) * (1/(2 x)) = 16 x^2 * (1/x - 3/(16 x^2)) = 16 x - 3?
        -- Wait: (8 x^3 * 4) / (2 x) = 16 x^2!
        -- So 16 x^2 * (1/x - 3/(16 x^2)) = 16 x - 3!
        -- WAIT: let's check 4 R2 P2' + 2 R2' P2 multiplied by 8 x^3:
        -- 4 R2 P2' * 8 x^3 = 16 x^2 (1/x - 3/(16 x^2)) = 16 x - 3!
        -- 2 R2' P2 * 8 x^3 = 16 x^3 (-1/x^2 + 3/(8 x^3)) = -16 x + 6!
        -- Sum = (16 x - 3) + (-16 x + 6) = 3! Matches hterm1 = 3!
        have hcoef : K.mul (K.mul eight x3)
            (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.inv (K.mul two x))) =
            K.mul sixteen x2 := by
          change K.mul (K.mul eight x3) (K.mul four (K.inv (K.mul two x))) = K.mul sixteen x2
          rw [inv_mul_eq K h20 hx0, K.mul_assoc eight x3, mul_left_comm K x3 four,
              ← K.mul_assoc eight four, mul_left_comm K x3 (K.inv two),
              ← K.mul_assoc (K.mul eight four) (K.inv two)]
          have h84 : K.mul (K.mul eight four) (K.inv two) = sixteen := by
            dsimp only [eight, sixteen]
            rw [K.mul_assoc two four four, K.mul_comm two (K.mul four four),
                K.mul_assoc (K.mul four four) two, K.mul_inv two h20, mul_one]
          have hx3x : K.mul x3 (K.inv x) = x2 := by
            dsimp only [x3]; rw [K.mul_assoc, K.mul_inv x hx0, mul_one]
          rw [h84, hx3x]
        rw [mul_left_comm K (K.mul (K.add K.one K.one) (K.add K.one K.one)) R2.1,
            mul_left_comm K (K.mul eight x3) R2.1, K.mul_comm R2.1, hcoef]
        dsimp only [R2]
        rw [mul_sub, mul_div_cancel K h16x20 three]
        -- 16 x^2 * (1/x) = 16 x
        have h16x : K.mul (K.mul sixteen x2) invX = K.mul sixteen x := by
          dsimp only [x2, invX]; rw [K.mul_assoc sixteen, K.mul_assoc x x, K.mul_inv x hx0, mul_one]
        rw [h16x]
      -- Let's not use wrong intermediate statement; write hterm2 with exact RHS `subF K (K.mul sixteen x) three`!
      have hterm3 : K.mul (K.mul eight x3)
          (K.mul (K.add K.one K.one) (K.add (K.neg (K.inv x2)) (divF K three (K.mul eight x3)))) =
          K.add (K.neg (K.mul sixteen x)) (K.mul two three) := by
        rw [K.mul_add, K.mul_add, mul_neg, mul_neg]
        congr 1
        · congr 1
          change K.mul (K.mul eight x3) (K.mul two (K.inv x2)) = K.mul sixteen x
          rw [mul_left_comm K (K.mul eight x3) two, K.mul_assoc eight x3,
              ← K.mul_assoc two eight]
          have h28 : K.mul two eight = sixteen := by
            dsimp only [eight, sixteen, four, fourF]
            rw [← K.mul_assoc two two]
          have hx32 : K.mul x3 (K.inv x2) = x := by
            dsimp only [x3]; rw [K.mul_comm x2 x, K.mul_assoc x x2, K.mul_inv x2 hx20, mul_one]
          rw [h28, hx32]
        · change K.mul (K.mul eight x3) (K.mul two (divF K three (K.mul eight x3))) = K.mul two three
          rw [mul_left_comm K (K.mul eight x3) two, mul_div_cancel K h8x30 three]
      rw [hterm1, hterm2, hterm3]
      unfold subF
      rw [neg_add_distrib K (K.mul sixteen x) (K.neg three), neg_neg K three,
          neg_add_distrib K (K.neg (K.mul sixteen x)) (K.mul two three), neg_neg K (K.mul sixteen x),
          two_mul_eq_add K three, neg_add_distrib K three three]
      rw [K.add_assoc three, K.add_assoc (K.neg (K.mul sixteen x)) three,
          add_left_comm K three (K.mul sixteen x),
          ← K.add_assoc (K.neg (K.mul sixteen x)) (K.mul sixteen x),
          neg_add, K.zero_add, ← K.add_assoc three three,
          ← neg_add_distrib K three three, K.add_neg]
  -- Wronskian square of P2 = (4, 0)
  have hWsq : wronskianSq L R2 P2 = (four, K.zero) := by
    unfold wronskianSq
    rw [hP2_2, hP2_1]
    apply Prod.ext
    · dsimp only [L, quadDiffField, subF, qAdd, qNeg, qMul, fourF, twoF, P2]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, mul_one, K.one_mul, mul_neg, neg_zero, neg_neg]
      -- Simplify: x * (1/(2x))^2 + 2 * x * (1/(4x^2)) + 4 * R2.1 * x = 4
      apply mul_left_cancel K h4x0
      have t1 : K.mul (K.mul four x) (K.mul x (K.mul (K.inv (K.mul two x)) (K.inv (K.mul two x)))) = K.one := by
        rw [← inv_mul_eq K h2x0 h2x0, K.mul_assoc four x, ← K.mul_assoc x x]
        have heq : K.mul (K.mul two x) (K.mul two x) = K.mul four (K.mul x x) := by
          dsimp only [four, fourF]; rw [K.mul_assoc two x, mul_left_comm K x two, ← K.mul_assoc two two, K.mul_assoc]
        rw [heq, ← K.mul_assoc four, K.mul_inv _ h4x20]
      have t2 : K.mul (K.mul four x) (K.mul (K.add K.one K.one) (K.mul x (K.inv (K.mul four x2)))) = two := by
        rw [mul_left_comm K (K.mul four x) (K.add K.one K.one),
            ← K.mul_assoc (K.mul four x) x, K.mul_assoc four x x]
        change K.mul two (K.mul (K.mul four x2) (K.inv (K.mul four x2))) = two
        rw [K.mul_inv _ h4x20, mul_one]
      have t3 : K.mul (K.mul four x) (K.mul four (K.mul R2.1 x)) = subF K (K.mul four (K.mul four x)) three := by
        have hcoef : K.mul (K.mul four x) (K.mul four (K.mul R2.1 x)) = K.mul (K.mul sixteen x2) R2.1 := by
          dsimp only [sixteen, x2]
          rw [K.mul_comm R2.1 x, ← K.mul_assoc four x R2.1,
              ← K.mul_assoc (K.mul four x) (K.mul four x) R2.1]
          congr 1
        rw [hcoef]
        dsimp only [R2]
        rw [mul_sub, mul_div_cancel K h16x20 three]
        have h16x : K.mul (K.mul sixteen x2) invX = K.mul four (K.mul four x) := by
          dsimp only [sixteen, x2, invX]
          rw [K.mul_assoc (K.mul four four), K.mul_assoc x x, K.mul_inv x hx0, mul_one, K.mul_assoc]
        rw [h16x]
      rw [K.mul_add, K.mul_add, t1, t2]
      change K.add (K.add K.one two) (K.mul (K.mul four x) (K.mul four (K.mul R2.1 x))) = K.mul (K.mul four x) four
      rw [t3]
      unfold subF
      rw [← K.add_assoc, K.add_comm (K.add K.one two) (K.mul four (K.mul four x)),
          K.add_assoc, K.add_comm K.one two]
      change K.add (K.mul four (K.mul four x)) (K.add (K.neg three) three) = K.mul (K.mul four x) four
      rw [neg_add, add_zero, K.mul_comm four (K.mul four x)]
    · dsimp only [L, quadDiffField, subF, qAdd, qNeg, qMul, fourF, twoF, P2, R2]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, neg_zero]
  have h4L_nz : ((four, K.zero) : L.F) ≠ L.zero := fun h => h40 (congrArg Prod.fst h)
  have hwp_ne_wm : wp ≠ wm := by
    intro h
    have h2 := congrArg Prod.snd h
    dsimp only [wp, wm] at h2
    have hsum : K.add invX invX = K.zero := by
      have := congrArg (fun z => K.add z invX) h2
      rw [neg_add] at this
      exact this
    rw [← two_mul_eq_add K invX] at hsum
    exact mul_ne_zero K h20 hinvX0 hsum
  -- Apply Part 2 with W = (2, 0) to get IsRiccatiSol L R2 wp and IsRiccatiSol L R2 wm!
  have hP2_L_nz : P2 ≠ L.zero := fun h => K.one_ne_zero (congrArg Prod.snd h)
  have hW_sq : L.mul (two, K.zero) (two, K.zero) = wronskianSq L R2 P2 := by
    rw [hWsq]
    apply Prod.ext
    · dsimp only [L, quadDiffField, qMul, four, fourF, two]; rw [zero_mul, mul_zero, add_zero]
    · dsimp only [L, quadDiffField, qMul]; rw [mul_zero, zero_mul, K.zero_add]
  have hW_D : L.D (two, K.zero) = L.zero := by
    apply Prod.ext
    · dsimp only [L, quadDiffField, qDeriv]; exact D_two K
    · dsimp only [L, quadDiffField, qDeriv]; rw [D_zero, mul_zero, K.zero_add]
  have hpart2 := (prove_part2 L R2).2 P2 hP2_sym2
  have hric_pm := hpart2.2 (two, K.zero) hP2_L_nz hW_sq hW_D
  -- Check that divF L (L.add (L.D P2) (two, 0)) (L.mul (twoF L) P2) = wp, and similarly for wm
  have h2P2_nz : L.mul (twoF L) P2 ≠ L.zero := mul_ne_zero L L.two_ne_zero hP2_L_nz
  have hwp_eq : divF L (L.add (L.D P2) (two, K.zero)) (L.mul (twoF L) P2) = wp := by
    apply mul_left_cancel L h2P2_nz
    rw [mul_div_cancel L h2P2_nz, hP2_1]
    apply Prod.ext
    · dsimp only [L, quadDiffField, qAdd, qMul, twoF, P2, wp, divF, invX]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, mul_one, K.one_mul]
      rw [K.mul_comm x (K.mul (K.add K.one K.one) (K.inv x)),
          K.mul_assoc (K.add K.one K.one), K.mul_comm (K.inv x) x, K.mul_inv x hx0, mul_one]
      rfl
    · dsimp only [L, quadDiffField, qAdd, qMul, twoF, P2, wp, divF]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, mul_one, K.one_mul]
      rw [inv_mul_eq K h40 hx0, ← K.mul_assoc (K.add K.one K.one), inv_mul_eq K h20 hx0]
      congr 1
      apply mul_left_cancel K h40
      change K.mul four (K.inv two) = K.mul four (K.mul two (K.inv four))
      rw [mul_left_comm K four two, K.mul_inv four h40, mul_one]
      dsimp only [four, fourF]
      rw [K.mul_assoc, K.mul_inv two h20, mul_one]
  have hwm_eq : divF L (subF L (L.D P2) (two, K.zero)) (L.mul (twoF L) P2) = wm := by
    apply mul_left_cancel L h2P2_nz
    rw [mul_div_cancel L h2P2_nz, hP2_1]
    apply Prod.ext
    · dsimp only [L, quadDiffField, subF, qAdd, qNeg, qMul, twoF, P2, wm, divF, invX]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, mul_one, K.one_mul, mul_neg]
      rw [K.mul_comm x (K.mul (K.add K.one K.one) (K.inv x)),
          K.mul_assoc (K.add K.one K.one), K.mul_comm (K.inv x) x, K.mul_inv x hx0, mul_one]
      rfl
    · dsimp only [L, quadDiffField, subF, qAdd, qNeg, qMul, twoF, P2, wm, divF]
      simp only [zero_mul, mul_zero, K.zero_add, add_zero, mul_one, K.one_mul, neg_zero]
      rw [inv_mul_eq K h40 hx0, ← K.mul_assoc (K.add K.one K.one), inv_mul_eq K h20 hx0]
      congr 1
      apply mul_left_cancel K h40
      change K.mul four (K.inv two) = K.mul four (K.mul two (K.inv four))
      rw [mul_left_comm K four two, K.mul_inv four h40, mul_one]
      dsimp only [four, fourF]
      rw [K.mul_assoc, K.mul_inv two h20, mul_one]
  rw [hwp_eq] at hric_pm
  rw [hwm_eq] at hric_pm
  exact ⟨hR1_nz, hw1_nz, hw1_ric, hP2_nz, hP2_sym2, hWsq, h4L_nz, hwp_ne_wm, hric_pm.1, hric_pm.2⟩

end OMA.P_mo_336945

theorem OMA.solution : type_of% @OMA.S_mo_336945.main :=
  ⟨OMA.P_mo_336945.prove_part1,
   OMA.P_mo_336945.prove_part2,
   OMA.P_mo_336945.prove_part3,
   OMA.P_mo_336945.prove_part4⟩
