import OMAStatements.S_mo_285803

/-!
# Proof of Algebras for (Koszul) Hopf Operads (MathOverflow 285803)

Purely constructive proof (`[propext]`, zero `Classical.choice`, zero `Quot.sound`,
zero extra imports beyond `OMAStatements.S_mo_285803`).
-/

namespace OMA.P_mo_285803

open OMA.S_mo_285803

/-! ## Section 1: Part 1 — Unit & Tensor-Product Operad Algebra Structures -/

private theorem part1a (R : Type) [CommRing R] (O : HopfOperad R)
    (hc : ∀ {m n} (μ : (O.op m).carrier) (ν : Fin m → (O.op n).carrier),
      O.counit (O.comp μ ν) = O.counit μ * (List.ofFn (fun i => O.counit (ν i))).foldr (· * ·) 1) :
    IsOperadMorph O (baseEndOperad R) (fun {n} x => O.counit (n := n) x) := by
  refine ⟨fun n => O.counit_lin n, O.counit_id, fun μ ν => hc μ ν⟩

private theorem part1b (R : Type) [CommRing R] (O : HopfOperad R) (E1 E2 : EndOperad R)
    (α1 : {n : Nat} → (O.op n).carrier → (E1.carrier n).carrier)
    (α2 : {n : Nat} → (O.op n).carrier → (E2.carrier n).carrier)
    (hα1 : IsOperadMorph O E1 α1) (hα2 : IsOperadMorph O E2 α2)
    {n : Nat} (μ : (O.op n).carrier)
    (f1 : (E1.carrier n).carrier → R) (f2 : (E2.carrier n).carrier → R)
    (hf1a : ∀ x y, f1 ((E1.carrier n).add x y) = f1 x + f1 y)
    (hf1s : ∀ r x, f1 ((E1.carrier n).smul r x) = r * f1 x)
    (hf2a : ∀ x y, f2 ((E2.carrier n).add x y) = f2 x + f2 y)
    (hf2s : ∀ r x, f2 ((E2.carrier n).smul r x) = r * f2 x) :
    ((O.delta μ).map (fun p => f1 (α1 p.1) * O.counit p.2)).foldr (· + ·) 0 = f1 (α1 μ) ∧
    ((O.delta μ).map (fun p => O.counit p.1 * f2 (α2 p.2))).foldr (· + ·) 0 = f2 (α2 μ) := by
  constructor
  · exact O.delta_counit_right μ (fun x => f1 (α1 x))
      (fun a b => by have h := (hα1.1 n).1 a b; dsimp only at h; rw [h, hf1a])
      (fun r a => by have h := (hα1.1 n).2 r a; dsimp only at h; rw [h, hf1s])
  · exact O.delta_counit_left μ (fun y => f2 (α2 y))
      (fun a b => by have h := (hα2.1 n).1 a b; dsimp only at h; rw [h, hf2a])
      (fun r a => by have h := (hα2.1 n).2 r a; dsimp only at h; rw [h, hf2s])

/-! ## Section 2: Part 2 — Obstruction to a Hopf Structure on `End_V` -/

private theorem part2 (ε : Mat2 → Int)
    (hadd : ∀ X Y, ε (mat2Add X Y) = ε X + ε Y)
    (hmul : ∀ X Y, ε (mat2Mul X Y) = ε X * ε Y) :
    ε mat2One ≠ 1 := by
  intro h1
  let e11 : Mat2 := ⟨1, 0, 0, 0⟩
  let e12 : Mat2 := ⟨0, 1, 0, 0⟩
  let e21 : Mat2 := ⟨0, 0, 1, 0⟩
  let e22 : Mat2 := ⟨0, 0, 0, 1⟩
  let z0 : Mat2 := ⟨0, 0, 0, 0⟩
  have hz : ε z0 = 0 := by
    have hzz : mat2Add z0 z0 = z0 := rfl
    have he := hadd z0 z0
    rw [hzz] at he
    have hsub : ε z0 + -(ε z0) = (ε z0 + ε z0) + -(ε z0) := congrArg (· + -(ε z0)) he
    rw [Int.add_right_neg, Int.add_assoc, Int.add_right_neg, Int.add_zero] at hsub
    exact hsub.symm
  have hm1 : mat2Mul e12 e21 = e11 := rfl
  have hm2 : mat2Mul e21 e12 = e22 := rfl
  have hm0 : mat2Mul e11 e22 = z0 := rfl
  have ha12 : mat2Add e11 e22 = mat2One := rfl
  have heq : ε e11 = ε e22 := by
    calc
      ε e11 = ε (mat2Mul e12 e21) := congrArg ε hm1.symm
      _ = ε e12 * ε e21 := hmul e12 e21
      _ = ε e21 * ε e12 := Int.mul_comm _ _
      _ = ε (mat2Mul e21 e12) := (hmul e21 e12).symm
      _ = ε e22 := congrArg ε hm2
  have hsq : ε e11 * ε e11 = 0 := by
    calc
      ε e11 * ε e11 = ε e11 * ε e22 := by rw [← heq]
      _ = ε (mat2Mul e11 e22) := (hmul e11 e22).symm
      _ = ε z0 := congrArg ε hm0
      _ = 0 := hz
  have h11 : ε e11 = 0 := by
    rcases Int.mul_eq_zero.mp hsq with h | h <;> exact h
  have h22 : ε e22 = 0 := heq.symm.trans h11
  have hsum : ε mat2One = ε e11 + ε e22 := by
    rw [← ha12, hadd]
  rw [h1, h11, h22] at hsum
  exact absurd hsum (by decide)

/-! ## Section 3: Part 3 — Maurer–Cartan Tensor Product in a dg-Algebra -/

private theorem mod_add4 {R : Type} [CommRing R] (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_assoc]
  congr 1
  rw [← M.add_assoc, M.add_comm b c, M.add_assoc]

private theorem part3 (R : Type) [CommRing R] (A : DGAlg R) (φ1 φ2 : A.odd.carrier)
    (h1 : IsMC A φ1) (h2 : IsMC A φ2)
    (hanti : A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero) :
    IsMC A (A.odd.add φ1 φ2) := by
  unfold IsMC at h1 h2 ⊢
  rw [A.dO_lin.1, A.mulOO_add_L, A.mulOO_add_R, A.mulOO_add_R]
  have hswap : A.even.add (A.even.add (A.mulOO φ1 φ1) (A.mulOO φ2 φ2))
      (A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1)) =
      A.even.add (A.even.add (A.mulOO φ1 φ1) (A.mulOO φ2 φ2)) (A.even.zero) := by
    rw [hanti]
  calc
    A.even.add (A.even.add (A.dO φ1) (A.dO φ2))
        (A.even.add (A.even.add (A.mulOO φ1 φ1) (A.mulOO φ1 φ2))
          (A.even.add (A.mulOO φ2 φ1) (A.mulOO φ2 φ2)))
      = A.even.add (A.even.add (A.dO φ1) (A.dO φ2))
          (A.even.add (A.even.add (A.mulOO φ1 φ1) (A.mulOO φ2 φ2))
            (A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1))) := by
        congr 1
        rw [A.even.add_comm (A.mulOO φ2 φ1) (A.mulOO φ2 φ2)]
        exact mod_add4 A.even _ _ _ _
    _ = A.even.add (A.even.add (A.dO φ1) (A.dO φ2))
          (A.even.add (A.mulOO φ1 φ1) (A.mulOO φ2 φ2)) := by
        rw [hswap, A.even.add_zero]
    _ = A.even.add (A.even.add (A.dO φ1) (A.mulOO φ1 φ1))
          (A.even.add (A.dO φ2) (A.mulOO φ2 φ2)) := by
        exact mod_add4 A.even _ _ _ _
    _ = A.even.zero := by
        rw [h1, h2, A.even.zero_add]

/-! ## Section 4: Part 4 — Concrete Non-Trivial dg-Algebra Witness over `ℤ` -/

private structure FourInt where
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int

private def fourIntMod : RMod Int where
  carrier := FourInt
  zero := ⟨0, 0, 0, 0⟩
  add := fun a b => ⟨a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3, a.x4 + b.x4⟩
  neg := fun a => ⟨-a.x1, -a.x2, -a.x3, -a.x4⟩
  smul := fun r a => ⟨r * a.x1, r * a.x2, r * a.x3, r * a.x4⟩
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp [Int.add_assoc]
  add_comm := fun a b => by
    cases a; cases b
    simp [Int.add_comm]
  zero_add := fun a => by
    cases a; simp
  add_zero := fun a => by
    cases a; simp
  add_neg_cancel := fun a => by
    cases a; simp
  smul_add := fun r a b => by
    cases a; cases b; simp [Int.mul_add]
  add_smul := fun r s a => by
    cases a; simp [Int.add_mul]
  mul_smul := fun r s a => by
    cases a; simp [Int.mul_assoc]
  one_smul := fun a => by
    cases a; simp

private theorem int_sub_add (x1 x2 y1 y2 : Int) :
    (x2 + y2) - (x1 + y1) = (x2 - x1) + (y2 - y1) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
  rw [Int.add_assoc, Int.add_left_comm y2 (-x1) (-y1), ← Int.add_assoc]

private theorem int_leibniz_EE (a1 a2 b1 b2 : Int) :
    a2 * b2 - a1 * b1 = (a2 - a1) * b2 + a1 * (b2 - b1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.add_assoc, Int.add_left_comm (-(a1 * b2)) (a1 * b2) (-(a1 * b1))]
  rw [← Int.add_assoc (a1 * b2) (-(a1 * b2)) (-(a1 * b1)), Int.add_right_neg, Int.zero_add]

private theorem int_leibniz_OE (a2 b1 b2 : Int) :
    a2 * b1 = a2 * b2 + -(a2 * (b2 - b1)) := by
  rw [Int.mul_sub, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]

/-- `ℤ/2ℤ`-graded dg-algebra `M₂(ℤ) × M₂(ℤ)` with diagonal even part, off-diagonal odd part,
    and inner differential `d = [D, -]` for `D = (E₁₂, E₁₂)`. -/
private def blockDGAlg : DGAlg Int where
  even := fourIntMod
  odd := fourIntMod
  one := ⟨1, 1, 1, 1⟩
  mulEE := fun a b => ⟨a.x1 * b.x1, a.x2 * b.x2, a.x3 * b.x3, a.x4 * b.x4⟩
  mulEO := fun a b => ⟨a.x1 * b.x1, a.x2 * b.x2, a.x3 * b.x3, a.x4 * b.x4⟩
  mulOE := fun a b => ⟨a.x1 * b.x2, a.x2 * b.x1, a.x3 * b.x4, a.x4 * b.x3⟩
  mulOO := fun a b => ⟨a.x1 * b.x2, a.x2 * b.x1, a.x3 * b.x4, a.x4 * b.x3⟩
  dE := fun a => ⟨a.x2 - a.x1, 0, a.x4 - a.x3, 0⟩
  dO := fun a => ⟨a.x2, a.x2, a.x4, a.x4⟩
  mulEE_assoc := fun a b c => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    congr 1 <;> exact Int.mul_assoc _ _ _
  mulEO_assoc := fun a b c => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    congr 1 <;> exact Int.mul_assoc _ _ _
  mulOE_assoc := fun a b c => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    congr 1 <;> exact Int.mul_assoc _ _ _
  mulOO_assoc_L := fun a b c => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    congr 1 <;> exact Int.mul_assoc _ _ _
  mulOO_assoc_R := fun a b c => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
    congr 1 <;> exact Int.mul_assoc _ _ _
  one_mulE := fun a => by
    rcases a with ⟨a1, a2, a3, a4⟩
    congr 1 <;> exact Int.one_mul _
  one_mulO := fun a => by
    rcases a with ⟨a1, a2, a3, a4⟩
    congr 1 <;> exact Int.one_mul _
  mulE_one := fun a => by
    rcases a with ⟨a1, a2, a3, a4⟩
    congr 1 <;> exact Int.mul_one _
  mulO_one := fun a => by
    rcases a with ⟨a1, a2, a3, a4⟩
    congr 1 <;> exact Int.mul_one _
  dE_lin :=
    ⟨fun a b => by
      rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
      change FourInt.mk ((a2 + b2) - (a1 + b1)) 0 ((a4 + b4) - (a3 + b3)) 0 =
        FourInt.mk ((a2 - a1) + (b2 - b1)) (0 + 0) ((a4 - a3) + (b4 - b3)) (0 + 0)
      congr 1
      · exact int_sub_add a1 a2 b1 b2
      · exact int_sub_add a3 a4 b3 b4,
     fun r a => by
      rcases a with ⟨a1, a2, a3, a4⟩
      change FourInt.mk (r * a2 - r * a1) 0 (r * a4 - r * a3) 0 =
        FourInt.mk (r * (a2 - a1)) (r * 0) (r * (a4 - a3)) (r * 0)
      congr 1
      · exact (Int.mul_sub r a2 a1).symm
      · exact (Int.mul_zero r).symm
      · exact (Int.mul_sub r a4 a3).symm
      · exact (Int.mul_zero r).symm⟩
  dO_lin :=
    ⟨fun a b => by rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rfl,
     fun r a => by rcases a with ⟨a1, a2, a3, a4⟩; rfl⟩
  d_sq_E := fun a => by rcases a with ⟨a1, a2, a3, a4⟩; rfl
  d_sq_O := fun a => by
    rcases a with ⟨a1, a2, a3, a4⟩
    change FourInt.mk (a2 - a2) 0 (a4 - a4) 0 = ⟨0, 0, 0, 0⟩
    congr 1
    · exact Int.sub_self a2
    · exact Int.sub_self a4
  mulEE_add_L := fun a1 a2 b => by
    rcases a1 with ⟨x1, x2, x3, x4⟩; rcases a2 with ⟨y1, y2, y3, y4⟩; rcases b with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.add_mul _ _ _
  mulEE_add_R := fun a b1 b2 => by
    rcases a with ⟨x1, x2, x3, x4⟩; rcases b1 with ⟨y1, y2, y3, y4⟩; rcases b2 with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.mul_add _ _ _
  mulOO_add_L := fun a1 a2 b => by
    rcases a1 with ⟨x1, x2, x3, x4⟩; rcases a2 with ⟨y1, y2, y3, y4⟩; rcases b with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.add_mul _ _ _
  mulOO_add_R := fun a b1 b2 => by
    rcases a with ⟨x1, x2, x3, x4⟩; rcases b1 with ⟨y1, y2, y3, y4⟩; rcases b2 with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.mul_add _ _ _
  mulEO_add_L := fun a1 a2 b => by
    rcases a1 with ⟨x1, x2, x3, x4⟩; rcases a2 with ⟨y1, y2, y3, y4⟩; rcases b with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.add_mul _ _ _
  mulEO_add_R := fun a b1 b2 => by
    rcases a with ⟨x1, x2, x3, x4⟩; rcases b1 with ⟨y1, y2, y3, y4⟩; rcases b2 with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.mul_add _ _ _
  mulOE_add_L := fun a1 a2 b => by
    rcases a1 with ⟨x1, x2, x3, x4⟩; rcases a2 with ⟨y1, y2, y3, y4⟩; rcases b with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.add_mul _ _ _
  mulOE_add_R := fun a b1 b2 => by
    rcases a with ⟨x1, x2, x3, x4⟩; rcases b1 with ⟨y1, y2, y3, y4⟩; rcases b2 with ⟨z1, z2, z3, z4⟩
    congr 1 <;> exact Int.mul_add _ _ _
  d_leibniz_EE := fun a b => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    change FourInt.mk (a2 * b2 - a1 * b1) 0 (a4 * b4 - a3 * b3) 0 =
      FourInt.mk ((a2 - a1) * b2 + a1 * (b2 - b1)) (0 * b1 + a2 * 0)
        ((a4 - a3) * b4 + a3 * (b4 - b3)) (0 * b3 + a4 * 0)
    congr 1
    · exact int_leibniz_EE a1 a2 b1 b2
    · rw [Int.zero_mul, Int.mul_zero, Int.add_zero]
    · exact int_leibniz_EE a3 a4 b3 b4
    · rw [Int.zero_mul, Int.mul_zero, Int.add_zero]
  d_leibniz_EO := fun a b => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    change FourInt.mk (a2 * b2) (a2 * b2) (a4 * b4) (a4 * b4) =
      FourInt.mk ((a2 - a1) * b2 + a1 * b2) (0 * b1 + a2 * b2)
        ((a4 - a3) * b4 + a3 * b4) (0 * b3 + a4 * b4)
    congr 1
    · rw [Int.sub_mul, Int.sub_add_cancel]
    · rw [Int.zero_mul, Int.zero_add]
    · rw [Int.sub_mul, Int.sub_add_cancel]
    · rw [Int.zero_mul, Int.zero_add]
  d_leibniz_OE := fun a b => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    change FourInt.mk (a2 * b1) (a2 * b1) (a4 * b3) (a4 * b3) =
      FourInt.mk (a2 * b1 + -(a1 * 0)) (a2 * b2 + -(a2 * (b2 - b1)))
        (a4 * b3 + -(a3 * 0)) (a4 * b4 + -(a4 * (b4 - b3)))
    congr 1
    · rw [Int.mul_zero, Int.neg_zero, Int.add_zero]
    · exact int_leibniz_OE a2 b1 b2
    · rw [Int.mul_zero, Int.neg_zero, Int.add_zero]
    · exact int_leibniz_OE a4 b3 b4
  d_leibniz_OO := fun a b => by
    rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
    change FourInt.mk (a2 * b1 - a1 * b2) 0 (a4 * b3 - a3 * b4) 0 =
      FourInt.mk (a2 * b1 + -(a1 * b2)) (a2 * b2 + -(a2 * b2))
        (a4 * b3 + -(a3 * b4)) (a4 * b4 + -(a4 * b4))
    congr 1 <;> exact (Int.add_right_neg _).symm

private theorem part4 :
    ∃ (A : DGAlg Int) (φ1 φ2 : A.odd.carrier),
      φ1 ≠ A.odd.zero ∧ φ2 ≠ A.odd.zero ∧ A.odd.add φ1 φ2 ≠ A.odd.zero ∧
      IsMC A φ1 ∧ IsMC A φ2 ∧
      A.even.add (A.mulOO φ1 φ2) (A.mulOO φ2 φ1) = A.even.zero ∧
      IsMC A (A.odd.add φ1 φ2) := by
  let φ1 : FourInt := ⟨-1, 1, 0, 0⟩
  let φ2 : FourInt := ⟨0, 0, -1, 1⟩
  have hne1 : φ1 ≠ blockDGAlg.odd.zero := by
    intro h
    have hx := congrArg FourInt.x2 h
    exact absurd hx (by decide)
  have hne2 : φ2 ≠ blockDGAlg.odd.zero := by
    intro h
    have hx := congrArg FourInt.x4 h
    exact absurd hx (by decide)
  have hne12 : blockDGAlg.odd.add φ1 φ2 ≠ blockDGAlg.odd.zero := by
    intro h
    have hx := congrArg FourInt.x2 h
    exact absurd hx (by decide)
  have hmc1 : IsMC blockDGAlg φ1 := rfl
  have hmc2 : IsMC blockDGAlg φ2 := rfl
  have hanti : blockDGAlg.even.add (blockDGAlg.mulOO φ1 φ2) (blockDGAlg.mulOO φ2 φ1) =
      blockDGAlg.even.zero := rfl
  exact ⟨blockDGAlg, φ1, φ2, hne1, hne2, hne12, hmc1, hmc2, hanti,
         part3 Int blockDGAlg φ1 φ2 hmc1 hmc2 hanti⟩

end OMA.P_mo_285803

/-- Complete proof of `OMA.S_mo_285803.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_285803.main :=
  ⟨OMA.P_mo_285803.part1a,
   OMA.P_mo_285803.part1b,
   OMA.P_mo_285803.part2,
   OMA.P_mo_285803.part3,
   OMA.P_mo_285803.part4⟩
