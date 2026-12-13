import OMAStatements.S_mo_168078

/-!
# Proof for MathOverflow 168078: Shuffle Relations for `C_∞`-Modules

Pure constructive proof (zero `Classical.choice`) of all three parts of `OMA.S_mo_168078.main`.
-/

namespace OMA.P_mo_168078

open OMA.S_mo_168078

private theorem koszulSign_comm (p q : Nat) : koszulSign p q = koszulSign q p := by
  unfold koszulSign
  by_cases hp : p % 2 = 1 <;> by_cases hq : q % 2 = 1 <;> simp [hp, hq]

private theorem koszulSign_mul_self (p q : Nat) : koszulSign p q * koszulSign p q = 1 := by
  unfold koszulSign
  by_cases hp : p % 2 = 1 <;> by_cases hq : q % 2 = 1 <;> simp [hp, hq]

private theorem koszulSign_add_mul (p q r : Nat) :
    koszulSign p (q + r) * koszulSign p q = koszulSign r p := by
  unfold koszulSign
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;>
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
  have hqr : (q + r) % 2 = (q % 2 + r % 2) % 2 := Nat.add_mod q r 2 <;>
  simp [hp, hq, hr, hqr]

private theorem part1 (A : ShiftedAlg) (M : ZModData)
    (f : A.Carrier → A.Carrier → A.Carrier → M.Carrier)
    (p q r : Nat) (a b c : A.Carrier) :
    sh21Eval (A := A) (M := M) f q r p b c a =
      M.smul (koszulSign p (q + r)) (sh12Eval (A := A) (M := M) f p q r a b c) := by
  unfold sh21Eval sh12Eval
  rw [M.smul_add, M.smul_add, ← M.mul_smul, ← M.mul_smul]
  rw [koszulSign_mul_self, M.one_smul, koszulSign_add_mul, koszulSign_comm (q + r) p]
  calc M.add (M.add (f b c a) (M.smul (koszulSign r p) (f b a c)))
             (M.smul (koszulSign p (q + r)) (f a b c))
      = M.add (M.smul (koszulSign p (q + r)) (f a b c))
              (M.add (M.smul (koszulSign r p) (f b a c)) (f b c a)) := by
          rw [M.add_comm (M.add (f b c a) _), M.add_comm (f b c a)]
    _ = M.add (M.add (M.smul (koszulSign p (q + r)) (f a b c))
                     (M.smul (koszulSign r p) (f b a c)))
              (f b c a) := (M.add_assoc _ _ _).symm

private theorem add_zero_right (M : ZModData) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem add_four_interchange (M : ZModData) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc M.add (M.add a b) (M.add c d)
      = M.add a (M.add b (M.add c d)) := M.add_assoc a b (M.add c d)
    _ = M.add a (M.add (M.add b c) d) := by rw [← M.add_assoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.add_comm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.add_assoc c b d]
    _ = M.add (M.add a c) (M.add b d) := (M.add_assoc a c (M.add b d)).symm

private theorem b1_zero {A : ShiftedAlg} (M : AInftyMod3 A) : M.b1 M.zero = M.zero := by
  have h : M.b1 M.zero = M.add (M.b1 M.zero) (M.b1 M.zero) := by
    calc M.b1 M.zero = M.b1 (M.add M.zero M.zero) := by rw [M.zero_add]
      _ = M.add (M.b1 M.zero) (M.b1 M.zero) := M.b1_add M.zero M.zero
  calc M.b1 M.zero
      = M.add (M.b1 M.zero) M.zero := (add_zero_right M.toZModData _).symm
    _ = M.add (M.b1 M.zero) (M.add (M.b1 M.zero) (M.neg (M.b1 M.zero))) := by rw [M.add_neg]
    _ = M.add (M.add (M.b1 M.zero) (M.b1 M.zero)) (M.neg (M.b1 M.zero)) := (M.add_assoc _ _ _).symm
    _ = M.add (M.b1 M.zero) (M.neg (M.b1 M.zero)) := by rw [← h]
    _ = M.zero := M.add_neg _

private theorem part2 (A : ShiftedAlg) (hA : IsCInftyAlg2 A) (M : AInftyMod3 A) :
    (∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
      M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
      M.add (M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)))
            (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b)) = M.zero) ∧
    (IsCInftyMod3 M →
      ∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
        M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
        M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)) = M.zero) ∧
    ((∀ x a b, M.b3 x a b = M.zero) → IsCInftyMod3 M) := by
  have hMain : ∀ {r p q : Nat} {x : M.Carrier} {a b : A.Carrier},
      M.IsHomog r x → A.IsHomog p a → A.IsHomog q b →
      M.add (M.add (M.b2 (M.b2 x a) b) (M.smul (koszulSign p q) (M.b2 (M.b2 x b) a)))
            (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b)) = M.zero := by
    intro r p q x a b hx ha hb
    let s : Int := koszulSign p q
    let sr : Int := koszulSign r 1
    have h1 := M.stasheff3 hx a b
    have h2 := M.stasheff3 hx b a
    have h2s : M.smul s (M.add (M.add (M.b1 (M.b3 x b a)) (M.b3 (M.b1 x) b a))
        (M.add (M.b2 (M.b2 x b) a) (M.smul sr (M.b2 x (A.b2 b a))))) = M.zero := by
      rw [h2, M.smul_zero]
    have hsum : M.add
        (M.add (M.add (M.b1 (M.b3 x a b)) (M.b3 (M.b1 x) a b))
               (M.add (M.b2 (M.b2 x a) b) (M.smul sr (M.b2 x (A.b2 a b)))))
        (M.smul s (M.add (M.add (M.b1 (M.b3 x b a)) (M.b3 (M.b1 x) b a))
                         (M.add (M.b2 (M.b2 x b) a) (M.smul sr (M.b2 x (A.b2 b a)))))) = M.zero := by
      rw [h1, h2s, M.zero_add]
    have hcancel_b2 :
        M.add (M.smul sr (M.b2 x (A.b2 a b))) (M.smul s (M.smul sr (M.b2 x (A.b2 b a)))) = M.zero := by
      rw [← M.mul_smul s sr, Int.mul_comm s sr, M.mul_smul sr s, ← M.smul_add sr]
      rw [← M.b2_smul_right x s (A.b2 b a), ← M.b2_add_right x (A.b2 a b) (A.smul s (A.b2 b a))]
      have hcomm : A.add (A.b2 a b) (A.smul s (A.b2 b a)) = A.zero := hA ha hb
      rw [hcomm, M.b2_zero_right, M.smul_zero]
    rw [M.smul_add, M.smul_add, M.smul_add] at hsum
    rw [add_four_interchange M.toZModData] at hsum
    rw [add_four_interchange M.toZModData (M.b1 (M.b3 x a b))] at hsum
    rw [add_four_interchange M.toZModData (M.b2 (M.b2 x a) b)] at hsum
    rw [hcancel_b2, add_zero_right M.toZModData] at hsum
    have hb1_sh : M.add (M.b1 (M.b3 x a b)) (M.smul s (M.b1 (M.b3 x b a))) =
        M.b1 (sh11Mod M p q x a b) := by
      unfold sh11Mod
      rw [M.b1_add, M.b1_smul]
    rw [hb1_sh] at hsum
    change M.add (M.add (M.b1 (sh11Mod M p q x a b)) (sh11Mod M p q (M.b1 x) a b))
                 (M.add (M.b2 (M.b2 x a) b) (M.smul s (M.b2 (M.b2 x b) a))) = M.zero at hsum
    rw [M.add_comm] at hsum
    exact hsum
  refine ⟨hMain, ?_, ?_⟩
  · intro hC r p q x a b hx ha hb
    have h := hMain hx ha hb
    rw [hC ha hb x, hC ha hb (M.b1 x), b1_zero M, M.zero_add, add_zero_right M.toZModData] at h
    exact h
  · intro hb3 p q a b _ _ x
    unfold sh11Mod
    rw [hb3 x a b, hb3 x b a, M.smul_zero, M.zero_add]

private def ext2ShiftedAlg : ShiftedAlg where
  Carrier := Ext2Carrier
  zero := (0, 0, 0, 0)
  add x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
  neg x := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
  smul k x := (k * x.1, k * x.2.1, k * x.2.2.1, k * x.2.2.2)
  add_assoc x y z := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩; rcases z with ⟨z0, z1, z2, z3⟩
    exact Prod.ext (Int.add_assoc x0 y0 z0)
      (Prod.ext (Int.add_assoc x1 y1 z1)
        (Prod.ext (Int.add_assoc x2 y2 z2) (Int.add_assoc x3 y3 z3)))
  zero_add x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    exact Prod.ext (Int.zero_add x0)
      (Prod.ext (Int.zero_add x1) (Prod.ext (Int.zero_add x2) (Int.zero_add x3)))
  add_comm x y := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    exact Prod.ext (Int.add_comm x0 y0)
      (Prod.ext (Int.add_comm x1 y1) (Prod.ext (Int.add_comm x2 y2) (Int.add_comm x3 y3)))
  add_neg x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    exact Prod.ext (Int.add_right_neg x0)
      (Prod.ext (Int.add_right_neg x1)
        (Prod.ext (Int.add_right_neg x2) (Int.add_right_neg x3)))
  one_smul x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    exact Prod.ext (Int.one_mul x0)
      (Prod.ext (Int.one_mul x1) (Prod.ext (Int.one_mul x2) (Int.one_mul x3)))
  neg_one_smul x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    exact Prod.ext (Int.neg_one_mul x0)
      (Prod.ext (Int.neg_one_mul x1) (Prod.ext (Int.neg_one_mul x2) (Int.neg_one_mul x3)))
  smul_zero c := by
    exact Prod.ext (Int.mul_zero c)
      (Prod.ext (Int.mul_zero c) (Prod.ext (Int.mul_zero c) (Int.mul_zero c)))
  smul_add c x y := by
    rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
    exact Prod.ext (Int.mul_add c x0 y0)
      (Prod.ext (Int.mul_add c x1 y1)
        (Prod.ext (Int.mul_add c x2 y2) (Int.mul_add c x3 y3)))
  mul_smul c d x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    exact Prod.ext (Int.mul_assoc c d x0)
      (Prod.ext (Int.mul_assoc c d x1)
        (Prod.ext (Int.mul_assoc c d x2) (Int.mul_assoc c d x3)))
  IsHomog := ext2IsHomog
  b2 := ext2BarMul
  b2_add_left a b c := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
    refine Prod.ext (Int.add_mul a0 b0 c0) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      dsimp only [ext2BarMul] <;>
      simp only [Int.add_mul, Int.sub_eq_add_neg, Int.neg_add] <;>
      omega
  b2_add_right a b c := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
    refine Prod.ext (Int.mul_add a0 b0 c0) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      dsimp only [ext2BarMul] <;>
      simp only [Int.mul_add, Int.sub_eq_add_neg, Int.neg_add] <;>
      omega
  b2_smul_left k a b := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    refine Prod.ext (Int.mul_assoc k a0 b0) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      dsimp only [ext2BarMul] <;>
      simp only [Int.mul_sub, Int.mul_add, Int.mul_assoc]
  b2_smul_right k a b := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      dsimp only [ext2BarMul] <;>
      simp only [Int.mul_sub, Int.mul_add, Int.mul_left_comm]

private theorem ext2_isCInftyAlg2 : IsCInftyAlg2 ext2ShiftedAlg := by
  intro p q a b ha hb
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  match p, q with
  | 1, 1 =>
    rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    rw [show koszulSign 1 1 = -1 from rfl]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero,
      Int.neg_one_mul, Int.mul_comm a0 b0, Int.add_right_neg]
  | 1, 2 =>
    rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    rw [show koszulSign 1 2 = 1 from rfl]
    simp only [Int.zero_mul, Int.mul_zero, Int.zero_sub, Int.sub_zero, Int.add_zero,
      Int.one_mul, Int.mul_comm a0 b1, Int.mul_comm a0 b2, Int.add_right_neg]
  | 1, 3 =>
    rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    rw [show koszulSign 1 3 = -1 from rfl]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero, Int.zero_add,
      Int.neg_one_mul, Int.mul_comm a0 b3, Int.add_right_neg]
  | 2, 1 =>
    rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    rw [show koszulSign 2 1 = 1 from rfl]
    simp only [Int.zero_mul, Int.mul_zero, Int.zero_sub, Int.sub_zero, Int.add_zero,
      Int.one_mul, Int.mul_comm a1 b0, Int.mul_comm a2 b0, Int.add_left_neg]
  | 2, 2 =>
    rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    rw [show koszulSign 2 2 = 1 from rfl]
    simp only [Int.zero_mul, Int.mul_zero, Int.zero_sub, Int.sub_zero, Int.add_zero,
      Int.one_mul, Int.mul_comm b1 a2, Int.mul_comm b2 a1]
    congr 1; congr 1; congr 1; omega
  | 2, 3 =>
    rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
  | 3, 1 =>
    rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    rw [show koszulSign 3 1 = -1 from rfl]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero, Int.zero_add,
      Int.neg_one_mul, Int.mul_comm a3 b0, Int.add_right_neg]
  | 3, 2 =>
    rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
  | 3, 3 =>
    rcases ha with ⟨rfl, rfl, rfl⟩; rcases hb with ⟨rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
  | 0, _ | _ + 4, _ =>
    rcases ha with ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
  | 1, 0 | 1, _ + 4 | 2, 0 | 2, _ + 4 | 3, 0 | 3, _ + 4 =>
    rcases hb with ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [ext2ShiftedAlg, ext2BarMul]
    simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]

private def ext2CInftyMod : AInftyMod3 ext2ShiftedAlg where
  Carrier := Int
  zero := 0
  add x y := x + y
  neg x := -x
  smul k x := k * x
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  one_smul := Int.one_mul
  neg_one_smul := Int.neg_one_mul
  smul_zero := Int.mul_zero
  smul_add := Int.mul_add
  mul_smul := Int.mul_assoc
  IsHomog _ _ := True
  b1 _ := 0
  b2 _ _ := 0
  b3 x a b := x * (a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1)
  b1_add _ _ := rfl
  b1_smul k _ := (Int.mul_zero k).symm
  b2_add_right _ _ _ := rfl
  b2_smul_right _ k _ := (Int.mul_zero k).symm
  b2_zero_right _ := rfl
  stasheff1 _ := rfl
  stasheff2 _ _ := rfl
  stasheff3 _ a b := by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]

private def ext2NonCInftyMod : AInftyMod3 ext2ShiftedAlg where
  Carrier := Int
  zero := 0
  add x y := x + y
  neg x := -x
  smul k x := k * x
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  one_smul := Int.one_mul
  neg_one_smul := Int.neg_one_mul
  smul_zero := Int.mul_zero
  smul_add := Int.mul_add
  mul_smul := Int.mul_assoc
  IsHomog _ _ := True
  b1 _ := 0
  b2 _ _ := 0
  b3 x a b := x * (a.2.1 * b.2.1)
  b1_add _ _ := rfl
  b1_smul k _ := (Int.mul_zero k).symm
  b2_add_right _ _ _ := rfl
  b2_smul_right _ k _ := (Int.mul_zero k).symm
  b2_zero_right _ := rfl
  stasheff1 _ := rfl
  stasheff2 _ _ := rfl
  stasheff3 _ a b := by
    rcases a with ⟨a0, a1, a2, a3⟩
    rcases b with ⟨b0, b1, b2, b3⟩
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]

private theorem part3 :
    ∃ (A : ShiftedAlg) (hC : A.Carrier = Ext2Carrier),
      (∀ d x, A.IsHomog d x ↔ ext2IsHomog d (cast hC x)) ∧
      (∀ x y, cast hC (A.b2 x y) = ext2BarMul (cast hC x) (cast hC y)) ∧
      IsCInftyAlg2 A ∧
      (∃ M₁ : AInftyMod3 A, IsCInftyMod3 M₁ ∧ ∃ x a b, M₁.b3 x a b ≠ M₁.zero) ∧
      (∃ M₂ : AInftyMod3 A, ¬ IsCInftyMod3 M₂) := by
  refine ⟨ext2ShiftedAlg, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, ext2_isCInftyAlg2, ?_, ?_⟩
  · refine ⟨ext2CInftyMod, ?_, (1 : Int), (0, 1, 0, 0), (0, 0, 1, 0), ?_⟩
    · intro p q a b ha hb (x : Int)
      rcases a with ⟨a0, a1, a2, a3⟩
      rcases b with ⟨b0, b1, b2, b3⟩
      match p, q with
      | 2, 2 =>
        change x * (a1 * b2 - a2 * b1) + 1 * (x * (b1 * a2 - b2 * a1)) = 0
        rw [Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b1 a2, Int.mul_comm b2 a1]
        omega
      | 1, _ =>
        rcases ha with ⟨rfl, rfl, rfl⟩
        dsimp only [sh11Mod, ext2CInftyMod]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
      | 3, _ =>
        rcases ha with ⟨rfl, rfl, rfl⟩
        dsimp only [sh11Mod, ext2CInftyMod]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
      | 0, _ | _ + 4, _ =>
        rcases ha with ⟨rfl, rfl, rfl, rfl⟩
        dsimp only [sh11Mod, ext2CInftyMod]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
      | 2, 1 =>
        rcases hb with ⟨rfl, rfl, rfl⟩
        dsimp only [sh11Mod, ext2CInftyMod]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
      | 2, 3 =>
        rcases hb with ⟨rfl, rfl, rfl⟩
        dsimp only [sh11Mod, ext2CInftyMod]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
      | 2, 0 | 2, _ + 4 =>
        rcases hb with ⟨rfl, rfl, rfl, rfl⟩
        dsimp only [sh11Mod, ext2CInftyMod]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.add_zero]
    · show (1 : Int) * (1 * 1 - 0 * 0) ≠ 0
      decide
  · refine ⟨ext2NonCInftyMod, ?_⟩
    intro hC
    have ha : ext2ShiftedAlg.IsHomog 2 (0, 1, 0, 0) := ⟨rfl, rfl⟩
    have h0 : (1 : Int) * (1 * 1) + 1 * ((1 : Int) * (1 * 1)) = 0 := hC ha ha (1 : Int)
    exact absurd h0 (by decide)

end OMA.P_mo_168078

theorem OMA.solution : type_of% @OMA.S_mo_168078.main :=
  ⟨OMA.P_mo_168078.part1, OMA.P_mo_168078.part2, OMA.P_mo_168078.part3⟩
