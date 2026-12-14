import OMAStatements.S_mo_324134

/-!
# Proof for mo-324134: Homotopy Maurer–Cartan Elements as Perturbations of Strict Maurer–Cartan Elements

Constructive (zero `Classical.choice`) proof of all five parts of `OMA.S_mo_324134.main`.
-/

namespace OMA.S_mo_324134.Proof

open OMA.S_mo_324134

/-! ## Part 0: `QVec` and `LInf3` multilinearity helpers -/

private theorem v_add_zero (V : QVec) (a : V.carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private theorem v_add_left_cancel (V : QVec) {a b c : V.carrier}
    (h : V.add a b = V.add a c) : b = c := by
  calc b = V.add V.zero b := (V.zero_add b).symm
    _ = V.add (V.add (V.neg a) a) b := by rw [V.add_left_neg]
    _ = V.add (V.neg a) (V.add a b) := V.add_assoc _ _ _
    _ = V.add (V.neg a) (V.add a c) := by rw [h]
    _ = V.add (V.add (V.neg a) a) c := (V.add_assoc _ _ _).symm
    _ = V.add V.zero c := by rw [V.add_left_neg]
    _ = c := V.zero_add c

private theorem v_zero_smul (V : QVec) (a : V.carrier) : V.smul 0 a = V.zero := by
  apply v_add_left_cancel V (a := V.smul 0 a)
  rw [← V.add_smul, Rat.zero_add 0, v_add_zero]

private theorem v_smul_zero (V : QVec) (r : Rat) : V.smul r V.zero = V.zero := by
  apply v_add_left_cancel V (a := V.smul r V.zero)
  rw [← V.smul_add, V.zero_add, v_add_zero]

private theorem v_add_self (V : QVec) (a : V.carrier) : V.add a a = V.smul 2 a := by
  calc V.add a a = V.add (V.smul 1 a) (V.smul 1 a) := by rw [V.one_smul]
    _ = V.smul (1 + 1) a := (V.add_smul 1 1 a).symm
    _ = V.smul 2 a := by rw [show (1 : Rat) + 1 = 2 by rw [Rat.add_def]; decide]

private theorem v_add_triple (V : QVec) (a : V.carrier) :
    V.add (V.add a a) a = V.smul 3 a := by
  calc V.add (V.add a a) a
      = V.add (V.smul 2 a) (V.smul 1 a) := by rw [v_add_self, V.one_smul]
    _ = V.smul (2 + 1) a := (V.add_smul 2 1 a).symm
    _ = V.smul 3 a := by rw [show (2 : Rat) + 1 = 3 by rw [Rat.add_def]; decide]

private theorem l₂_add_right (L : LInf3) (a b c : L.V.carrier) :
    L.l₂ a (L.V.add b c) = L.V.add (L.l₂ a b) (L.l₂ a c) := by
  rw [L.l₂_comm, L.l₂_add_left, L.l₂_comm b a, L.l₂_comm c a]

private theorem l₂_smul_right (L : LInf3) (r : Rat) (a b : L.V.carrier) :
    L.l₂ a (L.V.smul r b) = L.V.smul r (L.l₂ a b) := by
  rw [L.l₂_comm, L.l₂_smul_left, L.l₂_comm]

private theorem l₂_zero_left (L : LInf3) (a : L.V.carrier) : L.l₂ L.V.zero a = L.V.zero := by
  calc L.l₂ L.V.zero a = L.l₂ (L.V.smul 0 L.V.zero) a := by rw [v_zero_smul]
    _ = L.V.smul 0 (L.l₂ L.V.zero a) := L.l₂_smul_left _ _ _
    _ = L.V.zero := v_zero_smul _ _

private theorem l₃_swap13 (L : LInf3) (a b c : L.V.carrier) : L.l₃ a b c = L.l₃ c b a := by
  rw [L.l₃_swap12, L.l₃_swap23, L.l₃_swap12]

private theorem l₃_add_2 (L : LInf3) (a b c d : L.V.carrier) :
    L.l₃ a (L.V.add b c) d = L.V.add (L.l₃ a b d) (L.l₃ a c d) := by
  rw [L.l₃_swap12, L.l₃_add_1, L.l₃_swap12 b a d, L.l₃_swap12 c a d]

private theorem l₃_add_3 (L : LInf3) (a b c d : L.V.carrier) :
    L.l₃ a b (L.V.add c d) = L.V.add (L.l₃ a b c) (L.l₃ a b d) := by
  rw [L.l₃_swap23, l₃_add_2, L.l₃_swap23 a c b, L.l₃_swap23 a d b]

private theorem l₃_smul_2 (L : LInf3) (r : Rat) (a b c : L.V.carrier) :
    L.l₃ a (L.V.smul r b) c = L.V.smul r (L.l₃ a b c) := by
  rw [L.l₃_swap12, L.l₃_smul_1, L.l₃_swap12]

private theorem l₃_smul_3 (L : LInf3) (r : Rat) (a b c : L.V.carrier) :
    L.l₃ a b (L.V.smul r c) = L.V.smul r (L.l₃ a b c) := by
  rw [L.l₃_swap23, l₃_smul_2, L.l₃_swap23]

private theorem l₃_zero_1 (L : LInf3) (b c : L.V.carrier) :
    L.l₃ L.V.zero b c = L.V.zero := by
  calc L.l₃ L.V.zero b c = L.l₃ (L.V.smul 0 L.V.zero) b c := by rw [v_zero_smul]
    _ = L.V.smul 0 (L.l₃ L.V.zero b c) := L.l₃_smul_1 _ _ _ _
    _ = L.V.zero := v_zero_smul _ _

/-! ## Part 1–3: Perturbation expansion for strict and homotopy MC elements -/

private theorem mcCurv_add (L : LInf3) (x y : L.V.carrier) :
    mcCurv L (L.V.add x y) =
      L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
                       (L.V.smul (1 / 2) (twist2 L x y y)))
              (L.V.smul (1 / 6) (L.l₃ y y y)) := by
  have : Std.Associative L.V.add := ⟨L.V.add_assoc⟩
  have : Std.Commutative L.V.add := ⟨L.V.add_comm⟩
  dsimp only [mcCurv, twist1, twist2]
  have hl2 : L.V.smul (1 / 2) (L.l₂ (L.V.add x y) (L.V.add x y)) =
      L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₂ x x)) (L.l₂ x y))
              (L.V.smul (1 / 2) (L.l₂ y y)) := by
    rw [L.l₂_add_left, l₂_add_right, l₂_add_right, L.l₂_comm y x]
    rw [L.V.smul_add, L.V.smul_add, L.V.smul_add]
    have hmid : L.V.add (L.V.smul (1 / 2) (L.l₂ x y)) (L.V.smul (1 / 2) (L.l₂ x y)) =
        L.l₂ x y := by
      rw [← L.V.add_smul, show (1 / 2 : Rat) + 1 / 2 = 1 by simp only [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def]; decide, L.V.one_smul]
    calc L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₂ x x)) (L.V.smul (1 / 2) (L.l₂ x y)))
                 (L.V.add (L.V.smul (1 / 2) (L.l₂ x y)) (L.V.smul (1 / 2) (L.l₂ y y)))
        = L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₂ x x))
                           (L.V.add (L.V.smul (1 / 2) (L.l₂ x y)) (L.V.smul (1 / 2) (L.l₂ x y))))
                  (L.V.smul (1 / 2) (L.l₂ y y)) := by ac_rfl
      _ = L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₂ x x)) (L.l₂ x y))
                  (L.V.smul (1 / 2) (L.l₂ y y)) := by rw [hmid]
  have hl3 : L.V.smul (1 / 6) (L.l₃ (L.V.add x y) (L.V.add x y) (L.V.add x y)) =
      L.V.add (L.V.add (L.V.add (L.V.smul (1 / 6) (L.l₃ x x x)) (L.V.smul (1 / 2) (L.l₃ x x y)))
                       (L.V.smul (1 / 2) (L.l₃ x y y)))
              (L.V.smul (1 / 6) (L.l₃ y y y)) := by
    rw [L.l₃_add_1, l₃_add_2, l₃_add_2, l₃_add_3, l₃_add_3, l₃_add_3, l₃_add_3]
    rw [L.l₃_swap23 x y x, L.l₃_swap12 y x x, L.l₃_swap23 x y x]
    rw [L.l₃_swap12 y x y, l₃_swap13 L y y x]
    have hsum : L.V.add (L.V.add (L.V.add (L.l₃ x x x) (L.l₃ x x y))
                                 (L.V.add (L.l₃ x x y) (L.l₃ x y y)))
                        (L.V.add (L.V.add (L.l₃ x x y) (L.l₃ x y y))
                                 (L.V.add (L.l₃ x y y) (L.l₃ y y y))) =
        L.V.add (L.V.add (L.V.add (L.l₃ x x x) (L.V.add (L.V.add (L.l₃ x x y) (L.l₃ x x y)) (L.l₃ x x y)))
                         (L.V.add (L.V.add (L.l₃ x y y) (L.l₃ x y y)) (L.l₃ x y y)))
                (L.l₃ y y y) := by ac_rfl
    rw [hsum, v_add_triple, v_add_triple]
    rw [L.V.smul_add, L.V.smul_add, L.V.smul_add, ← L.V.mul_smul, ← L.V.mul_smul]
    rw [show (1 / 6 : Rat) * 3 = 1 / 2 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide]
  rw [L.l₁_add, hl2, hl3, L.V.smul_add]
  ac_rfl

private theorem strictMC_perturbation (L : LInf3) (x y : L.V.carrier) (hx : IsStrictMC L x) :
    IsHomotopyMC L (L.V.add x y) ↔
      L.V.add (L.V.add (L.V.add (L.V.smul (1 / 6) (L.l₃ x x x)) (twist1 L x y))
                       (L.V.smul (1 / 2) (twist2 L x y y)))
              (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero := by
  dsimp only [IsHomotopyMC]
  rw [mcCurv_add]
  have hcurv : mcCurv L x = L.V.smul (1 / 6) (L.l₃ x x x) := by
    dsimp only [mcCurv]
    rw [hx, L.V.zero_add]
  rw [hcurv]

private theorem homotopyMC_perturbation (L : LInf3) (x y : L.V.carrier) (hx : IsHomotopyMC L x) :
    IsHomotopyMC L (L.V.add x y) ↔
      L.V.add (L.V.add (twist1 L x y) (L.V.smul (1 / 2) (twist2 L x y y)))
              (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero := by
  dsimp only [IsHomotopyMC] at hx ⊢
  rw [mcCurv_add, hx, L.V.zero_add]

/-! ## Part 4: Curved `L_∞` twisting identities -/

private theorem twist1_sq_curved (L : LInf3) (x y : L.V.carrier) :
    L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero := by
  have : Std.Associative L.V.add := ⟨L.V.add_assoc⟩
  have : Std.Commutative L.V.add := ⟨L.V.add_comm⟩
  have h0 : L.l₁ (L.l₁ y) = L.V.zero := L.st1 y
  have h1 : L.V.add (L.V.add (L.l₁ (L.l₂ x y)) (L.l₂ (L.l₁ x) y)) (L.l₂ x (L.l₁ y)) = L.V.zero :=
    L.st2 x y
  have h2 : L.V.add
      (L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₁ (L.l₃ x x y))) (L.l₃ x (L.l₁ x) y))
               (L.V.smul (1 / 2) (L.l₃ x x (L.l₁ y))))
      (L.V.add (L.V.smul (1 / 2) (L.l₂ (L.l₂ x x) y)) (L.l₂ x (L.l₂ x y))) = L.V.zero := by
    have hs := congrArg (L.V.smul (1 / 2)) (L.st3 x x y)
    rw [v_smul_zero] at hs
    rw [L.l₃_swap12 (L.l₁ x) x y, L.l₂_comm (L.l₂ x y) x, L.l₂_comm y x, L.l₂_comm (L.l₂ x y) x] at hs
    have hrearr :
        L.V.add
          (L.V.add (L.V.add (L.l₁ (L.l₃ x x y)) (L.l₃ x (L.l₁ x) y))
                   (L.V.add (L.l₃ x (L.l₁ x) y) (L.l₃ x x (L.l₁ y))))
          (L.V.add (L.V.add (L.l₂ (L.l₂ x x) y) (L.l₂ x (L.l₂ x y))) (L.l₂ x (L.l₂ x y))) =
        L.V.add
          (L.V.add (L.V.add (L.l₁ (L.l₃ x x y)) (L.V.add (L.l₃ x (L.l₁ x) y) (L.l₃ x (L.l₁ x) y)))
                   (L.l₃ x x (L.l₁ y)))
          (L.V.add (L.l₂ (L.l₂ x x) y) (L.V.add (L.l₂ x (L.l₂ x y)) (L.l₂ x (L.l₂ x y)))) := by
      ac_rfl
    rw [hrearr, v_add_self, v_add_self] at hs
    rw [L.V.smul_add, L.V.smul_add, L.V.smul_add, L.V.smul_add,
        ← L.V.mul_smul, ← L.V.mul_smul, show (1 / 2 : Rat) * 2 = 1 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide,
        L.V.one_smul, L.V.one_smul] at hs
    exact hs
  have h3 : L.V.add
      (L.V.add (L.V.smul (1 / 6) (L.l₂ (L.l₃ x x x) y))
               (L.V.smul (1 / 2) (L.l₂ x (L.l₃ x x y))))
      (L.V.add (L.V.smul (1 / 2) (L.l₃ x (L.l₂ x x) y))
               (L.V.smul (1 / 2) (L.l₃ x x (L.l₂ x y)))) = L.V.zero := by
    have hs := congrArg (L.V.smul (1 / 6)) (L.st4 x x x y)
    rw [v_smul_zero] at hs
    rw [L.l₂_comm (L.l₃ x x y) x, L.l₃_swap12 (L.l₂ x x) x y,
        L.l₃_swap12 (L.l₂ x y) x x, L.l₃_swap23 x (L.l₂ x y) x] at hs
    have hrearr :
        L.V.add
          (L.V.add (L.V.add (L.l₂ (L.l₃ x x x) y) (L.l₂ x (L.l₃ x x y)))
                   (L.V.add (L.l₂ x (L.l₃ x x y)) (L.l₂ x (L.l₃ x x y))))
          (L.V.add (L.V.add (L.V.add (L.l₃ x (L.l₂ x x) y) (L.l₃ x (L.l₂ x x) y))
                            (L.V.add (L.l₃ x x (L.l₂ x y)) (L.l₃ x (L.l₂ x x) y)))
                   (L.V.add (L.l₃ x x (L.l₂ x y)) (L.l₃ x x (L.l₂ x y)))) =
        L.V.add
          (L.V.add (L.l₂ (L.l₃ x x x) y)
                   (L.V.add (L.V.add (L.l₂ x (L.l₃ x x y)) (L.l₂ x (L.l₃ x x y))) (L.l₂ x (L.l₃ x x y))))
          (L.V.add (L.V.add (L.V.add (L.l₃ x (L.l₂ x x) y) (L.l₃ x (L.l₂ x x) y)) (L.l₃ x (L.l₂ x x) y))
                   (L.V.add (L.V.add (L.l₃ x x (L.l₂ x y)) (L.l₃ x x (L.l₂ x y))) (L.l₃ x x (L.l₂ x y)))) := by
      ac_rfl
    rw [hrearr, v_add_triple, v_add_triple, v_add_triple] at hs
    rw [L.V.smul_add, L.V.smul_add, L.V.smul_add,
        ← L.V.mul_smul, ← L.V.mul_smul, ← L.V.mul_smul,
        show (1 / 6 : Rat) * 3 = 1 / 2 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide] at hs
    exact hs
  have h4 : L.V.add (L.V.smul (1 / 6) (L.l₃ x (L.l₃ x x x) y))
                    (L.V.smul (1 / 4) (L.l₃ x x (L.l₃ x x y))) = L.V.zero := by
    have hs := congrArg (L.V.smul (1 / 24)) (L.st5 x x x x y)
    rw [v_smul_zero] at hs
    rw [L.l₃_swap12 (L.l₃ x x x) x y,
        L.l₃_swap12 (L.l₃ x x y) x x, L.l₃_swap23 x (L.l₃ x x y) x] at hs
    have hrearr :
        L.V.add
          (L.V.add (L.V.add (L.V.add (L.l₃ x (L.l₃ x x x) y) (L.l₃ x (L.l₃ x x x) y))
                            (L.V.add (L.l₃ x x (L.l₃ x x y)) (L.l₃ x (L.l₃ x x x) y)))
                   (L.V.add (L.l₃ x x (L.l₃ x x y)) (L.l₃ x x (L.l₃ x x y))))
          (L.V.add (L.V.add (L.l₃ x (L.l₃ x x x) y) (L.l₃ x x (L.l₃ x x y)))
                   (L.V.add (L.l₃ x x (L.l₃ x x y)) (L.l₃ x x (L.l₃ x x y)))) =
        L.V.add
          (L.V.add (L.V.add (L.l₃ x (L.l₃ x x x) y) (L.l₃ x (L.l₃ x x x) y))
                   (L.V.add (L.l₃ x (L.l₃ x x x) y) (L.l₃ x (L.l₃ x x x) y)))
          (L.V.add (L.V.add (L.V.add (L.l₃ x x (L.l₃ x x y)) (L.l₃ x x (L.l₃ x x y)))
                            (L.l₃ x x (L.l₃ x x y)))
                   (L.V.add (L.V.add (L.l₃ x x (L.l₃ x x y)) (L.l₃ x x (L.l₃ x x y)))
                            (L.l₃ x x (L.l₃ x x y)))) := by ac_rfl
    rw [hrearr, v_add_self, v_add_self, v_add_triple, v_add_self] at hs
    rw [← L.V.mul_smul, ← L.V.mul_smul, show (2 : Rat) * 2 = 4 by rw [Rat.mul_def]; decide,
        show (2 : Rat) * 3 = 6 by rw [Rat.mul_def]; decide] at hs
    rw [L.V.smul_add, ← L.V.mul_smul, ← L.V.mul_smul,
        show (1 / 24 : Rat) * 4 = 1 / 6 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide,
        show (1 / 24 : Rat) * 6 = 1 / 4 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide] at hs
    exact hs
  dsimp only [twist1, twist2, mcCurv]
  rw [L.l₁_add, L.l₁_add, L.l₁_smul,
      l₂_add_right, l₂_add_right, l₂_smul_right,
      l₃_add_3, l₃_add_3, l₃_smul_3, L.V.smul_add, L.V.smul_add, ← L.V.mul_smul,
      show (1 / 2 : Rat) * (1 / 2) = 1 / 4 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide]
  rw [L.l₂_add_left, L.l₂_add_left, L.l₂_smul_left, L.l₂_smul_left,
      l₃_add_2, l₃_add_2, l₃_smul_2, l₃_smul_2]
  have hcombine :
      L.V.add
        (L.V.add
          (L.V.add (L.V.add (L.V.add (L.l₁ (L.l₁ y)) (L.l₁ (L.l₂ x y))) (L.V.smul (1 / 2) (L.l₁ (L.l₃ x x y))))
                   (L.V.add (L.V.add (L.l₂ x (L.l₁ y)) (L.l₂ x (L.l₂ x y))) (L.V.smul (1 / 2) (L.l₂ x (L.l₃ x x y)))))
          (L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₃ x x (L.l₁ y))) (L.V.smul (1 / 2) (L.l₃ x x (L.l₂ x y))))
                   (L.V.smul (1 / 4) (L.l₃ x x (L.l₃ x x y)))))
        (L.V.add
          (L.V.add (L.V.add (L.l₂ (L.l₁ x) y) (L.V.smul (1 / 2) (L.l₂ (L.l₂ x x) y)))
                   (L.V.smul (1 / 6) (L.l₂ (L.l₃ x x x) y)))
          (L.V.add (L.V.add (L.l₃ x (L.l₁ x) y) (L.V.smul (1 / 2) (L.l₃ x (L.l₂ x x) y)))
                   (L.V.smul (1 / 6) (L.l₃ x (L.l₃ x x x) y)))) =
      L.V.add (L.V.add (L.V.add (L.V.add
        (L.l₁ (L.l₁ y))
        (L.V.add (L.V.add (L.l₁ (L.l₂ x y)) (L.l₂ (L.l₁ x) y)) (L.l₂ x (L.l₁ y))))
        (L.V.add
          (L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₁ (L.l₃ x x y))) (L.l₃ x (L.l₁ x) y))
                   (L.V.smul (1 / 2) (L.l₃ x x (L.l₁ y))))
          (L.V.add (L.V.smul (1 / 2) (L.l₂ (L.l₂ x x) y)) (L.l₂ x (L.l₂ x y)))))
        (L.V.add
          (L.V.add (L.V.smul (1 / 6) (L.l₂ (L.l₃ x x x) y))
                   (L.V.smul (1 / 2) (L.l₂ x (L.l₃ x x y))))
          (L.V.add (L.V.smul (1 / 2) (L.l₃ x (L.l₂ x x) y))
                   (L.V.smul (1 / 2) (L.l₃ x x (L.l₂ x y))))))
        (L.V.add (L.V.smul (1 / 6) (L.l₃ x (L.l₃ x x x) y))
                 (L.V.smul (1 / 4) (L.l₃ x x (L.l₃ x x y)))) := by ac_rfl
  rw [hcombine, h0, h1, h2, h3, h4, L.V.zero_add, L.V.zero_add, L.V.zero_add, L.V.zero_add]

private theorem twist_leibniz_curved (L : LInf3) (x y z : L.V.carrier) :
    L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                              (twist2 L x (twist1 L x y) z))
                     (twist2 L x y (twist1 L x z)))
            (L.l₃ (mcCurv L x) y z) = L.V.zero := by
  have : Std.Associative L.V.add := ⟨L.V.add_assoc⟩
  have : Std.Commutative L.V.add := ⟨L.V.add_comm⟩
  have h0 : L.V.add (L.V.add (L.l₁ (L.l₂ y z)) (L.l₂ (L.l₁ y) z)) (L.l₂ y (L.l₁ z)) = L.V.zero :=
    L.st2 y z
  have h1 : L.V.add
      (L.V.add (L.V.add (L.l₁ (L.l₃ x y z)) (L.l₃ (L.l₁ x) y z))
               (L.V.add (L.l₃ x (L.l₁ y) z) (L.l₃ x y (L.l₁ z))))
      (L.V.add (L.V.add (L.l₂ (L.l₂ x y) z) (L.l₂ x (L.l₂ y z))) (L.l₂ y (L.l₂ x z))) = L.V.zero := by
    have hs := L.st3 x y z
    rw [L.l₂_comm (L.l₂ y z) x, L.l₂_comm z x, L.l₂_comm (L.l₂ x z) y] at hs
    exact hs
  have h2 : L.V.add
      (L.V.add (L.V.add (L.l₂ x (L.l₃ x y z)) (L.V.smul (1 / 2) (L.l₂ (L.l₃ x x y) z)))
               (L.V.smul (1 / 2) (L.l₂ y (L.l₃ x x z))))
      (L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₃ (L.l₂ x x) y z)) (L.l₃ x (L.l₂ x y) z))
               (L.V.add (L.l₃ x y (L.l₂ x z)) (L.V.smul (1 / 2) (L.l₃ x x (L.l₂ y z))))) = L.V.zero := by
    have hs := congrArg (L.V.smul (1 / 2)) (L.st4 x x y z)
    rw [v_smul_zero] at hs
    rw [L.l₂_comm (L.l₃ x x z) y, L.l₂_comm (L.l₃ x y z) x,
        L.l₃_swap12 (L.l₂ x y) x z,
        L.l₃_swap12 (L.l₂ x z) x y, L.l₃_swap23 x (L.l₂ x z) y,
        L.l₃_swap12 (L.l₂ y z) x x, L.l₃_swap23 x (L.l₂ y z) x] at hs
    have hrearr :
        L.V.add
          (L.V.add (L.V.add (L.l₂ (L.l₃ x x y) z) (L.l₂ y (L.l₃ x x z)))
                   (L.V.add (L.l₂ x (L.l₃ x y z)) (L.l₂ x (L.l₃ x y z))))
          (L.V.add (L.V.add (L.V.add (L.l₃ (L.l₂ x x) y z) (L.l₃ x (L.l₂ x y) z))
                            (L.V.add (L.l₃ x y (L.l₂ x z)) (L.l₃ x (L.l₂ x y) z)))
                   (L.V.add (L.l₃ x y (L.l₂ x z)) (L.l₃ x x (L.l₂ y z)))) =
        L.V.add
          (L.V.add (L.V.add (L.V.add (L.l₂ x (L.l₃ x y z)) (L.l₂ x (L.l₃ x y z))) (L.l₂ (L.l₃ x x y) z))
                   (L.l₂ y (L.l₃ x x z)))
          (L.V.add (L.V.add (L.l₃ (L.l₂ x x) y z) (L.V.add (L.l₃ x (L.l₂ x y) z) (L.l₃ x (L.l₂ x y) z)))
                   (L.V.add (L.V.add (L.l₃ x y (L.l₂ x z)) (L.l₃ x y (L.l₂ x z))) (L.l₃ x x (L.l₂ y z)))) := by
      ac_rfl
    rw [hrearr, v_add_self, v_add_self, v_add_self] at hs
    rw [L.V.smul_add, L.V.smul_add, L.V.smul_add, L.V.smul_add, L.V.smul_add, L.V.smul_add,
        ← L.V.mul_smul, ← L.V.mul_smul, ← L.V.mul_smul,
        show (1 / 2 : Rat) * 2 = 1 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide, L.V.one_smul, L.V.one_smul, L.V.one_smul] at hs
    exact hs
  have h3 : L.V.add
      (L.V.add (L.V.smul (1 / 6) (L.l₃ (L.l₃ x x x) y z))
               (L.V.smul (1 / 2) (L.l₃ x (L.l₃ x x y) z)))
      (L.V.add (L.V.smul (1 / 2) (L.l₃ x y (L.l₃ x x z)))
               (L.V.smul (1 / 2) (L.l₃ x x (L.l₃ x y z)))) = L.V.zero := by
    have hs := congrArg (L.V.smul (1 / 6)) (L.st5 x x x y z)
    rw [v_smul_zero] at hs
    rw [L.l₃_swap12 (L.l₃ x x y) x z,
        L.l₃_swap12 (L.l₃ x x z) x y, L.l₃_swap23 x (L.l₃ x x z) y,
        L.l₃_swap12 (L.l₃ x y z) x x, L.l₃_swap23 x (L.l₃ x y z) x] at hs
    have hrearr :
        L.V.add
          (L.V.add (L.V.add (L.V.add (L.l₃ (L.l₃ x x x) y z) (L.l₃ x (L.l₃ x x y) z))
                            (L.V.add (L.l₃ x y (L.l₃ x x z)) (L.l₃ x (L.l₃ x x y) z)))
                   (L.V.add (L.l₃ x y (L.l₃ x x z)) (L.l₃ x x (L.l₃ x y z))))
          (L.V.add (L.V.add (L.l₃ x (L.l₃ x x y) z) (L.l₃ x y (L.l₃ x x z)))
                   (L.V.add (L.l₃ x x (L.l₃ x y z)) (L.l₃ x x (L.l₃ x y z)))) =
        L.V.add
          (L.V.add (L.l₃ (L.l₃ x x x) y z)
                   (L.V.add (L.V.add (L.l₃ x (L.l₃ x x y) z) (L.l₃ x (L.l₃ x x y) z)) (L.l₃ x (L.l₃ x x y) z)))
          (L.V.add (L.V.add (L.V.add (L.l₃ x y (L.l₃ x x z)) (L.l₃ x y (L.l₃ x x z))) (L.l₃ x y (L.l₃ x x z)))
                   (L.V.add (L.V.add (L.l₃ x x (L.l₃ x y z)) (L.l₃ x x (L.l₃ x y z))) (L.l₃ x x (L.l₃ x y z)))) := by
      ac_rfl
    rw [hrearr, v_add_triple, v_add_triple, v_add_triple] at hs
    rw [L.V.smul_add, L.V.smul_add, L.V.smul_add,
        ← L.V.mul_smul, ← L.V.mul_smul, ← L.V.mul_smul,
        show (1 / 6 : Rat) * 3 = 1 / 2 by simp only [Rat.div_def, Rat.mul_def, Rat.inv_def]; decide] at hs
    exact hs
  dsimp only [twist1, twist2, mcCurv]
  rw [L.l₁_add, l₂_add_right, l₃_add_3, L.V.smul_add,
      L.l₂_add_left, L.l₂_add_left, L.l₂_smul_left,
      l₃_add_2, l₃_add_2, l₃_smul_2,
      l₂_add_right, l₂_add_right, l₂_smul_right,
      l₃_add_3, l₃_add_3, l₃_smul_3,
      L.l₃_add_1, L.l₃_add_1, L.l₃_smul_1, L.l₃_smul_1]
  have hcombine :
      L.V.add
        (L.V.add
          (L.V.add
            (L.V.add (L.V.add (L.V.add (L.l₁ (L.l₂ y z)) (L.l₁ (L.l₃ x y z)))
                              (L.V.add (L.l₂ x (L.l₂ y z)) (L.l₂ x (L.l₃ x y z))))
                     (L.V.add (L.V.smul (1 / 2) (L.l₃ x x (L.l₂ y z))) (L.V.smul (1 / 2) (L.l₃ x x (L.l₃ x y z)))))
            (L.V.add (L.V.add (L.V.add (L.l₂ (L.l₁ y) z) (L.l₂ (L.l₂ x y) z)) (L.V.smul (1 / 2) (L.l₂ (L.l₃ x x y) z)))
                     (L.V.add (L.V.add (L.l₃ x (L.l₁ y) z) (L.l₃ x (L.l₂ x y) z)) (L.V.smul (1 / 2) (L.l₃ x (L.l₃ x x y) z)))))
          (L.V.add (L.V.add (L.V.add (L.l₂ y (L.l₁ z)) (L.l₂ y (L.l₂ x z))) (L.V.smul (1 / 2) (L.l₂ y (L.l₃ x x z))))
                   (L.V.add (L.V.add (L.l₃ x y (L.l₁ z)) (L.l₃ x y (L.l₂ x z))) (L.V.smul (1 / 2) (L.l₃ x y (L.l₃ x x z))))))
        (L.V.add (L.V.add (L.l₃ (L.l₁ x) y z) (L.V.smul (1 / 2) (L.l₃ (L.l₂ x x) y z)))
                 (L.V.smul (1 / 6) (L.l₃ (L.l₃ x x x) y z))) =
      L.V.add (L.V.add (L.V.add
        (L.V.add (L.V.add (L.l₁ (L.l₂ y z)) (L.l₂ (L.l₁ y) z)) (L.l₂ y (L.l₁ z)))
        (L.V.add
          (L.V.add (L.V.add (L.l₁ (L.l₃ x y z)) (L.l₃ (L.l₁ x) y z))
                   (L.V.add (L.l₃ x (L.l₁ y) z) (L.l₃ x y (L.l₁ z))))
          (L.V.add (L.V.add (L.l₂ (L.l₂ x y) z) (L.l₂ x (L.l₂ y z))) (L.l₂ y (L.l₂ x z)))))
        (L.V.add
          (L.V.add (L.V.add (L.l₂ x (L.l₃ x y z)) (L.V.smul (1 / 2) (L.l₂ (L.l₃ x x y) z)))
                   (L.V.smul (1 / 2) (L.l₂ y (L.l₃ x x z))))
          (L.V.add (L.V.add (L.V.smul (1 / 2) (L.l₃ (L.l₂ x x) y z)) (L.l₃ x (L.l₂ x y) z))
                   (L.V.add (L.l₃ x y (L.l₂ x z)) (L.V.smul (1 / 2) (L.l₃ x x (L.l₂ y z)))))))
        (L.V.add
          (L.V.add (L.V.smul (1 / 6) (L.l₃ (L.l₃ x x x) y z))
                   (L.V.smul (1 / 2) (L.l₃ x (L.l₃ x x y) z)))
          (L.V.add (L.V.smul (1 / 2) (L.l₃ x y (L.l₃ x x z)))
                   (L.V.smul (1 / 2) (L.l₃ x x (L.l₃ x y z))))) := by ac_rfl
  rw [hcombine, h0, h1, h2, h3, L.V.zero_add, L.V.zero_add, L.V.zero_add]

/-! ## Part 5: Concrete non-vacuous model on `ℚ × ℚ` -/

private def rat2Vec : QVec where
  carrier := Rat × Rat
  zero := (0, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  neg p := (-p.1, -p.2)
  smul r p := (r * p.1, r * p.2)
  add_assoc _ _ _ := Prod.ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  zero_add _ := Prod.ext (Rat.zero_add _) (Rat.zero_add _)
  add_comm _ _ := Prod.ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  add_left_neg _ := Prod.ext (Rat.neg_add_cancel _) (Rat.neg_add_cancel _)
  one_smul _ := Prod.ext (Rat.one_mul _) (Rat.one_mul _)
  mul_smul _ _ _ := Prod.ext (Rat.mul_assoc _ _ _) (Rat.mul_assoc _ _ _)
  smul_add _ _ _ := Prod.ext (Rat.mul_add _ _ _) (Rat.mul_add _ _ _)
  add_smul _ _ _ := Prod.ext (Rat.add_mul _ _ _) (Rat.add_mul _ _ _)

private def concreteLInf3 : LInf3 where
  V := rat2Vec
  l₁ p := (0, -2 * p.1)
  l₂ p q := (0, 6 * (p.1 * q.1))
  l₃ p q r := (0, -6 * (p.1 * q.1 * r.1))
  l₁_add _ _ := Prod.ext (Rat.zero_add 0).symm (by dsimp only [rat2Vec]; rw [Rat.mul_add])
  l₁_smul r _ := Prod.ext (Rat.mul_zero r).symm (by
    dsimp only [rat2Vec]
    rw [← Rat.mul_assoc, Rat.mul_comm (-2) r, Rat.mul_assoc])
  l₂_comm p q := Prod.ext rfl (by rw [Rat.mul_comm p.1 q.1])
  l₂_add_left _ _ _ := Prod.ext (Rat.zero_add 0).symm (by
    dsimp only [rat2Vec]
    rw [Rat.add_mul, Rat.mul_add])
  l₂_smul_left r _ _ := Prod.ext (Rat.mul_zero r).symm (by
    dsimp only [rat2Vec]
    rw [Rat.mul_assoc, ← Rat.mul_assoc 6 r, Rat.mul_comm 6 r, Rat.mul_assoc])
  l₃_swap12 p q _ := Prod.ext rfl (by rw [Rat.mul_comm p.1 q.1])
  l₃_swap23 p q r := Prod.ext rfl (by
    dsimp only
    rw [Rat.mul_assoc p.1 q.1 r.1, Rat.mul_comm q.1 r.1, ← Rat.mul_assoc p.1 r.1 q.1])
  l₃_add_1 _ _ _ _ := Prod.ext (Rat.zero_add 0).symm (by
    dsimp only [rat2Vec]
    rw [Rat.add_mul, Rat.add_mul, Rat.mul_add])
  l₃_smul_1 r _ _ _ := Prod.ext (Rat.mul_zero r).symm (by
    dsimp only [rat2Vec]
    rw [Rat.mul_assoc, Rat.mul_assoc, ← Rat.mul_assoc (-6) r, Rat.mul_comm (-6) r,
        Rat.mul_assoc, Rat.mul_assoc])
  st1 _ := by simp [rat2Vec]
  st2 _ _ := by simp [rat2Vec, Rat.zero_add]
  st3 _ _ _ := by simp [rat2Vec, Rat.zero_add]
  st4 _ _ _ _ := by simp [rat2Vec, Rat.zero_add]
  st5 _ _ _ _ _ := by simp [rat2Vec, Rat.zero_add]

/-! ## Assembly of `OMA.solution` -/

theorem main_proved :
    (∀ (L : LInf3) (x y : L.V.carrier),
      mcCurv L (L.V.add x y) =
        L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
                         (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y))) ∧
    (∀ (L : LInf3) (x y : L.V.carrier), IsStrictMC L x →
      (IsHomotopyMC L (L.V.add x y) ↔
        L.V.add (L.V.add (L.V.add (L.V.smul (1 / 6) (L.l₃ x x x)) (twist1 L x y))
                         (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero)) ∧
    (∀ (L : LInf3) (x y : L.V.carrier), IsHomotopyMC L x →
      (IsHomotopyMC L (L.V.add x y) ↔
        L.V.add (L.V.add (twist1 L x y) (L.V.smul (1 / 2) (twist2 L x y y)))
                (L.V.smul (1 / 6) (L.l₃ y y y)) = L.V.zero)) ∧
    (∀ (L : LInf3) (x : L.V.carrier),
      (∀ y : L.V.carrier,
        L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero) ∧
      (∀ y z : L.V.carrier,
        L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                                  (twist2 L x (twist1 L x y) z))
                         (twist2 L x y (twist1 L x z)))
                (L.l₃ (mcCurv L x) y z) = L.V.zero) ∧
      (IsHomotopyMC L x →
        (∀ y : L.V.carrier, twist1 L x (twist1 L x y) = L.V.zero) ∧
        (∀ y z : L.V.carrier,
          L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                           (twist2 L x (twist1 L x y) z))
                  (twist2 L x y (twist1 L x z)) = L.V.zero))) ∧
    (∃ (L : LInf3) (x y : L.V.carrier),
      x ≠ L.V.zero ∧ y ≠ L.V.zero ∧
      IsStrictMC L x ∧ ¬ IsHomotopyMC L x ∧ IsHomotopyMC L (L.V.add x y)) := by
  refine ⟨mcCurv_add, strictMC_perturbation, homotopyMC_perturbation, ?_, ?_⟩
  · intro L x
    refine ⟨twist1_sq_curved L x, twist_leibniz_curved L x, fun hx => ⟨?_, ?_⟩⟩
    · intro y
      have h := twist1_sq_curved L x y
      dsimp only [IsHomotopyMC] at hx
      rw [hx] at h
      have htw : twist2 L x L.V.zero y = L.V.zero := by
        dsimp only [twist2]
        rw [l₂_zero_left, L.l₃_swap12, l₃_zero_1, L.V.zero_add]
      rw [htw, v_add_zero] at h
      exact h
    · intro y z
      have h := twist_leibniz_curved L x y z
      dsimp only [IsHomotopyMC] at hx
      rw [hx, l₃_zero_1, v_add_zero] at h
      exact h
  · refine ⟨concreteLInf3, (2 / 3, 0), (1 / 3, 0), ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 : (2 / 3 : Rat) = 0 := congrArg Prod.fst h
      simp only [Rat.div_def, Rat.mul_def, Rat.inv_def] at h1
      exact absurd h1 (by decide)
    · intro h
      have h1 : (1 / 3 : Rat) = 0 := congrArg Prod.fst h
      simp only [Rat.div_def, Rat.mul_def, Rat.inv_def] at h1
      exact absurd h1 (by decide)
    · dsimp only [IsStrictMC, concreteLInf3, rat2Vec]
      simp only [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def]
      decide
    · intro h
      dsimp only [IsHomotopyMC, mcCurv, concreteLInf3, rat2Vec] at h
      simp only [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def] at h
      exact absurd h (by decide)
    · dsimp only [IsHomotopyMC, mcCurv, concreteLInf3, rat2Vec]
      simp only [Rat.div_def, Rat.add_def, Rat.mul_def, Rat.inv_def]
      decide

end OMA.S_mo_324134.Proof

theorem OMA.solution : type_of% @OMA.S_mo_324134.main :=
  OMA.S_mo_324134.Proof.main_proved
