import OMAStatements.S_mo_321926
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# First-Principles Proof of MathOverflow 321926: Field of Definition of CM Abelian Varieties

Proves `OMA.S_mo_321926.main` from first principles.
-/

open OMA.S_mo_321926

/-! ## 1. Arithmetic of `K = ℚ(√(-3))` -/

private theorem k_ext {x y : QSqrtNeg3} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp only [QSqrtNeg3.mk.injEq]
  exact ⟨hre, him⟩

private theorem kNorm_eq_zero_iff (x : QSqrtNeg3) : kNorm x = 0 ↔ x = kZero := by
  constructor
  · intro h
    unfold kNorm at h
    have h1 : 0 ≤ x.re * x.re := mul_self_nonneg x.re
    have h2 : 0 ≤ x.im * x.im := mul_self_nonneg x.im
    have hre2 : x.re * x.re = 0 := by linarith
    have him2 : x.im * x.im = 0 := by linarith
    exact k_ext (mul_self_eq_zero.mp hre2) (mul_self_eq_zero.mp him2)
  · intro h
    subst h
    unfold kNorm kZero
    ring

private theorem kNorm_ne_zero {x : QSqrtNeg3} (hx : x ≠ kZero) : kNorm x ≠ 0 := by
  intro h
  exact hx ((kNorm_eq_zero_iff x).mp h)

private theorem kNorm_mul (x y : QSqrtNeg3) : kNorm (kMul x y) = kNorm x * kNorm y := by
  unfold kNorm kMul
  ring

private theorem kMul_comm (x y : QSqrtNeg3) : kMul x y = kMul y x := by
  apply k_ext <;> unfold kMul <;> ring

private theorem kMul_assoc (x y z : QSqrtNeg3) : kMul (kMul x y) z = kMul x (kMul y z) := by
  apply k_ext <;> unfold kMul <;> ring

private theorem kMul_one (x : QSqrtNeg3) : kMul x kOne = x := by
  apply k_ext <;> unfold kMul kOne <;> ring

private theorem kOne_mul (x : QSqrtNeg3) : kMul kOne x = x := by
  apply k_ext <;> unfold kMul kOne <;> ring

private theorem kMul_zero (x : QSqrtNeg3) : kMul x kZero = kZero := by
  apply k_ext <;> unfold kMul kZero <;> ring

private theorem kZero_mul (x : QSqrtNeg3) : kMul kZero x = kZero := by
  apply k_ext <;> unfold kMul kZero <;> ring

private theorem kMul_add (x y z : QSqrtNeg3) :
    kMul x (kAdd y z) = kAdd (kMul x y) (kMul x z) := by
  apply k_ext <;> unfold kMul kAdd <;> ring

private theorem kMul_sub (x y z : QSqrtNeg3) :
    kMul x (kSub y z) = kSub (kMul x y) (kMul x z) := by
  apply k_ext <;> unfold kMul kSub <;> ring

private theorem kSub_mul (x y z : QSqrtNeg3) :
    kMul (kSub x y) z = kSub (kMul x z) (kMul y z) := by
  apply k_ext <;> unfold kMul kSub <;> ring

private theorem kMul_inv (x : QSqrtNeg3) (hx : x ≠ kZero) : kMul x (kInv x) = kOne := by
  have hn : kNorm x ≠ 0 := kNorm_ne_zero hx
  apply k_ext
  · change x.re * (x.re / kNorm x) - 3 * x.im * (-x.im / kNorm x) = 1
    have h1 : x.re * (x.re / kNorm x) - 3 * x.im * (-x.im / kNorm x) =
        (x.re * x.re + 3 * x.im * x.im) / kNorm x := by ring
    rw [h1]
    exact div_self hn
  · change x.re * (-x.im / kNorm x) + x.im * (x.re / kNorm x) = 0
    ring

private theorem kMul_eq_zero {x y : QSqrtNeg3} (h : kMul x y = kZero) :
    x = kZero ∨ y = kZero := by
  have hn : kNorm (kMul x y) = 0 := (kNorm_eq_zero_iff _).mpr h
  rw [kNorm_mul] at hn
  rcases mul_eq_zero.mp hn with hx | hy
  · exact Or.inl ((kNorm_eq_zero_iff x).mp hx)
  · exact Or.inr ((kNorm_eq_zero_iff y).mp hy)

private theorem kMul_left_cancel {a x y : QSqrtNeg3} (ha : a ≠ kZero)
    (h : kMul a x = kMul a y) : x = y := by
  have hsub : kMul a (kSub x y) = kZero := by
    rw [kMul_sub, h]
    apply k_ext <;> unfold kSub kZero <;> ring
  rcases kMul_eq_zero hsub with h0 | hxy
  · exact absurd h0 ha
  · apply k_ext
    · have := congrArg QSqrtNeg3.re hxy
      change x.re - y.re = 0 at this
      linarith
    · have := congrArg QSqrtNeg3.im hxy
      change x.im - y.im = 0 at this
      linarith

private theorem kDiv_mul_cancel (x y : QSqrtNeg3) (hy : y ≠ kZero) :
    kMul (kDiv x y) y = x := by
  unfold kDiv
  rw [kMul_assoc, kMul_comm (kInv y) y, kMul_inv y hy, kMul_one]

private theorem kMul_div_cancel (x y : QSqrtNeg3) (hy : y ≠ kZero) :
    kMul y (kDiv x y) = x := by
  rw [kMul_comm, kDiv_mul_cancel x y hy]

private theorem kOmega_sq : kMul kOmega kOmega = kNeg (kAdd kOmega kOne) := by
  apply k_ext <;> unfold kMul kNeg kAdd kOmega kOne <;> norm_num

private theorem kOmega_cube : kMul (kMul kOmega kOmega) kOmega = kOne := by
  apply k_ext <;> unfold kMul kOmega kOne <;> norm_num

private theorem int_sq_eq_one {n : Int} (h : n * n = 1) : n = 1 ∨ n = -1 := by
  have h0 : (n - 1) * (n + 1) = 0 := by linarith
  rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega

private theorem int_mul_eq_one_left {m n : Int} (hm : 0 ≤ m) (h : m * n = 1) : m = 1 := by
  have hm0 : m ≠ 0 := by intro h0; rw [h0] at h; omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by nlinarith
  nlinarith

/-! ## 2. Orders `O_K = ℤ[ω]` and `O = ℤ[√(-3)]`, Lattice Endomorphisms, and Units -/

private theorem inMaxOrder_one : inMaxOrder kOne := by
  refine ⟨1, 0, ?_⟩
  apply k_ext <;> unfold kOne kAdd kOfRat kMul kOmega <;> norm_num

private theorem inCond2Order_one : inCond2Order kOne := by
  refine ⟨1, 0, ?_⟩
  rfl

private theorem inMaxOrder_mul {x y : QSqrtNeg3} (hx : inMaxOrder x) (hy : inMaxOrder y) :
    inMaxOrder (kMul x y) := by
  rcases hx with ⟨a, b, rfl⟩
  rcases hy with ⟨c, d, rfl⟩
  refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
  apply k_ext <;> unfold kMul kAdd kOfRat kOmega <;> push_cast <;> ring

private theorem inCond2Order_mul {x y : QSqrtNeg3} (hx : inCond2Order x) (hy : inCond2Order y) :
    inCond2Order (kMul x y) := by
  rcases hx with ⟨a, b, rfl⟩
  rcases hy with ⟨c, d, rfl⟩
  refine ⟨a * c - 3 * b * d, a * d + b * c, ?_⟩
  apply k_ext <;> unfold kMul <;> push_cast <;> ring

private theorem isLatticeEnd_inMaxOrder (α : QSqrtNeg3) :
    isLatticeEnd inMaxOrder α ↔ inMaxOrder α := by
  constructor
  · intro h
    have h1 := h kOne inMaxOrder_one
    rwa [kMul_one] at h1
  · intro hα z hz
    exact inMaxOrder_mul hα hz

private theorem isLatticeEnd_inCond2Order (α : QSqrtNeg3) :
    isLatticeEnd inCond2Order α ↔ inCond2Order α := by
  constructor
  · intro h
    have h1 := h kOne inCond2Order_one
    rwa [kMul_one] at h1
  · intro hα z hz
    exact inCond2Order_mul hα hz

private theorem cond2_sub_max (z : QSqrtNeg3) (hz : inCond2Order z) : inMaxOrder z := by
  rcases hz with ⟨a, b, rfl⟩
  refine ⟨a + b, 2 * b, ?_⟩
  apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> push_cast <;> ring

private theorem not_inCond2Order_omega : ¬ inCond2Order kOmega := by
  rintro ⟨_, b, h⟩
  have him : ((1 : Rat) / 2) = (b : Rat) := congrArg QSqrtNeg3.im h
  have h2 : (2 * b : Int) = 1 := by
    have hq : ((2 * b : Int) : Rat) = (1 : Rat) := by
      push_cast
      linarith
    exact_mod_cast hq
  omega

private theorem max_index2 (z : QSqrtNeg3) (hz : inMaxOrder z) :
    inCond2Order z ∨ inCond2Order (kSub z kOmega) := by
  rcases hz with ⟨a, b, rfl⟩
  by_cases hpar : b % 2 = 0
  · left
    have hb : b = 2 * (b / 2) := by omega
    refine ⟨a - b / 2, b / 2, ?_⟩
    apply k_ext
    · unfold kAdd kOfRat kMul kOmega
      have hbq : (b : Rat) = 2 * ((b / 2 : Int) : Rat) := by exact_mod_cast hb
      push_cast
      linarith
    · unfold kAdd kOfRat kMul kOmega
      have hbq : (b : Rat) = 2 * ((b / 2 : Int) : Rat) := by exact_mod_cast hb
      push_cast
      linarith
  · right
    have hb : b = 2 * (b / 2) + 1 := by omega
    refine ⟨a - b / 2, b / 2, ?_⟩
    apply k_ext
    · unfold kSub kAdd kOfRat kMul kOmega
      have hbq : (b : Rat) = 2 * ((b / 2 : Int) : Rat) + 1 := by exact_mod_cast hb
      push_cast
      linarith
    · unfold kSub kAdd kOfRat kMul kOmega
      have hbq : (b : Rat) = 2 * ((b / 2 : Int) : Rat) + 1 := by exact_mod_cast hb
      push_cast
      linarith

private theorem inMaxOrder_units (u : QSqrtNeg3) :
    isOrderUnit inMaxOrder u ↔
      u = kOne ∨ u = kNeg kOne ∨ u = kOmega ∨ u = kNeg kOmega ∨
      u = kMul kOmega kOmega ∨ u = kNeg (kMul kOmega kOmega) := by
  constructor
  · rintro ⟨⟨a, b, rfl⟩, ⟨_, ⟨c, d, rfl⟩, huv⟩⟩
    have hn : kNorm (kAdd (kOfRat (a : Rat)) (kMul (kOfRat (b : Rat)) kOmega)) *
              kNorm (kAdd (kOfRat (c : Rat)) (kMul (kOfRat (d : Rat)) kOmega)) = 1 := by
      rw [← kNorm_mul, huv]
      unfold kNorm kOne
      ring
    have hnu : kNorm (kAdd (kOfRat (a : Rat)) (kMul (kOfRat (b : Rat)) kOmega)) =
        ((a * a - a * b + b * b : Int) : Rat) := by
      unfold kNorm kAdd kOfRat kMul kOmega
      push_cast
      ring
    have hnv : kNorm (kAdd (kOfRat (c : Rat)) (kMul (kOfRat (d : Rat)) kOmega)) =
        ((c * c - c * d + d * d : Int) : Rat) := by
      unfold kNorm kAdd kOfRat kMul kOmega
      push_cast
      ring
    rw [hnu, hnv] at hn
    have hint : (a * a - a * b + b * b) * (c * c - c * d + d * d) = 1 := by
      exact_mod_cast hn
    have hu_nn : 0 ≤ a * a - a * b + b * b := by
      have hsq1 : 0 ≤ (2 * a - b) * (2 * a - b) := mul_self_nonneg (2 * a - b)
      have hsq2 : 0 ≤ b * b := mul_self_nonneg b
      linarith
    have hu1 : a * a - a * b + b * b = 1 := int_mul_eq_one_left hu_nn hint
    have h4 : (2 * a - b) * (2 * a - b) + 3 * b * b = 4 := by linarith
    have hb_ge : -1 ≤ b := by nlinarith
    have hb_le : b ≤ 1 := by nlinarith
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have h2a : (2 * a + 1) * (2 * a + 1) = 1 := by linarith
      rcases int_sq_eq_one h2a with h1 | h2
      · have ha0 : a = 0 := by omega
        subst ha0
        right; right; right; left
        apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega <;> norm_num
      · have ha1 : a = -1 := by omega
        subst ha1
        right; right; right; right; left
        apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> norm_num
    · have ha2 : a * a = 1 := by linarith
      rcases int_sq_eq_one ha2 with rfl | rfl
      · left
        apply k_ext <;> unfold kAdd kOfRat kMul kOmega kOne <;> norm_num
      · right; left
        apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega kOne <;> norm_num
    · have h2a : (2 * a - 1) * (2 * a - 1) = 1 := by linarith
      rcases int_sq_eq_one h2a with h1 | h2
      · have ha1 : a = 1 := by omega
        subst ha1
        right; right; right; right; right
        apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega <;> norm_num
      · have ha0 : a = 0 := by omega
        subst ha0
        right; right; left
        apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> norm_num
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨inMaxOrder_one, kOne, inMaxOrder_one, kMul_one kOne⟩
    · refine ⟨⟨-1, 0, ?_⟩, kNeg kOne, ⟨-1, 0, ?_⟩, ?_⟩
      · apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega kOne <;> norm_num
      · apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega kOne <;> norm_num
      · apply k_ext <;> unfold kMul kNeg kOne <;> norm_num
    · refine ⟨⟨0, 1, ?_⟩, kMul kOmega kOmega, ⟨-1, -1, ?_⟩, ?_⟩
      · apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> norm_num
      · apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> norm_num
      · apply k_ext <;> unfold kMul kOmega kOne <;> norm_num
    · refine ⟨⟨0, -1, ?_⟩, kNeg (kMul kOmega kOmega), ⟨1, 1, ?_⟩, ?_⟩
      · apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega <;> norm_num
      · apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega <;> norm_num
      · apply k_ext <;> unfold kMul kNeg kOmega kOne <;> norm_num
    · refine ⟨⟨-1, -1, ?_⟩, kOmega, ⟨0, 1, ?_⟩, ?_⟩
      · apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> norm_num
      · apply k_ext <;> unfold kAdd kOfRat kMul kOmega <;> norm_num
      · exact kOmega_cube
    · refine ⟨⟨1, 1, ?_⟩, kNeg kOmega, ⟨0, -1, ?_⟩, ?_⟩
      · apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega <;> norm_num
      · apply k_ext <;> unfold kAdd kOfRat kMul kNeg kOmega <;> norm_num
      · apply k_ext <;> unfold kMul kNeg kOmega kOne <;> norm_num

private theorem inCond2Order_units (u : QSqrtNeg3) :
    isOrderUnit inCond2Order u ↔ u = kOne ∨ u = kNeg kOne := by
  constructor
  · rintro ⟨⟨a, b, rfl⟩, ⟨_, ⟨c, d, rfl⟩, huv⟩⟩
    have hn : kNorm ⟨(a : Rat), (b : Rat)⟩ * kNorm ⟨(c : Rat), (d : Rat)⟩ = 1 := by
      rw [← kNorm_mul, huv]
      unfold kNorm kOne
      ring
    have hnu : kNorm ⟨(a : Rat), (b : Rat)⟩ = ((a * a + 3 * b * b : Int) : Rat) := by
      unfold kNorm
      push_cast
      ring
    have hnv : kNorm ⟨(c : Rat), (d : Rat)⟩ = ((c * c + 3 * d * d : Int) : Rat) := by
      unfold kNorm
      push_cast
      ring
    rw [hnu, hnv] at hn
    have hint : (a * a + 3 * b * b) * (c * c + 3 * d * d) = 1 := by
      exact_mod_cast hn
    have hu_nn : 0 ≤ a * a + 3 * b * b := by
      have ha_sq : 0 ≤ a * a := mul_self_nonneg a
      have hb_sq : 0 ≤ b * b := mul_self_nonneg b
      linarith
    have hu1 : a * a + 3 * b * b = 1 := int_mul_eq_one_left hu_nn hint
    have hb0 : b = 0 := by nlinarith
    subst hb0
    have ha2 : a * a = 1 := by linarith
    rcases int_sq_eq_one ha2 with rfl | rfl
    · left; apply k_ext <;> unfold kOne <;> norm_num
    · right; apply k_ext <;> unfold kNeg kOne <;> norm_num
  · intro h
    rcases h with rfl | rfl
    · exact ⟨inCond2Order_one, kOne, inCond2Order_one, kMul_one kOne⟩
    · refine ⟨⟨-1, 0, ?_⟩, kNeg kOne, ⟨-1, 0, ?_⟩, ?_⟩
      · apply k_ext <;> unfold kNeg kOne <;> norm_num
      · apply k_ext <;> unfold kNeg kOne <;> norm_num
      · apply k_ext <;> unfold kMul kNeg kOne <;> norm_num

/-! ## 3. Smooth Elliptic Curves `E` and `E'` Over `ℚ`, CM `[ω]`, and 2-Isogenies -/

private theorem curves_invariants :
    disc curveMax = -432 ∧ disc curveMax ≠ 0 ∧ jInv curveMax = 0 ∧
    disc curveCond2 = 6912 ∧ disc curveCond2 ≠ 0 ∧ jInv curveCond2 = 54000 ∧
    jInv curveMax ≠ jInv curveCond2 := by
  unfold disc jInv curveMax curveCond2
  norm_num

private theorem omegaAct_onCurve_and_rel (x y : QSqrtNeg3) (hxy : onCurve curveMax x y) :
    onCurve curveMax (omegaActCoords x y).1 (omegaActCoords x y).2 ∧
    ecAddRaw curveMax x y (omegaActCoords x y).1 (omegaActCoords x y).2 =
      (kMul (kMul kOmega kOmega) x, kNeg y) := by
  have hcur : kMul y y = kAdd (kMul (kMul x x) x) kOne := by
    unfold onCurve curveMax at hxy
    rw [hxy]
    apply k_ext <;> unfold kAdd kMul kOfRat kOne <;> ring
  have hcur_re : y.re * y.re - 3 * y.im * y.im =
      (x.re * x.re - 3 * x.im * x.im) * x.re - 3 * (x.re * x.im + x.im * x.re) * x.im + 1 :=
    congrArg QSqrtNeg3.re hcur
  have hcur_im : y.re * y.im + y.im * y.re =
      (x.re * x.re - 3 * x.im * x.im) * x.im + (x.re * x.im + x.im * x.re) * x.re := by
    have := congrArg QSqrtNeg3.im hcur
    change y.re * y.im + y.im * y.re =
      (x.re * x.re - 3 * x.im * x.im) * x.im + (x.re * x.im + x.im * x.re) * x.re + 0 at this
    linarith
  constructor
  · unfold onCurve curveMax omegaActCoords
    apply k_ext
    · unfold kMul kAdd kOfRat kOmega
      linarith
    · unfold kMul kAdd kOfRat kOmega
      linarith
  · unfold ecAddRaw ecAddSlope omegaActCoords curveMax
    by_cases hx : x = kZero
    · subst hx
      have hcond : kZero = kMul kOmega kZero := by
        rw [kMul_zero]
      rw [if_pos hcond]
      have hlam : kDiv (kAdd (kMul (kOfRat 3) (kMul kZero kZero)) (kOfRat 0))
                       (kMul (kOfRat 2) y) = kZero := by
        have hnum : kAdd (kMul (kOfRat 3) (kMul kZero kZero)) (kOfRat 0) = kZero := by
          apply k_ext <;> unfold kAdd kMul kOfRat kZero <;> ring
        rw [hnum]
        unfold kDiv
        exact kZero_mul _
      rw [hlam]
      apply Prod.ext
      · apply k_ext <;> unfold kSub kMul kOmega kZero <;> norm_num
      · apply k_ext <;> unfold kSub kMul kNeg kZero <;> ring
    · have hcond : x ≠ kMul kOmega x := by
        intro heq
        have hsub : kMul (kSub kOmega kOne) x = kZero := by
          rw [kSub_mul, kOne_mul, ← heq]
          apply k_ext <;> unfold kSub kZero <;> ring
        rcases kMul_eq_zero hsub with hw | hx0
        · have := congrArg QSqrtNeg3.im hw
          unfold kSub kOmega kOne kZero at this
          norm_num at this
        · exact hx hx0
      rw [if_neg hcond]
      have hlam : kDiv (kSub y y) (kSub (kMul kOmega x) x) = kZero := by
        have hnum : kSub y y = kZero := by
          apply k_ext <;> unfold kSub kZero <;> ring
        rw [hnum]
        unfold kDiv
        exact kZero_mul _
      rw [hlam]
      apply Prod.ext
      · apply k_ext <;> unfold kSub kMul kOmega kZero <;> ring
      · apply k_ext <;> unfold kSub kMul kNeg kZero <;> ring

private theorem twoTorsion_points :
    onCurve curveMax (kNeg kOne) kZero ∧ onCurve curveCond2 (kOfRat 2) kZero := by
  constructor
  · apply k_ext <;> unfold curveMax kMul kAdd kNeg kOne kZero kOfRat <;> norm_num
  · apply k_ext <;> unfold curveCond2 kMul kAdd kOfRat kZero <;> norm_num

private theorem twoIsog_onCurve (x y : QSqrtNeg3) (hxy : onCurve curveMax x y)
    (hu : kAdd x kOne ≠ kZero) :
    onCurve curveCond2 (twoIsogCoords x y).1 (twoIsogCoords x y).2 := by
  set u := kAdd x kOne
  set X := kAdd x (kDiv (kOfRat 3) u)
  set Y := kMul y (kDiv (kSub (kMul u u) (kOfRat 3)) (kMul u u))
  have hu2 : kMul u u ≠ kZero := fun h =>
    (kMul_eq_zero h).elim hu hu
  have hu4 : kMul (kMul u u) (kMul u u) ≠ kZero := fun h =>
    (kMul_eq_zero h).elim hu2 hu2
  have hXu : kMul u X = kAdd (kMul u x) (kOfRat 3) := by
    change kMul u (kAdd x (kDiv (kOfRat 3) u)) = kAdd (kMul u x) (kOfRat 3)
    rw [kMul_add, kMul_div_cancel (kOfRat 3) u hu]
  have hYu2 : kMul (kMul u u) Y = kMul y (kSub (kMul u u) (kOfRat 3)) := by
    change kMul (kMul u u) (kMul y (kDiv (kSub (kMul u u) (kOfRat 3)) (kMul u u))) = _
    rw [← kMul_assoc, kMul_comm (kMul u u) y, kMul_assoc, kMul_div_cancel _ _ hu2]
  have hcur : kMul y y = kAdd (kMul (kMul x x) x) kOne := by
    unfold onCurve curveMax at hxy
    rw [hxy]
    apply k_ext <;> unfold kAdd kMul kOfRat kOne <;> ring
  apply kMul_left_cancel hu4
  have hLHS : kMul (kMul (kMul u u) (kMul u u)) (kMul Y Y) =
      kMul (kMul y y) (kMul (kSub (kMul u u) (kOfRat 3)) (kSub (kMul u u) (kOfRat 3))) := by
    calc
      kMul (kMul (kMul u u) (kMul u u)) (kMul Y Y)
          = kMul (kMul (kMul u u) Y) (kMul (kMul u u) Y) := by
            apply k_ext <;> unfold kMul <;> ring
      _ = kMul (kMul y (kSub (kMul u u) (kOfRat 3))) (kMul y (kSub (kMul u u) (kOfRat 3))) := by
            rw [hYu2]
      _ = kMul (kMul y y) (kMul (kSub (kMul u u) (kOfRat 3)) (kSub (kMul u u) (kOfRat 3))) := by
            apply k_ext <;> unfold kMul <;> ring
  have hRHS : kMul (kMul (kMul u u) (kMul u u))
      (kAdd (kAdd (kMul (kMul X X) X) (kMul (kOfRat (-15)) X)) (kOfRat 22)) =
      kAdd (kAdd (kMul u (kMul (kMul (kMul u X) (kMul u X)) (kMul u X)))
                 (kMul (kOfRat (-15)) (kMul (kMul u (kMul u u)) (kMul u X))))
           (kMul (kOfRat 22) (kMul (kMul u u) (kMul u u))) := by
    apply k_ext <;> unfold kMul kAdd <;> ring
  change kMul (kMul (kMul u u) (kMul u u)) (kMul Y Y) =
    kMul (kMul (kMul u u) (kMul u u))
      (kAdd (kAdd (kMul (kMul X X) X) (kMul (kOfRat (-15)) X)) (kOfRat 22))
  rw [hLHS, hRHS, hXu, hcur]
  change kMul (kAdd (kMul (kMul x x) x) kOne)
      (kMul (kSub (kMul (kAdd x kOne) (kAdd x kOne)) (kOfRat 3))
            (kSub (kMul (kAdd x kOne) (kAdd x kOne)) (kOfRat 3))) =
    kAdd (kAdd (kMul (kAdd x kOne)
                     (kMul (kMul (kAdd (kMul (kAdd x kOne) x) (kOfRat 3))
                                 (kAdd (kMul (kAdd x kOne) x) (kOfRat 3)))
                           (kAdd (kMul (kAdd x kOne) x) (kOfRat 3))))
               (kMul (kOfRat (-15))
                     (kMul (kMul (kAdd x kOne) (kMul (kAdd x kOne) (kAdd x kOne)))
                           (kAdd (kMul (kAdd x kOne) x) (kOfRat 3)))))
         (kMul (kOfRat 22)
               (kMul (kMul (kAdd x kOne) (kAdd x kOne))
                     (kMul (kAdd x kOne) (kAdd x kOne))))
  apply k_ext <;> unfold kMul kAdd kSub kOne kOfRat <;> ring

private theorem dualTwoIsog_onCurve (X Y : QSqrtNeg3) (hXY : onCurve curveCond2 X Y)
    (hU : kSub X (kOfRat 2) ≠ kZero) :
    onCurve curveMax (dualTwoIsogCoords X Y).1 (dualTwoIsogCoords X Y).2 := by
  set U := kSub X (kOfRat 2)
  set x := kSub (kDiv (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3))
                      (kMul (kOfRat 4) U)) kOne
  set y := kDiv (kMul Y (kAdd (kMul U U) (kOfRat 3))) (kMul (kOfRat 8) (kMul U U))
  have h4 : kOfRat 4 ≠ kZero := by
    intro h; have := congrArg QSqrtNeg3.re h; unfold kOfRat kZero at this; norm_num at this
  have h8 : kOfRat 8 ≠ kZero := by
    intro h; have := congrArg QSqrtNeg3.re h; unfold kOfRat kZero at this; norm_num at this
  have h4U : kMul (kOfRat 4) U ≠ kZero := fun h => (kMul_eq_zero h).elim h4 hU
  have hU2 : kMul U U ≠ kZero := fun h => (kMul_eq_zero h).elim hU hU
  have h8U2 : kMul (kOfRat 8) (kMul U U) ≠ kZero := fun h => (kMul_eq_zero h).elim h8 hU2
  have h64U4 : kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U)) ≠ kZero :=
    fun h => (kMul_eq_zero h).elim h8U2 h8U2
  have hx4U : kMul (kMul (kOfRat 4) U) x =
      kSub (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3)) (kMul (kOfRat 4) U) := by
    change kMul (kMul (kOfRat 4) U)
      (kSub (kDiv (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3))
                  (kMul (kOfRat 4) U)) kOne) = _
    rw [kMul_sub, kMul_div_cancel _ _ h4U, kMul_one]
  have hy8U2 : kMul (kMul (kOfRat 8) (kMul U U)) y = kMul Y (kAdd (kMul U U) (kOfRat 3)) :=
    kMul_div_cancel _ _ h8U2
  have hcur : kMul Y Y = kAdd (kAdd (kMul (kMul X X) X) (kMul (kOfRat (-15)) X)) (kOfRat 22) :=
    hXY
  apply kMul_left_cancel h64U4
  have hLHS : kMul (kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U))) (kMul y y) =
      kMul (kMul Y Y) (kMul (kAdd (kMul U U) (kOfRat 3)) (kAdd (kMul U U) (kOfRat 3))) := by
    calc
      kMul (kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U))) (kMul y y)
          = kMul (kMul (kMul (kOfRat 8) (kMul U U)) y) (kMul (kMul (kOfRat 8) (kMul U U)) y) := by
            apply k_ext <;> unfold kMul <;> ring
      _ = kMul (kMul Y (kAdd (kMul U U) (kOfRat 3))) (kMul Y (kAdd (kMul U U) (kOfRat 3))) := by
            rw [hy8U2]
      _ = kMul (kMul Y Y) (kMul (kAdd (kMul U U) (kOfRat 3)) (kAdd (kMul U U) (kOfRat 3))) := by
            apply k_ext <;> unfold kMul <;> ring
  have hRHS : kMul (kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U)))
      (kAdd (kAdd (kMul (kMul x x) x) (kMul (kOfRat 0) x)) (kOfRat 1)) =
      kAdd (kMul U (kMul (kMul (kMul (kOfRat 4) U) x)
                         (kMul (kMul (kMul (kOfRat 4) U) x) (kMul (kMul (kOfRat 4) U) x))))
           (kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U))) := by
    apply k_ext <;> unfold kMul kAdd kOfRat <;> ring
  change kMul (kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U))) (kMul y y) =
    kMul (kMul (kMul (kOfRat 8) (kMul U U)) (kMul (kOfRat 8) (kMul U U)))
      (kAdd (kAdd (kMul (kMul x x) x) (kMul (kOfRat 0) x)) (kOfRat 1))
  rw [hLHS, hRHS, hcur, hx4U]
  change kMul (kAdd (kAdd (kMul (kMul X X) X) (kMul (kOfRat (-15)) X)) (kOfRat 22))
      (kMul (kAdd (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2))) (kOfRat 3))
            (kAdd (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2))) (kOfRat 3))) =
    kAdd (kMul (kSub X (kOfRat 2))
               (kMul (kSub (kSub (kAdd (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2)))
                                       (kMul (kOfRat 6) (kSub X (kOfRat 2)))) (kOfRat 3))
                           (kMul (kOfRat 4) (kSub X (kOfRat 2))))
                     (kMul (kSub (kSub (kAdd (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2)))
                                             (kMul (kOfRat 6) (kSub X (kOfRat 2)))) (kOfRat 3))
                                 (kMul (kOfRat 4) (kSub X (kOfRat 2))))
                           (kSub (kSub (kAdd (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2)))
                                             (kMul (kOfRat 6) (kSub X (kOfRat 2)))) (kOfRat 3))
                                 (kMul (kOfRat 4) (kSub X (kOfRat 2)))))))
         (kMul (kMul (kOfRat 8) (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2))))
               (kMul (kOfRat 8) (kMul (kSub X (kOfRat 2)) (kSub X (kOfRat 2)))))
  apply k_ext <;> unfold kMul kAdd kSub kOfRat <;> ring

private theorem dualTwoIsog_comp_twoIsog (x y : QSqrtNeg3) (hxy : onCurve curveMax x y)
    (hu : kAdd x kOne ≠ kZero) (hy : y ≠ kZero) :
    dualTwoIsogCoords (twoIsogCoords x y).1 (twoIsogCoords x y).2 =
      ecAddRaw curveMax x y x y := by
  set u := kAdd x kOne
  set X := kAdd x (kDiv (kOfRat 3) u)
  set Y := kMul y (kDiv (kSub (kMul u u) (kOfRat 3)) (kMul u u))
  set U := kSub X (kOfRat 2)
  have hcur : kMul y y = kAdd (kMul (kMul x x) x) kOne := by
    unfold onCurve curveMax at hxy
    rw [hxy]
    apply k_ext <;> unfold kAdd kMul kOfRat kOne <;> ring
  have hu2 : kMul u u ≠ kZero := fun h => (kMul_eq_zero h).elim hu hu
  have h2 : kOfRat 2 ≠ kZero := by
    intro h; have := congrArg QSqrtNeg3.re h; unfold kOfRat kZero at this; norm_num at this
  have h4 : kOfRat 4 ≠ kZero := by
    intro h; have := congrArg QSqrtNeg3.re h; unfold kOfRat kZero at this; norm_num at this
  have h8 : kOfRat 8 ≠ kZero := by
    intro h; have := congrArg QSqrtNeg3.re h; unfold kOfRat kZero at this; norm_num at this
  have hy2 : kMul y y ≠ kZero := fun h => (kMul_eq_zero h).elim hy hy
  have hy4 : kMul (kMul y y) (kMul y y) ≠ kZero := fun h => (kMul_eq_zero h).elim hy2 hy2
  have h2y : kMul (kOfRat 2) y ≠ kZero := fun h => (kMul_eq_zero h).elim h2 hy
  have hUu2 : kMul (kMul u u) U = kMul y y := by
    have hXu : kMul u X = kAdd (kMul u x) (kOfRat 3) := by
      change kMul u (kAdd x (kDiv (kOfRat 3) u)) = _
      rw [kMul_add, kMul_div_cancel (kOfRat 3) u hu]
    have h1 : kMul (kMul u u) U = kSub (kMul u (kMul u X)) (kMul (kOfRat 2) (kMul u u)) := by
      change kMul (kMul u u) (kSub X (kOfRat 2)) = _
      apply k_ext <;> unfold kMul kSub <;> ring
    rw [h1, hXu, hcur]
    change kSub (kMul (kAdd x kOne) (kAdd (kMul (kAdd x kOne) x) (kOfRat 3)))
                (kMul (kOfRat 2) (kMul (kAdd x kOne) (kAdd x kOne))) =
           kAdd (kMul (kMul x x) x) kOne
    apply k_ext <;> unfold kMul kAdd kSub kOne kOfRat <;> ring
  have hU : U ≠ kZero := by
    intro h0
    rw [h0, kMul_zero] at hUu2
    exact hy2 hUu2.symm
  have h4U : kMul (kOfRat 4) U ≠ kZero := fun h => (kMul_eq_zero h).elim h4 hU
  have hU2 : kMul U U ≠ kZero := fun h => (kMul_eq_zero h).elim hU hU
  have h8U2 : kMul (kOfRat 8) (kMul U U) ≠ kZero := fun h => (kMul_eq_zero h).elim h8 hU2
  have hYu2 : kMul (kMul u u) Y = kMul y (kSub (kMul u u) (kOfRat 3)) := by
    change kMul (kMul u u) (kMul y (kDiv (kSub (kMul u u) (kOfRat 3)) (kMul u u))) = _
    rw [← kMul_assoc, kMul_comm (kMul u u) y, kMul_assoc, kMul_div_cancel _ _ hu2]
  set lam := kDiv (kAdd (kMul (kOfRat 3) (kMul x x)) (kOfRat 0)) (kMul (kOfRat 2) y)
  have hlam2y : kMul (kMul (kOfRat 2) y) lam = kMul (kOfRat 3) (kMul x x) := by
    change kMul (kMul (kOfRat 2) y)
      (kDiv (kAdd (kMul (kOfRat 3) (kMul x x)) (kOfRat 0)) (kMul (kOfRat 2) y)) = _
    rw [kMul_div_cancel _ _ h2y]
    apply k_ext <;> unfold kAdd kOfRat <;> ring
  set x_back := kSub (kDiv (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3))
                           (kMul (kOfRat 4) U)) kOne
  set y_back := kDiv (kMul Y (kAdd (kMul U U) (kOfRat 3))) (kMul (kOfRat 8) (kMul U U))
  set x2 := kSub (kSub (kMul lam lam) x) x
  set y2 := kSub (kMul lam (kSub x x2)) y
  have hx_eq : x_back = x2 := by
    have hScale : kMul (kMul (kOfRat 4) (kMul y y)) (kMul u u) ≠ kZero :=
      fun h => (kMul_eq_zero h).elim (fun h' => (kMul_eq_zero h').elim h4 hy2) hu2
    apply kMul_left_cancel hScale
    have hxb : kMul (kMul (kOfRat 4) U) x_back =
        kSub (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3)) (kMul (kOfRat 4) U) := by
      change kMul (kMul (kOfRat 4) U)
        (kSub (kDiv (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3))
                    (kMul (kOfRat 4) U)) kOne) = _
      rw [kMul_sub, kMul_div_cancel _ _ h4U, kMul_one]
    have hL : kMul (kMul (kMul (kOfRat 4) (kMul y y)) (kMul u u)) x_back =
        kMul (kMul (kMul u u) (kMul u u)) (kMul (kMul (kOfRat 4) U) x_back) := by
      rw [← hUu2]
      apply k_ext <;> unfold kMul <;> ring
    have hL2 : kMul (kMul (kMul u u) (kMul u u))
        (kSub (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3)) (kMul (kOfRat 4) U)) =
        kSub (kSub (kAdd (kMul (kMul (kMul u u) U) (kMul (kMul u u) U))
                         (kMul (kOfRat 6) (kMul (kMul u u) (kMul (kMul u u) U))))
                   (kMul (kOfRat 3) (kMul (kMul u u) (kMul u u))))
             (kMul (kOfRat 4) (kMul (kMul u u) (kMul (kMul u u) U))) := by
      apply k_ext <;> unfold kMul kAdd kSub <;> ring
    have hR : kMul (kMul (kMul (kOfRat 4) (kMul y y)) (kMul u u)) x2 =
        kMul (kMul u u)
          (kSub (kSub (kMul (kMul (kMul (kOfRat 2) y) lam) (kMul (kMul (kOfRat 2) y) lam))
                      (kMul (kMul (kOfRat 4) (kMul y y)) x))
                (kMul (kMul (kOfRat 4) (kMul y y)) x)) := by
      change kMul (kMul (kMul (kOfRat 4) (kMul y y)) (kMul u u))
        (kSub (kSub (kMul lam lam) x) x) = _
      apply k_ext <;> unfold kMul kSub kOfRat <;> ring
    rw [hL, hxb, hL2, hUu2, hR, hlam2y, hcur]
    change kSub (kSub (kAdd (kMul (kAdd (kMul (kMul x x) x) kOne) (kAdd (kMul (kMul x x) x) kOne))
                            (kMul (kOfRat 6) (kMul (kMul (kAdd x kOne) (kAdd x kOne))
                                                   (kAdd (kMul (kMul x x) x) kOne))))
                      (kMul (kOfRat 3) (kMul (kMul (kAdd x kOne) (kAdd x kOne))
                                             (kMul (kAdd x kOne) (kAdd x kOne)))))
                (kMul (kOfRat 4) (kMul (kMul (kAdd x kOne) (kAdd x kOne))
                                       (kAdd (kMul (kMul x x) x) kOne))) =
      kMul (kMul (kAdd x kOne) (kAdd x kOne))
        (kSub (kSub (kMul (kMul (kOfRat 3) (kMul x x)) (kMul (kOfRat 3) (kMul x x)))
                    (kMul (kMul (kOfRat 4) (kAdd (kMul (kMul x x) x) kOne)) x))
              (kMul (kMul (kOfRat 4) (kAdd (kMul (kMul x x) x) kOne)) x))
    apply k_ext <;> unfold kMul kAdd kSub kOne kOfRat <;> ring
  have hy_eq : y_back = y2 := by
    have hu6 : kMul (kMul u u) (kMul (kMul u u) (kMul u u)) ≠ kZero :=
      fun h => (kMul_eq_zero h).elim hu2 (fun h' => (kMul_eq_zero h').elim hu2 hu2)
    have hScale : kMul (kMul (kOfRat 8) (kMul (kMul y y) (kMul y y)))
                       (kMul (kMul u u) (kMul (kMul u u) (kMul u u))) ≠ kZero :=
      fun h => (kMul_eq_zero h).elim (fun h' => (kMul_eq_zero h').elim h8 hy4) hu6
    apply kMul_left_cancel hScale
    have hyb : kMul (kMul (kOfRat 8) (kMul U U)) y_back =
        kMul Y (kAdd (kMul U U) (kOfRat 3)) := kMul_div_cancel _ _ h8U2
    have hU2u4 : kMul (kMul (kMul u u) (kMul u u)) (kMul U U) =
        kMul (kMul y y) (kMul y y) := by
      calc
        kMul (kMul (kMul u u) (kMul u u)) (kMul U U)
            = kMul (kMul (kMul u u) U) (kMul (kMul u u) U) := by
              apply k_ext <;> unfold kMul <;> ring
        _ = kMul (kMul y y) (kMul y y) := by rw [hUu2]
    have hL : kMul (kMul (kMul (kOfRat 8) (kMul (kMul y y) (kMul y y)))
                         (kMul (kMul u u) (kMul (kMul u u) (kMul u u)))) y_back =
        kMul (kMul (kMul u u) (kMul u u))
          (kMul (kMul (kMul u u) Y)
                (kAdd (kMul (kMul (kMul u u) U) (kMul (kMul u u) U))
                      (kMul (kOfRat 3) (kMul (kMul u u) (kMul u u))))) := by
      calc
        kMul (kMul (kMul (kOfRat 8) (kMul (kMul y y) (kMul y y)))
                   (kMul (kMul u u) (kMul (kMul u u) (kMul u u)))) y_back
            = kMul (kMul (kOfRat 8) (kMul (kMul (kMul u u) (kMul u u)) (kMul U U)))
                   (kMul (kMul (kMul u u) (kMul (kMul u u) (kMul u u))) y_back) := by
              rw [hU2u4]
              apply k_ext <;> unfold kMul <;> ring
        _ = kMul (kMul (kMul (kMul u u) (kMul u u)) (kMul (kMul u u) (kMul u u)))
                 (kMul (kMul u u) (kMul (kMul (kOfRat 8) (kMul U U)) y_back)) := by
              apply k_ext <;> unfold kMul <;> ring
        _ = kMul (kMul (kMul (kMul u u) (kMul u u)) (kMul (kMul u u) (kMul u u)))
                 (kMul (kMul u u) (kMul Y (kAdd (kMul U U) (kOfRat 3)))) := by
              rw [hyb]
        _ = kMul (kMul (kMul u u) (kMul u u))
              (kMul (kMul (kMul u u) Y)
                    (kAdd (kMul (kMul (kMul u u) U) (kMul (kMul u u) U))
                          (kMul (kOfRat 3) (kMul (kMul u u) (kMul u u))))) := by
              apply k_ext <;> unfold kMul kAdd <;> ring
    have hR : kMul (kMul (kMul (kOfRat 8) (kMul (kMul y y) (kMul y y)))
                         (kMul (kMul u u) (kMul (kMul u u) (kMul u u)))) y2 =
        kMul y
          (kMul (kMul (kMul u u) (kMul (kMul u u) (kMul u u)))
            (kSub (kMul (kMul (kMul (kOfRat 2) y) lam)
                        (kSub (kMul (kOfRat 4) (kMul (kMul y y) x))
                              (kSub (kSub (kMul (kMul (kMul (kOfRat 2) y) lam)
                                                (kMul (kMul (kOfRat 2) y) lam))
                                          (kMul (kOfRat 4) (kMul (kMul y y) x)))
                                    (kMul (kOfRat 4) (kMul (kMul y y) x)))))
                  (kMul (kOfRat 8) (kMul (kMul y y) (kMul y y))))) := by
      change kMul (kMul (kMul (kOfRat 8) (kMul (kMul y y) (kMul y y)))
                        (kMul (kMul u u) (kMul (kMul u u) (kMul u u))))
                  (kSub (kMul lam (kSub x (kSub (kSub (kMul lam lam) x) x))) y) = _
      apply k_ext <;> unfold kMul kSub kOfRat <;> ring
    rw [hL, hYu2, hUu2, hR, hlam2y, hcur]
    have hfactor : kMul (kMul (kMul u u) (kMul u u))
        (kMul (kMul y (kSub (kMul u u) (kOfRat 3)))
              (kAdd (kMul (kAdd (kMul (kMul x x) x) kOne) (kAdd (kMul (kMul x x) x) kOne))
                    (kMul (kOfRat 3) (kMul (kMul u u) (kMul u u))))) =
        kMul y
          (kMul (kMul (kMul u u) (kMul u u))
            (kMul (kSub (kMul u u) (kOfRat 3))
                  (kAdd (kMul (kAdd (kMul (kMul x x) x) kOne) (kAdd (kMul (kMul x x) x) kOne))
                        (kMul (kOfRat 3) (kMul (kMul u u) (kMul u u)))))) := by
      apply k_ext <;> unfold kMul <;> ring
    rw [hfactor]
    congr 1
    change kMul (kMul (kMul (kAdd x kOne) (kAdd x kOne)) (kMul (kAdd x kOne) (kAdd x kOne)))
        (kMul (kSub (kMul (kAdd x kOne) (kAdd x kOne)) (kOfRat 3))
              (kAdd (kMul (kAdd (kMul (kMul x x) x) kOne) (kAdd (kMul (kMul x x) x) kOne))
                    (kMul (kOfRat 3) (kMul (kMul (kAdd x kOne) (kAdd x kOne))
                                           (kMul (kAdd x kOne) (kAdd x kOne)))))) =
      kMul (kMul (kMul (kAdd x kOne) (kAdd x kOne))
                 (kMul (kMul (kAdd x kOne) (kAdd x kOne)) (kMul (kAdd x kOne) (kAdd x kOne))))
        (kSub (kMul (kMul (kOfRat 3) (kMul x x))
                    (kSub (kMul (kOfRat 4) (kMul (kAdd (kMul (kMul x x) x) kOne) x))
                          (kSub (kSub (kMul (kMul (kOfRat 3) (kMul x x))
                                            (kMul (kOfRat 3) (kMul x x)))
                                      (kMul (kOfRat 4) (kMul (kAdd (kMul (kMul x x) x) kOne) x)))
                                (kMul (kOfRat 4) (kMul (kAdd (kMul (kMul x x) x) kOne) x)))))
              (kMul (kOfRat 8) (kMul (kAdd (kMul (kMul x x) x) kOne)
                                     (kAdd (kMul (kMul x x) x) kOne))))
    apply k_ext <;> unfold kMul kAdd kSub kOne kOfRat <;> ring
  change (x_back, y_back) = ecAddRaw curveMax x y x y
  unfold ecAddRaw ecAddSlope curveMax
  rw [if_pos rfl]
  exact Prod.ext hx_eq hy_eq

/-! ## 4. Exact Ring Class Numbers via Gauss's Reduced Binary Quadratic Forms -/

private theorem reduced_a_sq_bound (D : Int) (f : ReducedForm D) : 3 * f.a * f.a ≤ -D := by
  have hb2 : f.b * f.b ≤ f.a * f.a := by nlinarith [f.hlow, f.hhigh]
  have hac : 4 * f.a * f.a ≤ 4 * f.a * f.c := by nlinarith [f.ha, f.hac]
  linarith [f.hdisc]

private theorem reduced_neg3 :
    (∃ f : ReducedForm (-3), f.a = 1 ∧ f.b = 1 ∧ f.c = 1) ∧
    (∀ f : ReducedForm (-3), f.a = 1 ∧ f.b = 1 ∧ f.c = 1) := by
  constructor
  · exact ⟨⟨1, 1, 1, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-3) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha1 : f.a = 1 := by nlinarith
    have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
    rcases hb_cases with hb | hb
    · exfalso; have := f.hdisc; rw [ha1, hb] at this; omega
    · have hc : f.c = 1 := by have := f.hdisc; rw [ha1, hb] at this; omega
      exact ⟨ha1, hb, hc⟩

private theorem reduced_neg12 :
    (∃ f : ReducedForm (-12), f.a = 1 ∧ f.b = 0 ∧ f.c = 3) ∧
    (∀ f : ReducedForm (-12), f.a = 1 ∧ f.b = 0 ∧ f.c = 3) := by
  constructor
  · exact ⟨⟨1, 0, 3, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-12) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha_le : f.a ≤ 2 := by nlinarith
    have ha_cases : f.a = 1 ∨ f.a = 2 := by omega
    rcases ha_cases with ha | ha
    · have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
      rcases hb_cases with hb | hb
      · have hc : f.c = 3 := by have := f.hdisc; rw [ha, hb] at this; omega
        exact ⟨ha, hb, hc⟩
      · exfalso; have := f.hdisc; rw [ha, hb] at this; omega
    · exfalso
      have hb_cases : f.b = -1 ∨ f.b = 0 ∨ f.b = 1 ∨ f.b = 2 := by omega
      rcases hb_cases with hb | hb | hb | hb
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have hc : f.c = 2 := by have := f.hdisc; rw [ha, hb] at this; omega
        have hp := f.hprim
        rw [ha, hb, hc] at hp
        exact absurd hp (by decide)

private theorem reduced_neg27 :
    (∃ f : ReducedForm (-27), f.a = 1 ∧ f.b = 1 ∧ f.c = 7) ∧
    (∀ f : ReducedForm (-27), f.a = 1 ∧ f.b = 1 ∧ f.c = 7) := by
  constructor
  · exact ⟨⟨1, 1, 7, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-27) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha_le : f.a ≤ 3 := by nlinarith
    have ha_cases : f.a = 1 ∨ f.a = 2 ∨ f.a = 3 := by omega
    rcases ha_cases with ha | ha | ha
    · have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
      rcases hb_cases with hb | hb
      · exfalso; have := f.hdisc; rw [ha, hb] at this; omega
      · have hc : f.c = 7 := by have := f.hdisc; rw [ha, hb] at this; omega
        exact ⟨ha, hb, hc⟩
    · exfalso
      have hb_cases : f.b = -1 ∨ f.b = 0 ∨ f.b = 1 ∨ f.b = 2 := by omega
      rcases hb_cases with hb | hb | hb | hb <;> (have := f.hdisc; rw [ha, hb] at this; omega)
    · exfalso
      have hb_cases : f.b = -2 ∨ f.b = -1 ∨ f.b = 0 ∨ f.b = 1 ∨ f.b = 2 ∨ f.b = 3 := by omega
      rcases hb_cases with hb | hb | hb | hb | hb | hb
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have hc : f.c = 3 := by have := f.hdisc; rw [ha, hb] at this; omega
        have hp := f.hprim
        rw [ha, hb, hc] at hp
        exact absurd hp (by decide)

private theorem reduced_neg4 :
    (∃ f : ReducedForm (-4), f.a = 1 ∧ f.b = 0 ∧ f.c = 1) ∧
    (∀ f : ReducedForm (-4), f.a = 1 ∧ f.b = 0 ∧ f.c = 1) := by
  constructor
  · exact ⟨⟨1, 0, 1, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-4) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha1 : f.a = 1 := by nlinarith
    have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
    rcases hb_cases with hb | hb
    · have hc : f.c = 1 := by have := f.hdisc; rw [ha1, hb] at this; omega
      exact ⟨ha1, hb, hc⟩
    · exfalso; have := f.hdisc; rw [ha1, hb] at this; omega

private theorem reduced_neg16 :
    (∃ f : ReducedForm (-16), f.a = 1 ∧ f.b = 0 ∧ f.c = 4) ∧
    (∀ f : ReducedForm (-16), f.a = 1 ∧ f.b = 0 ∧ f.c = 4) := by
  constructor
  · exact ⟨⟨1, 0, 4, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-16) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha_le : f.a ≤ 2 := by nlinarith
    have ha_cases : f.a = 1 ∨ f.a = 2 := by omega
    rcases ha_cases with ha | ha
    · have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
      rcases hb_cases with hb | hb
      · have hc : f.c = 4 := by have := f.hdisc; rw [ha, hb] at this; omega
        exact ⟨ha, hb, hc⟩
      · exfalso; have := f.hdisc; rw [ha, hb] at this; omega
    · exfalso
      have hb_cases : f.b = -1 ∨ f.b = 0 ∨ f.b = 1 ∨ f.b = 2 := by omega
      rcases hb_cases with hb | hb | hb | hb
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have hc : f.c = 2 := by have := f.hdisc; rw [ha, hb] at this; omega
        have hp := f.hprim
        rw [ha, hb, hc] at hp
        exact absurd hp (by decide)
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega

private theorem reduced_neg7 :
    (∃ f : ReducedForm (-7), f.a = 1 ∧ f.b = 1 ∧ f.c = 2) ∧
    (∀ f : ReducedForm (-7), f.a = 1 ∧ f.b = 1 ∧ f.c = 2) := by
  constructor
  · exact ⟨⟨1, 1, 2, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-7) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha1 : f.a = 1 := by nlinarith
    have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
    rcases hb_cases with hb | hb
    · exfalso; have := f.hdisc; rw [ha1, hb] at this; omega
    · have hc : f.c = 2 := by have := f.hdisc; rw [ha1, hb] at this; omega
      exact ⟨ha1, hb, hc⟩

private theorem reduced_neg28 :
    (∃ f : ReducedForm (-28), f.a = 1 ∧ f.b = 0 ∧ f.c = 7) ∧
    (∀ f : ReducedForm (-28), f.a = 1 ∧ f.b = 0 ∧ f.c = 7) := by
  constructor
  · exact ⟨⟨1, 0, 7, by omega, by omega, by decide, by omega, by omega, by omega, fun _ => by omega⟩,
      rfl, rfl, rfl⟩
  · intro f
    have hbd := reduced_a_sq_bound (-28) f
    have hpos := f.ha
    have hlow := f.hlow
    have hhigh := f.hhigh
    have ha_le : f.a ≤ 3 := by nlinarith
    have ha_cases : f.a = 1 ∨ f.a = 2 ∨ f.a = 3 := by omega
    rcases ha_cases with ha | ha | ha
    · have hb_cases : f.b = 0 ∨ f.b = 1 := by omega
      rcases hb_cases with hb | hb
      · have hc : f.c = 7 := by have := f.hdisc; rw [ha, hb] at this; omega
        exact ⟨ha, hb, hc⟩
      · exfalso; have := f.hdisc; rw [ha, hb] at this; omega
    · exfalso
      have hb_cases : f.b = -1 ∨ f.b = 0 ∨ f.b = 1 ∨ f.b = 2 := by omega
      rcases hb_cases with hb | hb | hb | hb
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have := f.hdisc; rw [ha, hb] at this; omega
      · have hc : f.c = 4 := by have := f.hdisc; rw [ha, hb] at this; omega
        have hp := f.hprim
        rw [ha, hb, hc] at hp
        exact absurd hp (by decide)
    · exfalso
      have hb_cases : f.b = -2 ∨ f.b = -1 ∨ f.b = 0 ∨ f.b = 1 ∨ f.b = 2 ∨ f.b = 3 := by omega
      rcases hb_cases with hb | hb | hb | hb | hb | hb <;> (have := f.hdisc; rw [ha, hb] at this; omega)

/-! ## 5. Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_321926.main :=
  ⟨⟨⟨kOmega_sq, kOmega_cube, kMul_inv⟩,
    isLatticeEnd_inMaxOrder,
    isLatticeEnd_inCond2Order,
    ⟨cond2_sub_max, not_inCond2Order_omega, max_index2⟩,
    ⟨inMaxOrder_units, inCond2Order_units⟩⟩,
   ⟨curves_invariants,
    omegaAct_onCurve_and_rel,
    ⟨twoTorsion_points.1, twoTorsion_points.2,
     twoIsog_onCurve, dualTwoIsog_onCurve, dualTwoIsog_comp_twoIsog⟩⟩,
   ⟨reduced_neg3, reduced_neg12, reduced_neg27,
    reduced_neg4, reduced_neg16, reduced_neg7, reduced_neg28⟩⟩
