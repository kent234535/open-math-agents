import OMAStatements.S_mo_147243

open OMA.S_mo_147243

namespace OMA.P_mo_147243

/-! ### Part 1: 3D Order-5 Crystallographic Obstruction -/

private def Mat3Z.zero : Mat3Z :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def Mat3Z.add (A B : Mat3Z) : Mat3Z :=
  ⟨ A.a11 + B.a11, A.a12 + B.a12, A.a13 + B.a13,
    A.a21 + B.a21, A.a22 + B.a22, A.a23 + B.a23,
    A.a31 + B.a31, A.a32 + B.a32, A.a33 + B.a33 ⟩

private def Mat3Z.sub (A B : Mat3Z) : Mat3Z :=
  ⟨ A.a11 - B.a11, A.a12 - B.a12, A.a13 - B.a13,
    A.a21 - B.a21, A.a22 - B.a22, A.a23 - B.a23,
    A.a31 - B.a31, A.a32 - B.a32, A.a33 - B.a33 ⟩

private def Mat3Z.smul (c : Int) (A : Mat3Z) : Mat3Z :=
  ⟨ c * A.a11, c * A.a12, c * A.a13,
    c * A.a21, c * A.a22, c * A.a23,
    c * A.a31, c * A.a32, c * A.a33 ⟩

private def Mat3Z.tr (A : Mat3Z) : Int :=
  A.a11 + A.a22 + A.a33

private def Mat3Z.cofTr (A : Mat3Z) : Int :=
  (A.a11 * A.a22 - A.a12 * A.a21) +
  (A.a11 * A.a33 - A.a13 * A.a31) +
  (A.a22 * A.a33 - A.a23 * A.a32)

private def Mat3Z.det (A : Mat3Z) : Int :=
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) -
  A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
  A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)

private lemma mat3z_ext {A B : Mat3Z}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12) (h13 : A.a13 = B.a13)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) (h23 : A.a23 = B.a23)
    (h31 : A.a31 = B.a31) (h32 : A.a32 = B.a32) (h33 : A.a33 = B.a33) :
    A = B := by
  cases A; cases B; simp_all

private lemma mat3z_one_mul (A : Mat3Z) : Mat3Z.mul Mat3Z.one A = A := by
  cases A
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.one] <;> omega

private lemma mat3z_mul_one (A : Mat3Z) : Mat3Z.mul A Mat3Z.one = A := by
  cases A
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.one] <;> omega

private lemma mat3z_mul_zero (A : Mat3Z) : Mat3Z.mul A Mat3Z.zero = Mat3Z.zero := by
  cases A
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.zero] <;> omega

private lemma mat3z_zero_mul (A : Mat3Z) : Mat3Z.mul Mat3Z.zero A = Mat3Z.zero := by
  cases A
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.zero] <;> omega

private lemma mat3z_add_zero (A : Mat3Z) : Mat3Z.add A Mat3Z.zero = A := by
  cases A
  apply mat3z_ext <;> dsimp [Mat3Z.add, Mat3Z.zero] <;> omega

private lemma mat3z_mul_assoc (A B C : Mat3Z) :
    Mat3Z.mul (Mat3Z.mul A B) C = Mat3Z.mul A (Mat3Z.mul B C) := by
  cases A; cases B; cases C
  apply mat3z_ext <;> dsimp [Mat3Z.mul] <;> grind

private lemma mat3z_mul_add (A B C : Mat3Z) :
    Mat3Z.mul A (Mat3Z.add B C) = Mat3Z.add (Mat3Z.mul A B) (Mat3Z.mul A C) := by
  cases A; cases B; cases C
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.add] <;> grind

private lemma mat3z_add_mul (A B C : Mat3Z) :
    Mat3Z.mul (Mat3Z.add A B) C = Mat3Z.add (Mat3Z.mul A C) (Mat3Z.mul B C) := by
  cases A; cases B; cases C
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.add] <;> grind

private lemma mat3z_mul_sub (A B C : Mat3Z) :
    Mat3Z.mul A (Mat3Z.sub B C) = Mat3Z.sub (Mat3Z.mul A B) (Mat3Z.mul A C) := by
  cases A; cases B; cases C
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.sub] <;> grind

private lemma mat3z_sub_mul (A B C : Mat3Z) :
    Mat3Z.mul (Mat3Z.sub A B) C = Mat3Z.sub (Mat3Z.mul A C) (Mat3Z.mul B C) := by
  cases A; cases B; cases C
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.sub] <;> grind

private lemma mat3z_smul_mul (c : Int) (A B : Mat3Z) :
    Mat3Z.mul (Mat3Z.smul c A) B = Mat3Z.smul c (Mat3Z.mul A B) := by
  cases A; cases B
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.smul] <;> grind

private lemma mat3z_mul_smul (c : Int) (A B : Mat3Z) :
    Mat3Z.mul A (Mat3Z.smul c B) = Mat3Z.smul c (Mat3Z.mul A B) := by
  cases A; cases B
  apply mat3z_ext <;> dsimp [Mat3Z.mul, Mat3Z.smul] <;> grind

private lemma mat3z_pow_add (A : Mat3Z) (m n : Nat) :
    Mat3Z.pow A (m + n) = Mat3Z.mul (Mat3Z.pow A m) (Mat3Z.pow A n) := by
  induction n with
  | zero =>
    simp [Mat3Z.pow, mat3z_mul_one]
  | succ n ih =>
    rw [Nat.add_succ, Mat3Z.pow, ih, Mat3Z.pow, mat3z_mul_assoc]

private lemma mat3z_det_mul (A B : Mat3Z) :
    Mat3Z.det (Mat3Z.mul A B) = Mat3Z.det A * Mat3Z.det B := by
  cases A; cases B
  dsimp [Mat3Z.det, Mat3Z.mul]
  grind

private lemma mat3z_det_pow (A : Mat3Z) (n : Nat) :
    Mat3Z.det (Mat3Z.pow A n) = (Mat3Z.det A) ^ n := by
  induction n with
  | zero => rw [Int.pow_zero]; rfl
  | succ n ih =>
    rw [Mat3Z.pow, mat3z_det_mul, ih, Int.pow_succ]

private lemma int_pow5_eq_one (d : Int) (h : d ^ 5 = 1) : d = 1 := by
  have h5 : d * d * d * d * d = 1 := by
    simpa [Int.pow_succ, Int.pow_zero] using h
  by_cases hle : d ≤ 0
  · have h2 : 0 ≤ d * d := Int.mul_nonneg_of_nonpos_of_nonpos hle hle
    have h4 : 0 ≤ (d * d) * (d * d) := Int.mul_nonneg h2 h2
    have h5' : (d * d) * (d * d) * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h4 hle
    have h5eq : d * d * d * d * d = (d * d) * (d * d) * d := by grind
    omega
  · by_cases hge : 2 ≤ d
    · have hpos : 0 ≤ d := by omega
      have h2 : 4 ≤ d * d := Int.mul_le_mul hge hge (by omega) hpos
      have h4 : 16 ≤ (d * d) * (d * d) := Int.mul_le_mul h2 h2 (by omega) (by omega)
      have h5' : 32 ≤ (d * d) * (d * d) * d := Int.mul_le_mul h4 hge (by omega) (by omega)
      have h5eq : d * d * d * d * d = (d * d) * (d * d) * d := by grind
      omega
    · omega

private lemma mat3z_cayley_hamilton (A : Mat3Z) :
    Mat3Z.add
      (Mat3Z.sub (Mat3Z.pow A 3) (Mat3Z.smul (Mat3Z.tr A) (Mat3Z.pow A 2)))
      (Mat3Z.sub (Mat3Z.smul (Mat3Z.cofTr A) A) (Mat3Z.smul (Mat3Z.det A) Mat3Z.one)) =
    Mat3Z.zero := by
  cases A
  apply mat3z_ext <;>
    dsimp [Mat3Z.pow, Mat3Z.mul, Mat3Z.one, Mat3Z.add, Mat3Z.sub, Mat3Z.smul,
           Mat3Z.tr, Mat3Z.cofTr, Mat3Z.det, Mat3Z.zero] <;>
    grind

/-- Infinite descent on `Nat`: `5` is not a rational square (`a² = 5 b² → a = 0 ∧ b = 0`). -/
private lemma nat_sq_eq_five_mul_sq : ∀ n : Nat, ∀ a b : Nat,
    a + b ≤ n → a * a = 5 * (b * b) → a = 0 ∧ b = 0
  | 0, a, b, hle, _ => by omega
  | n + 1, a, b, hle, h => by
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := by
        cases a with
        | zero => rfl
        | succ k =>
          have : (k + 1) * (k + 1) ≥ 1 := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
          omega
      exact ⟨ha, rfl⟩
    · have ha5 : a % 5 = 0 := by
        have hmod : (a * a) % 5 = 0 := by omega
        have hsq : (a % 5) * (a % 5) % 5 = 0 := by
          rw [← Nat.mul_mod]
          exact hmod
        have hlt : a % 5 < 5 := Nat.mod_lt a (by omega)
        match hrem : a % 5 with
        | 0 => rfl
        | 1 => rw [hrem] at hsq; omega
        | 2 => rw [hrem] at hsq; omega
        | 3 => rw [hrem] at hsq; omega
        | 4 => rw [hrem] at hsq; omega
        | k + 5 => omega
      obtain ⟨a', ha'⟩ : ∃ a', a = 5 * a' := ⟨a / 5, by omega⟩
      have hb_eq : b * b = 5 * (a' * a') := by
        rw [ha'] at h
        have : 5 * (5 * (a' * a')) = 5 * (b * b) := by
          calc 5 * (5 * (a' * a')) = (5 * a') * (5 * a') := by grind
            _ = 5 * (b * b) := h
        omega
      have hlt : b + a' ≤ n := by
        have : a' < a := by
          by_cases ha0 : a' = 0
          · subst ha0
            have : b * b = 0 := by omega
            have : b = 0 := by
              cases b with
              | zero => rfl
              | succ k =>
                have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
                omega
            exact absurd this hb
          · omega
        omega
      have ⟨hb0, ha'0⟩ := nat_sq_eq_five_mul_sq n b a' hlt hb_eq
      exact ⟨by omega, hb0⟩

private lemma int_sq_eq_five_mul_sq (a b : Int) (h : a * a = 5 * (b * b)) : a = 0 ∧ b = 0 := by
  have hnat : a.natAbs * a.natAbs = 5 * (b.natAbs * b.natAbs) := by
    have h1 : Int.ofNat (a.natAbs * a.natAbs) = Int.ofNat (5 * (b.natAbs * b.natAbs)) := by
      have ha : (a.natAbs : Int) * (a.natAbs : Int) = a * a := Int.natAbs_mul_self
      have hb : (b.natAbs : Int) * (b.natAbs : Int) = b * b := Int.natAbs_mul_self
      simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
      rw [ha, hb]
      exact h
    exact Int.ofNat.inj h1
  have ⟨ha0, hb0⟩ := nat_sq_eq_five_mul_sq (a.natAbs + b.natAbs) a.natAbs b.natAbs (Nat.le_refl _) hnat
  exact ⟨Int.natAbs_eq_zero.mp ha0, Int.natAbs_eq_zero.mp hb0⟩

private def res5 (t s : Int) : Int :=
  s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 - 5 * s ^ 2 * t + s * t ^ 3 -
  5 * s * t ^ 2 - 5 * s * t + 5 * s + t ^ 4 + 5 * t + 5

private lemma res5_ne_zero (t s : Int) : res5 t s ≠ 0 := by
  intro hr
  let U : Int := 2 * s * s + s * t + 2 * t * t + 5
  let V : Int := -s * t - 2 * s - 2 * t + 1
  have hdecomp : 4 * res5 t s = U * U - 5 * (V * V) := by
    dsimp [res5, U, V]
    grind
  have hsq : U * U = 5 * (V * V) := by omega
  have hU0 : U = 0 := (int_sq_eq_five_mul_sq U V hsq).1
  have hUpos : 4 * U = (2 * s + t) * (2 * s + t) + 4 * (s * s) + 7 * (t * t) + 20 := by
    dsimp [U]
    grind
  have int_sq_nonneg : ∀ x : Int, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h1 : 0 ≤ (2 * s + t) * (2 * s + t) := int_sq_nonneg (2 * s + t)
  have h2 : 0 ≤ s * s := int_sq_nonneg s
  have h3 : 0 ≤ t * t := int_sq_nonneg t
  omega

private lemma mat3z_smul_eq_zero {c : Int} {A : Mat3Z} (hc : c ≠ 0)
    (h : Mat3Z.smul c A = Mat3Z.zero) : A = Mat3Z.zero := by
  cases A
  dsimp [Mat3Z.smul, Mat3Z.zero] at h
  injection h with h11 h12 h13 h21 h22 h23 h31 h32 h33
  apply mat3z_ext <;> dsimp [Mat3Z.zero]
  · exact (Int.mul_eq_zero.mp h11).resolve_left hc
  · exact (Int.mul_eq_zero.mp h12).resolve_left hc
  · exact (Int.mul_eq_zero.mp h13).resolve_left hc
  · exact (Int.mul_eq_zero.mp h21).resolve_left hc
  · exact (Int.mul_eq_zero.mp h22).resolve_left hc
  · exact (Int.mul_eq_zero.mp h23).resolve_left hc
  · exact (Int.mul_eq_zero.mp h31).resolve_left hc
  · exact (Int.mul_eq_zero.mp h32).resolve_left hc
  · exact (Int.mul_eq_zero.mp h33).resolve_left hc

private lemma mat3z_sub_eq_zero {A B : Mat3Z} (h : Mat3Z.sub A B = Mat3Z.zero) : A = B := by
  cases A; cases B
  dsimp [Mat3Z.sub, Mat3Z.zero] at h
  injection h with h11 h12 h13 h21 h22 h23 h31 h32 h33
  apply mat3z_ext <;> dsimp only <;> omega

private def b_u3 (t s : Int) : Int :=
  -s ^ 3 - s ^ 2 * t + s ^ 2 - s * t ^ 2 + 4 * s * t + s - t ^ 3 + t ^ 2 + t - 2
private def b_u2 (t s : Int) : Int :=
  -s ^ 3 - s ^ 2 * t - s * t ^ 2 + s * t + s + t ^ 2 + 3 * t + 1
private def b_u1 (t s : Int) : Int :=
  -s ^ 3 - s ^ 2 * t - s ^ 2 + 2 * s * t + 2 * t ^ 2 + t - 1
private def b_u0 (t s : Int) : Int :=
  -s ^ 3 + 3 * s * t - 2 * s + t ^ 2 - 3
private def b_v2 (t s : Int) : Int :=
  s ^ 3 + s ^ 2 * t - s ^ 2 + s * t ^ 2 - 4 * s * t - s + t ^ 3 - t ^ 2 - t + 2
private def b_v1 (t s : Int) : Int :=
  -s ^ 3 * t - s ^ 2 * t ^ 2 + s ^ 2 * t + s ^ 2 - s * t ^ 3 +
  4 * s * t ^ 2 + 4 * s * t - t ^ 4 + t ^ 2 - 4 * t - 3
private def b_v0 (t s : Int) : Int :=
  s ^ 4 + s ^ 3 * t - s ^ 3 + s ^ 2 * t ^ 2 - 5 * s ^ 2 * t + s * t ^ 3 -
  5 * s * t ^ 2 - 2 * s * t + 3 * s + t ^ 4 + t ^ 2 + 5 * t + 2

private lemma bezout_coeff7 (t s : Int) : b_u3 t s + b_v2 t s = 0 := by
  dsimp [b_u3, b_v2]; grind
private lemma bezout_coeff6 (t s : Int) :
    b_u2 t s - b_u3 t s - t * b_u3 t s + b_v1 t s = 0 := by
  dsimp [b_u3, b_u2, b_v1]; grind
private lemma bezout_coeff5 (t s : Int) :
    b_u1 t s - b_u2 t s - t * (b_u2 t s - b_u3 t s) + s * b_u3 t s + b_v0 t s = 0 := by
  dsimp [b_u3, b_u2, b_u1, b_v0]; grind
private lemma bezout_coeff4 (t s : Int) :
    b_u0 t s - b_u1 t s - t * (b_u1 t s - b_u2 t s) + s * (b_u2 t s - b_u3 t s) - b_u3 t s = 0 := by
  dsimp [b_u3, b_u2, b_u1, b_u0]; grind
private lemma bezout_coeff3 (t s : Int) :
    -b_u0 t s - t * (b_u0 t s - b_u1 t s) + s * (b_u1 t s - b_u2 t s) - (b_u2 t s - b_u3 t s) = 0 := by
  dsimp [b_u3, b_u2, b_u1, b_u0]; grind
private lemma bezout_coeff2 (t s : Int) :
    t * b_u0 t s + s * (b_u0 t s - b_u1 t s) - (b_u1 t s - b_u2 t s) - b_v2 t s = 0 := by
  dsimp [b_u2, b_u1, b_u0, b_v2]; grind
private lemma bezout_coeff1 (t s : Int) :
    -s * b_u0 t s - (b_u0 t s - b_u1 t s) - b_v1 t s = res5 t s := by
  dsimp [b_u1, b_u0, b_v1, res5]; grind
private lemma bezout_coeff0 (t s : Int) :
    b_u0 t s - b_v0 t s = -res5 t s := by
  dsimp [b_u0, b_v0, res5]; grind

private lemma bezout_entry (t s x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    (((((b_u3 t s * x7 + b_u2 t s * x6) + (b_u1 t s * x5 + b_u0 t s * x4)) -
       ((b_u3 t s * x6 + b_u2 t s * x5) + (b_u1 t s * x4 + b_u0 t s * x3))) -
      t * (((b_u3 t s * x6 + b_u2 t s * x5) + (b_u1 t s * x4 + b_u0 t s * x3)) -
           ((b_u3 t s * x5 + b_u2 t s * x4) + (b_u1 t s * x3 + b_u0 t s * x2)))) +
     (s * (((b_u3 t s * x5 + b_u2 t s * x4) + (b_u1 t s * x3 + b_u0 t s * x2)) -
           ((b_u3 t s * x4 + b_u2 t s * x3) + (b_u1 t s * x2 + b_u0 t s * x1))) -
      (((b_u3 t s * x4 + b_u2 t s * x3) + (b_u1 t s * x2 + b_u0 t s * x1)) -
       ((b_u3 t s * x3 + b_u2 t s * x2) + (b_u1 t s * x1 + b_u0 t s * x0))))) +
    (((b_v2 t s * x7 + b_v1 t s * x6) + b_v0 t s * x5) -
     ((b_v2 t s * x2 + b_v1 t s * x1) + b_v0 t s * x0)) =
    res5 t s * (x1 - x0) := by
  have c7 := bezout_coeff7 t s
  have c6 := bezout_coeff6 t s
  have c5 := bezout_coeff5 t s
  have c4 := bezout_coeff4 t s
  have c3 := bezout_coeff3 t s
  have c2 := bezout_coeff2 t s
  have c1 := bezout_coeff1 t s
  have c0 := bezout_coeff0 t s
  have hlin :
      (((((b_u3 t s * x7 + b_u2 t s * x6) + (b_u1 t s * x5 + b_u0 t s * x4)) -
         ((b_u3 t s * x6 + b_u2 t s * x5) + (b_u1 t s * x4 + b_u0 t s * x3))) -
        t * (((b_u3 t s * x6 + b_u2 t s * x5) + (b_u1 t s * x4 + b_u0 t s * x3)) -
             ((b_u3 t s * x5 + b_u2 t s * x4) + (b_u1 t s * x3 + b_u0 t s * x2)))) +
       (s * (((b_u3 t s * x5 + b_u2 t s * x4) + (b_u1 t s * x3 + b_u0 t s * x2)) -
             ((b_u3 t s * x4 + b_u2 t s * x3) + (b_u1 t s * x2 + b_u0 t s * x1))) -
        (((b_u3 t s * x4 + b_u2 t s * x3) + (b_u1 t s * x2 + b_u0 t s * x1)) -
         ((b_u3 t s * x3 + b_u2 t s * x2) + (b_u1 t s * x1 + b_u0 t s * x0))))) +
      (((b_v2 t s * x7 + b_v1 t s * x6) + b_v0 t s * x5) -
       ((b_v2 t s * x2 + b_v1 t s * x1) + b_v0 t s * x0)) =
      (b_u3 t s + b_v2 t s) * x7 +
      (b_u2 t s - b_u3 t s - t * b_u3 t s + b_v1 t s) * x6 +
      (b_u1 t s - b_u2 t s - t * (b_u2 t s - b_u3 t s) + s * b_u3 t s + b_v0 t s) * x5 +
      (b_u0 t s - b_u1 t s - t * (b_u1 t s - b_u2 t s) + s * (b_u2 t s - b_u3 t s) - b_u3 t s) * x4 +
      (-b_u0 t s - t * (b_u0 t s - b_u1 t s) + s * (b_u1 t s - b_u2 t s) - (b_u2 t s - b_u3 t s)) * x3 +
      (t * b_u0 t s + s * (b_u0 t s - b_u1 t s) - (b_u1 t s - b_u2 t s) - b_v2 t s) * x2 +
      (-s * b_u0 t s - (b_u0 t s - b_u1 t s) - b_v1 t s) * x1 +
      (b_u0 t s - b_v0 t s) * x0 := by
    generalize b_u3 t s = u3
    generalize b_u2 t s = u2
    generalize b_u1 t s = u1
    generalize b_u0 t s = u0
    generalize b_v2 t s = v2
    generalize b_v1 t s = v1
    generalize b_v0 t s = v0
    grind
  rw [hlin, c7, c6, c5, c4, c3, c2, c1, c0]
  grind

private lemma mat3z_eval_bezout (A : Mat3Z) (t s : Int)
    (hCH : Mat3Z.add
      (Mat3Z.sub (Mat3Z.pow A 3) (Mat3Z.smul t (Mat3Z.pow A 2)))
      (Mat3Z.sub (Mat3Z.smul s A) Mat3Z.one) = Mat3Z.zero)
    (h5 : Mat3Z.pow A 5 = Mat3Z.one) :
    Mat3Z.smul (res5 t s) (Mat3Z.sub A Mat3Z.one) = Mat3Z.zero := by
  let U_A : Mat3Z :=
    Mat3Z.add
      (Mat3Z.add (Mat3Z.smul (b_u3 t s) (Mat3Z.pow A 3)) (Mat3Z.smul (b_u2 t s) (Mat3Z.pow A 2)))
      (Mat3Z.add (Mat3Z.smul (b_u1 t s) A) (Mat3Z.smul (b_u0 t s) Mat3Z.one))
  let V_A : Mat3Z :=
    Mat3Z.add
      (Mat3Z.add (Mat3Z.smul (b_v2 t s) (Mat3Z.pow A 2)) (Mat3Z.smul (b_v1 t s) A))
      (Mat3Z.smul (b_v0 t s) Mat3Z.one)
  let P_A : Mat3Z :=
    Mat3Z.add
      (Mat3Z.sub (Mat3Z.pow A 3) (Mat3Z.smul t (Mat3Z.pow A 2)))
      (Mat3Z.sub (Mat3Z.smul s A) Mat3Z.one)
  let Q_A : Mat3Z := Mat3Z.sub (Mat3Z.pow A 5) Mat3Z.one
  have hQ0 : Q_A = Mat3Z.zero := by
    dsimp [Q_A]
    rw [h5]
    apply mat3z_ext <;> rfl
  have hLHS :
      Mat3Z.add (Mat3Z.mul (Mat3Z.mul U_A (Mat3Z.sub A Mat3Z.one)) P_A) (Mat3Z.mul V_A Q_A) =
      Mat3Z.zero := by
    have hP0 : P_A = Mat3Z.zero := hCH
    rw [hP0, hQ0, mat3z_mul_zero, mat3z_mul_zero, mat3z_add_zero]
  have hpow1 : Mat3Z.pow A 1 = A := mat3z_one_mul A
  have hpow_mul : ∀ m n, Mat3Z.mul (Mat3Z.pow A m) (Mat3Z.pow A n) = Mat3Z.pow A (m + n) :=
    fun m n => (mat3z_pow_add A m n).symm
  have hmulA : ∀ m, Mat3Z.mul (Mat3Z.pow A m) A = Mat3Z.pow A (m + 1) := fun _ => rfl
  have hAmul : ∀ m, Mat3Z.mul A (Mat3Z.pow A m) = Mat3Z.pow A (m + 1) := by
    intro m
    calc Mat3Z.mul A (Mat3Z.pow A m)
        = Mat3Z.mul (Mat3Z.pow A 1) (Mat3Z.pow A m) := by rw [hpow1]
      _ = Mat3Z.pow A (1 + m) := hpow_mul 1 m
      _ = Mat3Z.pow A (m + 1) := by rw [Nat.add_comm]
  have hA2 : Mat3Z.mul A A = Mat3Z.pow A 2 := by
    simpa [hpow1] using hmulA 1
  have hIdent :
      Mat3Z.add (Mat3Z.mul (Mat3Z.mul U_A (Mat3Z.sub A Mat3Z.one)) P_A) (Mat3Z.mul V_A Q_A) =
      Mat3Z.smul (res5 t s) (Mat3Z.sub A Mat3Z.one) := by
    dsimp [U_A, V_A, P_A, Q_A]
    simp only [mat3z_mul_add, mat3z_add_mul, mat3z_mul_sub, mat3z_sub_mul,
               mat3z_smul_mul, mat3z_mul_smul, mat3z_mul_one, mat3z_one_mul,
               hpow_mul, hmulA, hAmul, hA2, Nat.reduceAdd]
    generalize Mat3Z.pow A 7 = A7
    generalize Mat3Z.pow A 6 = A6
    generalize Mat3Z.pow A 5 = A5
    generalize Mat3Z.pow A 4 = A4
    generalize Mat3Z.pow A 3 = A3
    generalize Mat3Z.pow A 2 = A2
    apply mat3z_ext
    · exact bezout_entry t s Mat3Z.one.a11 A.a11 A2.a11 A3.a11 A4.a11 A5.a11 A6.a11 A7.a11
    · exact bezout_entry t s Mat3Z.one.a12 A.a12 A2.a12 A3.a12 A4.a12 A5.a12 A6.a12 A7.a12
    · exact bezout_entry t s Mat3Z.one.a13 A.a13 A2.a13 A3.a13 A4.a13 A5.a13 A6.a13 A7.a13
    · exact bezout_entry t s Mat3Z.one.a21 A.a21 A2.a21 A3.a21 A4.a21 A5.a21 A6.a21 A7.a21
    · exact bezout_entry t s Mat3Z.one.a22 A.a22 A2.a22 A3.a22 A4.a22 A5.a22 A6.a22 A7.a22
    · exact bezout_entry t s Mat3Z.one.a23 A.a23 A2.a23 A3.a23 A4.a23 A5.a23 A6.a23 A7.a23
    · exact bezout_entry t s Mat3Z.one.a31 A.a31 A2.a31 A3.a31 A4.a31 A5.a31 A6.a31 A7.a31
    · exact bezout_entry t s Mat3Z.one.a32 A.a32 A2.a32 A3.a32 A4.a32 A5.a32 A6.a32 A7.a32
    · exact bezout_entry t s Mat3Z.one.a33 A.a33 A2.a33 A3.a33 A4.a33 A5.a33 A6.a33 A7.a33
  rw [← hIdent]
  exact hLHS

private theorem mat3z_pow5_eq_one_imp_one (A : Mat3Z) (h5 : Mat3Z.pow A 5 = Mat3Z.one) :
    A = Mat3Z.one := by
  have hdet5 : (Mat3Z.det A) ^ 5 = 1 := by
    rw [← mat3z_det_pow, h5]
    rfl
  have hdet1 : Mat3Z.det A = 1 := int_pow5_eq_one (Mat3Z.det A) hdet5
  have hCH := mat3z_cayley_hamilton A
  rw [hdet1] at hCH
  have hsmul1 : Mat3Z.smul 1 Mat3Z.one = Mat3Z.one := by
    apply mat3z_ext <;> rfl
  rw [hsmul1] at hCH
  have hres := mat3z_eval_bezout A (Mat3Z.tr A) (Mat3Z.cofTr A) hCH h5
  have hsub := mat3z_smul_eq_zero (res5_ne_zero (Mat3Z.tr A) (Mat3Z.cofTr A)) hres
  exact mat3z_sub_eq_zero hsub

private theorem faithful_rep_no_order5
    (G : Type) (e : G) (gmul : G → G → G) (ρ : G → Mat3Z)
    (he : ρ e = Mat3Z.one)
    (hmul : ∀ x y : G, ρ (gmul x y) = Mat3Z.mul (ρ x) (ρ y))
    (hinj : ∀ x y : G, ρ x = ρ y → x = y)
    (g : G) (hg : gmul (gmul (gmul (gmul g g) g) g) g = e) : g = e := by
  have h5 : Mat3Z.pow (ρ g) 5 = Mat3Z.one := by
    dsimp [Mat3Z.pow]
    rw [mat3z_one_mul, ← hmul, ← hmul, ← hmul, ← hmul, hg, he]
  have h1 : ρ g = Mat3Z.one := mat3z_pow5_eq_one_imp_one (ρ g) h5
  exact hinj g e (h1.trans he.symm)

/-! ### Part 2: Order-5 Realization over `ℤ[φ]` -/

private theorem zphi_order5_exists :
    ∃ R : Mat3Phi,
      Mat3Phi.pow R 5 = Mat3Phi.one ∧ R ≠ Mat3Phi.one ∧ Mat3Phi.tr R = ⟨0, 1⟩ := by
  refine ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩,
    rfl, ?_, rfl⟩
  intro h
  have h11 := congrArg (fun M => M.a11.re) h
  dsimp [Mat3Phi.one, ZPhi.one] at h11
  omega

/-! ### Part 3: General Poincaré Series Identities -/

private lemma poincare_dim_formula (ds : List Nat) (hds : ∀ d, d ∈ ds → 1 ≤ d) :
    poincareDim ds = ds.length + 2 * reflectionCount ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : 1 ≤ d := hds d (List.Mem.head ds)
    have htl : ∀ x, x ∈ ds → 1 ≤ x := fun x hx => hds x (List.Mem.tail d hx)
    have ih' := ih htl
    dsimp [poincareDim, reflectionCount]
    omega

private lemma poincare_zero (ds : List Nat) (hds : ∀ d, d ∈ ds → 1 ≤ d) :
    poincarePoly ds 0 = 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : 1 ≤ d := hds d (List.Mem.head ds)
    have htl : ∀ x, x ∈ ds → 1 ≤ x := fun x hx => hds x (List.Mem.tail d hx)
    dsimp [poincarePoly, mulOnePlusMonomial]
    have hnot : ¬ (2 * d - 1 ≤ 0) := by omega
    rw [if_neg hnot, ih htl]
    omega

private lemma poincare_gt_dim (ds : List Nat) :
    ∀ k : Nat, poincareDim ds < k → poincarePoly ds k = 0 := by
  induction ds with
  | nil =>
    intro k hk
    dsimp [poincarePoly, poincareDim] at *
    have hne : k ≠ 0 := by omega
    rw [if_neg hne]
  | cons d ds ih =>
    intro k hk
    dsimp [poincarePoly, mulOnePlusMonomial, poincareDim] at *
    have h1 : poincarePoly ds k = 0 := ih k (by omega)
    rw [h1]
    split
    · next hle =>
      have h2 : poincarePoly ds (k - (2 * d - 1)) = 0 := ih (k - (2 * d - 1)) (by omega)
      rw [h2]
      omega
    · omega

private lemma poincare_top (ds : List Nat) (hds : ∀ d, d ∈ ds → 1 ≤ d) :
    poincarePoly ds (poincareDim ds) = 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : 1 ≤ d := hds d (List.Mem.head ds)
    have htl : ∀ x, x ∈ ds → 1 ≤ x := fun x hx => hds x (List.Mem.tail d hx)
    dsimp [poincarePoly, mulOnePlusMonomial, poincareDim]
    have hgt : poincareDim ds < (2 * d - 1) + poincareDim ds := by omega
    have h0 : poincarePoly ds ((2 * d - 1) + poincareDim ds) = 0 := poincare_gt_dim ds _ hgt
    have hle : 2 * d - 1 ≤ (2 * d - 1) + poincareDim ds := by omega
    have hsub : (2 * d - 1) + poincareDim ds - (2 * d - 1) = poincareDim ds := by omega
    rw [h0, if_pos hle, hsub, ih htl]
    omega

private lemma poincare_duality (ds : List Nat) :
    ∀ k : Nat, k ≤ poincareDim ds →
      poincarePoly ds k = poincarePoly ds (poincareDim ds - k) := by
  induction ds with
  | nil =>
    intro k hk
    dsimp [poincareDim] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | cons d ds ih =>
    intro k hk
    dsimp [poincarePoly, mulOnePlusMonomial, poincareDim] at *
    by_cases hkD : k ≤ poincareDim ds
    · have hle2 : 2 * d - 1 ≤ 2 * d - 1 + poincareDim ds - k := by omega
      rw [if_pos hle2]
      have hsub2 : 2 * d - 1 + poincareDim ds - k - (2 * d - 1) = poincareDim ds - k := by omega
      rw [hsub2, ih k hkD]
      by_cases hmk : 2 * d - 1 ≤ k
      · rw [if_pos hmk]
        have hsub1 : k - (2 * d - 1) ≤ poincareDim ds := by omega
        have h1 := ih (k - (2 * d - 1)) hsub1
        have heq : poincareDim ds - (k - (2 * d - 1)) = 2 * d - 1 + poincareDim ds - k := by omega
        rw [heq] at h1
        rw [h1]
        omega
      · rw [if_neg hmk]
        have hgt : poincareDim ds < 2 * d - 1 + poincareDim ds - k := by omega
        rw [poincare_gt_dim ds (2 * d - 1 + poincareDim ds - k) hgt]
        omega
    · have hgt1 : poincareDim ds < k := by omega
      rw [poincare_gt_dim ds k hgt1]
      have hnot2 : ¬ (2 * d - 1 ≤ 2 * d - 1 + poincareDim ds - k) := by omega
      rw [if_neg hnot2]
      by_cases hmk : 2 * d - 1 ≤ k
      · rw [if_pos hmk]
        have hsub1 : k - (2 * d - 1) ≤ poincareDim ds := by omega
        have h1 := ih (k - (2 * d - 1)) hsub1
        have heq : poincareDim ds - (k - (2 * d - 1)) = 2 * d - 1 + poincareDim ds - k := by omega
        rw [heq] at h1
        rw [h1]
        omega
      · rw [if_neg hmk]
        have hgt2 : poincareDim ds < 2 * d - 1 + poincareDim ds - k := by omega
        rw [poincare_gt_dim ds (2 * d - 1 + poincareDim ds - k) hgt2]

private lemma polyEval_eq_of_zero_above (p : Nat → Int) (D : Nat)
    (h0 : ∀ k, D < k → p k = 0) (n : Nat) (x : Int) :
    polyEval p (D + n) x = polyEval p D x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, polyEval, ih, h0 (D + n + 1) (by omega)]
    omega

private lemma polyEval_add (p q : Nat → Int) (N : Nat) (x : Int) :
    polyEval (fun k => p k + q k) N x = polyEval p N x + polyEval q N x := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp [polyEval]
    rw [ih]
    grind

private lemma polyEval_shift (p : Nat → Int) (m D : Nat) (x : Int) :
    polyEval (fun k => if m ≤ k then p (k - m) else 0) (m + D) x =
      x ^ m * polyEval p D x := by
  induction D with
  | zero =>
    have hlt : ∀ j, j < m → polyEval (fun k => if m ≤ k then p (k - m) else 0) j x = 0 := by
      intro j hj
      induction j with
      | zero =>
        dsimp [polyEval]
        rw [if_neg (by omega)]
      | succ j ihj =>
        dsimp [polyEval]
        rw [ihj (by omega), if_neg (by omega)]
        omega
    cases m with
    | zero =>
      dsimp [polyEval]
      simp
    | succ m' =>
      rw [Nat.add_zero]
      dsimp [polyEval]
      rw [hlt m' (by omega), if_pos (Nat.le_refl _), Nat.sub_self]
      grind
  | succ D ih =>
    rw [Nat.add_succ]
    dsimp [polyEval]
    rw [ih, if_pos (by omega)]
    have hsub : m + D + 1 - m = D + 1 := by omega
    rw [hsub]
    have hpow : x ^ (m + D + 1) = x ^ m * x ^ (D + 1) := by
      rw [Nat.add_assoc, Int.pow_add]
    rw [hpow]
    grind

private lemma polyEval_mulOnePlus (p : Nat → Int) (m D : Nat) (x : Int)
    (h0 : ∀ k, D < k → p k = 0) :
    polyEval (mulOnePlusMonomial m p) (m + D) x = (1 + x ^ m) * polyEval p D x := by
  have hsplit : polyEval (mulOnePlusMonomial m p) (m + D) x =
      polyEval p (m + D) x + polyEval (fun k => if m ≤ k then p (k - m) else 0) (m + D) x :=
    polyEval_add p (fun k => if m ≤ k then p (k - m) else 0) (m + D) x
  rw [hsplit]
  have h1 : polyEval p (m + D) x = polyEval p D x := by
    rw [Nat.add_comm]
    exact polyEval_eq_of_zero_above p D h0 m x
  rw [h1, polyEval_shift]
  grind

private lemma poincare_eval_one (ds : List Nat) :
    polyEval (poincarePoly ds) (poincareDim ds) 1 = (2 : Int) ^ ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    dsimp [poincarePoly, poincareDim]
    rw [polyEval_mulOnePlus (poincarePoly ds) (2 * d - 1) (poincareDim ds) 1 (poincare_gt_dim ds)]
    rw [ih]
    have hone : (1 : Int) ^ (2 * d - 1) = 1 := Int.one_pow
    rw [hone, Int.pow_succ]
    grind

private lemma neg_one_pow_odd (k : Nat) : (-1 : Int) ^ (2 * k + 1) = -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq, Int.pow_add, ih]
    rfl

private lemma poincare_eval_neg_one (ds : List Nat) (hds : ∀ d, d ∈ ds → 1 ≤ d) (hne : ds ≠ []) :
    polyEval (poincarePoly ds) (poincareDim ds) (-1) = 0 := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds =>
    have hd : 1 ≤ d := hds d (List.Mem.head ds)
    dsimp [poincarePoly, poincareDim]
    rw [polyEval_mulOnePlus (poincarePoly ds) (2 * d - 1) (poincareDim ds) (-1) (poincare_gt_dim ds)]
    have hodd : 2 * d - 1 = 2 * (d - 1) + 1 := by omega
    rw [hodd, neg_one_pow_odd]
    omega

/-! ### Part 4: Exact Type `H₃` Poincaré Series -/

private lemma h3_poincare_coeff (k : Nat) :
    poincarePoly [2, 6, 10] k =
      if k = 0 ∨ k = 3 ∨ k = 11 ∨ k = 14 ∨ k = 19 ∨ k = 22 ∨ k = 30 ∨ k = 33
      then 1 else 0 := by
  by_cases hk : k < 34
  · have hfin : ∀ i : Fin 34,
        poincarePoly [2, 6, 10] i.val =
          if i.val = 0 ∨ i.val = 3 ∨ i.val = 11 ∨ i.val = 14 ∨
             i.val = 19 ∨ i.val = 22 ∨ i.val = 30 ∨ i.val = 33
          then 1 else 0 := by
      decide
    exact hfin ⟨k, hk⟩
  · have hgt : poincareDim [2, 6, 10] < k := by
      dsimp [poincareDim]
      omega
    rw [poincare_gt_dim [2, 6, 10] k hgt]
    rw [if_neg (by omega)]

end OMA.P_mo_147243

open OMA.P_mo_147243 in
theorem OMA.solution : type_of% @OMA.S_mo_147243.main := by
  refine ⟨mat3z_pow5_eq_one_imp_one, faithful_rep_no_order5, zphi_order5_exists, ?_, ?_⟩
  · intro ds hds
    exact ⟨poincare_dim_formula ds hds,
           poincare_zero ds hds,
           poincare_top ds hds,
           poincare_gt_dim ds,
           poincare_duality ds,
           poincare_eval_one ds,
           poincare_eval_neg_one ds hds⟩
  · exact ⟨rfl, rfl, rfl, h3_poincare_coeff⟩
