import OMAStatements.S_mo_351169

namespace OMA.P_mo_351169

open OMA.S_mo_351169

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private theorem quat_ext {x y : Quat}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  simp only [Quat.mk.injEq]
  exact ⟨ha, hb, hc, hd⟩

private theorem unitQuat_ext {p q : UnitQuat} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  simp only [UnitQuat.mk.injEq]
  exact h

private theorem mat4_ext {A B : Mat4} (h : ∀ i j : Fin 4, A i j = B i j) : A = B := by
  funext i j
  exact h i j

private theorem quat_mul_one (x : Quat) : Quat.mul x Quat.one = x := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.one] <;> ring

private theorem quat_one_mul (x : Quat) : Quat.mul Quat.one x = x := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.one] <;> ring

private theorem quat_mul_assoc (x y z : Quat) :
    Quat.mul (Quat.mul x y) z = Quat.mul x (Quat.mul y z) := by
  apply quat_ext <;> dsimp [Quat.mul] <;> ring

private theorem quat_conj_mul (x y : Quat) :
    (Quat.mul x y).conj = Quat.mul y.conj x.conj := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.conj] <;> ring

private theorem quat_conj_one : Quat.one.conj = Quat.one := rfl

private theorem quat_mul_conj_self (x : Quat) :
    Quat.mul x x.conj = Quat.smul x.normSq Quat.one := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.conj, Quat.smul, Quat.normSq, Quat.one] <;> ring

private theorem quat_conj_mul_self (x : Quat) :
    Quat.mul x.conj x = Quat.smul x.normSq Quat.one := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.conj, Quat.smul, Quat.normSq, Quat.one] <;> ring

private theorem quat_smul_one (x : Quat) : Quat.smul 1 x = x := by
  apply quat_ext <;> dsimp [Quat.smul] <;> ring

private theorem quat_mul_smul_right (x y : Quat) (r : Rat) :
    Quat.mul x (Quat.smul r y) = Quat.smul r (Quat.mul x y) := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.smul] <;> ring

private theorem quat_smul_smul (r s : Rat) (x : Quat) :
    Quat.smul r (Quat.smul s x) = Quat.smul (r * s) x := by
  apply quat_ext <;> dsimp [Quat.smul] <;> ring

private theorem quat_mul_add_right (x y z : Quat) :
    Quat.mul x (Quat.add y z) = Quat.add (Quat.mul x y) (Quat.mul x z) := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.add] <;> ring

private theorem quat_mul_add_left (x y z : Quat) :
    Quat.mul (Quat.add x y) z = Quat.add (Quat.mul x z) (Quat.mul y z) := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.add] <;> ring

private theorem quat_mul_smul_left (r : Rat) (x y : Quat) :
    Quat.mul (Quat.smul r x) y = Quat.smul r (Quat.mul x y) := by
  apply quat_ext <;> dsimp [Quat.mul, Quat.smul] <;> ring

private theorem unitQuat_mul_one (q : UnitQuat) : UnitQuat.mul q UnitQuat.one = q := by
  apply unitQuat_ext
  exact quat_mul_one q.val

private theorem unitQuat_one_mul (q : UnitQuat) : UnitQuat.mul UnitQuat.one q = q := by
  apply unitQuat_ext
  exact quat_one_mul q.val

private theorem unitQuat_mul_assoc (p q r : UnitQuat) :
    UnitQuat.mul (UnitQuat.mul p q) r = UnitQuat.mul p (UnitQuat.mul q r) := by
  apply unitQuat_ext
  exact quat_mul_assoc p.val q.val r.val

private theorem unitQuat_mul_inv (q : UnitQuat) : UnitQuat.mul q (UnitQuat.inv q) = UnitQuat.one := by
  apply unitQuat_ext
  dsimp [UnitQuat.mul, UnitQuat.inv, UnitQuat.one]
  rw [quat_mul_conj_self, q.norm_eq_one, quat_smul_one]

private theorem unitQuat_inv_mul (q : UnitQuat) : UnitQuat.mul (UnitQuat.inv q) q = UnitQuat.one := by
  apply unitQuat_ext
  dsimp [UnitQuat.mul, UnitQuat.inv, UnitQuat.one]
  rw [quat_conj_mul_self, q.norm_eq_one, quat_smul_one]

private theorem unitQuat_inv_mul_eq (p q : UnitQuat) :
    UnitQuat.inv (UnitQuat.mul p q) = UnitQuat.mul (UnitQuat.inv q) (UnitQuat.inv p) := by
  apply unitQuat_ext
  exact quat_conj_mul p.val q.val

private theorem unitQuat_inv_one : UnitQuat.inv UnitQuat.one = UnitQuat.one := by
  apply unitQuat_ext
  exact quat_conj_one

private theorem unitQuat_inv_inv (q : UnitQuat) : UnitQuat.inv (UnitQuat.inv q) = q := by
  apply unitQuat_ext
  apply quat_ext <;> dsimp [UnitQuat.inv, Quat.conj] <;> ring

private theorem unitQuat_powNat_add (q : UnitQuat) (a b : Nat) :
    UnitQuat.mul (UnitQuat.powNat q a) (UnitQuat.powNat q b) = UnitQuat.powNat q (a + b) := by
  induction b with
  | zero =>
      simp [UnitQuat.powNat, unitQuat_mul_one]
  | succ b ih =>
      rw [Nat.add_succ]
      dsimp [UnitQuat.powNat]
      rw [← unitQuat_mul_assoc, ih]

private theorem unitQuat_powNat_comm (q : UnitQuat) (a b : Nat) :
    UnitQuat.mul (UnitQuat.powNat q a) (UnitQuat.powNat q b) =
      UnitQuat.mul (UnitQuat.powNat q b) (UnitQuat.powNat q a) := by
  rw [unitQuat_powNat_add, unitQuat_powNat_add, Nat.add_comm]

private theorem unitQuat_powNat_mul_inv_powNat (q : UnitQuat) (a b : Nat) :
    UnitQuat.mul (UnitQuat.powNat q a) (UnitQuat.inv (UnitQuat.powNat q b)) =
      q.zpow ((a : Int) - (b : Int)) := by
  by_cases h : b ≤ a
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((b + k : Nat) : Int) - (b : Int) = Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub]
    dsimp [UnitQuat.zpow]
    rw [Nat.add_comm b k, ← unitQuat_powNat_add, unitQuat_mul_assoc, unitQuat_mul_inv,
      unitQuat_mul_one]
  · have hlt : a < b := Nat.lt_of_not_ge h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hsub : (a : Int) - (b : Int) = Int.negSucc k := by omega
    rw [hsub]
    dsimp [UnitQuat.zpow]
    have hb : b = a + (k + 1) := by omega
    rw [hb, ← unitQuat_powNat_add, unitQuat_powNat_comm q a (k + 1), unitQuat_inv_mul_eq,
      ← unitQuat_mul_assoc, unitQuat_mul_inv, unitQuat_one_mul]

private theorem unitQuat_zpow_neg (q : UnitQuat) (n : Int) :
    UnitQuat.inv (q.zpow n) = q.zpow (-n) := by
  cases n with
  | ofNat k =>
      cases k with
      | zero =>
          exact unitQuat_inv_one
      | succ k =>
          rfl
  | negSucc k =>
      change UnitQuat.inv (UnitQuat.inv (UnitQuat.powNat q (k + 1))) = UnitQuat.powNat q (k + 1)
      exact unitQuat_inv_inv _

private theorem unitQuat_zpow_add (q : UnitQuat) (m n : Int) :
    UnitQuat.mul (q.zpow m) (q.zpow n) = q.zpow (m + n) := by
  cases m with
  | ofNat a =>
      cases n with
      | ofNat b =>
          exact unitQuat_powNat_add q a b
      | negSucc b =>
          have h := unitQuat_powNat_mul_inv_powNat q a (b + 1)
          have heq : (a : Int) - ((b + 1 : Nat) : Int) = Int.ofNat a + Int.negSucc b := by simp only [Int.ofNat_eq_natCast]; omega
          rw [heq] at h
          exact h
  | negSucc a =>
      cases n with
      | ofNat b =>
          have h1 : UnitQuat.mul (UnitQuat.inv (UnitQuat.powNat q (a + 1))) (UnitQuat.powNat q b) =
              UnitQuat.mul (UnitQuat.powNat q b) (UnitQuat.inv (UnitQuat.powNat q (a + 1))) := by
            have hc := unitQuat_powNat_comm q (a + 1) b
            have hstep : UnitQuat.mul (UnitQuat.powNat q (a + 1))
                (UnitQuat.mul (UnitQuat.inv (UnitQuat.powNat q (a + 1))) (UnitQuat.powNat q b)) =
              UnitQuat.mul (UnitQuat.powNat q (a + 1))
                (UnitQuat.mul (UnitQuat.powNat q b) (UnitQuat.inv (UnitQuat.powNat q (a + 1)))) := by
              rw [← unitQuat_mul_assoc, unitQuat_mul_inv, unitQuat_one_mul]
              rw [← unitQuat_mul_assoc, hc, unitQuat_mul_assoc, unitQuat_mul_inv, unitQuat_mul_one]
            have hcancel := congrArg (UnitQuat.mul (UnitQuat.inv (UnitQuat.powNat q (a + 1)))) hstep
            simpa only [← unitQuat_mul_assoc, unitQuat_inv_mul, unitQuat_one_mul] using hcancel
          have h2 := unitQuat_powNat_mul_inv_powNat q b (a + 1)
          have heq : (b : Int) - ((a + 1 : Nat) : Int) = Int.negSucc a + Int.ofNat b := by simp only [Int.ofNat_eq_natCast]; omega
          rw [heq] at h2
          exact h1.trans h2
      | negSucc b =>
          dsimp [UnitQuat.zpow]
          rw [← unitQuat_inv_mul_eq, unitQuat_powNat_add, Nat.add_comm (b + 1) (a + 1)]
          have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
          rw [heq]
          have hn : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
          rw [hn]

private theorem unitQuat_zpow_sub (q : UnitQuat) (m n : Int) :
    UnitQuat.mul (q.zpow m) (UnitQuat.inv (q.zpow n)) = q.zpow (m - n) := by
  rw [unitQuat_zpow_neg, unitQuat_zpow_add]
  congr 1

private theorem mat4_applyQuat_spinToMat (q1 q2 : UnitQuat) (x : Quat) :
    Mat4.applyQuat (spinToMat q1 q2) x = Quat.mul (Quat.mul q1.val x) q2.val.conj := by
  apply quat_ext <;>
    dsimp [Mat4.applyQuat, spinToMat, Quat.mul, Quat.basis, Quat.conj, Quat.coord] <;> ring

private theorem mat4_applyQuat_mul (A B : Mat4) (x : Quat) :
    Mat4.applyQuat (Mat4.mul A B) x = Mat4.applyQuat A (Mat4.applyQuat B x) := by
  apply quat_ext <;> dsimp [Mat4.applyQuat, Mat4.mul] <;> ring

private theorem mat4_applyQuat_id (x : Quat) : Mat4.applyQuat Mat4.id x = x := by
  apply quat_ext <;> dsimp [Mat4.applyQuat, Mat4.id] <;> ring

private theorem mat4_applyQuat_negId (x : Quat) :
    Mat4.applyQuat negIdMat x = Quat.smul (-1) x := by
  apply quat_ext <;> dsimp [Mat4.applyQuat, negIdMat, Quat.smul] <;> ring

private theorem mat4_eq_of_apply_basis {A B : Mat4}
    (h : ∀ j : Fin 4, Mat4.applyQuat A (Quat.basis j) = Mat4.applyQuat B (Quat.basis j)) :
    A = B := by
  have hcoord : ∀ (M : Mat4) (i j : Fin 4), (Mat4.applyQuat M (Quat.basis j)).coord i = M i j := by
    intro M
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (refine fin4_cases ?_ ?_ ?_ ?_ <;>
        dsimp [Mat4.applyQuat, Quat.basis, Quat.coord] <;> ring)
  apply mat4_ext
  intro i j
  rw [← hcoord A i j, ← hcoord B i j, h j]

private theorem spinToMat_one_one : spinToMat UnitQuat.one UnitQuat.one = Mat4.id := by
  apply mat4_eq_of_apply_basis
  intro j
  rw [mat4_applyQuat_spinToMat, mat4_applyQuat_id]
  dsimp [UnitQuat.one]
  rw [quat_one_mul, quat_conj_one, quat_mul_one]

private theorem spinToMat_negOne_negOne : spinToMat UnitQuat.negOne UnitQuat.negOne = Mat4.id := by
  apply mat4_eq_of_apply_basis
  intro j
  rw [mat4_applyQuat_spinToMat, mat4_applyQuat_id]
  apply quat_ext <;> dsimp [UnitQuat.negOne, Quat.mul, Quat.conj] <;> ring

private theorem spinToMat_mul (q1 q2 p1 p2 : UnitQuat) :
    spinToMat (UnitQuat.mul q1 p1) (UnitQuat.mul q2 p2) =
      Mat4.mul (spinToMat q1 q2) (spinToMat p1 p2) := by
  apply mat4_eq_of_apply_basis
  intro j
  rw [mat4_applyQuat_spinToMat, mat4_applyQuat_mul,
    mat4_applyQuat_spinToMat, mat4_applyQuat_spinToMat]
  dsimp [UnitQuat.mul]
  rw [quat_conj_mul, quat_mul_assoc, quat_mul_assoc, quat_mul_assoc, quat_mul_assoc, quat_mul_assoc]

private theorem mat4_transpose_mul (A B : Mat4) :
    Mat4.transpose (Mat4.mul A B) = Mat4.mul (Mat4.transpose B) (Mat4.transpose A) := by
  apply mat4_ext
  intro i j
  dsimp [Mat4.transpose, Mat4.mul]
  ring

private theorem transpose_spinToMat_left (q : UnitQuat) :
    Mat4.transpose (spinToMat q UnitQuat.one) = spinToMat (UnitQuat.inv q) UnitQuat.one := by
  apply mat4_ext
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (refine fin4_cases ?_ ?_ ?_ ?_ <;>
      dsimp [Mat4.transpose, spinToMat, UnitQuat.one, UnitQuat.inv,
        Quat.one, Quat.mul, Quat.conj, Quat.basis, Quat.coord] <;> ring)

private theorem transpose_spinToMat_right (q : UnitQuat) :
    Mat4.transpose (spinToMat UnitQuat.one q) = spinToMat UnitQuat.one (UnitQuat.inv q) := by
  apply mat4_ext
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (refine fin4_cases ?_ ?_ ?_ ?_ <;>
      dsimp [Mat4.transpose, spinToMat, UnitQuat.one, UnitQuat.inv,
        Quat.one, Quat.mul, Quat.conj, Quat.basis, Quat.coord] <;> ring)

private theorem transpose_spinToMat (q1 q2 : UnitQuat) :
    Mat4.transpose (spinToMat q1 q2) = spinToMat (UnitQuat.inv q1) (UnitQuat.inv q2) := by
  have hsplit : spinToMat q1 q2 =
      Mat4.mul (spinToMat q1 UnitQuat.one) (spinToMat UnitQuat.one q2) := by
    rw [← spinToMat_mul, unitQuat_mul_one, unitQuat_one_mul]
  rw [hsplit, mat4_transpose_mul, transpose_spinToMat_left, transpose_spinToMat_right,
    ← spinToMat_mul, unitQuat_one_mul, unitQuat_mul_one]

private theorem spinToMat_orth (q1 q2 : UnitQuat) :
    Mat4.mul (Mat4.transpose (spinToMat q1 q2)) (spinToMat q1 q2) = Mat4.id := by
  rw [transpose_spinToMat, ← spinToMat_mul, unitQuat_inv_mul, unitQuat_inv_mul, spinToMat_one_one]

private def det4Cols (v0 v1 v2 v3 : Fin 4 → Rat) : Rat :=
  v0 0 * det3 (v1 1) (v2 1) (v3 1) (v1 2) (v2 2) (v3 2) (v1 3) (v2 3) (v3 3) -
  v1 0 * det3 (v0 1) (v2 1) (v3 1) (v0 2) (v2 2) (v3 2) (v0 3) (v2 3) (v3 3) +
  v2 0 * det3 (v0 1) (v1 1) (v3 1) (v0 2) (v1 2) (v3 2) (v0 3) (v1 3) (v3 3) -
  v3 0 * det3 (v0 1) (v1 1) (v2 1) (v0 2) (v1 2) (v2 2) (v0 3) (v1 3) (v2 3)

private theorem det_eq_det4Cols (A : Mat4) :
    Mat4.det A = det4Cols (fun i => A i 0) (fun i => A i 1) (fun i => A i 2) (fun i => A i 3) := by
  rfl

private theorem det4Cols_lin0 (r0 r1 r2 r3 : Rat) (u0 u1 u2 u3 v1 v2 v3 : Fin 4 → Rat) :
    det4Cols (fun i => r0 * u0 i + r1 * u1 i + r2 * u2 i + r3 * u3 i) v1 v2 v3 =
      r0 * det4Cols u0 v1 v2 v3 + r1 * det4Cols u1 v1 v2 v3 +
      r2 * det4Cols u2 v1 v2 v3 + r3 * det4Cols u3 v1 v2 v3 := by
  dsimp [det4Cols, det3]
  ring

private theorem det4Cols_lin1 (r0 r1 r2 r3 : Rat) (v0 u0 u1 u2 u3 v2 v3 : Fin 4 → Rat) :
    det4Cols v0 (fun i => r0 * u0 i + r1 * u1 i + r2 * u2 i + r3 * u3 i) v2 v3 =
      r0 * det4Cols v0 u0 v2 v3 + r1 * det4Cols v0 u1 v2 v3 +
      r2 * det4Cols v0 u2 v2 v3 + r3 * det4Cols v0 u3 v2 v3 := by
  dsimp [det4Cols, det3]
  ring

private theorem det4Cols_lin2 (r0 r1 r2 r3 : Rat) (v0 v1 u0 u1 u2 u3 v3 : Fin 4 → Rat) :
    det4Cols v0 v1 (fun i => r0 * u0 i + r1 * u1 i + r2 * u2 i + r3 * u3 i) v3 =
      r0 * det4Cols v0 v1 u0 v3 + r1 * det4Cols v0 v1 u1 v3 +
      r2 * det4Cols v0 v1 u2 v3 + r3 * det4Cols v0 v1 u3 v3 := by
  dsimp [det4Cols, det3]
  ring

private theorem det4Cols_lin3 (r0 r1 r2 r3 : Rat) (v0 v1 v2 u0 u1 u2 u3 : Fin 4 → Rat) :
    det4Cols v0 v1 v2 (fun i => r0 * u0 i + r1 * u1 i + r2 * u2 i + r3 * u3 i) =
      r0 * det4Cols v0 v1 v2 u0 + r1 * det4Cols v0 v1 v2 u1 +
      r2 * det4Cols v0 v1 v2 u2 + r3 * det4Cols v0 v1 v2 u3 := by
  dsimp [det4Cols, det3]
  ring

private theorem det4Cols_swap01 (v0 v1 v2 v3 : Fin 4 → Rat) :
    det4Cols v1 v0 v2 v3 = -det4Cols v0 v1 v2 v3 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_swap12 (v0 v1 v2 v3 : Fin 4 → Rat) :
    det4Cols v0 v2 v1 v3 = -det4Cols v0 v1 v2 v3 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_swap23 (v0 v1 v2 v3 : Fin 4 → Rat) :
    det4Cols v0 v1 v3 v2 = -det4Cols v0 v1 v2 v3 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_zero_of_eq01 (v0 v2 v3 : Fin 4 → Rat) :
    det4Cols v0 v0 v2 v3 = 0 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_zero_of_eq02 (v0 v1 v3 : Fin 4 → Rat) :
    det4Cols v0 v1 v0 v3 = 0 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_zero_of_eq03 (v0 v1 v2 : Fin 4 → Rat) :
    det4Cols v0 v1 v2 v0 = 0 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_zero_of_eq12 (v0 v1 v3 : Fin 4 → Rat) :
    det4Cols v0 v1 v1 v3 = 0 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_zero_of_eq13 (v0 v1 v2 : Fin 4 → Rat) :
    det4Cols v0 v1 v2 v1 = 0 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_zero_of_eq23 (v0 v1 v2 : Fin 4 → Rat) :
    det4Cols v0 v1 v2 v2 = 0 := by
  dsimp [det4Cols, det3]; ring

private theorem det4Cols_expand3 (u0 u1 u2 u3 : Fin 4 → Rat) (b0 b1 b2 b3 : Rat) :
    det4Cols u0 u1 u2 (fun i => b0 * u0 i + b1 * u1 i + b2 * u2 i + b3 * u3 i) =
      b3 * det4Cols u0 u1 u2 u3 := by
  rw [det4Cols_lin3, det4Cols_zero_of_eq03, det4Cols_zero_of_eq13, det4Cols_zero_of_eq23]
  ring

private theorem det4Cols_expand23 (u0 u1 u2 u3 : Fin 4 → Rat)
    (c0 c1 c2 c3 d0 d1 d2 d3 : Rat) :
    det4Cols u0 u1
      (fun i => c0 * u0 i + c1 * u1 i + c2 * u2 i + c3 * u3 i)
      (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
      (c2 * d3 - c3 * d2) * det4Cols u0 u1 u2 u3 := by
  rw [det4Cols_lin2, det4Cols_zero_of_eq02, det4Cols_zero_of_eq12]
  have h1 : det4Cols u0 u1 u2 (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
      d3 * det4Cols u0 u1 u2 u3 := det4Cols_expand3 u0 u1 u2 u3 d0 d1 d2 d3
  have h2 : det4Cols u0 u1 u3 (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
      -d2 * det4Cols u0 u1 u2 u3 := by
    rw [det4Cols_lin3, det4Cols_zero_of_eq03, det4Cols_zero_of_eq13, det4Cols_zero_of_eq23,
      det4Cols_swap23]
    ring
  rw [h1, h2]
  ring

private theorem det4Cols_expand123 (u0 u1 u2 u3 : Fin 4 → Rat)
    (b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Rat) :
    det4Cols u0
      (fun i => b0 * u0 i + b1 * u1 i + b2 * u2 i + b3 * u3 i)
      (fun i => c0 * u0 i + c1 * u1 i + c2 * u2 i + c3 * u3 i)
      (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
      det3 b1 c1 d1 b2 c2 d2 b3 c3 d3 * det4Cols u0 u1 u2 u3 := by
  rw [det4Cols_lin1, det4Cols_zero_of_eq01]
  have h1 := det4Cols_expand23 u0 u1 u2 u3 c0 c1 c2 c3 d0 d1 d2 d3
  have h2 : det4Cols u0 u2
      (fun i => c0 * u0 i + c1 * u1 i + c2 * u2 i + c3 * u3 i)
      (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
      -(c1 * d3 - c3 * d1) * det4Cols u0 u1 u2 u3 := by
    have hr := det4Cols_expand23 u0 u2 u1 u3 c0 c2 c1 c3 d0 d2 d1 d3
    have hfun : (fun i => c0 * u0 i + c1 * u1 i + c2 * u2 i + c3 * u3 i) =
        (fun i => c0 * u0 i + c2 * u2 i + c1 * u1 i + c3 * u3 i) := by funext i; ring
    have hfun2 : (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
        (fun i => d0 * u0 i + d2 * u2 i + d1 * u1 i + d3 * u3 i) := by funext i; ring
    rw [hfun, hfun2, hr, det4Cols_swap12]
    ring
  have h3 : det4Cols u0 u3
      (fun i => c0 * u0 i + c1 * u1 i + c2 * u2 i + c3 * u3 i)
      (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
      (c1 * d2 - c2 * d1) * det4Cols u0 u1 u2 u3 := by
    have hr := det4Cols_expand23 u0 u3 u1 u2 c0 c3 c1 c2 d0 d3 d1 d2
    have hfun : (fun i => c0 * u0 i + c1 * u1 i + c2 * u2 i + c3 * u3 i) =
        (fun i => c0 * u0 i + c3 * u3 i + c1 * u1 i + c2 * u2 i) := by funext i; ring
    have hfun2 : (fun i => d0 * u0 i + d1 * u1 i + d2 * u2 i + d3 * u3 i) =
        (fun i => d0 * u0 i + d3 * u3 i + d1 * u1 i + d2 * u2 i) := by funext i; ring
    rw [hfun, hfun2, hr, det4Cols_swap12, det4Cols_swap23]
    ring
  rw [h1, h2, h3]
  dsimp [det3]
  ring

private theorem mat4_det_mul (A B : Mat4) :
    Mat4.det (Mat4.mul A B) = Mat4.det A * Mat4.det B := by
  let u0 : Fin 4 → Rat := fun i => A i 0
  let u1 : Fin 4 → Rat := fun i => A i 1
  let u2 : Fin 4 → Rat := fun i => A i 2
  let u3 : Fin 4 → Rat := fun i => A i 3
  have hcol : ∀ j : Fin 4, (fun i => Mat4.mul A B i j) =
      (fun i => B 0 j * u0 i + B 1 j * u1 i + B 2 j * u2 i + B 3 j * u3 i) := by
    intro j
    funext i
    dsimp [Mat4.mul, u0, u1, u2, u3]
    ring
  rw [det_eq_det4Cols (Mat4.mul A B), hcol 0, hcol 1, hcol 2, hcol 3, det4Cols_lin0]
  have t0 := det4Cols_expand123 u0 u1 u2 u3
    (B 0 1) (B 1 1) (B 2 1) (B 3 1)
    (B 0 2) (B 1 2) (B 2 2) (B 3 2)
    (B 0 3) (B 1 3) (B 2 3) (B 3 3)
  have t1 : det4Cols u1
      (fun i => B 0 1 * u0 i + B 1 1 * u1 i + B 2 1 * u2 i + B 3 1 * u3 i)
      (fun i => B 0 2 * u0 i + B 1 2 * u1 i + B 2 2 * u2 i + B 3 2 * u3 i)
      (fun i => B 0 3 * u0 i + B 1 3 * u1 i + B 2 3 * u2 i + B 3 3 * u3 i) =
      -det3 (B 0 1) (B 0 2) (B 0 3) (B 2 1) (B 2 2) (B 2 3) (B 3 1) (B 3 2) (B 3 3) *
        det4Cols u0 u1 u2 u3 := by
    have hr := det4Cols_expand123 u1 u0 u2 u3
      (B 1 1) (B 0 1) (B 2 1) (B 3 1)
      (B 1 2) (B 0 2) (B 2 2) (B 3 2)
      (B 1 3) (B 0 3) (B 2 3) (B 3 3)
    have f1 : ∀ j : Fin 4,
        (fun i => B 0 j * u0 i + B 1 j * u1 i + B 2 j * u2 i + B 3 j * u3 i) =
        (fun i => B 1 j * u1 i + B 0 j * u0 i + B 2 j * u2 i + B 3 j * u3 i) := by
      intro j; funext i; ring
    rw [f1 1, f1 2, f1 3, hr, det4Cols_swap01]
    ring
  have t2 : det4Cols u2
      (fun i => B 0 1 * u0 i + B 1 1 * u1 i + B 2 1 * u2 i + B 3 1 * u3 i)
      (fun i => B 0 2 * u0 i + B 1 2 * u1 i + B 2 2 * u2 i + B 3 2 * u3 i)
      (fun i => B 0 3 * u0 i + B 1 3 * u1 i + B 2 3 * u2 i + B 3 3 * u3 i) =
      det3 (B 0 1) (B 0 2) (B 0 3) (B 1 1) (B 1 2) (B 1 3) (B 3 1) (B 3 2) (B 3 3) *
        det4Cols u0 u1 u2 u3 := by
    have hr := det4Cols_expand123 u2 u0 u1 u3
      (B 2 1) (B 0 1) (B 1 1) (B 3 1)
      (B 2 2) (B 0 2) (B 1 2) (B 3 2)
      (B 2 3) (B 0 3) (B 1 3) (B 3 3)
    have f2 : ∀ j : Fin 4,
        (fun i => B 0 j * u0 i + B 1 j * u1 i + B 2 j * u2 i + B 3 j * u3 i) =
        (fun i => B 2 j * u2 i + B 0 j * u0 i + B 1 j * u1 i + B 3 j * u3 i) := by
      intro j; funext i; ring
    rw [f2 1, f2 2, f2 3, hr, det4Cols_swap01, det4Cols_swap12]
    ring
  have t3 : det4Cols u3
      (fun i => B 0 1 * u0 i + B 1 1 * u1 i + B 2 1 * u2 i + B 3 1 * u3 i)
      (fun i => B 0 2 * u0 i + B 1 2 * u1 i + B 2 2 * u2 i + B 3 2 * u3 i)
      (fun i => B 0 3 * u0 i + B 1 3 * u1 i + B 2 3 * u2 i + B 3 3 * u3 i) =
      -det3 (B 0 1) (B 0 2) (B 0 3) (B 1 1) (B 1 2) (B 1 3) (B 2 1) (B 2 2) (B 2 3) *
        det4Cols u0 u1 u2 u3 := by
    have hr := det4Cols_expand123 u3 u0 u1 u2
      (B 3 1) (B 0 1) (B 1 1) (B 2 1)
      (B 3 2) (B 0 2) (B 1 2) (B 2 2)
      (B 3 3) (B 0 3) (B 1 3) (B 2 3)
    have f3 : ∀ j : Fin 4,
        (fun i => B 0 j * u0 i + B 1 j * u1 i + B 2 j * u2 i + B 3 j * u3 i) =
        (fun i => B 3 j * u3 i + B 0 j * u0 i + B 1 j * u1 i + B 2 j * u2 i) := by
      intro j; funext i; ring
    rw [f3 1, f3 2, f3 3, hr, det4Cols_swap01, det4Cols_swap12, det4Cols_swap23]
    ring
  rw [t0, t1, t2, t3, det_eq_det4Cols A]
  change _ = det4Cols u0 u1 u2 u3 * Mat4.det B
  dsimp [Mat4.det, det3]
  ring

private theorem det_spinToMat_left (q : UnitQuat) :
    Mat4.det (spinToMat q UnitQuat.one) = 1 := by
  have hq := q.norm_eq_one
  dsimp [Quat.normSq] at hq
  have hdet : Mat4.det (spinToMat q UnitQuat.one) =
      (q.val.a * q.val.a + q.val.b * q.val.b + q.val.c * q.val.c + q.val.d * q.val.d) *
      (q.val.a * q.val.a + q.val.b * q.val.b + q.val.c * q.val.c + q.val.d * q.val.d) := by
    dsimp [Mat4.det, det3, spinToMat, UnitQuat.one, Quat.one, Quat.mul, Quat.conj, Quat.basis,
      Quat.coord]
    ring
  rw [hdet, hq]
  ring

private theorem det_spinToMat_right (q : UnitQuat) :
    Mat4.det (spinToMat UnitQuat.one q) = 1 := by
  have hq := q.norm_eq_one
  dsimp [Quat.normSq] at hq
  have hdet : Mat4.det (spinToMat UnitQuat.one q) =
      (q.val.a * q.val.a + q.val.b * q.val.b + q.val.c * q.val.c + q.val.d * q.val.d) *
      (q.val.a * q.val.a + q.val.b * q.val.b + q.val.c * q.val.c + q.val.d * q.val.d) := by
    dsimp [Mat4.det, det3, spinToMat, UnitQuat.one, Quat.one, Quat.mul, Quat.conj, Quat.basis,
      Quat.coord]
    ring
  rw [hdet, hq]
  ring

private theorem spinToMat_isSO4 (q1 q2 : UnitQuat) : IsSO4 (spinToMat q1 q2) := by
  refine ⟨spinToMat_orth q1 q2, ?_⟩
  have hsplit : spinToMat q1 q2 =
      Mat4.mul (spinToMat q1 UnitQuat.one) (spinToMat UnitQuat.one q2) := by
    rw [← spinToMat_mul, unitQuat_mul_one, unitQuat_one_mul]
  rw [hsplit, mat4_det_mul, det_spinToMat_left, det_spinToMat_right]
  ring

private theorem spinToMat_ker (q1 q2 : UnitQuat) :
    spinToMat q1 q2 = Mat4.id ↔
      (q1 = UnitQuat.one ∧ q2 = UnitQuat.one) ∨
      (q1 = UnitQuat.negOne ∧ q2 = UnitQuat.negOne) := by
  constructor
  · intro h
    have h0 : Quat.mul q1.val q2.val.conj = Quat.one := by
      have h1 := congrArg (fun M => Mat4.applyQuat M Quat.one) h
      rw [mat4_applyQuat_spinToMat, mat4_applyQuat_id, quat_mul_one] at h1
      exact h1
    have hqeq : q1 = q2 := by
      apply unitQuat_ext
      have h2 := congrArg (fun z => Quat.mul z q2.val) h0
      rw [quat_mul_assoc, quat_conj_mul_self, q2.norm_eq_one, quat_smul_one,
        quat_mul_one, quat_one_mul] at h2
      exact h2
    subst hqeq
    have hi : Quat.mul q1.val (Quat.basis 1) = Quat.mul (Quat.basis 1) q1.val := by
      have h1 := congrArg (fun M => Mat4.applyQuat M (Quat.basis 1)) h
      rw [mat4_applyQuat_spinToMat, mat4_applyQuat_id] at h1
      have h2 := congrArg (fun z => Quat.mul z q1.val) h1
      rw [quat_mul_assoc, quat_conj_mul_self, q1.norm_eq_one, quat_smul_one, quat_mul_one] at h2
      exact h2
    have hj : Quat.mul q1.val (Quat.basis 2) = Quat.mul (Quat.basis 2) q1.val := by
      have h1 := congrArg (fun M => Mat4.applyQuat M (Quat.basis 2)) h
      rw [mat4_applyQuat_spinToMat, mat4_applyQuat_id] at h1
      have h2 := congrArg (fun z => Quat.mul z q1.val) h1
      rw [quat_mul_assoc, quat_conj_mul_self, q1.norm_eq_one, quat_smul_one, quat_mul_one] at h2
      exact h2
    have hic := congrArg Quat.c hi
    have hid := congrArg Quat.d hi
    have hjd := congrArg Quat.d hj
    dsimp [Quat.mul, Quat.basis] at hic hid hjd
    have h2ne : (2 : Rat) ≠ 0 := by norm_num
    have hd0 : q1.val.d = 0 := by
      have hstep : q1.val.d = -q1.val.d := by
        calc q1.val.d = q1.val.a * 0 - q1.val.b * 0 + q1.val.c * 0 + q1.val.d * 1 := by ring
          _ = 0 * q1.val.c - 1 * q1.val.d + 0 * q1.val.a + 0 * q1.val.b := hic
          _ = -q1.val.d := by ring
      have h2d : (2 : Rat) * q1.val.d = 0 := by
        calc (2 : Rat) * q1.val.d = q1.val.d + q1.val.d := by ring
          _ = -q1.val.d + q1.val.d := by rw [← hstep]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2d).resolve_left h2ne
    have hc0 : q1.val.c = 0 := by
      have hstep : -q1.val.c = q1.val.c := by
        calc -q1.val.c = q1.val.a * 0 + q1.val.b * 0 - q1.val.c * 1 + q1.val.d * 0 := by ring
          _ = 0 * q1.val.d + 1 * q1.val.c - 0 * q1.val.b + 0 * q1.val.a := hid
          _ = q1.val.c := by ring
      have h2c : (2 : Rat) * q1.val.c = 0 := by
        calc (2 : Rat) * q1.val.c = q1.val.c + q1.val.c := by ring
          _ = -q1.val.c + q1.val.c := by rw [hstep]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2c).resolve_left h2ne
    have hb0 : q1.val.b = 0 := by
      have hstep : q1.val.b = -q1.val.b := by
        calc q1.val.b = q1.val.a * 0 + q1.val.b * 1 - q1.val.c * 0 + q1.val.d * 0 := by ring
          _ = 0 * q1.val.d + 0 * q1.val.c - 1 * q1.val.b + 0 * q1.val.a := hjd
          _ = -q1.val.b := by ring
      have h2b : (2 : Rat) * q1.val.b = 0 := by
        calc (2 : Rat) * q1.val.b = q1.val.b + q1.val.b := by ring
          _ = -q1.val.b + q1.val.b := by rw [← hstep]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2b).resolve_left h2ne
    have ha2 : (q1.val.a - 1) * (q1.val.a + 1) = 0 := by
      have hn := q1.norm_eq_one
      dsimp [Quat.normSq] at hn
      rw [hb0, hc0, hd0] at hn
      calc (q1.val.a - 1) * (q1.val.a + 1)
          = q1.val.a * q1.val.a - 1 := by ring
        _ = (q1.val.a * q1.val.a + 0 * 0 + 0 * 0 + 0 * 0) - 1 := by ring
        _ = 1 - 1 := by rw [hn]
        _ = 0 := by ring
    rcases mul_eq_zero.mp ha2 with ha1 | ha_neg1
    · left
      have ha : q1.val.a = 1 := by
        calc q1.val.a = (q1.val.a - 1) + 1 := by ring
          _ = 0 + 1 := by rw [ha1]
          _ = 1 := by ring
      have hq1 : q1 = UnitQuat.one := unitQuat_ext (quat_ext ha hb0 hc0 hd0)
      exact ⟨hq1, hq1⟩
    · right
      have ha : q1.val.a = -1 := by
        calc q1.val.a = (q1.val.a + 1) - 1 := by ring
          _ = 0 - 1 := by rw [ha_neg1]
          _ = -1 := by ring
      have hq1 : q1 = UnitQuat.negOne := unitQuat_ext (quat_ext ha hb0 hc0 hd0)
      exact ⟨hq1, hq1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact spinToMat_one_one
    · exact spinToMat_negOne_negOne

private theorem clutchingMat_apply_one (m n : Int) (q : UnitQuat) :
    Mat4.applyQuat (clutchingMat m n q) Quat.one = (q.zpow (m - n)).val := by
  dsimp [clutchingMat]
  rw [mat4_applyQuat_spinToMat, quat_mul_one]
  exact congrArg UnitQuat.val (unitQuat_zpow_sub q m n)

private theorem quat_mul_stereoInv {u : Quat} (hu : u.normSq ≠ 0) :
    Quat.mul u (stereoInv u) = Quat.one := by
  dsimp [stereoInv]
  rw [quat_mul_smul_right, quat_mul_conj_self, quat_smul_smul]
  have h1 : (1 / u.normSq) * u.normSq = 1 := by
    rw [one_div, inv_mul_cancel₀ hu]
  rw [h1, quat_smul_one]

private theorem stereoInv_expansion (q : UnitQuat) (v : Quat) (t : Rat)
    (hu : (Quat.add q.val (Quat.smul t v)).normSq ≠ 0) :
    Quat.sub (stereoInv (Quat.add q.val (Quat.smul t v))) q.val.conj =
      Quat.add
        (Quat.smul t (Mat4.applyQuat (Mat4.mul negIdMat (clutchingMat (-1) 1 q)) v))
        (Quat.smul (t * t)
          (Quat.mul (Quat.mul (Quat.mul (Quat.mul q.val.conj v) q.val.conj) v)
            (stereoInv (Quat.add q.val (Quat.smul t v))))) := by
  let u : Quat := Quat.add q.val (Quat.smul t v)
  let g : Quat := stereoInv u
  have hug : Quat.mul u g = Quat.one := quat_mul_stereoInv hu
  have hmul : Quat.mul q.val.conj (Quat.mul u g) = q.val.conj := by
    rw [hug, quat_mul_one]
  have hqcu : Quat.mul q.val.conj u = Quat.add Quat.one (Quat.smul t (Quat.mul q.val.conj v)) := by
    dsimp [u]
    rw [quat_mul_add_right, quat_conj_mul_self, q.norm_eq_one, quat_smul_one, quat_mul_smul_right]
  have hrel : Quat.add g (Quat.smul t (Quat.mul (Quat.mul q.val.conj v) g)) = q.val.conj := by
    rw [← quat_mul_assoc, hqcu, quat_mul_add_left, quat_one_mul, quat_mul_smul_left] at hmul
    exact hmul
  have hfirst : Quat.sub g q.val.conj =
      Quat.smul (-t) (Quat.mul (Quat.mul q.val.conj v) g) := by
    have ha := congrArg Quat.a hrel
    have hb := congrArg Quat.b hrel
    have hc := congrArg Quat.c hrel
    have hd := congrArg Quat.d hrel
    dsimp [Quat.add, Quat.smul] at ha hb hc hd
    apply quat_ext <;> dsimp [Quat.sub, Quat.smul]
    · rw [← ha]; ring
    · rw [← hb]; ring
    · rw [← hc]; ring
    · rw [← hd]; ring
  have hclutch : Mat4.applyQuat (Mat4.mul negIdMat (clutchingMat (-1) 1 q)) v =
      Quat.smul (-1) (Quat.mul (Quat.mul q.val.conj v) q.val.conj) := by
    rw [mat4_applyQuat_mul, mat4_applyQuat_negId]
    dsimp [clutchingMat]
    rw [mat4_applyQuat_spinToMat]
    have hzm1 : q.zpow (-1) = UnitQuat.inv q := by
      change UnitQuat.inv (UnitQuat.mul UnitQuat.one q) = UnitQuat.inv q
      rw [unitQuat_one_mul]
    have hz1 : q.zpow 1 = q := by
      change UnitQuat.mul UnitQuat.one q = q
      exact unitQuat_one_mul q
    rw [hzm1, hz1]
    rfl
  rw [hclutch]
  have hgsub : g = Quat.add q.val.conj (Quat.sub g q.val.conj) := by
    apply quat_ext <;> dsimp [Quat.add, Quat.sub] <;> ring
  have hstep : Quat.sub g q.val.conj =
      Quat.smul (-t) (Quat.mul (Quat.mul q.val.conj v)
        (Quat.add q.val.conj (Quat.smul (-t) (Quat.mul (Quat.mul q.val.conj v) g)))) := by
    conv_lhs => rw [hfirst]
    conv_lhs => rw [hgsub]
    rw [hfirst]
  change Quat.sub g q.val.conj =
    Quat.add
      (Quat.smul t (Quat.smul (-1) (Quat.mul (Quat.mul q.val.conj v) q.val.conj)))
      (Quat.smul (t * t)
        (Quat.mul (Quat.mul (Quat.mul (Quat.mul q.val.conj v) q.val.conj) v) g))
  rw [hstep, quat_mul_add_right, quat_mul_smul_right]
  have hsmul_add : ∀ (r : Rat) (x y : Quat),
      Quat.smul r (Quat.add x y) = Quat.add (Quat.smul r x) (Quat.smul r y) := by
    intro r x y; apply quat_ext <;> dsimp [Quat.smul, Quat.add] <;> ring
  rw [hsmul_add, quat_smul_smul, quat_smul_smul]
  have ht1 : t * -1 = -t := by ring
  have ht2 : -t * -t = t * t := by ring
  rw [ht1, ht2, ← quat_mul_assoc (Quat.mul q.val.conj v),
    ← quat_mul_assoc (Quat.mul q.val.conj v)]

private theorem negId_diff_inv (q : UnitQuat) :
    Mat4.mul (Mat4.mul negIdMat (clutchingMat (-1) 1 q))
      (Mat4.mul negIdMat (clutchingMat 1 (-1) q)) = Mat4.id := by
  apply mat4_eq_of_apply_basis
  intro j
  rw [mat4_applyQuat_mul, mat4_applyQuat_mul, mat4_applyQuat_mul,
    mat4_applyQuat_negId, mat4_applyQuat_id]
  dsimp [clutchingMat]
  rw [mat4_applyQuat_spinToMat, mat4_applyQuat_negId, mat4_applyQuat_spinToMat]
  have hzm1 : q.zpow (-1) = UnitQuat.inv q := by
    change UnitQuat.inv (UnitQuat.mul UnitQuat.one q) = UnitQuat.inv q
    rw [unitQuat_one_mul]
  have hz1 : q.zpow 1 = q := by
    change UnitQuat.mul UnitQuat.one q = q
    exact unitQuat_one_mul q
  rw [hzm1, hz1]
  have hinv_conj : (UnitQuat.inv q).val.conj = q.val := by
    apply quat_ext <;> dsimp [UnitQuat.inv, Quat.conj] <;> ring
  rw [hinv_conj]
  dsimp [UnitQuat.inv]
  rw [quat_mul_smul_right, quat_mul_smul_left, quat_smul_smul]
  have hm1 : (-1 : Rat) * -1 = 1 := by ring
  rw [hm1, quat_smul_one, ← quat_mul_assoc q.val.conj, ← quat_mul_assoc q.val.conj, quat_conj_mul_self, q.norm_eq_one,
    quat_smul_one, quat_one_mul, quat_mul_assoc, quat_mul_conj_self, q.norm_eq_one,
    quat_smul_one, quat_mul_one]

private theorem char_hom_inj_img :
    (∀ c1 c2 : Pi3SO4,
      eulerClass (pi3Add c1 c2) = eulerClass c1 + eulerClass c2 ∧
      pontryagin1 (pi3Add c1 c2) = pontryagin1 c1 + pontryagin1 c2) ∧
    (∀ c1 c2 : Pi3SO4,
      (eulerClass c1, pontryagin1 c1) = (eulerClass c2, pontryagin1 c2) ↔ c1 = c2) ∧
    (∀ e p : Int,
      (∃ c : Pi3SO4, eulerClass c = e ∧ pontryagin1 c = p) ↔
        (∃ k : Int, p = 2 * k ∧ ∃ r : Int, e + k = 2 * r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c1 c2
    dsimp [eulerClass, pontryagin1, pi3Add]
    constructor <;> omega
  · intro c1 c2
    constructor
    · intro h
      have h1 : eulerClass c1 = eulerClass c2 := congrArg Prod.fst h
      have h2 : pontryagin1 c1 = pontryagin1 c2 := congrArg Prod.snd h
      dsimp [eulerClass, pontryagin1] at h1 h2
      cases c1; cases c2
      simp only [Prod.mk.injEq]
      constructor <;> omega
    · intro h
      rw [h]
  · intro e p
    constructor
    · rintro ⟨⟨m, n⟩, he, hp⟩
      dsimp [eulerClass, pontryagin1] at he hp
      refine ⟨m + n, by omega, m, by omega⟩
    · rintro ⟨k, hp, r, hr⟩
      refine ⟨(r, k - r), ?_, ?_⟩ <;> dsimp [eulerClass, pontryagin1] <;> omega

private theorem exotic_sphere_unique (M : SmoothHomotopyFourSphere) :
    M.tangentClutching = ts4Clutching ∧
    pi3Sub M.tangentClutching standardFourSphere.tangentClutching = (0, 0) ∧
    pullbackBundleClass M.tangentClutching =
      pullbackBundleClass standardFourSphere.tangentClutching := by
  have hb0 : M.betti 0 = 1 := by rw [M.homology_eq_S4]; rfl
  have hb1 : M.betti 1 = 0 := by rw [M.homology_eq_S4]; rfl
  have hb2 : M.betti 2 = 0 := by rw [M.homology_eq_S4]; rfl
  have hb3 : M.betti 3 = 0 := by rw [M.homology_eq_S4]; rfl
  have hb4 : M.betti 4 = 1 := by rw [M.homology_eq_S4]; rfl
  have hsig : M.signature = 0 := M.signature_eq_zero_of_b2_zero hb2
  have he : eulerClass M.tangentClutching = 2 := by
    have h := M.euler_eq_chi
    rw [hb0, hb1, hb2, hb3, hb4] at h
    omega
  have hp : pontryagin1 M.tangentClutching = 0 := by
    have h := M.pontryagin_eq_three_sigma
    rw [hsig] at h
    omega
  have hcl : M.tangentClutching = ts4Clutching := by
    have hinj := (char_hom_inj_img.2.1 M.tangentClutching ts4Clutching).mp
    apply hinj
    dsimp [ts4Clutching, eulerClass, pontryagin1] at he hp ⊢
    exact Prod.ext (by omega) (by omega)
  refine ⟨hcl, ?_, ?_⟩
  · rw [hcl]
    rfl
  · rw [hcl]
    rfl

end OMA.P_mo_351169

theorem OMA.solution : type_of% @OMA.S_mo_351169.main := by
  open OMA.S_mo_351169 OMA.P_mo_351169 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨spinToMat_isSO4, spinToMat_one_one, spinToMat_mul, spinToMat_ker⟩
  · exact ⟨clutchingMat_apply_one, stereoInv_expansion, negId_diff_inv⟩
  · exact char_hom_inj_img
  · refine ⟨rfl, rfl, rfl, by decide, rfl, ?_⟩
    rw [clutchingMat_apply_one]
    intro h
    have ha : (qStd.zpow (ts4Clutching.1 - ts4Clutching.2)).val.a = Quat.one.a :=
      congrArg Quat.a h
    have hval : (qStd.zpow (ts4Clutching.1 - ts4Clutching.2)).val.a = -(7 / 25 : Rat) := by
      dsimp [ts4Clutching, qStd, UnitQuat.zpow, UnitQuat.powNat, UnitQuat.mul,
        UnitQuat.one, Quat.mul, Quat.one]
      ring
    have h10 : (1 : Rat) = 0 := by
      calc (1 : Rat) = (1 / 32) * (25 * (Quat.one.a - -(7 / 25))) := by
            dsimp [Quat.one]; ring
        _ = (1 / 32) * (25 * (Quat.one.a - Quat.one.a)) := by rw [← hval, ha]
        _ = 0 := by ring
    exact one_ne_zero h10
  · refine ⟨exotic_sphere_unique, ?_⟩
    intro M1 M2
    rw [(exotic_sphere_unique M1).1, (exotic_sphere_unique M2).1]
  · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide⟩
