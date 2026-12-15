import OMAStatements.S_mo_376635

namespace OMA.P_mo_376635

open OMA.S_mo_376635

/-! ### Part 1: Matrix Algebra & $E_8$ Unimodularity -/

private theorem intFinSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    intFinSum f = intFinSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [intFinSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _),
          h ⟨n, Nat.lt_succ_self n⟩]

private theorem intFinSum_add {n : Nat} (f g : Fin n → Int) :
    intFinSum (fun i => f i + g i) = intFinSum f + intFinSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [intFinSum]
      rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
             (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      omega

private theorem intFinSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    c * intFinSum f = intFinSum (fun i => c * f i) := by
  induction n with
  | zero =>
      simp only [intFinSum, Int.mul_zero]
  | succ n ih =>
      simp only [intFinSum]
      rw [Int.mul_add, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem intFinSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    intFinSum f * c = intFinSum (fun i => f i * c) := by
  induction n with
  | zero =>
      simp only [intFinSum, Int.zero_mul]
  | succ n ih =>
      simp only [intFinSum]
      rw [Int.add_mul, ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem intFinSum_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    intFinSum (fun i => intFinSum (fun j => F i j)) =
    intFinSum (fun j => intFinSum (fun i => F i j)) := by
  induction m with
  | zero =>
      simp only [intFinSum]
      induction n with
      | zero => rfl
      | succ n ihn =>
          simp only [intFinSum]
          rw [← ihn (fun i j => F i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
          rfl
  | succ m ihm =>
      simp only [intFinSum]
      rw [ihm (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      rw [← intFinSum_add]

private theorem matVec_mul {n : Nat} (A B : Fin n → Fin n → Int) (v : Fin n → Int) :
    matVec A (matVec B v) = matVec (matMul A B) v := by
  funext i
  unfold matVec matMul
  have h1 : intFinSum (fun k => A i k * intFinSum (fun j => B k j * v j)) =
      intFinSum (fun k => intFinSum (fun j => A i k * (B k j * v j))) := by
    apply intFinSum_congr
    intro k
    exact intFinSum_mul_left (A i k) _
  rw [h1, intFinSum_swap]
  apply intFinSum_congr
  intro j
  rw [intFinSum_mul_right]
  apply intFinSum_congr
  intro k
  exact (Int.mul_assoc (A i k) (B k j) (v j)).symm

private theorem intFinSum_delta {n : Nat} (v : Fin n → Int) (i : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n),
      intFinSum (fun j : Fin m =>
        (if i.val = j.val then (1 : Int) else 0) * v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) =
      if i.val < m then v i else 0
  | 0, _ => by
      simp only [intFinSum, Nat.not_lt_zero, ite_false]
  | m + 1, hm => by
      simp only [intFinSum]
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      rw [intFinSum_delta v i m hm']
      by_cases h1 : i.val < m
      · have hne : i.val ≠ m := by omega
        have hlt2 : i.val < m + 1 := Nat.lt_succ_of_lt h1
        rw [if_pos h1, if_neg hne, Int.zero_mul, Int.add_zero, if_pos hlt2]
      · by_cases h2 : i.val = m
        · have hlt2 : i.val < m + 1 := by omega
          have heq : (⟨m, Nat.lt_of_succ_le hm⟩ : Fin n) = i := Fin.ext h2.symm
          rw [if_neg h1, if_pos h2, heq, Int.one_mul, Int.zero_add, if_pos hlt2]
        · have hlt2 : ¬ i.val < m + 1 := by omega
          rw [if_neg h1, if_neg h2, Int.zero_mul, Int.add_zero, if_neg hlt2]

private theorem matVec_id {n : Nat} (v : Fin n → Int) : matVec (matId n) v = v := by
  funext i
  unfold matVec matId
  have h := intFinSum_delta v i n (Nat.le_refl n)
  rw [if_pos i.isLt] at h
  exact h

private theorem e8_symm : matTranspose e8Mat = e8Mat := by
  funext i j
  exact (by decide : ∀ i j : Fin 8, matTranspose e8Mat i j = e8Mat i j) i j

private theorem e8_mul_inv : matMul e8Mat e8Inv = matId 8 := by
  funext i j
  exact (by decide : ∀ i j : Fin 8, matMul e8Mat e8Inv i j = matId 8 i j) i j

private theorem e8_inv_mul : matMul e8Inv e8Mat = matId 8 := by
  funext i j
  exact (by decide : ∀ i j : Fin 8, matMul e8Inv e8Mat i j = matId 8 i j) i j

private theorem e8_sign_cong :
    matMul (matMul (matTranspose e8SignDiag) e8Mat) e8SignDiag = e8MatPlus := by
  funext i j
  exact (by decide : ∀ i j : Fin 8,
    matMul (matMul (matTranspose e8SignDiag) e8Mat) e8SignDiag i j = e8MatPlus i j) i j

/-! ### Part 2: Evenness, Sylvester SOS, Positive-Definiteness & Donaldson Obstruction -/

private theorem quadForm_e8_expand (v : Fin 8 → Int) :
    quadForm e8Mat v =
      2 * (v ⟨0, by decide⟩ * v ⟨0, by decide⟩) +
      2 * (v ⟨1, by decide⟩ * v ⟨1, by decide⟩) +
      2 * (v ⟨2, by decide⟩ * v ⟨2, by decide⟩) +
      2 * (v ⟨3, by decide⟩ * v ⟨3, by decide⟩) +
      2 * (v ⟨4, by decide⟩ * v ⟨4, by decide⟩) +
      2 * (v ⟨5, by decide⟩ * v ⟨5, by decide⟩) +
      2 * (v ⟨6, by decide⟩ * v ⟨6, by decide⟩) +
      2 * (v ⟨7, by decide⟩ * v ⟨7, by decide⟩) -
      2 * (v ⟨0, by decide⟩ * v ⟨1, by decide⟩) -
      2 * (v ⟨1, by decide⟩ * v ⟨2, by decide⟩) -
      2 * (v ⟨2, by decide⟩ * v ⟨3, by decide⟩) -
      2 * (v ⟨3, by decide⟩ * v ⟨4, by decide⟩) -
      2 * (v ⟨4, by decide⟩ * v ⟨5, by decide⟩) -
      2 * (v ⟨5, by decide⟩ * v ⟨6, by decide⟩) -
      2 * (v ⟨4, by decide⟩ * v ⟨7, by decide⟩) := by
  let v0 := v ⟨0, by decide⟩
  let v1 := v ⟨1, by decide⟩
  let v2 := v ⟨2, by decide⟩
  let v3 := v ⟨3, by decide⟩
  let v4 := v ⟨4, by decide⟩
  let v5 := v ⟨5, by decide⟩
  let v6 := v ⟨6, by decide⟩
  let v7 := v ⟨7, by decide⟩
  have hr0 : matVec e8Mat v ⟨0, by decide⟩ = 2 * v0 + (-1) * v1 := by
    change 0 + 2 * v0 + (-1) * v1 + 0 * v2 + 0 * v3 + 0 * v4 + 0 * v5 + 0 * v6 + 0 * v7 = _
    omega
  have hr1 : matVec e8Mat v ⟨1, by decide⟩ = (-1) * v0 + 2 * v1 + (-1) * v2 := by
    change 0 + (-1) * v0 + 2 * v1 + (-1) * v2 + 0 * v3 + 0 * v4 + 0 * v5 + 0 * v6 + 0 * v7 = _
    omega
  have hr2 : matVec e8Mat v ⟨2, by decide⟩ = (-1) * v1 + 2 * v2 + (-1) * v3 := by
    change 0 + 0 * v0 + (-1) * v1 + 2 * v2 + (-1) * v3 + 0 * v4 + 0 * v5 + 0 * v6 + 0 * v7 = _
    omega
  have hr3 : matVec e8Mat v ⟨3, by decide⟩ = (-1) * v2 + 2 * v3 + (-1) * v4 := by
    change 0 + 0 * v0 + 0 * v1 + (-1) * v2 + 2 * v3 + (-1) * v4 + 0 * v5 + 0 * v6 + 0 * v7 = _
    omega
  have hr4 : matVec e8Mat v ⟨4, by decide⟩ = (-1) * v3 + 2 * v4 + (-1) * v5 + (-1) * v7 := by
    change 0 + 0 * v0 + 0 * v1 + 0 * v2 + (-1) * v3 + 2 * v4 + (-1) * v5 + 0 * v6 + (-1) * v7 = _
    omega
  have hr5 : matVec e8Mat v ⟨5, by decide⟩ = (-1) * v4 + 2 * v5 + (-1) * v6 := by
    change 0 + 0 * v0 + 0 * v1 + 0 * v2 + 0 * v3 + (-1) * v4 + 2 * v5 + (-1) * v6 + 0 * v7 = _
    omega
  have hr6 : matVec e8Mat v ⟨6, by decide⟩ = (-1) * v5 + 2 * v6 := by
    change 0 + 0 * v0 + 0 * v1 + 0 * v2 + 0 * v3 + 0 * v4 + (-1) * v5 + 2 * v6 + 0 * v7 = _
    omega
  have hr7 : matVec e8Mat v ⟨7, by decide⟩ = (-1) * v4 + 2 * v7 := by
    change 0 + 0 * v0 + 0 * v1 + 0 * v2 + 0 * v3 + (-1) * v4 + 0 * v5 + 0 * v6 + 2 * v7 = _
    omega
  have hq : quadForm e8Mat v =
      0 + v0 * matVec e8Mat v ⟨0, by decide⟩ + v1 * matVec e8Mat v ⟨1, by decide⟩ +
      v2 * matVec e8Mat v ⟨2, by decide⟩ + v3 * matVec e8Mat v ⟨3, by decide⟩ +
      v4 * matVec e8Mat v ⟨4, by decide⟩ + v5 * matVec e8Mat v ⟨5, by decide⟩ +
      v6 * matVec e8Mat v ⟨6, by decide⟩ + v7 * matVec e8Mat v ⟨7, by decide⟩ := rfl
  rw [hq, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  have h2a : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := fun x y => by
    rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
  have hna : ∀ x y : Int, x * ((-1) * y) = -(x * y) := fun x y => by
    rw [← Int.mul_assoc, Int.mul_comm x (-1), Int.mul_assoc, Int.neg_mul, Int.one_mul]
  have h10 : v1 * v0 = v0 * v1 := Int.mul_comm _ _
  have h21 : v2 * v1 = v1 * v2 := Int.mul_comm _ _
  have h32 : v3 * v2 = v2 * v3 := Int.mul_comm _ _
  have h43 : v4 * v3 = v3 * v4 := Int.mul_comm _ _
  have h54 : v5 * v4 = v4 * v5 := Int.mul_comm _ _
  have h65 : v6 * v5 = v5 * v6 := Int.mul_comm _ _
  have h74 : v7 * v4 = v4 * v7 := Int.mul_comm _ _
  simp only [Int.mul_add, h2a, hna]
  change _ = 2 * (v0 * v0) + 2 * (v1 * v1) + 2 * (v2 * v2) + 2 * (v3 * v3) +
      2 * (v4 * v4) + 2 * (v5 * v5) + 2 * (v6 * v6) + 2 * (v7 * v7) -
      2 * (v0 * v1) - 2 * (v1 * v2) - 2 * (v2 * v3) - 2 * (v3 * v4) -
      2 * (v4 * v5) - 2 * (v5 * v6) - 2 * (v4 * v7)
  omega

private theorem e8_even (v : Fin 8 → Int) : ∃ k : Int, quadForm e8Mat v = 2 * k := by
  let v0 := v ⟨0, by decide⟩
  let v1 := v ⟨1, by decide⟩
  let v2 := v ⟨2, by decide⟩
  let v3 := v ⟨3, by decide⟩
  let v4 := v ⟨4, by decide⟩
  let v5 := v ⟨5, by decide⟩
  let v6 := v ⟨6, by decide⟩
  let v7 := v ⟨7, by decide⟩
  refine ⟨v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5 + v6 * v6 + v7 * v7 -
    v0 * v1 - v1 * v2 - v2 * v3 - v3 * v4 - v4 * v5 - v5 * v6 - v4 * v7, ?_⟩
  rw [quadForm_e8_expand]
  dsimp only [v0, v1, v2, v3, v4, v5, v6, v7]
  omega

private theorem sq_lin2 (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y) =
      (a * a) * (x * x) - (2 * a * b) * (x * y) + (b * b) * (y * y) := by
  have hxy : y * x = x * y := Int.mul_comm y x
  simp only [Int.sub_mul, Int.mul_sub]
  have h1 : a * x * (a * x) = (a * a) * (x * x) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x a x, Int.mul_comm x a, Int.mul_assoc, Int.mul_assoc]
  have h2 : a * x * (b * y) = (a * b) * (x * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc x b y, Int.mul_comm x b, Int.mul_assoc, Int.mul_assoc]
  have h3 : b * y * (a * x) = (a * b) * (x * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc y a x, Int.mul_comm y a, Int.mul_assoc, hxy,
        ← Int.mul_assoc b a, Int.mul_comm b a, Int.mul_assoc]
  have h4 : b * y * (b * y) = (b * b) * (y * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc y b y, Int.mul_comm y b, Int.mul_assoc, Int.mul_assoc]
  rw [h1, h2, h3, h4]
  have h2ab : 2 * a * b * (x * y) = 2 * (a * b * (x * y)) := by
    rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b)]
  omega

private theorem sq_lin3 (a b c x y z : Int) :
    (a * x - b * y - c * z) * (a * x - b * y - c * z) =
      (a * a) * (x * x) + (b * b) * (y * y) + (c * c) * (z * z) -
      (2 * a * b) * (x * y) - (2 * a * c) * (x * z) + (2 * b * c) * (y * z) := by
  have h1 := sq_lin2 1 c (a * x - b * y) z
  simp only [Int.one_mul, Int.mul_one] at h1
  rw [h1, sq_lin2 a b x y]
  have h2 : (a * x - b * y) * z = a * (x * z) - b * (y * z) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  rw [h2, Int.mul_sub]
  have h3 : 2 * c * (a * (x * z)) = 2 * a * c * (x * z) := by
    rw [← Int.mul_assoc (2 * c) a, Int.mul_assoc 2 c a, Int.mul_comm c a, ← Int.mul_assoc 2 a c]
  have h4 : 2 * c * (b * (y * z)) = 2 * b * c * (y * z) := by
    rw [← Int.mul_assoc (2 * c) b, Int.mul_assoc 2 c b, Int.mul_comm c b, ← Int.mul_assoc 2 b c]
  rw [h3, h4]
  omega

private theorem sq_lin2_one (a x y : Int) :
    (a * x - y) * (a * x - y) = (a * a) * (x * x) - (2 * a) * (x * y) + y * y := by
  have h := sq_lin2 a 1 x y
  simp only [Int.one_mul, Int.mul_one] at h
  exact h

private theorem e8_sos_poly (v0 v1 v2 v3 v4 v5 v6 v7 : Int) :
    840 * (2 * (v0 * v0) + 2 * (v1 * v1) + 2 * (v2 * v2) + 2 * (v3 * v3) +
      2 * (v4 * v4) + 2 * (v5 * v5) + 2 * (v6 * v6) + 2 * (v7 * v7) -
      2 * (v0 * v1) - 2 * (v1 * v2) - 2 * (v2 * v3) - 2 * (v3 * v4) -
      2 * (v4 * v5) - 2 * (v5 * v6) - 2 * (v4 * v7)) =
    420 * ((2 * v0 - v1) * (2 * v0 - v1)) +
    140 * ((3 * v1 - 2 * v2) * (3 * v1 - 2 * v2)) +
    70 * ((4 * v2 - 3 * v3) * (4 * v2 - 3 * v3)) +
    42 * ((5 * v3 - 4 * v4) * (5 * v3 - 4 * v4)) +
    28 * ((6 * v4 - 5 * v5 - 5 * v7) * (6 * v4 - 5 * v5 - 5 * v7)) +
    20 * ((7 * v5 - 6 * v6 - 5 * v7) * (7 * v5 - 6 * v6 - 5 * v7)) +
    15 * ((8 * v6 - 5 * v7) * (8 * v6 - 5 * v7)) +
    105 * (v7 * v7) := by
  rw [sq_lin2_one 2 v0 v1, sq_lin2 3 2 v1 v2, sq_lin2 4 3 v2 v3, sq_lin2 5 4 v3 v4,
      sq_lin3 6 5 5 v4 v5 v7, sq_lin3 7 6 5 v5 v6 v7, sq_lin2 8 5 v6 v7]
  have hm : ∀ (a b c : Int), a * (b * c) = (a * b) * c := fun a b c => (Int.mul_assoc a b c).symm
  simp only [Int.mul_add, Int.mul_sub]
  rw [hm 840 2 (v0 * v0), hm 840 2 (v1 * v1), hm 840 2 (v2 * v2), hm 840 2 (v3 * v3),
      hm 840 2 (v4 * v4), hm 840 2 (v5 * v5), hm 840 2 (v6 * v6), hm 840 2 (v7 * v7),
      hm 840 2 (v0 * v1), hm 840 2 (v1 * v2), hm 840 2 (v2 * v3), hm 840 2 (v3 * v4),
      hm 840 2 (v4 * v5), hm 840 2 (v5 * v6), hm 840 2 (v4 * v7)]
  rw [hm 420 (2 * 2) (v0 * v0), hm 420 (2 * 2) (v0 * v1),
      hm 140 (3 * 3) (v1 * v1), hm 140 (2 * 3 * 2) (v1 * v2), hm 140 (2 * 2) (v2 * v2),
      hm 70 (4 * 4) (v2 * v2), hm 70 (2 * 4 * 3) (v2 * v3), hm 70 (3 * 3) (v3 * v3),
      hm 42 (5 * 5) (v3 * v3), hm 42 (2 * 5 * 4) (v3 * v4), hm 42 (4 * 4) (v4 * v4),
      hm 28 (6 * 6) (v4 * v4), hm 28 (5 * 5) (v5 * v5), hm 28 (5 * 5) (v7 * v7),
      hm 28 (2 * 6 * 5) (v4 * v5), hm 28 (2 * 6 * 5) (v4 * v7), hm 28 (2 * 5 * 5) (v5 * v7),
      hm 20 (7 * 7) (v5 * v5), hm 20 (6 * 6) (v6 * v6), hm 20 (5 * 5) (v7 * v7),
      hm 20 (2 * 7 * 6) (v5 * v6), hm 20 (2 * 7 * 5) (v5 * v7), hm 20 (2 * 6 * 5) (v6 * v7),
      hm 15 (8 * 8) (v6 * v6), hm 15 (2 * 8 * 5) (v6 * v7), hm 15 (5 * 5) (v7 * v7)]
  omega

private theorem e8_scaled_sos (v : Fin 8 → Int) :
    840 * quadForm e8Mat v = e8ScaledSOS v := by
  rw [quadForm_e8_expand]
  unfold e8ScaledSOS
  dsimp only
  simp only [Int.mul_assoc]
  exact e8_sos_poly _ _ _ _ _ _ _ _

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
      exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
      have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
      rw [h]
      exact Int.natCast_nonneg _

private theorem e8_nonneg (v : Fin 8 → Int) : 0 ≤ quadForm e8Mat v := by
  have h := e8_scaled_sos v
  unfold e8ScaledSOS at h
  dsimp only at h
  have s0 := sq_nonneg (2 * v ⟨0, by decide⟩ - v ⟨1, by decide⟩)
  have s1 := sq_nonneg (3 * v ⟨1, by decide⟩ - 2 * v ⟨2, by decide⟩)
  have s2 := sq_nonneg (4 * v ⟨2, by decide⟩ - 3 * v ⟨3, by decide⟩)
  have s3 := sq_nonneg (5 * v ⟨3, by decide⟩ - 4 * v ⟨4, by decide⟩)
  have s4 := sq_nonneg (6 * v ⟨4, by decide⟩ - 5 * v ⟨5, by decide⟩ - 5 * v ⟨7, by decide⟩)
  have s5 := sq_nonneg (7 * v ⟨5, by decide⟩ - 6 * v ⟨6, by decide⟩ - 5 * v ⟨7, by decide⟩)
  have s6 := sq_nonneg (8 * v ⟨6, by decide⟩ - 5 * v ⟨7, by decide⟩)
  have s7 := sq_nonneg (v ⟨7, by decide⟩)
  simp only [Int.mul_assoc] at h
  omega

private theorem sq_eq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl hx => exact hx
  | inr hx => exact hx

private theorem e8_eq_zero_iff (v : Fin 8 → Int) :
    quadForm e8Mat v = 0 ↔ v = fun _ => 0 := by
  constructor
  · intro hz
    have h := e8_scaled_sos v
    rw [hz] at h
    unfold e8ScaledSOS at h
    dsimp only at h
    let i0 : Fin 8 := ⟨0, by decide⟩
    let i1 : Fin 8 := ⟨1, by decide⟩
    let i2 : Fin 8 := ⟨2, by decide⟩
    let i3 : Fin 8 := ⟨3, by decide⟩
    let i4 : Fin 8 := ⟨4, by decide⟩
    let i5 : Fin 8 := ⟨5, by decide⟩
    let i6 : Fin 8 := ⟨6, by decide⟩
    let i7 : Fin 8 := ⟨7, by decide⟩
    have s0 := sq_nonneg (2 * v i0 - v i1)
    have s1 := sq_nonneg (3 * v i1 - 2 * v i2)
    have s2 := sq_nonneg (4 * v i2 - 3 * v i3)
    have s3 := sq_nonneg (5 * v i3 - 4 * v i4)
    have s4 := sq_nonneg (6 * v i4 - 5 * v i5 - 5 * v i7)
    have s5 := sq_nonneg (7 * v i5 - 6 * v i6 - 5 * v i7)
    have s6 := sq_nonneg (8 * v i6 - 5 * v i7)
    have s7 := sq_nonneg (v i7)
    simp only [Int.mul_assoc] at h
    have h' : (0 : Int) =
        420 * ((2 * v i0 - v i1) * (2 * v i0 - v i1)) +
        140 * ((3 * v i1 - 2 * v i2) * (3 * v i1 - 2 * v i2)) +
        70 * ((4 * v i2 - 3 * v i3) * (4 * v i2 - 3 * v i3)) +
        42 * ((5 * v i3 - 4 * v i4) * (5 * v i3 - 4 * v i4)) +
        28 * ((6 * v i4 - 5 * v i5 - 5 * v i7) * (6 * v i4 - 5 * v i5 - 5 * v i7)) +
        20 * ((7 * v i5 - 6 * v i6 - 5 * v i7) * (7 * v i5 - 6 * v i6 - 5 * v i7)) +
        15 * ((8 * v i6 - 5 * v i7) * (8 * v i6 - 5 * v i7)) +
        105 * (v i7 * v i7) := h
    have l7 := sq_eq_zero _ (by omega : v i7 * v i7 = 0)
    have l6 := sq_eq_zero _ (by omega : (8 * v i6 - 5 * v i7) * (8 * v i6 - 5 * v i7) = 0)
    have l5 := sq_eq_zero _ (by omega : (7 * v i5 - 6 * v i6 - 5 * v i7) * (7 * v i5 - 6 * v i6 - 5 * v i7) = 0)
    have l4 := sq_eq_zero _ (by omega : (6 * v i4 - 5 * v i5 - 5 * v i7) * (6 * v i4 - 5 * v i5 - 5 * v i7) = 0)
    have l3 := sq_eq_zero _ (by omega : (5 * v i3 - 4 * v i4) * (5 * v i3 - 4 * v i4) = 0)
    have l2 := sq_eq_zero _ (by omega : (4 * v i2 - 3 * v i3) * (4 * v i2 - 3 * v i3) = 0)
    have l1 := sq_eq_zero _ (by omega : (3 * v i1 - 2 * v i2) * (3 * v i1 - 2 * v i2) = 0)
    have l0 := sq_eq_zero _ (by omega : (2 * v i0 - v i1) * (2 * v i0 - v i1) = 0)
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact (by omega : v i0 = 0)
    | 1, _ => exact (by omega : v i1 = 0)
    | 2, _ => exact (by omega : v i2 = 0)
    | 3, _ => exact (by omega : v i3 = 0)
    | 4, _ => exact (by omega : v i4 = 0)
    | 5, _ => exact (by omega : v i5 = 0)
    | 6, _ => exact (by omega : v i6 = 0)
    | 7, _ => exact (by omega : v i7 = 0)
  · intro hv
    rw [hv, quadForm_e8_expand]
    rfl

private theorem e8_ge_two_of_ne_zero (v : Fin 8 → Int) (hv : v ≠ fun _ => 0) :
    2 ≤ quadForm e8Mat v := by
  have hnn := e8_nonneg v
  have hne : quadForm e8Mat v ≠ 0 := fun hz => hv ((e8_eq_zero_iff v).mp hz)
  rcases e8_even v with ⟨k, hk⟩
  omega

private theorem quadForm_cong_entry {n : Nat} (A P : Fin n → Fin n → Int) (j : Fin n) :
    quadForm A (fun i => P i j) = matMul (matMul (matTranspose P) A) P j j := by
  unfold quadForm matVec matMul matTranspose
  have h1 : intFinSum (fun i => P i j * intFinSum (fun k => A i k * P k j)) =
      intFinSum (fun i => intFinSum (fun k => P i j * (A i k * P k j))) := by
    apply intFinSum_congr
    intro i
    exact intFinSum_mul_left (P i j) _
  rw [h1, intFinSum_swap]
  apply intFinSum_congr
  intro k
  rw [intFinSum_mul_right]
  apply intFinSum_congr
  intro i
  exact (Int.mul_assoc (P i j) (A i k) (P k j)).symm

private theorem e8_not_diag :
    ¬ ∃ P : Fin 8 → Fin 8 → Int, matMul (matMul (matTranspose P) e8Mat) P = matId 8 := by
  rintro ⟨P, hP⟩
  let v : Fin 8 → Int := fun i => P i ⟨0, by decide⟩
  have hq : quadForm e8Mat v = 1 := by
    rw [quadForm_cong_entry e8Mat P ⟨0, by decide⟩, hP]
    rfl
  rcases e8_even v with ⟨k, hk⟩
  omega

/-! ### Part 3: Poincaré Homology 3-Sphere $\Sigma(2,3,5)$ — Perfect Yet Nontrivial $\pi_1$ -/

private theorem abPow_add {A : Type} (AG : AbelianGroupData A) (x : A) (m : Nat) :
    ∀ n : Nat, abPow AG x (m + n) = AG.mul (abPow AG x m) (abPow AG x n)
  | 0 => (AG.mul_one _).symm
  | n + 1 => by
      change AG.mul (abPow AG x (m + n)) x = AG.mul (abPow AG x m) (AG.mul (abPow AG x n) x)
      rw [abPow_add AG x m n, AG.mul_assoc]

private theorem abPow_mul {A : Type} (AG : AbelianGroupData A) (x : A) (m : Nat) :
    ∀ n : Nat, abPow AG x (m * n) = abPow AG (abPow AG x m) n
  | 0 => rfl
  | n + 1 => by
      change abPow AG x (m * n + m) = AG.mul (abPow AG (abPow AG x m) n) (abPow AG x m)
      rw [abPow_add, abPow_mul AG x m n]

private theorem abPow_mul_distrib {A : Type} (AG : AbelianGroupData A) (x y : A) :
    ∀ n : Nat, abPow AG (AG.mul x y) n = AG.mul (abPow AG x n) (abPow AG y n)
  | 0 => (AG.mul_one AG.one).symm
  | n + 1 => by
      change AG.mul (abPow AG (AG.mul x y) n) (AG.mul x y) =
        AG.mul (AG.mul (abPow AG x n) x) (AG.mul (abPow AG y n) y)
      rw [abPow_mul_distrib AG x y n]
      rw [AG.mul_assoc (abPow AG x n), ← AG.mul_assoc (abPow AG y n) x y,
          AG.mul_comm (abPow AG y n) x, AG.mul_assoc x (abPow AG y n) y, ← AG.mul_assoc]

private theorem abPow_one {A : Type} (AG : AbelianGroupData A) :
    ∀ n : Nat, abPow AG AG.one n = AG.one
  | 0 => rfl
  | n + 1 => by
      change AG.mul (abPow AG AG.one n) AG.one = AG.one
      rw [abPow_one AG n, AG.mul_one]

private theorem ab_mul_left_cancel {A : Type} (AG : AbelianGroupData A) {x y z : A}
    (h : AG.mul x y = AG.mul x z) : y = z := by
  have h1 := congrArg (AG.mul (AG.inv x)) h
  rw [← AG.mul_assoc, ← AG.mul_assoc, AG.mul_left_inv, AG.one_mul, AG.one_mul] at h1
  exact h1

private theorem poincare_abelian_trivial {A : Type} (AG : AbelianGroupData A) (a b c : A)
    (h : IsPoincareAbelianImage AG a b c) :
    a = AG.one ∧ b = AG.one ∧ c = AG.one := by
  rcases h with ⟨ha2, hb3, hc5⟩
  let z := AG.mul (AG.mul a b) c
  have hz30 : abPow AG z 30 = AG.mul (abPow AG z 30) z := by
    have h1 : abPow AG z 30 =
        AG.mul (AG.mul (abPow AG a 30) (abPow AG b 30)) (abPow AG c 30) := by
      rw [abPow_mul_distrib, abPow_mul_distrib]
    have ha30 : abPow AG a 30 = abPow AG z 15 := by
      have := abPow_mul AG a 2 15
      rw [ha2] at this
      exact this
    have hb30 : abPow AG b 30 = abPow AG z 10 := by
      have := abPow_mul AG b 3 10
      rw [hb3] at this
      exact this
    have hc30 : abPow AG c 30 = abPow AG z 6 := by
      have := abPow_mul AG c 5 6
      rw [hc5] at this
      exact this
    calc abPow AG z 30
        = AG.mul (AG.mul (abPow AG a 30) (abPow AG b 30)) (abPow AG c 30) := h1
      _ = abPow AG z (15 + 10 + 6) := by rw [ha30, hb30, hc30, ← abPow_add, ← abPow_add]
      _ = AG.mul (abPow AG z 30) z := rfl
  have hz : z = AG.one := by
    apply ab_mul_left_cancel AG (x := abPow AG z 30)
    rw [AG.mul_one]
    exact hz30.symm
  have ha2' : abPow AG a 2 = AG.one := ha2.trans hz
  have hb3' : abPow AG b 3 = AG.one := hb3.trans hz
  have hc5' : abPow AG c 5 = AG.one := hc5.trans hz
  have ha1 : a = AG.one := by
    have h15 : abPow AG z 15 = AG.one := by rw [hz, abPow_one]
    have h2 : abPow AG z 15 =
        AG.mul (AG.mul (abPow AG a 15) (abPow AG b 15)) (abPow AG c 15) := by
      rw [abPow_mul_distrib, abPow_mul_distrib]
    have ha15 : abPow AG a 15 = a := by
      have h14 : abPow AG a 14 = AG.one := by
        rw [show (14 : Nat) = 2 * 7 from rfl, abPow_mul, ha2', abPow_one]
      change AG.mul (abPow AG a 14) a = a
      rw [h14, AG.one_mul]
    have hb15 : abPow AG b 15 = AG.one := by
      rw [show (15 : Nat) = 3 * 5 from rfl, abPow_mul, hb3', abPow_one]
    have hc15 : abPow AG c 15 = AG.one := by
      rw [show (15 : Nat) = 5 * 3 from rfl, abPow_mul, hc5', abPow_one]
    rw [h2, ha15, hb15, hc15, AG.mul_one, AG.mul_one] at h15
    exact h15
  have hb1 : b = AG.one := by
    have h10 : abPow AG z 10 = AG.one := by rw [hz, abPow_one]
    have h2 : abPow AG z 10 =
        AG.mul (AG.mul (abPow AG a 10) (abPow AG b 10)) (abPow AG c 10) := by
      rw [abPow_mul_distrib, abPow_mul_distrib]
    have ha10 : abPow AG a 10 = AG.one := by
      rw [show (10 : Nat) = 2 * 5 from rfl, abPow_mul, ha2', abPow_one]
    have hb10 : abPow AG b 10 = b := by
      have h9 : abPow AG b 9 = AG.one := by
        rw [show (9 : Nat) = 3 * 3 from rfl, abPow_mul, hb3', abPow_one]
      change AG.mul (abPow AG b 9) b = b
      rw [h9, AG.one_mul]
    have hc10 : abPow AG c 10 = AG.one := by
      rw [show (10 : Nat) = 5 * 2 from rfl, abPow_mul, hc5', abPow_one]
    rw [h2, ha10, hb10, hc10, AG.one_mul, AG.mul_one] at h10
    exact h10
  have hc1 : c = AG.one := by
    have h6 : abPow AG z 6 = AG.one := by rw [hz, abPow_one]
    have h2 : abPow AG z 6 =
        AG.mul (AG.mul (abPow AG a 6) (abPow AG b 6)) (abPow AG c 6) := by
      rw [abPow_mul_distrib, abPow_mul_distrib]
    have ha6 : abPow AG a 6 = AG.one := by
      rw [show (6 : Nat) = 2 * 3 from rfl, abPow_mul, ha2', abPow_one]
    have hb6 : abPow AG b 6 = AG.one := by
      rw [show (6 : Nat) = 3 * 2 from rfl, abPow_mul, hb3', abPow_one]
    have hc6 : abPow AG c 6 = c := by
      change AG.mul (abPow AG c 5) c = c
      rw [hc5', AG.one_mul]
    rw [h2, ha6, hb6, hc6, AG.one_mul, AG.one_mul] at h6
    exact h6
  exact ⟨ha1, hb1, hc1⟩

private theorem a5_relations :
    permPow a5GenA 2 = id ∧
    permPow a5GenB 3 = id ∧
    permPow a5GenC 5 = id ∧
    permComp (permComp a5GenA a5GenB) a5GenC = id ∧
    a5GenA ≠ id ∧ a5GenB ≠ id ∧ a5GenC ≠ id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x; exact (by decide : ∀ x : Fin 5, permPow a5GenA 2 x = id x) x
  · funext x; exact (by decide : ∀ x : Fin 5, permPow a5GenB 3 x = id x) x
  · funext x; exact (by decide : ∀ x : Fin 5, permPow a5GenC 5 x = id x) x
  · funext x; exact (by decide : ∀ x : Fin 5, permComp (permComp a5GenA a5GenB) a5GenC x = id x) x
  · intro h; exact absurd (congrFun h ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨0, by decide⟩) (by decide)
  · intro h; exact absurd (congrFun h ⟨0, by decide⟩) (by decide)

end OMA.P_mo_376635

open OMA.S_mo_376635 OMA.P_mo_376635 in
theorem OMA.solution : type_of% @OMA.S_mo_376635.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨e8_symm, e8_mul_inv, e8_inv_mul, ?_, ?_, e8_sign_cong⟩
    · intro w
      refine ⟨matVec e8Inv w, ?_⟩
      rw [matVec_mul, e8_mul_inv, matVec_id]
    · intro v₁ v₂ h
      have h1 := congrArg (matVec e8Inv) h
      rw [matVec_mul, matVec_mul, e8_inv_mul, matVec_id, matVec_id] at h1
      exact h1
  · exact ⟨e8_even, e8_scaled_sos, e8_nonneg, e8_eq_zero_iff, e8_ge_two_of_ne_zero,
      e8_not_diag, by decide⟩
  · exact ⟨fun AG a b c h => poincare_abelian_trivial AG a b c h, a5_relations⟩
