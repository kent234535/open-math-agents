import OMAStatements.S_mo_342815

/-!
# Proof of MO 342815: Steenrod & Wu Obstructions for BSO(2n)

Self-contained, purely constructive proof of `OMA.S_mo_342815.main` using:
1. `F_2`-sum algebra (`xor` / `&&`) and 1-variable / 2-variable formal power series over `F_2`.
2. Lucas's theorem modulo 2 (proved via Frobenius squaring in `FPS1`), Vandermonde's
   identity, and the hockey-stick identity.
3. Bullett–Macdonald symmetry of `(1 + s^2 + s*t + t^2 + s^4*t^2 + s^2*t^4)^m` in `FPS2`
   combined with inversion by `(1 + z)^{-(a+1)}` in `FPS1` to prove all Adem relations
   on `F_2[y]` for `deg(y) = 2^r`.
4. Exact characterization of `UnstableSteenrodPoly d` (exists iff `d = 2^r`) and the
   Wu-formula ideal invariance `IsWuInvariantKillIdeal n` (holds iff `2n = 2^r`), plus the
   explicit `BSO(6)` witness.
-/

namespace OMA.S_mo_342815

/-! ## Section 1: Finite Sums over `F_2` (`Bool`) -/

private theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem and_xor_left (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem and_xor_right (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem f2Sum_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : f2Sum n f = f2Sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem f2Sum_zero_all {n : Nat} {f : Nat → Bool}
    (h : ∀ i, i < n → f i = false) : f2Sum n f = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]
    rfl

private theorem f2Sum_xor (n : Nat) (f g : Nat → Bool) :
    f2Sum n (fun i => xor (f i) (g i)) = xor (f2Sum n f) (f2Sum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Sum, ih]
    cases f2Sum n f <;> cases f2Sum n g <;> cases f n <;> cases g n <;> rfl

private theorem f2Sum_and_left (n : Nat) (c : Bool) (f : Nat → Bool) :
    f2Sum n (fun i => c && f i) = (c && f2Sum n f) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [f2Sum, ih, and_xor_left]

private theorem f2Sum_and_right (n : Nat) (f : Nat → Bool) (c : Bool) :
    f2Sum n (fun i => f i && c) = (f2Sum n f && c) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [f2Sum, ih, and_xor_right]

private theorem f2Sum_comm (m n : Nat) (f : Nat → Nat → Bool) :
    f2Sum m (fun i => f2Sum n (fun j => f i j)) =
    f2Sum n (fun j => f2Sum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [f2Sum]
    exact (f2Sum_zero_all (fun _ _ => rfl)).symm
  | succ m ih =>
    simp only [f2Sum, ih, ← f2Sum_xor]

private theorem f2Sum_single {n k : Nat} {f : Nat → Bool} (hk : k < n)
    (h0 : ∀ i, i < n → i ≠ k → f i = false) : f2Sum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [f2Sum]
    by_cases hkn : k = n
    · subst hkn
      rw [f2Sum_zero_all (fun i hi => h0 i (by omega) (by omega))]
      cases f k <;> rfl
    · rw [h0 n (by omega) (fun h => hkn h.symm), ih (by omega) (fun i hi hne => h0 i (by omega) hne)]
      cases f k <;> rfl

private theorem f2Sum_extend {n m : Nat} {f : Nat → Bool} (hnm : n ≤ m)
    (h0 : ∀ i, n ≤ i → i < m → f i = false) : f2Sum n f = f2Sum m f := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; rfl
    · simp only [f2Sum]
      rw [h0 m (by omega) (by omega), ← ih (by omega) (fun i h1 h2 => h0 i h1 (by omega))]
      cases f2Sum n f <;> rfl

private theorem f2Sum_succ_shift (n : Nat) (f : Nat → Bool) :
    f2Sum (n + 1) f = xor (f 0) (f2Sum n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    simp only [f2Sum]
    cases f 0 <;> rfl
  | succ n ih =>
    conv_lhs => rw [f2Sum]
    conv_rhs => rw [f2Sum]
    rw [ih, xor_assoc_b]

private theorem f2Sum_reverse (n : Nat) (f : Nat → Bool) :
    f2Sum n f = f2Sum n (fun i => f (n - 1 - i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [f2Sum, f2Sum_succ_shift, Nat.add_sub_cancel, Nat.sub_zero, xor_comm_b]
    congr 1
    rw [ih]
    refine f2Sum_congr fun i hi => ?_
    have : n - 1 - i = n - (i + 1) := by omega
    rw [this]

private theorem f2Sum_add_split (m n : Nat) (f : Nat → Bool) :
    f2Sum (m + n) f = xor (f2Sum m f) (f2Sum n (fun i => f (m + i))) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, f2Sum]
    cases f2Sum m f <;> rfl
  | succ n ih =>
    rw [← Nat.add_assoc, f2Sum, ih, f2Sum, xor_assoc_b]

private theorem f2Sum_mul_step (d q : Nat) (hd : 1 ≤ d) (f : Nat → Bool)
    (h0 : ∀ i, ¬ (d ∣ i) → f i = false) :
    f2Sum (q * d + 1) f = f2Sum (q + 1) (fun j => f (j * d)) := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul, f2Sum]
  | succ q ih =>
    have hsplit : (q + 1) * d + 1 = (q * d + 1) + d := by
      rw [Nat.succ_mul]; omega
    rw [hsplit, f2Sum_add_split, ih, f2Sum]
    congr 1
    rw [f2Sum_single (k := d - 1) (by omega)]
    · have : q * d + 1 + (d - 1) = (q + 1) * d := by
        rw [Nat.succ_mul]; omega
      rw [this]
    · intro i hi hne
      apply h0
      intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      rw [Nat.mul_comm d k] at hk
      have h1 : q * d < k * d := by omega
      have h2 : k * d < (q + 1) * d := by
        rw [Nat.succ_mul]; omega
      have h3 : q < k := by
        rcases Nat.lt_or_ge q k with h | h
        · exact h
        · have : k * d ≤ q * d := Nat.mul_le_mul_right d h
          omega
      have h4 : k < q + 1 := by
        rcases Nat.lt_or_ge k (q + 1) with h | h
        · exact h
        · have : (q + 1) * d ≤ k * d := Nat.mul_le_mul_right d h
          omega
      omega

private theorem f2Sum_tri_swap (n : Nat) (f : Nat → Nat → Bool) :
    f2Sum (n + 1) (fun i => f2Sum (i + 1) (fun j => f i j)) =
    f2Sum (n + 1) (fun j => f2Sum (n - j + 1) (fun r => f (j + r) j)) := by
  have hL : f2Sum (n + 1) (fun i => f2Sum (i + 1) (fun j => f i j)) =
      f2Sum (n + 1) (fun i => f2Sum (n + 1) (fun j => if j ≤ i then f i j else false)) := by
    refine f2Sum_congr fun i hi => ?_
    symm
    rw [← f2Sum_extend (n := i + 1) (m := n + 1) (by omega)]
    · refine f2Sum_congr fun j hj => ?_
      have : j ≤ i := by omega
      simp [this]
    · intro j hj1 _
      have : ¬ (j ≤ i) := by omega
      simp [this]
  rw [hL, f2Sum_comm]
  refine f2Sum_congr fun j hj => ?_
  have hsplit : n + 1 = j + (n - j + 1) := by omega
  rw [hsplit, f2Sum_add_split]
  have hz : f2Sum j (fun i => if j ≤ i then f i j else false) = false := by
    refine f2Sum_zero_all fun i hi => ?_
    have : ¬ (j ≤ i) := by omega
    simp [this]
  rw [hz, Bool.false_xor]
  refine f2Sum_congr fun r _ => ?_
  have : j ≤ j + r := by omega
  simp [this]

/-! ## Section 2: `chooseMod2` & 1-Variable Formal Power Series `FPS1` -/

private theorem chooseMod2_zero_right (n : Nat) : chooseMod2 n 0 = true := by
  simp [chooseMod2]

private theorem chooseMod2_self (n : Nat) : chooseMod2 n n = true := by
  simp [chooseMod2]

private theorem chooseMod2_eq_false_of_lt {n k : Nat} (h : n < k) :
    chooseMod2 n k = false := by
  simp [chooseMod2, Nat.choose_eq_zero_of_lt h]

private theorem chooseMod2_succ_succ (n k : Nat) :
    chooseMod2 (n + 1) (k + 1) = xor (chooseMod2 n k) (chooseMod2 n (k + 1)) := by
  simp only [chooseMod2, Nat.choose_succ_succ]
  have h1 : Nat.choose n k % 2 = 0 ∨ Nat.choose n k % 2 = 1 := by omega
  have h2 : Nat.choose n (k + 1) % 2 = 0 ∨ Nat.choose n (k + 1) % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have h3 : (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (Nat.choose n k + Nat.choose n (k + 1)) % 2 = 0 := by omega
    simp [h1, h2, h3]

private theorem chooseMod2_two_mul_self (r : Nat) :
    chooseMod2 (2 * r) r = (r == 0) := by
  cases r with
  | zero => rfl
  | succ r =>
    have h2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [h2, chooseMod2_succ_succ]
    have hsym : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
      have := Nat.choose_symm (n := 2 * r + 1) (k := r) (by omega)
      have hsub : 2 * r + 1 - r = r + 1 := by omega
      rw [hsub] at this
      exact this.symm
    simp only [chooseMod2, hsym, xor_self_b]
    rfl

private abbrev FPS1 := Nat → Bool

private def fps1One : FPS1 := fun k => k == 0

private def fps1Mul (f g : FPS1) : FPS1 :=
  fun k => f2Sum (k + 1) (fun i => f i && g (k - i))

private def fps1Pow (f : FPS1) : Nat → FPS1
  | 0 => fps1One
  | n + 1 => fps1Mul (fps1Pow f n) f

private theorem fps1Mul_comm (f g : FPS1) : fps1Mul f g = fps1Mul g f := by
  funext k
  unfold fps1Mul
  rw [f2Sum_reverse]
  refine f2Sum_congr fun i hi => ?_
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, Bool.and_comm]

private theorem fps1Mul_one_right (f : FPS1) : fps1Mul f fps1One = f := by
  funext k
  unfold fps1Mul fps1One
  rw [f2Sum_single (k := k) (by omega)]
  · simp
  · intro i hi hne
    have : k - i ≠ 0 := by omega
    simp [this]

private theorem fps1Mul_one_left (f : FPS1) : fps1Mul fps1One f = f := by
  rw [fps1Mul_comm, fps1Mul_one_right]

private theorem fps1Mul_assoc (f g h : FPS1) :
    fps1Mul (fps1Mul f g) h = fps1Mul f (fps1Mul g h) := by
  funext k
  unfold fps1Mul
  have hL : f2Sum (k + 1) (fun i => f2Sum (i + 1) (fun j => f j && g (i - j)) && h (k - i)) =
      f2Sum (k + 1) (fun i => f2Sum (i + 1) (fun j => f j && g (i - j) && h (k - i))) := by
    refine f2Sum_congr fun i _ => ?_
    rw [← f2Sum_and_right]
  rw [hL, f2Sum_tri_swap]
  refine f2Sum_congr fun j hj => ?_
  rw [← f2Sum_and_left]
  refine f2Sum_congr fun r hr => ?_
  have h1 : j + r - j = r := by omega
  have h2 : k - (j + r) = k - j - r := by omega
  rw [h1, h2, Bool.and_assoc]

private theorem fps1Pow_add (f : FPS1) (m n : Nat) :
    fps1Pow f (m + n) = fps1Mul (fps1Pow f m) (fps1Pow f n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, fps1Pow, fps1Mul_one_right]
  | succ n ih =>
    rw [← Nat.add_assoc, fps1Pow, ih, fps1Pow, fps1Mul_assoc]

private theorem fps1Mul_self (f : FPS1) (k : Nat) :
    fps1Mul f f k = if k % 2 = 0 then f (k / 2) else false := by
  unfold fps1Mul
  by_cases heven : k % 2 = 0
  · have hsplit : f2Sum (k + 1) (fun i => f i && f (k - i)) =
        xor (f2Sum (k / 2) (fun i => f i && f (k - i)))
            (f2Sum (k / 2 + 1) (fun r => f (k / 2 + r) && f (k - (k / 2 + r)))) := by
      have hk : k + 1 = k / 2 + (k / 2 + 1) := by omega
      conv_lhs => rw [hk]
      exact f2Sum_add_split _ _ _
    rw [hsplit, f2Sum_succ_shift, Nat.add_zero]
    have hmid : k - k / 2 = k / 2 := by omega
    rw [hmid, Bool.and_self]
    have htail : f2Sum (k / 2) (fun r => f (k / 2 + (r + 1)) && f (k - (k / 2 + (r + 1)))) =
        f2Sum (k / 2) (fun i => f i && f (k - i)) := by
      rw [f2Sum_reverse]
      refine f2Sum_congr fun i hi => ?_
      have h1 : k / 2 + (k / 2 - 1 - i + 1) = k - i := by omega
      have h2 : k - (k - i) = i := by omega
      rw [h1, h2, Bool.and_comm]
    rw [htail, xor_comm_b (f (k / 2)), ← xor_assoc_b, xor_self_b]
    simp [heven]
  · have hk : k + 1 = (k / 2 + 1) + (k / 2 + 1) := by omega
    conv_lhs => rw [hk]
    rw [f2Sum_add_split]
    have htail : f2Sum (k / 2 + 1) (fun r => f (k / 2 + 1 + r) && f (k - (k / 2 + 1 + r))) =
        f2Sum (k / 2 + 1) (fun i => f i && f (k - i)) := by
      rw [f2Sum_reverse]
      refine f2Sum_congr fun i hi => ?_
      have h1 : k / 2 + 1 + (k / 2 + 1 - 1 - i) = k - i := by omega
      have h2 : k - (k - i) = i := by omega
      rw [h1, h2, Bool.and_comm]
    rw [htail, xor_self_b]
    simp [heven]

private def onePlusZ : FPS1 := fun k => (k == 0) || (k == 1)

private def invOnePlusZ : FPS1 := fun _ => true

private theorem onePlusZ_mul_inv : fps1Mul onePlusZ invOnePlusZ = fps1One := by
  funext k
  unfold fps1Mul onePlusZ invOnePlusZ fps1One
  cases k with
  | zero => rfl
  | succ k =>
    rw [f2Sum_succ_shift, f2Sum_succ_shift]
    have hz : f2Sum k (fun i => ((i + 1 + 1 == 0) || (i + 1 + 1 == 1)) && true) = false := by
      refine f2Sum_zero_all fun i _ => ?_
      simp
    rw [hz]
    rfl

private theorem fps1Pow_onePlusZ (n k : Nat) :
    fps1Pow onePlusZ n k = chooseMod2 n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ n ih =>
    change fps1Mul (fps1Pow onePlusZ n) onePlusZ k = chooseMod2 (n + 1) k
    rw [fps1Mul_comm]
    unfold fps1Mul
    cases k with
    | zero =>
      change xor false (onePlusZ 0 && fps1Pow onePlusZ n 0) = chooseMod2 (n + 1) 0
      rw [ih 0, chooseMod2_zero_right, chooseMod2_zero_right]
      rfl
    | succ k =>
      rw [f2Sum_succ_shift, f2Sum_succ_shift]
      have hz : f2Sum k (fun i => onePlusZ (i + 1 + 1) &&
          fps1Pow onePlusZ n (k + 1 - (i + 1 + 1))) = false := by
        refine f2Sum_zero_all fun i _ => ?_
        simp [onePlusZ]
      rw [hz]
      simp only [onePlusZ, Nat.sub_zero, Nat.add_sub_cancel, ih, chooseMod2_succ_succ]
      cases chooseMod2 n (k + 1) <;> cases chooseMod2 n k <;> rfl

private theorem fps1Pow_invOnePlusZ (M r : Nat) :
    fps1Pow invOnePlusZ (M + 1) r = chooseMod2 (M + r) r := by
  induction M generalizing r with
  | zero =>
    simp only [Nat.zero_add, fps1Pow, fps1Mul_one_left, invOnePlusZ, chooseMod2_self]
  | succ M ih =>
    change fps1Mul (fps1Pow invOnePlusZ (M + 1)) invOnePlusZ r = chooseMod2 (M + 1 + r) r
    unfold fps1Mul
    have hstep : ∀ s, f2Sum (s + 1) (fun i => chooseMod2 (M + i) i) = chooseMod2 (M + 1 + s) s := by
      intro s
      induction s with
      | zero => simp [f2Sum, chooseMod2_zero_right]
      | succ s ihs =>
        rw [f2Sum, ihs]
        have h1 : M + 1 + (s + 1) = (M + 1 + s) + 1 := by omega
        have h2 : M + (s + 1) = M + 1 + s := by omega
        rw [h1, chooseMod2_succ_succ, h2]
    rw [← hstep r]
    refine f2Sum_congr fun i _ => ?_
    rw [ih i]
    exact Bool.and_true _

private theorem chooseMod2_vandermonde (m1 m2 q : Nat) :
    chooseMod2 (m1 + m2) q =
    f2Sum (q + 1) (fun j => chooseMod2 m1 j && chooseMod2 m2 (q - j)) := by
  have h := congrFun (fps1Pow_add onePlusZ m1 m2) q
  rw [fps1Pow_onePlusZ] at h
  rw [h]
  unfold fps1Mul
  refine f2Sum_congr fun j _ => ?_
  rw [fps1Pow_onePlusZ, fps1Pow_onePlusZ]

private theorem fps1Pow_onePlusZ_inv_cancel (a : Nat) :
    fps1Mul (fps1Pow onePlusZ a) (fps1Pow invOnePlusZ a) = fps1One := by
  induction a with
  | zero => exact fps1Mul_one_left fps1One
  | succ a ih =>
    simp only [fps1Pow]
    rw [fps1Mul_assoc, ← fps1Mul_assoc onePlusZ (fps1Pow invOnePlusZ a),
      fps1Mul_comm onePlusZ (fps1Pow invOnePlusZ a), fps1Mul_assoc,
      onePlusZ_mul_inv, fps1Mul_one_right, ih]

private theorem conv_inv_le (a i : Nat) (hia : i ≤ a) :
    f2Sum (a - i + 1) (fun r => chooseMod2 (a + r) r && chooseMod2 i (a - i - r)) =
    (i == a) := by
  have hpow : fps1Mul (fps1Pow invOnePlusZ (a + 1)) (fps1Pow onePlusZ i) =
      fps1Pow invOnePlusZ (a - i + 1) := by
    have hsplit : a + 1 = (a - i + 1) + i := by omega
    rw [hsplit, fps1Pow_add, fps1Mul_assoc, fps1Mul_comm (fps1Pow invOnePlusZ i),
      fps1Pow_onePlusZ_inv_cancel, fps1Mul_one_right]
  have hev := congrFun hpow (a - i)
  rw [fps1Pow_invOnePlusZ] at hev
  have h2 : a - i + (a - i) = 2 * (a - i) := by omega
  rw [h2, chooseMod2_two_mul_self] at hev
  have hlhs : fps1Mul (fps1Pow invOnePlusZ (a + 1)) (fps1Pow onePlusZ i) (a - i) =
      f2Sum (a - i + 1) (fun r => chooseMod2 (a + r) r && chooseMod2 i (a - i - r)) := by
    unfold fps1Mul
    refine f2Sum_congr fun r _ => ?_
    rw [fps1Pow_invOnePlusZ, fps1Pow_onePlusZ]
  rw [hlhs] at hev
  rw [hev]
  by_cases h : i = a
  · subst h; simp
  · have h1 : a - i ≠ 0 := by omega
    simp [h, h1]

private theorem conv_inv_ge (a b k : Nat) (hab : a < 2 * b) (hk : 2 * k ≤ a) :
    f2Sum (a - 2 * k + 1) (fun r => chooseMod2 (a + r) r && chooseMod2 (a + b - k) (a - 2 * k - r)) =
    chooseMod2 (b - k - 1) (a - 2 * k) := by
  have hpow : fps1Mul (fps1Pow invOnePlusZ (a + 1)) (fps1Pow onePlusZ (a + b - k)) =
      fps1Pow onePlusZ (b - k - 1) := by
    have hsplit : a + b - k = (a + 1) + (b - k - 1) := by omega
    rw [hsplit, fps1Pow_add onePlusZ (a + 1) (b - k - 1), ← fps1Mul_assoc, fps1Mul_comm (fps1Pow invOnePlusZ (a + 1)),
      fps1Pow_onePlusZ_inv_cancel, fps1Mul_one_left]
  have hev := congrFun hpow (a - 2 * k)
  rw [fps1Pow_onePlusZ] at hev
  have hlhs : fps1Mul (fps1Pow invOnePlusZ (a + 1)) (fps1Pow onePlusZ (a + b - k)) (a - 2 * k) =
      f2Sum (a - 2 * k + 1) (fun r => chooseMod2 (a + r) r && chooseMod2 (a + b - k) (a - 2 * k - r)) := by
    unfold fps1Mul
    refine f2Sum_congr fun r _ => ?_
    rw [fps1Pow_invOnePlusZ, fps1Pow_onePlusZ]
  rw [hlhs] at hev
  exact hev

/-! ## Section 3: Lucas's Theorem Modulo 2 & Powers of 2 -/

private theorem chooseMod2_two_mul (n k : Nat) :
    chooseMod2 (2 * n) k = if k % 2 = 0 then chooseMod2 n (k / 2) else false := by
  have h2 : 2 * n = n + n := by omega
  have h := congrFun (fps1Pow_add onePlusZ n n) k
  rw [← h2, fps1Pow_onePlusZ, fps1Mul_self] at h
  rw [h]
  by_cases hk : k % 2 = 0
  · simp [hk, fps1Pow_onePlusZ]
  · simp [hk]

private theorem chooseMod2_lucas2 (n k : Nat) :
    chooseMod2 n k = (chooseMod2 (n / 2) (k / 2) && chooseMod2 (n % 2) (k % 2)) := by
  by_cases hn : n % 2 = 0
  · have h2n : n = 2 * (n / 2) := by omega
    conv_lhs => rw [h2n]
    rw [chooseMod2_two_mul, hn]
    by_cases hk : k % 2 = 0
    · simp [hk, chooseMod2_zero_right]
    · have hk1 : k % 2 = 1 := by omega
      simp [hk1, chooseMod2]
  · have hn1 : n % 2 = 1 := by omega
    have h2n : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [h2n]
    rw [hn1]
    cases k with
    | zero =>
      simp [chooseMod2_zero_right]
    | succ k =>
      rw [chooseMod2_succ_succ, chooseMod2_two_mul, chooseMod2_two_mul]
      by_cases hk : (k + 1) % 2 = 0
      · have hk' : k % 2 ≠ 0 := by omega
        simp [hk, hk', chooseMod2_zero_right]
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have hk0 : k % 2 = 0 := by omega
        have hd : k / 2 = (k + 1) / 2 := by omega
        simp [hk1, hk0, hd, chooseMod2_self]

private theorem chooseMod2_lucas_pow2 (r n k : Nat) :
    chooseMod2 n k = (chooseMod2 (n / 2 ^ r) (k / 2 ^ r) && chooseMod2 (n % 2 ^ r) (k % 2 ^ r)) := by
  induction r generalizing n k with
  | zero =>
    simp [Nat.mod_one, chooseMod2]
  | succ r ih =>
    rw [chooseMod2_lucas2 n k, ih (n / 2) (k / 2)]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rw [Bool.and_assoc]
    congr 1
    have hmod_n : (n % 2 ^ (r + 1)) / 2 = (n / 2) % 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
      rw [this, Nat.mod_mul_right_div_self]
    have hmod_k : (k % 2 ^ (r + 1)) / 2 = (k / 2) % 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
      rw [this, Nat.mod_mul_right_div_self]
    have hrem_n : (n % 2 ^ (r + 1)) % 2 = n % 2 := by
      have : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
      rw [this, Nat.mod_mul_left_mod]
    have hrem_k : (k % 2 ^ (r + 1)) % 2 = k % 2 := by
      have : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
      rw [this, Nat.mod_mul_left_mod]
    conv_rhs => rw [chooseMod2_lucas2 (n % 2 ^ (r + 1)) (k % 2 ^ (r + 1)), hmod_n, hmod_k, hrem_n, hrem_k]

private theorem chooseMod2_pow2_sub_one (r m : Nat) (hm : m < 2 ^ r) :
    chooseMod2 (2 ^ r - 1) m = true := by
  induction r generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ r ih =>
    rw [chooseMod2_lucas2]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
    have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hdiv : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by omega
    have hmod : (2 ^ (r + 1) - 1) % 2 = 1 := by omega
    rw [hdiv, hmod, ih (m / 2) (by omega)]
    have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm2 with h | h <;> simp [h, chooseMod2]

private theorem chooseMod2_compl_false (r a b : Nat) (hab : a + b = 2 ^ r - 1) (hb : 0 < b) :
    chooseMod2 a b = false := by
  induction r generalizing a b with
  | zero =>
    simp at hab; omega
  | succ r ih =>
    rw [chooseMod2_lucas2]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := Nat.pow_succ'
    have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    by_cases ha : a % 2 = 0
    · have hb1 : b % 2 = 1 := by omega
      simp [ha, hb1, chooseMod2]
    · have ha1 : a % 2 = 1 := by omega
      have hb0 : b % 2 = 0 := by omega
      have hsum : a / 2 + b / 2 = 2 ^ r - 1 := by omega
      have hbpos : 0 < b / 2 := by omega
      rw [ih (a / 2) (b / 2) hsum hbpos]
      rfl

private theorem pow2_decomposition (d : Nat) (hd : 1 ≤ d) (hnot : ∀ r, d ≠ 2 ^ r) :
    ∃ r m, 0 < m ∧ m < 2 ^ r ∧ d = 2 ^ r + m := by
  have aux : ∀ k, d < 2 ^ k → ∃ r m, 0 < m ∧ m < 2 ^ r ∧ d = 2 ^ r + m := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk
      by_cases hlt : d < 2 ^ k
      · exact ih hlt
      · have hne : d ≠ 2 ^ k := hnot k
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        refine ⟨k, d - 2 ^ k, by omega, by omega, by omega⟩
  exact aux d Nat.lt_two_pow_self

/-! ## Section 4: 2-Variable Formal Power Series `FPS2` & Bullett–Macdonald Symmetry -/

private abbrev FPS2 := Nat → Nat → Bool

private def fps2One : FPS2 := fun a b => (a == 0) && (b == 0)

private def fps2Mul (f g : FPS2) : FPS2 :=
  fun a b =>
    f2Sum (a + 1) (fun i => f2Sum (b + 1) (fun j => f i j && g (a - i) (b - j)))

private def fps2Pow (f : FPS2) : Nat → FPS2
  | 0 => fps2One
  | n + 1 => fps2Mul (fps2Pow f n) f

private theorem fps2Mul_comm (f g : FPS2) : fps2Mul f g = fps2Mul g f := by
  funext a b
  unfold fps2Mul
  rw [f2Sum_reverse]
  refine f2Sum_congr fun i hi => ?_
  rw [f2Sum_reverse]
  refine f2Sum_congr fun j hj => ?_
  have h1 : a + 1 - 1 - i = a - i := by omega
  have h2 : b + 1 - 1 - j = b - j := by omega
  have h3 : a - (a - i) = i := by omega
  have h4 : b - (b - j) = j := by omega
  rw [h1, h2, h3, h4, Bool.and_comm]

private theorem fps2Mul_assoc (f g h : FPS2) :
    fps2Mul (fps2Mul f g) h = fps2Mul f (fps2Mul g h) := by
  funext a b
  unfold fps2Mul
  have hL : f2Sum (a + 1) (fun i => f2Sum (b + 1) (fun j =>
      f2Sum (i + 1) (fun p => f2Sum (j + 1) (fun q => f p q && g (i - p) (j - q))) &&
      h (a - i) (b - j))) =
      f2Sum (a + 1) (fun i => f2Sum (i + 1) (fun p =>
        f2Sum (b + 1) (fun j => f2Sum (j + 1) (fun q =>
          f p q && g (i - p) (j - q) && h (a - i) (b - j))))) := by
    refine f2Sum_congr fun i _ => ?_
    have h1 : f2Sum (b + 1) (fun j =>
        f2Sum (i + 1) (fun p => f2Sum (j + 1) (fun q => f p q && g (i - p) (j - q))) &&
        h (a - i) (b - j)) =
        f2Sum (b + 1) (fun j => f2Sum (i + 1) (fun p =>
          f2Sum (j + 1) (fun q => f p q && g (i - p) (j - q) && h (a - i) (b - j)))) := by
      refine f2Sum_congr fun j _ => ?_
      rw [← f2Sum_and_right]
      refine f2Sum_congr fun p _ => ?_
      rw [← f2Sum_and_right]
    rw [h1, f2Sum_comm]
  rw [hL, f2Sum_tri_swap]
  refine f2Sum_congr fun p hp => ?_
  have hinner : f2Sum (a - p + 1) (fun r =>
      f2Sum (b + 1) (fun j => f2Sum (j + 1) (fun q =>
        f p q && g (p + r - p) (j - q) && h (a - (p + r)) (b - j)))) =
      f2Sum (a - p + 1) (fun r =>
        f2Sum (b + 1) (fun q => f2Sum (b - q + 1) (fun s =>
          f p q && g r s && h (a - p - r) (b - q - s)))) := by
    refine f2Sum_congr fun r hr => ?_
    rw [f2Sum_tri_swap]
    refine f2Sum_congr fun q hq => ?_
    refine f2Sum_congr fun s hs => ?_
    have h1 : p + r - p = r := by omega
    have h2 : q + s - q = s := by omega
    have h3 : a - (p + r) = a - p - r := by omega
    have h4 : b - (q + s) = b - q - s := by omega
    rw [h1, h2, h3, h4]
  rw [hinner, f2Sum_comm]
  refine f2Sum_congr fun q hq => ?_
  rw [← f2Sum_and_left]
  refine f2Sum_congr fun r hr => ?_
  rw [← f2Sum_and_left]
  refine f2Sum_congr fun s hs => ?_
  rw [Bool.and_assoc]

private theorem fps2Pow_symm {f : FPS2} (hsym : ∀ a b, f a b = f b a) (m a b : Nat) :
    fps2Pow f m a b = fps2Pow f m b a := by
  induction m generalizing a b with
  | zero =>
    unfold fps2Pow fps2One
    rw [Bool.and_comm]
  | succ m ih =>
    unfold fps2Pow fps2Mul
    rw [f2Sum_comm]
    refine f2Sum_congr fun j hj => ?_
    refine f2Sum_congr fun i hi => ?_
    rw [ih i j, hsym (a - i) (b - j)]

/-- The Bullett–Macdonald symmetric polynomial `P(s, t) = 1 + s^2 + s*t + t^2 + s^4*t^2 + s^2*t^4`. -/
private def bmPoly : FPS2 :=
  fun a b =>
    ((a == 0) && (b == 0)) || ((a == 2) && (b == 0)) || ((a == 1) && (b == 1)) ||
    ((a == 0) && (b == 2)) || ((a == 4) && (b == 2)) || ((a == 2) && (b == 4))

private theorem bmPoly_symm (a b : Nat) : bmPoly a b = bmPoly b a := by
  unfold bmPoly
  rcases a with _ | _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | _ | b <;> rfl

private def onePlusU : FPS2 :=
  fun a b => ((a == 0) && (b == 0)) || ((a == 2) && (b == 0)) || ((a == 1) && (b == 1))

private def onePlusVOnePlusU : FPS2 :=
  fun a b => ((a == 0) && (b == 0)) || ((a == 0) && (b == 2)) ||
             ((a == 2) && (b == 2)) || ((a == 1) && (b == 3))

private theorem fps2Mul_onePlusU_eval (f : FPS2) (a b : Nat) :
    fps2Mul f onePlusU a b =
    xor (f a b)
      (xor (if 1 ≤ a ∧ 1 ≤ b then f (a - 1) (b - 1) else false)
           (if 2 ≤ a then f (a - 2) b else false)) := by
  rw [fps2Mul_comm]
  unfold fps2Mul onePlusU
  have hstep : ∀ i, i < a + 1 →
      f2Sum (b + 1) (fun j => (((i == 0) && (j == 0)) || ((i == 2) && (j == 0)) || ((i == 1) && (j == 1))) &&
        f (a - i) (b - j)) =
      if i = 0 then f a b
      else if i = 1 then (if 1 ≤ b then f (a - 1) (b - 1) else false)
      else if i = 2 then f (a - 2) b
      else false := by
    intro i _
    by_cases hi0 : i = 0
    · subst hi0
      rw [f2Sum_single (k := 0) (by omega)]
      · simp
      · intro j _ hne; simp [hne]
    · by_cases hi1 : i = 1
      · subst hi1
        by_cases hb1 : 1 ≤ b
        · rw [f2Sum_single (k := 1) (by omega)]
          · simp [hb1]
          · intro j _ hne; simp [hne]
        · simp only [hi0, ite_false, ite_true, hb1]
          refine f2Sum_zero_all fun j hj => ?_
          have : j ≠ 1 := by omega
          simp [this]
      · by_cases hi2 : i = 2
        · subst hi2
          rw [f2Sum_single (k := 0) (by omega)]
          · simp
          · intro j _ hne; simp [hne]
        · simp only [hi0, hi1, hi2, ite_false]
          refine f2Sum_zero_all fun j _ => ?_
          simp [hi0, hi1, hi2]
  rw [f2Sum_congr hstep]
  rcases a with _ | _ | a
  · simp [f2Sum]
  · simp [f2Sum]
  · rw [f2Sum_succ_shift, f2Sum_succ_shift, f2Sum_succ_shift]
    have hz : f2Sum a (fun i =>
        if i + 1 + 1 + 1 = 0 then f (a + 2) b
        else if i + 1 + 1 + 1 = 1 then (if 1 ≤ b then f (a + 2 - 1) (b - 1) else false)
        else if i + 1 + 1 + 1 = 2 then f (a + 2 - 2) b
        else false) = false := by
      refine f2Sum_zero_all fun i _ => ?_
      have h2 : i + 1 + 1 + 1 ≠ 2 := by omega
      simp [h2]
    rw [hz]
    simp

private theorem fps2Mul_onePlusVOnePlusU_eval (f : FPS2) (a b : Nat) :
    fps2Mul f onePlusVOnePlusU a b =
    xor (f a b) (if 2 ≤ b then fps2Mul f onePlusU a (b - 2) else false) := by
  rw [fps2Mul_onePlusU_eval]
  rw [fps2Mul_comm]
  unfold fps2Mul onePlusVOnePlusU
  have hstep : ∀ i, i < a + 1 →
      f2Sum (b + 1) (fun j =>
        (((i == 0) && (j == 0)) || ((i == 0) && (j == 2)) ||
         ((i == 2) && (j == 2)) || ((i == 1) && (j == 3))) &&
        f (a - i) (b - j)) =
      if i = 0 then xor (f a b) (if 2 ≤ b then f a (b - 2) else false)
      else if i = 1 then (if 3 ≤ b then f (a - 1) (b - 3) else false)
      else if i = 2 then (if 2 ≤ b then f (a - 2) (b - 2) else false)
      else false := by
    intro i _
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ite_true]
      by_cases hb2 : 2 ≤ b
      · have hsplit : b + 1 = (b - 2) + 3 := by omega
        rw [hsplit, f2Sum_succ_shift, f2Sum_succ_shift, f2Sum_succ_shift]
        have hz : f2Sum (b - 2) (fun j =>
            (((0 == 0) && (j + 1 + 1 + 1 == 0)) || ((0 == 0) && (j + 1 + 1 + 1 == 2)) ||
             ((0 == 2) && (j + 1 + 1 + 1 == 2)) || ((0 == 1) && (j + 1 + 1 + 1 == 3))) &&
            f (a - 0) (b - (j + 1 + 1 + 1))) = false := by
          refine f2Sum_zero_all fun j _ => ?_
          simp
        rw [hz]
        simp [hb2]
      · simp only [hb2, ite_false]
        rw [f2Sum_single (k := 0) (by omega)]
        · simp
        · intro j hj hne
          have h2 : j ≠ 2 := by omega
          simp [hne, h2]
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [hi0, ite_false, ite_true]
        by_cases hb3 : 3 ≤ b
        · rw [f2Sum_single (k := 3) (by omega)]
          · simp [hb3]
          · intro j _ hne; simp [hne]
        · simp only [hb3, ite_false]
          refine f2Sum_zero_all fun j hj => ?_
          have : j ≠ 3 := by omega
          simp [this]
      · by_cases hi2 : i = 2
        · subst hi2
          simp only [hi0, hi1, ite_false, ite_true]
          by_cases hb2 : 2 ≤ b
          · rw [f2Sum_single (k := 2) (by omega)]
            · simp [hb2]
            · intro j _ hne; simp [hne]
          · simp only [hb2, ite_false]
            refine f2Sum_zero_all fun j hj => ?_
            have : j ≠ 2 := by omega
            simp [this]
        · simp only [hi0, hi1, hi2, ite_false]
          refine f2Sum_zero_all fun j _ => ?_
          simp [hi0, hi1, hi2]
  rw [f2Sum_congr hstep]
  rcases a with _ | _ | a
  · simp only [f2Sum]
    by_cases hb2 : 2 ≤ b
    · simp [hb2]
    · simp [hb2]
  · simp only [f2Sum]
    by_cases hb2 : 2 ≤ b
    · by_cases hb3 : 3 ≤ b
      · have h1 : 1 ≤ b - 2 := by omega
        have hsub : b - 2 - 1 = b - 3 := by omega
        simp only [hb2, hb3, h1, hsub, ite_true]
        cases f 1 b <;> cases f 1 (b - 2) <;> cases f 0 (b - 3) <;> rfl
      · have h1 : ¬ (1 ≤ b - 2) := by omega
        simp [hb2, hb3, h1]
    · have hb3 : ¬ (3 ≤ b) := by omega
      simp [hb2, hb3]
  · rw [f2Sum_succ_shift, f2Sum_succ_shift, f2Sum_succ_shift]
    have hz : f2Sum a (fun i =>
        if i + 1 + 1 + 1 = 0 then xor (f (a + 2) b) (if 2 ≤ b then f (a + 2) (b - 2) else false)
        else if i + 1 + 1 + 1 = 1 then (if 3 ≤ b then f (a + 2 - 1) (b - 3) else false)
        else if i + 1 + 1 + 1 = 2 then (if 2 ≤ b then f (a + 2 - 2) (b - 2) else false)
        else false) = false := by
      refine f2Sum_zero_all fun i _ => ?_
      have h2 : i + 1 + 1 + 1 ≠ 2 := by omega
      simp [h2]
    rw [hz]
    by_cases hb2 : 2 ≤ b
    · by_cases hb3 : 3 ≤ b
      · have h1b : 1 ≤ b - 2 := by omega
        have hsub : b - 2 - 1 = b - 3 := by omega
        simp [hb2, hb3, h1b, hsub]
      · have h1b : ¬ (1 ≤ b - 2) := by omega
        simp [hb2, hb3, h1b]
    · have hb3 : ¬ (3 ≤ b) := by omega
      simp [hb2, hb3]

private theorem bmPoly_eq_mul : bmPoly = fps2Mul onePlusU onePlusVOnePlusU := by
  funext a b
  rw [fps2Mul_comm, fps2Mul_onePlusU_eval]
  rcases a with _ | _ | _ | _ | _ | a <;>
    rcases b with _ | _ | _ | _ | _ | b <;>
    simp [bmPoly, onePlusVOnePlusU]

private def bmGen (g : Nat → Bool) (k : Nat) : FPS2 :=
  fun a b =>
    if (a + b) % 2 = 0 then
      f2Sum ((a + b) / 2 + 1) (fun i =>
        if i ≤ a then
          chooseMod2 i (a - i) && g ((a + b) / 2 - i) && chooseMod2 (k + ((a + b) / 2 - i)) i
        else false)
    else false

private theorem bmGen_mul_onePlusU (g : Nat → Bool) (k a b : Nat) :
    fps2Mul (bmGen g k) onePlusU a b = bmGen g (k + 1) a b := by
  rw [fps2Mul_onePlusU_eval]
  by_cases hev : (a + b) % 2 = 0
  · let N := (a + b) / 2
    have h0 : bmGen g k a b =
        f2Sum (N + 1) (fun i =>
          if i ≤ a then
            chooseMod2 i (a - i) && g (N - i) && chooseMod2 (k + (N - i)) i
          else false) := by
      simp [bmGen, hev, N]
    have h1 : (if 1 ≤ a ∧ 1 ≤ b then bmGen g k (a - 1) (b - 1) else false) =
        f2Sum (N + 1) (fun i =>
          if 1 ≤ i ∧ i ≤ a then
            chooseMod2 (i - 1) (a - i) && g (N - i) && chooseMod2 (k + (N - i)) (i - 1)
          else false) := by
      by_cases hab : 1 ≤ a ∧ 1 ≤ b
      · have hpar : (a - 1 + (b - 1)) % 2 = 0 := by omega
        have hdiv : (a - 1 + (b - 1)) / 2 = N - 1 := by omega
        have hN : 1 ≤ N := by omega
        simp only [hab, ite_true, bmGen, hpar, hdiv]
        have hN1 : N + 1 = (N - 1 + 1) + 1 := by omega
        conv_rhs => rw [hN1, f2Sum_succ_shift]
        have h10 : ¬ (1 ≤ 0) := by omega
        simp only [h10, false_and, ite_false, Bool.false_xor]
        refine f2Sum_congr fun i _ => ?_
        have hle1 : 1 ≤ i + 1 := by omega
        have hsub1 : i + 1 - 1 = i := by omega
        have hsub2 : a - 1 - i = a - (i + 1) := by omega
        have hsub3 : N - 1 - i = N - (i + 1) := by omega
        by_cases hia : i ≤ a - 1
        · have hia' : i + 1 ≤ a := by omega
          simp [hia, hia', hle1, hsub1, hsub2, hsub3]
        · have hia' : ¬ (i + 1 ≤ a) := by omega
          simp [hia, hia']
      · simp only [hab, ite_false]
        symm
        refine f2Sum_zero_all fun i hi => ?_
        by_cases hc : 1 ≤ i ∧ i ≤ a
        · have hb0 : b = 0 := by omega
          have hlt : i - 1 < a - i := by omega
          simp [hc, chooseMod2_eq_false_of_lt hlt]
        · simp [hc]
    have h2 : (if 2 ≤ a then bmGen g k (a - 2) b else false) =
        f2Sum (N + 1) (fun i =>
          if 1 ≤ i ∧ i < a then
            chooseMod2 (i - 1) (a - i - 1) && g (N - i) && chooseMod2 (k + (N - i)) (i - 1)
          else false) := by
      by_cases ha2 : 2 ≤ a
      · have hpar : (a - 2 + b) % 2 = 0 := by omega
        have hdiv : (a - 2 + b) / 2 = N - 1 := by omega
        have hN : 1 ≤ N := by omega
        simp only [ha2, ite_true, bmGen, hpar, hdiv]
        have hN1 : N + 1 = (N - 1 + 1) + 1 := by omega
        conv_rhs => rw [hN1, f2Sum_succ_shift]
        have h10 : ¬ (1 ≤ 0) := by omega
        simp only [h10, false_and, ite_false, Bool.false_xor]
        refine f2Sum_congr fun i _ => ?_
        have hle1 : 1 ≤ i + 1 := by omega
        have hsub1 : i + 1 - 1 = i := by omega
        have hsub2 : a - 2 - i = a - (i + 1) - 1 := by omega
        have hsub3 : N - 1 - i = N - (i + 1) := by omega
        by_cases hia : i ≤ a - 2
        · have hia' : i + 1 < a := by omega
          simp [hia, hia', hle1, hsub1, hsub2, hsub3]
        · have hia' : ¬ (i + 1 < a) := by omega
          simp [hia, hia']
      · simp only [ha2, ite_false]
        symm
        refine f2Sum_zero_all fun i _ => ?_
        have : ¬ (1 ≤ i ∧ i < a) := by omega
        simp [this]
    rw [h0, h1, h2, ← f2Sum_xor, ← f2Sum_xor]
    simp only [bmGen, hev, ite_true]
    refine f2Sum_congr fun i hi => ?_
    by_cases hi0 : i = 0
    · subst hi0
      have h10 : ¬ (1 ≤ 0) := by omega
      simp only [Nat.zero_le, h10, false_and, ite_true, ite_false,
        chooseMod2_zero_right, Bool.and_true]
      cases (chooseMod2 0 (a - 0) && g (N - 0)) <;> rfl
    · have hi1 : 1 ≤ i := by omega
      by_cases hia : i ≤ a
      · have h12 : xor (chooseMod2 (i - 1) (a - i) && g (N - i) && chooseMod2 (k + (N - i)) (i - 1))
            (if 1 ≤ i ∧ i < a then chooseMod2 (i - 1) (a - i - 1) && g (N - i) && chooseMod2 (k + (N - i)) (i - 1) else false) =
            (chooseMod2 i (a - i) && g (N - i) && chooseMod2 (k + (N - i)) (i - 1)) := by
          by_cases hlt : i < a
          · simp only [hi1, hlt, and_self, ite_true]
            rw [← and_xor_right, ← and_xor_right]
            have hi_eq : i = (i - 1) + 1 := by omega
            have ha_eq : a - i = (a - i - 1) + 1 := by omega
            have hpasC : chooseMod2 i (a - i) =
                xor (chooseMod2 (i - 1) (a - i)) (chooseMod2 (i - 1) (a - i - 1)) := by
              have hcc := chooseMod2_succ_succ (i - 1) (a - i - 1)
              rw [← hi_eq, ← ha_eq] at hcc
              rw [hcc, xor_comm_b]
            rw [hpasC]
          · have heq : a - i = 0 := by omega
            simp only [hi1, hlt, and_false, ite_false, heq, chooseMod2_zero_right, Bool.xor_false]
        rw [if_pos hia, if_pos ⟨hi1, hia⟩, h12, ← and_xor_left]
        have hi_eq : i = (i - 1) + 1 := by omega
        have hk_eq : k + 1 + (N - i) = (k + (N - i)) + 1 := by omega
        have hpas : chooseMod2 (k + 1 + (N - i)) i =
            xor (chooseMod2 (k + (N - i)) i) (chooseMod2 (k + (N - i)) (i - 1)) := by
          have hcc := chooseMod2_succ_succ (k + (N - i)) (i - 1)
          rw [← hk_eq, ← hi_eq] at hcc
          rw [hcc, xor_comm_b]
        rw [show (a + b) / 2 = N from rfl, if_pos hia, hpas]
      · have hlt : ¬ (i < a) := by omega
        simp [hia, hlt]
  · have h1 : (if 1 ≤ a ∧ 1 ≤ b then bmGen g k (a - 1) (b - 1) else false) = false := by
      by_cases hab : 1 ≤ a ∧ 1 ≤ b
      · have : (a - 1 + (b - 1)) % 2 ≠ 0 := by omega
        simp [hab, bmGen, this]
      · simp [hab]
    have h2 : (if 2 ≤ a then bmGen g k (a - 2) b else false) = false := by
      by_cases ha2 : 2 ≤ a
      · have : (a - 2 + b) % 2 ≠ 0 := by omega
        simp [ha2, bmGen, this]
      · simp [ha2]
    rw [h1, h2]
    simp [bmGen, hev]

private theorem fps2Pow_bmPoly (m a b : Nat) :
    fps2Pow bmPoly m a b = bmGen (chooseMod2 m) m a b := by
  induction m generalizing a b with
  | zero =>
    unfold fps2Pow fps2One bmGen
    by_cases h00 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h00; rfl
    · by_cases hev : (a + b) % 2 = 0
      · simp only [hev, ite_true]
        have hlhs : ((a == 0) && (b == 0)) = false := by
          by_cases ha : a = 0
          · have hb : b ≠ 0 := by omega
            simp [ha, hb]
          · simp [ha]
        rw [hlhs]
        symm
        refine f2Sum_zero_all fun i hi => ?_
        by_cases hia : i ≤ a
        · simp only [hia, ite_true]
          by_cases hi0 : i = 0
          · subst hi0
            by_cases ha0 : a = 0
            · subst ha0
              have hbpos : 0 < b / 2 := by omega
              simp [chooseMod2_eq_false_of_lt hbpos]
            · have ha0' : 0 < a := by omega
              simp [chooseMod2_eq_false_of_lt ha0']
          · have hpos : 0 < (a + b) / 2 - i ∨ (a + b) / 2 - i = 0 := by omega
            rcases hpos with h | h
            · simp [chooseMod2_eq_false_of_lt h]
            · have : 0 < i := by omega
              simp [h, chooseMod2_eq_false_of_lt this]
        · simp [hia]
      · have hlhs : ((a == 0) && (b == 0)) = false := by
          by_cases ha : a = 0
          · have hb : b ≠ 0 := by omega
            simp [ha, hb]
          · simp [ha]
        simp [hlhs, hev]
  | succ m ih =>
    have hpow : fps2Pow bmPoly (m + 1) =
        fps2Mul (fps2Mul (bmGen (chooseMod2 m) m) onePlusU) onePlusVOnePlusU := by
      unfold fps2Pow
      have hih : fps2Pow bmPoly m = bmGen (chooseMod2 m) m := by
        funext x y; exact ih x y
      rw [hih, bmPoly_eq_mul, fps2Mul_assoc]
    rw [hpow]
    have hmid : fps2Mul (bmGen (chooseMod2 m) m) onePlusU = bmGen (chooseMod2 m) (m + 1) := by
      funext x y; exact bmGen_mul_onePlusU (chooseMod2 m) m x y
    rw [hmid, fps2Mul_onePlusVOnePlusU_eval]
    have hmid2 : ∀ x y, fps2Mul (bmGen (chooseMod2 m) (m + 1)) onePlusU x y =
        bmGen (chooseMod2 m) (m + 2) x y :=
      fun x y => bmGen_mul_onePlusU (chooseMod2 m) (m + 1) x y
    rw [hmid2]
    by_cases hev : (a + b) % 2 = 0
    · let N := (a + b) / 2
      have hA : bmGen (chooseMod2 m) (m + 1) a b =
          f2Sum (N + 1) (fun i =>
            if i ≤ a then
              chooseMod2 i (a - i) && chooseMod2 m (N - i) && chooseMod2 (m + 1 + (N - i)) i
            else false) := by
        simp [bmGen, hev, N]
      have hB : (if 2 ≤ b then bmGen (chooseMod2 m) (m + 2) a (b - 2) else false) =
          f2Sum (N + 1) (fun i =>
            if i ≤ a ∧ i < N then
              chooseMod2 i (a - i) && chooseMod2 m (N - i - 1) && chooseMod2 (m + 1 + (N - i)) i
            else false) := by
        by_cases hb2 : 2 ≤ b
        · have hpar : (a + (b - 2)) % 2 = 0 := by omega
          have hdiv : (a + (b - 2)) / 2 = N - 1 := by omega
          have hN : 1 ≤ N := by omega
          simp only [hb2, ite_true, bmGen, hpar, hdiv]
          have hN1 : N + 1 = (N - 1 + 1) + 1 := by omega
          conv_rhs => rw [hN1, f2Sum]
          have hlast : ¬ (N - 1 + 1 < N) := by omega
          simp only [hlast, and_false, ite_false]
          change f2Sum (N - 1 + 1) _ = xor (f2Sum (N - 1 + 1) _) false
          rw [Bool.xor_false]
          refine f2Sum_congr fun i hi => ?_
          have hlt : i < N := by omega
          have hsub : N - 1 - i = N - i - 1 := by omega
          have hadd : m + 2 + (N - i - 1) = m + 1 + (N - i) := by omega
          simp [hlt, hsub, hadd]
        · simp only [hb2, ite_false]
          symm
          refine f2Sum_zero_all fun i hi => ?_
          by_cases hc : i ≤ a ∧ i < N
          · have hlt : i < a - i := by omega
            simp [hc, chooseMod2_eq_false_of_lt hlt]
          · simp [hc]
      rw [hA, hB, ← f2Sum_xor]
      simp only [bmGen, hev, ite_true]
      refine f2Sum_congr fun i hi => ?_
      by_cases hia : i ≤ a
      · by_cases hlt : i < N
        · simp only [hia, hlt, and_self, ite_true]
          rw [← and_xor_right, ← and_xor_left]
          have hsub : N - i = (N - i - 1) + 1 := by omega
          have hpas : chooseMod2 (m + 1) (N - i) =
              xor (chooseMod2 m (N - i)) (chooseMod2 m (N - i - 1)) := by
            have hcc := chooseMod2_succ_succ m (N - i - 1)
            rw [← hsub] at hcc
            rw [hcc, xor_comm_b]
          rw [show (a + b) / 2 = N from rfl, hpas]
        · have heq : N - i = 0 := by omega
          simp only [hia, hlt, and_false, ite_true, ite_false]
          rw [show (a + b) / 2 = N from rfl, heq, chooseMod2_zero_right, chooseMod2_zero_right, Bool.xor_false]
      · simp [hia]
    · simp only [bmGen, hev, ite_false]
      by_cases hb2 : 2 ≤ b
      · have hpar : (a + (b - 2)) % 2 ≠ 0 := by omega
        simp [hb2, hpar]
      · simp [hb2]

private theorem bm_palindrome (m N A : Nat) (hA : A ≤ 2 * N) :
    f2Sum (N + 1) (fun i =>
      if i ≤ A then
        chooseMod2 i (A - i) && chooseMod2 m (N - i) && chooseMod2 (m + (N - i)) i
      else false) =
    f2Sum (N + 1) (fun k =>
      if 2 * k ≤ A then
        chooseMod2 (N - k) (A - 2 * k) && chooseMod2 m k && chooseMod2 (m + k) (N - k)
      else false) := by
  have hsym := fps2Pow_symm bmPoly_symm m A (2 * N - A)
  rw [fps2Pow_bmPoly, fps2Pow_bmPoly] at hsym
  have hev1 : (A + (2 * N - A)) % 2 = 0 := by omega
  have hev2 : (2 * N - A + A) % 2 = 0 := by omega
  have hdiv1 : (A + (2 * N - A)) / 2 = N := by omega
  have hdiv2 : (2 * N - A + A) / 2 = N := by omega
  simp only [bmGen, hev1, hev2, hdiv1, hdiv2, ite_true] at hsym
  rw [hsym, f2Sum_reverse]
  refine f2Sum_congr fun k hk => ?_
  have hsub : N + 1 - 1 - k = N - k := by omega
  have hsub2 : N - (N - k) = k := by omega
  rw [hsub, hsub2]
  by_cases h2k : 2 * k ≤ A
  · by_cases htop : A - 2 * k ≤ N - k
    · have hle : N - k ≤ 2 * N - A := by omega
      have hsymC : Nat.choose (N - k) (2 * N - A - (N - k)) = Nat.choose (N - k) (A - 2 * k) := by
        have := Nat.choose_symm (n := N - k) (k := A - 2 * k) htop
        have heq : N - k - (A - 2 * k) = 2 * N - A - (N - k) := by omega
        rw [heq] at this
        exact this
      simp only [h2k, hle, ite_true, chooseMod2, hsymC]
    · have hgt1 : N - k < A - 2 * k := by omega
      have hgt2 : ¬ (N - k ≤ 2 * N - A) := by omega
      simp [h2k, hgt2, chooseMod2_eq_false_of_lt hgt1]
  · by_cases hle : N - k ≤ 2 * N - A
    · have hgt : N - k < 2 * N - A - (N - k) := by omega
      simp [h2k, hle, chooseMod2_eq_false_of_lt hgt]
    · simp [h2k, hle]

/-- The base (`d = 1`) Adem relation on `F_2[x]`:
for `0 < a < 2b`, `C(m, b) C(m + b, a) ≡ ∑_{k=0}^{a/2} C(b - k - 1, a - 2k) C(m, k) C(m + k, a + b - k) (mod 2)`. -/
private theorem adem_base (a b m : Nat) (hab : a < 2 * b) :
    (chooseMod2 m b && chooseMod2 (m + b) a) =
    f2Sum (a / 2 + 1) (fun k =>
      chooseMod2 (b - k - 1) (a - 2 * k) && chooseMod2 m k && chooseMod2 (m + k) (a + b - k)) := by
  let N := a + b
  let f : Nat → Bool := fun i => chooseMod2 m (N - i) && chooseMod2 (m + (N - i)) i
  have hsum_eq :
      f2Sum (a + 1) (fun r =>
        chooseMod2 (a + r) r &&
        f2Sum (N + 1) (fun i => if i ≤ a - r then chooseMod2 i (a - r - i) && f i else false)) =
      f2Sum (a + 1) (fun r =>
        chooseMod2 (a + r) r &&
        f2Sum (N + 1) (fun k => if 2 * k ≤ a - r then chooseMod2 (N - k) (a - r - 2 * k) && f (N - k) else false)) := by
    refine f2Sum_congr fun r hr => ?_
    congr 1
    have hpal := bm_palindrome m N (a - r) (by omega)
    have hf : ∀ k, k < N + 1 →
        (chooseMod2 m k && chooseMod2 (m + k) (N - k)) = f (N - k) := by
      intro k hk
      simp only [f]
      have : N - (N - k) = k := by omega
      rw [this]
    have hL : f2Sum (N + 1) (fun i => if i ≤ a - r then chooseMod2 i (a - r - i) && f i else false) =
        f2Sum (N + 1) (fun i =>
          if i ≤ a - r then
            chooseMod2 i (a - r - i) && chooseMod2 m (N - i) && chooseMod2 (m + (N - i)) i
          else false) := by
      refine f2Sum_congr fun i _ => ?_
      by_cases h : i ≤ a - r <;> simp [h, f, Bool.and_assoc]
    rw [hL, hpal]
    refine f2Sum_congr fun k hk => ?_
    by_cases h2k : 2 * k ≤ a - r
    · simp only [h2k, ite_true, Bool.and_assoc, hf k hk]
    · simp [h2k]
  have hLHS :
      f2Sum (a + 1) (fun r =>
        chooseMod2 (a + r) r &&
        f2Sum (N + 1) (fun i => if i ≤ a - r then chooseMod2 i (a - r - i) && f i else false)) = f a := by
    have h1 : f2Sum (a + 1) (fun r =>
        chooseMod2 (a + r) r &&
        f2Sum (N + 1) (fun i => if i ≤ a - r then chooseMod2 i (a - r - i) && f i else false)) =
        f2Sum (a + 1) (fun r =>
          f2Sum (N + 1) (fun i => if i ≤ a - r then chooseMod2 (a + r) r && chooseMod2 i (a - r - i) && f i else false)) := by
      refine f2Sum_congr fun r _ => ?_
      rw [← f2Sum_and_left]
      refine f2Sum_congr fun i _ => ?_
      by_cases h : i ≤ a - r <;> simp [h, Bool.and_assoc]
    rw [h1, f2Sum_comm]
    rw [f2Sum_single (k := a) (by omega)]
    · rw [f2Sum_single (k := 0) (by omega)]
      · simp [chooseMod2_zero_right]
      · intro r hr hne
        have : ¬ (a ≤ a - r) := by omega
        simp [this]
    · intro i hi hne
      by_cases hia : i ≤ a
      · have htr : f2Sum (a + 1) (fun r =>
            if i ≤ a - r then chooseMod2 (a + r) r && chooseMod2 i (a - r - i) && f i else false) =
            f2Sum (a - i + 1) (fun r =>
              chooseMod2 (a + r) r && chooseMod2 i (a - i - r) && f i) := by
          rw [← f2Sum_extend (n := a - i + 1) (m := a + 1) (by omega)]
          · refine f2Sum_congr fun r hr => ?_
            have hle : i ≤ a - r := by omega
            have hsub : a - r - i = a - i - r := by omega
            simp [hle, hsub]
          · intro r hr1 hr2
            have hle : ¬ (i ≤ a - r) := by omega
            simp [hle]
        rw [htr, f2Sum_and_right, conv_inv_le a i hia]
        simp [hne]
      · refine f2Sum_zero_all fun r _ => ?_
        have : ¬ (i ≤ a - r) := by omega
        simp [this]
  have hRHS :
      f2Sum (a + 1) (fun r =>
        chooseMod2 (a + r) r &&
        f2Sum (N + 1) (fun k => if 2 * k ≤ a - r then chooseMod2 (N - k) (a - r - 2 * k) && f (N - k) else false)) =
      f2Sum (a / 2 + 1) (fun k => chooseMod2 (b - k - 1) (a - 2 * k) && f (N - k)) := by
    have h1 : f2Sum (a + 1) (fun r =>
        chooseMod2 (a + r) r &&
        f2Sum (N + 1) (fun k => if 2 * k ≤ a - r then chooseMod2 (N - k) (a - r - 2 * k) && f (N - k) else false)) =
        f2Sum (a + 1) (fun r =>
          f2Sum (N + 1) (fun k => if 2 * k ≤ a - r then chooseMod2 (a + r) r && chooseMod2 (N - k) (a - r - 2 * k) && f (N - k) else false)) := by
      refine f2Sum_congr fun r _ => ?_
      rw [← f2Sum_and_left]
      refine f2Sum_congr fun k _ => ?_
      by_cases h : 2 * k ≤ a - r <;> simp [h, Bool.and_assoc]
    rw [h1, f2Sum_comm]
    rw [← f2Sum_extend (n := a / 2 + 1) (m := N + 1) (by omega)]
    · refine f2Sum_congr fun k hk => ?_
      have hk2 : 2 * k ≤ a := by omega
      have htr : f2Sum (a + 1) (fun r =>
          if 2 * k ≤ a - r then chooseMod2 (a + r) r && chooseMod2 (N - k) (a - r - 2 * k) && f (N - k) else false) =
          f2Sum (a - 2 * k + 1) (fun r =>
            chooseMod2 (a + r) r && chooseMod2 (N - k) (a - 2 * k - r) && f (N - k)) := by
        rw [← f2Sum_extend (n := a - 2 * k + 1) (m := a + 1) (by omega)]
        · refine f2Sum_congr fun r hr => ?_
          have hle : 2 * k ≤ a - r := by omega
          have hsub : a - r - 2 * k = a - 2 * k - r := by omega
          simp [hle, hsub]
        · intro r hr1 hr2
          have hle : ¬ (2 * k ≤ a - r) := by omega
          simp [hle]
      rw [htr, f2Sum_and_right, conv_inv_ge a b k hab hk2]
    · intro k hk1 _
      refine f2Sum_zero_all fun r _ => ?_
      have : ¬ (2 * k ≤ a - r) := by omega
      simp [this]
  rw [hLHS, hRHS] at hsum_eq
  have hfa : f a = (chooseMod2 m b && chooseMod2 (m + b) a) := by
    simp only [f, N]
    have : a + b - a = b := by omega
    rw [this]
  rw [hfa] at hsum_eq
  rw [hsum_eq]
  refine f2Sum_congr fun k hk => ?_
  simp only [f, N]
  have : a + b - (a + b - k) = k := by omega
  rw [this, Bool.and_assoc]

/-! ## Section 5: Part 1 — Characterization of `UnstableSteenrodPoly d` -/

private def mkSteenrodPow2 (r : Nat) : UnstableSteenrodPoly (2 ^ r) where
  sq i m := if 2 ^ r ∣ i then chooseMod2 m (i / 2 ^ r) else false
  sq_vanish_not_dvd i m h := by simp [h]
  sq_zero m := by simp [chooseMod2_zero_right]
  sq_top m := by
    have hd : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hdvd : 2 ^ r ∣ m * 2 ^ r := Nat.dvd_mul_left (2 ^ r) m
    rw [if_pos hdvd, Nat.mul_div_cancel m (by omega), chooseMod2_self]
  sq_excess i m hlt := by
    by_cases hdvd : 2 ^ r ∣ i
    · have hd : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      obtain ⟨q, rfl⟩ := hdvd
      have hq : m < q := by
        rcases Nat.lt_or_ge m q with h | h
        · exact h
        · have : 2 ^ r * q ≤ m * 2 ^ r := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_right (2 ^ r) h
          omega
      rw [if_pos (Nat.dvd_mul_right (2 ^ r) q), Nat.mul_div_cancel_left q (by omega)]
      exact chooseMod2_eq_false_of_lt hq
    · simp [hdvd]
  cartan k m1 m2 := by
    have hd : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    by_cases hdvd : 2 ^ r ∣ k
    · obtain ⟨q, rfl⟩ := hdvd
      rw [if_pos (Nat.dvd_mul_right (2 ^ r) q), Nat.mul_div_cancel_left q (by omega)]
      have hcomm : 2 ^ r * q = q * 2 ^ r := Nat.mul_comm _ _
      rw [hcomm, f2Sum_mul_step (2 ^ r) q hd]
      · rw [chooseMod2_vandermonde]
        refine f2Sum_congr fun j hj => ?_
        have h1 : 2 ^ r ∣ j * 2 ^ r := Nat.dvd_mul_left (2 ^ r) j
        have hsub : q * 2 ^ r - j * 2 ^ r = (q - j) * 2 ^ r := (Nat.sub_mul q j (2 ^ r)).symm
        have h2 : 2 ^ r ∣ (q - j) * 2 ^ r := Nat.dvd_mul_left (2 ^ r) (q - j)
        rw [if_pos h1, hsub, if_pos h2, Nat.mul_div_cancel j (by omega),
          Nat.mul_div_cancel (q - j) (by omega)]
      · intro i hi
        simp [hi]
    · rw [if_neg hdvd]
      symm
      refine f2Sum_zero_all fun i hi => ?_
      by_cases h1 : 2 ^ r ∣ i
      · have h2 : ¬ (2 ^ r ∣ k - i) := by
          intro h2
          have : k = i + (k - i) := by omega
          rw [this] at hdvd
          exact hdvd (Nat.dvd_add h1 h2)
        simp [h2]
      · simp [h1]
  adem a b m ha hab := by
    let d := 2 ^ r
    have hd : 1 ≤ d := Nat.one_le_pow r 2 (by omega)
    by_cases hab_dvd : d ∣ a + b
    · by_cases hb_dvd : d ∣ b
      · have ha_dvd : d ∣ a := (Nat.dvd_add_left hb_dvd).mp hab_dvd
        obtain ⟨q, hq⟩ := hb_dvd
        obtain ⟨p, hp⟩ := ha_dvd
        have hlt : p < 2 * q := by
          have : d * p < d * (2 * q) := by
            have : 2 * (d * q) = d * (2 * q) := by rw [Nat.mul_left_comm]
            omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hLHS : ((if d ∣ b then chooseMod2 m (b / d) else false) &&
            (if d ∣ a then chooseMod2 (m + b / d) (a / d) else false)) =
            (chooseMod2 m q && chooseMod2 (m + q) p) := by
          rw [if_pos ⟨q, hq⟩, if_pos ⟨p, hp⟩, hq, hp,
            Nat.mul_div_cancel_left q (by omega), Nat.mul_div_cancel_left p (by omega)]
        change ((if d ∣ b then chooseMod2 m (b / d) else false) &&
            (if d ∣ a then chooseMod2 (m + b / d) (a / d) else false)) =
            f2Sum (a / 2 + 1) (fun c =>
              chooseMod2 (b - c - 1) (a - 2 * c) &&
              (if d ∣ c then chooseMod2 m (c / d) else false) &&
              (if d ∣ a + b - c then chooseMod2 (m + c / d) ((a + b - c) / d) else false))
        rw [hLHS, adem_base p q m hlt]
        have ha2 : a / 2 = (p / 2) * d + (a / 2 - (p / 2) * d) := by
          have : (p / 2) * d ≤ a / 2 := by
            have : 2 * ((p / 2) * d) ≤ a := by
              have h1 : 2 * (p / 2) ≤ p := by omega
              calc 2 * ((p / 2) * d) = (2 * (p / 2)) * d := (Nat.mul_assoc _ _ _).symm
                _ ≤ p * d := Nat.mul_le_mul_right d h1
                _ = d * p := Nat.mul_comm _ _
                _ = a := hp.symm
            omega
          omega
        have htr : f2Sum (a / 2 + 1) (fun c =>
            chooseMod2 (b - c - 1) (a - 2 * c) &&
            (if d ∣ c then chooseMod2 m (c / d) else false) &&
            (if d ∣ a + b - c then chooseMod2 (m + c / d) ((a + b - c) / d) else false)) =
            f2Sum ((p / 2) * d + 1) (fun c =>
              chooseMod2 (b - c - 1) (a - 2 * c) &&
              (if d ∣ c then chooseMod2 m (c / d) else false) &&
              (if d ∣ a + b - c then chooseMod2 (m + c / d) ((a + b - c) / d) else false)) := by
          symm
          refine f2Sum_extend (by omega) fun c hc1 hc2 => ?_
          by_cases hc_dvd : d ∣ c
          · obtain ⟨k, rfl⟩ := hc_dvd
            exfalso
            have hk1 : p / 2 < k := by
              rcases Nat.lt_or_ge (p / 2) k with h | h
              · exact h
              · have : d * k ≤ (p / 2) * d := by
                  rw [Nat.mul_comm]; exact Nat.mul_le_mul_right d h
                omega
            have hk2 : 2 * k ≤ p := by
              have : d * (2 * k) ≤ d * p := by
                have : 2 * (d * k) = d * (2 * k) := by rw [Nat.mul_left_comm]
                omega
              exact Nat.le_of_mul_le_mul_left this (by omega)
            omega
          · simp [hc_dvd]
        rw [htr, f2Sum_mul_step d (p / 2) hd]
        · refine f2Sum_congr fun k hk => ?_
          have h1 : d ∣ k * d := Nat.dvd_mul_left d k
          have hsum : a + b - k * d = (p + q - k) * d := by
            have : a + b = (p + q) * d := by rw [Nat.add_mul, Nat.mul_comm p d, Nat.mul_comm q d, ← hp, ← hq]
            rw [this, ← Nat.sub_mul]
          have h2 : d ∣ a + b - k * d := by rw [hsum]; exact Nat.dvd_mul_left d _
          rw [if_pos h1, if_pos h2, Nat.mul_div_cancel k (by omega), hsum,
            Nat.mul_div_cancel (p + q - k) (by omega)]
          have hluc : chooseMod2 (b - k * d - 1) (a - 2 * (k * d)) =
              chooseMod2 (q - k - 1) (p - 2 * k) := by
            rw [chooseMod2_lucas_pow2 r]
            have hbk : b - k * d - 1 = (q - k - 1) * d + (d - 1) := by
              have hbq : b = q * d := by rw [hq, Nat.mul_comm]
              have hkq : k + 1 ≤ q := by omega
              have h1 : q * d - k * d = (q - k) * d := (Nat.sub_mul q k d).symm
              have h2 : (q - k) * d = (q - k - 1) * d + d := by
                have : q - k = (q - k - 1) + 1 := by omega
                conv_lhs => rw [this, Nat.succ_mul]
              omega
            have hak : a - 2 * (k * d) = (p - 2 * k) * d := by
              have hap : a = p * d := by rw [hp, Nat.mul_comm]
              have h2k : 2 * (k * d) = (2 * k) * d := (Nat.mul_assoc 2 k d).symm
              rw [hap, h2k, ← Nat.sub_mul]
            rw [hbk, hak]
            have hdiv1 : ((q - k - 1) * d + (d - 1)) / d = q - k - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have hmod1 : ((q - k - 1) * d + (d - 1)) % d = d - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hdiv2 : ((p - 2 * k) * d) / d = p - 2 * k := Nat.mul_div_cancel _ (by omega)
            have hmod2 : ((p - 2 * k) * d) % d = 0 := Nat.mul_mod_left _ _
            rw [hdiv1, hmod1, hdiv2, hmod2, chooseMod2_zero_right, Bool.and_true]
          rw [hluc]
        · intro c hc; simp [hc]
      · change ((if d ∣ b then chooseMod2 m (b / d) else false) &&
            (if d ∣ a then chooseMod2 (m + b / d) (a / d) else false)) =
            f2Sum (a / 2 + 1) (fun c =>
              chooseMod2 (b - c - 1) (a - 2 * c) &&
              (if d ∣ c then chooseMod2 m (c / d) else false) &&
              (if d ∣ a + b - c then chooseMod2 (m + c / d) ((a + b - c) / d) else false))
        rw [if_neg hb_dvd]
        symm
        refine f2Sum_zero_all fun c hc => ?_
        by_cases hc_dvd : d ∣ c
        · obtain ⟨k, rfl⟩ := hc_dvd
          have hluc : chooseMod2 (b - d * k - 1) (a - 2 * (d * k)) = false := by
            rw [chooseMod2_lucas_pow2 r]
            have hb_mod_lt : b % d < d := Nat.mod_lt b (by omega)
            have hb_mod_pos : 0 < b % d := by
              by_contra h0
              have : b % d = 0 := by omega
              exact hb_dvd (Nat.dvd_of_mod_eq_zero this)
            have hmod1 : (b - d * k - 1) % d = b % d - 1 := by
              have hbd : d * k < b := by omega
              have h1 : b - d * k = d * (b / d - k) + b % d := by
                have hdiv := Nat.div_add_mod b d
                have hk_le : k ≤ b / d := by
                  rcases Nat.lt_or_ge (b / d) k with h | h
                  · have : d * (b / d + 1) ≤ d * k := Nat.mul_le_mul_left d h
                    have : b < d * (b / d + 1) := by
                      rw [Nat.mul_succ]; omega
                    omega
                  · exact h
                have hmul_le : d * k ≤ d * (b / d) := Nat.mul_le_mul_left d hk_le
                rw [Nat.mul_sub_left_distrib]
                omega
              have h2 : b - d * k - 1 = d * (b / d - k) + (b % d - 1) := by omega
              rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hmod2 : (a - 2 * (d * k)) % d = d - b % d := by
              have h2k : 2 * (d * k) = d * (2 * k) := by rw [Nat.mul_left_comm]
              have ha_le : d * (2 * k) ≤ a := by omega
              have h1 : a - 2 * (d * k) = d * (a / d - 2 * k) + a % d := by
                have hdiv := Nat.div_add_mod a d
                have ha_mod_lt : a % d < d := Nat.mod_lt a (by omega)
                have hk_le : 2 * k ≤ a / d := by
                  rcases Nat.lt_or_ge (a / d) (2 * k) with h | h
                  · have : d * (a / d + 1) ≤ d * (2 * k) := Nat.mul_le_mul_left d h
                    have : a < d * (a / d + 1) := by
                      rw [Nat.mul_succ]; omega
                    omega
                  · exact h
                have hmul_le : d * (2 * k) ≤ d * (a / d) := Nat.mul_le_mul_left d hk_le
                rw [h2k, Nat.mul_sub_left_distrib]
                omega
              have hamod : a % d = d - b % d := by
                have h0 : (a + b) % d = 0 := Nat.mod_eq_zero_of_dvd hab_dvd
                have ha_lt := Nat.mod_lt a (by omega : 0 < d)
                have hb_lt := Nat.mod_lt b (by omega : 0 < d)
                have hsum : (a % d + b % d) % d = 0 := by rw [← Nat.add_mod, h0]
                by_cases hgt : a % d + b % d < d
                · rw [Nat.mod_eq_of_lt hgt] at hsum; omega
                · have hsub : (a % d + b % d - d) % d = 0 := by
                    have : a % d + b % d = (a % d + b % d - d) + d := by omega
                    rw [this, Nat.add_mod_right] at hsum
                    exact hsum
                  rw [Nat.mod_eq_of_lt (by omega)] at hsub
                  omega
              rw [h1, hamod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hmod1, hmod2]
            have hcf := chooseMod2_compl_false r (b % d - 1) (d - b % d) (by
              have := Nat.mod_lt b (by omega : 0 < d); omega) (by
              have := Nat.mod_lt b (by omega : 0 < d); omega)
            rw [hcf, Bool.and_false]
          rw [hluc]; rfl
        · simp [hc_dvd]
    · change ((if d ∣ b then chooseMod2 m (b / d) else false) &&
          (if d ∣ a then chooseMod2 (m + b / d) (a / d) else false)) =
          f2Sum (a / 2 + 1) (fun c =>
            chooseMod2 (b - c - 1) (a - 2 * c) &&
            (if d ∣ c then chooseMod2 m (c / d) else false) &&
            (if d ∣ a + b - c then chooseMod2 (m + c / d) ((a + b - c) / d) else false))
      have hLHS : ((if d ∣ b then chooseMod2 m (b / d) else false) &&
          (if d ∣ a then chooseMod2 (m + b / d) (a / d) else false)) = false := by
        by_cases hb_dvd : d ∣ b
        · have ha_ndvd : ¬ (d ∣ a) := fun ha_dvd => hab_dvd (Nat.dvd_add ha_dvd hb_dvd)
          simp [ha_ndvd]
        · simp [hb_dvd]
      rw [hLHS]
      symm
      refine f2Sum_zero_all fun c hc => ?_
      by_cases hc_dvd : d ∣ c
      · have h2 : ¬ (d ∣ a + b - c) := by
          intro h2
          have : a + b = c + (a + b - c) := by omega
          rw [this] at hab_dvd
          exact hab_dvd (Nat.dvd_add hc_dvd h2)
        simp [h2]
      · simp [hc_dvd]

private theorem steenrodPoly_only_pow2 (d : Nat) (hd : 1 ≤ d)
    (S : UnstableSteenrodPoly d) : ∃ r : Nat, d = 2 ^ r := by
  by_contra hnot
  have hnot' : ∀ r, d ≠ 2 ^ r := fun r hr => hnot ⟨r, hr⟩
  obtain ⟨r, m, hm0, hmlt, hdeq⟩ := pow2_decomposition d hd hnot'
  have hadem := S.adem m (2 ^ r) 1 hm0 (by omega)
  have hndvd_pow : ¬ (d ∣ 2 ^ r) := by
    intro h
    have hp : 0 < 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hle := Nat.le_of_dvd hp h
    omega
  rw [S.sq_vanish_not_dvd (2 ^ r) 1 hndvd_pow] at hadem
  have hRHS : f2Sum (m / 2 + 1) (fun c =>
      chooseMod2 (2 ^ r - c - 1) (m - 2 * c) && S.sq c 1 && S.sq (m + 2 ^ r - c) (1 + c / d)) = true := by
    rw [f2Sum_single (k := 0) (by omega)]
    · have hd1 : m + 2 ^ r - 0 = 1 * d := by omega
      rw [Nat.sub_zero, Nat.mul_zero, Nat.sub_zero, Nat.zero_div, Nat.add_zero, hd1,
        chooseMod2_pow2_sub_one r m hmlt, S.sq_zero 1, S.sq_top 1]
      rfl
    · intro c hc hne
      have hndvd_c : ¬ (d ∣ c) := by
        intro h
        have hle := Nat.le_of_dvd (by omega) h
        omega
      rw [S.sq_vanish_not_dvd c 1 hndvd_c]
      simp
  rw [hRHS] at hadem
  exact Bool.false_ne_true hadem

private theorem part1_steenrod_iff (d : Nat) (hd : 1 ≤ d) :
    Nonempty (UnstableSteenrodPoly d) ↔ ∃ r : Nat, d = 2 ^ r := by
  constructor
  · rintro ⟨S⟩
    exact steenrodPoly_only_pow2 d hd S
  · rintro ⟨r, rfl⟩
    exact ⟨mkSteenrodPow2 r⟩

/-! ## Section 6: Part 2 & Part 3 — Wu Formula on `H*(BSO(2n); F_2)` & `BSO(6)` Witness -/

private theorem wuModKill_eval (n i j : Nat) (hj2 : 2 ≤ j) (hjlt : j < 2 * n) (hij : i ≤ j) :
    wuModKill n i j = if i + j = 2 * n then chooseMod2 (j - 1) i else false := by
  unfold wuModKill
  rw [f2Sum_single (k := i) (by omega)]
  · rw [Nat.sub_self]
    have h0 : bsoGenModKill n 0 = true := rfl
    rw [h0, Bool.and_true]
    by_cases hsum : i + j = 2 * n
    · have hi1 : 1 ≤ i := by omega
      have hji : j + i = 2 * n := by omega
      have hgen : bsoGenModKill n (j + i) = true := by
        unfold bsoGenModKill; simp [hji]
      rw [if_pos hsum, hgen, Bool.and_true]
      unfold wuCoeff
      have hi0 : i ≠ 0 := by omega
      have hsub : j - i + i - 1 = j - 1 := by omega
      rw [if_neg hi0, hsub]
    · have hj0 : j ≠ 0 := by omega
      have hne2 : j + i ≠ 2 * n := by omega
      have hgen : bsoGenModKill n (j + i) = false := by
        unfold bsoGenModKill; simp [hj0, hne2]
      rw [if_neg hsum, hgen, Bool.and_false]
  · intro t ht hne
    have h1 : i - t ≠ 0 := by omega
    have h2 : i - t ≠ 2 * n := by omega
    have hgen : bsoGenModKill n (i - t) = false := by
      unfold bsoGenModKill; simp [h1, h2]
    rw [hgen, Bool.and_false, Bool.false_and]

private theorem part2_wu_iff (n : Nat) (hn : 1 ≤ n) :
    IsWuInvariantKillIdeal n ↔ ∃ r : Nat, 1 ≤ r ∧ 2 * n = 2 ^ r := by
  constructor
  · intro hinv
    by_contra hnot
    have hnot_all : ∀ r, 2 * n ≠ 2 ^ r := by
      intro r hr
      rcases r with _ | r
      · simp at hr; omega
      · exact hnot ⟨r + 1, by omega, hr⟩
    obtain ⟨r, m, hm0, hmlt, heq⟩ := pow2_decomposition (2 * n) (by omega) hnot_all
    have hr1 : 1 ≤ r := by
      rcases r with _ | r
      · simp at hmlt; omega
      · omega
    have h2r_ge2 : 2 ≤ 2 ^ r := by
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
      simpa using this
    have hkill := hinv (2 ^ r) m h2r_ge2 (by omega) (by omega)
    rw [wuModKill_eval n m (2 ^ r) h2r_ge2 (by omega) (by omega)] at hkill
    have hsum : m + 2 ^ r = 2 * n := by omega
    rw [if_pos hsum, chooseMod2_pow2_sub_one r m hmlt] at hkill
    exact Bool.false_ne_true hkill.symm
  · rintro ⟨r, _, h2n⟩
    intro j i hj2 hjlt hij
    rw [wuModKill_eval n i j hj2 hjlt hij]
    by_cases hsum : i + j = 2 * n
    · rw [if_pos hsum]
      exact chooseMod2_compl_false r (j - 1) i (by omega) (by omega)
    · rw [if_neg hsum]

private theorem part3_bso6 :
    wuModKill 3 2 4 = true ∧ ¬ Nonempty (UnstableSteenrodPoly 6) := by
  refine ⟨by decide, ?_⟩
  intro h
  obtain ⟨r, hr⟩ := (part1_steenrod_iff 6 (by omega)).mp h
  rcases r with _ | _ | _ | r
  · simp at hr
  · simp at hr
  · simp at hr
  · have : 8 ≤ 2 ^ (r + 3) := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      have h2 : 2 ^ (r + 3) = 2 ^ r * 8 := by rw [Nat.pow_add]
      omega
    omega

end OMA.S_mo_342815

theorem OMA.solution : type_of% @OMA.S_mo_342815.main :=
  ⟨OMA.S_mo_342815.part1_steenrod_iff,
   OMA.S_mo_342815.part2_wu_iff,
   OMA.S_mo_342815.part3_bso6⟩
