import OMAStatements.S_mo_313105
import Mathlib.Algebra.Ring.GrindInstances

open OMA.S_mo_313105

/-! ## Section 1: Finite Sum Algebra (`finSumLt` and `finSumBelow`) -/

private theorem finSumLt_zero {R : Type*} [CommRing R] (f : Nat → R) :
    finSumLt 0 f = 0 := rfl

private theorem finSumLt_succ {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSumLt (n + 1) f = finSumLt n f + f n := rfl

private theorem finSumLt_congr {R : Type*} [CommRing R] {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : finSumLt n f = finSumLt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumLt_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSumLt_const_zero {R : Type*} [CommRing R] (n : Nat) :
    finSumLt n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumLt_succ, ih, add_zero]

private theorem finSumLt_add {R : Type*} [CommRing R] (n : Nat) (f g : Nat → R) :
    finSumLt n (fun i => f i + g i) = finSumLt n f + finSumLt n g := by
  induction n with
  | zero => simp only [finSumLt_zero, add_zero]
  | succ n ih =>
    simp only [finSumLt_succ, ih]
    grind

private theorem finSumLt_mul_left {R : Type*} [CommRing R] (n : Nat) (c : R) (f : Nat → R) :
    finSumLt n (fun i => c * f i) = c * finSumLt n f := by
  induction n with
  | zero => simp only [finSumLt_zero, mul_zero]
  | succ n ih =>
    simp only [finSumLt_succ, ih]
    grind

private theorem finSumLt_mul_right {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) (c : R) :
    finSumLt n (fun i => f i * c) = finSumLt n f * c := by
  induction n with
  | zero => simp only [finSumLt_zero, zero_mul]
  | succ n ih =>
    simp only [finSumLt_succ, ih]
    grind

private theorem finSumLt_comm {R : Type*} [CommRing R] (m n : Nat) (f : Nat → Nat → R) :
    finSumLt m (fun i => finSumLt n (fun j => f i j)) =
    finSumLt n (fun j => finSumLt m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSumLt_zero, finSumLt_const_zero]
  | succ m ih =>
    simp only [finSumLt_succ, ih, finSumLt_add]

private theorem finSumLt_shift {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSumLt (n + 1) f = f 0 + finSumLt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [finSumLt_succ, finSumLt_zero, zero_add, add_zero]
  | succ n ih =>
    rw [finSumLt_succ, ih, finSumLt_succ]
    grind

private theorem finSumLt_reverse {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSumLt (n + 1) f = finSumLt (n + 1) (fun i => f (n - i)) := by
  induction n generalizing f with
  | zero => simp only [finSumLt_succ, finSumLt_zero, Nat.sub_self]
  | succ n ih =>
    rw [finSumLt_shift (n + 1) (fun i => f (n + 1 - i)), Nat.sub_zero]
    rw [finSumLt_succ, add_comm]
    congr 1
    rw [ih (fun i => f i)]
    refine finSumLt_congr fun i hi => ?_
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]

private theorem finSumLt_single {R : Type*} [CommRing R] {n k : Nat} {f : Nat → R}
    (hk : k < n) (hz : ∀ i, i < n → i ≠ k → f i = 0) :
    finSumLt n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [finSumLt_succ]
    by_cases hkn : k = n
    · subst hkn
      have h0 : finSumLt k f = 0 := by
        rw [← finSumLt_const_zero (R := R) k]
        exact finSumLt_congr fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega)
      rw [h0, zero_add]
    · have hk' : k < n := by omega
      rw [ih hk' (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne),
        hz n (Nat.lt_succ_self n) (by omega), add_zero]

private theorem finSumLt_eq_zero_of_all_zero {R : Type*} [CommRing R] {n : Nat} {f : Nat → R}
    (hz : ∀ i, i < n → f i = 0) : finSumLt n f = 0 := by
  rw [← finSumLt_const_zero (R := R) n]
  exact finSumLt_congr hz

private theorem finSumLt_extend {R : Type*} [CommRing R] {m n : Nat} (hmn : m ≤ n)
    {f : Nat → R} (hz : ∀ i, m ≤ i → i < n → f i = 0) :
    finSumLt m f = finSumLt n f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · have hmn' : m ≤ n := by omega
      rw [finSumLt_succ, hz n hmn' (Nat.lt_succ_self n), add_zero]
      exact ih hmn' (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))

private theorem finSumLt_cauchy_assoc {R : Type*} [CommRing R] (n : Nat)
    (f : Nat → Nat → Nat → R) :
    finSumLt (n + 1) (fun s => finSumLt (s + 1) (fun i => f i (s - i) (n - s))) =
    finSumLt (n + 1) (fun i => finSumLt (n - i + 1) (fun j => f i j (n - i - j))) := by
  induction n generalizing f with
  | zero =>
    simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_self]
  | succ n ih =>
    rw [finSumLt_succ]
    have hL :
        finSumLt (n + 1) (fun s => finSumLt (s + 1) (fun i => f i (s - i) (n + 1 - s))) =
        finSumLt (n + 1) (fun i => finSumLt (n - i + 1) (fun j => f i j (n + 1 - i - j))) := by
      have h1 := ih (fun i j k => f i j (k + 1))
      refine Eq.trans ?_ (Eq.trans h1 ?_)
      · refine finSumLt_congr fun s hs => finSumLt_congr fun i hi => ?_
        have : n + 1 - s = n - s + 1 := by omega
        rw [this]
      · refine finSumLt_congr fun i hi => finSumLt_congr fun j hj => ?_
        have : n - i - j + 1 = n + 1 - i - j := by omega
        rw [this]
    rw [hL, finSumLt_succ (n + 1) (fun i => finSumLt (n + 1 - i + 1) (fun j => f i j (n + 1 - i - j)))]
    have hR :
        finSumLt (n + 1) (fun i => finSumLt (n + 1 - i + 1) (fun j => f i j (n + 1 - i - j))) =
        finSumLt (n + 1) (fun i => finSumLt (n - i + 1) (fun j => f i j (n + 1 - i - j))) +
        finSumLt (n + 1) (fun i => f i (n + 1 - i) 0) := by
      rw [← finSumLt_add]
      refine finSumLt_congr fun i hi => ?_
      have h1 : n + 1 - i = n - i + 1 := by omega
      have h2 : n + 1 - i - (n + 1 - i) = 0 := by omega
      rw [h1, finSumLt_succ, ← h1, h2]
    rw [hR, finSumLt_succ (n + 1) (fun i => f i (n + 1 - i) (n + 1 - (n + 1)))]
    have hlast : finSumLt (n + 1 - (n + 1) + 1) (fun j => f (n + 1) j (n + 1 - (n + 1) - j)) =
        f (n + 1) 0 0 := by
      simp only [Nat.sub_self, finSumLt_succ, finSumLt_zero, zero_add]
    rw [hlast]
    have hdiag : n + 1 - (n + 1) = 0 := Nat.sub_self _
    simp only [hdiag]
    grind

private theorem finSumBelow_eq_finSumLt {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSumBelow n (fun j _ => f j) = finSumLt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumBelow, finSumLt_succ, ih]

/-! ## Section 2: `CommRing` Wrappers for `FPS3 R` and `FPS4 R` -/

private abbrev S3 (R : Type*) := FPS3 R
private abbrev S4 (R : Type*) := FPS4 R

private theorem fps3Mul_comm {R : Type*} [CommRing R] (f g : FPS3 R) :
    fps3Mul f g = fps3Mul g f := by
  funext a b c
  unfold fps3Mul
  rw [finSumLt_reverse a]
  refine finSumLt_congr fun i hi => ?_
  rw [finSumLt_reverse b]
  refine finSumLt_congr fun j hj => ?_
  rw [finSumLt_reverse c]
  refine finSumLt_congr fun k hk => ?_
  have ha : a - (a - i) = i := by omega
  have hb : b - (b - j) = j := by omega
  have hc : c - (c - k) = k := by omega
  rw [ha, hb, hc, mul_comm]

private theorem fps3Mul_assoc {R : Type*} [CommRing R] (f g h : FPS3 R) :
    fps3Mul (fps3Mul f g) h = fps3Mul f (fps3Mul g h) := by
  funext a b c
  unfold fps3Mul
  have stepL :
      finSumLt (a + 1) (fun s =>
        finSumLt (b + 1) (fun t =>
          finSumLt (c + 1) (fun u =>
            (finSumLt (s + 1) (fun i =>
              finSumLt (t + 1) (fun j =>
                finSumLt (u + 1) (fun k => f i j k * g (s - i) (t - j) (u - k))))) *
              h (a - s) (b - t) (c - u)))) =
      finSumLt (a + 1) (fun s =>
        finSumLt (s + 1) (fun i =>
          finSumLt (b + 1) (fun t =>
            finSumLt (t + 1) (fun j =>
              finSumLt (c + 1) (fun u =>
                finSumLt (u + 1) (fun k =>
                  f i j k * g (s - i) (t - j) (u - k) * h (a - s) (b - t) (c - u))))))) := by
    refine finSumLt_congr fun s _ => ?_
    have hmul :
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u =>
          (finSumLt (s + 1) (fun i => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            f i j k * g (s - i) (t - j) (u - k))))) * h (a - s) (b - t) (c - u))) =
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u =>
          finSumLt (s + 1) (fun i => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            f i j k * g (s - i) (t - j) (u - k) * h (a - s) (b - t) (c - u)))))) := by
      refine finSumLt_congr fun t _ => finSumLt_congr fun u _ => ?_
      rw [← finSumLt_mul_right]
      refine finSumLt_congr fun i _ => ?_
      rw [← finSumLt_mul_right]
      refine finSumLt_congr fun j _ => ?_
      rw [← finSumLt_mul_right]
    rw [hmul]
    have h1 :
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u =>
          finSumLt (s + 1) (fun i => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            f i j k * g (s - i) (t - j) (u - k) * h (a - s) (b - t) (c - u)))))) =
        finSumLt (b + 1) (fun t => finSumLt (s + 1) (fun i => finSumLt (c + 1) (fun u =>
          finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            f i j k * g (s - i) (t - j) (u - k) * h (a - s) (b - t) (c - u)))))) :=
      finSumLt_congr fun t _ => finSumLt_comm (c + 1) (s + 1) _
    rw [h1, finSumLt_comm (b + 1) (s + 1)]
    refine finSumLt_congr fun i _ => finSumLt_congr fun t _ => ?_
    exact finSumLt_comm (c + 1) (t + 1) _
  have stepR :
      finSumLt (a + 1) (fun i =>
        finSumLt (b + 1) (fun j =>
          finSumLt (c + 1) (fun k =>
            f i j k *
              finSumLt (a - i + 1) (fun p =>
                finSumLt (b - j + 1) (fun q =>
                  finSumLt (c - k + 1) (fun r =>
                    g p q r * h (a - i - p) (b - j - q) (c - k - r))))))) =
      finSumLt (a + 1) (fun i =>
        finSumLt (a - i + 1) (fun p =>
          finSumLt (b + 1) (fun j =>
            finSumLt (b - j + 1) (fun q =>
              finSumLt (c + 1) (fun k =>
                finSumLt (c - k + 1) (fun r =>
                  f i j k * g p q r * h (a - i - p) (b - j - q) (c - k - r))))))) := by
    refine finSumLt_congr fun i _ => ?_
    have hmul :
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k =>
          f i j k * finSumLt (a - i + 1) (fun p => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => g p q r * h (a - i - p) (b - j - q) (c - k - r)))))) =
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k =>
          finSumLt (a - i + 1) (fun p => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => f i j k * g p q r * h (a - i - p) (b - j - q) (c - k - r)))))) := by
      refine finSumLt_congr fun j _ => finSumLt_congr fun k _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun p _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun q _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun r _ => ?_
      rw [← mul_assoc]
    rw [hmul]
    have h1 :
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k =>
          finSumLt (a - i + 1) (fun p => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => f i j k * g p q r * h (a - i - p) (b - j - q) (c - k - r)))))) =
        finSumLt (b + 1) (fun j => finSumLt (a - i + 1) (fun p => finSumLt (c + 1) (fun k =>
          finSumLt (b - j + 1) (fun q => finSumLt (c - k + 1) (fun r =>
            f i j k * g p q r * h (a - i - p) (b - j - q) (c - k - r)))))) :=
      finSumLt_congr fun j _ => finSumLt_comm (c + 1) (a - i + 1) _
    rw [h1, finSumLt_comm (b + 1) (a - i + 1)]
    refine finSumLt_congr fun p _ => finSumLt_congr fun j _ => ?_
    exact finSumLt_comm (c + 1) (b - j + 1) _
  rw [stepL, stepR]
  rw [finSumLt_cauchy_assoc (R := R) a (fun i p r1 =>
    finSumLt (b + 1) fun t => finSumLt (t + 1) fun j =>
      finSumLt (c + 1) fun u => finSumLt (u + 1) fun k =>
        f i j k * g p (t - j) (u - k) * h r1 (b - t) (c - u))]
  refine finSumLt_congr fun i _ => finSumLt_congr fun p _ => ?_
  rw [finSumLt_cauchy_assoc (R := R) b (fun j q r2 =>
    finSumLt (c + 1) fun u => finSumLt (u + 1) fun k =>
      f i j k * g p q (u - k) * h (a - i - p) r2 (c - u))]
  refine finSumLt_congr fun j _ => finSumLt_congr fun q _ => ?_
  rw [finSumLt_cauchy_assoc (R := R) c (fun k r r3 =>
    f i j k * g p q r * h (a - i - p) (b - j - q) r3)]

private theorem fps3Mul_one {R : Type*} [CommRing R] (f : FPS3 R) :
    fps3Mul f fps3One = f := by
  funext a b c
  unfold fps3Mul fps3One
  rw [finSumLt_single (k := a) (by omega)]
  · rw [finSumLt_single (k := b) (by omega)]
    · rw [finSumLt_single (k := c) (by omega)]
      · simp only [Nat.sub_self, and_self, ite_true, mul_one]
      · intro k hk hne
        have : c - k ≠ 0 := by omega
        simp only [this, and_false, ite_false, mul_zero]
    · intro j hj hne
      refine finSumLt_eq_zero_of_all_zero fun k _ => ?_
      have : b - j ≠ 0 := by omega
      simp only [this, false_and, and_false, ite_false, mul_zero]
  · intro i hi hne
    refine finSumLt_eq_zero_of_all_zero fun j _ =>
      finSumLt_eq_zero_of_all_zero fun k _ => ?_
    have : a - i ≠ 0 := by omega
    simp only [this, false_and, ite_false, mul_zero]

private theorem fps3Mul_left_distrib {R : Type*} [CommRing R] (f g h : FPS3 R) :
    fps3Mul f (fun a b c => g a b c + h a b c) =
    fun a b c => fps3Mul f g a b c + fps3Mul f h a b c := by
  funext a b c
  unfold fps3Mul
  simp only [mul_add, finSumLt_add]

private theorem fps3Mul_zero {R : Type*} [CommRing R] (f : FPS3 R) :
    fps3Mul f (fun _ _ _ => 0) = fun _ _ _ => 0 := by
  funext a b c
  unfold fps3Mul
  exact finSumLt_eq_zero_of_all_zero fun _ _ =>
    finSumLt_eq_zero_of_all_zero fun _ _ =>
      finSumLt_eq_zero_of_all_zero fun _ _ => mul_zero _

private instance instCommRingS3 {R : Type*} [CommRing R] : CommRing (S3 R) where
  add f g a b c := f a b c + g a b c
  zero _ _ _ := 0
  neg f a b c := -f a b c
  sub f g a b c := f a b c - g a b c
  mul := fps3Mul
  one := fps3One
  nsmul n f a b c := n • f a b c
  zsmul z f a b c := z • f a b c
  npow n f := fps3Pow f n
  natCast n a b c := if a = 0 ∧ b = 0 ∧ c = 0 then (n : R) else 0
  intCast z a b c := if a = 0 ∧ b = 0 ∧ c = 0 then (z : R) else 0
  add_assoc f g h := by funext a b c; exact add_assoc _ _ _
  zero_add f := by funext a b c; exact zero_add _
  add_zero f := by funext a b c; exact add_zero _
  add_comm f g := by funext a b c; exact add_comm _ _
  neg_add_cancel f := by funext a b c; exact neg_add_cancel _
  sub_eq_add_neg f g := by funext a b c; exact sub_eq_add_neg _ _
  nsmul_zero f := by funext a b c; exact zero_nsmul _
  nsmul_succ n f := by funext a b c; exact succ_nsmul _ _
  zsmul_zero' f := by funext a b c; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n f := by funext a b c; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n f := by funext a b c; exact SubNegMonoid.zsmul_neg' _ _
  mul_assoc := fps3Mul_assoc
  mul_comm := fps3Mul_comm
  mul_one := fps3Mul_one
  one_mul f := (fps3Mul_comm fps3One f).trans (fps3Mul_one f)
  left_distrib := fps3Mul_left_distrib
  right_distrib f g h := by
    have h1 := fps3Mul_comm (fun a b c => f a b c + g a b c) h
    have h2 := fps3Mul_left_distrib h f g
    have h3 : (fun a b c => fps3Mul h f a b c + fps3Mul h g a b c) =
        fun a b c => fps3Mul f h a b c + fps3Mul g h a b c := by
      funext a b c; rw [fps3Mul_comm h f, fps3Mul_comm h g]
    exact h1.trans (h2.trans h3)
  zero_mul f := (fps3Mul_comm (fun _ _ _ => 0) f).trans (fps3Mul_zero f)
  mul_zero := fps3Mul_zero
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast_zero := by
    funext a b c
    change (if a = 0 ∧ b = 0 ∧ c = 0 then ((0 : Nat) : R) else 0) = 0
    simp only [Nat.cast_zero, ite_self]
  natCast_succ n := by
    funext a b c
    change (if a = 0 ∧ b = 0 ∧ c = 0 then ((n + 1 : Nat) : R) else 0) =
      (if a = 0 ∧ b = 0 ∧ c = 0 then (n : R) else 0) + (if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0)
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0
    · rw [if_pos h, if_pos h, if_pos h, Nat.cast_succ]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  intCast_ofNat n := by
    funext a b c
    change (if a = 0 ∧ b = 0 ∧ c = 0 then ((Int.ofNat n : Int) : R) else 0) =
      (if a = 0 ∧ b = 0 ∧ c = 0 then (n : R) else 0)
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0
    · rw [if_pos h, if_pos h]; exact Ring.intCast_ofNat n
    · rw [if_neg h, if_neg h]
  intCast_negSucc n := by
    funext a b c
    change (if a = 0 ∧ b = 0 ∧ c = 0 then ((Int.negSucc n : Int) : R) else 0) =
      -(if a = 0 ∧ b = 0 ∧ c = 0 then ((n + 1 : Nat) : R) else 0)
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0
    · rw [if_pos h, if_pos h]; exact Ring.intCast_negSucc n
    · rw [if_neg h, if_neg h, neg_zero]

private theorem fps4Mul_comm {R : Type*} [CommRing R] (f g : FPS4 R) :
    fps4Mul f g = fps4Mul g f := by
  funext a b c d
  unfold fps4Mul
  rw [finSumLt_reverse a]
  refine finSumLt_congr fun i hi => ?_
  rw [finSumLt_reverse b]
  refine finSumLt_congr fun j hj => ?_
  rw [finSumLt_reverse c]
  refine finSumLt_congr fun k hk => ?_
  rw [finSumLt_reverse d]
  refine finSumLt_congr fun l hl => ?_
  have ha : a - (a - i) = i := by omega
  have hb : b - (b - j) = j := by omega
  have hc : c - (c - k) = k := by omega
  have hd : d - (d - l) = l := by omega
  rw [ha, hb, hc, hd, mul_comm]

private theorem fps4Mul_assoc {R : Type*} [CommRing R] (f g h : FPS4 R) :
    fps4Mul (fps4Mul f g) h = fps4Mul f (fps4Mul g h) := by
  funext a b c d
  unfold fps4Mul
  have stepL :
      finSumLt (a + 1) (fun s =>
        finSumLt (b + 1) (fun t =>
          finSumLt (c + 1) (fun u =>
            finSumLt (d + 1) (fun v =>
              (finSumLt (s + 1) (fun i =>
                finSumLt (t + 1) (fun j =>
                  finSumLt (u + 1) (fun k =>
                    finSumLt (v + 1) (fun l =>
                      f i j k l * g (s - i) (t - j) (u - k) (v - l)))))) *
                h (a - s) (b - t) (c - u) (d - v))))) =
      finSumLt (a + 1) (fun s =>
        finSumLt (s + 1) (fun i =>
          finSumLt (b + 1) (fun t =>
            finSumLt (t + 1) (fun j =>
              finSumLt (c + 1) (fun u =>
                finSumLt (u + 1) (fun k =>
                  finSumLt (d + 1) (fun v =>
                    finSumLt (v + 1) (fun l =>
                      f i j k l * g (s - i) (t - j) (u - k) (v - l) *
                        h (a - s) (b - t) (c - u) (d - v))))))))) := by
    refine finSumLt_congr fun s _ => ?_
    have hmul :
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u => finSumLt (d + 1) (fun v =>
          (finSumLt (s + 1) (fun i => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            finSumLt (v + 1) (fun l => f i j k l * g (s - i) (t - j) (u - k) (v - l)))))) *
            h (a - s) (b - t) (c - u) (d - v)))) =
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u => finSumLt (d + 1) (fun v =>
          finSumLt (s + 1) (fun i => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            finSumLt (v + 1) (fun l =>
              f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))))) := by
      refine finSumLt_congr fun t _ => finSumLt_congr fun u _ => finSumLt_congr fun v _ => ?_
      rw [← finSumLt_mul_right]
      refine finSumLt_congr fun i _ => ?_
      rw [← finSumLt_mul_right]
      refine finSumLt_congr fun j _ => ?_
      rw [← finSumLt_mul_right]
      refine finSumLt_congr fun k _ => ?_
      rw [← finSumLt_mul_right]
    rw [hmul]
    have h1 :
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u => finSumLt (d + 1) (fun v =>
          finSumLt (s + 1) (fun i => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            finSumLt (v + 1) (fun l =>
              f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))))) =
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u => finSumLt (s + 1) (fun i =>
          finSumLt (d + 1) (fun v => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            finSumLt (v + 1) (fun l =>
              f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))))) :=
      finSumLt_congr fun t _ => finSumLt_congr fun u _ => finSumLt_comm (d + 1) (s + 1) _
    have h2 :
        finSumLt (b + 1) (fun t => finSumLt (c + 1) (fun u => finSumLt (s + 1) (fun i =>
          finSumLt (d + 1) (fun v => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            finSumLt (v + 1) (fun l =>
              f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))))) =
        finSumLt (b + 1) (fun t => finSumLt (s + 1) (fun i => finSumLt (c + 1) (fun u =>
          finSumLt (d + 1) (fun v => finSumLt (t + 1) (fun j => finSumLt (u + 1) (fun k =>
            finSumLt (v + 1) (fun l =>
              f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))))) :=
      finSumLt_congr fun t _ => finSumLt_comm (c + 1) (s + 1) _
    rw [h1, h2, finSumLt_comm (b + 1) (s + 1)]
    refine finSumLt_congr fun i _ => finSumLt_congr fun t _ => ?_
    have h3 :
        finSumLt (c + 1) (fun u => finSumLt (d + 1) (fun v => finSumLt (t + 1) (fun j =>
          finSumLt (u + 1) (fun k => finSumLt (v + 1) (fun l =>
            f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))) =
        finSumLt (c + 1) (fun u => finSumLt (t + 1) (fun j => finSumLt (d + 1) (fun v =>
          finSumLt (u + 1) (fun k => finSumLt (v + 1) (fun l =>
            f i j k l * g (s - i) (t - j) (u - k) (v - l) * h (a - s) (b - t) (c - u) (d - v)))))) :=
      finSumLt_congr fun u _ => finSumLt_comm (d + 1) (t + 1) _
    rw [h3, finSumLt_comm (c + 1) (t + 1)]
    refine finSumLt_congr fun j _ => finSumLt_congr fun u _ => ?_
    exact finSumLt_comm (d + 1) (u + 1) _
  have stepR :
      finSumLt (a + 1) (fun i =>
        finSumLt (b + 1) (fun j =>
          finSumLt (c + 1) (fun k =>
            finSumLt (d + 1) (fun l =>
              f i j k l *
                finSumLt (a - i + 1) (fun p =>
                  finSumLt (b - j + 1) (fun q =>
                    finSumLt (c - k + 1) (fun r =>
                      finSumLt (d - l + 1) (fun w =>
                        g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w))))))))) =
      finSumLt (a + 1) (fun i =>
        finSumLt (a - i + 1) (fun p =>
          finSumLt (b + 1) (fun j =>
            finSumLt (b - j + 1) (fun q =>
              finSumLt (c + 1) (fun k =>
                finSumLt (c - k + 1) (fun r =>
                  finSumLt (d + 1) (fun l =>
                    finSumLt (d - l + 1) (fun w =>
                      f i j k l * g p q r w *
                        h (a - i - p) (b - j - q) (c - k - r) (d - l - w))))))))) := by
    refine finSumLt_congr fun i _ => ?_
    have hmul :
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k => finSumLt (d + 1) (fun l =>
          f i j k l * finSumLt (a - i + 1) (fun p => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
              g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))))) =
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k => finSumLt (d + 1) (fun l =>
          finSumLt (a - i + 1) (fun p => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
              f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))))) := by
      refine finSumLt_congr fun j _ => finSumLt_congr fun k _ => finSumLt_congr fun l _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun p _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun q _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun r _ => ?_
      rw [← finSumLt_mul_left]
      refine finSumLt_congr fun w _ => ?_
      rw [← mul_assoc]
    rw [hmul]
    have h1 :
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k => finSumLt (d + 1) (fun l =>
          finSumLt (a - i + 1) (fun p => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
              f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))))) =
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k => finSumLt (a - i + 1) (fun p =>
          finSumLt (d + 1) (fun l => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
              f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))))) :=
      finSumLt_congr fun j _ => finSumLt_congr fun k _ => finSumLt_comm (d + 1) (a - i + 1) _
    have h2 :
        finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k => finSumLt (a - i + 1) (fun p =>
          finSumLt (d + 1) (fun l => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
              f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))))) =
        finSumLt (b + 1) (fun j => finSumLt (a - i + 1) (fun p => finSumLt (c + 1) (fun k =>
          finSumLt (d + 1) (fun l => finSumLt (b - j + 1) (fun q =>
            finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
              f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))))) :=
      finSumLt_congr fun j _ => finSumLt_comm (c + 1) (a - i + 1) _
    rw [h1, h2, finSumLt_comm (b + 1) (a - i + 1)]
    refine finSumLt_congr fun p _ => finSumLt_congr fun j _ => ?_
    have h3 :
        finSumLt (c + 1) (fun k => finSumLt (d + 1) (fun l => finSumLt (b - j + 1) (fun q =>
          finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
            f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))) =
        finSumLt (c + 1) (fun k => finSumLt (b - j + 1) (fun q => finSumLt (d + 1) (fun l =>
          finSumLt (c - k + 1) (fun r => finSumLt (d - l + 1) (fun w =>
            f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) (d - l - w)))))) :=
      finSumLt_congr fun k _ => finSumLt_comm (d + 1) (b - j + 1) _
    rw [h3, finSumLt_comm (c + 1) (b - j + 1)]
    refine finSumLt_congr fun q _ => finSumLt_congr fun k _ => ?_
    exact finSumLt_comm (d + 1) (c - k + 1) _
  rw [stepL, stepR]
  rw [finSumLt_cauchy_assoc (R := R) a (fun i p r1 =>
    finSumLt (b + 1) fun t => finSumLt (t + 1) fun j =>
      finSumLt (c + 1) fun u => finSumLt (u + 1) fun k =>
        finSumLt (d + 1) fun v => finSumLt (v + 1) fun l =>
          f i j k l * g p (t - j) (u - k) (v - l) * h r1 (b - t) (c - u) (d - v))]
  refine finSumLt_congr fun i _ => finSumLt_congr fun p _ => ?_
  rw [finSumLt_cauchy_assoc (R := R) b (fun j q r2 =>
    finSumLt (c + 1) fun u => finSumLt (u + 1) fun k =>
      finSumLt (d + 1) fun v => finSumLt (v + 1) fun l =>
        f i j k l * g p q (u - k) (v - l) * h (a - i - p) r2 (c - u) (d - v))]
  refine finSumLt_congr fun j _ => finSumLt_congr fun q _ => ?_
  rw [finSumLt_cauchy_assoc (R := R) c (fun k r r3 =>
    finSumLt (d + 1) fun v => finSumLt (v + 1) fun l =>
      f i j k l * g p q r (v - l) * h (a - i - p) (b - j - q) r3 (d - v))]
  refine finSumLt_congr fun k _ => finSumLt_congr fun r _ => ?_
  rw [finSumLt_cauchy_assoc (R := R) d (fun l w r4 =>
    f i j k l * g p q r w * h (a - i - p) (b - j - q) (c - k - r) r4)]

private def fps4One {R : Type*} [CommRing R] : FPS4 R :=
  fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0

private theorem fps4Mul_one {R : Type*} [CommRing R] (f : FPS4 R) :
    fps4Mul f fps4One = f := by
  funext a b c d
  unfold fps4Mul fps4One
  rw [finSumLt_single (k := a) (by omega)]
  · rw [finSumLt_single (k := b) (by omega)]
    · rw [finSumLt_single (k := c) (by omega)]
      · rw [finSumLt_single (k := d) (by omega)]
        · simp only [Nat.sub_self, and_self, ite_true, mul_one]
        · intro l hl hne
          have : d - l ≠ 0 := by omega
          simp only [this, and_false, ite_false, mul_zero]
      · intro k hk hne
        refine finSumLt_eq_zero_of_all_zero fun l _ => ?_
        have : c - k ≠ 0 := by omega
        simp only [this, false_and, and_false, ite_false, mul_zero]
    · intro j hj hne
      refine finSumLt_eq_zero_of_all_zero fun k _ =>
        finSumLt_eq_zero_of_all_zero fun l _ => ?_
      have : b - j ≠ 0 := by omega
      simp only [this, false_and, and_false, ite_false, mul_zero]
  · intro i hi hne
    refine finSumLt_eq_zero_of_all_zero fun j _ =>
      finSumLt_eq_zero_of_all_zero fun k _ =>
        finSumLt_eq_zero_of_all_zero fun l _ => ?_
    have : a - i ≠ 0 := by omega
    simp only [this, false_and, ite_false, mul_zero]

private theorem fps4Mul_left_distrib {R : Type*} [CommRing R] (f g h : FPS4 R) :
    fps4Mul f (fps4Add g h) = fps4Add (fps4Mul f g) (fps4Mul f h) := by
  funext a b c d
  unfold fps4Mul fps4Add
  simp only [mul_add, finSumLt_add]

private theorem fps4Mul_zero {R : Type*} [CommRing R] (f : FPS4 R) :
    fps4Mul f (fun _ _ _ _ => 0) = fun _ _ _ _ => 0 := by
  funext a b c d
  unfold fps4Mul
  exact finSumLt_eq_zero_of_all_zero fun _ _ =>
    finSumLt_eq_zero_of_all_zero fun _ _ =>
      finSumLt_eq_zero_of_all_zero fun _ _ =>
        finSumLt_eq_zero_of_all_zero fun _ _ => mul_zero _

private instance instCommRingS4 {R : Type*} [CommRing R] : CommRing (S4 R) where
  add := fps4Add
  zero _ _ _ _ := 0
  neg f a b c d := -f a b c d
  sub := fps4Sub
  mul := fps4Mul
  one := fps4One
  nsmul n f a b c d := n • f a b c d
  zsmul z f a b c d := z • f a b c d
  natCast n a b c d := if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (n : R) else 0
  intCast z a b c d := if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (z : R) else 0
  add_assoc f g h := by funext a b c d; exact add_assoc _ _ _
  zero_add f := by funext a b c d; exact zero_add _
  add_zero f := by funext a b c d; exact add_zero _
  add_comm f g := by funext a b c d; exact add_comm _ _
  neg_add_cancel f := by funext a b c d; exact neg_add_cancel _
  sub_eq_add_neg f g := by funext a b c d; exact sub_eq_add_neg _ _
  nsmul_zero f := by funext a b c d; exact zero_nsmul _
  nsmul_succ n f := by funext a b c d; exact succ_nsmul _ _
  zsmul_zero' f := by funext a b c d; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n f := by funext a b c d; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n f := by funext a b c d; exact SubNegMonoid.zsmul_neg' _ _
  mul_assoc := fps4Mul_assoc
  mul_comm := fps4Mul_comm
  mul_one := fps4Mul_one
  one_mul f := (fps4Mul_comm fps4One f).trans (fps4Mul_one f)
  left_distrib := fps4Mul_left_distrib
  right_distrib f g h := by
    have h1 := fps4Mul_comm (fps4Add f g) h
    have h2 := fps4Mul_left_distrib h f g
    have h3 : fps4Add (fps4Mul h f) (fps4Mul h g) = fps4Add (fps4Mul f h) (fps4Mul g h) := by
      funext a b c d; unfold fps4Add; rw [fps4Mul_comm h f, fps4Mul_comm h g]
    exact h1.trans (h2.trans h3)
  zero_mul f := (fps4Mul_comm (fun _ _ _ _ => 0) f).trans (fps4Mul_zero f)
  mul_zero := fps4Mul_zero
  natCast_zero := by
    funext a b c d
    change (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then ((0 : Nat) : R) else 0) = 0
    simp only [Nat.cast_zero, ite_self]
  natCast_succ n := by
    funext a b c d
    change (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then ((n + 1 : Nat) : R) else 0) =
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (n : R) else 0) +
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0)
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · rw [if_pos h, if_pos h, if_pos h, Nat.cast_succ]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  intCast_ofNat n := by
    funext a b c d
    change (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then ((Int.ofNat n : Int) : R) else 0) =
      (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then (n : R) else 0)
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · rw [if_pos h, if_pos h]; exact Ring.intCast_ofNat n
    · rw [if_neg h, if_neg h]
  intCast_negSucc n := by
    funext a b c d
    change (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then ((Int.negSucc n : Int) : R) else 0) =
      -(if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then ((n + 1 : Nat) : R) else 0)
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · rw [if_pos h, if_pos h]; exact Ring.intCast_negSucc n
    · rw [if_neg h, if_neg h, neg_zero]

/-! ## Section 3: Non-Zero-Divisor Lemmas in `S3 R` and `S4 R` -/

private theorem s3_unit_nzd {R : Type*} [CommRing R] (f g : S3 R) (v : R)
    (hunit : f 0 0 0 * v = 1) (hfg : f * g = 0) : g = 0 := by
  have hdeg : ∀ d a b c, a + b + c = d → g a b c = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b c habc
      have h0 : (f * g) a b c = 0 := congrFun (congrFun (congrFun hfg a) b) c
      change fps3Mul f g a b c = 0 at h0
      unfold fps3Mul at h0
      have hsingle :
          finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j => finSumLt (c + 1) (fun k =>
            f i j k * g (a - i) (b - j) (c - k)))) = f 0 0 0 * g a b c := by
        rw [finSumLt_single (k := 0) (by omega)]
        · rw [finSumLt_single (k := 0) (by omega)]
          · rw [finSumLt_single (k := 0) (by omega)]
            · simp only [Nat.sub_zero]
            · intro k hk hne
              simp only [Nat.sub_zero]; rw [ih (a + b + (c - k)) (by omega) a b (c - k) (by omega), mul_zero]
          · intro j hj hne
            refine finSumLt_eq_zero_of_all_zero fun k hk => ?_
            simp only [Nat.sub_zero]; rw [ih (a + (b - j) + (c - k)) (by omega) a (b - j) (c - k) (by omega), mul_zero]
        · intro i hi hne
          refine finSumLt_eq_zero_of_all_zero fun j hj =>
            finSumLt_eq_zero_of_all_zero fun k hk => ?_
          rw [ih ((a - i) + (b - j) + (c - k)) (by omega) (a - i) (b - j) (c - k) (by omega),
            mul_zero]
      rw [hsingle] at h0
      calc g a b c = 1 * g a b c := (one_mul _).symm
        _ = (f 0 0 0 * v) * g a b c := by rw [hunit]
        _ = v * (f 0 0 0 * g a b c) := by grind
        _ = v * 0 := by rw [h0]
        _ = 0 := mul_zero v
  funext a b c
  exact hdeg (a + b + c) a b c rfl

private theorem s4_unit_nzd {R : Type*} [CommRing R] (f g : S4 R) (v : R)
    (hunit : f 0 0 0 0 * v = 1) (hfg : f * g = 0) : g = 0 := by
  have hdeg : ∀ m a b c d, a + b + c + d = m → g a b c d = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b c d habcd
      have h0 : (f * g) a b c d = 0 := congrFun (congrFun (congrFun (congrFun hfg a) b) c) d
      change fps4Mul f g a b c d = 0 at h0
      unfold fps4Mul at h0
      have hsingle :
          finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
            finSumLt (c + 1) (fun k => finSumLt (d + 1) (fun l =>
              f i j k l * g (a - i) (b - j) (c - k) (d - l))))) = f 0 0 0 0 * g a b c d := by
        rw [finSumLt_single (k := 0) (by omega)]
        · rw [finSumLt_single (k := 0) (by omega)]
          · rw [finSumLt_single (k := 0) (by omega)]
            · rw [finSumLt_single (k := 0) (by omega)]
              · simp only [Nat.sub_zero]
              · intro l hl hne
                simp only [Nat.sub_zero]; rw [ih (a + b + c + (d - l)) (by omega) a b c (d - l) (by omega), mul_zero]
            · intro k hk hne
              refine finSumLt_eq_zero_of_all_zero fun l hl => ?_
              simp only [Nat.sub_zero]; rw [ih (a + b + (c - k) + (d - l)) (by omega) a b (c - k) (d - l) (by omega), mul_zero]
          · intro j hj hne
            refine finSumLt_eq_zero_of_all_zero fun k hk =>
              finSumLt_eq_zero_of_all_zero fun l hl => ?_
            simp only [Nat.sub_zero]; rw [ih (a + (b - j) + (c - k) + (d - l)) (by omega) a (b - j) (c - k) (d - l) (by omega), mul_zero]
        · intro i hi hne
          refine finSumLt_eq_zero_of_all_zero fun j hj =>
            finSumLt_eq_zero_of_all_zero fun k hk =>
              finSumLt_eq_zero_of_all_zero fun l hl => ?_
          rw [ih ((a - i) + (b - j) + (c - k) + (d - l)) (by omega)
            (a - i) (b - j) (c - k) (d - l) (by omega), mul_zero]
      rw [hsingle] at h0
      calc g a b c d = 1 * g a b c d := (one_mul _).symm
        _ = (f 0 0 0 0 * v) * g a b c d := by rw [hunit]
        _ = v * (f 0 0 0 0 * g a b c d) := by grind
        _ = v * 0 := by rw [h0]
        _ = 0 := mul_zero v
  funext a b c d
  exact hdeg (a + b + c + d) a b c d rfl

private theorem s4_linear_nzd_b {R : Type*} [CommRing R] (p g : S4 R)
    (hp0 : p 0 0 0 0 = 0) (hpb : p 0 1 0 0 = 1) (hpc : p 0 0 1 0 = 0) (hpd : p 0 0 0 1 = 0)
    (hpg : p * g = 0) : g = 0 := by
  have hdeg : ∀ m, ∀ k a b c d, a + b + c + d = m → m - b = k → g a b c d = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro a b c d habcd hmb
        have h0 : (p * g) a (b + 1) c d = 0 :=
          congrFun (congrFun (congrFun (congrFun hpg a) (b + 1)) c) d
        change fps4Mul p g a (b + 1) c d = 0 at h0
        unfold fps4Mul at h0
        have hterm : ∀ i j k' l, i ≤ a → j ≤ b + 1 → k' ≤ c → l ≤ d →
            (i, j, k', l) ≠ (0, 1, 0, 0) →
            p i j k' l * g (a - i) (b + 1 - j) (c - k') (d - l) = 0 := by
          intro i j k' l hi hj hk' hl hne
          by_cases hsum : i + j + k' + l = 0
          · have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            have hk0 : k' = 0 := by omega
            have hl0 : l = 0 := by omega
            rw [hi0, hj0, hk0, hl0, hp0, zero_mul]
          · by_cases hsum1 : i + j + k' + l = 1
            · by_cases hi1 : i = 1
              · have hj0 : j = 0 := by omega
                have hk0 : k' = 0 := by omega
                have hl0 : l = 0 := by omega
                rw [hi1, hj0, hk0, hl0]
                have ha1 : 1 ≤ a := by omega
                have hg0 : g (a - 1) (b + 1 - 0) (c - 0) (d - 0) = 0 :=
                  ihk (m - (b + 1)) (by omega) (a - 1) (b + 1) c d (by omega) (by omega)
                rw [hg0, mul_zero]
              · by_cases hj1 : j = 1
                · exfalso; apply hne
                  simp only [show i = 0 by omega, hj1, show k' = 0 by omega, show l = 0 by omega]
                · by_cases hk1 : k' = 1
                  · have hi0 : i = 0 := by omega
                    have hj0 : j = 0 := by omega
                    have hl0 : l = 0 := by omega
                    rw [hi0, hj0, hk1, hl0, hpc, zero_mul]
                  · have hi0 : i = 0 := by omega
                    have hj0 : j = 0 := by omega
                    have hk0 : k' = 0 := by omega
                    have hl1 : l = 1 := by omega
                    rw [hi0, hj0, hk0, hl1, hpd, zero_mul]
            · have hlt : (a - i) + (b + 1 - j) + (c - k') + (d - l) < m := by omega
              rw [ihm _ hlt _ (a - i) (b + 1 - j) (c - k') (d - l) rfl rfl, mul_zero]
        have hsingle :
            finSumLt (a + 1) (fun i => finSumLt (b + 2) (fun j =>
              finSumLt (c + 1) (fun k' => finSumLt (d + 1) (fun l =>
                p i j k' l * g (a - i) (b + 1 - j) (c - k') (d - l))))) =
            p 0 1 0 0 * g a b c d := by
          rw [finSumLt_single (k := 0) (by omega)]
          · rw [finSumLt_single (k := 1) (by omega)]
            · rw [finSumLt_single (k := 0) (by omega)]
              · rw [finSumLt_single (k := 0) (by omega)]
                · simp only [Nat.sub_zero, Nat.add_sub_cancel]
                · intro l hl hne
                  exact hterm 0 1 0 l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
              · intro k' hk' hne
                refine finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm 0 1 k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
            · intro j hj hne
              refine finSumLt_eq_zero_of_all_zero fun k' hk' =>
                finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm 0 j k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
          · intro i hi hne
            refine finSumLt_eq_zero_of_all_zero fun j hj =>
              finSumLt_eq_zero_of_all_zero fun k' hk' =>
                finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm i j k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
        rw [hsingle, hpb, one_mul] at h0
        exact h0
  funext a b c d
  exact hdeg (a + b + c + d) ((a + b + c + d) - b) a b c d rfl rfl

private theorem s4_linear_nzd_c {R : Type*} [CommRing R] (p g : S4 R)
    (hp0 : p 0 0 0 0 = 0) (hpc : p 0 0 1 0 = 1) (hpd : p 0 0 0 1 = 0)
    (hpg : p * g = 0) : g = 0 := by
  have hdeg : ∀ m, ∀ k a b c d, a + b + c + d = m → m - c = k → g a b c d = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro a b c d habcd hmc
        have h0 : (p * g) a b (c + 1) d = 0 :=
          congrFun (congrFun (congrFun (congrFun hpg a) b) (c + 1)) d
        change fps4Mul p g a b (c + 1) d = 0 at h0
        unfold fps4Mul at h0
        have hterm : ∀ i j k' l, i ≤ a → j ≤ b → k' ≤ c + 1 → l ≤ d →
            (i, j, k', l) ≠ (0, 0, 1, 0) →
            p i j k' l * g (a - i) (b - j) (c + 1 - k') (d - l) = 0 := by
          intro i j k' l hi hj hk' hl hne
          by_cases hsum : i + j + k' + l = 0
          · have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            have hk0 : k' = 0 := by omega
            have hl0 : l = 0 := by omega
            rw [hi0, hj0, hk0, hl0, hp0, zero_mul]
          · by_cases hsum1 : i + j + k' + l = 1
            · by_cases hk1 : k' = 1
              · exfalso; apply hne
                simp only [show i = 0 by omega, show j = 0 by omega, hk1, show l = 0 by omega]
              · by_cases hl1 : l = 1
                · have hi0 : i = 0 := by omega
                  have hj0 : j = 0 := by omega
                  have hk0 : k' = 0 := by omega
                  rw [hi0, hj0, hk0, hl1, hpd, zero_mul]
                · have hk0 : k' = 0 := by omega
                  have hl0 : l = 0 := by omega
                  have hab1 : 1 ≤ a + b := by omega
                  have hg0 : g (a - i) (b - j) (c + 1 - k') (d - l) = 0 :=
                    ihk (m - (c + 1)) (by omega) (a - i) (b - j) (c + 1 - k') (d - l)
                      (by omega) (by omega)
                  rw [hg0, mul_zero]
            · have hlt : (a - i) + (b - j) + (c + 1 - k') + (d - l) < m := by omega
              rw [ihm _ hlt _ (a - i) (b - j) (c + 1 - k') (d - l) rfl rfl, mul_zero]
        have hsingle :
            finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
              finSumLt (c + 2) (fun k' => finSumLt (d + 1) (fun l =>
                p i j k' l * g (a - i) (b - j) (c + 1 - k') (d - l))))) =
            p 0 0 1 0 * g a b c d := by
          rw [finSumLt_single (k := 0) (by omega)]
          · rw [finSumLt_single (k := 0) (by omega)]
            · rw [finSumLt_single (k := 1) (by omega)]
              · rw [finSumLt_single (k := 0) (by omega)]
                · simp only [Nat.sub_zero, Nat.add_sub_cancel]
                · intro l hl hne
                  exact hterm 0 0 1 l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
              · intro k' hk' hne
                refine finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm 0 0 k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
            · intro j hj hne
              refine finSumLt_eq_zero_of_all_zero fun k' hk' =>
                finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm 0 j k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
          · intro i hi hne
            refine finSumLt_eq_zero_of_all_zero fun j hj =>
              finSumLt_eq_zero_of_all_zero fun k' hk' =>
                finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm i j k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
        rw [hsingle, hpc, one_mul] at h0
        exact h0
  funext a b c d
  exact hdeg (a + b + c + d) ((a + b + c + d) - c) a b c d rfl rfl

private theorem s4_linear_nzd_d {R : Type*} [CommRing R] (p g : S4 R)
    (hp0 : p 0 0 0 0 = 0) (hpd : p 0 0 0 1 = 1)
    (hpg : p * g = 0) : g = 0 := by
  have hdeg : ∀ m, ∀ k a b c d, a + b + c + d = m → m - d = k → g a b c d = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro a b c d habcd hmd
        have h0 : (p * g) a b c (d + 1) = 0 :=
          congrFun (congrFun (congrFun (congrFun hpg a) b) c) (d + 1)
        change fps4Mul p g a b c (d + 1) = 0 at h0
        unfold fps4Mul at h0
        have hterm : ∀ i j k' l, i ≤ a → j ≤ b → k' ≤ c → l ≤ d + 1 →
            (i, j, k', l) ≠ (0, 0, 0, 1) →
            p i j k' l * g (a - i) (b - j) (c - k') (d + 1 - l) = 0 := by
          intro i j k' l hi hj hk' hl hne
          by_cases hsum : i + j + k' + l = 0
          · have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            have hk0 : k' = 0 := by omega
            have hl0 : l = 0 := by omega
            rw [hi0, hj0, hk0, hl0, hp0, zero_mul]
          · by_cases hsum1 : i + j + k' + l = 1
            · by_cases hl1 : l = 1
              · exfalso; apply hne
                simp only [show i = 0 by omega, show j = 0 by omega, show k' = 0 by omega, hl1]
              · have hl0 : l = 0 := by omega
                have habc1 : 1 ≤ a + b + c := by omega
                have hg0 : g (a - i) (b - j) (c - k') (d + 1 - l) = 0 :=
                  ihk (m - (d + 1)) (by omega) (a - i) (b - j) (c - k') (d + 1 - l)
                    (by omega) (by omega)
                rw [hg0, mul_zero]
            · have hlt : (a - i) + (b - j) + (c - k') + (d + 1 - l) < m := by omega
              rw [ihm _ hlt _ (a - i) (b - j) (c - k') (d + 1 - l) rfl rfl, mul_zero]
        have hsingle :
            finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
              finSumLt (c + 1) (fun k' => finSumLt (d + 2) (fun l =>
                p i j k' l * g (a - i) (b - j) (c - k') (d + 1 - l))))) =
            p 0 0 0 1 * g a b c d := by
          rw [finSumLt_single (k := 0) (by omega)]
          · rw [finSumLt_single (k := 0) (by omega)]
            · rw [finSumLt_single (k := 0) (by omega)]
              · rw [finSumLt_single (k := 1) (by omega)]
                · simp only [Nat.sub_zero, Nat.add_sub_cancel]
                · intro l hl hne
                  exact hterm 0 0 0 l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
              · intro k' hk' hne
                refine finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm 0 0 k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
            · intro j hj hne
              refine finSumLt_eq_zero_of_all_zero fun k' hk' =>
                finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm 0 j k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
          · intro i hi hne
            refine finSumLt_eq_zero_of_all_zero fun j hj =>
              finSumLt_eq_zero_of_all_zero fun k' hk' =>
                finSumLt_eq_zero_of_all_zero fun l hl =>
                  hterm i j k' l (by omega) (by omega) (by omega) (by omega)
                    (by simp [hne])
        rw [hsingle, hpd, one_mul] at h0
        exact h0
  funext a b c d
  exact hdeg (a + b + c + d) ((a + b + c + d) - d) a b c d rfl rfl

/-! ## Section 4: `eulerSqrt` and `eulerFGL` Basic Properties -/

private theorem eulerSqrtEven_zero {R : Type*} [CommRing R] (u δ ε : R) :
    eulerSqrtEven u δ ε 0 = 1 := by unfold eulerSqrtEven; rfl

private theorem eulerSqrtEven_one {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    eulerSqrtEven u δ ε 1 = -δ := by
  simp only [eulerSqrtEven, eulerRadCoeff, finSumBelow, sub_zero]
  grind

private theorem eulerSqrtEven_two {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    2 * eulerSqrtEven u δ ε 2 = ε - δ ^ 2 := by
  have h1 := eulerSqrtEven_one u δ ε hu
  have h2 : eulerSqrtEven u δ ε 2 = u * (ε - (0 + eulerSqrtEven u δ ε 1 * eulerSqrtEven u δ ε 1)) := by
    conv_lhs => unfold eulerSqrtEven
    rfl
  rw [h2, h1]
  grind

private theorem eulerSqrtEven_sq {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) (m : Nat) :
    finSumLt (m + 1) (fun j => eulerSqrtEven u δ ε j * eulerSqrtEven u δ ε (m - j)) =
    eulerRadCoeff δ ε m := by
  cases m with
  | zero =>
    simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, eulerSqrtEven_zero,
      eulerRadCoeff, mul_one]
  | succ m =>
    rw [finSumLt_succ, finSumLt_shift, Nat.sub_zero, Nat.sub_self, eulerSqrtEven_zero,
      one_mul, mul_one]
    have hcongr :
        finSumLt m (fun i => eulerSqrtEven u δ ε (i + 1) * eulerSqrtEven u δ ε (m + 1 - (i + 1))) =
        finSumLt m (fun i => eulerSqrtEven u δ ε (i + 1) * eulerSqrtEven u δ ε (m - i)) := by
      refine finSumLt_congr fun i _ => ?_
      have : m + 1 - (i + 1) = m - i := by omega
      rw [this]
    rw [hcongr]
    have hdef : eulerSqrtEven u δ ε (m + 1) =
        u * (eulerRadCoeff δ ε (m + 1) -
          finSumLt m (fun j => eulerSqrtEven u δ ε (j + 1) * eulerSqrtEven u δ ε (m - j))) := by
      rw [eulerSqrtEven, finSumBelow_eq_finSumLt]
    rw [hdef]
    grind

private theorem eulerSqrt_sq_coeff {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) (n : Nat) :
    finSumLt (n + 1) (fun i => eulerSqrt u δ ε i * eulerSqrt u δ ε (n - i)) =
    if n = 0 then 1 else if n = 2 then -(2 * δ) else if n = 4 then ε else 0 := by
  by_cases hn : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    subst hm
    have hsplit : ∀ k,
        finSumLt (2 * k + 1) (fun i => eulerSqrt u δ ε i * eulerSqrt u δ ε (2 * m - i)) =
        finSumLt (k + 1) (fun j =>
          eulerSqrtEven u δ ε j * eulerSqrtEven u δ ε (m - j)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.mul_zero, finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero,
          eulerSqrt, Nat.zero_mod, ite_true, Nat.zero_div]
        have hm2 : (2 * m) % 2 = 0 := by omega
        have hm2d : (2 * m) / 2 = m := by omega
        simp only [hm2, ite_true, hm2d]
      | succ k ih =>
        have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        rw [hstep, finSumLt_succ, finSumLt_succ, ih, finSumLt_succ]
        have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
        have hterm1 : eulerSqrt u δ ε (2 * k + 1) * eulerSqrt u δ ε (2 * m - (2 * k + 1)) = 0 := by
          simp only [eulerSqrt, hodd, ite_false, zero_mul]
        have heven1 : (2 * k + 2) % 2 = 0 := by omega
        have heven2 : (2 * m - (2 * k + 2)) % 2 = 0 := by omega
        have hdiv1 : (2 * k + 2) / 2 = k + 1 := by omega
        have hdiv2 : (2 * m - (2 * k + 2)) / 2 = m - (k + 1) := by omega
        rw [hterm1, add_zero]
        congr 1
        simp only [eulerSqrt, heven1, heven2, ite_true, hdiv1, hdiv2]
    rw [hsplit m, eulerSqrtEven_sq u δ ε hu m]
    rcases m with _ | _ | _ | m
    · simp only [Nat.mul_zero, eulerRadCoeff, ite_true]
    · simp only [eulerRadCoeff]; rfl
    · simp only [eulerRadCoeff]; rfl
    · have h0 : 2 * (m + 3) ≠ 0 := by omega
      have h2 : 2 * (m + 3) ≠ 2 := by omega
      have h4 : 2 * (m + 3) ≠ 4 := by omega
      simp only [eulerRadCoeff, h0, h2, h4, ite_false]
  · have h0 : n ≠ 0 := by omega
    have h2 : n ≠ 2 := by omega
    have h4 : n ≠ 4 := by omega
    simp only [h0, h2, h4, ite_false]
    refine finSumLt_eq_zero_of_all_zero fun i hi => ?_
    by_cases hi2 : i % 2 = 0
    · have hni : (n - i) % 2 ≠ 0 := by omega
      simp only [eulerSqrt, hni, ite_false, mul_zero]
    · simp only [eulerSqrt, hi2, ite_false, zero_mul]

private theorem eulerFGL_comm {R : Type*} [CommRing R] (u δ ε : R) (a b : Nat) :
    eulerFGL u δ ε a b = eulerFGL u δ ε b a := by
  unfold eulerFGL fps2Mul
  rw [finSumLt_comm]
  refine finSumLt_congr fun j _ => finSumLt_congr fun i _ => ?_
  have h1 : (if i = 1 then eulerSqrt u δ ε j else 0) + (if j = 1 then eulerSqrt u δ ε i else 0) =
      (if j = 1 then eulerSqrt u δ ε i else 0) + (if i = 1 then eulerSqrt u δ ε j else 0) :=
    add_comm _ _
  have h2 : (if a - i = b - j ∧ (a - i) % 2 = 0 then ε ^ ((a - i) / 2) else 0) =
      (if b - j = a - i ∧ (b - j) % 2 = 0 then ε ^ ((b - j) / 2) else 0) := by
    by_cases h : a - i = b - j
    · rw [h]
    · have h' : b - j ≠ a - i := fun heq => h heq.symm
      simp only [h, h', false_and, ite_false]
  dsimp only
  rw [h1, h2]

private theorem eulerFGL_unit_right {R : Type*} [CommRing R] (u δ ε : R) (b : Nat) :
    eulerFGL u δ ε 0 b = if b = 1 then 1 else 0 := by
  unfold eulerFGL fps2Mul
  rw [finSumLt_succ, finSumLt_zero, zero_add]
  dsimp only
  rw [finSumLt_single (k := b) (by omega)]
  · have h01 : (0 : Nat) ≠ 1 := by omega
    simp only [h01, ite_false, zero_add, Nat.sub_self, Nat.zero_mod, and_self, ite_true,
      Nat.zero_div, pow_zero, mul_one, eulerSqrt, eulerSqrtEven_zero]
  · intro j hj hne
    have hne' : (0 : Nat) ≠ b - j := by omega
    simp only [Nat.sub_zero, hne', false_and, ite_false, mul_zero]

private theorem eulerFGL_unit_left {R : Type*} [CommRing R] (u δ ε : R) (a : Nat) :
    eulerFGL u δ ε a 0 = if a = 1 then 1 else 0 := by
  rw [eulerFGL_comm, eulerFGL_unit_right]

private theorem eulerFGL_even_zero {R : Type*} [CommRing R] (u δ ε : R) {a b : Nat}
    (hab : (a + b) % 2 = 0) : eulerFGL u δ ε a b = 0 := by
  unfold eulerFGL fps2Mul
  refine finSumLt_eq_zero_of_all_zero fun i hi =>
    finSumLt_eq_zero_of_all_zero fun j hj => ?_
  by_cases h2 : a - i = b - j ∧ (a - i) % 2 = 0
  · have hij : (i + j) % 2 = 0 := by omega
    have hnum : (if i = 1 then eulerSqrt u δ ε j else 0) +
        (if j = 1 then eulerSqrt u δ ε i else 0) = 0 := by
      by_cases hi1 : i = 1
      · subst hi1
        have hj2 : j % 2 ≠ 0 := by omega
        have h12 : (1 : Nat) % 2 ≠ 0 := by omega
        simp only [eulerSqrt, hj2, h12, ite_false, ite_self, add_zero]
      · by_cases hj1 : j = 1
        · subst hj1
          have hi2 : i % 2 ≠ 0 := by omega
          simp only [hi1, ite_false, ite_true, zero_add, eulerSqrt, hi2]
        · simp only [hi1, hj1, ite_false, add_zero]
    dsimp only
    rw [hnum, zero_mul]
  · simp only [h2, ite_false, mul_zero]

private theorem eulerFGL_isOdd {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    IsOddFGL (eulerFGL u δ ε) := by
  intro n
  by_cases hn : n % 2 = 0
  · refine finSumLt_eq_zero_of_all_zero fun i hi => ?_
    rw [eulerFGL_even_zero u δ ε (by omega), mul_zero]
  · let S := finSumLt (n + 1) (fun i => (-1 : R) ^ (n - i) * eulerFGL u δ ε i (n - i))
    change S = 0
    have hrev : S = -S := by
      have h1 : S = finSumLt (n + 1) (fun i => (-1 : R) ^ i * eulerFGL u δ ε (n - i) i) := by
        rw [finSumLt_reverse]
        refine finSumLt_congr fun i hi => ?_
        have : n - (n - i) = i := by omega
        rw [this]
      have h2 : finSumLt (n + 1) (fun i => (-1 : R) ^ i * eulerFGL u δ ε (n - i) i) =
          finSumLt (n + 1) (fun i => (-1 : R) * ((-1 : R) ^ (n - i) * eulerFGL u δ ε i (n - i))) := by
        refine finSumLt_congr fun i hi => ?_
        rw [eulerFGL_comm u δ ε (n - i) i]
        have hpow : (-1 : R) ^ i = (-1 : R) * (-1 : R) ^ (n - i) := by
          have hsq : (-1 : R) ^ 2 = 1 := by grind
          by_cases hi2 : i % 2 = 0
          · obtain ⟨p, hp⟩ : ∃ p, i = 2 * p := ⟨i / 2, by omega⟩
            obtain ⟨q, hq⟩ : ∃ q, n - i = 2 * q + 1 := ⟨(n - i) / 2, by omega⟩
            rw [hq, hp, pow_succ (-1 : R) (2 * q), pow_mul, pow_mul, hsq, one_pow, one_pow]
            grind
          · obtain ⟨p, hp⟩ : ∃ p, i = 2 * p + 1 := ⟨i / 2, by omega⟩
            obtain ⟨q, hq⟩ : ∃ q, n - i = 2 * q := ⟨(n - i) / 2, by omega⟩
            rw [hq, hp, pow_succ (-1 : R) (2 * p), pow_mul, pow_mul, hsq, one_pow, one_pow]
            grind
        rw [hpow, mul_assoc]
      calc S = finSumLt (n + 1) (fun i => (-1 : R) ^ i * eulerFGL u δ ε (n - i) i) := h1
        _ = finSumLt (n + 1) (fun i => (-1 : R) * ((-1 : R) ^ (n - i) * eulerFGL u δ ε i (n - i))) := h2
        _ = (-1 : R) * S := finSumLt_mul_left _ _ _
        _ = -S := neg_one_mul S
    have h2S : 2 * S = 0 := by
      calc 2 * S = S + S := two_mul S
        _ = S + -S := congrArg (S + ·) hrev
        _ = 0 := add_neg_cancel S
    calc S = 1 * S := (one_mul S).symm
      _ = (2 * u) * S := by rw [hu]
      _ = u * (2 * S) := by grind
      _ = u * 0 := by rw [h2S]
      _ = 0 := mul_zero u

private theorem eulerFGL_1_2 {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    eulerFGL u δ ε 1 2 = -δ := by
  unfold eulerFGL fps2Mul
  simp only [finSumLt_succ, finSumLt_zero, zero_add]
  have h1 := eulerSqrtEven_one u δ ε hu
  have h0 := eulerSqrtEven_zero u δ ε
  have hs0 : eulerSqrt u δ ε 0 = 1 := by simp only [eulerSqrt, Nat.zero_mod, ite_true, Nat.zero_div, h0]
  have hs1 : eulerSqrt u δ ε 1 = 0 := by simp only [eulerSqrt, show (1 : Nat) % 2 ≠ 0 by omega, ite_false]
  have hs2 : eulerSqrt u δ ε 2 = -δ := by
    have : (2 : Nat) % 2 = 0 := rfl
    have : (2 : Nat) / 2 = 1 := rfl
    simp only [eulerSqrt, this, ite_true, h1]
  simp only [hs0, hs1, hs2]
  grind

private theorem eulerFGL_2_3 {R : Type*} [CommRing R] (u δ ε : R) :
    eulerFGL u δ ε 2 3 = ε := by
  unfold eulerFGL fps2Mul
  simp only [finSumLt_succ, finSumLt_zero, zero_add]
  have h0 := eulerSqrtEven_zero u δ ε
  have hs0 : eulerSqrt u δ ε 0 = 1 := by simp only [eulerSqrt, Nat.zero_mod, ite_true, Nat.zero_div, h0]
  have hs1 : eulerSqrt u δ ε 1 = 0 := by simp only [eulerSqrt, show (1 : Nat) % 2 ≠ 0 by omega, ite_false]
  have hs3 : eulerSqrt u δ ε 3 = 0 := by simp only [eulerSqrt, show (3 : Nat) % 2 ≠ 0 by omega, ite_false]
  simp only [hs0, hs1, hs3]
  grind

private theorem eulerFGL_1_4 {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    2 * eulerFGL u δ ε 1 4 = ε - δ ^ 2 := by
  have h2 := eulerSqrtEven_two u δ ε hu
  have hval : eulerFGL u δ ε 1 4 = eulerSqrtEven u δ ε 2 := by
    unfold eulerFGL fps2Mul
    simp only [finSumLt_succ, finSumLt_zero, zero_add]
    have hs1 : eulerSqrt u δ ε 1 = 0 := by simp only [eulerSqrt, show (1 : Nat) % 2 ≠ 0 by omega, ite_false]
    have hs4 : eulerSqrt u δ ε 4 = eulerSqrtEven u δ ε 2 := by
      have : (4 : Nat) % 2 = 0 := rfl
      have : (4 : Nat) / 2 = 2 := rfl
      simp only [eulerSqrt, this, ite_true]
    simp only [hs1, hs4]
    grind
  rw [hval, h2]

/-! ## Section 5: Composition Algebra & Associativity of `eulerFGL` -/

private def finSumS3 {R : Type*} [CommRing R] : Nat → (Nat → S3 R) → S3 R
  | 0, _ => 0
  | n + 1, f => finSumS3 n f + f n

private def smulS3 {R : Type*} [CommRing R] (r : R) (f : S3 R) : S3 R :=
  fun a b c => r * f a b c

private theorem finSumS3_apply {R : Type*} [CommRing R] (n : Nat) (f : Nat → S3 R) (a b c : Nat) :
    finSumS3 n f a b c = finSumLt n (fun k => f k a b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finSumS3 n f a b c + f n a b c = finSumLt n (fun k => f k a b c) + f n a b c
    rw [ih]

private theorem finSumS3_mul {R : Type*} [CommRing R] (n : Nat) (f : Nat → S3 R) (g : S3 R) :
    finSumS3 n f * g = finSumS3 n (fun k => f k * g) := by
  induction n with
  | zero => simp only [finSumS3, zero_mul]
  | succ n ih => simp only [finSumS3, right_distrib, ih]

private theorem mul_finSumS3 {R : Type*} [CommRing R] (g : S3 R) (n : Nat) (f : Nat → S3 R) :
    g * finSumS3 n f = finSumS3 n (fun k => g * f k) := by
  induction n with
  | zero => simp only [finSumS3, mul_zero]
  | succ n ih => simp only [finSumS3, left_distrib, ih]

private theorem smulS3_mul_smulS3 {R : Type*} [CommRing R] (r s : R) (f g : S3 R) :
    smulS3 r f * smulS3 s g = smulS3 (r * s) (f * g) := by
  funext a b c
  change fps3Mul (smulS3 r f) (smulS3 s g) a b c = (r * s) * fps3Mul f g a b c
  unfold fps3Mul smulS3
  rw [← finSumLt_mul_left]
  refine finSumLt_congr fun i _ => ?_
  rw [← finSumLt_mul_left]
  refine finSumLt_congr fun j _ => ?_
  rw [← finSumLt_mul_left]
  refine finSumLt_congr fun k _ => ?_
  grind

private theorem s3_mul_congr_le {R : Type*} [CommRing R] {f1 f2 g1 g2 : S3 R} {N : Nat}
    (hf : ∀ a b c, a + b + c ≤ N → f1 a b c = f2 a b c)
    (hg : ∀ a b c, a + b + c ≤ N → g1 a b c = g2 a b c)
    (a b c : Nat) (habc : a + b + c ≤ N) :
    (f1 * g1) a b c = (f2 * g2) a b c := by
  change fps3Mul f1 g1 a b c = fps3Mul f2 g2 a b c
  unfold fps3Mul
  refine finSumLt_congr fun i hi => finSumLt_congr fun j hj => finSumLt_congr fun k hk => ?_
  rw [hf i j k (by omega), hg (a - i) (b - j) (c - k) (by omega)]

private theorem fps3Pow_zero_of_lt {R : Type*} [CommRing R] {G : FPS3 R} (hG : G 0 0 0 = 0) :
    ∀ m a b c, a + b + c < m → fps3Pow G m a b c = 0 := by
  intro m
  induction m with
  | zero => intro a b c h; omega
  | succ m ih =>
    intro a b c habc
    change fps3Mul (fps3Pow G m) G a b c = 0
    unfold fps3Mul
    refine finSumLt_eq_zero_of_all_zero fun i hi =>
      finSumLt_eq_zero_of_all_zero fun j hj =>
        finSumLt_eq_zero_of_all_zero fun k hk => ?_
    by_cases h1 : i + j + k < m
    · rw [ih i j k h1, zero_mul]
    · have h2 : a - i = 0 ∧ b - j = 0 ∧ c - k = 0 := by omega
      rw [h2.1, h2.2.1, h2.2.2, hG, mul_zero]

private theorem fps3Mul_pow_zero_of_lt {R : Type*} [CommRing R] {G H : FPS3 R}
    (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) (m n a b c : Nat) (h : a + b + c < m + n) :
    fps3Mul (fps3Pow G m) (fps3Pow H n) a b c = 0 := by
  unfold fps3Mul
  refine finSumLt_eq_zero_of_all_zero fun i hi =>
    finSumLt_eq_zero_of_all_zero fun j hj =>
      finSumLt_eq_zero_of_all_zero fun k hk => ?_
  by_cases h1 : i + j + k < m
  · rw [fps3Pow_zero_of_lt hG m i j k h1, zero_mul]
  · have h2 : (a - i) + (b - j) + (c - k) < n := by omega
    rw [fps3Pow_zero_of_lt hH n (a - i) (b - j) (c - k) h2, mul_zero]

private def fps1Comp3 {R : Type*} [CommRing R] (p : FPS1 R) (G : S3 R) : S3 R :=
  fun a b c => finSumLt (a + b + c + 1) fun k => p k * (G ^ k) a b c

private theorem fps1Comp3_mul {R : Type*} [CommRing R] (p q : FPS1 R) (G : S3 R)
    (hG : G 0 0 0 = 0) :
    fps1Comp3 (fun n => finSumLt (n + 1) fun i => p i * q (n - i)) G =
    fps1Comp3 p G * fps1Comp3 q G := by
  funext a b c
  let N := a + b + c
  let P : S3 R := finSumS3 (N + 1) fun i => smulS3 (p i) (G ^ i)
  let Q : S3 R := finSumS3 (N + 1) fun j => smulS3 (q j) (G ^ j)
  have hP : ∀ i j k, i + j + k ≤ N → fps1Comp3 p G i j k = P i j k := by
    intro i j k hijk
    dsimp only [P]
    rw [finSumS3_apply]
    exact finSumLt_extend (by omega) fun m hm _ => by
      change p m * fps3Pow G m i j k = 0
      rw [fps3Pow_zero_of_lt hG m i j k (by omega), mul_zero]
  have hQ : ∀ i j k, i + j + k ≤ N → fps1Comp3 q G i j k = Q i j k := by
    intro i j k hijk
    dsimp only [Q]
    rw [finSumS3_apply]
    exact finSumLt_extend (by omega) fun m hm _ => by
      change q m * fps3Pow G m i j k = 0
      rw [fps3Pow_zero_of_lt hG m i j k (by omega), mul_zero]
  rw [s3_mul_congr_le hP hQ a b c (le_refl N)]
  have hPQ : P * Q =
      finSumS3 (N + 1) (fun i => finSumS3 (N + 1) (fun j => smulS3 (p i * q j) (G ^ (i + j)))) := by
    change finSumS3 (N + 1) (fun i => smulS3 (p i) (G ^ i)) *
      finSumS3 (N + 1) (fun j => smulS3 (q j) (G ^ j)) = _
    rw [finSumS3_mul]
    congr 1; funext i
    rw [mul_finSumS3]
    congr 1; funext j
    rw [smulS3_mul_smulS3, ← pow_add]
  rw [hPQ, finSumS3_apply]
  have hL :
      finSumLt (N + 1) (fun n =>
        (finSumLt (n + 1) fun i => p i * q (n - i)) * (G ^ n) a b c) =
      finSumLt (N + 1) (fun i => finSumLt (N - i + 1) (fun j =>
        (p i * q j) * (G ^ (i + j)) a b c)) := by
    have hca := finSumLt_cauchy_assoc (R := R) N (fun i j _ => (p i * q j) * (G ^ (i + j)) a b c)
    refine Eq.trans ?_ hca
    refine finSumLt_congr fun n hn => ?_
    rw [← finSumLt_mul_right]
    refine finSumLt_congr fun i hi => ?_
    have : i + (n - i) = n := by omega
    rw [this]
  change finSumLt (N + 1) (fun n =>
    (finSumLt (n + 1) fun i => p i * q (n - i)) * (G ^ n) a b c) = _
  rw [hL]
  refine finSumLt_congr fun i hi => ?_
  rw [finSumS3_apply]
  refine finSumLt_extend (by omega) fun j hj1 hj2 => ?_
  change (p i * q j) * fps3Pow G (i + j) a b c = 0
  rw [fps3Pow_zero_of_lt hG (i + j) a b c (by omega), mul_zero]

private theorem fps3Comp_mul {R : Type*} [CommRing R] (A B : FPS2 R) (G H : S3 R)
    (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) :
    (fps3Comp (fps2Mul A B) G H : S3 R) =
    (fps3Comp A G H : S3 R) * (fps3Comp B G H : S3 R) := by
  funext a b c
  let N := a + b + c
  let PA : S3 R := finSumS3 (N + 1) fun m => finSumS3 (N + 1) fun n => smulS3 (A m n) (G ^ m * H ^ n)
  let PB : S3 R := finSumS3 (N + 1) fun m => finSumS3 (N + 1) fun n => smulS3 (B m n) (G ^ m * H ^ n)
  have hPA : ∀ i j k, i + j + k ≤ N → fps3Comp A G H i j k = PA i j k := by
    intro i j k hijk
    dsimp only [PA]
    rw [finSumS3_apply]
    unfold fps3Comp
    refine Eq.trans ?_ (finSumLt_extend (m := i + j + k + 1) (by omega) fun m hm _ => ?_)
    · refine finSumLt_congr fun m hm => ?_
      rw [finSumS3_apply]
      refine finSumLt_extend (by omega) fun n hn _ => ?_
      rw [fps3Mul_pow_zero_of_lt hG hH m n i j k (by omega), mul_zero]
    · rw [finSumS3_apply]
      refine finSumLt_eq_zero_of_all_zero fun n _ => ?_
      change A m n * fps3Mul (fps3Pow G m) (fps3Pow H n) i j k = 0
      rw [fps3Mul_pow_zero_of_lt hG hH m n i j k (by omega), mul_zero]
  have hPB : ∀ i j k, i + j + k ≤ N → fps3Comp B G H i j k = PB i j k := by
    intro i j k hijk
    dsimp only [PB]
    rw [finSumS3_apply]
    unfold fps3Comp
    refine Eq.trans ?_ (finSumLt_extend (m := i + j + k + 1) (by omega) fun m hm _ => ?_)
    · refine finSumLt_congr fun m hm => ?_
      rw [finSumS3_apply]
      refine finSumLt_extend (by omega) fun n hn _ => ?_
      rw [fps3Mul_pow_zero_of_lt hG hH m n i j k (by omega), mul_zero]
    · rw [finSumS3_apply]
      refine finSumLt_eq_zero_of_all_zero fun n _ => ?_
      change B m n * fps3Mul (fps3Pow G m) (fps3Pow H n) i j k = 0
      rw [fps3Mul_pow_zero_of_lt hG hH m n i j k (by omega), mul_zero]
  rw [s3_mul_congr_le hPA hPB a b c (le_refl N)]
  have hPAPB : PA * PB =
      finSumS3 (N + 1) (fun m1 => finSumS3 (N + 1) (fun m2 =>
        finSumS3 (N + 1) (fun n1 => finSumS3 (N + 1) (fun n2 =>
          smulS3 (A m1 n1 * B m2 n2) (G ^ (m1 + m2) * H ^ (n1 + n2)))))) := by
    change (finSumS3 (N + 1) fun m1 => finSumS3 (N + 1) fun n1 => smulS3 (A m1 n1) (G ^ m1 * H ^ n1)) *
      (finSumS3 (N + 1) fun m2 => finSumS3 (N + 1) fun n2 => smulS3 (B m2 n2) (G ^ m2 * H ^ n2)) = _
    rw [finSumS3_mul]
    congr 1; funext m1
    rw [mul_finSumS3]
    congr 1; funext m2
    rw [finSumS3_mul]
    congr 1; funext n1
    rw [mul_finSumS3]
    congr 1; funext n2
    rw [smulS3_mul_smulS3]
    have hpow : (G ^ m1 * H ^ n1) * (G ^ m2 * H ^ n2) = G ^ (m1 + m2) * H ^ (n1 + n2) := by
      rw [pow_add, pow_add]; grind
    rw [hpow]
  rw [hPAPB, finSumS3_apply]
  have hL :
      fps3Comp (fps2Mul A B) G H a b c =
      finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
        fps2Mul A B m n * (G ^ m * H ^ n) a b c)) := by
    unfold fps3Comp
    refine finSumLt_congr fun m hm => ?_
    refine finSumLt_extend (by omega) fun n hn _ => ?_
    rw [fps3Mul_pow_zero_of_lt hG hH m n a b c (by omega), mul_zero]
  rw [hL]
  have hexpL :
      finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
        fps2Mul A B m n * (G ^ m * H ^ n) a b c)) =
      finSumLt (N + 1) (fun m1 => finSumLt (N - m1 + 1) (fun m2 =>
        finSumLt (N + 1) (fun n1 => finSumLt (N - n1 + 1) (fun n2 =>
          (A m1 n1 * B m2 n2) * (G ^ (m1 + m2) * H ^ (n1 + n2)) a b c)))) := by
    have h1 :
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
          fps2Mul A B m n * (G ^ m * H ^ n) a b c)) =
        finSumLt (N + 1) (fun m => finSumLt (m + 1) (fun m1 =>
          finSumLt (N + 1) (fun n => finSumLt (n + 1) (fun n1 =>
            (A m1 n1 * B (m - m1) (n - n1)) * (G ^ m * H ^ n) a b c)))) := by
      refine finSumLt_congr fun m _ => ?_
      have hinner :
          finSumLt (N + 1) (fun n => fps2Mul A B m n * (G ^ m * H ^ n) a b c) =
          finSumLt (N + 1) (fun n => finSumLt (m + 1) (fun m1 =>
            finSumLt (n + 1) (fun n1 =>
              (A m1 n1 * B (m - m1) (n - n1)) * (G ^ m * H ^ n) a b c))) := by
        refine finSumLt_congr fun n _ => ?_
        unfold fps2Mul
        rw [← finSumLt_mul_right]
        refine finSumLt_congr fun m1 _ => ?_
        rw [← finSumLt_mul_right]
      rw [hinner, finSumLt_comm (N + 1) (m + 1)]
    rw [h1]
    have hca1 := finSumLt_cauchy_assoc (R := R) N (fun m1 m2 _ =>
      finSumLt (N + 1) (fun n => finSumLt (n + 1) (fun n1 =>
        (A m1 n1 * B m2 (n - n1)) * (G ^ (m1 + m2) * H ^ n) a b c)))
    refine Eq.trans ?_ (Eq.trans hca1 ?_)
    · refine finSumLt_congr fun m _ => finSumLt_congr fun m1 hm1 => ?_
      have : m1 + (m - m1) = m := by omega
      rw [this]
    · refine finSumLt_congr fun m1 _ => finSumLt_congr fun m2 _ => ?_
      have hca2 := finSumLt_cauchy_assoc (R := R) N (fun n1 n2 _ =>
        (A m1 n1 * B m2 n2) * (G ^ (m1 + m2) * H ^ (n1 + n2)) a b c)
      refine Eq.trans ?_ hca2
      refine finSumLt_congr fun n _ => finSumLt_congr fun n1 hn1 => ?_
      have : n1 + (n - n1) = n := by omega
      rw [this]
  rw [hexpL]
  refine finSumLt_congr fun m1 _ => ?_
  rw [finSumS3_apply]
  refine (finSumLt_extend (by omega) fun m2 hm2 _ => ?_).trans (finSumLt_congr fun m2 _ => ?_)
  · refine finSumLt_eq_zero_of_all_zero fun n1 _ => ?_
    refine finSumLt_eq_zero_of_all_zero fun n2 _ => ?_
    change (A m1 n1 * B m2 n2) * fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c = 0
    rw [fps3Mul_pow_zero_of_lt hG hH (m1 + m2) (n1 + n2) a b c (by omega), mul_zero]
  · rw [finSumS3_apply]
    refine finSumLt_congr fun n1 _ => ?_
    rw [finSumS3_apply]
    refine finSumLt_extend (by omega) fun n2 hn2 _ => ?_
    change (A m1 n1 * B m2 n2) * fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c = 0
    rw [fps3Mul_pow_zero_of_lt hG hH (m1 + m2) (n1 + n2) a b c (by omega), mul_zero]

private theorem fps3Comp_euler_relation {R : Type*} [CommRing R] (u δ ε : R) (G H : S3 R)
    (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) :
    (fps3Comp (eulerFGL u δ ε) G H : S3 R) * (1 - smulS3 ε (G ^ 2 * H ^ 2)) =
    G * fps1Comp3 (eulerSqrt u δ ε) H + H * fps1Comp3 (eulerSqrt u δ ε) G := by
  let A : FPS2 R := fun a b =>
    (if a = 1 then eulerSqrt u δ ε b else 0) + (if b = 1 then eulerSqrt u δ ε a else 0)
  let B : FPS2 R := fun a b => if a = b ∧ a % 2 = 0 then ε ^ (a / 2) else 0
  let D : FPS2 R := fun a b =>
    (if a = 0 ∧ b = 0 then 1 else 0) + (if a = 2 ∧ b = 2 then -ε else 0)
  have hBD : fps2Mul B D = fun a b => if a = 0 ∧ b = 0 then 1 else 0 := by
    funext a b
    unfold fps2Mul
    by_cases h00 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h00
      simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, B, D, Nat.zero_mod,
        and_self, ite_true, Nat.zero_div, pow_zero]
      have h02 : (0 : Nat) ≠ 2 := by omega
      simp only [h02, ite_false, add_zero, mul_one]
    · simp only [h00, ite_false]
      have hinner : ∀ i, i ≤ a →
          finSumLt (b + 1) (fun j => B i j * D (a - i) (b - j)) =
          (if a - i = 0 then B i b else 0) +
          (if a - i = 2 ∧ 2 ≤ b then B i (b - 2) * (-ε) else 0) := by
        intro i hi
        have hsplit : ∀ j, j ≤ b →
            B i j * D (a - i) (b - j) =
            (if a - i = 0 ∧ b - j = 0 then B i j else 0) +
            (if a - i = 2 ∧ b - j = 2 then B i j * (-ε) else 0) := by
          intro j hj
          simp only [D, mul_add]
          congr 1
          · by_cases h : a - i = 0 ∧ b - j = 0 <;> simp [h]
          · by_cases h : a - i = 2 ∧ b - j = 2 <;> simp [h]
        rw [finSumLt_congr fun j hj => hsplit j (by omega), finSumLt_add]
        congr 1
        · rw [finSumLt_single (k := b) (by omega)]
          · simp only [Nat.sub_self, and_true]
          · intro j hj hne
            have : b - j ≠ 0 := by omega
            simp only [this, and_false, ite_false]
        · by_cases hb2 : 2 ≤ b
          · rw [finSumLt_single (k := b - 2) (by omega)]
            · have : b - (b - 2) = 2 := by omega
              simp only [this, hb2, and_true]
            · intro j hj hne
              have : b - j ≠ 2 := by omega
              simp only [this, and_false, ite_false]
          · simp only [hb2, and_false, ite_false]
            refine finSumLt_eq_zero_of_all_zero fun j hj => ?_
            have : b - j ≠ 2 := by omega
            simp only [this, and_false, ite_false]
      rw [finSumLt_congr fun i hi => hinner i (by omega), finSumLt_add]
      have h1 : finSumLt (a + 1) (fun i => if a - i = 0 then B i b else 0) = B a b := by
        rw [finSumLt_single (k := a) (by omega)]
        · simp only [Nat.sub_self, ite_true]
        · intro i hi hne
          have : a - i ≠ 0 := by omega
          simp only [this, ite_false]
      have h2 : finSumLt (a + 1) (fun i => if a - i = 2 ∧ 2 ≤ b then B i (b - 2) * (-ε) else 0) =
          if 2 ≤ a ∧ 2 ≤ b then B (a - 2) (b - 2) * (-ε) else 0 := by
        by_cases ha2 : 2 ≤ a
        · rw [finSumLt_single (k := a - 2) (by omega)]
          · have : a - (a - 2) = 2 := by omega
            simp only [this, ha2, true_and]
          · intro i hi hne
            have : a - i ≠ 2 := by omega
            simp only [this, false_and, ite_false]
        · simp only [ha2, false_and, ite_false]
          refine finSumLt_eq_zero_of_all_zero fun i hi => ?_
          have : a - i ≠ 2 := by omega
          simp only [this, false_and, ite_false]
      rw [h1, h2]
      by_cases hab : a = b ∧ a % 2 = 0
      · obtain ⟨rfl, ha2m⟩ := hab
        have ha2 : 2 ≤ a := by omega
        have ha2m' : (a - 2) % 2 = 0 := by omega
        simp only [ha2, ha2m, ha2m', and_self, ite_true, B]
        have hdiv : a / 2 = (a - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        grind
      · simp only [B, hab, ite_false, zero_add]
        by_cases h2ab : 2 ≤ a ∧ 2 ≤ b
        · have hab2 : ¬ (a - 2 = b - 2 ∧ (a - 2) % 2 = 0) := by omega
          simp only [h2ab, and_self, ite_true, hab2, ite_false, zero_mul]
        · simp only [h2ab, ite_false]
  have hcompD : (fps3Comp D G H : S3 R) = 1 - smulS3 ε (G ^ 2 * H ^ 2) := by
    funext a b c
    unfold fps3Comp
    have hsplit : ∀ m, m < a + b + c + 1 →
        finSumLt (a + b + c + 1 - m) (fun n => D m n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c) =
        (if m = 0 then (1 : S3 R) a b c else 0) +
        (if m = 2 ∧ 2 + 2 ≤ a + b + c then (-ε) * (G ^ 2 * H ^ 2) a b c else 0) := by
      intro m hm
      have hterm : ∀ n, n < a + b + c + 1 - m →
          D m n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c =
          (if m = 0 ∧ n = 0 then (1 : S3 R) a b c else 0) +
          (if m = 2 ∧ n = 2 then (-ε) * (G ^ 2 * H ^ 2) a b c else 0) := by
        intro n hn
        simp only [D, right_distrib]
        congr 1
        · by_cases h : m = 0 ∧ n = 0
          · obtain ⟨rfl, rfl⟩ := h
            simp only [and_self, ite_true, one_mul]
            change fps3Mul fps3One fps3One a b c = fps3One a b c
            rw [fps3Mul_one]
          · simp only [h, ite_false, zero_mul]
        · by_cases h : m = 2 ∧ n = 2
          · obtain ⟨rfl, rfl⟩ := h
            simp only [and_self, ite_true]; rfl
          · simp only [h, ite_false, zero_mul]
      rw [finSumLt_congr hterm, finSumLt_add]
      congr 1
      · rw [finSumLt_single (k := 0) (by omega)]
        · simp only [and_true]
        · intro n hn hne
          simp only [hne, and_false, ite_false]
      · by_cases h2 : 2 < a + b + c + 1 - m
        · rw [finSumLt_single (k := 2) h2]
          · by_cases hm2 : m = 2
            · subst hm2
              have h4 : 2 + 2 ≤ a + b + c := by omega
              simp only [h4, and_self, ite_true]
            · simp only [hm2, false_and, ite_false]
          · intro n hn hne
            simp only [hne, and_false, ite_false]
        · have hnot : ¬ (m = 2 ∧ 2 + 2 ≤ a + b + c) := by omega
          simp only [hnot, ite_false]
          refine finSumLt_eq_zero_of_all_zero fun n hn => ?_
          have : n ≠ 2 := by omega
          simp only [this, and_false, ite_false]
    rw [finSumLt_congr hsplit, finSumLt_add]
    have h1 : finSumLt (a + b + c + 1) (fun m => if m = 0 then (1 : S3 R) a b c else 0) =
        (1 : S3 R) a b c := by
      rw [finSumLt_single (k := 0) (by omega)]
      · simp only [ite_true]
      · intro m hm hne; simp only [hne, ite_false]
    have h2 : finSumLt (a + b + c + 1) (fun m =>
        if m = 2 ∧ 2 + 2 ≤ a + b + c then (-ε) * (G ^ 2 * H ^ 2) a b c else 0) =
        (-ε) * (G ^ 2 * H ^ 2) a b c := by
      by_cases h4 : 2 + 2 ≤ a + b + c
      · rw [finSumLt_single (k := 2) (by omega)]
        · simp only [h4, and_self, ite_true]
        · intro m hm hne; simp only [hne, false_and, ite_false]
      · have hzero : (G ^ 2 * H ^ 2) a b c = 0 :=
          fps3Mul_pow_zero_of_lt hG hH 2 2 a b c (by omega)
        rw [hzero, mul_zero]
        refine finSumLt_eq_zero_of_all_zero fun m hm => ?_
        simp only [h4, and_false, ite_false]
    rw [h1, h2]
    change (1 : S3 R) a b c + (-ε) * (G ^ 2 * H ^ 2) a b c =
      (1 : S3 R) a b c - ε * (G ^ 2 * H ^ 2) a b c
    grind
  have hcomp1 : (fps3Comp (fun a b => if a = 0 ∧ b = 0 then 1 else 0) G H : S3 R) = 1 := by
    funext a b c
    unfold fps3Comp
    rw [finSumLt_single (k := 0) (by omega)]
    · rw [finSumLt_single (k := 0) (by omega)]
      · simp only [and_self, ite_true, one_mul]
        change fps3Mul fps3One fps3One a b c = fps3One a b c
        rw [fps3Mul_one]
      · intro n hn hne; simp only [hne, and_false, ite_false, zero_mul]
    · intro m hm hne
      refine finSumLt_eq_zero_of_all_zero fun n hn => ?_
      simp only [hne, false_and, ite_false, zero_mul]
  have hcompA : (fps3Comp A G H : S3 R) =
      G * fps1Comp3 (eulerSqrt u δ ε) H + H * fps1Comp3 (eulerSqrt u δ ε) G := by
    funext a b c
    let N := a + b + c
    have hL : fps3Comp A G H a b c =
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n => A m n * (G ^ m * H ^ n) a b c)) := by
      unfold fps3Comp
      refine finSumLt_congr fun m hm => ?_
      refine finSumLt_extend (by omega) fun n hn _ => ?_
      rw [fps3Mul_pow_zero_of_lt hG hH m n a b c (by omega), mul_zero]
    rw [hL]
    have hsplit :
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n => A m n * (G ^ m * H ^ n) a b c)) =
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
          (if m = 1 then eulerSqrt u δ ε n * (G * H ^ n) a b c else 0))) +
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
          (if n = 1 then eulerSqrt u δ ε m * (G ^ m * H) a b c else 0))) := by
      rw [← finSumLt_add]
      refine finSumLt_congr fun m _ => ?_
      rw [← finSumLt_add]
      refine finSumLt_congr fun n _ => ?_
      simp only [A, right_distrib]
      congr 1
      · by_cases hm : m = 1
        · subst hm; simp only [ite_true, pow_one]
        · simp only [hm, ite_false, zero_mul]
      · by_cases hn : n = 1
        · subst hn; simp only [ite_true, pow_one]
        · simp only [hn, ite_false, zero_mul]
    rw [hsplit]
    have hpart1 :
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
          if m = 1 then eulerSqrt u δ ε n * (G * H ^ n) a b c else 0)) =
        (G * fps1Comp3 (eulerSqrt u δ ε) H) a b c := by
      let S := finSumS3 (N + 1) fun n => smulS3 (eulerSqrt u δ ε n) (H ^ n)
      have hS : ∀ i j k, i + j + k ≤ N → fps1Comp3 (eulerSqrt u δ ε) H i j k = S i j k := by
        intro i j k hijk
        dsimp only [S]
        rw [finSumS3_apply]
        exact finSumLt_extend (by omega) fun n hn _ => by
          change eulerSqrt u δ ε n * fps3Pow H n i j k = 0
          rw [fps3Pow_zero_of_lt hH n i j k (by omega), mul_zero]
      rw [s3_mul_congr_le (fun _ _ _ _ => rfl) hS a b c (le_refl N)]
      have hGS : G * S = finSumS3 (N + 1) fun n => smulS3 (eulerSqrt u δ ε n) (G * H ^ n) := by
        change G * finSumS3 (N + 1) (fun n => smulS3 (eulerSqrt u δ ε n) (H ^ n)) = _
        rw [mul_finSumS3]
        congr 1; funext n
        have : G = smulS3 1 G := by funext i j k; exact (one_mul _).symm
        conv_lhs => rw [this, smulS3_mul_smulS3, one_mul]
      rw [hGS, finSumS3_apply]
      by_cases hN1 : 1 ≤ N
      · rw [finSumLt_single (k := 1) (by omega)]
        · simp only [ite_true]; rfl
        · intro m hm hne
          exact finSumLt_eq_zero_of_all_zero fun n _ => by simp only [hne, ite_false]
      · have hN0 : N = 0 := by omega
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        have hc0 : c = 0 := by omega
        subst ha0 hb0 hc0
        have hLHS : finSumLt (0 + 0 + 0 + 1) (fun m => finSumLt (0 + 0 + 0 + 1) (fun n =>
            if m = 1 then eulerSqrt u δ ε n * (G * H ^ n) 0 0 0 else 0)) = 0 := by
          simp only [finSumLt_succ, finSumLt_zero, zero_add]
          have : (0 : Nat) ≠ 1 := by omega
          simp only [this, ite_false]
        rw [hLHS]
        symm
        refine finSumLt_eq_zero_of_all_zero fun n _ => ?_
        change eulerSqrt u δ ε n * fps3Mul G (fps3Pow H n) 0 0 0 = 0
        unfold fps3Mul
        simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, hG, zero_mul, mul_zero]
    have hpart2 :
        finSumLt (N + 1) (fun m => finSumLt (N + 1) (fun n =>
          if n = 1 then eulerSqrt u δ ε m * (G ^ m * H) a b c else 0)) =
        (H * fps1Comp3 (eulerSqrt u δ ε) G) a b c := by
      let S := finSumS3 (N + 1) fun m => smulS3 (eulerSqrt u δ ε m) (G ^ m)
      have hS : ∀ i j k, i + j + k ≤ N → fps1Comp3 (eulerSqrt u δ ε) G i j k = S i j k := by
        intro i j k hijk
        dsimp only [S]
        rw [finSumS3_apply]
        exact finSumLt_extend (by omega) fun m hm _ => by
          change eulerSqrt u δ ε m * fps3Pow G m i j k = 0
          rw [fps3Pow_zero_of_lt hG m i j k (by omega), mul_zero]
      rw [s3_mul_congr_le (fun _ _ _ _ => rfl) hS a b c (le_refl N)]
      have hHS : H * S = finSumS3 (N + 1) fun m => smulS3 (eulerSqrt u δ ε m) (G ^ m * H) := by
        change H * finSumS3 (N + 1) (fun m => smulS3 (eulerSqrt u δ ε m) (G ^ m)) = _
        rw [mul_finSumS3]
        congr 1; funext m
        have : H = smulS3 1 H := by funext i j k; exact (one_mul _).symm
        conv_lhs => rw [this, smulS3_mul_smulS3, one_mul, mul_comm H]
      rw [hHS, finSumS3_apply]
      rw [finSumLt_comm]
      by_cases hN1 : 1 ≤ N
      · rw [finSumLt_single (k := 1) (by omega)]
        · simp only [ite_true]; rfl
        · intro n hn hne
          exact finSumLt_eq_zero_of_all_zero fun m _ => by simp only [hne, ite_false]
      · have hN0 : N = 0 := by omega
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        have hc0 : c = 0 := by omega
        subst ha0 hb0 hc0
        have hLHS : finSumLt (0 + 0 + 0 + 1) (fun n => finSumLt (0 + 0 + 0 + 1) (fun m =>
            if n = 1 then eulerSqrt u δ ε m * (G ^ m * H) 0 0 0 else 0)) = 0 := by
          simp only [finSumLt_succ, finSumLt_zero, zero_add]
          have : (0 : Nat) ≠ 1 := by omega
          simp only [this, ite_false]
        rw [hLHS]
        symm
        refine finSumLt_eq_zero_of_all_zero fun m _ => ?_
        change eulerSqrt u δ ε m * fps3Mul (fps3Pow G m) H 0 0 0 = 0
        unfold fps3Mul
        simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, hH, mul_zero]
    rw [hpart1, hpart2]; rfl
  have hF : eulerFGL u δ ε = fps2Mul A B := rfl
  rw [hF, fps3Comp_mul A B G H hG hH, ← hcompD, mul_assoc, ← fps3Comp_mul B D G H hG hH,
    hBD, hcomp1, mul_one, hcompA]

private theorem fps1Comp3_eulerSqrt_sq {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1)
    (G : S3 R) (hG : G 0 0 0 = 0) :
    (fps1Comp3 (eulerSqrt u δ ε) G) ^ 2 =
    1 - smulS3 (2 * δ) (G ^ 2) + smulS3 ε (G ^ 4) := by
  rw [sq, ← fps1Comp3_mul _ _ G hG]
  funext a b c
  change finSumLt (a + b + c + 1) (fun n =>
    (finSumLt (n + 1) fun i => eulerSqrt u δ ε i * eulerSqrt u δ ε (n - i)) * (G ^ n) a b c) = _
  rw [finSumLt_congr fun n _ => by rw [eulerSqrt_sq_coeff u δ ε hu n]]
  have hsplit : ∀ n,
      (if n = 0 then (1 : R) else if n = 2 then -(2 * δ) else if n = 4 then ε else 0) * (G ^ n) a b c =
      (if n = 0 then (1 : S3 R) a b c else 0) +
      (if n = 2 then (-(2 * δ)) * (G ^ 2) a b c else 0) +
      (if n = 4 then ε * (G ^ 4) a b c else 0) := by
    intro n
    rcases n with _ | _ | _ | _ | _ | n <;> simp [pow_zero]
  rw [finSumLt_congr fun n _ => hsplit n, finSumLt_add, finSumLt_add]
  have h0 : finSumLt (a + b + c + 1) (fun n => if n = 0 then (1 : S3 R) a b c else 0) =
      (1 : S3 R) a b c := by
    rw [finSumLt_single (k := 0) (by omega)]
    · simp only [ite_true]
    · intro n _ hne; simp only [hne, ite_false]
  have h2 : finSumLt (a + b + c + 1) (fun n => if n = 2 then -(2 * δ) * (G ^ 2) a b c else 0) =
      -(2 * δ) * (G ^ 2) a b c := by
    by_cases h : 2 ≤ a + b + c
    · rw [finSumLt_single (k := 2) (by omega)]
      · simp only [ite_true]
      · intro n _ hne; simp only [hne, ite_false]
    · have hzero : (G ^ 2) a b c = 0 := fps3Pow_zero_of_lt hG 2 a b c (by omega)
      rw [hzero, mul_zero]
      exact finSumLt_eq_zero_of_all_zero fun n hn => by
        have : n ≠ 2 := by omega
        simp only [this, ite_false]
  have h4 : finSumLt (a + b + c + 1) (fun n => if n = 4 then ε * (G ^ 4) a b c else 0) =
      ε * (G ^ 4) a b c := by
    by_cases h : 4 ≤ a + b + c
    · rw [finSumLt_single (k := 4) (by omega)]
      · simp only [ite_true]
      · intro n _ hne; simp only [hne, ite_false]
    · have hzero : (G ^ 4) a b c = 0 := fps3Pow_zero_of_lt hG 4 a b c (by omega)
      rw [hzero, mul_zero]
      exact finSumLt_eq_zero_of_all_zero fun n hn => by
        have : n ≠ 4 := by omega
        simp only [this, ite_false]
  rw [h0, h2, h4]
  change (1 : S3 R) a b c + -(2 * δ) * (G ^ 2) a b c + ε * (G ^ 4) a b c =
    (1 : S3 R) a b c - (2 * δ) * (G ^ 2) a b c + ε * (G ^ 4) a b c
  grind

private def fps3Y {R : Type*} [CommRing R] : S3 R :=
  fun a b c => if a = 0 ∧ b = 1 ∧ c = 0 then 1 else 0

private def constS3 {R : Type*} [CommRing R] (r : R) : S3 R :=
  smulS3 r 1

private theorem smulS3_eq_const_mul {R : Type*} [CommRing R] (r : R) (f : S3 R) :
    smulS3 r f = constS3 r * f := by
  have hf : f = smulS3 1 f := by funext a b c; exact (one_mul _).symm
  conv_rhs => rw [constS3, hf, smulS3_mul_smulS3, mul_one, one_mul]

private theorem fps3OfXY_eq_comp {R : Type*} [CommRing R] (F : FPS2 R) :
    (fps3OfXY F : S3 R) = fps3Comp F (fps3X : S3 R) (fps3Y : S3 R) := by
  funext a b c
  have hXpow : ∀ m i j k, fps3Pow (fps3X : S3 R) m i j k = if i = m ∧ j = 0 ∧ k = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => intro i j k; rfl
    | succ m ih =>
      intro i j k
      change fps3Mul (fps3Pow (fps3X : S3 R) m) fps3X i j k = _
      unfold fps3Mul
      by_cases hi : i = m + 1 ∧ j = 0 ∧ k = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hi
        simp only [and_self, ite_true]
        rw [finSumLt_single (k := m) (by omega)]
        · simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
            ih m 0 0, fps3X, and_self, ite_true, mul_one]
        · intro i' hi' hne
          simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, ih i' 0 0, hne,
            false_and, ite_false, zero_mul]
      · simp only [hi, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i' _ =>
          finSumLt_eq_zero_of_all_zero fun j' _ =>
            finSumLt_eq_zero_of_all_zero fun k' _ => ?_
        rw [ih i' j' k']
        by_cases h1 : i' = m ∧ j' = 0 ∧ k' = 0
        · have h2 : ¬ (i - i' = 1 ∧ j - j' = 0 ∧ k - k' = 0) := by omega
          simp only [fps3X, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  have hYpow : ∀ n i j k, fps3Pow (fps3Y : S3 R) n i j k = if i = 0 ∧ j = n ∧ k = 0 then 1 else 0 := by
    intro n
    induction n with
    | zero => intro i j k; rfl
    | succ n ih =>
      intro i j k
      change fps3Mul (fps3Pow (fps3Y : S3 R) n) fps3Y i j k = _
      unfold fps3Mul
      by_cases hj : i = 0 ∧ j = n + 1 ∧ k = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hj
        simp only [and_self, ite_true]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_single (k := n) (by omega)]
        · simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
            ih 0 n 0, fps3Y, and_self, ite_true, mul_one]
        · intro j' hj' hne
          simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, ih 0 j' 0, hne,
            false_and, and_false, ite_false, zero_mul]
      · simp only [hj, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i' _ =>
          finSumLt_eq_zero_of_all_zero fun j' _ =>
            finSumLt_eq_zero_of_all_zero fun k' _ => ?_
        rw [ih i' j' k']
        by_cases h1 : i' = 0 ∧ j' = n ∧ k' = 0
        · have h2 : ¬ (i - i' = 0 ∧ j - j' = 1 ∧ k - k' = 0) := by omega
          simp only [fps3Y, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  have hXY : ∀ m n, fps3Mul (fps3Pow (fps3X : S3 R) m) (fps3Pow (fps3Y : S3 R) n) a b c =
      if a = m ∧ b = n ∧ c = 0 then 1 else 0 := by
    intro m n
    unfold fps3Mul
    by_cases h : a = m ∧ b = n ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [and_self, ite_true]
      rw [finSumLt_single (k := a) (by omega)]
      · rw [finSumLt_single (k := 0) (by omega)]
        · rw [finSumLt_succ, finSumLt_zero, zero_add]
          simp only [Nat.sub_zero, Nat.sub_self, hXpow, hYpow, and_self, ite_true, mul_one]
        · intro j' hj' hne
          rw [finSumLt_succ, finSumLt_zero, zero_add]
          rw [hXpow]; simp only [hne, false_and, and_false, ite_false, zero_mul]
      · intro i' hi' hne
        refine finSumLt_eq_zero_of_all_zero fun j' _ =>
          finSumLt_eq_zero_of_all_zero fun k' _ => ?_
        rw [hXpow]; simp only [hne, false_and, ite_false, zero_mul]
    · simp only [h, ite_false]
      refine finSumLt_eq_zero_of_all_zero fun i' _ =>
        finSumLt_eq_zero_of_all_zero fun j' _ =>
          finSumLt_eq_zero_of_all_zero fun k' _ => ?_
      rw [hXpow, hYpow]
      by_cases h1 : i' = m ∧ j' = 0 ∧ k' = 0
      · have h2 : ¬ (a - i' = 0 ∧ b - j' = n ∧ c - k' = 0) := by omega
        simp only [h2, ite_false, mul_zero]
      · simp only [h1, ite_false, zero_mul]
  unfold fps3OfXY fps3Comp
  by_cases hc : c = 0
  · subst hc
    simp only [ite_true]
    symm
    rw [finSumLt_single (k := a) (by omega)]
    · rw [finSumLt_single (k := b) (by omega)]
      · rw [hXY]; simp only [and_self, ite_true, mul_one]
      · intro n hn hne; rw [hXY]; simp only [hne.symm, false_and, and_false, ite_false, mul_zero]
    · intro m hm hne
      refine finSumLt_eq_zero_of_all_zero fun n _ => ?_
      rw [hXY]; simp only [hne.symm, false_and, ite_false, mul_zero]
  · simp only [hc, ite_false]
    symm
    refine finSumLt_eq_zero_of_all_zero fun m _ => finSumLt_eq_zero_of_all_zero fun n _ => ?_
    rw [hXY]; simp only [hc, and_false, ite_false, mul_zero]

private theorem fps3OfYZ_eq_comp {R : Type*} [CommRing R] (F : FPS2 R) :
    (fps3OfYZ F : S3 R) = fps3Comp F (fps3Y : S3 R) (fps3Z : S3 R) := by
  funext a b c
  have hYpow : ∀ m i j k, fps3Pow (fps3Y : S3 R) m i j k = if i = 0 ∧ j = m ∧ k = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero => intro i j k; rfl
    | succ m ih =>
      intro i j k
      change fps3Mul (fps3Pow (fps3Y : S3 R) m) fps3Y i j k = _
      unfold fps3Mul
      by_cases hj : i = 0 ∧ j = m + 1 ∧ k = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hj
        simp only [and_self, ite_true]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_single (k := m) (by omega)]
        · simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
            ih 0 m 0, fps3Y, and_self, ite_true, mul_one]
        · intro j' hj' hne
          simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, ih 0 j' 0, hne,
            false_and, and_false, ite_false, zero_mul]
      · simp only [hj, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i' _ =>
          finSumLt_eq_zero_of_all_zero fun j' _ =>
            finSumLt_eq_zero_of_all_zero fun k' _ => ?_
        rw [ih i' j' k']
        by_cases h1 : i' = 0 ∧ j' = m ∧ k' = 0
        · have h2 : ¬ (i - i' = 0 ∧ j - j' = 1 ∧ k - k' = 0) := by omega
          simp only [fps3Y, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  have hZpow : ∀ n i j k, fps3Pow (fps3Z : S3 R) n i j k = if i = 0 ∧ j = 0 ∧ k = n then 1 else 0 := by
    intro n
    induction n with
    | zero => intro i j k; rfl
    | succ n ih =>
      intro i j k
      change fps3Mul (fps3Pow (fps3Z : S3 R) n) fps3Z i j k = _
      unfold fps3Mul
      by_cases hk : i = 0 ∧ j = 0 ∧ k = n + 1
      · obtain ⟨rfl, rfl, rfl⟩ := hk
        simp only [and_self, ite_true]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_single (k := n) (by omega)]
        · simp only [Nat.sub_zero, Nat.add_sub_cancel_left, ih 0 0 n, fps3Z, and_self, ite_true, mul_one]
        · intro k' hk' hne
          simp only [ih 0 0 k', hne, and_false, ite_false, zero_mul]
      · simp only [hk, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i' _ =>
          finSumLt_eq_zero_of_all_zero fun j' _ =>
            finSumLt_eq_zero_of_all_zero fun k' _ => ?_
        rw [ih i' j' k']
        by_cases h1 : i' = 0 ∧ j' = 0 ∧ k' = n
        · have h2 : ¬ (i - i' = 0 ∧ j - j' = 0 ∧ k - k' = 1) := by omega
          simp only [fps3Z, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  have hYZ : ∀ m n, fps3Mul (fps3Pow (fps3Y : S3 R) m) (fps3Pow (fps3Z : S3 R) n) a b c =
      if a = 0 ∧ b = m ∧ c = n then 1 else 0 := by
    intro m n
    unfold fps3Mul
    by_cases h : a = 0 ∧ b = m ∧ c = n
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [and_self, ite_true]
      rw [finSumLt_succ, finSumLt_zero, zero_add]
      rw [finSumLt_single (k := b) (by omega)]
      · rw [finSumLt_single (k := 0) (by omega)]
        · simp only [Nat.sub_zero, Nat.sub_self, hYpow, hZpow, and_self, ite_true, mul_one]
        · intro k' hk' hne
          rw [hYpow]; simp only [hne, and_false, ite_false, zero_mul]
      · intro j' hj' hne
        refine finSumLt_eq_zero_of_all_zero fun k' _ => ?_
        rw [hYpow]; simp only [hne, false_and, and_false, ite_false, zero_mul]
    · simp only [h, ite_false]
      refine finSumLt_eq_zero_of_all_zero fun i' _ =>
        finSumLt_eq_zero_of_all_zero fun j' _ =>
          finSumLt_eq_zero_of_all_zero fun k' _ => ?_
      rw [hYpow, hZpow]
      by_cases h1 : i' = 0 ∧ j' = m ∧ k' = 0
      · have h2 : ¬ (a - i' = 0 ∧ b - j' = 0 ∧ c - k' = n) := by omega
        simp only [h2, ite_false, mul_zero]
      · simp only [h1, ite_false, zero_mul]
  unfold fps3OfYZ fps3Comp
  by_cases ha : a = 0
  · subst ha
    simp only [ite_true]
    symm
    rw [finSumLt_single (k := b) (by omega)]
    · rw [finSumLt_single (k := c) (by omega)]
      · rw [hYZ]; simp only [and_self, ite_true, mul_one]
      · intro n hn hne; rw [hYZ]; simp only [hne.symm, and_false, ite_false, mul_zero]
    · intro m hm hne
      refine finSumLt_eq_zero_of_all_zero fun n _ => ?_
      rw [hYZ]; simp only [hne.symm, false_and, and_false, ite_false, mul_zero]
  · simp only [ha, ite_false]
    symm
    refine finSumLt_eq_zero_of_all_zero fun m _ => finSumLt_eq_zero_of_all_zero fun n _ => ?_
    rw [hYZ]; simp only [ha, false_and, ite_false, mul_zero]

private theorem euler_N_sq {A : Type*} [CommRing A] (x y d e sx sy : A)
    (hsx : sx ^ 2 = 1 - 2 * d * x ^ 2 + e * x ^ 4)
    (hsy : sy ^ 2 = 1 - 2 * d * y ^ 2 + e * y ^ 4) :
    let w := x * sy + y * sx
    let D := 1 - e * x ^ 2 * y ^ 2
    let N := sx * sy * (1 + e * x ^ 2 * y ^ 2) - 2 * x * y * (d - e * (x ^ 2 + y ^ 2) + d * e * x ^ 2 * y ^ 2)
    N ^ 2 = D ^ 4 - 2 * d * w ^ 2 * D ^ 2 + e * w ^ 4 := by
  grind

private theorem euler_assoc_num {A : Type*} [CommRing A] (x y z d e sx sy sz : A)
    (hsx : sx ^ 2 = 1 - 2 * d * x ^ 2 + e * x ^ 4)
    (hsy : sy ^ 2 = 1 - 2 * d * y ^ 2 + e * y ^ 4)
    (hsz : sz ^ 2 = 1 - 2 * d * z ^ 2 + e * z ^ 4) :
    let w_xy := x * sy + y * sx
    let D_xy := 1 - e * x ^ 2 * y ^ 2
    let N_xy := sx * sy * (1 + e * x ^ 2 * y ^ 2) - 2 * x * y * (d - e * (x ^ 2 + y ^ 2) + d * e * x ^ 2 * y ^ 2)
    let w_yz := y * sz + z * sy
    let D_yz := 1 - e * y ^ 2 * z ^ 2
    let N_yz := sy * sz * (1 + e * y ^ 2 * z ^ 2) - 2 * y * z * (d - e * (y ^ 2 + z ^ 2) + d * e * y ^ 2 * z ^ 2)
    (w_xy * D_xy * sz + z * N_xy) * (D_yz ^ 2 - e * w_yz ^ 2 * x ^ 2) =
    (w_yz * D_yz * sx + x * N_yz) * (D_xy ^ 2 - e * w_xy ^ 2 * z ^ 2) := by
  grind

private theorem vandermonde_identities {A : Type*} [CommRing A] (a1 a2 a3 a4 : A) :
    let V1 := (a3 - a2) * (a4 - a2) * (a4 - a3)
    let V2 := (a3 - a1) * (a4 - a1) * (a4 - a3)
    let V3 := (a2 - a1) * (a4 - a1) * (a4 - a2)
    let V4 := (a2 - a1) * (a3 - a1) * (a3 - a2)
    (V1 - V2 + V3 - V4 = 0) ∧
    (V1 * a1 - V2 * a2 + V3 * a3 - V4 * a4 = 0) ∧
    (V1 * a1 ^ 2 - V2 * a2 ^ 2 + V3 * a3 ^ 2 - V4 * a4 ^ 2 = 0) := by
  refine ⟨by grind, by grind, by grind⟩

private theorem euler_p3_expand {A : Type*} [CommRing A] (t1 t2 t3 t4 s1 s2 s3 s4 : A) :
    (t2 * s1 + t1 * s2) * (t3 * s1 + t1 * s3) * (t4 * s1 + t1 * s4) =
    (t2 * t3 * t4 * s1 + t1 * t3 * t4 * s2 + t1 * t2 * t4 * s3 + t1 * t2 * t3 * s4) * s1 ^ 2 +
    (t1 * s2 * s3 * s4 + t2 * s1 * s3 * s4 + t3 * s1 * s2 * s4 + t4 * s1 * s2 * s3) * t1 ^ 2 := by
  grind

private theorem eulerFGL_assoc {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    fps3Comp (eulerFGL u δ ε) (fps3OfXY (eulerFGL u δ ε)) fps3Z =
    fps3Comp (eulerFGL u δ ε) fps3X (fps3OfYZ (eulerFGL u δ ε)) := by
  let F := eulerFGL u δ ε
  let x : S3 R := fps3X
  let y : S3 R := fps3Y
  let z : S3 R := fps3Z
  let G : S3 R := fps3OfXY F
  let H : S3 R := fps3OfYZ F
  let cδ : S3 R := constS3 δ
  let cε : S3 R := constS3 ε
  let sx : S3 R := fps1Comp3 (eulerSqrt u δ ε) x
  let sy : S3 R := fps1Comp3 (eulerSqrt u δ ε) y
  let sz : S3 R := fps1Comp3 (eulerSqrt u δ ε) z
  let sG : S3 R := fps1Comp3 (eulerSqrt u δ ε) G
  let sH : S3 R := fps1Comp3 (eulerSqrt u δ ε) H
  have hx0 : x 0 0 0 = 0 := by simp [x, fps3X]
  have hy0 : y 0 0 0 = 0 := by simp [y, fps3Y]
  have hz0 : z 0 0 0 = 0 := by simp [z, fps3Z]
  have hG0 : G 0 0 0 = 0 := by
    change (if (0 : Nat) = 0 then F 0 0 else 0) = 0
    simp only [ite_true, F, eulerFGL_unit_right, show (0 : Nat) ≠ 1 by omega, ite_false]
  have hH0 : H 0 0 0 = 0 := by
    change (if (0 : Nat) = 0 then F 0 0 else 0) = 0
    simp only [ite_true, F, eulerFGL_unit_right, show (0 : Nat) ≠ 1 by omega, ite_false]
  have h2cδ : constS3 (2 * δ) = 2 * cδ := by
    have h2 : (2 : S3 R) = constS3 2 := by
      funext i j k
      change (if i = 0 ∧ j = 0 ∧ k = 0 then (2 : R) else 0) = (2 : R) * (if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0)
      by_cases hij : i = 0 ∧ j = 0 ∧ k = 0 <;> simp [hij]
    rw [h2]
    dsimp only [cδ, constS3]
    rw [smulS3_mul_smulS3, mul_one]
  have hsx_sq : sx ^ 2 = 1 - 2 * cδ * x ^ 2 + cε * x ^ 4 := by
    have h := fps1Comp3_eulerSqrt_sq u δ ε hu x hx0
    rw [smulS3_eq_const_mul, smulS3_eq_const_mul, h2cδ] at h; exact h
  have hsy_sq : sy ^ 2 = 1 - 2 * cδ * y ^ 2 + cε * y ^ 4 := by
    have h := fps1Comp3_eulerSqrt_sq u δ ε hu y hy0
    rw [smulS3_eq_const_mul, smulS3_eq_const_mul, h2cδ] at h; exact h
  have hsz_sq : sz ^ 2 = 1 - 2 * cδ * z ^ 2 + cε * z ^ 4 := by
    have h := fps1Comp3_eulerSqrt_sq u δ ε hu z hz0
    rw [smulS3_eq_const_mul, smulS3_eq_const_mul, h2cδ] at h; exact h
  have hsG_sq : sG ^ 2 = 1 - 2 * cδ * G ^ 2 + cε * G ^ 4 := by
    have h := fps1Comp3_eulerSqrt_sq u δ ε hu G hG0
    rw [smulS3_eq_const_mul, smulS3_eq_const_mul, h2cδ] at h; exact h
  have hsH_sq : sH ^ 2 = 1 - 2 * cδ * H ^ 2 + cε * H ^ 4 := by
    have h := fps1Comp3_eulerSqrt_sq u δ ε hu H hH0
    rw [smulS3_eq_const_mul, smulS3_eq_const_mul, h2cδ] at h; exact h
  let w_xy : S3 R := x * sy + y * sx
  let D_xy : S3 R := 1 - cε * x ^ 2 * y ^ 2
  let N_xy : S3 R := sx * sy * (1 + cε * x ^ 2 * y ^ 2) -
    2 * x * y * (cδ - cε * (x ^ 2 + y ^ 2) + cδ * cε * x ^ 2 * y ^ 2)
  let w_yz : S3 R := y * sz + z * sy
  let D_yz : S3 R := 1 - cε * y ^ 2 * z ^ 2
  let N_yz : S3 R := sy * sz * (1 + cε * y ^ 2 * z ^ 2) -
    2 * y * z * (cδ - cε * (y ^ 2 + z ^ 2) + cδ * cε * y ^ 2 * z ^ 2)
  have hGD : G * D_xy = w_xy := by
    have h := fps3Comp_euler_relation u δ ε x y hx0 hy0
    rw [← fps3OfXY_eq_comp, smulS3_eq_const_mul] at h
    have : cε * (x ^ 2 * y ^ 2) = cε * x ^ 2 * y ^ 2 := by grind
    rw [this] at h; exact h
  have hHD : H * D_yz = w_yz := by
    have h := fps3Comp_euler_relation u δ ε y z hy0 hz0
    rw [← fps3OfYZ_eq_comp, smulS3_eq_const_mul] at h
    have : cε * (y ^ 2 * z ^ 2) = cε * y ^ 2 * z ^ 2 := by grind
    rw [this] at h; exact h
  have hmul0 : ∀ (f g : S3 R), (f * g) 0 0 0 = f 0 0 0 * g 0 0 0 := by
    intro f g
    change fps3Mul f g 0 0 0 = f 0 0 0 * g 0 0 0
    unfold fps3Mul
    simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero]
  have hone0 : (1 : S3 R) 0 0 0 = 1 := by change fps3One 0 0 0 = 1; simp [fps3One]
  have hs0 : ∀ (T : S3 R), (fps1Comp3 (eulerSqrt u δ ε) T) 0 0 0 = 1 := by
    intro T
    change finSumLt 1 (fun k => eulerSqrt u δ ε k * (T ^ k) 0 0 0) = 1
    simp only [finSumLt_succ, finSumLt_zero, zero_add, pow_zero]
    have h0 : eulerSqrt u δ ε 0 = 1 := by
      simp only [eulerSqrt, Nat.zero_mod, ite_true, Nat.zero_div, eulerSqrtEven_zero]
    rw [h0, hone0, mul_one]
  have hDxy0 : D_xy 0 0 0 = 1 := by
    change (1 : S3 R) 0 0 0 - (cε * x ^ 2 * y ^ 2 : S3 R) 0 0 0 = 1
    simp only [hmul0, sq, hx0, mul_zero, zero_mul, sub_zero, hone0]
  have hDyz0 : D_yz 0 0 0 = 1 := by
    change (1 : S3 R) 0 0 0 - (cε * y ^ 2 * z ^ 2 : S3 R) 0 0 0 = 1
    simp only [hmul0, sq, hy0, mul_zero, zero_mul, sub_zero, hone0]
  have hNxy0 : N_xy 0 0 0 = 1 := by
    change (sx * sy * (1 + cε * x ^ 2 * y ^ 2) : S3 R) 0 0 0 -
      (2 * x * y * (cδ - cε * (x ^ 2 + y ^ 2) + cδ * cε * x ^ 2 * y ^ 2) : S3 R) 0 0 0 = 1
    have hadd0 : ∀ (f g : S3 R), (f + g) 0 0 0 = f 0 0 0 + g 0 0 0 := fun _ _ => rfl
    simp only [hmul0, hadd0, sq, hx0, sx, sy, hs0, hone0, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  have hNyz0 : N_yz 0 0 0 = 1 := by
    change (sy * sz * (1 + cε * y ^ 2 * z ^ 2) : S3 R) 0 0 0 -
      (2 * y * z * (cδ - cε * (y ^ 2 + z ^ 2) + cδ * cε * y ^ 2 * z ^ 2) : S3 R) 0 0 0 = 1
    have hadd0 : ∀ (f g : S3 R), (f + g) 0 0 0 = f 0 0 0 + g 0 0 0 := fun _ _ => rfl
    simp only [hmul0, hadd0, sq, hy0, sy, sz, hs0, hone0, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  have hsG_eq : D_xy ^ 2 * sG = N_xy := by
    have hsq : (D_xy ^ 2 * sG - N_xy) * (D_xy ^ 2 * sG + N_xy) = 0 := by
      have h1 : (D_xy ^ 2 * sG) ^ 2 = D_xy ^ 4 - 2 * cδ * (G * D_xy) ^ 2 * D_xy ^ 2 + cε * (G * D_xy) ^ 4 := by
        calc (D_xy ^ 2 * sG) ^ 2 = D_xy ^ 4 * sG ^ 2 := by grind
          _ = D_xy ^ 4 * (1 - 2 * cδ * G ^ 2 + cε * G ^ 4) := by rw [hsG_sq]
          _ = D_xy ^ 4 - 2 * cδ * (G * D_xy) ^ 2 * D_xy ^ 2 + cε * (G * D_xy) ^ 4 := by grind
      rw [hGD] at h1
      have h2 : N_xy ^ 2 = D_xy ^ 4 - 2 * cδ * w_xy ^ 2 * D_xy ^ 2 + cε * w_xy ^ 4 :=
        euler_N_sq x y cδ cε sx sy hsx_sq hsy_sq
      have h3 : (D_xy ^ 2 * sG - N_xy) * (D_xy ^ 2 * sG + N_xy) = (D_xy ^ 2 * sG) ^ 2 - N_xy ^ 2 := by grind
      rw [h3, h1, h2, sub_self]
    have hplus0 : (D_xy ^ 2 * sG + N_xy) 0 0 0 * u = 1 := by
      change ((D_xy ^ 2 * sG : S3 R) 0 0 0 + N_xy 0 0 0) * u = 1
      simp only [hmul0, sq, hDxy0, sG, hs0, hNxy0, mul_one]
      have h11 : (1 : R) + 1 = 2 := by grind
      rw [h11, hu]
    have hdiff := s3_unit_nzd (D_xy ^ 2 * sG + N_xy) (D_xy ^ 2 * sG - N_xy) u hplus0
      (by rw [mul_comm]; exact hsq)
    exact sub_eq_zero.mp hdiff
  have hsH_eq : D_yz ^ 2 * sH = N_yz := by
    have hsq : (D_yz ^ 2 * sH - N_yz) * (D_yz ^ 2 * sH + N_yz) = 0 := by
      have h1 : (D_yz ^ 2 * sH) ^ 2 = D_yz ^ 4 - 2 * cδ * (H * D_yz) ^ 2 * D_yz ^ 2 + cε * (H * D_yz) ^ 4 := by
        calc (D_yz ^ 2 * sH) ^ 2 = D_yz ^ 4 * sH ^ 2 := by grind
          _ = D_yz ^ 4 * (1 - 2 * cδ * H ^ 2 + cε * H ^ 4) := by rw [hsH_sq]
          _ = D_yz ^ 4 - 2 * cδ * (H * D_yz) ^ 2 * D_yz ^ 2 + cε * (H * D_yz) ^ 4 := by grind
      rw [hHD] at h1
      have h2 : N_yz ^ 2 = D_yz ^ 4 - 2 * cδ * w_yz ^ 2 * D_yz ^ 2 + cε * w_yz ^ 4 :=
        euler_N_sq y z cδ cε sy sz hsy_sq hsz_sq
      have h3 : (D_yz ^ 2 * sH - N_yz) * (D_yz ^ 2 * sH + N_yz) = (D_yz ^ 2 * sH) ^ 2 - N_yz ^ 2 := by grind
      rw [h3, h1, h2, sub_self]
    have hplus0 : (D_yz ^ 2 * sH + N_yz) 0 0 0 * u = 1 := by
      change ((D_yz ^ 2 * sH : S3 R) 0 0 0 + N_yz 0 0 0) * u = 1
      simp only [hmul0, sq, hDyz0, sH, hs0, hNyz0, mul_one]
      have h11 : (1 : R) + 1 = 2 := by grind
      rw [h11, hu]
    have hdiff := s3_unit_nzd (D_yz ^ 2 * sH + N_yz) (D_yz ^ 2 * sH - N_yz) u hplus0
      (by rw [mul_comm]; exact hsq)
    exact sub_eq_zero.mp hdiff
  let L : S3 R := fps3Comp F G z
  let R_side : S3 R := fps3Comp F x H
  have hL_rel : L * (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) = w_xy * D_xy * sz + z * N_xy := by
    have h := fps3Comp_euler_relation u δ ε G z hG0 hz0
    rw [smulS3_eq_const_mul] at h
    have h' : L * (D_xy ^ 2 - cε * (G * D_xy) ^ 2 * z ^ 2) =
        (G * D_xy) * D_xy * sz + z * (D_xy ^ 2 * sG) := by
      calc L * (D_xy ^ 2 - cε * (G * D_xy) ^ 2 * z ^ 2)
          = (L * (1 - cε * (G ^ 2 * z ^ 2))) * D_xy ^ 2 := by grind
        _ = (G * sz + z * sG) * D_xy ^ 2 := by rw [h]
        _ = (G * D_xy) * D_xy * sz + z * (D_xy ^ 2 * sG) := by grind
    rw [hGD, hsG_eq] at h'; exact h'
  have hR_rel : R_side * (D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) = w_yz * D_yz * sx + x * N_yz := by
    have h := fps3Comp_euler_relation u δ ε x H hx0 hH0
    rw [smulS3_eq_const_mul] at h
    have h' : R_side * (D_yz ^ 2 - cε * (H * D_yz) ^ 2 * x ^ 2) =
        (H * D_yz) * D_yz * sx + x * (D_yz ^ 2 * sH) := by
      calc R_side * (D_yz ^ 2 - cε * (H * D_yz) ^ 2 * x ^ 2)
          = (R_side * (1 - cε * (x ^ 2 * H ^ 2))) * D_yz ^ 2 := by grind
        _ = (x * sH + H * sx) * D_yz ^ 2 := by rw [h]
        _ = (H * D_yz) * D_yz * sx + x * (D_yz ^ 2 * sH) := by grind
    rw [hHD, hsH_eq] at h'; exact h'
  have hnum_eq :
      (w_xy * D_xy * sz + z * N_xy) * (D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) =
      (w_yz * D_yz * sx + x * N_yz) * (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) :=
    euler_assoc_num x y z cδ cε sx sy sz hsx_sq hsy_sq hsz_sq
  have hprod0 :
      (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) * ((D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) * (L - R_side)) = 0 := by
    calc (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) * ((D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) * (L - R_side))
        = (L * (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2)) * (D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) -
          (R_side * (D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2)) * (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) := by grind
      _ = (w_xy * D_xy * sz + z * N_xy) * (D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) -
          (w_yz * D_yz * sx + x * N_yz) * (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) := by rw [hL_rel, hR_rel]
      _ = 0 := by rw [hnum_eq, sub_self]
  have hdenL0 : (D_xy ^ 2 - cε * w_xy ^ 2 * z ^ 2) 0 0 0 * 1 = 1 := by
    change ((D_xy ^ 2) 0 0 0 - (cε * w_xy ^ 2 * z ^ 2) 0 0 0) * 1 = 1
    simp only [hmul0, sq, hDxy0, hz0, mul_zero, sub_zero, mul_one]
  have hdenR0 : (D_yz ^ 2 - cε * w_yz ^ 2 * x ^ 2) 0 0 0 * 1 = 1 := by
    change ((D_yz ^ 2) 0 0 0 - (cε * w_yz ^ 2 * x ^ 2) 0 0 0) * 1 = 1
    simp only [hmul0, sq, hDyz0, hx0, mul_zero, sub_zero, mul_one]
  have hstep1 := s3_unit_nzd _ _ 1 hdenL0 hprod0
  have hstep2 := s3_unit_nzd _ _ 1 hdenR0 hstep1
  change L = R_side
  grind

/-! ## Section 6: `VanishesOnCP3Bundles (eulerFGL u δ ε)` via Vandermonde Identities -/

private def s4T1 {R : Type*} [CommRing R] : S4 R :=
  fun a b c d => if a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0

private def s4T2 {R : Type*} [CommRing R] : S4 R :=
  fun a b c d => if a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 then 1 else 0

private def s4T3 {R : Type*} [CommRing R] : S4 R :=
  fun a b c d => if a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 then 1 else 0

private def s4T4 {R : Type*} [CommRing R] : S4 R :=
  fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 then 1 else 0

private def s4Const {R : Type*} [CommRing R] (r : R) : S4 R :=
  fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then r else 0

private def s4S1 {R : Type*} [CommRing R] (s : FPS1 R) : S4 R :=
  fun a b c d => if b = 0 ∧ c = 0 ∧ d = 0 then s a else 0

private def s4S2 {R : Type*} [CommRing R] (s : FPS1 R) : S4 R :=
  fun a b c d => if a = 0 ∧ c = 0 ∧ d = 0 then s b else 0

private def s4S3 {R : Type*} [CommRing R] (s : FPS1 R) : S4 R :=
  fun a b c d => if a = 0 ∧ b = 0 ∧ d = 0 then s c else 0

private def s4S4 {R : Type*} [CommRing R] (s : FPS1 R) : S4 R :=
  fun a b c d => if a = 0 ∧ b = 0 ∧ c = 0 then s d else 0

private theorem s4_euler_pair_rel {R : Type*} [CommRing R] (δ ε : R)
    (tI tJ sI sJ dIJ : S4 R)
    (htI : ∀ a b c d, (dIJ * (1 - s4Const ε * tI ^ 2 * tJ ^ 2) : S4 R) a b c d =
      (tJ * sI - tI * sJ : S4 R) a b c d)
    (hsqI : sI ^ 2 = 1 - 2 * s4Const δ * tI ^ 2 + s4Const ε * tI ^ 4)
    (hsqJ : sJ ^ 2 = 1 - 2 * s4Const δ * tJ ^ 2 + s4Const ε * tJ ^ 4)
    (hD0 : (1 - s4Const ε * tI ^ 2 * tJ ^ 2 : S4 R) 0 0 0 0 = 1) :
    dIJ * (tJ * sI + tI * sJ) = tJ ^ 2 - tI ^ 2 := by
  have h1 : dIJ * (1 - s4Const ε * tI ^ 2 * tJ ^ 2) = tJ * sI - tI * sJ := by
    funext a b c d; exact htI a b c d
  have h2 : (1 - s4Const ε * tI ^ 2 * tJ ^ 2) * (dIJ * (tJ * sI + tI * sJ) - (tJ ^ 2 - tI ^ 2)) = 0 := by
    calc (1 - s4Const ε * tI ^ 2 * tJ ^ 2) * (dIJ * (tJ * sI + tI * sJ) - (tJ ^ 2 - tI ^ 2))
        = (dIJ * (1 - s4Const ε * tI ^ 2 * tJ ^ 2)) * (tJ * sI + tI * sJ) -
          (1 - s4Const ε * tI ^ 2 * tJ ^ 2) * (tJ ^ 2 - tI ^ 2) := by grind
      _ = (tJ * sI - tI * sJ) * (tJ * sI + tI * sJ) -
          (1 - s4Const ε * tI ^ 2 * tJ ^ 2) * (tJ ^ 2 - tI ^ 2) := by rw [h1]
      _ = tJ ^ 2 * sI ^ 2 - tI ^ 2 * sJ ^ 2 -
          (1 - s4Const ε * tI ^ 2 * tJ ^ 2) * (tJ ^ 2 - tI ^ 2) := by grind
      _ = tJ ^ 2 * (1 - 2 * s4Const δ * tI ^ 2 + s4Const ε * tI ^ 4) -
          tI ^ 2 * (1 - 2 * s4Const δ * tJ ^ 2 + s4Const ε * tJ ^ 4) -
          (1 - s4Const ε * tI ^ 2 * tJ ^ 2) * (tJ ^ 2 - tI ^ 2) := by rw [hsqI, hsqJ]
      _ = 0 := by grind
  have h3 := s4_unit_nzd _ _ 1 (by rw [hD0, mul_one]) h2
  exact sub_eq_zero.mp h3

private theorem s4_euler_vanishes_algebra {R : Type*} [CommRing R] (δ ε : R)
    (t1 t2 t3 t4 s1 s2 s3 s4 d12 d13 d14 d23 d24 d34 : S4 R)
    (hs1 : s1 ^ 2 = 1 - 2 * s4Const δ * t1 ^ 2 + s4Const ε * t1 ^ 4)
    (hs2 : s2 ^ 2 = 1 - 2 * s4Const δ * t2 ^ 2 + s4Const ε * t2 ^ 4)
    (hs3 : s3 ^ 2 = 1 - 2 * s4Const δ * t3 ^ 2 + s4Const ε * t3 ^ 4)
    (hs4 : s4 ^ 2 = 1 - 2 * s4Const δ * t4 ^ 2 + s4Const ε * t4 ^ 4)
    (h12 : d12 * (t2 * s1 + t1 * s2) = t2 ^ 2 - t1 ^ 2)
    (h13 : d13 * (t3 * s1 + t1 * s3) = t3 ^ 2 - t1 ^ 2)
    (h14 : d14 * (t4 * s1 + t1 * s4) = t4 ^ 2 - t1 ^ 2)
    (h23 : d23 * (t3 * s2 + t2 * s3) = t3 ^ 2 - t2 ^ 2)
    (h24 : d24 * (t4 * s2 + t2 * s4) = t4 ^ 2 - t2 ^ 2)
    (h34 : d34 * (t4 * s3 + t3 * s4) = t4 ^ 2 - t3 ^ 2) :
    (t2 * s1 + t1 * s2) * (t3 * s1 + t1 * s3) * (t4 * s1 + t1 * s4) *
    (t3 * s2 + t2 * s3) * (t4 * s2 + t2 * s4) * (t4 * s3 + t3 * s4) *
    (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) = 0 := by
  let p12 := t2 * s1 + t1 * s2
  let p13 := t3 * s1 + t1 * s3
  let p14 := t4 * s1 + t1 * s4
  let p23 := t3 * s2 + t2 * s3
  let p24 := t4 * s2 + t2 * s4
  let p34 := t4 * s3 + t3 * s4
  let a1 := t1 ^ 2
  let a2 := t2 ^ 2
  let a3 := t3 ^ 2
  let a4 := t4 ^ 2
  let V1 := (a3 - a2) * (a4 - a2) * (a4 - a3)
  let V2 := (a3 - a1) * (a4 - a1) * (a4 - a3)
  let V3 := (a2 - a1) * (a4 - a1) * (a4 - a2)
  let V4 := (a2 - a1) * (a3 - a1) * (a3 - a2)
  have hstep :
      p12 * p13 * p14 * p23 * p24 * p34 *
        (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) =
      V1 * p12 * p13 * p14 - V2 * p12 * p23 * p24 + V3 * p13 * p23 * p34 - V4 * p14 * p24 * p34 := by
    calc p12 * p13 * p14 * p23 * p24 * p34 *
          (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23)
        = (d23 * p23) * (d24 * p24) * (d34 * p34) * p12 * p13 * p14 -
          (d13 * p13) * (d14 * p14) * (d34 * p34) * p12 * p23 * p24 +
          (d12 * p12) * (d14 * p14) * (d24 * p24) * p13 * p23 * p34 -
          (d12 * p12) * (d13 * p13) * (d23 * p23) * p14 * p24 * p34 := by grind
      _ = V1 * p12 * p13 * p14 - V2 * p12 * p23 * p24 + V3 * p13 * p23 * p34 - V4 * p14 * p24 * p34 := by
          rw [h12, h13, h14, h23, h24, h34]
  rw [hstep]
  have ⟨hv0, hv1, hv2⟩ := vandermonde_identities a1 a2 a3 a4
  have hr1 : s1 ^ 2 = 1 - 2 * s4Const δ * a1 + s4Const ε * a1 ^ 2 := by grind
  have hr2 : s2 ^ 2 = 1 - 2 * s4Const δ * a2 + s4Const ε * a2 ^ 2 := by grind
  have hr3 : s3 ^ 2 = 1 - 2 * s4Const δ * a3 + s4Const ε * a3 ^ 2 := by grind
  have hr4 : s4 ^ 2 = 1 - 2 * s4Const δ * a4 + s4Const ε * a4 ^ 2 := by grind
  have hVrad :
      V1 * s1 ^ 2 - V2 * s2 ^ 2 + V3 * s3 ^ 2 - V4 * s4 ^ 2 = 0 := by
    rw [hr1, hr2, hr3, hr4]
    grind
  have hexp :
      V1 * p12 * p13 * p14 - V2 * p12 * p23 * p24 + V3 * p13 * p23 * p34 - V4 * p14 * p24 * p34 =
      (t2 * t3 * t4 * s1 + t1 * t3 * t4 * s2 + t1 * t2 * t4 * s3 + t1 * t2 * t3 * s4) *
        (V1 * s1 ^ 2 - V2 * s2 ^ 2 + V3 * s3 ^ 2 - V4 * s4 ^ 2) +
      (t1 * s2 * s3 * s4 + t2 * s1 * s3 * s4 + t3 * s1 * s2 * s4 + t4 * s1 * s2 * s3) *
        (V1 * a1 - V2 * a2 + V3 * a3 - V4 * a4) := by
    have hq1 : p12 * p13 * p14 =
        (t2 * t3 * t4 * s1 + t1 * t3 * t4 * s2 + t1 * t2 * t4 * s3 + t1 * t2 * t3 * s4) * s1 ^ 2 +
        (t1 * s2 * s3 * s4 + t2 * s1 * s3 * s4 + t3 * s1 * s2 * s4 + t4 * s1 * s2 * s3) * a1 :=
      euler_p3_expand t1 t2 t3 t4 s1 s2 s3 s4
    have hq2 : p12 * p23 * p24 =
        (t2 * t3 * t4 * s1 + t1 * t3 * t4 * s2 + t1 * t2 * t4 * s3 + t1 * t2 * t3 * s4) * s2 ^ 2 +
        (t1 * s2 * s3 * s4 + t2 * s1 * s3 * s4 + t3 * s1 * s2 * s4 + t4 * s1 * s2 * s3) * a2 := by
      have h := euler_p3_expand t2 t1 t3 t4 s2 s1 s3 s4
      have hp : p12 * p23 * p24 = (t1 * s2 + t2 * s1) * (t3 * s2 + t2 * s3) * (t4 * s2 + t2 * s4) := by
        simp only [p12, p23, p24, add_comm]
      rw [hp, h]; grind
    have hq3 : p13 * p23 * p34 =
        (t2 * t3 * t4 * s1 + t1 * t3 * t4 * s2 + t1 * t2 * t4 * s3 + t1 * t2 * t3 * s4) * s3 ^ 2 +
        (t1 * s2 * s3 * s4 + t2 * s1 * s3 * s4 + t3 * s1 * s2 * s4 + t4 * s1 * s2 * s3) * a3 := by
      have h := euler_p3_expand t3 t1 t2 t4 s3 s1 s2 s4
      have hp : p13 * p23 * p34 = (t1 * s3 + t3 * s1) * (t2 * s3 + t3 * s2) * (t4 * s3 + t3 * s4) := by
        simp only [p13, p23, p34, add_comm]
      rw [hp, h]; grind
    have hq4 : p14 * p24 * p34 =
        (t2 * t3 * t4 * s1 + t1 * t3 * t4 * s2 + t1 * t2 * t4 * s3 + t1 * t2 * t3 * s4) * s4 ^ 2 +
        (t1 * s2 * s3 * s4 + t2 * s1 * s3 * s4 + t3 * s1 * s2 * s4 + t4 * s1 * s2 * s3) * a4 := by
      have h := euler_p3_expand t4 t1 t2 t3 s4 s1 s2 s3
      have hp : p14 * p24 * p34 = (t1 * s4 + t4 * s1) * (t2 * s4 + t4 * s2) * (t3 * s4 + t4 * s3) := by
        simp only [p14, p24, p34, add_comm]
      rw [hp, h]; grind
    calc V1 * p12 * p13 * p14 - V2 * p12 * p23 * p24 + V3 * p13 * p23 * p34 - V4 * p14 * p24 * p34
        = V1 * (p12 * p13 * p14) - V2 * (p12 * p23 * p24) + V3 * (p13 * p23 * p34) - V4 * (p14 * p24 * p34) := by grind
      _ = _ := by rw [hq1, hq2, hq3, hq4]; grind
  rw [hexp, hVrad, hv1, mul_zero, mul_zero, add_zero]

private theorem eulerFGL_mul_den_2var {R : Type*} [CommRing R] (u δ ε : R) (a b : Nat) :
    eulerFGL u δ ε a b - (if 2 ≤ a ∧ 2 ≤ b then ε * eulerFGL u δ ε (a - 2) (b - 2) else 0) =
    (if a = 1 then eulerSqrt u δ ε b else 0) + (if b = 1 then eulerSqrt u δ ε a else 0) := by
  let A : FPS2 R := fun i j =>
    (if i = 1 then eulerSqrt u δ ε j else 0) + (if j = 1 then eulerSqrt u δ ε i else 0)
  have hF : ∀ x y, eulerFGL u δ ε x y =
      finSumLt (x + 1) fun i => finSumLt (y + 1) fun j =>
        A i j * (if x - i = y - j ∧ (x - i) % 2 = 0 then ε ^ ((x - i) / 2) else 0) := fun _ _ => rfl
  rw [hF a b]
  by_cases h2 : 2 ≤ a ∧ 2 ≤ b
  · simp only [h2, and_self, ite_true]
    rw [hF (a - 2) (b - 2)]
    rw [← finSumLt_mul_left]
    have hmul :
        finSumLt (a - 2 + 1) (fun i =>
          ε * finSumLt (b - 2 + 1) (fun j =>
            A i j * (if a - 2 - i = b - 2 - j ∧ (a - 2 - i) % 2 = 0 then ε ^ ((a - 2 - i) / 2) else 0))) =
        finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
          if i ≤ a - 2 ∧ j ≤ b - 2 then
            A i j * (if a - i = b - j ∧ (a - i) % 2 = 0 then ε ^ ((a - i) / 2) else 0)
          else 0)) := by
      refine Eq.trans ?_ (finSumLt_extend (m := a - 2 + 1) (by omega) fun i hi _ => ?_)
      · refine finSumLt_congr fun i hi => ?_
        rw [← finSumLt_mul_left]
        refine Eq.trans ?_ (finSumLt_extend (m := b - 2 + 1) (by omega) fun j hj _ => ?_)
        · refine finSumLt_congr fun j hj => ?_
          have hij : i ≤ a - 2 ∧ j ≤ b - 2 := by omega
          simp only [hij, and_self, ite_true]
          by_cases hcond : a - i = b - j ∧ (a - i) % 2 = 0
          · have hcond2 : a - 2 - i = b - 2 - j ∧ (a - 2 - i) % 2 = 0 := by omega
            have hdiv : (a - i) / 2 = (a - 2 - i) / 2 + 1 := by omega
            rw [if_pos hcond, if_pos hcond2, hdiv, pow_succ]
            grind
          · have hcond2 : ¬ (a - 2 - i = b - 2 - j ∧ (a - 2 - i) % 2 = 0) := by omega
            simp only [hcond, hcond2, ite_false, mul_zero]
        · have : ¬ (i ≤ a - 2 ∧ j ≤ b - 2) := by omega
          simp only [this, ite_false]
      · refine finSumLt_eq_zero_of_all_zero fun j _ => ?_
        have : ¬ (i ≤ a - 2 ∧ j ≤ b - 2) := by omega
        simp only [this, ite_false]
    rw [hmul]
    have hsub :
        finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
          A i j * (if a - i = b - j ∧ (a - i) % 2 = 0 then ε ^ ((a - i) / 2) else 0))) -
        finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
          if i ≤ a - 2 ∧ j ≤ b - 2 then
            A i j * (if a - i = b - j ∧ (a - i) % 2 = 0 then ε ^ ((a - i) / 2) else 0)
          else 0)) =
        finSumLt (a + 1) (fun i => finSumLt (b + 1) (fun j =>
          if i = a ∧ j = b then A i j else 0)) := by
      have hdiff : ∀ (n : Nat) (f g : Nat → R),
          finSumLt n f - finSumLt n g = finSumLt n (fun k => f k - g k) := by
        intro n f g
        induction n with
        | zero => simp only [finSumLt_zero, sub_zero]
        | succ n ih => simp only [finSumLt_succ, ← ih]; grind
      rw [hdiff]
      refine finSumLt_congr fun i hi => ?_
      rw [hdiff]
      refine finSumLt_congr fun j hj => ?_
      by_cases hij : i ≤ a - 2 ∧ j ≤ b - 2
      · have hne : ¬ (i = a ∧ j = b) := by omega
        simp only [hij, and_self, ite_true, hne, ite_false, sub_self]
      · simp only [hij, ite_false, sub_zero]
        by_cases heq : i = a ∧ j = b
        · obtain ⟨rfl, rfl⟩ := heq
          simp only [Nat.sub_self, Nat.zero_mod, and_self, ite_true, Nat.zero_div, pow_zero, mul_one]
        · simp only [heq, ite_false]
          have hno : ¬ (a - i = b - j ∧ (a - i) % 2 = 0) := by omega
          simp only [hno, ite_false, mul_zero]
    rw [hsub, finSumLt_single (k := a) (by omega)]
    · rw [finSumLt_single (k := b) (by omega)]
      · simp only [and_self, ite_true]; rfl
      · intro j hj hne; simp only [hne, and_false, ite_false]
    · intro i hi hne
      refine finSumLt_eq_zero_of_all_zero fun j _ => by simp only [hne, false_and, ite_false]
  · simp only [h2, ite_false, sub_zero]
    rw [finSumLt_single (k := a) (by omega)]
    · rw [finSumLt_single (k := b) (by omega)]
      · simp only [Nat.sub_self, Nat.zero_mod, and_self, ite_true, Nat.zero_div, pow_zero, mul_one]; rfl
      · intro j hj hne
        have hno : ¬ (a - a = b - j ∧ (a - a) % 2 = 0) := by omega
        simp only [hno, ite_false, mul_zero]
    · intro i hi hne
      refine finSumLt_eq_zero_of_all_zero fun j hj => ?_
      have hno : ¬ (a - i = b - j ∧ (a - i) % 2 = 0) := by omega
      simp only [hno, ite_false, mul_zero]

private theorem s4_pow_T {R : Type*} [CommRing R] :
    (∀ m a b c d, (s4T1 ^ m : S4 R) a b c d = if a = m ∧ b = 0 ∧ c = 0 ∧ d = 0 then 1 else 0) ∧
    (∀ m a b c d, (s4T2 ^ m : S4 R) a b c d = if a = 0 ∧ b = m ∧ c = 0 ∧ d = 0 then 1 else 0) ∧
    (∀ m a b c d, (s4T3 ^ m : S4 R) a b c d = if a = 0 ∧ b = 0 ∧ c = m ∧ d = 0 then 1 else 0) ∧
    (∀ m a b c d, (s4T4 ^ m : S4 R) a b c d = if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = m then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m; induction m with
    | zero => intro a b c d; rfl
    | succ m ih =>
      intro a b c d
      rw [pow_succ]
      change fps4Mul (s4T1 ^ m) s4T1 a b c d = _
      unfold fps4Mul
      by_cases h : a = m + 1 ∧ b = 0 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [and_self, ite_true]
        rw [finSumLt_single (k := m) (by omega)]
        · simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
            ih m 0 0 0, s4T1, and_self, ite_true, mul_one]
        · intro i hi hne
          simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, ih i 0 0 0, hne,
            false_and, ite_false, zero_mul]
      · simp only [h, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
          finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
        rw [ih i j k l]
        by_cases h1 : i = m ∧ j = 0 ∧ k = 0 ∧ l = 0
        · have h2 : ¬ (a - i = 1 ∧ b - j = 0 ∧ c - k = 0 ∧ d - l = 0) := by omega
          simp only [s4T1, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  · intro m; induction m with
    | zero => intro a b c d; rfl
    | succ m ih =>
      intro a b c d
      rw [pow_succ]
      change fps4Mul (s4T2 ^ m) s4T2 a b c d = _
      unfold fps4Mul
      by_cases h : a = 0 ∧ b = m + 1 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [and_self, ite_true]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_single (k := m) (by omega)]
        · simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
            ih 0 m 0 0, s4T2, and_self, ite_true, mul_one]
        · intro j hj hne
          simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, ih 0 j 0 0, hne,
            false_and, and_false, ite_false, zero_mul]
      · simp only [h, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
          finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
        rw [ih i j k l]
        by_cases h1 : i = 0 ∧ j = m ∧ k = 0 ∧ l = 0
        · have h2 : ¬ (a - i = 0 ∧ b - j = 1 ∧ c - k = 0 ∧ d - l = 0) := by omega
          simp only [s4T2, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  · intro m; induction m with
    | zero => intro a b c d; rfl
    | succ m ih =>
      intro a b c d
      rw [pow_succ]
      change fps4Mul (s4T3 ^ m) s4T3 a b c d = _
      unfold fps4Mul
      by_cases h : a = 0 ∧ b = 0 ∧ c = m + 1 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [and_self, ite_true]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_single (k := m) (by omega)]
        · simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, Nat.add_sub_cancel_left,
            ih 0 0 m 0, s4T3, and_self, ite_true, mul_one]
        · intro k hk hne
          simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, ih 0 0 k 0, hne,
            false_and, and_false, ite_false, zero_mul]
      · simp only [h, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
          finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
        rw [ih i j k l]
        by_cases h1 : i = 0 ∧ j = 0 ∧ k = m ∧ l = 0
        · have h2 : ¬ (a - i = 0 ∧ b - j = 0 ∧ c - k = 1 ∧ d - l = 0) := by omega
          simp only [s4T3, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]
  · intro m; induction m with
    | zero => intro a b c d; rfl
    | succ m ih =>
      intro a b c d
      rw [pow_succ]
      change fps4Mul (s4T4 ^ m) s4T4 a b c d = _
      unfold fps4Mul
      by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = m + 1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp only [and_self, ite_true]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_succ, finSumLt_zero, zero_add]
        rw [finSumLt_single (k := m) (by omega)]
        · simp only [Nat.sub_zero, Nat.add_sub_cancel_left, ih 0 0 0 m, s4T4, and_self, ite_true, mul_one]
        · intro l hl hne
          simp only [ih 0 0 0 l, hne, and_false, ite_false, zero_mul]
      · simp only [h, ite_false]
        refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
          finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
        rw [ih i j k l]
        by_cases h1 : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = m
        · have h2 : ¬ (a - i = 0 ∧ b - j = 0 ∧ c - k = 0 ∧ d - l = 1) := by omega
          simp only [s4T4, h2, ite_false, mul_zero]
        · simp only [h1, ite_false, zero_mul]

private theorem s4_mul_monomial {R : Type*} [CommRing R] (f : S4 R) (c : R) (p q r s : Nat)
    (a b c' d : Nat) :
    (f * (fun i j k l => if i = p ∧ j = q ∧ k = r ∧ l = s then c else 0 : S4 R)) a b c' d =
    if p ≤ a ∧ q ≤ b ∧ r ≤ c' ∧ s ≤ d then f (a - p) (b - q) (c' - r) (d - s) * c else 0 := by
  change fps4Mul f (fun i j k l => if i = p ∧ j = q ∧ k = r ∧ l = s then c else 0) a b c' d = _
  unfold fps4Mul
  by_cases h : p ≤ a ∧ q ≤ b ∧ r ≤ c' ∧ s ≤ d
  · simp only [h, and_self, ite_true]
    rw [finSumLt_single (k := a - p) (by omega)]
    · rw [finSumLt_single (k := b - q) (by omega)]
      · rw [finSumLt_single (k := c' - r) (by omega)]
        · rw [finSumLt_single (k := d - s) (by omega)]
          · have ha : a - (a - p) = p := by omega
            have hb : b - (b - q) = q := by omega
            have hc : c' - (c' - r) = r := by omega
            have hd : d - (d - s) = s := by omega
            simp only [ha, hb, hc, hd, and_self, ite_true]
          · intro l hl hne
            have : d - l ≠ s := by omega
            simp only [this, and_false, ite_false, mul_zero]
        · intro k hk hne
          refine finSumLt_eq_zero_of_all_zero fun l _ => ?_
          have : c' - k ≠ r := by omega
          simp only [this, false_and, and_false, ite_false, mul_zero]
      · intro j hj hne
        refine finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
        have : b - j ≠ q := by omega
        simp only [this, false_and, and_false, ite_false, mul_zero]
    · intro i hi hne
      refine finSumLt_eq_zero_of_all_zero fun j _ =>
        finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
      have : a - i ≠ p := by omega
      simp only [this, false_and, ite_false, mul_zero]
  · simp only [h, ite_false]
    refine finSumLt_eq_zero_of_all_zero fun i hi =>
      finSumLt_eq_zero_of_all_zero fun j hj =>
        finSumLt_eq_zero_of_all_zero fun k hk =>
          finSumLt_eq_zero_of_all_zero fun l hl => ?_
    have : ¬ (a - i = p ∧ b - j = q ∧ c' - k = r ∧ d - l = s) := by omega
    simp only [this, ite_false, mul_zero]

private theorem s4_eulerSqrt_sq {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    (s4S1 (eulerSqrt u δ ε) ^ 2 = 1 - 2 * s4Const δ * s4T1 ^ 2 + s4Const ε * s4T1 ^ 4) ∧
    (s4S2 (eulerSqrt u δ ε) ^ 2 = 1 - 2 * s4Const δ * s4T2 ^ 2 + s4Const ε * s4T2 ^ 4) ∧
    (s4S3 (eulerSqrt u δ ε) ^ 2 = 1 - 2 * s4Const δ * s4T3 ^ 2 + s4Const ε * s4T3 ^ 4) ∧
    (s4S4 (eulerSqrt u δ ε) ^ 2 = 1 - 2 * s4Const δ * s4T4 ^ 2 + s4Const ε * s4T4 ^ 4) := by
  have ⟨hT1, hT2, hT3, hT4⟩ := s4_pow_T (R := R)
  have h2d : (2 * s4Const δ : S4 R) = s4Const (2 * δ) := by
    funext a b c d
    have h2 : (2 : S4 R) = s4Const 2 := by
      funext i j k l
      change (if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then (2 : R) else 0) = _
      rfl
    rw [h2]
    change ((s4Const 2 : S4 R) * (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 then δ else 0 : S4 R)) a b c d = s4Const (2 * δ) a b c d
    rw [s4_mul_monomial (s4Const 2) δ 0 0 0 0 a b c d]
    simp only [Nat.zero_le, and_self, ite_true, Nat.sub_zero, s4Const]
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a b c d
    rw [sq, h2d]
    have hR : (1 - s4Const (2 * δ) * s4T1 ^ 2 + s4Const ε * s4T1 ^ 4 : S4 R) a b c d =
        if b = 0 ∧ c = 0 ∧ d = 0 then
          (if a = 0 then 1 else if a = 2 then -(2 * δ) else if a = 4 then ε else 0)
        else 0 := by
      change (1 : S4 R) a b c d - (s4Const (2 * δ) * s4T1 ^ 2 : S4 R) a b c d + (s4Const ε * s4T1 ^ 4 : S4 R) a b c d = _
      have hm2 : (s4Const (2 * δ) * s4T1 ^ 2 : S4 R) a b c d = if a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 2 * δ else 0 := by
        have ht : s4T1 ^ 2 = (fun i j k l => if i = 2 ∧ j = 0 ∧ k = 0 ∧ l = 0 then (1 : R) else 0) := by
          funext i j k l; exact hT1 2 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 2 = 0 ∧ b - 0 = 0 ∧ c - 0 = 0 ∧ d - 0 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      have hm4 : (s4Const ε * s4T1 ^ 4 : S4 R) a b c d = if a = 4 ∧ b = 0 ∧ c = 0 ∧ d = 0 then ε else 0 := by
        have ht : s4T1 ^ 4 = (fun i j k l => if i = 4 ∧ j = 0 ∧ k = 0 ∧ l = 0 then (1 : R) else 0) := by
          funext i j k l; exact hT1 4 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 4 ∧ b = 0 ∧ c = 0 ∧ d = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 4 = 0 ∧ b - 0 = 0 ∧ c - 0 = 0 ∧ d - 0 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      rw [hm2, hm4]
      by_cases hbcd : b = 0 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hbcd
        change fps4One a 0 0 0 - _ + _ = _
        rcases a with _ | _ | _ | _ | _ | a <;> simp [fps4One]
      · have h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega
        have h2 : ¬ (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega
        have h4 : ¬ (a = 4 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega
        change fps4One a b c d - _ + _ = _
        unfold fps4One
        rw [if_neg h0, if_neg h2, if_neg h4, if_neg hbcd]
        simp only [sub_zero, add_zero]
    rw [hR]
    change fps4Mul (s4S1 (eulerSqrt u δ ε)) (s4S1 (eulerSqrt u δ ε)) a b c d = _
    unfold fps4Mul s4S1
    by_cases hbcd : b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hbcd
      simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, and_self, ite_true]
      exact eulerSqrt_sq_coeff u δ ε hu a
    · simp only [hbcd, ite_false]
      refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
        finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
      by_cases h1 : j = 0 ∧ k = 0 ∧ l = 0
      · have h2 : ¬ (b - j = 0 ∧ c - k = 0 ∧ d - l = 0) := by omega
        simp only [h2, ite_false, mul_zero]
      · simp only [h1, ite_false, zero_mul]
  · funext a b c d
    rw [sq, h2d]
    have hR : (1 - s4Const (2 * δ) * s4T2 ^ 2 + s4Const ε * s4T2 ^ 4 : S4 R) a b c d =
        if a = 0 ∧ c = 0 ∧ d = 0 then
          (if b = 0 then 1 else if b = 2 then -(2 * δ) else if b = 4 then ε else 0)
        else 0 := by
      change (1 : S4 R) a b c d - (s4Const (2 * δ) * s4T2 ^ 2 : S4 R) a b c d + (s4Const ε * s4T2 ^ 4 : S4 R) a b c d = _
      have hm2 : (s4Const (2 * δ) * s4T2 ^ 2 : S4 R) a b c d = if a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0 then 2 * δ else 0 := by
        have ht : s4T2 ^ 2 = (fun i j k l => if i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 0 then (1 : R) else 0) := by
          funext i j k l; exact hT2 2 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 0 = 0 ∧ b - 2 = 0 ∧ c - 0 = 0 ∧ d - 0 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      have hm4 : (s4Const ε * s4T2 ^ 4 : S4 R) a b c d = if a = 0 ∧ b = 4 ∧ c = 0 ∧ d = 0 then ε else 0 := by
        have ht : s4T2 ^ 4 = (fun i j k l => if i = 0 ∧ j = 4 ∧ k = 0 ∧ l = 0 then (1 : R) else 0) := by
          funext i j k l; exact hT2 4 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 0 ∧ b = 4 ∧ c = 0 ∧ d = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 0 = 0 ∧ b - 4 = 0 ∧ c - 0 = 0 ∧ d - 0 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      rw [hm2, hm4]
      by_cases hacd : a = 0 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hacd
        change fps4One 0 b 0 0 - _ + _ = _
        rcases b with _ | _ | _ | _ | _ | b <;> simp [fps4One]
      · have h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega
        have h2 : ¬ (a = 0 ∧ b = 2 ∧ c = 0 ∧ d = 0) := by omega
        have h4 : ¬ (a = 0 ∧ b = 4 ∧ c = 0 ∧ d = 0) := by omega
        change fps4One a b c d - _ + _ = _
        simp only [fps4One, hacd, h0, h2, h4, ite_false, sub_zero, add_zero]
    rw [hR]
    change fps4Mul (s4S2 (eulerSqrt u δ ε)) (s4S2 (eulerSqrt u δ ε)) a b c d = _
    unfold fps4Mul s4S2
    by_cases hacd : a = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hacd
      simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, and_self, ite_true]
      exact eulerSqrt_sq_coeff u δ ε hu b
    · simp only [hacd, ite_false]
      refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
        finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
      by_cases h1 : i = 0 ∧ k = 0 ∧ l = 0
      · have h2 : ¬ (a - i = 0 ∧ c - k = 0 ∧ d - l = 0) := by omega
        simp only [h2, ite_false, mul_zero]
      · simp only [h1, ite_false, zero_mul]
  · funext a b c d
    rw [sq, h2d]
    have hR : (1 - s4Const (2 * δ) * s4T3 ^ 2 + s4Const ε * s4T3 ^ 4 : S4 R) a b c d =
        if a = 0 ∧ b = 0 ∧ d = 0 then
          (if c = 0 then 1 else if c = 2 then -(2 * δ) else if c = 4 then ε else 0)
        else 0 := by
      change (1 : S4 R) a b c d - (s4Const (2 * δ) * s4T3 ^ 2 : S4 R) a b c d + (s4Const ε * s4T3 ^ 4 : S4 R) a b c d = _
      have hm2 : (s4Const (2 * δ) * s4T3 ^ 2 : S4 R) a b c d = if a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0 then 2 * δ else 0 := by
        have ht : s4T3 ^ 2 = (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 0 then (1 : R) else 0) := by
          funext i j k l; exact hT3 2 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 0 = 0 ∧ b - 0 = 0 ∧ c - 2 = 0 ∧ d - 0 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      have hm4 : (s4Const ε * s4T3 ^ 4 : S4 R) a b c d = if a = 0 ∧ b = 0 ∧ c = 4 ∧ d = 0 then ε else 0 := by
        have ht : s4T3 ^ 4 = (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 4 ∧ l = 0 then (1 : R) else 0) := by
          funext i j k l; exact hT3 4 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 0 ∧ b = 0 ∧ c = 4 ∧ d = 0
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 0 = 0 ∧ b - 0 = 0 ∧ c - 4 = 0 ∧ d - 0 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      rw [hm2, hm4]
      by_cases habd : a = 0 ∧ b = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl⟩ := habd
        change fps4One 0 0 c 0 - _ + _ = _
        rcases c with _ | _ | _ | _ | _ | c <;> simp [fps4One]
      · have h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega
        have h2 : ¬ (a = 0 ∧ b = 0 ∧ c = 2 ∧ d = 0) := by omega
        have h4 : ¬ (a = 0 ∧ b = 0 ∧ c = 4 ∧ d = 0) := by omega
        change fps4One a b c d - _ + _ = _
        simp only [fps4One, habd, h0, h2, h4, ite_false, sub_zero, add_zero]
    rw [hR]
    change fps4Mul (s4S3 (eulerSqrt u δ ε)) (s4S3 (eulerSqrt u δ ε)) a b c d = _
    unfold fps4Mul s4S3
    by_cases habd : a = 0 ∧ b = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl⟩ := habd
      simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, and_self, ite_true]
      exact eulerSqrt_sq_coeff u δ ε hu c
    · simp only [habd, ite_false]
      refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
        finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
      by_cases h1 : i = 0 ∧ j = 0 ∧ l = 0
      · have h2 : ¬ (a - i = 0 ∧ b - j = 0 ∧ d - l = 0) := by omega
        simp only [h2, ite_false, mul_zero]
      · simp only [h1, ite_false, zero_mul]
  · funext a b c d
    rw [sq, h2d]
    have hR : (1 - s4Const (2 * δ) * s4T4 ^ 2 + s4Const ε * s4T4 ^ 4 : S4 R) a b c d =
        if a = 0 ∧ b = 0 ∧ c = 0 then
          (if d = 0 then 1 else if d = 2 then -(2 * δ) else if d = 4 then ε else 0)
        else 0 := by
      change (1 : S4 R) a b c d - (s4Const (2 * δ) * s4T4 ^ 2 : S4 R) a b c d + (s4Const ε * s4T4 ^ 4 : S4 R) a b c d = _
      have hm2 : (s4Const (2 * δ) * s4T4 ^ 2 : S4 R) a b c d = if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2 then 2 * δ else 0 := by
        have ht : s4T4 ^ 2 = (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 2 then (1 : R) else 0) := by
          funext i j k l; exact hT4 2 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 0 = 0 ∧ b - 0 = 0 ∧ c - 0 = 0 ∧ d - 2 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      have hm4 : (s4Const ε * s4T4 ^ 4 : S4 R) a b c d = if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 4 then ε else 0 := by
        have ht : s4T4 ^ 4 = (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 4 then (1 : R) else 0) := by
          funext i j k l; exact hT4 4 i j k l
        rw [ht, s4_mul_monomial]
        by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 4
        · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [s4Const]
        · simp only [h, ite_false]
          split_ifs with hle
          · have hne : ¬ (a - 0 = 0 ∧ b - 0 = 0 ∧ c - 0 = 0 ∧ d - 4 = 0) := by omega
            simp only [s4Const, hne, ite_false, zero_mul]
          · rfl
      rw [hm2, hm4]
      by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
      · obtain ⟨rfl, rfl, rfl⟩ := habc
        change fps4One 0 0 0 d - _ + _ = _
        rcases d with _ | _ | _ | _ | _ | d <;> simp [fps4One]
      · have h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by omega
        have h2 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 2) := by omega
        have h4 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 4) := by omega
        change fps4One a b c d - _ + _ = _
        simp only [fps4One, habc, h0, h2, h4, ite_false, sub_zero, add_zero]
    rw [hR]
    change fps4Mul (s4S4 (eulerSqrt u δ ε)) (s4S4 (eulerSqrt u δ ε)) a b c d = _
    unfold fps4Mul s4S4
    by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := habc
      simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, and_self, ite_true]
      exact eulerSqrt_sq_coeff u δ ε hu d
    · simp only [habc, ite_false]
      refine finSumLt_eq_zero_of_all_zero fun i _ => finSumLt_eq_zero_of_all_zero fun j _ =>
        finSumLt_eq_zero_of_all_zero fun k _ => finSumLt_eq_zero_of_all_zero fun l _ => ?_
      by_cases h1 : i = 0 ∧ j = 0 ∧ k = 0
      · have h2 : ¬ (a - i = 0 ∧ b - j = 0 ∧ c - k = 0) := by omega
        simp only [h2, ite_false, mul_zero]
      · simp only [h1, ite_false, zero_mul]

private theorem eulerSqrt_neg_pow {R : Type*} [CommRing R] (u δ ε : R) (n : Nat) :
    (-1 : R) ^ n * eulerSqrt u δ ε n = eulerSqrt u δ ε n := by
  by_cases hn : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [hm, pow_mul]
    have hsq : (-1 : R) ^ 2 = 1 := by grind
    rw [hsq, one_pow, one_mul]
  · simp only [eulerSqrt, hn, ite_false, mul_zero]

private theorem eulerFGL_vanishes_cp3 {R : Type*} [CommRing R] (u δ ε : R) (hu : 2 * u = 1) :
    VanishesOnCP3Bundles (eulerFGL u δ ε) := by
  let F := eulerFGL u δ ε
  let s := eulerSqrt u δ ε
  let t1 : S4 R := s4T1
  let t2 : S4 R := s4T2
  let t3 : S4 R := s4T3
  let t4 : S4 R := s4T4
  let s1 : S4 R := s4S1 s
  let s2 : S4 R := s4S2 s
  let s3 : S4 R := s4S3 s
  let s4 : S4 R := s4S4 s
  let d12 : S4 R := fps4Diff12 F
  let d13 : S4 R := fps4Diff13 F
  let d14 : S4 R := fps4Diff14 F
  let d23 : S4 R := fps4Diff23 F
  let d24 : S4 R := fps4Diff24 F
  let d34 : S4 R := fps4Diff34 F
  have ⟨hT1, hT2, hT3, hT4⟩ := s4_pow_T (R := R)
  have ⟨hs1, hs2, hs3, hs4⟩ := s4_eulerSqrt_sq u δ ε hu
  have hmul0 : ∀ (f g : S4 R), (f * g) 0 0 0 0 = f 0 0 0 0 * g 0 0 0 0 := by
    intro f g
    change fps4Mul f g 0 0 0 0 = _
    unfold fps4Mul
    simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero]
  have hD0_of : ∀ (tI tJ : S4 R), tI 0 0 0 0 = 0 →
      (1 - s4Const ε * tI ^ 2 * tJ ^ 2 : S4 R) 0 0 0 0 = 1 := by
    intro tI tJ htI0
    have hone0 : (1 : S4 R) 0 0 0 0 = 1 := by change fps4One 0 0 0 0 = 1; simp [fps4One]
    change (1 : S4 R) 0 0 0 0 - (s4Const ε * tI ^ 2 * tJ ^ 2 : S4 R) 0 0 0 0 = 1
    simp only [hmul0, sq, htI0, mul_zero, zero_mul, sub_zero, hone0]
  have hmon_of : ∀ (p q r s' : Nat) (f1 f2 : S4 R) (p1 q1 r1 s1' p2 q2 r2 s2' : Nat),
      p1 + p2 = p → q1 + q2 = q → r1 + r2 = r → s1' + s2' = s' →
      (∀ i j k l, f1 i j k l = if i = p1 ∧ j = q1 ∧ k = r1 ∧ l = s1' then (1 : R) else 0) →
      (∀ i j k l, f2 i j k l = if i = p2 ∧ j = q2 ∧ k = r2 ∧ l = s2' then (1 : R) else 0) →
      (s4Const ε * f1 * f2 : S4 R) =
        fun i j k l => if i = p ∧ j = q ∧ k = r ∧ l = s' then ε else 0 := by
    intro p q r s' f1 f2 p1 q1 r1 s1' p2 q2 r2 s2' hp hq hr hs hf1 hf2
    funext a b c d
    have h1 : f1 = fun i j k l => if i = p1 ∧ j = q1 ∧ k = r1 ∧ l = s1' then (1 : R) else 0 := by
      funext i j k l; exact hf1 i j k l
    have h2 : f2 = fun i j k l => if i = p2 ∧ j = q2 ∧ k = r2 ∧ l = s2' then (1 : R) else 0 := by
      funext i j k l; exact hf2 i j k l
    rw [h1, h2, s4_mul_monomial, s4_mul_monomial]
    by_cases h : a = p ∧ b = q ∧ c = r ∧ d = s'
    · have hle2 : p2 ≤ a ∧ q2 ≤ b ∧ r2 ≤ c ∧ s2' ≤ d := by omega
      have hle1 : p1 ≤ a - p2 ∧ q1 ≤ b - q2 ∧ r1 ≤ c - r2 ∧ s1' ≤ d - s2' := by omega
      have h0 : a - p2 - p1 = 0 ∧ b - q2 - q1 = 0 ∧ c - r2 - r1 = 0 ∧ d - s2' - s1' = 0 := by omega
      rw [if_pos h, if_pos hle2, if_pos hle1]
      simp only [s4Const, h0, and_self, ite_true, mul_one]
    · simp only [h, ite_false]
      by_cases hle2 : p2 ≤ a ∧ q2 ≤ b ∧ r2 ≤ c ∧ s2' ≤ d
      · simp only [hle2, and_self, ite_true]
        by_cases hle1 : p1 ≤ a - p2 ∧ q1 ≤ b - q2 ∧ r1 ≤ c - r2 ∧ s1' ≤ d - s2'
        · have hne : ¬ (a - p2 - p1 = 0 ∧ b - q2 - q1 = 0 ∧ c - r2 - r1 = 0 ∧ d - s2' - s1' = 0) := by omega
          simp only [hle1, and_self, ite_true, s4Const, hne, ite_false, zero_mul]
        · simp only [hle1, ite_false, zero_mul]
      · simp only [hle2, ite_false]
  have hmon12 : (s4Const ε * t1 ^ 2 * t2 ^ 2 : S4 R) =
      fun i j k l => if i = 2 ∧ j = 2 ∧ k = 0 ∧ l = 0 then ε else 0 :=
    hmon_of 2 2 0 0 (t1 ^ 2) (t2 ^ 2) 2 0 0 0 0 2 0 0 rfl rfl rfl rfl (hT1 2) (hT2 2)
  have hmon13 : (s4Const ε * t1 ^ 2 * t3 ^ 2 : S4 R) =
      fun i j k l => if i = 2 ∧ j = 0 ∧ k = 2 ∧ l = 0 then ε else 0 :=
    hmon_of 2 0 2 0 (t1 ^ 2) (t3 ^ 2) 2 0 0 0 0 0 2 0 rfl rfl rfl rfl (hT1 2) (hT3 2)
  have hmon14 : (s4Const ε * t1 ^ 2 * t4 ^ 2 : S4 R) =
      fun i j k l => if i = 2 ∧ j = 0 ∧ k = 0 ∧ l = 2 then ε else 0 :=
    hmon_of 2 0 0 2 (t1 ^ 2) (t4 ^ 2) 2 0 0 0 0 0 0 2 rfl rfl rfl rfl (hT1 2) (hT4 2)
  have hmon23 : (s4Const ε * t2 ^ 2 * t3 ^ 2 : S4 R) =
      fun i j k l => if i = 0 ∧ j = 2 ∧ k = 2 ∧ l = 0 then ε else 0 :=
    hmon_of 0 2 2 0 (t2 ^ 2) (t3 ^ 2) 0 2 0 0 0 0 2 0 rfl rfl rfl rfl (hT2 2) (hT3 2)
  have hmon24 : (s4Const ε * t2 ^ 2 * t4 ^ 2 : S4 R) =
      fun i j k l => if i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 2 then ε else 0 :=
    hmon_of 0 2 0 2 (t2 ^ 2) (t4 ^ 2) 0 2 0 0 0 0 0 2 rfl rfl rfl rfl (hT2 2) (hT4 2)
  have hmon34 : (s4Const ε * t3 ^ 2 * t4 ^ 2 : S4 R) =
      fun i j k l => if i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 2 then ε else 0 :=
    hmon_of 0 0 2 2 (t3 ^ 2) (t4 ^ 2) 0 0 2 0 0 0 0 2 rfl rfl rfl rfl (hT3 2) (hT4 2)
  have h12 : d12 * (t2 * s1 + t1 * s2) = t2 ^ 2 - t1 ^ 2 := by
    refine s4_euler_pair_rel δ ε t1 t2 s1 s2 d12 ?_ hs1 hs2 (hD0_of t1 t2 (by simp [t1, s4T1]))
    intro a b c d
    rw [mul_sub, mul_one, hmon12, mul_comm t2 s1, mul_comm t1 s2]
    change d12 a b c d - (d12 * (fun i j k l => if i = 2 ∧ j = 2 ∧ k = 0 ∧ l = 0 then ε else 0) : S4 R) a b c d =
      (s1 * t2) a b c d - (s2 * t1) a b c d
    dsimp only [t1, t2]; unfold s4T1 s4T2
    rw [s4_mul_monomial d12 ε 2 2 0 0 a b c d, s4_mul_monomial s1 1 0 1 0 0 a b c d,
      s4_mul_monomial s2 1 1 0 0 0 a b c d]
    by_cases hcd : c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := hcd
      have h2v := eulerFGL_mul_den_2var u δ ε b a
      have hpow2 : ∀ n, 2 ≤ n → (-1 : R) ^ (n - 2) = (-1 : R) ^ n := by
        intro n hn
        have : n = (n - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        have hsq : (-1 : R) ^ 2 = 1 := by grind
        rw [hsq, mul_one]
      have hLHS : d12 a b 0 0 - (if 2 ≤ a ∧ 2 ≤ b ∧ 0 ≤ 0 ∧ 0 ≤ 0 then d12 (a - 2) (b - 2) 0 0 * ε else 0) =
          (-1 : R) ^ a * (F b a - if 2 ≤ b ∧ 2 ≤ a then ε * F (b - 2) (a - 2) else 0) := by
        by_cases hab : 2 ≤ a ∧ 2 ≤ b
        · have hab4 : 2 ≤ a ∧ 2 ≤ b ∧ 0 ≤ 0 ∧ 0 ≤ 0 := by omega
          simp only [d12, fps4Diff12, hab4, and_self, ite_true, hpow2 a hab.1]
          grind
        · have hab4 : ¬ (2 ≤ a ∧ 2 ≤ b ∧ 0 ≤ 0 ∧ 0 ≤ 0) := by omega
          have hab' : ¬ (2 ≤ b ∧ 2 ≤ a) := by omega
          rw [if_neg hab4, if_neg hab']
          simp only [d12, fps4Diff12, and_self, ite_true, sub_zero]
      rw [hLHS, h2v]
      have hR1 : (if 0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ 0 ∧ 0 ≤ 0 then s1 (a - 0) (b - 1) 0 0 * 1 else 0) =
          if b = 1 then s a else 0 := by
        by_cases hb : b = 1
        · subst hb; simp [s1, s4S1]
        · by_cases hb1 : 1 ≤ b
          · have : b - 1 ≠ 0 := by omega
            simp [hb, hb1, s1, s4S1, this]
          · simp [hb, hb1]
      have hR2 : (if 1 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 0 ∧ 0 ≤ 0 then s2 (a - 1) (b - 0) 0 0 * 1 else 0) =
          if a = 1 then s b else 0 := by
        by_cases ha : a = 1
        · subst ha; simp [s2, s4S2]
        · by_cases ha1 : 1 ≤ a
          · have : a - 1 ≠ 0 := by omega
            simp [ha, ha1, s2, s4S2, this]
          · simp [ha, ha1]
      rw [hR1, hR2, mul_add]
      have hterm1 : (-1 : R) ^ a * (if b = 1 then s a else 0) = if b = 1 then s a else 0 := by
        by_cases hb : b = 1
        · simp only [hb, ite_true, s, eulerSqrt_neg_pow]
        · simp only [hb, ite_false, mul_zero]
      have hterm2 : (-1 : R) ^ a * (if a = 1 then s b else 0) = -(if a = 1 then s b else 0) := by
        by_cases ha : a = 1
        · subst ha; simp only [ite_true, pow_one]; grind
        · simp only [ha, ite_false, mul_zero, neg_zero]
      rw [hterm1, hterm2]; grind
    · have h1 : d12 a b c d = 0 := by simp [d12, fps4Diff12, hcd]
      have h2 : d12 (a - 2) (b - 2) (c - 0) (d - 0) = 0 := by simp [d12, fps4Diff12, hcd]
      have h3 : s1 (a - 0) (b - 1) (c - 0) (d - 0) = 0 := by
        simp only [s1, s4S1, Nat.sub_zero]
        have : ¬ (b - 1 = 0 ∧ c = 0 ∧ d = 0) := by omega
        simp [this]
      have h4 : s2 (a - 1) (b - 0) (c - 0) (d - 0) = 0 := by
        simp only [s2, s4S2, Nat.sub_zero]
        have : ¬ (a - 1 = 0 ∧ c = 0 ∧ d = 0) := by omega
        simp [this]
      rw [h1, h2, h3, h4]; simp only [zero_mul, ite_self, sub_self]
  have h13 : d13 * (t3 * s1 + t1 * s3) = t3 ^ 2 - t1 ^ 2 := by
    refine s4_euler_pair_rel δ ε t1 t3 s1 s3 d13 ?_ hs1 hs3 (hD0_of t1 t3 (by simp [t1, s4T1]))
    intro a b c d
    rw [mul_sub, mul_one, hmon13, mul_comm t3 s1, mul_comm t1 s3]
    change d13 a b c d - (d13 * (fun i j k l => if i = 2 ∧ j = 0 ∧ k = 2 ∧ l = 0 then ε else 0) : S4 R) a b c d =
      (s1 * t3) a b c d - (s3 * t1) a b c d
    dsimp only [t1, t3]; unfold s4T1 s4T3
    rw [s4_mul_monomial d13 ε 2 0 2 0 a b c d, s4_mul_monomial s1 1 0 0 1 0 a b c d,
      s4_mul_monomial s3 1 1 0 0 0 a b c d]
    by_cases hbd : b = 0 ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := hbd
      have h2v := eulerFGL_mul_den_2var u δ ε c a
      have hpow2 : ∀ n, 2 ≤ n → (-1 : R) ^ (n - 2) = (-1 : R) ^ n := by
        intro n hn
        have : n = (n - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        have hsq : (-1 : R) ^ 2 = 1 := by grind
        rw [hsq, mul_one]
      have hLHS : d13 a 0 c 0 - (if 2 ≤ a ∧ 0 ≤ 0 ∧ 2 ≤ c ∧ 0 ≤ 0 then d13 (a - 2) 0 (c - 2) 0 * ε else 0) =
          (-1 : R) ^ a * (F c a - if 2 ≤ c ∧ 2 ≤ a then ε * F (c - 2) (a - 2) else 0) := by
        by_cases hac : 2 ≤ a ∧ 2 ≤ c
        · have hac4 : 2 ≤ a ∧ 0 ≤ 0 ∧ 2 ≤ c ∧ 0 ≤ 0 := by omega
          simp only [d13, fps4Diff13, hac4, and_self, ite_true, hpow2 a hac.1]
          grind
        · have hac4 : ¬ (2 ≤ a ∧ 0 ≤ 0 ∧ 2 ≤ c ∧ 0 ≤ 0) := by omega
          have hac' : ¬ (2 ≤ c ∧ 2 ≤ a) := by omega
          simp only [d13, fps4Diff13, hac4, hac', ite_false, and_self, ite_true, sub_zero]
      rw [hLHS, h2v]
      have hR1 : (if 0 ≤ a ∧ 0 ≤ 0 ∧ 1 ≤ c ∧ 0 ≤ 0 then s1 (a - 0) 0 (c - 1) 0 * 1 else 0) =
          if c = 1 then s a else 0 := by
        by_cases hc : c = 1
        · subst hc; simp [s1, s4S1]
        · by_cases hc1 : 1 ≤ c
          · have : c - 1 ≠ 0 := by omega
            simp [hc, hc1, s1, s4S1, this]
          · simp [hc, hc1]
      have hR2 : (if 1 ≤ a ∧ 0 ≤ 0 ∧ 0 ≤ c ∧ 0 ≤ 0 then s3 (a - 1) 0 (c - 0) 0 * 1 else 0) =
          if a = 1 then s c else 0 := by
        by_cases ha : a = 1
        · subst ha; simp [s3, s4S3]
        · by_cases ha1 : 1 ≤ a
          · have : a - 1 ≠ 0 := by omega
            simp [ha, ha1, s3, s4S3, this]
          · simp [ha, ha1]
      rw [hR1, hR2, mul_add]
      have hterm1 : (-1 : R) ^ a * (if c = 1 then s a else 0) = if c = 1 then s a else 0 := by
        by_cases hc : c = 1
        · simp only [hc, ite_true, s, eulerSqrt_neg_pow]
        · simp only [hc, ite_false, mul_zero]
      have hterm2 : (-1 : R) ^ a * (if a = 1 then s c else 0) = -(if a = 1 then s c else 0) := by
        by_cases ha : a = 1
        · subst ha; simp only [ite_true, pow_one]; grind
        · simp only [ha, ite_false, mul_zero, neg_zero]
      rw [hterm1, hterm2]; grind
    · have h1 : d13 a b c d = 0 := by simp [d13, fps4Diff13, hbd]
      have h2 : d13 (a - 2) (b - 0) (c - 2) (d - 0) = 0 := by simp [d13, fps4Diff13, hbd]
      have h3 : s1 (a - 0) (b - 0) (c - 1) (d - 0) = 0 := by
        simp only [s1, s4S1, Nat.sub_zero]
        have : ¬ (b = 0 ∧ c - 1 = 0 ∧ d = 0) := by omega
        simp [this]
      have h4 : s3 (a - 1) (b - 0) (c - 0) (d - 0) = 0 := by
        simp only [s3, s4S3, Nat.sub_zero]
        have : ¬ (a - 1 = 0 ∧ b = 0 ∧ d = 0) := by omega
        simp [this]
      rw [h1, h2, h3, h4]; simp only [zero_mul, ite_self, sub_self]
  have h14 : d14 * (t4 * s1 + t1 * s4) = t4 ^ 2 - t1 ^ 2 := by
    refine s4_euler_pair_rel δ ε t1 t4 s1 s4 d14 ?_ hs1 hs4 (hD0_of t1 t4 (by simp [t1, s4T1]))
    intro a b c d
    rw [mul_sub, mul_one, hmon14, mul_comm t4 s1, mul_comm t1 s4]
    change d14 a b c d - (d14 * (fun i j k l => if i = 2 ∧ j = 0 ∧ k = 0 ∧ l = 2 then ε else 0) : S4 R) a b c d =
      (s1 * t4) a b c d - (s4 * t1) a b c d
    dsimp only [t1, t4]; unfold s4T1 s4T4
    rw [s4_mul_monomial d14 ε 2 0 0 2 a b c d, s4_mul_monomial s1 1 0 0 0 1 a b c d,
      s4_mul_monomial s4 1 1 0 0 0 a b c d]
    by_cases hbc : b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := hbc
      have h2v := eulerFGL_mul_den_2var u δ ε d a
      have hpow2 : ∀ n, 2 ≤ n → (-1 : R) ^ (n - 2) = (-1 : R) ^ n := by
        intro n hn
        have : n = (n - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        have hsq : (-1 : R) ^ 2 = 1 := by grind
        rw [hsq, mul_one]
      have hLHS : d14 a 0 0 d - (if 2 ≤ a ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ 2 ≤ d then d14 (a - 2) 0 0 (d - 2) * ε else 0) =
          (-1 : R) ^ a * (F d a - if 2 ≤ d ∧ 2 ≤ a then ε * F (d - 2) (a - 2) else 0) := by
        by_cases had : 2 ≤ a ∧ 2 ≤ d
        · have had4 : 2 ≤ a ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ 2 ≤ d := by omega
          simp only [d14, fps4Diff14, had4, and_self, ite_true, hpow2 a had.1]
          grind
        · have had4 : ¬ (2 ≤ a ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ 2 ≤ d) := by omega
          have had' : ¬ (2 ≤ d ∧ 2 ≤ a) := by omega
          simp only [d14, fps4Diff14, had4, had', ite_false, and_self, ite_true, sub_zero]
      rw [hLHS, h2v]
      have hR1 : (if 0 ≤ a ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ 1 ≤ d then s1 (a - 0) 0 0 (d - 1) * 1 else 0) =
          if d = 1 then s a else 0 := by
        by_cases hd : d = 1
        · subst hd; simp [s1, s4S1]
        · by_cases hd1 : 1 ≤ d
          · have : d - 1 ≠ 0 := by omega
            simp [hd, hd1, s1, s4S1, this]
          · simp [hd, hd1]
      have hR2 : (if 1 ≤ a ∧ 0 ≤ 0 ∧ 0 ≤ 0 ∧ 0 ≤ d then s4 (a - 1) 0 0 (d - 0) * 1 else 0) =
          if a = 1 then s d else 0 := by
        by_cases ha : a = 1
        · subst ha; simp [s4, s4S4]
        · by_cases ha1 : 1 ≤ a
          · have : a - 1 ≠ 0 := by omega
            simp [ha, ha1, s4, s4S4, this]
          · simp [ha, ha1]
      rw [hR1, hR2, mul_add]
      have hterm1 : (-1 : R) ^ a * (if d = 1 then s a else 0) = if d = 1 then s a else 0 := by
        by_cases hd : d = 1
        · simp only [hd, ite_true, s, eulerSqrt_neg_pow]
        · simp only [hd, ite_false, mul_zero]
      have hterm2 : (-1 : R) ^ a * (if a = 1 then s d else 0) = -(if a = 1 then s d else 0) := by
        by_cases ha : a = 1
        · subst ha; simp only [ite_true, pow_one]; grind
        · simp only [ha, ite_false, mul_zero, neg_zero]
      rw [hterm1, hterm2]; grind
    · have h1 : d14 a b c d = 0 := by simp [d14, fps4Diff14, hbc]
      have h2 : d14 (a - 2) (b - 0) (c - 0) (d - 2) = 0 := by simp [d14, fps4Diff14, hbc]
      have h3 : s1 (a - 0) (b - 0) (c - 0) (d - 1) = 0 := by
        simp only [s1, s4S1, Nat.sub_zero]
        have : ¬ (b = 0 ∧ c = 0 ∧ d - 1 = 0) := by omega
        simp [this]
      have h4 : s4 (a - 1) (b - 0) (c - 0) (d - 0) = 0 := by
        simp only [s4, s4S4, Nat.sub_zero]
        have : ¬ (a - 1 = 0 ∧ b = 0 ∧ c = 0) := by omega
        simp [this]
      rw [h1, h2, h3, h4]; simp only [zero_mul, ite_self, sub_self]
  have h23 : d23 * (t3 * s2 + t2 * s3) = t3 ^ 2 - t2 ^ 2 := by
    refine s4_euler_pair_rel δ ε t2 t3 s2 s3 d23 ?_ hs2 hs3 (hD0_of t2 t3 (by simp [t2, s4T2]))
    intro a b c d
    rw [mul_sub, mul_one, hmon23, mul_comm t3 s2, mul_comm t2 s3]
    change d23 a b c d - (d23 * (fun i j k l => if i = 0 ∧ j = 2 ∧ k = 2 ∧ l = 0 then ε else 0) : S4 R) a b c d =
      (s2 * t3) a b c d - (s3 * t2) a b c d
    dsimp only [t2, t3]; unfold s4T2 s4T3
    rw [s4_mul_monomial d23 ε 0 2 2 0 a b c d, s4_mul_monomial s2 1 0 0 1 0 a b c d,
      s4_mul_monomial s3 1 0 1 0 0 a b c d]
    by_cases had : a = 0 ∧ d = 0
    · obtain ⟨rfl, rfl⟩ := had
      have h2v := eulerFGL_mul_den_2var u δ ε c b
      have hpow2 : ∀ n, 2 ≤ n → (-1 : R) ^ (n - 2) = (-1 : R) ^ n := by
        intro n hn
        have : n = (n - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        have hsq : (-1 : R) ^ 2 = 1 := by grind
        rw [hsq, mul_one]
      have hLHS : d23 0 b c 0 - (if 0 ≤ 0 ∧ 2 ≤ b ∧ 2 ≤ c ∧ 0 ≤ 0 then d23 0 (b - 2) (c - 2) 0 * ε else 0) =
          (-1 : R) ^ b * (F c b - if 2 ≤ c ∧ 2 ≤ b then ε * F (c - 2) (b - 2) else 0) := by
        by_cases hbc : 2 ≤ b ∧ 2 ≤ c
        · have hbc4 : 0 ≤ 0 ∧ 2 ≤ b ∧ 2 ≤ c ∧ 0 ≤ 0 := by omega
          simp only [d23, fps4Diff23, hbc4, and_self, ite_true, hpow2 b hbc.1]
          grind
        · have hbc4 : ¬ (0 ≤ 0 ∧ 2 ≤ b ∧ 2 ≤ c ∧ 0 ≤ 0) := by omega
          have hbc' : ¬ (2 ≤ c ∧ 2 ≤ b) := by omega
          simp only [d23, fps4Diff23, hbc4, hbc', ite_false, and_self, ite_true, sub_zero]
      rw [hLHS, h2v]
      have hR1 : (if 0 ≤ 0 ∧ 0 ≤ b ∧ 1 ≤ c ∧ 0 ≤ 0 then s2 0 (b - 0) (c - 1) 0 * 1 else 0) =
          if c = 1 then s b else 0 := by
        by_cases hc : c = 1
        · subst hc; simp [s2, s4S2]
        · by_cases hc1 : 1 ≤ c
          · have : c - 1 ≠ 0 := by omega
            simp [hc, hc1, s2, s4S2, this]
          · simp [hc, hc1]
      have hR2 : (if 0 ≤ 0 ∧ 1 ≤ b ∧ 0 ≤ c ∧ 0 ≤ 0 then s3 0 (b - 1) (c - 0) 0 * 1 else 0) =
          if b = 1 then s c else 0 := by
        by_cases hb : b = 1
        · subst hb; simp [s3, s4S3]
        · by_cases hb1 : 1 ≤ b
          · have : b - 1 ≠ 0 := by omega
            simp [hb, hb1, s3, s4S3, this]
          · simp [hb, hb1]
      rw [hR1, hR2, mul_add]
      have hterm1 : (-1 : R) ^ b * (if c = 1 then s b else 0) = if c = 1 then s b else 0 := by
        by_cases hc : c = 1
        · simp only [hc, ite_true, s, eulerSqrt_neg_pow]
        · simp only [hc, ite_false, mul_zero]
      have hterm2 : (-1 : R) ^ b * (if b = 1 then s c else 0) = -(if b = 1 then s c else 0) := by
        by_cases hb : b = 1
        · subst hb; simp only [ite_true, pow_one]; grind
        · simp only [hb, ite_false, mul_zero, neg_zero]
      rw [hterm1, hterm2]; grind
    · have h1 : d23 a b c d = 0 := by simp [d23, fps4Diff23, had]
      have h2 : d23 (a - 0) (b - 2) (c - 2) (d - 0) = 0 := by simp [d23, fps4Diff23, had]
      have h3 : s2 (a - 0) (b - 0) (c - 1) (d - 0) = 0 := by
        simp only [s2, s4S2, Nat.sub_zero]
        have : ¬ (a = 0 ∧ c - 1 = 0 ∧ d = 0) := by omega
        simp [this]
      have h4 : s3 (a - 0) (b - 1) (c - 0) (d - 0) = 0 := by
        simp only [s3, s4S3, Nat.sub_zero]
        have : ¬ (a = 0 ∧ b - 1 = 0 ∧ d = 0) := by omega
        simp [this]
      rw [h1, h2, h3, h4]; simp only [zero_mul, ite_self, sub_self]
  have h24 : d24 * (t4 * s2 + t2 * s4) = t4 ^ 2 - t2 ^ 2 := by
    refine s4_euler_pair_rel δ ε t2 t4 s2 s4 d24 ?_ hs2 hs4 (hD0_of t2 t4 (by simp [t2, s4T2]))
    intro a b c d
    rw [mul_sub, mul_one, hmon24, mul_comm t4 s2, mul_comm t2 s4]
    change d24 a b c d - (d24 * (fun i j k l => if i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 2 then ε else 0) : S4 R) a b c d =
      (s2 * t4) a b c d - (s4 * t2) a b c d
    dsimp only [t2, t4]; unfold s4T2 s4T4
    rw [s4_mul_monomial d24 ε 0 2 0 2 a b c d, s4_mul_monomial s2 1 0 0 0 1 a b c d,
      s4_mul_monomial s4 1 0 1 0 0 a b c d]
    by_cases hac : a = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := hac
      have h2v := eulerFGL_mul_den_2var u δ ε d b
      have hpow2 : ∀ n, 2 ≤ n → (-1 : R) ^ (n - 2) = (-1 : R) ^ n := by
        intro n hn
        have : n = (n - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        have hsq : (-1 : R) ^ 2 = 1 := by grind
        rw [hsq, mul_one]
      have hLHS : d24 0 b 0 d - (if 0 ≤ 0 ∧ 2 ≤ b ∧ 0 ≤ 0 ∧ 2 ≤ d then d24 0 (b - 2) 0 (d - 2) * ε else 0) =
          (-1 : R) ^ b * (F d b - if 2 ≤ d ∧ 2 ≤ b then ε * F (d - 2) (b - 2) else 0) := by
        by_cases hbd : 2 ≤ b ∧ 2 ≤ d
        · have hbd4 : 0 ≤ 0 ∧ 2 ≤ b ∧ 0 ≤ 0 ∧ 2 ≤ d := by omega
          simp only [d24, fps4Diff24, hbd4, and_self, ite_true, hpow2 b hbd.1]
          grind
        · have hbd4 : ¬ (0 ≤ 0 ∧ 2 ≤ b ∧ 0 ≤ 0 ∧ 2 ≤ d) := by omega
          have hbd' : ¬ (2 ≤ d ∧ 2 ≤ b) := by omega
          simp only [d24, fps4Diff24, hbd4, hbd', ite_false, and_self, ite_true, sub_zero]
      rw [hLHS, h2v]
      have hR1 : (if 0 ≤ 0 ∧ 0 ≤ b ∧ 0 ≤ 0 ∧ 1 ≤ d then s2 0 (b - 0) 0 (d - 1) * 1 else 0) =
          if d = 1 then s b else 0 := by
        by_cases hd : d = 1
        · subst hd; simp [s2, s4S2]
        · by_cases hd1 : 1 ≤ d
          · have : d - 1 ≠ 0 := by omega
            simp [hd, hd1, s2, s4S2, this]
          · simp [hd, hd1]
      have hR2 : (if 0 ≤ 0 ∧ 1 ≤ b ∧ 0 ≤ 0 ∧ 0 ≤ d then s4 0 (b - 1) 0 (d - 0) * 1 else 0) =
          if b = 1 then s d else 0 := by
        by_cases hb : b = 1
        · subst hb; simp [s4, s4S4]
        · by_cases hb1 : 1 ≤ b
          · have : b - 1 ≠ 0 := by omega
            simp [hb, hb1, s4, s4S4, this]
          · simp [hb, hb1]
      rw [hR1, hR2, mul_add]
      have hterm1 : (-1 : R) ^ b * (if d = 1 then s b else 0) = if d = 1 then s b else 0 := by
        by_cases hd : d = 1
        · simp only [hd, ite_true, s, eulerSqrt_neg_pow]
        · simp only [hd, ite_false, mul_zero]
      have hterm2 : (-1 : R) ^ b * (if b = 1 then s d else 0) = -(if b = 1 then s d else 0) := by
        by_cases hb : b = 1
        · subst hb; simp only [ite_true, pow_one]; grind
        · simp only [hb, ite_false, mul_zero, neg_zero]
      rw [hterm1, hterm2]; grind
    · have h1 : d24 a b c d = 0 := by simp [d24, fps4Diff24, hac]
      have h2 : d24 (a - 0) (b - 2) (c - 0) (d - 2) = 0 := by simp [d24, fps4Diff24, hac]
      have h3 : s2 (a - 0) (b - 0) (c - 0) (d - 1) = 0 := by
        simp only [s2, s4S2, Nat.sub_zero]
        have : ¬ (a = 0 ∧ c = 0 ∧ d - 1 = 0) := by omega
        simp [this]
      have h4 : s4 (a - 0) (b - 1) (c - 0) (d - 0) = 0 := by
        simp only [s4, s4S4, Nat.sub_zero]
        have : ¬ (a = 0 ∧ b - 1 = 0 ∧ c = 0) := by omega
        simp [this]
      rw [h1, h2, h3, h4]; simp only [zero_mul, ite_self, sub_self]
  have h34 : d34 * (t4 * s3 + t3 * s4) = t4 ^ 2 - t3 ^ 2 := by
    refine s4_euler_pair_rel δ ε t3 t4 s3 s4 d34 ?_ hs3 hs4 (hD0_of t3 t4 (by simp [t3, s4T3]))
    intro a b c d
    rw [mul_sub, mul_one, hmon34, mul_comm t4 s3, mul_comm t3 s4]
    change d34 a b c d - (d34 * (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 2 then ε else 0) : S4 R) a b c d =
      (s3 * t4) a b c d - (s4 * t3) a b c d
    dsimp only [t3, t4]; unfold s4T3 s4T4
    rw [s4_mul_monomial d34 ε 0 0 2 2 a b c d, s4_mul_monomial s3 1 0 0 0 1 a b c d,
      s4_mul_monomial s4 1 0 0 1 0 a b c d]
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      have h2v := eulerFGL_mul_den_2var u δ ε d c
      have hpow2 : ∀ n, 2 ≤ n → (-1 : R) ^ (n - 2) = (-1 : R) ^ n := by
        intro n hn
        have : n = (n - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        have hsq : (-1 : R) ^ 2 = 1 := by grind
        rw [hsq, mul_one]
      have hLHS : d34 0 0 c d - (if 0 ≤ 0 ∧ 0 ≤ 0 ∧ 2 ≤ c ∧ 2 ≤ d then d34 0 0 (c - 2) (d - 2) * ε else 0) =
          (-1 : R) ^ c * (F d c - if 2 ≤ d ∧ 2 ≤ c then ε * F (d - 2) (c - 2) else 0) := by
        by_cases hcd : 2 ≤ c ∧ 2 ≤ d
        · have hcd4 : 0 ≤ 0 ∧ 0 ≤ 0 ∧ 2 ≤ c ∧ 2 ≤ d := by omega
          simp only [d34, fps4Diff34, hcd4, and_self, ite_true, hpow2 c hcd.1]
          grind
        · have hcd4 : ¬ (0 ≤ 0 ∧ 0 ≤ 0 ∧ 2 ≤ c ∧ 2 ≤ d) := by omega
          have hcd' : ¬ (2 ≤ d ∧ 2 ≤ c) := by omega
          simp only [d34, fps4Diff34, hcd4, hcd', ite_false, and_self, ite_true, sub_zero]
      rw [hLHS, h2v]
      have hR1 : (if 0 ≤ 0 ∧ 0 ≤ 0 ∧ 0 ≤ c ∧ 1 ≤ d then s3 0 0 (c - 0) (d - 1) * 1 else 0) =
          if d = 1 then s c else 0 := by
        by_cases hd : d = 1
        · subst hd; simp [s3, s4S3]
        · by_cases hd1 : 1 ≤ d
          · have : d - 1 ≠ 0 := by omega
            simp [hd, hd1, s3, s4S3, this]
          · simp [hd, hd1]
      have hR2 : (if 0 ≤ 0 ∧ 0 ≤ 0 ∧ 1 ≤ c ∧ 0 ≤ d then s4 0 0 (c - 1) (d - 0) * 1 else 0) =
          if c = 1 then s d else 0 := by
        by_cases hc : c = 1
        · subst hc; simp [s4, s4S4]
        · by_cases hc1 : 1 ≤ c
          · have : c - 1 ≠ 0 := by omega
            simp [hc, hc1, s4, s4S4, this]
          · simp [hc, hc1]
      rw [hR1, hR2, mul_add]
      have hterm1 : (-1 : R) ^ c * (if d = 1 then s c else 0) = if d = 1 then s c else 0 := by
        by_cases hd : d = 1
        · simp only [hd, ite_true, s, eulerSqrt_neg_pow]
        · simp only [hd, ite_false, mul_zero]
      have hterm2 : (-1 : R) ^ c * (if c = 1 then s d else 0) = -(if c = 1 then s d else 0) := by
        by_cases hc : c = 1
        · subst hc; simp only [ite_true, pow_one]; grind
        · simp only [hc, ite_false, mul_zero, neg_zero]
      rw [hterm1, hterm2]; grind
    · have h1 : d34 a b c d = 0 := by simp [d34, fps4Diff34, hab]
      have h2 : d34 (a - 0) (b - 0) (c - 2) (d - 2) = 0 := by simp [d34, fps4Diff34, hab]
      have h3 : s3 (a - 0) (b - 0) (c - 0) (d - 1) = 0 := by
        simp only [s3, s4S3, Nat.sub_zero]
        have : ¬ (a = 0 ∧ b = 0 ∧ d - 1 = 0) := by omega
        simp [this]
      have h4 : s4 (a - 0) (b - 0) (c - 1) (d - 0) = 0 := by
        simp only [s4, s4S4, Nat.sub_zero]
        have : ¬ (a = 0 ∧ b = 0 ∧ c - 1 = 0) := by omega
        simp [this]
      rw [h1, h2, h3, h4]; simp only [zero_mul, ite_self, sub_self]
  have hprod0 := s4_euler_vanishes_algebra δ ε t1 t2 t3 t4 s1 s2 s3 s4 d12 d13 d14 d23 d24 d34
    hs1 hs2 hs3 hs4 h12 h13 h14 h23 h24 h34
  have hs_zero : s 0 = 1 := by simp [s, eulerSqrt, eulerSqrtEven_zero]
  have hs_one : s 1 = 0 := by simp only [s, eulerSqrt, show (1 : Nat) % 2 ≠ 0 by omega, ite_false]
  have hp_eval : ∀ (tI tJ sI sJ : S4 R) (a b c d : Nat),
      (tJ * sI + tI * sJ) a b c d = (sI * tJ) a b c d + (sJ * tI) a b c d := by
    intro tI tJ sI sJ a b c d; rw [mul_comm tJ sI, mul_comm tI sJ]; rfl
  have hcancel1 :
      (t3 * s1 + t1 * s3) * (t4 * s1 + t1 * s4) * (t3 * s2 + t2 * s3) *
      (t4 * s2 + t2 * s4) * (t4 * s3 + t3 * s4) *
      (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) = 0 := by
    refine s4_linear_nzd_b (t2 * s1 + t1 * s2) _ ?_ ?_ ?_ ?_ (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]; exact hprod0)
    · rw [hp_eval]; dsimp only [t1, t2]; unfold s4T1 s4T2; rw [s4_mul_monomial s1 1 0 1 0 0, s4_mul_monomial s2 1 1 0 0 0]; simp
    · rw [hp_eval]; dsimp only [t1, t2]; unfold s4T1 s4T2; rw [s4_mul_monomial s1 1 0 1 0 0, s4_mul_monomial s2 1 1 0 0 0]; simp [s1, s4S1, hs_zero]
    · rw [hp_eval]; dsimp only [t1, t2]; unfold s4T1 s4T2; rw [s4_mul_monomial s1 1 0 1 0 0, s4_mul_monomial s2 1 1 0 0 0]; simp
    · rw [hp_eval]; dsimp only [t1, t2]; unfold s4T1 s4T2; rw [s4_mul_monomial s1 1 0 1 0 0, s4_mul_monomial s2 1 1 0 0 0]; simp
  have hcancel2 :
      (t4 * s1 + t1 * s4) * (t3 * s2 + t2 * s3) * (t4 * s2 + t2 * s4) * (t4 * s3 + t3 * s4) *
      (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) = 0 := by
    refine s4_linear_nzd_c (t3 * s1 + t1 * s3) _ ?_ ?_ ?_ (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]; exact hcancel1)
    · rw [hp_eval]; dsimp only [t1, t3]; unfold s4T1 s4T3; rw [s4_mul_monomial s1 1 0 0 1 0, s4_mul_monomial s3 1 1 0 0 0]; simp
    · rw [hp_eval]; dsimp only [t1, t3]; unfold s4T1 s4T3; rw [s4_mul_monomial s1 1 0 0 1 0, s4_mul_monomial s3 1 1 0 0 0]; simp [s1, s4S1, hs_zero]
    · rw [hp_eval]; dsimp only [t1, t3]; unfold s4T1 s4T3; rw [s4_mul_monomial s1 1 0 0 1 0, s4_mul_monomial s3 1 1 0 0 0]; simp
  have hcancel3 :
      (t3 * s2 + t2 * s3) * (t4 * s2 + t2 * s4) * (t4 * s3 + t3 * s4) *
      (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) = 0 := by
    refine s4_linear_nzd_d (t4 * s1 + t1 * s4) _ ?_ ?_ (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; exact hcancel2)
    · rw [hp_eval]; dsimp only [t1, t4]; unfold s4T1 s4T4; rw [s4_mul_monomial s1 1 0 0 0 1, s4_mul_monomial s4 1 1 0 0 0]; simp
    · rw [hp_eval]; dsimp only [t1, t4]; unfold s4T1 s4T4; rw [s4_mul_monomial s1 1 0 0 0 1, s4_mul_monomial s4 1 1 0 0 0]; simp [s1, s4S1, hs_zero]
  have hcancel4 :
      (t4 * s2 + t2 * s4) * (t4 * s3 + t3 * s4) *
      (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) = 0 := by
    refine s4_linear_nzd_c (t3 * s2 + t2 * s3) _ ?_ ?_ ?_ (by rw [← mul_assoc, ← mul_assoc]; exact hcancel3)
    · rw [hp_eval]; dsimp only [t2, t3]; unfold s4T2 s4T3; rw [s4_mul_monomial s2 1 0 0 1 0, s4_mul_monomial s3 1 0 1 0 0]; simp
    · rw [hp_eval]; dsimp only [t2, t3]; unfold s4T2 s4T3; rw [s4_mul_monomial s2 1 0 0 1 0, s4_mul_monomial s3 1 0 1 0 0]; simp [s2, s4S2, hs_zero]
    · rw [hp_eval]; dsimp only [t2, t3]; unfold s4T2 s4T3; rw [s4_mul_monomial s2 1 0 0 1 0, s4_mul_monomial s3 1 0 1 0 0]; simp
  have hcancel5 :
      (t4 * s3 + t3 * s4) *
      (d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23) = 0 := by
    refine s4_linear_nzd_d (t4 * s2 + t2 * s4) _ ?_ ?_ (by rw [← mul_assoc]; exact hcancel4)
    · rw [hp_eval]; dsimp only [t2, t4]; unfold s4T2 s4T4; rw [s4_mul_monomial s2 1 0 0 0 1, s4_mul_monomial s4 1 0 1 0 0]; simp
    · rw [hp_eval]; dsimp only [t2, t4]; unfold s4T2 s4T4; rw [s4_mul_monomial s2 1 0 0 0 1, s4_mul_monomial s4 1 0 1 0 0]; simp [s2, s4S2, hs_zero]
  have hcancel6 :
      d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23 = 0 := by
    refine s4_linear_nzd_d (t4 * s3 + t3 * s4) _ ?_ ?_ hcancel5
    · rw [hp_eval]; dsimp only [t3, t4]; unfold s4T3 s4T4; rw [s4_mul_monomial s3 1 0 0 0 1, s4_mul_monomial s4 1 0 0 1 0]; simp
    · rw [hp_eval]; dsimp only [t3, t4]; unfold s4T3 s4T4; rw [s4_mul_monomial s3 1 0 0 0 1, s4_mul_monomial s4 1 0 0 1 0]; simp [s3, s4S3, hs_zero]
  exact hcancel6

/-! ## Section 7: Linearized 4-Term Uniqueness & Converse (Integral Ochanine Theorem) -/

private def evalT1Zero {R : Type*} [CommRing R] (f : S4 R) : S3 R :=
  fun b c d => f 0 b c d

private theorem evalT1Zero_mul {R : Type*} [CommRing R] (f g : S4 R) :
    evalT1Zero (f * g) = evalT1Zero f * evalT1Zero g := by
  funext b c d
  change fps4Mul f g 0 b c d = fps3Mul (evalT1Zero f) (evalT1Zero g) b c d
  unfold fps4Mul fps3Mul evalT1Zero
  simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero]

private theorem s3_mul_deg_exact {R : Type*} [CommRing R] {D P Q P1 Q1 : S3 R} {n : Nat}
    (hD : ∀ i j k, i + j + k < n → D i j k = 0)
    (hP0 : P 0 0 0 = 0) (hQ0 : Q 0 0 0 = 0)
    (hP10 : P1 0 0 0 = 0) (hQ10 : Q1 0 0 0 = 0)
    (hP1 : ∀ i j k, i + j + k = 1 → P i j k = P1 i j k)
    (hQ1 : ∀ i j k, i + j + k = 1 → Q i j k = Q1 i j k)
    (a b c : Nat) (habc : a + b + c = n + 2) :
    (D * P * Q) a b c = (D * P1 * Q1) a b c := by
  have hPQ : ∀ i j k, i + j + k ≤ 2 → (P * Q) i j k = (P1 * Q1) i j k := by
    intro i j k hijk
    change fps3Mul P Q i j k = fps3Mul P1 Q1 i j k
    unfold fps3Mul
    refine finSumLt_congr fun i1 hi1 => finSumLt_congr fun j1 hj1 => finSumLt_congr fun k1 hk1 => ?_
    by_cases h0 : i1 + j1 + k1 = 0
    · have hi0 : i1 = 0 := by omega
      have hj0 : j1 = 0 := by omega
      have hk0 : k1 = 0 := by omega
      rw [hi0, hj0, hk0, hP0, hP10, zero_mul, zero_mul]
    · by_cases h2 : (i - i1) + (j - j1) + (k - k1) = 0
      · have hi0 : i - i1 = 0 := by omega
        have hj0 : j - j1 = 0 := by omega
        have hk0 : k - k1 = 0 := by omega
        rw [hi0, hj0, hk0, hQ0, hQ10, mul_zero, mul_zero]
      · have h1 : i1 + j1 + k1 = 1 := by omega
        have h1' : (i - i1) + (j - j1) + (k - k1) = 1 := by omega
        rw [hP1 i1 j1 k1 h1, hQ1 (i - i1) (j - j1) (k - k1) h1']
  rw [mul_assoc, mul_assoc]
  change fps3Mul D (P * Q) a b c = fps3Mul D (P1 * Q1) a b c
  unfold fps3Mul
  refine finSumLt_congr fun i hi => finSumLt_congr fun j hj => finSumLt_congr fun k hk => ?_
  by_cases hlt : i + j + k < n
  · rw [hD i j k hlt, zero_mul, zero_mul]
  · rw [hPQ (a - i) (b - j) (c - k) (by omega)]

private theorem s3_mul_monom {R : Type*} [CommRing R] (f : S3 R) (p q r a b c : Nat) :
    (f * (fun i j k => if i = p ∧ j = q ∧ k = r then (1 : R) else 0 : S3 R)) a b c =
    if p ≤ a ∧ q ≤ b ∧ r ≤ c then f (a - p) (b - q) (c - r) else 0 := by
  change fps3Mul f (fun i j k => if i = p ∧ j = q ∧ k = r then (1 : R) else 0) a b c = _
  unfold fps3Mul
  by_cases h : p ≤ a ∧ q ≤ b ∧ r ≤ c
  · simp only [h, and_self, ite_true]
    rw [finSumLt_single (k := a - p) (by omega)]
    · rw [finSumLt_single (k := b - q) (by omega)]
      · rw [finSumLt_single (k := c - r) (by omega)]
        · have ha : a - (a - p) = p := by omega
          have hb : b - (b - q) = q := by omega
          have hc : c - (c - r) = r := by omega
          simp only [ha, hb, hc, and_self, ite_true, mul_one]
        · intro k hk hne
          have : c - k ≠ r := by omega
          simp only [this, and_false, ite_false, mul_zero]
      · intro j hj hne
        refine finSumLt_eq_zero_of_all_zero fun k _ => ?_
        have : b - j ≠ q := by omega
        simp only [this, false_and, and_false, ite_false, mul_zero]
    · intro i hi hne
      refine finSumLt_eq_zero_of_all_zero fun j _ => finSumLt_eq_zero_of_all_zero fun k _ => ?_
      have : a - i ≠ p := by omega
      simp only [this, false_and, ite_false, mul_zero]
  · simp only [h, ite_false]
    refine finSumLt_eq_zero_of_all_zero fun i hi =>
      finSumLt_eq_zero_of_all_zero fun j hj =>
        finSumLt_eq_zero_of_all_zero fun k hk => ?_
    have : ¬ (a - i = p ∧ b - j = q ∧ c - k = r) := by omega
    simp only [this, ite_false, mul_zero]

private theorem cp3_linearized_eq {R : Type*} [CommRing R] {F G : FPS2 R}
    (hF : IsFormalGroupLaw F) (hG : IsFormalGroupLaw G)
    (hFv : VanishesOnCP3Bundles F) (hGv : VanishesOnCP3Bundles G)
    {n : Nat}
    (hagree : ∀ i j, i + j < n → F i j = G i j)
    (a b c : Nat) (habc : a + b + c = n + 2) :
    let H : FPS2 R := fun i j => F i j - G i j
    let h23 : S3 R := fun i j k => if k = 0 then (-1 : R) ^ i * H j i else 0
    let h24 : S3 R := fun i j k => if j = 0 then (-1 : R) ^ i * H k i else 0
    let h34 : S3 R := fun i j k => if i = 0 then (-1 : R) ^ j * H k j else 0
    let x : S3 R := fps3X
    let y : S3 R := fps3Y
    let z : S3 R := fps3Z
    (h23 * (z ^ 2 - x * z - y * z) +
     h24 * (x * y - y ^ 2 + y * z) +
     h34 * (x ^ 2 - x * y - x * z)) a b c = 0 := by
  let x : S3 R := fps3X
  let y : S3 R := fps3Y
  let z : S3 R := fps3Z
  let d23F : S3 R := evalT1Zero (fps4Diff23 F)
  let d24F : S3 R := evalT1Zero (fps4Diff24 F)
  let d34F : S3 R := evalT1Zero (fps4Diff34 F)
  let d23G : S3 R := evalT1Zero (fps4Diff23 G)
  let d24G : S3 R := evalT1Zero (fps4Diff24 G)
  let d34G : S3 R := evalT1Zero (fps4Diff34 G)
  have h12F : evalT1Zero (fps4Diff12 F) = x := by
    funext i j k; dsimp only [x, evalT1Zero, fps4Diff12, fps3X]
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      simp only [and_self, ite_true, pow_zero, one_mul, hF.unit_left, and_true]
    · have : ¬ (i = 1 ∧ j = 0 ∧ k = 0) := by omega
      rw [if_neg hjk, if_neg this]
  have h13F : evalT1Zero (fps4Diff13 F) = y := by
    funext i j k; dsimp only [y, evalT1Zero, fps4Diff13, fps3Y]
    by_cases hik : i = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hik
      simp only [and_self, ite_true, pow_zero, one_mul, hF.unit_left, true_and, and_true]
    · have : ¬ (i = 0 ∧ j = 1 ∧ k = 0) := by omega
      simp [hik, this]
  have h14F : evalT1Zero (fps4Diff14 F) = z := by
    funext i j k; dsimp only [z, evalT1Zero, fps4Diff14, fps3Z]
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij
      simp only [and_self, ite_true, pow_zero, one_mul, hF.unit_left, true_and]
    · have : ¬ (i = 0 ∧ j = 0 ∧ k = 1) := by omega
      simp [hij, this]
  have h12G : evalT1Zero (fps4Diff12 G) = x := by
    funext i j k; dsimp only [x, evalT1Zero, fps4Diff12, fps3X]
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      simp only [and_self, ite_true, pow_zero, one_mul, hG.unit_left, and_true]
    · have : ¬ (i = 1 ∧ j = 0 ∧ k = 0) := by omega
      rw [if_neg hjk, if_neg this]
  have h13G : evalT1Zero (fps4Diff13 G) = y := by
    funext i j k; dsimp only [y, evalT1Zero, fps4Diff13, fps3Y]
    by_cases hik : i = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hik
      simp only [and_self, ite_true, pow_zero, one_mul, hG.unit_left, true_and, and_true]
    · have : ¬ (i = 0 ∧ j = 1 ∧ k = 0) := by omega
      simp [hik, this]
  have h14G : evalT1Zero (fps4Diff14 G) = z := by
    funext i j k; dsimp only [z, evalT1Zero, fps4Diff14, fps3Z]
    by_cases hij : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hij
      simp only [and_self, ite_true, pow_zero, one_mul, hG.unit_left, true_and]
    · have : ¬ (i = 0 ∧ j = 0 ∧ k = 1) := by omega
      simp [hij, this]
  have hIF : d23F * d24F * d34F - y * z * d34F + x * z * d24F - x * y * d23F = 0 := by
    have h := congrArg evalT1Zero hFv
    change evalT1Zero ((fps4Diff23 F * fps4Diff24 F * fps4Diff34 F -
      fps4Diff13 F * fps4Diff14 F * fps4Diff34 F +
      fps4Diff12 F * fps4Diff14 F * fps4Diff24 F -
      fps4Diff12 F * fps4Diff13 F * fps4Diff23 F : S4 R)) = 0 at h
    have hevSub : ∀ (u v : S4 R), evalT1Zero (u - v) = evalT1Zero u - evalT1Zero v := fun _ _ => rfl
    have hevAdd : ∀ (u v : S4 R), evalT1Zero (u + v) = evalT1Zero u + evalT1Zero v := fun _ _ => rfl
    simp only [hevSub, hevAdd, evalT1Zero_mul, h12F, h13F, h14F] at h
    exact h
  have hIG : d23G * d24G * d34G - y * z * d34G + x * z * d24G - x * y * d23G = 0 := by
    have h := congrArg evalT1Zero hGv
    change evalT1Zero ((fps4Diff23 G * fps4Diff24 G * fps4Diff34 G -
      fps4Diff13 G * fps4Diff14 G * fps4Diff34 G +
      fps4Diff12 G * fps4Diff14 G * fps4Diff24 G -
      fps4Diff12 G * fps4Diff13 G * fps4Diff23 G : S4 R)) = 0 at h
    have hevSub : ∀ (u v : S4 R), evalT1Zero (u - v) = evalT1Zero u - evalT1Zero v := fun _ _ => rfl
    have hevAdd : ∀ (u v : S4 R), evalT1Zero (u + v) = evalT1Zero u + evalT1Zero v := fun _ _ => rfl
    simp only [hevSub, hevAdd, evalT1Zero_mul, h12G, h13G, h14G] at h
    exact h
  have hdiff0 : (d23F * d24F * d34F - d23G * d24G * d34G) -
      y * z * (d34F - d34G) + x * z * (d24F - d24G) - x * y * (d23F - d23G) = 0 := by
    grind
  have hd23_eq : d23F - d23G = fun i j k => if k = 0 then (-1 : R) ^ i * (F j i - G j i) else 0 := by
    funext i j k
    change (if 0 = 0 ∧ k = 0 then (-1 : R) ^ i * F j i else 0) -
      (if 0 = 0 ∧ k = 0 then (-1 : R) ^ i * G j i else 0) = _
    by_cases hk : k = 0 <;> simp [hk, mul_sub]
  have hd24_eq : d24F - d24G = fun i j k => if j = 0 then (-1 : R) ^ i * (F k i - G k i) else 0 := by
    funext i j k
    change (if 0 = 0 ∧ j = 0 then (-1 : R) ^ i * F k i else 0) -
      (if 0 = 0 ∧ j = 0 then (-1 : R) ^ i * G k i else 0) = _
    by_cases hj : j = 0 <;> simp [hj, mul_sub]
  have hd34_eq : d34F - d34G = fun i j k => if i = 0 then (-1 : R) ^ j * (F k j - G k j) else 0 := by
    funext i j k
    change (if 0 = 0 ∧ i = 0 then (-1 : R) ^ j * F k j else 0) -
      (if 0 = 0 ∧ i = 0 then (-1 : R) ^ j * G k j else 0) = _
    by_cases hi : i = 0 <;> simp [hi, mul_sub]
  have hD23 : ∀ i j k, i + j + k < n → (d23F - d23G) i j k = 0 := by
    intro i j k hlt; rw [hd23_eq]
    by_cases hk : k = 0
    · subst hk; simp only [ite_true, hagree j i (by omega), sub_self, mul_zero]
    · simp only [hk, ite_false]
  have hD24 : ∀ i j k, i + j + k < n → (d24F - d24G) i j k = 0 := by
    intro i j k hlt; rw [hd24_eq]
    by_cases hj : j = 0
    · subst hj; simp only [ite_true, hagree k i (by omega), sub_self, mul_zero]
    · simp only [hj, ite_false]
  have hD34 : ∀ i j k, i + j + k < n → (d34F - d34G) i j k = 0 := by
    intro i j k hlt; rw [hd34_eq]
    by_cases hi : i = 0
    · subst hi; simp only [ite_true, hagree k j (by omega), sub_self, mul_zero]
    · simp only [hi, ite_false]
  have hdeg0 : d23F 0 0 0 = 0 ∧ d24F 0 0 0 = 0 ∧ d34F 0 0 0 = 0 ∧
      d23G 0 0 0 = 0 ∧ d24G 0 0 0 = 0 ∧ d34G 0 0 0 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · change (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 then (-1 : R) ^ 0 * _ else 0) = 0
      simp only [and_self, ite_true, pow_zero, one_mul, hF.unit_left, hG.unit_left,
        show (0 : Nat) ≠ 1 by omega, ite_false]
  have hdeg1_23 : ∀ i j k, i + j + k = 1 → d23G i j k = (y - x) i j k := by
    intro i j k h1
    change (if 0 = 0 ∧ k = 0 then (-1 : R) ^ i * G j i else 0) = y i j k - x i j k
    have : (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [y, x, fps3Y, fps3X, hG.unit_left, hG.unit_right]
  have hdeg1_24F : ∀ i j k, i + j + k = 1 → d24F i j k = (z - x) i j k := by
    intro i j k h1
    change (if 0 = 0 ∧ j = 0 then (-1 : R) ^ i * F k i else 0) = z i j k - x i j k
    have : (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [z, x, fps3Z, fps3X, hF.unit_left, hF.unit_right]
  have hdeg1_24G : ∀ i j k, i + j + k = 1 → d24G i j k = (z - x) i j k := by
    intro i j k h1
    change (if 0 = 0 ∧ j = 0 then (-1 : R) ^ i * G k i else 0) = z i j k - x i j k
    have : (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [z, x, fps3Z, fps3X, hG.unit_left, hG.unit_right]
  have hdeg1_34F : ∀ i j k, i + j + k = 1 → d34F i j k = (z - y) i j k := by
    intro i j k h1
    change (if 0 = 0 ∧ i = 0 then (-1 : R) ^ j * F k j else 0) = z i j k - y i j k
    have : (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [z, y, fps3Z, fps3Y, hF.unit_left, hF.unit_right]
  have hsub0 : (y - x) 0 0 0 = 0 ∧ (z - x) 0 0 0 = 0 ∧ (z - y) 0 0 0 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · change y 0 0 0 - x 0 0 0 = 0; simp [x, y, fps3X, fps3Y]
    · change z 0 0 0 - x 0 0 0 = 0; simp [x, z, fps3X, fps3Z]
    · change z 0 0 0 - y 0 0 0 = 0; simp [y, z, fps3Y, fps3Z]
  have ht1 := s3_mul_deg_exact hD23 hdeg0.2.1 hdeg0.2.2.1 hsub0.2.1 hsub0.2.2 hdeg1_24F hdeg1_34F a b c habc
  have ht2 := s3_mul_deg_exact hD24 hdeg0.2.2.2.1 hdeg0.2.2.1 hsub0.1 hsub0.2.2 hdeg1_23 hdeg1_34F a b c habc
  have ht3 := s3_mul_deg_exact hD34 hdeg0.2.2.2.1 hdeg0.2.2.2.2.1 hsub0.1 hsub0.2.1 hdeg1_23 hdeg1_24G a b c habc
  have hsplit :
      d23F * d24F * d34F - d23G * d24G * d34G =
      (d23F - d23G) * d24F * d34F + (d24F - d24G) * d23G * d34F + (d34F - d34G) * d23G * d24G := by
    grind
  have hval := congrFun (congrFun (congrFun hdiff0 a) b) c
  rw [hsplit] at hval
  change ((d23F - d23G) * d24F * d34F) a b c + ((d24F - d24G) * d23G * d34F) a b c +
    ((d34F - d34G) * d23G * d24G) a b c - (y * z * (d34F - d34G)) a b c +
    (x * z * (d24F - d24G)) a b c - (x * y * (d23F - d23G)) a b c = 0 at hval
  rw [ht1, ht2, ht3] at hval
  have hcomb :
      ((d23F - d23G) * (z ^ 2 - x * z - y * z) +
       (d24F - d24G) * (x * y - y ^ 2 + y * z) +
       (d34F - d34G) * (x ^ 2 - x * y - x * z)) =
      (d23F - d23G) * (z - x) * (z - y) + (d24F - d24G) * (y - x) * (z - y) +
      (d34F - d34G) * (y - x) * (z - x) - y * z * (d34F - d34G) +
      x * z * (d24F - d24G) - x * y * (d23F - d23G) := by
    grind
  dsimp only
  rw [← hd23_eq, ← hd24_eq, ← hd34_eq, hcomb]
  exact hval

private theorem cp3_linearized_eval {R : Type*} [CommRing R] (H : FPS2 R) (a b c : Nat) :
    let h23 : S3 R := fun i j k => if k = 0 then (-1 : R) ^ i * H j i else 0
    let h24 : S3 R := fun i j k => if j = 0 then (-1 : R) ^ i * H k i else 0
    let h34 : S3 R := fun i j k => if i = 0 then (-1 : R) ^ j * H k j else 0
    let x : S3 R := fps3X
    let y : S3 R := fps3Y
    let z : S3 R := fps3Z
    (h23 * (z ^ 2 - x * z - y * z) +
     h24 * (x * y - y ^ 2 + y * z) +
     h34 * (x ^ 2 - x * y - x * z)) a b c =
    ((if c = 2 then (-1 : R) ^ a * H b a else 0) -
     (if 1 ≤ a ∧ c = 1 then (-1 : R) ^ (a - 1) * H b (a - 1) else 0) -
     (if 1 ≤ b ∧ c = 1 then (-1 : R) ^ a * H (b - 1) a else 0)) +
    ((if 1 ≤ a ∧ b = 1 then (-1 : R) ^ (a - 1) * H c (a - 1) else 0) -
     (if b = 2 then (-1 : R) ^ a * H c a else 0) +
     (if b = 1 ∧ 1 ≤ c then (-1 : R) ^ a * H (c - 1) a else 0)) +
    ((if a = 2 then (-1 : R) ^ b * H c b else 0) -
     (if a = 1 ∧ 1 ≤ b then (-1 : R) ^ (b - 1) * H c (b - 1) else 0) -
     (if a = 1 ∧ 1 ≤ c then (-1 : R) ^ b * H (c - 1) b else 0)) := by
  let x : S3 R := fps3X
  let y : S3 R := fps3Y
  let z : S3 R := fps3Z
  have hx2 : x ^ 2 = fun i j k => if i = 2 ∧ j = 0 ∧ k = 0 then (1 : R) else 0 := by
    funext i j k
    rw [sq]; change (x * (fun i j k => if i = 1 ∧ j = 0 ∧ k = 0 then (1 : R) else 0) : S3 R) i j k = _
    rw [s3_mul_monom x 1 0 0 i j k]
    by_cases h : i = 2 ∧ j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [x, fps3X]
    · simp only [h, ite_false]
      split_ifs with hle
      · have : ¬ (i - 1 = 1 ∧ j - 0 = 0 ∧ k - 0 = 0) := by omega
        simp only [x, fps3X, this, ite_false]
      · rfl
  have hy2 : y ^ 2 = fun i j k => if i = 0 ∧ j = 2 ∧ k = 0 then (1 : R) else 0 := by
    funext i j k
    rw [sq]; change (y * (fun i j k => if i = 0 ∧ j = 1 ∧ k = 0 then (1 : R) else 0) : S3 R) i j k = _
    rw [s3_mul_monom y 0 1 0 i j k]
    by_cases h : i = 0 ∧ j = 2 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [y, fps3Y]
    · simp only [h, ite_false]
      split_ifs with hle
      · have : ¬ (i - 0 = 0 ∧ j - 1 = 1 ∧ k - 0 = 0) := by omega
        simp only [y, fps3Y, this, ite_false]
      · rfl
  have hz2 : z ^ 2 = fun i j k => if i = 0 ∧ j = 0 ∧ k = 2 then (1 : R) else 0 := by
    funext i j k
    rw [sq]; change (z * (fun i j k => if i = 0 ∧ j = 0 ∧ k = 1 then (1 : R) else 0) : S3 R) i j k = _
    rw [s3_mul_monom z 0 0 1 i j k]
    by_cases h : i = 0 ∧ j = 0 ∧ k = 2
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [z, fps3Z]
    · simp only [h, ite_false]
      split_ifs with hle
      · have : ¬ (i - 0 = 0 ∧ j - 0 = 0 ∧ k - 1 = 1) := by omega
        simp only [z, fps3Z, this, ite_false]
      · rfl
  have hxy : x * y = fun i j k => if i = 1 ∧ j = 1 ∧ k = 0 then (1 : R) else 0 := by
    funext i j k
    change (x * (fun i j k => if i = 0 ∧ j = 1 ∧ k = 0 then (1 : R) else 0) : S3 R) i j k = _
    rw [s3_mul_monom x 0 1 0 i j k]
    by_cases h : i = 1 ∧ j = 1 ∧ k = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [x, fps3X]
    · simp only [h, ite_false]
      split_ifs with hle
      · have : ¬ (i - 0 = 1 ∧ j - 1 = 0 ∧ k - 0 = 0) := by omega
        simp only [x, fps3X, this, ite_false]
      · rfl
  have hxz : x * z = fun i j k => if i = 1 ∧ j = 0 ∧ k = 1 then (1 : R) else 0 := by
    funext i j k
    change (x * (fun i j k => if i = 0 ∧ j = 0 ∧ k = 1 then (1 : R) else 0) : S3 R) i j k = _
    rw [s3_mul_monom x 0 0 1 i j k]
    by_cases h : i = 1 ∧ j = 0 ∧ k = 1
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [x, fps3X]
    · simp only [h, ite_false]
      split_ifs with hle
      · have : ¬ (i - 0 = 1 ∧ j - 0 = 0 ∧ k - 1 = 0) := by omega
        simp only [x, fps3X, this, ite_false]
      · rfl
  have hyz : y * z = fun i j k => if i = 0 ∧ j = 1 ∧ k = 1 then (1 : R) else 0 := by
    funext i j k
    change (y * (fun i j k => if i = 0 ∧ j = 0 ∧ k = 1 then (1 : R) else 0) : S3 R) i j k = _
    rw [s3_mul_monom y 0 0 1 i j k]
    by_cases h : i = 0 ∧ j = 1 ∧ k = 1
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp [y, fps3Y]
    · simp only [h, ite_false]
      split_ifs with hle
      · have : ¬ (i - 0 = 0 ∧ j - 0 = 1 ∧ k - 1 = 0) := by omega
        simp only [y, fps3Y, this, ite_false]
      · rfl
  let h23 : S3 R := fun i j k => if k = 0 then (-1 : R) ^ i * H j i else 0
  let h24 : S3 R := fun i j k => if j = 0 then (-1 : R) ^ i * H k i else 0
  let h34 : S3 R := fun i j k => if i = 0 then (-1 : R) ^ j * H k j else 0
  change (h23 * (z ^ 2 - x * z - y * z) +
    h24 * (x * y - y ^ 2 + y * z) +
    h34 * (x ^ 2 - x * y - x * z) : S3 R) a b c = _
  simp only [mul_sub, mul_add]
  change (((h23 * z ^ 2 : S3 R) a b c - (h23 * (x * z) : S3 R) a b c - (h23 * (y * z) : S3 R) a b c) +
          ((h24 * (x * y) : S3 R) a b c - (h24 * y ^ 2 : S3 R) a b c + (h24 * (y * z) : S3 R) a b c)) +
          ((h34 * x ^ 2 : S3 R) a b c - (h34 * (x * y) : S3 R) a b c - (h34 * (x * z) : S3 R) a b c) = _
  rw [hx2, hy2, hz2, hxy, hxz, hyz]
  simp only [s3_mul_monom]
  dsimp only [h23, h24, h34]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · by_cases hc : c = 2
          · subst hc; simp
          · by_cases hc2 : 2 ≤ c
            · have : c - 2 ≠ 0 := by omega
              simp [hc, hc2, this]
            · simp [hc, hc2]
        · by_cases h : 1 ≤ a ∧ c = 1
          · obtain ⟨ha, rfl⟩ := h; simp [ha]
          · rw [if_neg h]
            by_cases hle : 1 ≤ a ∧ 1 ≤ c
            · have : c - 1 ≠ 0 := by omega
              simp [hle, this]
            · simp [hle]
      · by_cases h : 1 ≤ b ∧ c = 1
        · obtain ⟨hb, rfl⟩ := h; simp [hb]
        · rw [if_neg h]
          by_cases hle : 1 ≤ b ∧ 1 ≤ c
          · have : c - 1 ≠ 0 := by omega
            simp [hle, this]
          · simp [hle]
    · congr 1
      · congr 1
        · by_cases h : 1 ≤ a ∧ b = 1
          · obtain ⟨ha, rfl⟩ := h; simp [ha]
          · rw [if_neg h]
            by_cases hle : 1 ≤ a ∧ 1 ≤ b
            · have : b - 1 ≠ 0 := by omega
              simp [hle, this]
            · simp [hle]
        · by_cases hb : b = 2
          · subst hb; simp
          · by_cases hb2 : 2 ≤ b
            · have : b - 2 ≠ 0 := by omega
              simp [hb, hb2, this]
            · simp [hb, hb2]
      · by_cases h : b = 1 ∧ 1 ≤ c
        · obtain ⟨rfl, hc⟩ := h; simp [hc]
        · rw [if_neg h]
          by_cases hle : 1 ≤ b ∧ 1 ≤ c
          · have : b - 1 ≠ 0 := by omega
            simp [hle, this]
          · simp [hle]
  · congr 1
    · congr 1
      · by_cases ha : a = 2
        · subst ha; simp
        · by_cases ha2 : 2 ≤ a
          · have : a - 2 ≠ 0 := by omega
            simp [ha, ha2, this]
          · simp [ha, ha2]
      · by_cases h : a = 1 ∧ 1 ≤ b
        · obtain ⟨rfl, hb⟩ := h; simp [hb]
        · rw [if_neg h]
          by_cases hle : 1 ≤ a ∧ 1 ≤ b
          · have : a - 1 ≠ 0 := by omega
            simp [hle, this]
          · simp [hle]
    · by_cases h : a = 1 ∧ 1 ≤ c
      · obtain ⟨rfl, hc⟩ := h; simp [hc]
      · rw [if_neg h]
        by_cases hle : 1 ≤ a ∧ 1 ≤ c
        · have : a - 1 ≠ 0 := by omega
          simp [hle, this]
        · simp [hle]

private theorem cp3_unique_degree {R : Type*} [CommRing R] {F G : FPS2 R}
    (hF : IsFormalGroupLaw F) (hG : IsFormalGroupLaw G)
    (hFv : VanishesOnCP3Bundles F) (hGv : VanishesOnCP3Bundles G)
    (h12 : F 1 2 = G 1 2) (h23 : F 2 3 = G 2 3)
    (h2inj : ∀ x : R, 2 * x = 0 → x = 0)
    (n : Nat) : ∀ i j, i + j = n → F i j = G i j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij
    by_cases hi0 : i = 0
    · subst hi0; rw [hF.unit_right, hG.unit_right]
    · by_cases hj0 : j = 0
      · subst hj0; rw [hF.unit_left, hG.unit_left]
      · have hn2 : 2 ≤ n := by omega
        have hagree : ∀ p q, p + q < n → F p q = G p q := fun p q hpq => ih (p + q) hpq p q rfl
        let H : FPS2 R := fun p q => F p q - G p q
        have hHsym : ∀ p q, H p q = H q p := fun p q => by simp [H, hF.comm, hG.comm]
        have hH0 : ∀ a b c, a + b + c = n + 2 →
            ((if c = 2 then (-1 : R) ^ a * H b a else 0) -
             (if 1 ≤ a ∧ c = 1 then (-1 : R) ^ (a - 1) * H b (a - 1) else 0) -
             (if 1 ≤ b ∧ c = 1 then (-1 : R) ^ a * H (b - 1) a else 0)) +
            ((if 1 ≤ a ∧ b = 1 then (-1 : R) ^ (a - 1) * H c (a - 1) else 0) -
             (if b = 2 then (-1 : R) ^ a * H c a else 0) +
             (if b = 1 ∧ 1 ≤ c then (-1 : R) ^ a * H (c - 1) a else 0)) +
            ((if a = 2 then (-1 : R) ^ b * H c b else 0) -
             (if a = 1 ∧ 1 ≤ b then (-1 : R) ^ (b - 1) * H c (b - 1) else 0) -
             (if a = 1 ∧ 1 ≤ c then (-1 : R) ^ b * H (c - 1) b else 0)) = 0 := by
          intro a b c habc
          have h := cp3_linearized_eq hF hG hFv hGv hagree a b c habc
          dsimp only at h
          rw [cp3_linearized_eval H a b c] at h
          exact h
        have hHall : ∀ k, 1 ≤ k → k < n → H k (n - k) = 0 := by
          by_cases hn_eq2 : n = 2
          · subst hn_eq2
            intro k hk1 hk2
            have hk : k = 1 := by omega
            subst hk
            have h := hH0 1 1 2 (by omega)
            simp only [ite_true, ite_false, show ¬ (2 : Nat) = 1 by omega,
              show ¬ (1 : Nat) = 2 by omega, and_false, sub_zero,
              show (1 : Nat) ≤ 1 by omega, show (1 : Nat) ≤ 2 by omega,
              and_self, Nat.sub_self, pow_zero, pow_one, one_mul] at h
            have hH20 : H 2 0 = 0 := by simp [H, hF.unit_left, hG.unit_left]
            rw [show (2 : Nat) - 1 = 1 from rfl, hH20] at h
            grind
          · by_cases hn_eq3 : n = 3
            · subst hn_eq3
              intro k hk1 hk2
              have : k = 1 ∨ k = 2 := by omega
              rcases this with rfl | rfl
              · simp [H, h12]
              · rw [hHsym]; simp [H, h12]
            · have hn4 : 4 ≤ n := by omega
              have h1_from_2 : H 2 (n - 2) = 0 → H 1 (n - 1) = 0 := by
                intro h2
                have h := hH0 1 2 (n - 1) (by omega)
                have hc2 : n - 1 ≠ 2 := by omega
                have hc1 : n - 1 ≠ 1 := by omega
                have hc1le : 1 ≤ n - 1 := by omega
                simp only [hc2, hc1, hc1le, show ¬ (1 : Nat) = 2 by omega,
                  show ¬ (2 : Nat) = 1 by omega, ite_true, ite_false, and_false, false_and,
                  and_self, show (1 : Nat) ≤ 2 by omega, sub_zero, zero_sub, zero_add, add_zero,
                  pow_one] at h
                have hsub1 : (2 : Nat) - 1 = 1 := rfl
                have hsub2 : n - 1 - 1 = n - 2 := by omega
                rw [hsub1, hsub2, hHsym (n - 1) 1, hHsym (n - 2) 2, h2] at h
                have h2mul : 2 * H 1 (n - 1) = 0 := by grind
                exact h2inj _ h2mul
              by_cases hn_eq4 : n = 4
              · subst hn_eq4
                have h22 : H 2 2 = 0 := by
                  have h := hH0 2 2 2 (by omega)
                  simp only [ite_true, ite_false, show ¬ (2 : Nat) = 1 by omega, and_false,
                    false_and, sub_zero, add_zero] at h
                  have hsq : (-1 : R) ^ 2 = 1 := by grind
                  rw [hsq] at h
                  grind
                have h13 : H 1 3 = 0 := h1_from_2 h22
                intro k hk1 hk2
                have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases this with rfl | rfl | rfl
                · exact h13
                · exact h22
                · rw [hHsym]; exact h13
              · by_cases hn_eq5 : n = 5
                · subst hn_eq5
                  have h23' : H 2 3 = 0 := by simp [H, h23]
                  have h14 : H 1 4 = 0 := h1_from_2 h23'
                  intro k hk1 hk2
                  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                  rcases this with rfl | rfl | rfl | rfl
                  · exact h14
                  · exact h23'
                  · rw [hHsym]; exact h23'
                  · rw [hHsym]; exact h14
                · have hn6 : 6 ≤ n := by omega
                  have hmid : ∀ k, 3 ≤ k → k ≤ n - 3 → H k (n - k) = 0 := by
                    intro k hk1 hk2
                    have h := hH0 (n - k) 2 k (by omega)
                    have ha2 : n - k ≠ 2 := by omega
                    have ha1 : n - k ≠ 1 := by omega
                    have hc2 : k ≠ 2 := by omega
                    have hc1 : k ≠ 1 := by omega
                    simp only [ha2, ha1, hc2, hc1, show ¬ (2 : Nat) = 1 by omega, ite_true,
                      ite_false, and_false, false_and, sub_zero, zero_sub, zero_add, add_zero] at h
                    have hmul : (-1 : R) ^ (n - k) * ((-1 : R) ^ (n - k) * H k (n - k)) = 0 := by
                      grind
                    have hsq : (-1 : R) ^ (n - k) * (-1 : R) ^ (n - k) = 1 := by
                      rw [← pow_add, show (n - k) + (n - k) = 2 * (n - k) by omega, pow_mul]
                      have : (-1 : R) ^ 2 = 1 := by grind
                      rw [this, one_pow]
                    rw [← mul_assoc, hsq, one_mul] at hmul
                    exact hmul
                  have h2 : H 2 (n - 2) = 0 := by
                    have h := hH0 3 1 (n - 2) (by omega)
                    have hc2 : n - 2 ≠ 2 := by omega
                    have hc1 : n - 2 ≠ 1 := by omega
                    have hc1le : 1 ≤ n - 2 := by omega
                    simp only [hc2, hc1, hc1le, show ¬ (3 : Nat) = 2 by omega,
                      show ¬ (3 : Nat) = 1 by omega, show ¬ (1 : Nat) = 2 by omega,
                      show (1 : Nat) ≤ 3 by omega, ite_true, ite_false, and_false, false_and,
                      and_self, sub_zero, zero_add, add_zero] at h
                    have h32 : (3 : Nat) - 1 = 2 := rfl
                    have hsub : n - 2 - 1 = n - 3 := by omega
                    rw [h32, hsub, hHsym (n - 2) 2, hHsym (n - 3) 3, hmid 3 (by omega) (by omega)] at h
                    have hp2 : (-1 : R) ^ 2 = 1 := by grind
                    rw [hp2] at h
                    grind
                  have h1 : H 1 (n - 1) = 0 := h1_from_2 h2
                  intro k hk1 hk2
                  by_cases hk_1 : k = 1
                  · subst hk_1; exact h1
                  · by_cases hk_2 : k = 2
                    · subst hk_2; exact h2
                    · by_cases hk_n1 : k = n - 1
                      · subst hk_n1
                        have : n - (n - 1) = 1 := by omega
                        rw [this, hHsym]; exact h1
                      · by_cases hk_n2 : k = n - 2
                        · subst hk_n2
                          have : n - (n - 2) = 2 := by omega
                          rw [this, hHsym]; exact h2
                        · exact hmid k (by omega) (by omega)
        have h0 := hHall i (by omega) (by omega)
        have hj' : n - i = j := by omega
        rw [hj'] at h0
        simp only [H] at h0
        grind

/-! ## Section 8: Sharpness at Prime 2 (`Int`) and Characteristic 3 (`Z3`) -/

private def addFGL (R : Type*) [CommRing R] : FPS2 R :=
  fun a b => if (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) then 1 else 0

private theorem addFGL_isFGL (R : Type*) [CommRing R] : IsFormalGroupLaw (addFGL R) where
  unit_left a := by simp [addFGL]
  unit_right b := by simp [addFGL]
  comm a b := by
    simp only [addFGL]
    by_cases h : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)
    · have h' : (b = 1 ∧ a = 0) ∨ (b = 0 ∧ a = 1) := by omega
      simp [h, h']
    · have h' : ¬ ((b = 1 ∧ a = 0) ∨ (b = 0 ∧ a = 1)) := by omega
      simp [h, h']
  assoc := by
    funext a b c
    have hcomp : ∀ (G H : S3 R), G 0 0 0 = 0 → H 0 0 0 = 0 →
        (fps3Comp (addFGL R) G H : S3 R) = G + H := by
      intro G H hG hH
      funext i j k
      unfold fps3Comp
      have hterm : ∀ m n, addFGL R m n * fps3Mul (fps3Pow G m) (fps3Pow H n) i j k =
          (if m = 1 ∧ n = 0 then G i j k else 0) + (if m = 0 ∧ n = 1 then H i j k else 0) := by
        intro m n
        by_cases h1 : m = 1 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := h1
          have h01 : ¬ ((1 : Nat) = 0 ∧ (0 : Nat) = 1) := by omega
          simp only [addFGL, and_self, true_or, ite_true, h01, ite_false, add_zero, one_mul]
          change (G ^ 1 * 1 : S3 R) i j k = G i j k
          rw [pow_one, mul_one]
        · by_cases h2 : m = 0 ∧ n = 1
          · obtain ⟨rfl, rfl⟩ := h2
            simp only [addFGL, and_self, or_true, h1, ite_true, ite_false, zero_add, one_mul]
            change (1 * H ^ 1 : S3 R) i j k = H i j k
            rw [pow_one, one_mul]
          · simp only [addFGL, h1, h2, or_self, ite_false, zero_mul, add_zero]
      have hL :
          finSumLt (i + j + k + 1) (fun m => finSumLt (i + j + k + 1 - m) (fun n =>
            addFGL R m n * fps3Mul (fps3Pow G m) (fps3Pow H n) i j k)) =
          finSumLt (i + j + k + 1) (fun m => finSumLt (i + j + k + 1 - m) (fun n =>
            if m = 1 ∧ n = 0 then G i j k else 0)) +
          finSumLt (i + j + k + 1) (fun m => finSumLt (i + j + k + 1 - m) (fun n =>
            if m = 0 ∧ n = 1 then H i j k else 0)) := by
        rw [← finSumLt_add]
        refine finSumLt_congr fun m _ => ?_
        rw [← finSumLt_add]
        exact finSumLt_congr fun n _ => hterm m n
      rw [hL]
      by_cases h0 : i + j + k = 0
      · have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        have hk : k = 0 := by omega
        subst hi hj hk
        change _ = G 0 0 0 + H 0 0 0
        simp only [finSumLt_succ, finSumLt_zero, zero_add, Nat.sub_zero, hG, hH, add_zero]
        have h01 : (0 : Nat) ≠ 1 := by omega
        simp only [h01, false_and, and_false, ite_false, add_zero]
      · have hGpart : finSumLt (i + j + k + 1) (fun m => finSumLt (i + j + k + 1 - m) (fun n =>
            if m = 1 ∧ n = 0 then G i j k else 0)) = G i j k := by
          rw [finSumLt_single (k := 1) (by omega)]
          · rw [finSumLt_single (k := 0) (by omega)]
            · simp only [and_self, ite_true]
            · intro n _ hne; simp only [hne, and_false, ite_false]
          · intro m _ hne
            exact finSumLt_eq_zero_of_all_zero fun n _ => by simp only [hne, false_and, ite_false]
        have hHpart : finSumLt (i + j + k + 1) (fun m => finSumLt (i + j + k + 1 - m) (fun n =>
            if m = 0 ∧ n = 1 then H i j k else 0)) = H i j k := by
          rw [finSumLt_single (k := 0) (by omega)]
          · rw [finSumLt_single (k := 1) (by omega)]
            · simp only [and_self, ite_true]
            · intro n _ hne; simp only [hne, and_false, ite_false]
          · intro m _ hne
            exact finSumLt_eq_zero_of_all_zero fun n _ => by simp only [hne, false_and, ite_false]
        rw [hGpart, hHpart]; rfl
    have hxy0 : (fps3OfXY (addFGL R) : S3 R) 0 0 0 = 0 := by simp [fps3OfXY, addFGL]
    have hyz0 : (fps3OfYZ (addFGL R) : S3 R) 0 0 0 = 0 := by simp [fps3OfYZ, addFGL]
    have hx0 : (fps3X : S3 R) 0 0 0 = 0 := by simp [fps3X]
    have hz0 : (fps3Z : S3 R) 0 0 0 = 0 := by simp [fps3Z]
    have hL := congrFun (congrFun (congrFun (hcomp (fps3OfXY (addFGL R)) fps3Z hxy0 hz0) a) b) c
    have hR := congrFun (congrFun (congrFun (hcomp fps3X (fps3OfYZ (addFGL R)) hx0 hyz0) a) b) c
    rw [hL, hR]
    change (fps3OfXY (addFGL R) a b c + fps3Z a b c) = (fps3X a b c + fps3OfYZ (addFGL R) a b c)
    unfold fps3OfXY fps3OfYZ fps3X fps3Z addFGL
    by_cases h1 : a = 1 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 1 ∧ c = 0
      · obtain ⟨rfl, rfl, rfl⟩ := h2; simp
      · by_cases h3 : a = 0 ∧ b = 0 ∧ c = 1
        · obtain ⟨rfl, rfl, rfl⟩ := h3; simp
        · have hc1 : ¬ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) ∨ c ≠ 0 := by omega
          have ha1 : ¬ ((b = 1 ∧ c = 0) ∨ (b = 0 ∧ c = 1)) ∨ a ≠ 0 := by omega
          have hL1 : (if c = 0 then if (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) then (1 : R) else 0 else 0) = 0 := by
            rcases hc1 with h | h <;> simp [h]
          have hR1 : (if a = 0 then if (b = 1 ∧ c = 0) ∨ (b = 0 ∧ c = 1) then (1 : R) else 0 else 0) = 0 := by
            rcases ha1 with h | h <;> simp [h]
          simp [h1, h3, hL1, hR1]

private theorem addFGL_vanishes_cp3 (R : Type*) [CommRing R] : VanishesOnCP3Bundles (addFGL R) := by
  let t1 : S4 R := s4T1
  let t2 : S4 R := s4T2
  let t3 : S4 R := s4T3
  let t4 : S4 R := s4T4
  have h12 : (fps4Diff12 (addFGL R) : S4 R) = t2 - t1 := by
    funext a b c d
    change (if c = 0 ∧ d = 0 then (-1 : R) ^ a * addFGL R b a else 0) = t2 a b c d - t1 a b c d
    unfold addFGL; simp only [t1, t2, s4T1, s4T2]
    by_cases h1 : a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp
      · by_cases hcd : c = 0 ∧ d = 0
        · have : ¬ ((b = 1 ∧ a = 0) ∨ (b = 0 ∧ a = 1)) := by omega
          have h1' : ¬ (a = 1 ∧ b = 0) := by omega
          have h2' : ¬ (a = 0 ∧ b = 1) := by omega
          simp only [hcd, this, h1', h2', ite_true, ite_false, and_true, mul_zero, sub_zero]
        · rw [if_neg hcd, if_neg h1, if_neg h2, sub_zero]
  have h13 : (fps4Diff13 (addFGL R) : S4 R) = t3 - t1 := by
    funext a b c d
    change (if b = 0 ∧ d = 0 then (-1 : R) ^ a * addFGL R c a else 0) = t3 a b c d - t1 a b c d
    unfold addFGL; simp only [t1, t3, s4T1, s4T3]
    by_cases h1 : a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp
      · by_cases hbd : b = 0 ∧ d = 0
        · have : ¬ ((c = 1 ∧ a = 0) ∨ (c = 0 ∧ a = 1)) := by omega
          have h1' : ¬ (a = 1 ∧ c = 0) := by omega
          have h2' : ¬ (a = 0 ∧ c = 1) := by omega
          simp only [hbd, this, h1', h2', ite_true, ite_false, and_true, true_and, mul_zero, sub_zero]
        · rw [if_neg hbd, if_neg h1, if_neg h2, sub_zero]
  have h14 : (fps4Diff14 (addFGL R) : S4 R) = t4 - t1 := by
    funext a b c d
    change (if b = 0 ∧ c = 0 then (-1 : R) ^ a * addFGL R d a else 0) = t4 a b c d - t1 a b c d
    unfold addFGL; simp only [t1, t4, s4T1, s4T4]
    by_cases h1 : a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp
      · by_cases hbc : b = 0 ∧ c = 0
        · have : ¬ ((d = 1 ∧ a = 0) ∨ (d = 0 ∧ a = 1)) := by omega
          have h1' : ¬ (a = 1 ∧ d = 0) := by omega
          have h2' : ¬ (a = 0 ∧ d = 1) := by omega
          simp only [hbc, this, h1', h2', ite_true, ite_false, and_true, true_and, mul_zero, sub_zero]
        · rw [if_neg hbc, if_neg h1, if_neg h2, sub_zero]
  have h23 : (fps4Diff23 (addFGL R) : S4 R) = t3 - t2 := by
    funext a b c d
    change (if a = 0 ∧ d = 0 then (-1 : R) ^ b * addFGL R c b else 0) = t3 a b c d - t2 a b c d
    unfold addFGL; simp only [t2, t3, s4T2, s4T3]
    by_cases h1 : a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp
      · by_cases had : a = 0 ∧ d = 0
        · have : ¬ ((c = 1 ∧ b = 0) ∨ (c = 0 ∧ b = 1)) := by omega
          have h1' : ¬ (b = 1 ∧ c = 0) := by omega
          have h2' : ¬ (b = 0 ∧ c = 1) := by omega
          simp only [had, this, h1', h2', ite_true, ite_false, and_true, true_and, mul_zero, sub_zero]
        · rw [if_neg had, if_neg h1, if_neg h2, sub_zero]
  have h24 : (fps4Diff24 (addFGL R) : S4 R) = t4 - t2 := by
    funext a b c d
    change (if a = 0 ∧ c = 0 then (-1 : R) ^ b * addFGL R d b else 0) = t4 a b c d - t2 a b c d
    unfold addFGL; simp only [t2, t4, s4T2, s4T4]
    by_cases h1 : a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp
      · by_cases hac : a = 0 ∧ c = 0
        · have : ¬ ((d = 1 ∧ b = 0) ∨ (d = 0 ∧ b = 1)) := by omega
          have h1' : ¬ (b = 1 ∧ d = 0) := by omega
          have h2' : ¬ (b = 0 ∧ d = 1) := by omega
          simp only [hac, this, h1', h2', ite_true, ite_false, and_true, true_and, mul_zero, sub_zero]
        · rw [if_neg hac, if_neg h1, if_neg h2, sub_zero]
  have h34 : (fps4Diff34 (addFGL R) : S4 R) = t4 - t3 := by
    funext a b c d
    change (if a = 0 ∧ b = 0 then (-1 : R) ^ c * addFGL R d c else 0) = t4 a b c d - t3 a b c d
    unfold addFGL; simp only [t3, t4, s4T3, s4T4]
    by_cases h1 : a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; simp
    · by_cases h2 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2; simp
      · by_cases hab : a = 0 ∧ b = 0
        · have : ¬ ((d = 1 ∧ c = 0) ∨ (d = 0 ∧ c = 1)) := by omega
          have h1' : ¬ (c = 1 ∧ d = 0) := by omega
          have h2' : ¬ (c = 0 ∧ d = 1) := by omega
          simp only [hab, this, h1', h2', ite_true, ite_false, and_true, true_and, mul_zero, sub_zero]
        · rw [if_neg hab, if_neg h1, if_neg h2, sub_zero]
  change (fps4Diff23 (addFGL R) * fps4Diff24 (addFGL R) * fps4Diff34 (addFGL R) -
    fps4Diff13 (addFGL R) * fps4Diff14 (addFGL R) * fps4Diff34 (addFGL R) +
    fps4Diff12 (addFGL R) * fps4Diff14 (addFGL R) * fps4Diff24 (addFGL R) -
    fps4Diff12 (addFGL R) * fps4Diff13 (addFGL R) * fps4Diff23 (addFGL R) : S4 R) = 0
  rw [h12, h13, h14, h23, h24, h34]
  grind

private theorem no_int_euler_0_1 :
    ¬ ∃ F : FPS2 Int, IsFormalGroupLaw F ∧ VanishesOnCP3Bundles F ∧ F 1 2 = 0 ∧ F 2 3 = 1 := by
  rintro ⟨F, hF, hFv, h12, h23⟩
  let G := addFGL Int
  have hG := addFGL_isFGL Int
  have hGv := addFGL_vanishes_cp3 Int
  have hdeg_le4 : ∀ i j, i + j < 5 → F i j = G i j := by
    have hstep : ∀ n, n < 5 → ∀ i j, i + j = n → F i j = G i j := by
      intro n hn
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i j hij
        by_cases hi0 : i = 0
        · subst hi0; dsimp only [G]; rw [hF.unit_right, hG.unit_right]
        · by_cases hj0 : j = 0
          · subst hj0; dsimp only [G]; rw [hF.unit_left, hG.unit_left]
          · have hn2 : 2 ≤ n := by omega
            have hagree : ∀ p q, p + q < n → F p q = G p q :=
              fun p q hpq => ih (p + q) hpq (by omega) p q rfl
            let H : FPS2 Int := fun p q => F p q - G p q
            have hHsym : ∀ p q, H p q = H q p := fun p q => by simp [H, G, hF.comm, hG.comm]
            have hH0 : ∀ a b c, a + b + c = n + 2 →
                ((if c = 2 then (-1 : Int) ^ a * H b a else 0) -
                 (if 1 ≤ a ∧ c = 1 then (-1 : Int) ^ (a - 1) * H b (a - 1) else 0) -
                 (if 1 ≤ b ∧ c = 1 then (-1 : Int) ^ a * H (b - 1) a else 0)) +
                ((if 1 ≤ a ∧ b = 1 then (-1 : Int) ^ (a - 1) * H c (a - 1) else 0) -
                 (if b = 2 then (-1 : Int) ^ a * H c a else 0) +
                 (if b = 1 ∧ 1 ≤ c then (-1 : Int) ^ a * H (c - 1) a else 0)) +
                ((if a = 2 then (-1 : Int) ^ b * H c b else 0) -
                 (if a = 1 ∧ 1 ≤ b then (-1 : Int) ^ (b - 1) * H c (b - 1) else 0) -
                 (if a = 1 ∧ 1 ≤ c then (-1 : Int) ^ b * H (c - 1) b else 0)) = 0 := by
              intro a b c habc
              have h := cp3_linearized_eq hF hG hFv hGv hagree a b c habc
              dsimp only at h
              rw [cp3_linearized_eval H a b c] at h
              exact h
            have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
            rcases hcases with rfl | rfl | rfl
            · have hi1 : i = 1 := by omega
              have hj1 : j = 1 := by omega
              subst hi1 hj1
              have h := hH0 1 1 2 (by omega)
              simp only [ite_true, ite_false, show ¬ (2 : Nat) = 1 by omega,
                show ¬ (1 : Nat) = 2 by omega, and_false, sub_zero,
                show (1 : Nat) ≤ 1 by omega, show (1 : Nat) ≤ 2 by omega,
                and_self, Nat.sub_self, pow_zero, pow_one, one_mul] at h
              have hH20 : H 2 0 = 0 := by simp [H, G, hF.unit_left, hG.unit_left]
              rw [show (2 : Nat) - 1 = 1 from rfl, hH20] at h
              simp only [H] at h; omega
            · have : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [h12]; rfl
              · rw [hF.comm, h12]; rfl
            · have h22 : H 2 2 = 0 := by
                have h := hH0 2 2 2 (by omega)
                simp only [ite_true, ite_false, show ¬ (2 : Nat) = 1 by omega, and_false,
                  false_and, sub_zero, add_zero] at h
                omega
              have h13 : H 1 3 = 0 := by
                have h := hH0 1 2 3 (by omega)
                simp only [ite_true, ite_false, show ¬ (3 : Nat) = 2 by omega,
                  show ¬ (3 : Nat) = 1 by omega, show ¬ (1 : Nat) = 2 by omega,
                  show ¬ (2 : Nat) = 1 by omega, show (1 : Nat) ≤ 2 by omega,
                  show (1 : Nat) ≤ 3 by omega, and_false, false_and, and_self, sub_zero, zero_sub,
                  zero_add, add_zero] at h
                have hsub1 : (2 : Nat) - 1 = 1 := rfl
                have hsub2 : (3 : Nat) - 1 = 2 := rfl
                rw [hsub1, hsub2, hHsym 3 1, h22] at h
                omega
              have : (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 1) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp only [H] at h13; omega
              · simp only [H] at h22; omega
              · dsimp only [G]; rw [hF.comm, hG.comm]; simp only [H, G] at h13; omega
    intro i j hij
    exact hstep (i + j) hij i j rfl
  let H : FPS2 Int := fun p q => F p q - G p q
  have h5 := cp3_linearized_eq hF hG hFv hGv (n := 5) hdeg_le4 1 2 4 (by omega)
  dsimp only at h5
  rw [cp3_linearized_eval H 1 2 4] at h5
  simp only [ite_true, ite_false, show ¬ (4 : Nat) = 2 by omega, show ¬ (4 : Nat) = 1 by omega,
    show ¬ (1 : Nat) = 2 by omega, show ¬ (2 : Nat) = 1 by omega, show (1 : Nat) ≤ 2 by omega,
    show (1 : Nat) ≤ 4 by omega, and_false, false_and, and_self, sub_zero, zero_sub,
    zero_add, add_zero] at h5
  have hsub1 : (2 : Nat) - 1 = 1 := rfl
  have hsub2 : (4 : Nat) - 1 = 3 := rfl
  have hH32 : H 3 2 = 1 := by
    simp only [H, hF.comm 3 2, h23, G, addFGL]
    decide
  have hH41 : H 4 1 = F 1 4 := by
    simp only [H, hF.comm 4 1, G, addFGL]
    simp
  rw [hsub1, hsub2, hH32, hH41] at h5
  omega

private inductive Z3 where
  | z0 | z1 | z2
  deriving DecidableEq

private def z3Add : Z3 → Z3 → Z3
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def z3Neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def z3Mul : Z3 → Z3 → Z3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, x => x
  | x, .z1 => x
  | .z2, .z2 => .z1

private def z3OfNat (n : Nat) : Z3 :=
  match n % 3 with
  | 0 => .z0
  | 1 => .z1
  | _ => .z2

private def z3OfInt (z : Int) : Z3 :=
  match z % 3 with
  | 0 => .z0
  | 1 => .z1
  | _ => .z2

private instance instCommRingZ3 : CommRing Z3 where
  add := z3Add
  zero := .z0
  neg := z3Neg
  sub a b := z3Add a (z3Neg b)
  mul := z3Mul
  one := .z1
  nsmul n a := z3Mul (z3OfNat n) a
  zsmul z a := z3Mul (z3OfInt z) a
  natCast := z3OfNat
  intCast := z3OfInt
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg _ _ := rfl
  nsmul_zero a := by cases a <;> rfl
  nsmul_succ n a := by
    change z3Mul (z3OfNat (n + 1)) a = z3Add (z3Mul (z3OfNat n) a) a
    unfold z3OfNat
    have hmod : (n + 1) % 3 = (n % 3 + 1) % 3 := by omega
    rw [hmod]
    have hlt : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hlt with h | h | h <;> rw [h] <;> cases a <;> rfl
  zsmul_zero' a := by cases a <;> rfl
  zsmul_succ' n a := by
    change z3Mul (z3OfInt (Int.ofNat (n + 1))) a = z3Add (z3Mul (z3OfInt (Int.ofNat n)) a) a
    unfold z3OfInt
    have hmod : ((n + 1 : Nat) : Int) % 3 = (((n : Int) % 3) + 1) % 3 := by omega
    rw [show Int.ofNat (n + 1) = ((n + 1 : Nat) : Int) from rfl,
      show Int.ofNat n = (n : Int) from rfl, hmod]
    have hlt : (n : Int) % 3 = 0 ∨ (n : Int) % 3 = 1 ∨ (n : Int) % 3 = 2 := by omega
    rcases hlt with h | h | h <;> rw [h] <;> cases a <;> rfl
  zsmul_neg' n a := by
    change z3Mul (z3OfInt (Int.negSucc n)) a = z3Neg (z3Mul (z3OfInt (Int.ofNat (n + 1))) a)
    unfold z3OfInt
    have hlt : ((n + 1 : Nat) : Int) % 3 = 0 ∨ ((n + 1 : Nat) : Int) % 3 = 1 ∨
        ((n + 1 : Nat) : Int) % 3 = 2 := by omega
    rcases hlt with h | h | h
    · have hn : Int.negSucc n % 3 = 0 := by omega
      rw [show Int.ofNat (n + 1) = ((n + 1 : Nat) : Int) from rfl, h, hn]; cases a <;> rfl
    · have hn : Int.negSucc n % 3 = 2 := by omega
      rw [show Int.ofNat (n + 1) = ((n + 1 : Nat) : Int) from rfl, h, hn]; cases a <;> rfl
    · have hn : Int.negSucc n % 3 = 1 := by omega
      rw [show Int.ofNat (n + 1) = ((n + 1 : Nat) : Int) from rfl, h, hn]; cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_one a := by cases a <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  natCast_zero := rfl
  natCast_succ n := by
    change z3OfNat (n + 1) = z3Add (z3OfNat n) .z1
    unfold z3OfNat
    have hmod : (n + 1) % 3 = (n % 3 + 1) % 3 := by omega
    rw [hmod]
    have hlt : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hlt with h | h | h <;> rw [h] <;> rfl
  intCast_ofNat n := by
    change z3OfInt (Int.ofNat n) = z3OfNat n
    unfold z3OfInt z3OfNat
    rw [show Int.ofNat n % 3 = Int.ofNat (n % 3) from rfl]
    have hlt : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hlt with h | h | h <;> rw [h] <;> rfl
  intCast_negSucc n := by
    change z3OfInt (Int.negSucc n) = z3Neg (z3OfNat (n + 1))
    unfold z3OfInt z3OfNat
    have hlt : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
    rcases hlt with h | h | h
    · have hi : Int.negSucc n % 3 = 0 := by omega
      rw [h, hi]; rfl
    · have hi : Int.negSucc n % 3 = 2 := by omega
      rw [h, hi]; rfl
    · have hi : Int.negSucc n % 3 = 1 := by omega
      rw [h, hi]; rfl

/-! ## Section 9: Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_313105.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ u δ ε hu
    refine ⟨?_, eulerFGL_isOdd u δ ε hu, eulerFGL_vanishes_cp3 u δ ε hu,
      eulerFGL_1_2 u δ ε hu, eulerFGL_2_3 u δ ε, eulerFGL_1_4 u δ ε hu⟩
    exact {
      unit_left := eulerFGL_unit_left u δ ε
      unit_right := eulerFGL_unit_right u δ ε
      comm := eulerFGL_comm u δ ε
      assoc := eulerFGL_assoc u δ ε hu
    }
  · intro R _ u hu F hF hFv
    refine ⟨-F 1 2, F 2 3, ?_, ?_⟩
    · have hE : IsFormalGroupLaw (eulerFGL u (-F 1 2) (F 2 3)) := {
        unit_left := eulerFGL_unit_left u (-F 1 2) (F 2 3)
        unit_right := eulerFGL_unit_right u (-F 1 2) (F 2 3)
        comm := eulerFGL_comm u (-F 1 2) (F 2 3)
        assoc := eulerFGL_assoc u (-F 1 2) (F 2 3) hu
      }
      have hEv := eulerFGL_vanishes_cp3 u (-F 1 2) (F 2 3) hu
      have h12 : F 1 2 = eulerFGL u (-F 1 2) (F 2 3) 1 2 := by
        rw [eulerFGL_1_2 u (-F 1 2) (F 2 3) hu, neg_neg]
      have h23 : F 2 3 = eulerFGL u (-F 1 2) (F 2 3) 2 3 := by
        rw [eulerFGL_2_3]
      have h2inj : ∀ x : R, 2 * x = 0 → x = 0 := fun x hx => by
        calc x = 1 * x := (one_mul x).symm
          _ = (2 * u) * x := by rw [hu]
          _ = u * (2 * x) := by grind
          _ = u * 0 := by rw [hx]
          _ = 0 := mul_zero u
      funext a b
      exact cp3_unique_degree hF hE hFv hEv h12 h23 h2inj (a + b) a b rfl
    · intro δ' ε' hEq
      have h12 : F 1 2 = -δ' := by
        rw [hEq, eulerFGL_1_2 u δ' ε' hu]
      have h23 : F 2 3 = ε' := by
        rw [hEq, eulerFGL_2_3]
      constructor <;> grind
  · exact no_int_euler_0_1
  · refine ⟨Z3, instCommRingZ3, .z2, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
