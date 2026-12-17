import OMAStatements.S_mo_328341

namespace OMA.S_mo_328341

/-!
## Section 1: Elementary Ring Helpers and Finite Sums (`sumRange`)
-/

private lemma ring_eq_neg_of_add_eq_zero_right {G : Type} [AddCommGroup G] {a b : G}
    (h : a + b = 0) : b = -a := by
  have h1 : -a + (a + b) = -a + 0 := congrArg (-a + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

private lemma ring_sub_zero {A : Type} [CommRing A] (a : A) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma ring_neg_add {A : Type} [CommRing A] (a b : A) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg_cancel, add_zero, add_neg_cancel]
  exact (ring_eq_neg_of_add_eq_zero_right h).symm

private lemma ring_neg_sub {A : Type} [CommRing A] (a b : A) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ring_neg_add, neg_neg, add_comm]

private lemma ring_sub_eq_zero {A : Type} [CommRing A] {a b : A} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

private lemma ring_pow_split {A : Type} [CommRing A] (x : A) {n : Nat} (hn : 1 ≤ n) :
    x ^ n = x * x ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : k + 1 - 1 = k := by omega
    rw [hk, pow_succ, mul_comm]

private lemma sumRange_congr {A : Type} [CommRing A] {n : Nat} {f g : Nat → A}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumRange_eq_zero {A : Type} [CommRing A] {n : Nat} {f : Nat → A}
    (h : ∀ i, i < n → f i = 0) : sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), add_zero]

private lemma sumRange_add {A : Type} [CommRing A] (n : Nat) (f g : Nat → A) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumRange n g), add_assoc]

private lemma mul_sumRange {A : Type} [CommRing A] (c : A) (n : Nat) (f : Nat → A) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, mul_add, ih]

private lemma sumRange_mul {A : Type} [CommRing A] (n : Nat) (f : Nat → A) (c : A) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, add_mul, ih]

private lemma sumRange_comm {A : Type} [CommRing A] (m n : Nat) (f : Nat → Nat → A) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    simp only [sumRange, ih, ← sumRange_add]

private lemma sumRange_extend {A : Type} [CommRing A] {m n : Nat} (hmn : m ≤ n) {f : Nat → A}
    (hz : ∀ i, m ≤ i → i < n → f i = 0) : sumRange n f = sumRange m f := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · have hmn' : m ≤ n := by omega
      simp only [sumRange]
      rw [hz n hmn' (Nat.lt_succ_self n), add_zero]
      exact ih hmn' (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))

private lemma sumRange_single {A : Type} [CommRing A] {n k : Nat} (hk : k < n) {f : Nat → A}
    (hz : ∀ i, i < n → i ≠ k → f i = 0) : sumRange n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases hkn : k = n
    · subst hkn
      rw [sumRange_eq_zero (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega)), zero_add]
    · rw [hz n (Nat.lt_succ_self n) (by omega), add_zero]
      exact ih (by omega) (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)

private lemma sumRange_succ_shift {A : Type} [CommRing A] (n : Nat) (f : Nat → A) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange (n + 1) f + f (n + 1) = f 0 + (sumRange n (fun i => f (i + 1)) + f (n + 1))
    rw [ih, add_assoc]

private lemma sumRange_anti {A : Type} [CommRing A] (n : Nat) (f : Nat → A) :
    sumRange (n + 1) f = sumRange (n + 1) (fun i => f (n - i)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    calc
      sumRange (n + 2) f = sumRange (n + 1) f + f (n + 1) := rfl
      _ = sumRange (n + 1) (fun i => f (n - i)) + f (n + 1) := by rw [ih]
      _ = f (n + 1) + sumRange (n + 1) (fun i => f (n - i)) := add_comm _ _
      _ = sumRange (n + 2) (fun i => f (n + 1 - i)) := by
        symm
        rw [sumRange_succ_shift]
        simp only [Nat.sub_zero, Nat.add_sub_add_right]

private lemma sumRange_triangle {A : Type} [CommRing A] (n : Nat) (f : Nat → Nat → A) :
    sumRange (n + 1) (fun i => sumRange (i + 1) (fun j => f j (i - j))) =
      sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    have hstep :
        sumRange (n + 2) (fun j => sumRange (n + 1 - j + 1) (fun k => f j k)) =
          sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) +
            sumRange (n + 2) (fun j => f j (n + 1 - j)) := by
      have h1 :
          sumRange (n + 1) (fun j => sumRange (n + 1 - j + 1) (fun k => f j k)) =
            sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) +
              sumRange (n + 1) (fun j => f j (n + 1 - j)) := by
        rw [← sumRange_add]
        refine sumRange_congr (fun j hj => ?_)
        have hEq : n + 1 - j + 1 = (n - j + 1) + 1 := by omega
        rw [hEq, sumRange]
        congr 1
        congr 1
        omega
      calc
        sumRange (n + 2) (fun j => sumRange (n + 1 - j + 1) (fun k => f j k))
            = sumRange (n + 1) (fun j => sumRange (n + 1 - j + 1) (fun k => f j k)) +
                sumRange (n + 1 - (n + 1) + 1) (fun k => f (n + 1) k) := rfl
        _ = (sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) +
              sumRange (n + 1) (fun j => f j (n + 1 - j))) + f (n + 1) 0 := by
          rw [h1]
          have : n + 1 - (n + 1) = 0 := by omega
          rw [this]
          simp [sumRange]
        _ = sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) +
              (sumRange (n + 1) (fun j => f j (n + 1 - j)) + f (n + 1) (n + 1 - (n + 1))) := by
          rw [add_assoc]
          have : n + 1 - (n + 1) = 0 := by omega
          rw [this]
        _ = sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) +
              sumRange (n + 2) (fun j => f j (n + 1 - j)) := rfl
    calc
      sumRange (n + 2) (fun i => sumRange (i + 1) (fun j => f j (i - j)))
          = sumRange (n + 1) (fun i => sumRange (i + 1) (fun j => f j (i - j))) +
              sumRange (n + 2) (fun j => f j (n + 1 - j)) := rfl
      _ = sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j k)) +
            sumRange (n + 2) (fun j => f j (n + 1 - j)) := by rw [ih]
      _ = sumRange (n + 2) (fun j => sumRange (n + 1 - j + 1) (fun k => f j k)) := hstep.symm

/-!
## Section 2: Congruence Modulo `π`
-/

private def CongMod {A : Type} [CommRing A] (π x y : A) : Prop :=
  ∃ t : A, x - y = π * t

private lemma congMod_refl {A : Type} [CommRing A] (π x : A) : CongMod π x x :=
  ⟨0, by rw [sub_self, mul_zero]⟩

private lemma congMod_symm {A : Type} [CommRing A] {π x y : A} (h : CongMod π x y) :
    CongMod π y x := by
  rcases h with ⟨t, ht⟩
  refine ⟨-t, ?_⟩
  rw [mul_neg, ← ht, ring_neg_sub]

private lemma congMod_trans {A : Type} [CommRing A] {π x y z : A}
    (h1 : CongMod π x y) (h2 : CongMod π y z) : CongMod π x z := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 + t2, ?_⟩
  rw [mul_add, ← ht1, ← ht2]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  congr 1
  rw [← add_assoc, neg_add_cancel, zero_add]

private lemma congMod_add {A : Type} [CommRing A] {π x1 y1 x2 y2 : A}
    (h1 : CongMod π x1 y1) (h2 : CongMod π x2 y2) : CongMod π (x1 + x2) (y1 + y2) := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 + t2, ?_⟩
  rw [mul_add, ← ht1, ← ht2]
  simp only [sub_eq_add_neg, ring_neg_add]
  rw [add_assoc, add_assoc]
  congr 1
  rw [← add_assoc, add_comm x2 (-y1), add_assoc]

private lemma congMod_mul {A : Type} [CommRing A] {π x1 y1 x2 y2 : A}
    (h1 : CongMod π x1 y1) (h2 : CongMod π x2 y2) : CongMod π (x1 * x2) (y1 * y2) := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 * x2 + y1 * t2, ?_⟩
  have h1' : x1 * x2 - y1 * x2 = π * (t1 * x2) := by
    rw [← sub_mul, ht1, mul_assoc]
  have h2' : y1 * x2 - y1 * y2 = π * (y1 * t2) := by
    rw [← mul_sub, ht2, ← mul_assoc, mul_comm y1 π, mul_assoc]
  rw [mul_add, ← h1', ← h2']
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
  congr 1
  rw [← add_assoc, neg_add_cancel, zero_add]

private lemma congMod_sumRange {A : Type} [CommRing A] {π : A} {n : Nat} {f g : Nat → A}
    (h : ∀ i, i < n → CongMod π (f i) (g i)) :
    CongMod π (sumRange n f) (sumRange n g) := by
  induction n with
  | zero => exact congMod_refl π 0
  | succ n ih =>
    simp only [sumRange]
    exact congMod_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

/-!
## Section 3: Univariate Formal Power Series Algebra
-/

private def fpsAdd {A : Type} [CommRing A] (f g : FPS A) : FPS A :=
  fun n => f n + g n

private lemma fpsMul_comm {A : Type} [CommRing A] (f g : FPS A) :
    fpsMul f g = fpsMul g f := by
  funext n
  simp only [fpsMul]
  rw [sumRange_anti]
  refine sumRange_congr (fun i hi => ?_)
  have hsub : n - (n - i) = i := by omega
  rw [hsub, mul_comm]

private lemma fpsMul_assoc {A : Type} [CommRing A] (f g h : FPS A) :
    fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) := by
  funext n
  simp only [fpsMul]
  calc
    sumRange (n + 1) (fun i => sumRange (i + 1) (fun j => f j * g (i - j)) * h (n - i))
        = sumRange (n + 1) (fun i => sumRange (i + 1) (fun j => f j * g (i - j) * h (n - i))) := by
          refine sumRange_congr (fun i _ => sumRange_mul (i + 1) _ _)
    _ = sumRange (n + 1) (fun j => sumRange (n - j + 1) (fun k => f j * g k * h (n - (j + k)))) := by
          have htri := sumRange_triangle n (fun j k => f j * g k * h (n - (j + k)))
          rw [← htri]
          refine sumRange_congr (fun i _ => sumRange_congr (fun j hj => ?_))
          have : j + (i - j) = i := by omega
          rw [this]
    _ = sumRange (n + 1) (fun j => f j * sumRange (n - j + 1) (fun k => g k * h (n - j - k))) := by
          refine sumRange_congr (fun j _ => ?_)
          rw [mul_sumRange]
          refine sumRange_congr (fun k _ => ?_)
          have : n - (j + k) = n - j - k := by omega
          rw [this, mul_assoc]

private lemma fpsMul_one_left {A : Type} [CommRing A] (f : FPS A) :
    fpsMul fpsOne f = f := by
  funext n
  simp only [fpsMul]
  rw [sumRange_single (k := 0) (by omega)]
  · simp [fpsOne]
  · intro i _ hne
    simp [fpsOne, hne]

private lemma fpsMul_one_right {A : Type} [CommRing A] (f : FPS A) :
    fpsMul f fpsOne = f := by
  rw [fpsMul_comm, fpsMul_one_left]

private lemma fpsMul_zero_left {A : Type} [CommRing A] (f : FPS A) :
    fpsMul fpsZero f = fpsZero := by
  funext n
  simp only [fpsMul, fpsZero]
  exact sumRange_eq_zero (fun _ _ => zero_mul _)

private lemma fpsMul_add_left {A : Type} [CommRing A] (f g h : FPS A) :
    fpsMul (fpsAdd f g) h = fpsAdd (fpsMul f h) (fpsMul g h) := by
  funext n
  simp only [fpsMul, fpsAdd, ← sumRange_add]
  refine sumRange_congr (fun i _ => add_mul _ _ _)

private lemma fpsMul_add_right {A : Type} [CommRing A] (f g h : FPS A) :
    fpsMul f (fpsAdd g h) = fpsAdd (fpsMul f g) (fpsMul f h) := by
  rw [fpsMul_comm, fpsMul_add_left, fpsMul_comm g f, fpsMul_comm h f]

private lemma fpsPow_add {A : Type} [CommRing A] (f : FPS A) (a b : Nat) :
    fpsPow f (a + b) = fpsMul (fpsPow f a) (fpsPow f b) := by
  induction b with
  | zero => simp [fpsPow, fpsMul_one_right]
  | succ b ih =>
    change fpsMul (fpsPow f (a + b)) f = fpsMul (fpsPow f a) (fpsMul (fpsPow f b) f)
    rw [ih, fpsMul_assoc]

private lemma fpsPow_zero_of_lt {A : Type} [CommRing A] {f : FPS A} (hf0 : f 0 = 0)
    (k n : Nat) (h : n < k) : fpsPow f k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [fpsPow, fpsMul]
    refine sumRange_eq_zero (fun i hi => ?_)
    by_cases hin : i = n
    · rw [hin]
      have : n - n = 0 := by omega
      rw [this, hf0, mul_zero]
    · have hik : i < k := by omega
      rw [ih i hik, zero_mul]

private lemma fpsMul_fpsPow_zero_of_lt {A : Type} [CommRing A] {g1 g2 : FPS A}
    (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) {a b n : Nat} (h : n < a + b) :
    fpsMul (fpsPow g1 a) (fpsPow g2 b) n = 0 := by
  simp only [fpsMul]
  refine sumRange_eq_zero (fun m hm => ?_)
  by_cases hma : m < a
  · rw [fpsPow_zero_of_lt hg1 a m hma, zero_mul]
  · have hmb : n - m < b := by omega
    rw [fpsPow_zero_of_lt hg2 b (n - m) hmb, mul_zero]

private lemma fpsPow_diag {A : Type} [CommRing A] {f : FPS A} (hf0 : f 0 = 0) (k : Nat) :
    fpsPow f k k = (f 1) ^ k := by
  induction k with
  | zero => simp [fpsPow, fpsOne]
  | succ k ih =>
    simp only [fpsPow, fpsMul, pow_succ]
    rw [sumRange_single (k := k) (by omega)]
    · have : k + 1 - k = 1 := by omega
      rw [this, ih]
    · intro i hi hne
      by_cases hi1 : i = k + 1
      · rw [hi1]
        have : k + 1 - (k + 1) = 0 := by omega
        rw [this, hf0, mul_zero]
      · have hik : i < k := by omega
        rw [fpsPow_zero_of_lt hf0 k i hik, zero_mul]

private lemma fpsPow_fpsX {A : Type} [CommRing A] (k n : Nat) :
    fpsPow (fpsX (A := A)) k n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [fpsPow, fpsOne]
  | succ k ih =>
    simp only [fpsPow, fpsMul]
    by_cases hnk : n = k + 1
    · rw [hnk, if_pos rfl]
      rw [sumRange_single (k := k) (by omega)]
      · simp [ih, fpsX]
      · intro i _ hne
        rw [ih, if_neg hne, zero_mul]
    · rw [if_neg hnk]
      refine sumRange_eq_zero (fun i _ => ?_)
      by_cases hik : i = k
      · rw [hik]
        have hsub : n - k ≠ 1 := by omega
        simp [fpsX, hsub]
      · rw [ih, if_neg hik, zero_mul]

private lemma fpsPow_fpsZero {A : Type} [CommRing A] {k : Nat} (hk : 1 ≤ k) :
    fpsPow (fpsZero (A := A)) k = fpsZero := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [fpsPow]
    rw [fpsMul_comm, fpsMul_zero_left]

private lemma fpsPow_congr_lt {A : Type} [CommRing A] {f g : FPS A} (n : Nat)
    (h : ∀ m, m ≤ n → f m = g m) (k : Nat) :
    ∀ m, m ≤ n → fpsPow f k m = fpsPow g k m := by
  induction k with
  | zero => intro m _; rfl
  | succ k ih =>
    intro m hm
    simp only [fpsPow, fpsMul]
    refine sumRange_congr (fun i hi => ?_)
    rw [ih i (by omega), h (m - i) (by omega)]

private lemma fpsPow_congr_strict_lt {A : Type} [CommRing A] {f g : FPS A}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {n : Nat}
    (h : ∀ m, m < n → f m = g m) {k : Nat} (hk : 2 ≤ k) :
    fpsPow f k n = fpsPow g k n := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [fpsPow, fpsMul]
    refine sumRange_congr (fun i hi => ?_)
    by_cases hi0 : i = 0
    · rw [hi0, fpsPow_zero_of_lt hf0 k 0 (by omega), fpsPow_zero_of_lt hg0 k 0 (by omega),
          zero_mul, zero_mul]
    · by_cases hin : i = n
      · rw [hin]
        have : n - n = 0 := by omega
        rw [this, hf0, hg0, mul_zero, mul_zero]
      · have hsublt : n - i < n := by omega
        have hpow : fpsPow f k i = fpsPow g k i :=
          fpsPow_congr_lt (n - 1) (fun m hm => h m (by omega)) k i (by omega)
        rw [hpow, h (n - i) hsublt]

private lemma fpsComp_at_zero {A : Type} [CommRing A] (f g : FPS A) :
    fpsComp f g 0 = f 0 := by
  simp [fpsComp, sumRange, fpsPow, fpsOne]

private lemma fpsComp_at_one {A : Type} [CommRing A] (f g : FPS A) (hg0 : g 0 = 0) :
    fpsComp f g 1 = f 1 * g 1 := by
  have hp0 : fpsPow g 0 1 = 0 := by simp [fpsPow, fpsOne]
  have hp1 : fpsPow g 1 1 = g 1 := by
    have := fpsPow_diag hg0 1
    simpa using this
  simp [fpsComp, sumRange, hp0, hp1]

private lemma fpsComp_zero_left {A : Type} [CommRing A] (g : FPS A) :
    fpsComp fpsZero g = fpsZero := by
  funext n
  simp only [fpsComp, fpsZero]
  exact sumRange_eq_zero (fun _ _ => zero_mul _)

private lemma fpsComp_zero_right {A : Type} [CommRing A] {f : FPS A} (hf0 : f 0 = 0) :
    fpsComp f fpsZero = fpsZero := by
  funext n
  simp only [fpsComp, fpsZero]
  refine sumRange_eq_zero (fun k _ => ?_)
  cases k with
  | zero => rw [hf0, zero_mul]
  | succ k =>
    rw [fpsPow_fpsZero (by omega), fpsZero, mul_zero]

private lemma fpsComp_fpsX_left {A : Type} [CommRing A] (g : FPS A) (hg0 : g 0 = 0) :
    fpsComp fpsX g = g := by
  funext n
  cases n with
  | zero =>
    rw [fpsComp_at_zero, hg0]
    rfl
  | succ n =>
    simp only [fpsComp]
    rw [sumRange_single (k := 1) (by omega)]
    · simp [fpsX, fpsPow, fpsMul_one_left]
    · intro i _ hne
      simp [fpsX, hne]

private lemma fpsComp_fpsX_right {A : Type} [CommRing A] (f : FPS A) :
    fpsComp f fpsX = f := by
  funext n
  simp only [fpsComp]
  rw [sumRange_single (k := n) (by omega)]
  · simp [fpsPow_fpsX]
  · intro i _ hne
    rw [fpsPow_fpsX, if_neg (Ne.symm hne), mul_zero]

private lemma fpsComp_mul {A : Type} [CommRing A] (f g h : FPS A) (hh0 : h 0 = 0) :
    fpsComp (fpsMul f g) h = fpsMul (fpsComp f h) (fpsComp g h) := by
  funext n
  simp only [fpsComp, fpsMul]
  have hLHS :
      sumRange (n + 1) (fun k => sumRange (k + 1) (fun i => f i * g (k - i)) * fpsPow h k n) =
        sumRange (n + 1) (fun i => sumRange (n + 1) (fun j =>
          f i * g j * fpsMul (fpsPow h i) (fpsPow h j) n)) := by
    calc
      sumRange (n + 1) (fun k => sumRange (k + 1) (fun i => f i * g (k - i)) * fpsPow h k n)
          = sumRange (n + 1) (fun k => sumRange (k + 1) (fun i => f i * g (k - i) * fpsPow h k n)) := by
            refine sumRange_congr (fun k _ => sumRange_mul (k + 1) _ _)
      _ = sumRange (n + 1) (fun i => sumRange (n - i + 1) (fun j => f i * g j * fpsPow h (i + j) n)) := by
            have htri := sumRange_triangle n (fun i j => f i * g j * fpsPow h (i + j) n)
            rw [← htri]
            refine sumRange_congr (fun k _ => sumRange_congr (fun i hi => ?_))
            have : i + (k - i) = k := by omega
            rw [this]
      _ = sumRange (n + 1) (fun i => sumRange (n + 1) (fun j => f i * g j * fpsPow h (i + j) n)) := by
            refine sumRange_congr (fun i hi => ?_)
            symm
            refine sumRange_extend (by omega) (fun j hj1 _ => ?_)
            rw [fpsPow_zero_of_lt hh0 (i + j) n (by omega), mul_zero]
      _ = sumRange (n + 1) (fun i => sumRange (n + 1) (fun j =>
            f i * g j * fpsMul (fpsPow h i) (fpsPow h j) n)) := by
            refine sumRange_congr (fun i _ => sumRange_congr (fun j _ => ?_))
            rw [fpsPow_add]
  have hRHS :
      sumRange (n + 1) (fun m =>
        sumRange (m + 1) (fun i => f i * fpsPow h i m) *
        sumRange (n - m + 1) (fun j => g j * fpsPow h j (n - m))) =
      sumRange (n + 1) (fun i => sumRange (n + 1) (fun j =>
        f i * g j * fpsMul (fpsPow h i) (fpsPow h j) n)) := by
    calc
      sumRange (n + 1) (fun m =>
          sumRange (m + 1) (fun i => f i * fpsPow h i m) *
          sumRange (n - m + 1) (fun j => g j * fpsPow h j (n - m)))
          = sumRange (n + 1) (fun m =>
              sumRange (n + 1) (fun i => f i * fpsPow h i m) *
              sumRange (n + 1) (fun j => g j * fpsPow h j (n - m))) := by
            refine sumRange_congr (fun m hm => ?_)
            have h1 : sumRange (n + 1) (fun i => f i * fpsPow h i m) =
                sumRange (m + 1) (fun i => f i * fpsPow h i m) :=
              sumRange_extend (by omega) (fun i hi1 _ => by
                rw [fpsPow_zero_of_lt hh0 i m (by omega), mul_zero])
            have h2 : sumRange (n + 1) (fun j => g j * fpsPow h j (n - m)) =
                sumRange (n - m + 1) (fun j => g j * fpsPow h j (n - m)) :=
              sumRange_extend (by omega) (fun j hj1 _ => by
                rw [fpsPow_zero_of_lt hh0 j (n - m) (by omega), mul_zero])
            rw [h1, h2]
      _ = sumRange (n + 1) (fun m => sumRange (n + 1) (fun i => sumRange (n + 1) (fun j =>
            f i * g j * (fpsPow h i m * fpsPow h j (n - m))))) := by
            refine sumRange_congr (fun m _ => ?_)
            rw [sumRange_mul]
            refine sumRange_congr (fun i _ => ?_)
            rw [mul_sumRange]
            refine sumRange_congr (fun j _ => ?_)
            rw [mul_assoc, mul_assoc]
            congr 1
            rw [← mul_assoc, mul_comm (fpsPow h i m) (g j), mul_assoc]
      _ = sumRange (n + 1) (fun i => sumRange (n + 1) (fun m => sumRange (n + 1) (fun j =>
            f i * g j * (fpsPow h i m * fpsPow h j (n - m))))) := sumRange_comm _ _ _
      _ = sumRange (n + 1) (fun i => sumRange (n + 1) (fun j => sumRange (n + 1) (fun m =>
            f i * g j * (fpsPow h i m * fpsPow h j (n - m))))) := by
            refine sumRange_congr (fun i _ => sumRange_comm _ _ _)
      _ = sumRange (n + 1) (fun i => sumRange (n + 1) (fun j =>
            f i * g j * fpsMul (fpsPow h i) (fpsPow h j) n)) := by
            refine sumRange_congr (fun i _ => sumRange_congr (fun j _ => ?_))
            simp only [fpsMul, ← mul_sumRange]
  exact hLHS.trans hRHS.symm

private lemma fpsComp_fpsPow {A : Type} [CommRing A] (g h : FPS A) (hh0 : h 0 = 0) (k : Nat) :
    fpsComp (fpsPow g k) h = fpsPow (fpsComp g h) k := by
  induction k with
  | zero =>
    funext n
    simp only [fpsPow, fpsComp]
    cases n with
    | zero => simp [sumRange, fpsOne, fpsPow]
    | succ n =>
      rw [sumRange_single (k := 0) (by omega)]
      · simp [fpsOne, fpsPow]
      · intro i _ hne
        simp [fpsOne, hne]
  | succ k ih =>
    simp only [fpsPow]
    rw [fpsComp_mul _ _ _ hh0, ih]

private lemma fpsComp_assoc {A : Type} [CommRing A] (f g h : FPS A)
    (hg0 : g 0 = 0) (hh0 : h 0 = 0) :
    fpsComp (fpsComp f g) h = fpsComp f (fpsComp g h) := by
  funext n
  simp only [fpsComp]
  calc
    sumRange (n + 1) (fun k => sumRange (k + 1) (fun j => f j * fpsPow g j k) * fpsPow h k n)
        = sumRange (n + 1) (fun k =>
            sumRange (n + 1) (fun j => f j * fpsPow g j k) * fpsPow h k n) := by
          refine sumRange_congr (fun k hk => ?_)
          congr 1
          symm
          exact sumRange_extend (by omega) (fun j hj1 _ => by
            rw [fpsPow_zero_of_lt hg0 j k (by omega), mul_zero])
    _ = sumRange (n + 1) (fun k =>
          sumRange (n + 1) (fun j => f j * (fpsPow g j k * fpsPow h k n))) := by
          refine sumRange_congr (fun k _ => ?_)
          rw [sumRange_mul]
          refine sumRange_congr (fun j _ => mul_assoc _ _ _)
    _ = sumRange (n + 1) (fun j =>
          sumRange (n + 1) (fun k => f j * (fpsPow g j k * fpsPow h k n))) :=
          sumRange_comm _ _ _
    _ = sumRange (n + 1) (fun j => f j * fpsComp (fpsPow g j) h n) := by
          refine sumRange_congr (fun j _ => ?_)
          rw [← mul_sumRange]
          rfl
    _ = sumRange (n + 1) (fun j => f j * fpsPow (fpsComp g h) j n) := by
          refine sumRange_congr (fun j _ => ?_)
          rw [fpsComp_fpsPow g h hh0 j]

/-!
## Section 4: Binomial Theorem & Frobenius Modulo `π` for `FPS A`
-/

private lemma binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih]
    have hgt : ∀ m k, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          simp only [binom]
          rw [ihm k (by omega), ihm (k + 1) (by omega)]
    rw [hgt n (n + 1) (by omega)]

private lemma binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private lemma fpsPow_add_binom {A : Type} [CommRing A] (f g : FPS A) (m : Nat) :
    ∀ n : Nat,
      fpsPow (fpsAdd f g) m n =
        sumRange (m + 1) (fun k =>
          (binom m k : A) * fpsMul (fpsPow f k) (fpsPow g (m - k)) n) := by
  induction m with
  | zero =>
    intro n
    simp [fpsPow, sumRange, binom, fpsMul_one_left]
  | succ m ih =>
    intro n
    have hmul :
        fpsPow (fpsAdd f g) (m + 1) n =
          fpsMul (fpsPow (fpsAdd f g) m) f n + fpsMul (fpsPow (fpsAdd f g) m) g n := by
      change fpsMul (fpsPow (fpsAdd f g) m) (fpsAdd f g) n = _
      rw [fpsMul_add_right]
      rfl
    have hA :
        fpsMul (fpsPow (fpsAdd f g) m) f n =
          sumRange (m + 1) (fun k =>
            (binom m k : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) := by
      simp only [fpsMul]
      calc
        sumRange (n + 1) (fun i => fpsPow (fpsAdd f g) m i * f (n - i))
            = sumRange (n + 1) (fun i =>
                sumRange (m + 1) (fun k =>
                  (binom m k : A) * fpsMul (fpsPow f k) (fpsPow g (m - k)) i) * f (n - i)) := by
              refine sumRange_congr (fun i _ => by rw [ih i])
        _ = sumRange (n + 1) (fun i =>
              sumRange (m + 1) (fun k =>
                (binom m k : A) * (fpsMul (fpsPow f k) (fpsPow g (m - k)) i * f (n - i)))) := by
              refine sumRange_congr (fun i _ => ?_)
              rw [sumRange_mul]
              refine sumRange_congr (fun k _ => mul_assoc _ _ _)
        _ = sumRange (m + 1) (fun k =>
              sumRange (n + 1) (fun i =>
                (binom m k : A) * (fpsMul (fpsPow f k) (fpsPow g (m - k)) i * f (n - i)))) :=
              sumRange_comm _ _ _
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fpsMul (fpsMul (fpsPow f k) (fpsPow g (m - k))) f n) := by
              refine sumRange_congr (fun k _ => ?_)
              rw [← mul_sumRange]
              rfl
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) := by
              refine sumRange_congr (fun k _ => ?_)
              congr 1
              have hswap : fpsMul (fpsMul (fpsPow f k) (fpsPow g (m - k))) f =
                  fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) := by
                rw [fpsMul_assoc, fpsMul_comm (fpsPow g (m - k)) f, ← fpsMul_assoc]
                rfl
              rw [hswap]
    have hB :
        fpsMul (fpsPow (fpsAdd f g) m) g n =
          sumRange (m + 1) (fun k =>
            (binom m k : A) * fpsMul (fpsPow f k) (fpsPow g (m + 1 - k)) n) := by
      simp only [fpsMul]
      calc
        sumRange (n + 1) (fun i => fpsPow (fpsAdd f g) m i * g (n - i))
            = sumRange (n + 1) (fun i =>
                sumRange (m + 1) (fun k =>
                  (binom m k : A) * fpsMul (fpsPow f k) (fpsPow g (m - k)) i) * g (n - i)) := by
              refine sumRange_congr (fun i _ => by rw [ih i])
        _ = sumRange (n + 1) (fun i =>
              sumRange (m + 1) (fun k =>
                (binom m k : A) * (fpsMul (fpsPow f k) (fpsPow g (m - k)) i * g (n - i)))) := by
              refine sumRange_congr (fun i _ => ?_)
              rw [sumRange_mul]
              refine sumRange_congr (fun k _ => mul_assoc _ _ _)
        _ = sumRange (m + 1) (fun k =>
              sumRange (n + 1) (fun i =>
                (binom m k : A) * (fpsMul (fpsPow f k) (fpsPow g (m - k)) i * g (n - i)))) :=
              sumRange_comm _ _ _
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fpsMul (fpsMul (fpsPow f k) (fpsPow g (m - k))) g n) := by
              refine sumRange_congr (fun k _ => ?_)
              rw [← mul_sumRange]
              rfl
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fpsMul (fpsPow f k) (fpsPow g (m + 1 - k)) n) := by
              refine sumRange_congr (fun k hk => ?_)
              congr 1
              have hsub : m + 1 - k = (m - k) + 1 := by omega
              rw [hsub, fpsPow, ← fpsMul_assoc]
    rw [hmul, hA, hB]
    have hRHS :
        sumRange (m + 2) (fun k =>
            (binom (m + 1) k : A) * fpsMul (fpsPow f k) (fpsPow g (m + 1 - k)) n) =
          (binom m 0 : A) * fpsMul (fpsPow f 0) (fpsPow g (m + 1)) n +
          sumRange m (fun k =>
            ((binom m k : A) + (binom m (k + 1) : A)) *
              fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) +
          (binom m m : A) * fpsMul (fpsPow f (m + 1)) (fpsPow g 0) n := by
      calc
        sumRange (m + 2) (fun k =>
            (binom (m + 1) k : A) * fpsMul (fpsPow f k) (fpsPow g (m + 1 - k)) n)
            = sumRange (m + 1) (fun k =>
                (binom (m + 1) k : A) * fpsMul (fpsPow f k) (fpsPow g (m + 1 - k)) n) +
              (binom (m + 1) (m + 1) : A) * fpsMul (fpsPow f (m + 1)) (fpsPow g 0) n := by
              simp only [sumRange]
              have : m + 1 - (m + 1) = 0 := by omega
              rw [this]
        _ = ((binom (m + 1) 0 : A) * fpsMul (fpsPow f 0) (fpsPow g (m + 1)) n +
              sumRange m (fun k =>
                (binom (m + 1) (k + 1) : A) *
                  fpsMul (fpsPow f (k + 1)) (fpsPow g (m + 1 - (k + 1))) n)) +
              (binom (m + 1) (m + 1) : A) * fpsMul (fpsPow f (m + 1)) (fpsPow g 0) n := by
              rw [sumRange_succ_shift]
              have : m + 1 - 0 = m + 1 := by omega
              rw [this]
        _ = (binom m 0 : A) * fpsMul (fpsPow f 0) (fpsPow g (m + 1)) n +
            sumRange m (fun k =>
              ((binom m k : A) + (binom m (k + 1) : A)) *
                fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) +
            (binom m m : A) * fpsMul (fpsPow f (m + 1)) (fpsPow g 0) n := by
              rw [binom_zero, binom_zero, binom_self, binom_self]
              congr 1; congr 1
              refine sumRange_congr (fun k _ => ?_)
              have : m + 1 - (k + 1) = m - k := by omega
              rw [this, binom, Nat.cast_add]
    rw [hRHS]
    have hA_split :
        sumRange (m + 1) (fun k =>
            (binom m k : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) =
          sumRange m (fun k =>
            (binom m k : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) +
          (binom m m : A) * fpsMul (fpsPow f (m + 1)) (fpsPow g 0) n := by
      simp only [sumRange]
      have : m - m = 0 := by omega
      rw [this]
    have hB_split :
        sumRange (m + 1) (fun k =>
            (binom m k : A) * fpsMul (fpsPow f k) (fpsPow g (m + 1 - k)) n) =
          (binom m 0 : A) * fpsMul (fpsPow f 0) (fpsPow g (m + 1)) n +
          sumRange m (fun k =>
            (binom m (k + 1) : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) := by
      rw [sumRange_succ_shift]
      have h0 : m + 1 - 0 = m + 1 := by omega
      rw [h0]
      congr 1
      refine sumRange_congr (fun k _ => ?_)
      have : m + 1 - (k + 1) = m - k := by omega
      rw [this]
    have hMid :
        sumRange m (fun k =>
            ((binom m k : A) + (binom m (k + 1) : A)) *
              fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) =
          sumRange m (fun k =>
            (binom m k : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) +
          sumRange m (fun k =>
            (binom m (k + 1) : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n) := by
      rw [← sumRange_add]
      refine sumRange_congr (fun k _ => add_mul _ _ _)
    rw [hA_split, hB_split, hMid]
    let T1 := (binom m 0 : A) * fpsMul (fpsPow f 0) (fpsPow g (m + 1)) n
    let T2 := (binom m m : A) * fpsMul (fpsPow f (m + 1)) (fpsPow g 0) n
    let S1 := sumRange m (fun k => (binom m k : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n)
    let S2 := sumRange m (fun k => (binom m (k + 1) : A) * fpsMul (fpsPow f (k + 1)) (fpsPow g (m - k)) n)
    change (S1 + T2) + (T1 + S2) = T1 + (S1 + S2) + T2
    calc
      (S1 + T2) + (T1 + S2) = (T1 + S2) + (S1 + T2) := add_comm _ _
      _ = T1 + (S2 + S1) + T2 := by rw [add_assoc, ← add_assoc S2 S1 T2, ← add_assoc]
      _ = T1 + (S1 + S2) + T2 := by rw [add_comm S2 S1]

private lemma congMod_fpsPow_add {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) (f g : FPS A) (n : Nat) :
    CongMod π (fpsPow (fpsAdd f g) q n) (fpsPow f q n + fpsPow g q n) := by
  rcases hLT with ⟨hq, _, _, hbin, _⟩
  rw [fpsPow_add_binom]
  have hqshift :
      sumRange q (fun k => (binom q k : A) * fpsMul (fpsPow f k) (fpsPow g (q - k)) n) =
        (binom q 0 : A) * fpsMul (fpsPow f 0) (fpsPow g q) n +
        sumRange (q - 1) (fun j =>
          (binom q (j + 1) : A) * fpsMul (fpsPow f (j + 1)) (fpsPow g (q - (j + 1))) n) := by
    have hqeq : q = (q - 1) + 1 := by omega
    have hs := sumRange_succ_shift (q - 1) (fun k =>
      (binom q k : A) * fpsMul (fpsPow f k) (fpsPow g (q - k)) n)
    rw [← hqeq] at hs
    have h0 : q - 0 = q := by omega
    rw [h0] at hs
    exact hs
  have hsplit :
      sumRange (q + 1) (fun k =>
          (binom q k : A) * fpsMul (fpsPow f k) (fpsPow g (q - k)) n) =
        fpsPow g q n +
        sumRange (q - 1) (fun j =>
          (binom q (j + 1) : A) * fpsMul (fpsPow f (j + 1)) (fpsPow g (q - (j + 1))) n) +
        fpsPow f q n := by
    calc
      sumRange (q + 1) (fun k =>
          (binom q k : A) * fpsMul (fpsPow f k) (fpsPow g (q - k)) n)
          = sumRange q (fun k =>
              (binom q k : A) * fpsMul (fpsPow f k) (fpsPow g (q - k)) n) +
            (binom q q : A) * fpsMul (fpsPow f q) (fpsPow g 0) n := by
            simp only [sumRange]
            have : q - q = 0 := by omega
            rw [this]
      _ = ((binom q 0 : A) * fpsMul (fpsPow f 0) (fpsPow g q) n +
            sumRange (q - 1) (fun j =>
              (binom q (j + 1) : A) * fpsMul (fpsPow f (j + 1)) (fpsPow g (q - (j + 1))) n)) +
          (binom q q : A) * fpsMul (fpsPow f q) (fpsPow g 0) n := by rw [hqshift]
      _ = fpsPow g q n +
          sumRange (q - 1) (fun j =>
            (binom q (j + 1) : A) * fpsMul (fpsPow f (j + 1)) (fpsPow g (q - (j + 1))) n) +
          fpsPow f q n := by
            rw [binom_zero, binom_self, Nat.cast_one, one_mul, one_mul]
            simp only [fpsPow, fpsMul_one_left, fpsMul_one_right]
  rw [hsplit]
  have hmid :
      CongMod π
        (sumRange (q - 1) (fun j =>
          (binom q (j + 1) : A) * fpsMul (fpsPow f (j + 1)) (fpsPow g (q - (j + 1))) n)) 0 := by
    rw [← sumRange_eq_zero (n := q - 1) (f := fun _ => (0 : A)) (fun _ _ => rfl)]
    refine congMod_sumRange (fun j hj => ?_)
    rcases hbin (j + 1) (by omega) (by omega) with ⟨t, ht⟩
    refine ⟨t * fpsMul (fpsPow f (j + 1)) (fpsPow g (q - (j + 1))) n, ?_⟩
    rw [ring_sub_zero, ht, mul_assoc]
  have h1 := congMod_add (congMod_add (congMod_refl π (fpsPow g q n)) hmid)
    (congMod_refl π (fpsPow f q n))
  rw [add_zero, add_comm (fpsPow g q n) (fpsPow f q n)] at h1
  exact h1

private def fpsMonom {A : Type} [CommRing A] (c : A) (m : Nat) : FPS A :=
  fun n => if n = m then c else 0

private lemma fpsPow_fpsMonom {A : Type} [CommRing A] (c : A) (m k n : Nat) :
    fpsPow (fpsMonom c m) k n = if n = k * m then c ^ k else 0 := by
  induction k generalizing n with
  | zero =>
    simp [fpsPow, fpsOne]
  | succ k ih =>
    simp only [fpsPow, fpsMul]
    by_cases hn : n = (k + 1) * m
    · rw [hn, if_pos rfl]
      have hkm_lt : k * m < (k + 1) * m + 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [sumRange_single (k := k * m) hkm_lt]
      · have hsub : (k + 1) * m - k * m = m := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [ih, if_pos rfl, fpsMonom, if_pos hsub, pow_succ]
      · intro i _ hne
        rw [ih, if_neg hne, zero_mul]
    · rw [if_neg hn]
      refine sumRange_eq_zero (fun i _ => ?_)
      by_cases hi : i = k * m
      · rw [hi]
        have hsub : n - k * m ≠ m := by
          intro heq
          apply hn
          rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [fpsMonom, if_neg hsub, mul_zero]
      · rw [ih, if_neg hi, zero_mul]

private def fpsTrunc {A : Type} [CommRing A] (f : FPS A) : Nat → FPS A
  | 0 => fpsZero
  | d + 1 => fpsAdd (fpsTrunc f d) (fpsMonom (f d) d)

private lemma fpsTrunc_eq {A : Type} [CommRing A] (f : FPS A) (d n : Nat) :
    fpsTrunc f d n = if n < d then f n else 0 := by
  induction d with
  | zero => simp [fpsTrunc, fpsZero]
  | succ d ih =>
    simp only [fpsTrunc, fpsAdd, fpsMonom, ih]
    by_cases hnd : n = d
    · rw [hnd]; simp
    · by_cases hlt : n < d
      · have hlt' : n < d + 1 := by omega
        simp [hlt, hlt', hnd]
      · have hlt' : ¬ (n < d + 1) := by omega
        simp [hlt, hlt', hnd]

private lemma congMod_fpsPow_q {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) (h : FPS A) (n : Nat) :
    CongMod π (fpsPow h q n) (sumRange (n + 1) (fun m => if n = q * m then h m else 0)) := by
  have heq : fpsPow h q n = fpsPow (fpsTrunc h (n + 1)) q n := by
    refine fpsPow_congr_lt n (fun m hm => ?_) q n (Nat.le_refl n)
    rw [fpsTrunc_eq, if_pos (by omega)]
  rw [heq]
  have hgen : ∀ d : Nat,
      CongMod π (fpsPow (fpsTrunc h d) q n)
        (sumRange d (fun m => if n = q * m then h m else 0)) := by
    intro d
    induction d with
    | zero =>
      simp only [fpsTrunc, sumRange]
      rw [fpsPow_fpsZero (by have := hLT.1; omega)]
      exact congMod_refl π 0
    | succ d ih =>
      simp only [fpsTrunc, sumRange]
      have h1 := congMod_fpsPow_add hLT (fpsTrunc h d) (fpsMonom (h d) d) n
      have h2 : CongMod π (fpsPow (fpsMonom (h d) d) q n) (if n = q * d then h d else 0) := by
        rw [fpsPow_fpsMonom]
        by_cases hnd : n = q * d
        · rw [if_pos hnd, if_pos hnd]
          exact hLT.2.2.2.2 (h d)
        · rw [if_neg hnd, if_neg hnd]
          exact congMod_refl π 0
      exact congMod_trans h1 (congMod_add ih h2)
  exact hgen (n + 1)

private lemma congMod_fpsMul {A : Type} [CommRing A] {π : A} {f1 g1 f2 g2 : FPS A}
    (hf : ∀ n, CongMod π (f1 n) (g1 n)) (hg : ∀ n, CongMod π (f2 n) (g2 n)) (n : Nat) :
    CongMod π (fpsMul f1 f2 n) (fpsMul g1 g2 n) := by
  simp only [fpsMul]
  exact congMod_sumRange (fun i _ => congMod_mul (hf i) (hg (n - i)))

private lemma congMod_fpsPow {A : Type} [CommRing A] {π : A} {f g : FPS A}
    (hfg : ∀ n, CongMod π (f n) (g n)) (k n : Nat) :
    CongMod π (fpsPow f k n) (fpsPow g k n) := by
  induction k generalizing n with
  | zero => exact congMod_refl π _
  | succ k ih =>
    simp only [fpsPow]
    exact congMod_fpsMul (fun m => ih m) hfg n

private lemma congMod_fpsComp_lt {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g)
    (h : FPS A) (hh0 : h 0 = 0) (n : Nat) :
    CongMod π (fpsComp f h n) (fpsComp h g n) := by
  have hLHS : CongMod π (fpsComp f h n) (fpsPow h q n) := by
    simp only [fpsComp]
    have h1 : CongMod π (sumRange (n + 1) (fun k => f k * fpsPow h k n))
        (sumRange (n + 1) (fun k => (if k = q then 1 else 0) * fpsPow h k n)) :=
      congMod_sumRange (fun k _ => congMod_mul (hf.2.2 k) (congMod_refl π _))
    refine congMod_trans h1 ?_
    by_cases hqn : q ≤ n
    · rw [sumRange_single (k := q) (by omega)]
      · simp [congMod_refl]
      · intro k _ hne; simp [hne]
    · rw [sumRange_eq_zero (fun k hk => by
        have hne : k ≠ q := by omega
        simp [hne])]
      rw [fpsPow_zero_of_lt hh0 q n (by omega)]
      exact congMod_refl π 0
  have hRHS : CongMod π (fpsComp h g n)
      (sumRange (n + 1) (fun m => if n = q * m then h m else 0)) := by
    simp only [fpsComp]
    have hgX : ∀ k, CongMod π (g k) (fpsMonom (1 : A) q k) := fun k => hg.2.2 k
    refine congMod_sumRange (fun m _ => ?_)
    have hpow := congMod_fpsPow hgX m n
    have hmul := congMod_mul (congMod_refl π (h m)) hpow
    rw [fpsPow_fpsMonom] at hmul
    have hone : (1 : A) ^ m = 1 := one_pow m
    rw [hone] at hmul
    by_cases hnm : n = m * q
    · have hnm' : n = q * m := by rw [Nat.mul_comm]; exact hnm
      rw [if_pos hnm, mul_one] at hmul
      rw [if_pos hnm']
      exact hmul
    · have hnm' : n ≠ q * m := by rw [Nat.mul_comm]; exact hnm
      rw [if_neg hnm, mul_zero] at hmul
      rw [if_neg hnm']
      exact hmul
  exact congMod_trans hLHS (congMod_trans (congMod_fpsPow_q hLT h n) (congMod_symm hRHS))

/-!
## Section 5: Univariate Lubin–Tate Fundamental Theorem
-/

private lemma univ_step_decomp {A : Type} [CommRing A] {π : A} {q : Nat}
    {f g : FPS A} (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g)
    (h : FPS A) (hh0 : h 0 = 0) {n : Nat} (hn : 2 ≤ n) :
    let hprev : FPS A := fun k => if k < n then h k else 0
    fpsComp h g n - fpsComp f h n =
      (π ^ n - π) * h n + (fpsComp hprev g n - fpsComp f hprev n) := by
  intro hprev
  have hp0 : hprev 0 = 0 := by simp [hprev, show (0 : Nat) < n by omega, hh0]
  have hR : fpsComp h g n = h n * π ^ n + fpsComp hprev g n := by
    simp only [fpsComp, sumRange]
    have hsum : sumRange n (fun k => h k * fpsPow g k n) =
        sumRange n (fun k => hprev k * fpsPow g k n) :=
      sumRange_congr (fun k hk => by simp [hprev, hk])
    have hlast : hprev n * fpsPow g n n = 0 := by simp [hprev]
    rw [hsum, hlast, add_zero, fpsPow_diag hg.1 n, hg.2.1, add_comm]
  have hL : fpsComp f h n = π * h n + fpsComp f hprev n := by
    simp only [fpsComp]
    have hq_split : ∀ (u : FPS A), u 0 = 0 →
        sumRange (n + 1) (fun k => f k * fpsPow u k n) =
          π * u n + sumRange (n - 1) (fun j => f (j + 2) * fpsPow u (j + 2) n) := by
      intro u _
      have hn2 : n + 1 = ((n - 1) + 1) + 1 := by omega
      rw [hn2, sumRange_succ_shift, sumRange_succ_shift]
      rw [hf.1, zero_mul, zero_add, hf.2.1]
      have hp1 : fpsPow u 1 n = u n := by simp [fpsPow, fpsMul_one_left]
      rw [hp1]
    rw [hq_split h hh0, hq_split hprev hp0]
    have hprevn : hprev n = 0 := by simp [hprev]
    rw [hprevn, mul_zero, zero_add]
    congr 1
    refine sumRange_congr (fun j _ => ?_)
    congr 1
    exact fpsPow_congr_strict_lt hh0 hp0 (fun m hm => by simp [hprev, hm]) (by omega)
  rw [hR, hL, mul_comm (h n) (π ^ n)]
  simp only [sub_eq_add_neg, add_mul, neg_mul, ring_neg_add]
  rw [add_assoc, add_assoc]
  congr 1
  rw [← add_assoc, add_comm (fpsComp hprev g n), add_assoc]

private lemma lt_cancel_coeff {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {n : Nat} (hn : 2 ≤ n) {x : A}
    (hx : (π ^ n - π) * x = 0) : x = 0 := by
  have hpow : π ^ n = π * π ^ (n - 1) := ring_pow_split π (by omega)
  have hfac : (π ^ n - π) * x = π * ((π ^ (n - 1) - 1) * x) := by
    rw [hpow, ← mul_assoc]
    simp only [sub_mul, mul_sub, mul_one, mul_assoc]
  rw [hfac] at hx
  have hx1 : (π ^ (n - 1) - 1) * x = 0 := hLT.2.1 _ hx
  rcases hLT.2.2.1 (n - 1) (by omega) with ⟨u, hu⟩
  calc
    x = 1 * x := (one_mul x).symm
    _ = ((π ^ (n - 1) - 1) * u) * x := by rw [hu]
    _ = u * ((π ^ (n - 1) - 1) * x) := by rw [mul_comm (π ^ (n - 1) - 1) u, mul_assoc]
    _ = u * 0 := by rw [hx1]
    _ = 0 := mul_zero u

private lemma lt_solve_step {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {n : Nat} (hn : 2 ≤ n) {r s : A}
    (hcong : CongMod π r s) :
    let u := Classical.choose (hLT.2.2.1 (n - 1) (by omega))
    let t := Classical.choose (congMod_symm hcong)
    (π ^ n - π) * (-(u * t)) + (s - r) = 0 := by
  intro u t
  have hu : (π ^ (n - 1) - 1) * u = 1 := Classical.choose_spec (hLT.2.2.1 (n - 1) (by omega))
  have ht : s - r = π * t := Classical.choose_spec (congMod_symm hcong)
  have hpow : π ^ n = π * π ^ (n - 1) := ring_pow_split π (by omega)
  have hfac : π ^ n - π = π * (π ^ (n - 1) - 1) := by
    rw [hpow, mul_sub, mul_one]
  rw [ht, hfac, mul_neg, mul_assoc, ← mul_assoc (π ^ (n - 1) - 1) u t, hu, one_mul,
      neg_add_cancel]

private lemma univ_lt_unique {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g)
    {h1 h2 : FPS A} (h10 : h1 0 = 0) (h20 : h2 0 = 0) (h11 : h1 1 = h2 1)
    (heq1 : fpsComp f h1 = fpsComp h1 g) (heq2 : fpsComp f h2 = fpsComp h2 g) :
    h1 = h2 := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [h10, h20]
    | 1 => exact h11
    | n + 2 =>
      have hd1 := univ_step_decomp hf hg h1 h10 (n := n + 2) (by omega)
      have hd2 := univ_step_decomp hf hg h2 h20 (n := n + 2) (by omega)
      have hprev_eq : (fun k => if k < n + 2 then h1 k else 0) =
          (fun k => if k < n + 2 then h2 k else 0) := by
        funext k
        by_cases hk : k < n + 2
        · simp [hk, ih k hk]
        · simp [hk]
      have hz1 : fpsComp h1 g (n + 2) - fpsComp f h1 (n + 2) = 0 := by
        rw [heq1, sub_self]
      have hz2 : fpsComp h2 g (n + 2) - fpsComp f h2 (n + 2) = 0 := by
        rw [heq2, sub_self]
      rw [hz1] at hd1
      rw [hz2, ← hprev_eq] at hd2
      have hdiff : (π ^ (n + 2) - π) * (h1 (n + 2) - h2 (n + 2)) = 0 := by
        rw [mul_sub]
        have h1' : (π ^ (n + 2) - π) * h1 (n + 2) =
            -(fpsComp (fun k => if k < n + 2 then h1 k else 0) g (n + 2) -
              fpsComp f (fun k => if k < n + 2 then h1 k else 0) (n + 2)) :=
          eq_neg_of_add_eq_zero_left hd1.symm
        have h2' : (π ^ (n + 2) - π) * h2 (n + 2) =
            -(fpsComp (fun k => if k < n + 2 then h1 k else 0) g (n + 2) -
              fpsComp f (fun k => if k < n + 2 then h1 k else 0) (n + 2)) :=
          eq_neg_of_add_eq_zero_left hd2.symm
        rw [h1', h2', sub_self]
      exact ring_sub_eq_zero (lt_cancel_coeff hLT (by omega) hdiff)

private noncomputable def univLTBuild {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (a : A) :
    FPS A :=
  Nat.strongRec (fun n rec =>
    match n with
    | 0 => 0
    | 1 => a
    | n + 2 =>
      let hprev : FPS A := fun k => if hk : 0 < k ∧ k < n + 2 then rec k hk.2 else 0
      let hp0 : hprev 0 = 0 := by simp [hprev]
      let hcong := congMod_fpsComp_lt hLT hf hg hprev hp0 (n + 2)
      let u := Classical.choose (hLT.2.2.1 (n + 1) (by omega))
      let t := Classical.choose (congMod_symm hcong)
      Neg.neg (u * t))

private lemma univLTBuild_zero {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (a : A) :
    univLTBuild hLT hf hg a 0 = 0 := by
  unfold univLTBuild
  rw [Nat.strongRec]

private lemma univLTBuild_one {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (a : A) :
    univLTBuild hLT hf hg a 1 = a := by
  unfold univLTBuild
  rw [Nat.strongRec]

private lemma univLTBuild_comm {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (a : A) :
    fpsComp f (univLTBuild hLT hf hg a) = fpsComp (univLTBuild hLT hf hg a) g := by
  let h := univLTBuild hLT hf hg a
  have hh0 : h 0 = 0 := univLTBuild_zero hLT hf hg a
  have hh1 : h 1 = a := univLTBuild_one hLT hf hg a
  funext n
  match n with
  | 0 =>
    change fpsComp f h 0 = fpsComp h g 0
    rw [fpsComp_at_zero, fpsComp_at_zero, hf.1, hh0]
  | 1 =>
    change fpsComp f h 1 = fpsComp h g 1
    rw [fpsComp_at_one f h hh0, fpsComp_at_one h g hg.1, hf.2.1, hg.2.1, hh1, mul_comm]
  | n + 2 =>
    change fpsComp f h (n + 2) = fpsComp h g (n + 2)
    have hd := univ_step_decomp hf hg h hh0 (n := n + 2) (by omega)
    have hprev_eq : (fun k => if k < n + 2 then h k else 0) =
        (fun k => if hk : 0 < k ∧ k < n + 2 then h k else 0) := by
      funext k
      by_cases hk0 : k = 0
      · rw [hk0]; simp [hh0]
      · by_cases hk : k < n + 2
        · have hkpos : 0 < k := by omega
          simp [hk, hkpos]
        · simp [hk]
    have hval : h (n + 2) =
        let hprev : FPS A := fun k => if hk : 0 < k ∧ k < n + 2 then h k else 0
        let hp0 : hprev 0 = 0 := by simp [hprev]
        let hcong := congMod_fpsComp_lt hLT hf hg hprev hp0 (n + 2)
        let u := Classical.choose (hLT.2.2.1 (n + 1) (by omega))
        let t := Classical.choose (congMod_symm hcong)
        Neg.neg (u * t) := by
      change univLTBuild hLT hf hg a (n + 2) = _
      unfold univLTBuild
      rw [Nat.strongRec]
      rfl
    have hzero : fpsComp h g (n + 2) - fpsComp f h (n + 2) = 0 := by
      rw [hd, hprev_eq, hval]
      let hprev : FPS A := fun k => if hk : 0 < k ∧ k < n + 2 then h k else 0
      let hp0 : hprev 0 = 0 := by simp [hprev]
      exact lt_solve_step hLT (n := n + 2) (by omega) (congMod_fpsComp_lt hLT hf hg hprev hp0 (n + 2))
    exact (ring_sub_eq_zero hzero).symm

private lemma univ_lt_exists_unique {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f g : FPS A}
    (hf : IsLubinTateSeries π q f) (hg : IsLubinTateSeries π q g) (a : A) :
    ∃ h : FPS A, h 0 = 0 ∧ h 1 = a ∧ fpsComp f h = fpsComp h g ∧
      ∀ h' : FPS A, h' 0 = 0 → h' 1 = a → fpsComp f h' = fpsComp h' g → h' = h := by
  refine ⟨univLTBuild hLT hf hg a, univLTBuild_zero hLT hf hg a, univLTBuild_one hLT hf hg a,
    univLTBuild_comm hLT hf hg a, fun h' h'0 h'1 h'c => ?_⟩
  exact univ_lt_unique hLT hf hg h'0 (univLTBuild_zero hLT hf hg a)
    (by rw [h'1, univLTBuild_one]) h'c (univLTBuild_comm hLT hf hg a)

/-!
## Section 6: Bivariate Formal Power Series Algebra
-/

private def fps2Add {A : Type} [CommRing A] (F G : FPS2 A) : FPS2 A :=
  fun i j => F i j + G i j

private def fps2Zero {A : Type} [CommRing A] : FPS2 A :=
  fun _ _ => 0

private lemma fps2Mul_comm {A : Type} [CommRing A] (F G : FPS2 A) :
    fps2Mul F G = fps2Mul G F := by
  funext i j
  simp only [fps2Mul]
  rw [sumRange_anti]
  refine sumRange_congr (fun i1 hi1 => ?_)
  rw [sumRange_anti]
  refine sumRange_congr (fun j1 hj1 => ?_)
  have hi' : i - (i - i1) = i1 := by omega
  have hj' : j - (j - j1) = j1 := by omega
  rw [hi', hj', mul_comm]

private lemma fps2Mul_assoc {A : Type} [CommRing A] (F G H : FPS2 A) :
    fps2Mul (fps2Mul F G) H = fps2Mul F (fps2Mul G H) := by
  funext i j
  simp only [fps2Mul]
  calc
    sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
        sumRange (i1 + 1) (fun a => sumRange (j1 + 1) (fun b => F a b * G (i1 - a) (j1 - b))) *
          H (i - i1) (j - j1)))
        = sumRange (i + 1) (fun i1 => sumRange (i1 + 1) (fun a =>
            sumRange (j + 1) (fun j1 => sumRange (j1 + 1) (fun b =>
              F a b * G (i1 - a) (j1 - b) * H (i - i1) (j - j1))))) := by
          refine sumRange_congr (fun i1 _ => ?_)
          rw [← sumRange_comm]
          refine sumRange_congr (fun j1 _ => ?_)
          rw [sumRange_mul]
          refine sumRange_congr (fun a _ => sumRange_mul (j1 + 1) _ _)
    _ = sumRange (i + 1) (fun a => sumRange (i - a + 1) (fun c =>
          sumRange (j + 1) (fun b => sumRange (j - b + 1) (fun d =>
            F a b * G c d * H (i - (a + c)) (j - (b + d)))))) := by
          have hti := sumRange_triangle i (fun a c =>
            sumRange (j + 1) (fun b => sumRange (j - b + 1) (fun d =>
              F a b * G c d * H (i - (a + c)) (j - (b + d)))))
          rw [← hti]
          refine sumRange_congr (fun i1 _ => sumRange_congr (fun a ha => ?_))
          have htj := sumRange_triangle j (fun b d =>
            F a b * G (i1 - a) d * H (i - i1) (j - (b + d)))
          have hiEq : a + (i1 - a) = i1 := by omega
          rw [hiEq, ← htj]
          refine sumRange_congr (fun j1 _ => sumRange_congr (fun b hb => ?_))
          have hjEq : b + (j1 - b) = j1 := by omega
          rw [hjEq]
    _ = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
          F a b * sumRange (i - a + 1) (fun c => sumRange (j - b + 1) (fun d =>
            G c d * H (i - a - c) (j - b - d))))) := by
          refine sumRange_congr (fun a _ => ?_)
          rw [sumRange_comm]
          refine sumRange_congr (fun b _ => ?_)
          rw [mul_sumRange]
          refine sumRange_congr (fun c _ => ?_)
          rw [mul_sumRange]
          refine sumRange_congr (fun d _ => ?_)
          have hi' : i - (a + c) = i - a - c := by omega
          have hj' : j - (b + d) = j - b - d := by omega
          rw [hi', hj', mul_assoc]

private lemma fps2Mul_one_left {A : Type} [CommRing A] (F : FPS2 A) :
    fps2Mul fps2One F = F := by
  funext i j
  simp only [fps2Mul]
  rw [sumRange_single (k := 0) (by omega)]
  · rw [sumRange_single (k := 0) (by omega)]
    · simp [fps2One]
    · intro j1 _ hne; simp [fps2One, hne]
  · intro i1 _ hne
    exact sumRange_eq_zero (fun j1 _ => by simp [fps2One, hne])

private lemma fps2Mul_one_right {A : Type} [CommRing A] (F : FPS2 A) :
    fps2Mul F fps2One = F := by
  rw [fps2Mul_comm, fps2Mul_one_left]

private lemma fps2Mul_zero_left {A : Type} [CommRing A] (F : FPS2 A) :
    fps2Mul fps2Zero F = fps2Zero := by
  funext i j
  simp only [fps2Mul, fps2Zero]
  exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => zero_mul _))

private lemma fps2Mul_add_left {A : Type} [CommRing A] (F G H : FPS2 A) :
    fps2Mul (fps2Add F G) H = fps2Add (fps2Mul F H) (fps2Mul G H) := by
  funext i j
  simp only [fps2Mul, fps2Add, ← sumRange_add]
  refine sumRange_congr (fun i1 _ => ?_)
  refine sumRange_congr (fun j1 _ => add_mul _ _ _)

private lemma fps2Mul_add_right {A : Type} [CommRing A] (F G H : FPS2 A) :
    fps2Mul F (fps2Add G H) = fps2Add (fps2Mul F G) (fps2Mul F H) := by
  rw [fps2Mul_comm, fps2Mul_add_left, fps2Mul_comm G F, fps2Mul_comm H F]

private lemma fps2Pow_add {A : Type} [CommRing A] (F : FPS2 A) (a b : Nat) :
    fps2Pow F (a + b) = fps2Mul (fps2Pow F a) (fps2Pow F b) := by
  induction b with
  | zero => simp [fps2Pow, fps2Mul_one_right]
  | succ b ih =>
    change fps2Mul (fps2Pow F (a + b)) F = fps2Mul (fps2Pow F a) (fps2Mul (fps2Pow F b) F)
    rw [ih, fps2Mul_assoc]

private lemma fps2Pow_fps2Zero {A : Type} [CommRing A] {k : Nat} (hk : 1 ≤ k) :
    fps2Pow (fps2Zero (A := A)) k = fps2Zero := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [fps2Pow]
    rw [fps2Mul_comm, fps2Mul_zero_left]

private lemma fps2Pow_zero_of_lt {A : Type} [CommRing A] {F : FPS2 A} (hF0 : F 0 0 = 0)
    (k i j : Nat) (h : i + j < k) : fps2Pow F k i j = 0 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    simp only [fps2Pow, fps2Mul]
    refine sumRange_eq_zero (fun i1 hi1 => sumRange_eq_zero (fun j1 hj1 => ?_))
    by_cases hfull : i1 = i ∧ j1 = j
    · rw [hfull.1, hfull.2]
      have hi0 : i - i = 0 := by omega
      have hj0 : j - j = 0 := by omega
      rw [hi0, hj0, hF0, mul_zero]
    · have hlt : i1 + j1 < k := by omega
      rw [ih i1 j1 hlt, zero_mul]

private lemma fps2Pow_congr_box {A : Type} [CommRing A] {F G : FPS2 A} (m n : Nat)
    (h : ∀ a b, a ≤ m → b ≤ n → F a b = G a b) (k : Nat) :
    ∀ i j, i ≤ m → j ≤ n → fps2Pow F k i j = fps2Pow G k i j := by
  induction k with
  | zero => intro i j _ _; rfl
  | succ k ih =>
    intro i j hi hj
    simp only [fps2Pow, fps2Mul]
    refine sumRange_congr (fun i1 hi1 => sumRange_congr (fun j1 hj1 => ?_))
    rw [ih i1 j1 (by omega) (by omega), h (i - i1) (j - j1) (by omega) (by omega)]

private lemma fps2Pow_congr_deg {A : Type} [CommRing A] {F G : FPS2 A} (d : Nat)
    (h : ∀ a b, a + b ≤ d → F a b = G a b) (k : Nat) :
    ∀ i j, i + j ≤ d → fps2Pow F k i j = fps2Pow G k i j := by
  induction k with
  | zero => intro i j _; rfl
  | succ k ih =>
    intro i j hij
    simp only [fps2Pow, fps2Mul]
    refine sumRange_congr (fun i1 hi1 => sumRange_congr (fun j1 hj1 => ?_))
    rw [ih i1 j1 (by omega), h (i - i1) (j - j1) (by omega)]

private lemma fps2Pow_congr_strict_deg {A : Type} [CommRing A] {F G : FPS2 A}
    (hF0 : F 0 0 = 0) (hG0 : G 0 0 = 0) {i j : Nat}
    (h : ∀ a b, a + b < i + j → F a b = G a b) {k : Nat} (hk : 2 ≤ k) :
    fps2Pow F k i j = fps2Pow G k i j := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [fps2Pow, fps2Mul]
    refine sumRange_congr (fun i1 hi1 => sumRange_congr (fun j1 hj1 => ?_))
    by_cases h0 : i1 + j1 = 0
    · rw [fps2Pow_zero_of_lt hF0 k i1 j1 (by omega),
          fps2Pow_zero_of_lt hG0 k i1 j1 (by omega), zero_mul, zero_mul]
    · by_cases hfull : i1 = i ∧ j1 = j
      · rw [hfull.1, hfull.2]
        have hi0 : i - i = 0 := by omega
        have hj0 : j - j = 0 := by omega
        rw [hi0, hj0, hF0, hG0, mul_zero, mul_zero]
      · have hlt2 : (i - i1) + (j - j1) < i + j := by omega
        have hpow := fps2Pow_congr_deg (i + j - 1) (fun a b hab => h a b (by omega))
          k i1 j1 (by omega)
        rw [hpow, h (i - i1) (j - j1) hlt2]

private lemma fps2Pow_transpose {A : Type} [CommRing A] (F : FPS2 A) (k i j : Nat) :
    fps2Pow (fun a b => F b a) k i j = fps2Pow F k j i := by
  induction k generalizing i j with
  | zero =>
    simp only [fps2Pow, fps2One]
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (j = 0 ∧ i = 0) := by omega
      simp [h, h']
  | succ k ih =>
    simp only [fps2Pow, fps2Mul]
    rw [sumRange_comm]
    refine sumRange_congr (fun j1 _ => sumRange_congr (fun i1 _ => ?_))
    rw [ih i1 j1]

private lemma fpsComp2_at_zero {A : Type} [CommRing A] (f : FPS A) (F : FPS2 A) :
    fpsComp2 f F 0 0 = f 0 := by
  simp [fpsComp2, sumRange, fps2Pow, fps2One]

private lemma fpsComp2_at_one_zero {A : Type} [CommRing A] (f : FPS A) (F : FPS2 A) :
    fpsComp2 f F 1 0 = f 1 * F 1 0 := by
  have hp0 : fps2Pow F 0 1 0 = 0 := by simp [fps2Pow, fps2One]
  have hp1 : fps2Pow F 1 1 0 = F 1 0 := by simp [fps2Pow, fps2Mul_one_left]
  simp [fpsComp2, sumRange, hp0, hp1]

private lemma fpsComp2_at_zero_one {A : Type} [CommRing A] (f : FPS A) (F : FPS2 A) :
    fpsComp2 f F 0 1 = f 1 * F 0 1 := by
  have hp0 : fps2Pow F 0 0 1 = 0 := by simp [fps2Pow, fps2One]
  have hp1 : fps2Pow F 1 0 1 = F 0 1 := by simp [fps2Pow, fps2Mul_one_left]
  simp [fpsComp2, sumRange, hp0, hp1]

private lemma fps2PreComp_at_zero {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A) :
    fps2PreComp F g1 g2 0 0 = F 0 0 := by
  simp [fps2PreComp, sumRange, fpsPow, fpsOne]

private lemma fps2PreComp_at_one_zero {A : Type} [CommRing A] (F : FPS2 A)
    (g1 g2 : FPS A) (hg1 : g1 0 = 0) :
    fps2PreComp F g1 g2 1 0 = F 1 0 * g1 1 := by
  have hp0 : fpsPow g1 0 1 = 0 := by simp [fpsPow, fpsOne]
  have hp1 : fpsPow g1 1 1 = g1 1 := by simpa using fpsPow_diag hg1 1
  have hq0 : fpsPow g2 0 0 = 1 := by simp [fpsPow, fpsOne]
  simp [fps2PreComp, sumRange, hp0, hp1, hq0]

private lemma fps2PreComp_at_zero_one {A : Type} [CommRing A] (F : FPS2 A)
    (g1 g2 : FPS A) (hg2 : g2 0 = 0) :
    fps2PreComp F g1 g2 0 1 = F 0 1 * g2 1 := by
  have hp0 : fpsPow g1 0 0 = 1 := by simp [fpsPow, fpsOne]
  have hq0 : fpsPow g2 0 1 = 0 := by simp [fpsPow, fpsOne]
  have hq1 : fpsPow g2 1 1 = g2 1 := by simpa using fpsPow_diag hg2 1
  simp [fps2PreComp, sumRange, hp0, hq0, hq1]

private lemma fps2Diag_at_zero {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A) :
    fps2Diag F g1 g2 0 = F 0 0 := by
  simp [fps2Diag, sumRange, fpsPow, fpsMul, fpsOne]

private lemma fps2Diag_at_one {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A)
    (hF0 : F 0 0 = 0) (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) :
    fps2Diag F g1 g2 1 = F 1 0 * g1 1 + F 0 1 * g2 1 := by
  have h10 : fpsMul (fpsPow g1 1) (fpsPow g2 0) 1 = g1 1 := by
    simp [fpsPow, fpsMul_one_left, fpsMul_one_right]
  have h01 : fpsMul (fpsPow g1 0) (fpsPow g2 1) 1 = g2 1 := by
    simp [fpsPow, fpsMul_one_left]
  have h11 : fpsMul (fpsPow g1 1) (fpsPow g2 1) 1 = 0 := by
    simp [fpsPow, fpsMul, sumRange, hg1, hg2]
  simp only [fps2Diag, sumRange, hF0, h10, h01, h11, zero_mul, mul_zero, zero_add, add_zero]
  exact add_comm _ _

/-!
## Section 7: Composition Associativity & Interchange Laws for `FPS2 A`
-/

private lemma fpsComp2_mul {A : Type} [CommRing A] (f g : FPS A) (F : FPS2 A) (hF0 : F 0 0 = 0) :
    fpsComp2 (fpsMul f g) F = fps2Mul (fpsComp2 f F) (fpsComp2 g F) := by
  funext i j
  simp only [fpsComp2, fpsMul, fps2Mul]
  let d := i + j
  have hLHS :
      sumRange (d + 1) (fun k => sumRange (k + 1) (fun a => f a * g (k - a)) * fps2Pow F k i j) =
        sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
          f a * g b * fps2Mul (fps2Pow F a) (fps2Pow F b) i j)) := by
    calc
      sumRange (d + 1) (fun k => sumRange (k + 1) (fun a => f a * g (k - a)) * fps2Pow F k i j)
          = sumRange (d + 1) (fun k => sumRange (k + 1) (fun a => f a * g (k - a) * fps2Pow F k i j)) := by
            refine sumRange_congr (fun k _ => sumRange_mul (k + 1) _ _)
      _ = sumRange (d + 1) (fun a => sumRange (d - a + 1) (fun b => f a * g b * fps2Pow F (a + b) i j)) := by
            have htri := sumRange_triangle d (fun a b => f a * g b * fps2Pow F (a + b) i j)
            rw [← htri]
            refine sumRange_congr (fun k _ => sumRange_congr (fun a ha => ?_))
            have : a + (k - a) = k := by omega
            rw [this]
      _ = sumRange (d + 1) (fun a => sumRange (d + 1) (fun b => f a * g b * fps2Pow F (a + b) i j)) := by
            refine sumRange_congr (fun a ha => ?_)
            symm
            refine sumRange_extend (by omega) (fun b hb1 _ => ?_)
            rw [fps2Pow_zero_of_lt hF0 (a + b) i j (by omega), mul_zero]
      _ = sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
            f a * g b * fps2Mul (fps2Pow F a) (fps2Pow F b) i j)) := by
            refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
            rw [fps2Pow_add]
  have hRHS :
      sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
        sumRange (i1 + j1 + 1) (fun a => f a * fps2Pow F a i1 j1) *
        sumRange ((i - i1) + (j - j1) + 1) (fun b => g b * fps2Pow F b (i - i1) (j - j1)))) =
      sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
        f a * g b * fps2Mul (fps2Pow F a) (fps2Pow F b) i j)) := by
    calc
      sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
          sumRange (i1 + j1 + 1) (fun a => f a * fps2Pow F a i1 j1) *
          sumRange ((i - i1) + (j - j1) + 1) (fun b => g b * fps2Pow F b (i - i1) (j - j1))))
          = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
              sumRange (d + 1) (fun a => f a * fps2Pow F a i1 j1) *
              sumRange (d + 1) (fun b => g b * fps2Pow F b (i - i1) (j - j1)))) := by
            refine sumRange_congr (fun i1 hi1 => sumRange_congr (fun j1 hj1 => ?_))
            have h1 : sumRange (d + 1) (fun a => f a * fps2Pow F a i1 j1) =
                sumRange (i1 + j1 + 1) (fun a => f a * fps2Pow F a i1 j1) :=
              sumRange_extend (by omega) (fun a ha1 _ => by
                rw [fps2Pow_zero_of_lt hF0 a i1 j1 (by omega), mul_zero])
            have h2 : sumRange (d + 1) (fun b => g b * fps2Pow F b (i - i1) (j - j1)) =
                sumRange ((i - i1) + (j - j1) + 1) (fun b => g b * fps2Pow F b (i - i1) (j - j1)) :=
              sumRange_extend (by omega) (fun b hb1 _ => by
                rw [fps2Pow_zero_of_lt hF0 b (i - i1) (j - j1) (by omega), mul_zero])
            rw [h1, h2]
      _ = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
            sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
              f a * g b * (fps2Pow F a i1 j1 * fps2Pow F b (i - i1) (j - j1)))))) := by
            refine sumRange_congr (fun i1 _ => sumRange_congr (fun j1 _ => ?_))
            rw [sumRange_mul]
            refine sumRange_congr (fun a _ => ?_)
            rw [mul_sumRange]
            refine sumRange_congr (fun b _ => ?_)
            rw [mul_assoc, mul_assoc]
            congr 1
            rw [← mul_assoc, mul_comm (fps2Pow F a i1 j1) (g b), mul_assoc]
      _ = sumRange (i + 1) (fun i1 => sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
            sumRange (j + 1) (fun j1 =>
              f a * g b * (fps2Pow F a i1 j1 * fps2Pow F b (i - i1) (j - j1)))))) := by
            refine sumRange_congr (fun i1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
      _ = sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
            sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
              f a * g b * (fps2Pow F a i1 j1 * fps2Pow F b (i - i1) (j - j1)))))) := by
            rw [sumRange_comm]
            refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
      _ = sumRange (d + 1) (fun a => sumRange (d + 1) (fun b =>
            f a * g b * fps2Mul (fps2Pow F a) (fps2Pow F b) i j)) := by
            refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
            simp only [fps2Mul, ← mul_sumRange]
  exact hLHS.trans hRHS.symm

private lemma fpsComp2_fpsPow {A : Type} [CommRing A] (g : FPS A) (F : FPS2 A)
    (hF0 : F 0 0 = 0) (k : Nat) :
    fpsComp2 (fpsPow g k) F = fps2Pow (fpsComp2 g F) k := by
  induction k with
  | zero =>
    funext i j
    simp only [fpsPow, fpsComp2, fps2Pow]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp [sumRange, fpsOne, fps2One, fps2Pow]
    · rw [sumRange_single (k := 0) (by omega)]
      · simp [fpsOne, fps2Pow, fps2One, h0]
      · intro m _ hne; simp [fpsOne, hne]
  | succ k ih =>
    simp only [fpsPow, fps2Pow]
    rw [fpsComp2_mul _ _ _ hF0, ih]

private lemma fpsComp2_fpsComp2 {A : Type} [CommRing A] (f g : FPS A) (F : FPS2 A)
    (hg0 : g 0 = 0) (hF0 : F 0 0 = 0) :
    fpsComp2 f (fpsComp2 g F) = fpsComp2 (fpsComp f g) F := by
  funext i j
  simp only [fpsComp2, fpsComp]
  let d := i + j
  symm
  change sumRange (d + 1) (fun k => sumRange (k + 1) (fun m => f m * fpsPow g m k) * fps2Pow F k i j) =
    sumRange (d + 1) (fun m => f m * fps2Pow (fpsComp2 g F) m i j)
  calc
    sumRange (d + 1) (fun k => sumRange (k + 1) (fun m => f m * fpsPow g m k) * fps2Pow F k i j)
        = sumRange (d + 1) (fun k =>
            sumRange (d + 1) (fun m => f m * fpsPow g m k) * fps2Pow F k i j) := by
          refine sumRange_congr (fun k hk => ?_)
          congr 1
          symm
          exact sumRange_extend (by omega) (fun m hm1 _ => by
            rw [fpsPow_zero_of_lt hg0 m k (by omega), mul_zero])
    _ = sumRange (d + 1) (fun k =>
          sumRange (d + 1) (fun m => f m * (fpsPow g m k * fps2Pow F k i j))) := by
          refine sumRange_congr (fun k _ => ?_)
          rw [sumRange_mul]
          refine sumRange_congr (fun m _ => mul_assoc _ _ _)
    _ = sumRange (d + 1) (fun m =>
          sumRange (d + 1) (fun k => f m * (fpsPow g m k * fps2Pow F k i j))) :=
          sumRange_comm _ _ _
    _ = sumRange (d + 1) (fun m => f m * fpsComp2 (fpsPow g m) F i j) := by
          refine sumRange_congr (fun m _ => ?_)
          rw [← mul_sumRange]
          rfl
    _ = sumRange (d + 1) (fun m => f m * fps2Pow (fpsComp2 g F) m i j) := by
          refine sumRange_congr (fun m _ => ?_)
          rw [fpsComp2_fpsPow g F hF0 m]

private lemma ring_mul6 {A : Type} [CommRing A] (x1 p1 q1 x2 p2 q2 : A) :
    x1 * p1 * q1 * (x2 * p2 * q2) = x1 * x2 * (p1 * p2) * (q1 * q2) := by
  calc
    x1 * p1 * q1 * (x2 * p2 * q2)
        = (x1 * p1 * (x2 * p2)) * (q1 * q2) := by
          rw [mul_assoc (x1 * p1) q1, ← mul_assoc q1 (x2 * p2) q2,
              mul_comm q1 (x2 * p2), mul_assoc (x2 * p2) q1 q2, ← mul_assoc]
    _ = x1 * x2 * (p1 * p2) * (q1 * q2) := by
          congr 1
          rw [mul_assoc x1 p1, ← mul_assoc p1 x2 p2, mul_comm p1 x2,
              mul_assoc x2 p1 p2, ← mul_assoc]

private lemma fps2PreComp_mul {A : Type} [CommRing A] (F G : FPS2 A) (g1 g2 : FPS A)
    (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) :
    fps2PreComp (fps2Mul F G) g1 g2 = fps2Mul (fps2PreComp F g1 g2) (fps2PreComp G g1 g2) := by
  funext i j
  simp only [fps2PreComp, fps2Mul]
  have hLHS :
      sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
        sumRange (a + 1) (fun a1 => sumRange (b + 1) (fun b1 => F a1 b1 * G (a - a1) (b - b1))) *
          fpsPow g1 a i * fpsPow g2 b j)) =
      sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
        sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
          F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 a1) (fpsPow g1 a2) i *
            fpsMul (fpsPow g2 b1) (fpsPow g2 b2) j)))) := by
    calc
      sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
          sumRange (a + 1) (fun a1 => sumRange (b + 1) (fun b1 => F a1 b1 * G (a - a1) (b - b1))) *
            fpsPow g1 a i * fpsPow g2 b j))
          = sumRange (i + 1) (fun a => sumRange (a + 1) (fun a1 =>
              sumRange (j + 1) (fun b => sumRange (b + 1) (fun b1 =>
                F a1 b1 * G (a - a1) (b - b1) * fpsPow g1 a i * fpsPow g2 b j)))) := by
            refine sumRange_congr (fun a _ => ?_)
            rw [← sumRange_comm]
            refine sumRange_congr (fun b _ => ?_)
            rw [sumRange_mul, sumRange_mul]
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_mul, sumRange_mul]
      _ = sumRange (i + 1) (fun a1 => sumRange (i - a1 + 1) (fun a2 =>
            sumRange (j + 1) (fun b1 => sumRange (j - b1 + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsPow g1 (a1 + a2) i * fpsPow g2 (b1 + b2) j)))) := by
            have hti := sumRange_triangle i (fun a1 a2 =>
              sumRange (j + 1) (fun b1 => sumRange (j - b1 + 1) (fun b2 =>
                F a1 b1 * G a2 b2 * fpsPow g1 (a1 + a2) i * fpsPow g2 (b1 + b2) j)))
            rw [← hti]
            refine sumRange_congr (fun a _ => sumRange_congr (fun a1 ha1 => ?_))
            have haEq : a1 + (a - a1) = a := by omega
            have htj := sumRange_triangle j (fun b1 b2 =>
              F a1 b1 * G (a - a1) b2 * fpsPow g1 a i * fpsPow g2 (b1 + b2) j)
            rw [haEq, ← htj]
            refine sumRange_congr (fun b _ => sumRange_congr (fun b1 hb1 => ?_))
            have hbEq : b1 + (b - b1) = b := by omega
            rw [hbEq]
      _ = sumRange (i + 1) (fun a1 => sumRange (i - a1 + 1) (fun a2 =>
            sumRange (j + 1) (fun b1 => sumRange (j + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsPow g1 (a1 + a2) i * fpsPow g2 (b1 + b2) j)))) := by
            refine sumRange_congr (fun a1 _ => sumRange_congr (fun a2 _ =>
              sumRange_congr (fun b1 hb1 => ?_)))
            symm
            refine sumRange_extend (by omega) (fun b2 hb2 _ => ?_)
            rw [fpsPow_zero_of_lt hg2 (b1 + b2) j (by omega), mul_zero]
      _ = sumRange (i + 1) (fun a1 => sumRange (i + 1) (fun a2 =>
            sumRange (j + 1) (fun b1 => sumRange (j + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsPow g1 (a1 + a2) i * fpsPow g2 (b1 + b2) j)))) := by
            refine sumRange_congr (fun a1 ha1 => ?_)
            symm
            refine sumRange_extend (by omega) (fun a2 ha2 _ => ?_)
            refine sumRange_eq_zero (fun b1 _ => sumRange_eq_zero (fun b2 _ => ?_))
            rw [fpsPow_zero_of_lt hg1 (a1 + a2) i (by omega), mul_zero, zero_mul]
      _ = sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
            sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 a1) (fpsPow g1 a2) i *
                fpsMul (fpsPow g2 b1) (fpsPow g2 b2) j)))) := by
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun b1 _ => sumRange_congr (fun a2 _ =>
              sumRange_congr (fun b2 _ => ?_)))
            rw [fpsPow_add, fpsPow_add]
  have hRHS :
      sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
        sumRange (i1 + 1) (fun a1 => sumRange (j1 + 1) (fun b1 =>
          F a1 b1 * fpsPow g1 a1 i1 * fpsPow g2 b1 j1)) *
        sumRange (i - i1 + 1) (fun a2 => sumRange (j - j1 + 1) (fun b2 =>
          G a2 b2 * fpsPow g1 a2 (i - i1) * fpsPow g2 b2 (j - j1))))) =
      sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
        sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
          F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 a1) (fpsPow g1 a2) i *
            fpsMul (fpsPow g2 b1) (fpsPow g2 b2) j)))) := by
    calc
      sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
          sumRange (i1 + 1) (fun a1 => sumRange (j1 + 1) (fun b1 =>
            F a1 b1 * fpsPow g1 a1 i1 * fpsPow g2 b1 j1)) *
          sumRange (i - i1 + 1) (fun a2 => sumRange (j - j1 + 1) (fun b2 =>
            G a2 b2 * fpsPow g1 a2 (i - i1) * fpsPow g2 b2 (j - j1)))))
          = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
              sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
                F a1 b1 * fpsPow g1 a1 i1 * fpsPow g2 b1 j1)) *
              sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
                G a2 b2 * fpsPow g1 a2 (i - i1) * fpsPow g2 b2 (j - j1))))) := by
            refine sumRange_congr (fun i1 hi1 => sumRange_congr (fun j1 hj1 => ?_))
            have h1 : sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
                  F a1 b1 * fpsPow g1 a1 i1 * fpsPow g2 b1 j1)) =
                sumRange (i1 + 1) (fun a1 => sumRange (j1 + 1) (fun b1 =>
                  F a1 b1 * fpsPow g1 a1 i1 * fpsPow g2 b1 j1)) := by
              rw [sumRange_extend (m := i1 + 1) (by omega) (fun a1 ha1 _ =>
                sumRange_eq_zero (fun b1 _ => by
                  rw [fpsPow_zero_of_lt hg1 a1 i1 (by omega), mul_zero, zero_mul]))]
              refine sumRange_congr (fun a1 _ => sumRange_extend (by omega) (fun b1 hb1 _ => by
                rw [fpsPow_zero_of_lt hg2 b1 j1 (by omega), mul_zero]))
            have h2 : sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
                  G a2 b2 * fpsPow g1 a2 (i - i1) * fpsPow g2 b2 (j - j1))) =
                sumRange (i - i1 + 1) (fun a2 => sumRange (j - j1 + 1) (fun b2 =>
                  G a2 b2 * fpsPow g1 a2 (i - i1) * fpsPow g2 b2 (j - j1))) := by
              rw [sumRange_extend (m := i - i1 + 1) (by omega) (fun a2 ha2 _ =>
                sumRange_eq_zero (fun b2 _ => by
                  rw [fpsPow_zero_of_lt hg1 a2 (i - i1) (by omega), mul_zero, zero_mul]))]
              refine sumRange_congr (fun a2 _ => sumRange_extend (by omega) (fun b2 hb2 _ => by
                rw [fpsPow_zero_of_lt hg2 b2 (j - j1) (by omega), mul_zero]))
            rw [h1, h2]
      _ = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
            sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
              sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
                F a1 b1 * G a2 b2 * (fpsPow g1 a1 i1 * fpsPow g1 a2 (i - i1)) *
                  (fpsPow g2 b1 j1 * fpsPow g2 b2 (j - j1)))))))) := by
            refine sumRange_congr (fun i1 _ => sumRange_congr (fun j1 _ => ?_))
            rw [sumRange_mul]
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_mul]
            refine sumRange_congr (fun b1 _ => ?_)
            rw [mul_sumRange]
            refine sumRange_congr (fun a2 _ => ?_)
            rw [mul_sumRange]
            refine sumRange_congr (fun b2 _ => ring_mul6 _ _ _ _ _ _)
      _ = sumRange (i + 1) (fun i1 =>
            sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
              sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
                sumRange (j + 1) (fun j1 =>
                  F a1 b1 * G a2 b2 * (fpsPow g1 a1 i1 * fpsPow g1 a2 (i - i1)) *
                    (fpsPow g2 b1 j1 * fpsPow g2 b2 (j - j1)))))))) := by
            refine sumRange_congr (fun i1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun b1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a2 _ => sumRange_comm _ _ _)
      _ = sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
            sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
              sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                F a1 b1 * G a2 b2 * (fpsPow g1 a1 i1 * fpsPow g1 a2 (i - i1)) *
                  (fpsPow g2 b1 j1 * fpsPow g2 b2 (j - j1)))))))) := by
            rw [sumRange_comm]
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun b1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a2 _ => sumRange_comm _ _ _)
      _ = sumRange (i + 1) (fun a1 => sumRange (j + 1) (fun b1 =>
            sumRange (i + 1) (fun a2 => sumRange (j + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 a1) (fpsPow g1 a2) i *
                fpsMul (fpsPow g2 b1) (fpsPow g2 b2) j)))) := by
            refine sumRange_congr (fun a1 _ => sumRange_congr (fun b1 _ =>
              sumRange_congr (fun a2 _ => sumRange_congr (fun b2 _ => ?_))))
            simp only [fpsMul]
            symm
            rw [mul_sumRange (F a1 b1 * G a2 b2), sumRange_mul]
            refine sumRange_congr (fun i1 _ => ?_)
            rw [mul_sumRange]
  rw [hLHS, hRHS]

private lemma fps2PreComp_fps2Pow {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A)
    (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) (k : Nat) :
    fps2PreComp (fps2Pow F k) g1 g2 = fps2Pow (fps2PreComp F g1 g2) k := by
  induction k with
  | zero =>
    funext i j
    simp only [fps2Pow, fps2PreComp]
    rw [sumRange_single (k := 0) (by omega)]
    · rw [sumRange_single (k := 0) (by omega)]
      · by_cases hi : i = 0
        · by_cases hj : j = 0
          · rw [hi, hj]; simp [fps2One, fpsPow, fpsOne]
          · rw [hi]; simp [fps2One, fpsPow, fpsOne, hj]
        · simp [fps2One, fpsPow, fpsOne, hi]
      · intro b _ hne; simp [fps2One, hne]
    · intro a _ hne
      exact sumRange_eq_zero (fun b _ => by simp [fps2One, hne])
  | succ k ih =>
    simp only [fps2Pow]
    rw [fps2PreComp_mul _ _ _ _ hg1 hg2, ih]

private lemma fpsComp2_fps2PreComp {A : Type} [CommRing A] (f : FPS A) (F : FPS2 A)
    (g1 g2 : FPS A) (hF0 : F 0 0 = 0) (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) :
    fpsComp2 f (fps2PreComp F g1 g2) = fps2PreComp (fpsComp2 f F) g1 g2 := by
  funext i j
  simp only [fpsComp2, fps2PreComp]
  symm
  calc
    sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
        sumRange (a + b + 1) (fun k => f k * fps2Pow F k a b) * fpsPow g1 a i * fpsPow g2 b j))
        = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
            sumRange (i + j + 1) (fun k => f k * fps2Pow F k a b) * fpsPow g1 a i * fpsPow g2 b j)) := by
          refine sumRange_congr (fun a ha => sumRange_congr (fun b hb => ?_))
          congr 2
          symm
          exact sumRange_extend (by omega) (fun k hk1 _ => by
            rw [fps2Pow_zero_of_lt hF0 k a b (by omega), mul_zero])
    _ = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
          sumRange (i + j + 1) (fun k => f k * (fps2Pow F k a b * fpsPow g1 a i * fpsPow g2 b j)))) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          rw [sumRange_mul, sumRange_mul]
          refine sumRange_congr (fun k _ => by rw [mul_assoc, mul_assoc, ← mul_assoc (fps2Pow F k a b)])
    _ = sumRange (i + j + 1) (fun k =>
          sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
            f k * (fps2Pow F k a b * fpsPow g1 a i * fpsPow g2 b j)))) := by
          have h1 : sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
                sumRange (i + j + 1) (fun k => f k * (fps2Pow F k a b * fpsPow g1 a i * fpsPow g2 b j)))) =
              sumRange (i + 1) (fun a => sumRange (i + j + 1) (fun k =>
                sumRange (j + 1) (fun b => f k * (fps2Pow F k a b * fpsPow g1 a i * fpsPow g2 b j)))) :=
            sumRange_congr (fun a _ => sumRange_comm _ _ _)
          rw [h1, sumRange_comm]
    _ = sumRange (i + j + 1) (fun k => f k * fps2PreComp (fps2Pow F k) g1 g2 i j) := by
          refine sumRange_congr (fun k _ => ?_)
          simp only [fps2PreComp, mul_sumRange]
    _ = sumRange (i + j + 1) (fun k => f k * fps2Pow (fps2PreComp F g1 g2) k i j) := by
          refine sumRange_congr (fun k _ => ?_)
          rw [fps2PreComp_fps2Pow F g1 g2 hg1 hg2 k]

private lemma fps2PreComp_fps2PreComp {A : Type} [CommRing A] (F : FPS2 A)
    (g1 g2 h1 h2 : FPS A) (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) (hh1 : h1 0 = 0) (hh2 : h2 0 = 0) :
    fps2PreComp (fps2PreComp F g1 g2) h1 h2 =
      fps2PreComp F (fpsComp g1 h1) (fpsComp g2 h2) := by
  funext i j
  simp only [fps2PreComp]
  calc
    sumRange (i + 1) (fun c => sumRange (j + 1) (fun d =>
        sumRange (c + 1) (fun a => sumRange (d + 1) (fun b =>
          F a b * fpsPow g1 a c * fpsPow g2 b d)) * fpsPow h1 c i * fpsPow h2 d j))
        = sumRange (i + 1) (fun c => sumRange (j + 1) (fun d =>
            sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
              F a b * fpsPow g1 a c * fpsPow g2 b d)) * fpsPow h1 c i * fpsPow h2 d j)) := by
          refine sumRange_congr (fun c hc => sumRange_congr (fun d hd => ?_))
          congr 2
          symm
          rw [sumRange_extend (m := c + 1) (by omega) (fun a ha1 _ =>
            sumRange_eq_zero (fun b _ => by
              rw [fpsPow_zero_of_lt hg1 a c (by omega), mul_zero, zero_mul]))]
          refine sumRange_congr (fun a _ => sumRange_extend (by omega) (fun b hb1 _ => by
            rw [fpsPow_zero_of_lt hg2 b d (by omega), mul_zero]))
    _ = sumRange (i + 1) (fun c => sumRange (j + 1) (fun d =>
          sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
            F a b * (fpsPow g1 a c * fpsPow h1 c i) * (fpsPow g2 b d * fpsPow h2 d j))))) := by
          refine sumRange_congr (fun c _ => sumRange_congr (fun d _ => ?_))
          rw [sumRange_mul, sumRange_mul]
          refine sumRange_congr (fun a _ => ?_)
          rw [sumRange_mul, sumRange_mul]
          refine sumRange_congr (fun b _ => ?_)
          rw [mul_assoc (F a b * fpsPow g1 a c) (fpsPow g2 b d) (fpsPow h1 c i),
              mul_comm (fpsPow g2 b d) (fpsPow h1 c i),
              ← mul_assoc (F a b * fpsPow g1 a c) (fpsPow h1 c i) (fpsPow g2 b d),
              mul_assoc (F a b) (fpsPow g1 a c) (fpsPow h1 c i), mul_assoc]
    _ = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
          sumRange (i + 1) (fun c => sumRange (j + 1) (fun d =>
            F a b * (fpsPow g1 a c * fpsPow h1 c i) * (fpsPow g2 b d * fpsPow h2 d j))))) := by
          have hstep1 :
              sumRange (i + 1) (fun c => sumRange (j + 1) (fun d =>
                sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
                  F a b * (fpsPow g1 a c * fpsPow h1 c i) * (fpsPow g2 b d * fpsPow h2 d j))))) =
              sumRange (i + 1) (fun c => sumRange (i + 1) (fun a =>
                sumRange (j + 1) (fun b => sumRange (j + 1) (fun d =>
                  F a b * (fpsPow g1 a c * fpsPow h1 c i) * (fpsPow g2 b d * fpsPow h2 d j))))) := by
            refine sumRange_congr (fun c _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
          rw [hstep1, sumRange_comm]
          refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
    _ = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
          F a b * fpsComp (fpsPow g1 a) h1 i * fpsComp (fpsPow g2 b) h2 j)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          simp only [fpsComp]
          symm
          rw [mul_sumRange (F a b), sumRange_mul]
          refine sumRange_congr (fun c _ => ?_)
          rw [mul_sumRange]
    _ = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
          F a b * fpsPow (fpsComp g1 h1) a i * fpsPow (fpsComp g2 h2) b j)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          rw [fpsComp_fpsPow g1 h1 hh1 a, fpsComp_fpsPow g2 h2 hh2 b]

private lemma fps2Diag_mul {A : Type} [CommRing A] (F G : FPS2 A) (g1 g2 : FPS A)
    (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) :
    fps2Diag (fps2Mul F G) g1 g2 = fpsMul (fps2Diag F g1 g2) (fps2Diag G g1 g2) := by
  funext n
  have hLHS :
      sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
        sumRange (a + 1) (fun a1 => sumRange (b + 1) (fun b1 => F a1 b1 * G (a - a1) (b - b1))) *
          fpsMul (fpsPow g1 a) (fpsPow g2 b) n)) =
      sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
        sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
          F a1 b1 * G a2 b2 *
            fpsMul (fpsMul (fpsPow g1 a1) (fpsPow g2 b1))
                   (fpsMul (fpsPow g1 a2) (fpsPow g2 b2)) n)))) := by
    calc
      sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          sumRange (a + 1) (fun a1 => sumRange (b + 1) (fun b1 => F a1 b1 * G (a - a1) (b - b1))) *
            fpsMul (fpsPow g1 a) (fpsPow g2 b) n))
          = sumRange (n + 1) (fun a => sumRange (a + 1) (fun a1 =>
              sumRange (n + 1) (fun b => sumRange (b + 1) (fun b1 =>
                F a1 b1 * G (a - a1) (b - b1) * fpsMul (fpsPow g1 a) (fpsPow g2 b) n)))) := by
            refine sumRange_congr (fun a _ => ?_)
            rw [← sumRange_comm]
            refine sumRange_congr (fun b _ => ?_)
            rw [sumRange_mul]
            refine sumRange_congr (fun a1 _ => sumRange_mul (b + 1) _ _)
      _ = sumRange (n + 1) (fun a1 => sumRange (n - a1 + 1) (fun a2 =>
            sumRange (n + 1) (fun b1 => sumRange (n - b1 + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 (a1 + a2)) (fpsPow g2 (b1 + b2)) n)))) := by
            have hti := sumRange_triangle n (fun a1 a2 =>
              sumRange (n + 1) (fun b1 => sumRange (n - b1 + 1) (fun b2 =>
                F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 (a1 + a2)) (fpsPow g2 (b1 + b2)) n)))
            rw [← hti]
            refine sumRange_congr (fun a _ => sumRange_congr (fun a1 ha1 => ?_))
            have haEq : a1 + (a - a1) = a := by omega
            have htj := sumRange_triangle n (fun b1 b2 =>
              F a1 b1 * G (a - a1) b2 * fpsMul (fpsPow g1 a) (fpsPow g2 (b1 + b2)) n)
            rw [haEq, ← htj]
            refine sumRange_congr (fun b _ => sumRange_congr (fun b1 hb1 => ?_))
            have hbEq : b1 + (b - b1) = b := by omega
            rw [hbEq]
      _ = sumRange (n + 1) (fun a1 => sumRange (n - a1 + 1) (fun a2 =>
            sumRange (n + 1) (fun b1 => sumRange (n + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 (a1 + a2)) (fpsPow g2 (b1 + b2)) n)))) := by
            refine sumRange_congr (fun a1 _ => sumRange_congr (fun a2 _ =>
              sumRange_congr (fun b1 hb1 => ?_)))
            symm
            refine sumRange_extend (by omega) (fun b2 hb2 _ => ?_)
            rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]
      _ = sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun a2 =>
            sumRange (n + 1) (fun b1 => sumRange (n + 1) (fun b2 =>
              F a1 b1 * G a2 b2 * fpsMul (fpsPow g1 (a1 + a2)) (fpsPow g2 (b1 + b2)) n)))) := by
            refine sumRange_congr (fun a1 ha1 => ?_)
            symm
            refine sumRange_extend (by omega) (fun a2 ha2 _ => ?_)
            refine sumRange_eq_zero (fun b1 _ => sumRange_eq_zero (fun b2 _ => ?_))
            rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]
      _ = sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
            sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
              F a1 b1 * G a2 b2 *
                fpsMul (fpsMul (fpsPow g1 a1) (fpsPow g2 b1))
                       (fpsMul (fpsPow g1 a2) (fpsPow g2 b2)) n)))) := by
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun b1 _ => sumRange_congr (fun a2 _ =>
              sumRange_congr (fun b2 _ => ?_)))
            congr 1
            have hswap : fpsMul (fpsPow g1 (a1 + a2)) (fpsPow g2 (b1 + b2)) =
                fpsMul (fpsMul (fpsPow g1 a1) (fpsPow g2 b1))
                       (fpsMul (fpsPow g1 a2) (fpsPow g2 b2)) := by
              rw [fpsPow_add, fpsPow_add, fpsMul_assoc, ← fpsMul_assoc (fpsPow g1 a2),
                  fpsMul_comm (fpsPow g1 a2) (fpsPow g2 b1), fpsMul_assoc (fpsPow g2 b1),
                  ← fpsMul_assoc]
            rw [hswap]
  have hRHS :
      sumRange (n + 1) (fun m =>
        sumRange (m + 1) (fun a1 => sumRange (m + 1) (fun b1 =>
          F a1 b1 * fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m)) *
        sumRange (n - m + 1) (fun a2 => sumRange (n - m + 1) (fun b2 =>
          G a2 b2 * fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m)))) =
      sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
        sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
          F a1 b1 * G a2 b2 *
            fpsMul (fpsMul (fpsPow g1 a1) (fpsPow g2 b1))
                   (fpsMul (fpsPow g1 a2) (fpsPow g2 b2)) n)))) := by
    calc
      sumRange (n + 1) (fun m =>
          sumRange (m + 1) (fun a1 => sumRange (m + 1) (fun b1 =>
            F a1 b1 * fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m)) *
          sumRange (n - m + 1) (fun a2 => sumRange (n - m + 1) (fun b2 =>
            G a2 b2 * fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m))))
          = sumRange (n + 1) (fun m =>
              sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
                F a1 b1 * fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m)) *
              sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
                G a2 b2 * fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m)))) := by
            refine sumRange_congr (fun m hm => ?_)
            have h1 : sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
                  F a1 b1 * fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m)) =
                sumRange (m + 1) (fun a1 => sumRange (m + 1) (fun b1 =>
                  F a1 b1 * fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m)) := by
              rw [sumRange_extend (m := m + 1) (by omega) (fun a1 ha1 _ =>
                sumRange_eq_zero (fun b1 _ => by
                  rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]))]
              refine sumRange_congr (fun a1 _ => sumRange_extend (by omega) (fun b1 hb1 _ => by
                rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]))
            have h2 : sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
                  G a2 b2 * fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m))) =
                sumRange (n - m + 1) (fun a2 => sumRange (n - m + 1) (fun b2 =>
                  G a2 b2 * fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m))) := by
              rw [sumRange_extend (m := n - m + 1) (by omega) (fun a2 ha2 _ =>
                sumRange_eq_zero (fun b2 _ => by
                  rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]))]
              refine sumRange_congr (fun a2 _ => sumRange_extend (by omega) (fun b2 hb2 _ => by
                rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]))
            rw [h1, h2]
      _ = sumRange (n + 1) (fun m =>
            sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
              sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
                F a1 b1 * G a2 b2 *
                  (fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m *
                   fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m))))))) := by
            refine sumRange_congr (fun m _ => ?_)
            rw [sumRange_mul]
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_mul]
            refine sumRange_congr (fun b1 _ => ?_)
            rw [mul_sumRange]
            refine sumRange_congr (fun a2 _ => ?_)
            rw [mul_sumRange]
            refine sumRange_congr (fun b2 _ => ?_)
            rw [mul_assoc, mul_assoc]
            congr 1
            rw [← mul_assoc, mul_comm (fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m) (G a2 b2), mul_assoc]
      _ = sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
            sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
              sumRange (n + 1) (fun m =>
                F a1 b1 * G a2 b2 *
                  (fpsMul (fpsPow g1 a1) (fpsPow g2 b1) m *
                   fpsMul (fpsPow g1 a2) (fpsPow g2 b2) (n - m))))))) := by
            rw [sumRange_comm]
            refine sumRange_congr (fun a1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun b1 _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a2 _ => sumRange_comm _ _ _)
      _ = sumRange (n + 1) (fun a1 => sumRange (n + 1) (fun b1 =>
            sumRange (n + 1) (fun a2 => sumRange (n + 1) (fun b2 =>
              F a1 b1 * G a2 b2 *
                fpsMul (fpsMul (fpsPow g1 a1) (fpsPow g2 b1))
                       (fpsMul (fpsPow g1 a2) (fpsPow g2 b2)) n)))) := by
            refine sumRange_congr (fun a1 _ => sumRange_congr (fun b1 _ =>
              sumRange_congr (fun a2 _ => sumRange_congr (fun b2 _ => ?_))))
            simp only [fpsMul, ← mul_sumRange]
  exact hLHS.trans hRHS.symm

private lemma fps2Diag_fps2Pow {A : Type} [CommRing A] (F : FPS2 A) (g1 g2 : FPS A)
    (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) (k : Nat) :
    fps2Diag (fps2Pow F k) g1 g2 = fpsPow (fps2Diag F g1 g2) k := by
  induction k with
  | zero =>
    funext n
    simp only [fps2Pow, fps2Diag, fpsPow]
    rw [sumRange_single (k := 0) (by omega)]
    · rw [sumRange_single (k := 0) (by omega)]
      · simp [fps2One, fpsPow, fpsMul_one_left]
      · intro b _ hne; simp [fps2One, hne]
    · intro a _ hne
      exact sumRange_eq_zero (fun b _ => by simp [fps2One, hne])
  | succ k ih =>
    simp only [fps2Pow, fpsPow]
    rw [fps2Diag_mul _ _ _ _ hg1 hg2, ih]

private lemma fpsComp_fps2Diag {A : Type} [CommRing A] (f : FPS A) (F : FPS2 A)
    (g1 g2 : FPS A) (hF0 : F 0 0 = 0) (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) :
    fpsComp f (fps2Diag F g1 g2) = fps2Diag (fpsComp2 f F) g1 g2 := by
  funext n
  simp only [fpsComp, fps2Diag, fpsComp2]
  symm
  calc
    sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
        sumRange (a + b + 1) (fun k => f k * fps2Pow F k a b) *
          fpsMul (fpsPow g1 a) (fpsPow g2 b) n))
        = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
            sumRange (n + 1) (fun k => f k * fps2Pow F k a b) *
              fpsMul (fpsPow g1 a) (fpsPow g2 b) n)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          by_cases hab : a + b ≤ n
          · congr 1
            symm
            exact sumRange_extend (by omega) (fun k hk1 _ => by
              rw [fps2Pow_zero_of_lt hF0 k a b (by omega), mul_zero])
          · rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero, mul_zero]
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          sumRange (n + 1) (fun k => f k * (fps2Pow F k a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) n)))) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          rw [sumRange_mul]
          refine sumRange_congr (fun k _ => mul_assoc _ _ _)
    _ = sumRange (n + 1) (fun k =>
          sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
            f k * (fps2Pow F k a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) n)))) := by
          have h1 : sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
                sumRange (n + 1) (fun k => f k * (fps2Pow F k a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) n)))) =
              sumRange (n + 1) (fun a => sumRange (n + 1) (fun k =>
                sumRange (n + 1) (fun b => f k * (fps2Pow F k a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) n)))) :=
            sumRange_congr (fun a _ => sumRange_comm _ _ _)
          rw [h1, sumRange_comm]
    _ = sumRange (n + 1) (fun k => f k * fps2Diag (fps2Pow F k) g1 g2 n) := by
          refine sumRange_congr (fun k _ => ?_)
          simp only [fps2Diag, mul_sumRange]
    _ = sumRange (n + 1) (fun k => f k * fpsPow (fps2Diag F g1 g2) k n) := by
          refine sumRange_congr (fun k _ => ?_)
          rw [fps2Diag_fps2Pow F g1 g2 hg1 hg2 k]

private lemma fps2Diag_fps2PreComp {A : Type} [CommRing A] (F : FPS2 A)
    (g1 g2 h1 h2 : FPS A) (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) (hh1 : h1 0 = 0) (hh2 : h2 0 = 0) :
    fps2Diag (fps2PreComp F g1 g2) h1 h2 =
      fps2Diag F (fpsComp g1 h1) (fpsComp g2 h2) := by
  funext n
  simp only [fps2Diag, fps2PreComp]
  calc
    sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
        sumRange (c + 1) (fun a => sumRange (d + 1) (fun b =>
          F a b * fpsPow g1 a c * fpsPow g2 b d)) * fpsMul (fpsPow h1 c) (fpsPow h2 d) n))
        = sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
            sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
              F a b * fpsPow g1 a c * fpsPow g2 b d)) * fpsMul (fpsPow h1 c) (fpsPow h2 d) n)) := by
          refine sumRange_congr (fun c hc => sumRange_congr (fun d hd => ?_))
          congr 1
          symm
          rw [sumRange_extend (m := c + 1) (by omega) (fun a ha1 _ =>
            sumRange_eq_zero (fun b _ => by
              rw [fpsPow_zero_of_lt hg1 a c (by omega), mul_zero, zero_mul]))]
          refine sumRange_congr (fun a _ => sumRange_extend (by omega) (fun b hb1 _ => by
            rw [fpsPow_zero_of_lt hg2 b d (by omega), mul_zero]))
    _ = sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
          sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
            F a b * (fpsPow g1 a c * fpsPow g2 b d * fpsMul (fpsPow h1 c) (fpsPow h2 d) n))))) := by
          refine sumRange_congr (fun c _ => sumRange_congr (fun d _ => ?_))
          rw [sumRange_mul]
          refine sumRange_congr (fun a _ => ?_)
          rw [sumRange_mul]
          refine sumRange_congr (fun b _ => by rw [mul_assoc, mul_assoc, mul_assoc])
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
            F a b * (fpsPow g1 a c * fpsPow g2 b d * fpsMul (fpsPow h1 c) (fpsPow h2 d) n))))) := by
          have hstep :
              sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
                  F a b * (fpsPow g1 a c * fpsPow g2 b d * fpsMul (fpsPow h1 c) (fpsPow h2 d) n))))) =
              sumRange (n + 1) (fun c => sumRange (n + 1) (fun a =>
                sumRange (n + 1) (fun b => sumRange (n + 1) (fun d =>
                  F a b * (fpsPow g1 a c * fpsPow g2 b d * fpsMul (fpsPow h1 c) (fpsPow h2 d) n))))) := by
            refine sumRange_congr (fun c _ => ?_)
            rw [sumRange_comm]
            refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
          rw [hstep, sumRange_comm]
          refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          F a b * fpsMul (fpsComp (fpsPow g1 a) h1) (fpsComp (fpsPow g2 b) h2) n)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          have hfac : sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                F a b * (fpsPow g1 a c * fpsPow g2 b d * fpsMul (fpsPow h1 c) (fpsPow h2 d) n))) =
              F a b * sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                fpsPow g1 a c * fpsPow g2 b d * fpsMul (fpsPow h1 c) (fpsPow h2 d) n)) := by
            rw [mul_sumRange]
            refine sumRange_congr (fun c _ => (mul_sumRange _ _ _).symm)
          rw [hfac]
          congr 1
          simp only [fpsMul, fpsComp]
          calc
            sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                fpsPow g1 a c * fpsPow g2 b d * sumRange (n + 1) (fun m => fpsPow h1 c m * fpsPow h2 d (n - m))))
                = sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                    sumRange (n + 1) (fun m =>
                      (fpsPow g1 a c * fpsPow h1 c m) * (fpsPow g2 b d * fpsPow h2 d (n - m))))) := by
                  refine sumRange_congr (fun c _ => sumRange_congr (fun d _ => ?_))
                  rw [mul_sumRange]
                  refine sumRange_congr (fun m _ => ?_)
                  rw [mul_assoc, mul_assoc]
                  congr 1
                  rw [← mul_assoc, mul_comm (fpsPow g2 b d) (fpsPow h1 c m), mul_assoc]
            _ = sumRange (n + 1) (fun m =>
                  sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                    (fpsPow g1 a c * fpsPow h1 c m) * (fpsPow g2 b d * fpsPow h2 d (n - m))))) := by
                  have hsw : sumRange (n + 1) (fun c => sumRange (n + 1) (fun d =>
                        sumRange (n + 1) (fun m =>
                          (fpsPow g1 a c * fpsPow h1 c m) * (fpsPow g2 b d * fpsPow h2 d (n - m))))) =
                      sumRange (n + 1) (fun c => sumRange (n + 1) (fun m =>
                        sumRange (n + 1) (fun d =>
                          (fpsPow g1 a c * fpsPow h1 c m) * (fpsPow g2 b d * fpsPow h2 d (n - m))))) :=
                    sumRange_congr (fun c _ => sumRange_comm _ _ _)
                  rw [hsw, sumRange_comm]
            _ = sumRange (n + 1) (fun m =>
                  sumRange (m + 1) (fun c => fpsPow g1 a c * fpsPow h1 c m) *
                  sumRange (n - m + 1) (fun d => fpsPow g2 b d * fpsPow h2 d (n - m))) := by
                  refine sumRange_congr (fun m hm => ?_)
                  have hc : sumRange (n + 1) (fun c => fpsPow g1 a c * fpsPow h1 c m) =
                      sumRange (m + 1) (fun c => fpsPow g1 a c * fpsPow h1 c m) :=
                    sumRange_extend (by omega) (fun c hc1 _ => by
                      rw [fpsPow_zero_of_lt hh1 c m (by omega), mul_zero])
                  have hd : sumRange (n + 1) (fun d => fpsPow g2 b d * fpsPow h2 d (n - m)) =
                      sumRange (n - m + 1) (fun d => fpsPow g2 b d * fpsPow h2 d (n - m)) :=
                    sumRange_extend (by omega) (fun d hd1 _ => by
                      rw [fpsPow_zero_of_lt hh2 d (n - m) (by omega), mul_zero])
                  rw [← hc, ← hd, sumRange_mul]
                  refine sumRange_congr (fun c _ => (mul_sumRange _ _ _).symm)
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          F a b * fpsMul (fpsPow (fpsComp g1 h1) a) (fpsPow (fpsComp g2 h2) b) n)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          rw [fpsComp_fpsPow g1 h1 hh1 a, fpsComp_fpsPow g2 h2 hh2 b]

private lemma fps2Diag_fpsComp {A : Type} [CommRing A] (F : FPS2 A)
    (g1 g2 h : FPS A) (hg1 : g1 0 = 0) (hg2 : g2 0 = 0) (hh0 : h 0 = 0) :
    fps2Diag F (fpsComp g1 h) (fpsComp g2 h) = fpsComp (fps2Diag F g1 g2) h := by
  funext n
  simp only [fps2Diag, fpsComp]
  symm
  calc
    sumRange (n + 1) (fun k =>
        sumRange (k + 1) (fun a => sumRange (k + 1) (fun b =>
          F a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) k)) * fpsPow h k n)
        = sumRange (n + 1) (fun k =>
            sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
              F a b * fpsMul (fpsPow g1 a) (fpsPow g2 b) k)) * fpsPow h k n) := by
          refine sumRange_congr (fun k hk => ?_)
          congr 1
          symm
          rw [sumRange_extend (m := k + 1) (by omega) (fun a ha1 _ =>
            sumRange_eq_zero (fun b _ => by
              rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]))]
          refine sumRange_congr (fun a _ => sumRange_extend (by omega) (fun b hb1 _ => by
            rw [fpsMul_fpsPow_zero_of_lt hg1 hg2 (by omega), mul_zero]))
    _ = sumRange (n + 1) (fun k =>
          sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
            F a b * (fpsMul (fpsPow g1 a) (fpsPow g2 b) k * fpsPow h k n)))) := by
          refine sumRange_congr (fun k _ => ?_)
          rw [sumRange_mul]
          refine sumRange_congr (fun a _ => ?_)
          rw [sumRange_mul]
          refine sumRange_congr (fun b _ => mul_assoc _ _ _)
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          sumRange (n + 1) (fun k =>
            F a b * (fpsMul (fpsPow g1 a) (fpsPow g2 b) k * fpsPow h k n)))) := by
          rw [sumRange_comm]
          refine sumRange_congr (fun a _ => sumRange_comm _ _ _)
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          F a b * fpsComp (fpsMul (fpsPow g1 a) (fpsPow g2 b)) h n)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          rw [← mul_sumRange]
          rfl
    _ = sumRange (n + 1) (fun a => sumRange (n + 1) (fun b =>
          F a b * fpsMul (fpsPow (fpsComp g1 h) a) (fpsPow (fpsComp g2 h) b) n)) := by
          refine sumRange_congr (fun a _ => sumRange_congr (fun b _ => ?_))
          rw [fpsComp_mul _ _ _ hh0, fpsComp_fpsPow g1 h hh0 a, fpsComp_fpsPow g2 h hh0 b]

/-!
## Section 8: Bivariate Binomial Theorem, Frobenius Modulo `π`, and Bivariate Lubin–Tate Theorem
-/

private lemma fps2Pow_add_binom {A : Type} [CommRing A] (F G : FPS2 A) (m : Nat) :
    ∀ i j : Nat,
      fps2Pow (fps2Add F G) m i j =
        sumRange (m + 1) (fun k =>
          (binom m k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i j) := by
  induction m with
  | zero =>
    intro i j
    simp [fps2Pow, sumRange, binom, fps2Mul_one_left]
  | succ m ih =>
    intro i j
    have hmul :
        fps2Pow (fps2Add F G) (m + 1) i j =
          fps2Mul (fps2Pow (fps2Add F G) m) F i j + fps2Mul (fps2Pow (fps2Add F G) m) G i j := by
      change fps2Mul (fps2Pow (fps2Add F G) m) (fps2Add F G) i j = _
      rw [fps2Mul_add_right]
      rfl
    have hA :
        fps2Mul (fps2Pow (fps2Add F G) m) F i j =
          sumRange (m + 1) (fun k =>
            (binom m k : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) := by
      simp only [fps2Mul]
      calc
        sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
            fps2Pow (fps2Add F G) m i1 j1 * F (i - i1) (j - j1)))
            = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                sumRange (m + 1) (fun k =>
                  (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                    F (i - i1) (j - j1))))) := by
              refine sumRange_congr (fun i1 _ => sumRange_congr (fun j1 _ => ?_))
              rw [ih i1 j1, sumRange_mul]
              refine sumRange_congr (fun k _ => mul_assoc _ _ _)
        _ = sumRange (m + 1) (fun k =>
              sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                  F (i - i1) (j - j1))))) := by
              have hsw : sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                    sumRange (m + 1) (fun k =>
                      (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                        F (i - i1) (j - j1))))) =
                  sumRange (i + 1) (fun i1 => sumRange (m + 1) (fun k =>
                    sumRange (j + 1) (fun j1 =>
                      (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                        F (i - i1) (j - j1))))) :=
                sumRange_congr (fun i1 _ => sumRange_comm _ _ _)
              rw [hsw, sumRange_comm]
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fps2Mul (fps2Mul (fps2Pow F k) (fps2Pow G (m - k))) F i j) := by
              refine sumRange_congr (fun k _ => ?_)
              simp only [fps2Mul, mul_sumRange]
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) := by
              refine sumRange_congr (fun k _ => ?_)
              congr 1
              have hswap : fps2Mul (fps2Mul (fps2Pow F k) (fps2Pow G (m - k))) F =
                  fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) := by
                rw [fps2Mul_assoc, fps2Mul_comm (fps2Pow G (m - k)) F, ← fps2Mul_assoc]
                rfl
              rw [hswap]
    have hB :
        fps2Mul (fps2Pow (fps2Add F G) m) G i j =
          sumRange (m + 1) (fun k =>
            (binom m k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m + 1 - k)) i j) := by
      simp only [fps2Mul]
      calc
        sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
            fps2Pow (fps2Add F G) m i1 j1 * G (i - i1) (j - j1)))
            = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                sumRange (m + 1) (fun k =>
                  (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                    G (i - i1) (j - j1))))) := by
              refine sumRange_congr (fun i1 _ => sumRange_congr (fun j1 _ => ?_))
              rw [ih i1 j1, sumRange_mul]
              refine sumRange_congr (fun k _ => mul_assoc _ _ _)
        _ = sumRange (m + 1) (fun k =>
              sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                  G (i - i1) (j - j1))))) := by
              have hsw : sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
                    sumRange (m + 1) (fun k =>
                      (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                        G (i - i1) (j - j1))))) =
                  sumRange (i + 1) (fun i1 => sumRange (m + 1) (fun k =>
                    sumRange (j + 1) (fun j1 =>
                      (binom m k : A) * (fps2Mul (fps2Pow F k) (fps2Pow G (m - k)) i1 j1 *
                        G (i - i1) (j - j1))))) :=
                sumRange_congr (fun i1 _ => sumRange_comm _ _ _)
              rw [hsw, sumRange_comm]
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fps2Mul (fps2Mul (fps2Pow F k) (fps2Pow G (m - k))) G i j) := by
              refine sumRange_congr (fun k _ => ?_)
              simp only [fps2Mul, mul_sumRange]
        _ = sumRange (m + 1) (fun k =>
              (binom m k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m + 1 - k)) i j) := by
              refine sumRange_congr (fun k hk => ?_)
              congr 1
              have hsub : m + 1 - k = (m - k) + 1 := by omega
              rw [hsub, fps2Pow, ← fps2Mul_assoc]
    rw [hmul, hA, hB]
    have hRHS :
        sumRange (m + 2) (fun k =>
            (binom (m + 1) k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m + 1 - k)) i j) =
          (binom m 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G (m + 1)) i j +
          sumRange m (fun k =>
            ((binom m k : A) + (binom m (k + 1) : A)) *
              fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) +
          (binom m m : A) * fps2Mul (fps2Pow F (m + 1)) (fps2Pow G 0) i j := by
      calc
        sumRange (m + 2) (fun k =>
            (binom (m + 1) k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m + 1 - k)) i j)
            = sumRange (m + 1) (fun k =>
                (binom (m + 1) k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m + 1 - k)) i j) +
              (binom (m + 1) (m + 1) : A) * fps2Mul (fps2Pow F (m + 1)) (fps2Pow G 0) i j := by
              simp only [sumRange]
              have : m + 1 - (m + 1) = 0 := by omega
              rw [this]
        _ = ((binom (m + 1) 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G (m + 1)) i j +
              sumRange m (fun k =>
                (binom (m + 1) (k + 1) : A) *
                  fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m + 1 - (k + 1))) i j)) +
              (binom (m + 1) (m + 1) : A) * fps2Mul (fps2Pow F (m + 1)) (fps2Pow G 0) i j := by
              rw [sumRange_succ_shift]
              have : m + 1 - 0 = m + 1 := by omega
              rw [this]
        _ = (binom m 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G (m + 1)) i j +
            sumRange m (fun k =>
              ((binom m k : A) + (binom m (k + 1) : A)) *
                fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) +
            (binom m m : A) * fps2Mul (fps2Pow F (m + 1)) (fps2Pow G 0) i j := by
              rw [binom_zero, binom_zero, binom_self, binom_self]
              congr 1; congr 1
              refine sumRange_congr (fun k _ => ?_)
              have : m + 1 - (k + 1) = m - k := by omega
              rw [this, binom, Nat.cast_add]
    rw [hRHS]
    have hA_split :
        sumRange (m + 1) (fun k =>
            (binom m k : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) =
          sumRange m (fun k =>
            (binom m k : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) +
          (binom m m : A) * fps2Mul (fps2Pow F (m + 1)) (fps2Pow G 0) i j := by
      simp only [sumRange]
      have : m - m = 0 := by omega
      rw [this]
    have hB_split :
        sumRange (m + 1) (fun k =>
            (binom m k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (m + 1 - k)) i j) =
          (binom m 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G (m + 1)) i j +
          sumRange m (fun k =>
            (binom m (k + 1) : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) := by
      rw [sumRange_succ_shift]
      have h0 : m + 1 - 0 = m + 1 := by omega
      rw [h0]
      congr 1
      refine sumRange_congr (fun k _ => ?_)
      have : m + 1 - (k + 1) = m - k := by omega
      rw [this]
    have hMid :
        sumRange m (fun k =>
            ((binom m k : A) + (binom m (k + 1) : A)) *
              fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) =
          sumRange m (fun k =>
            (binom m k : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) +
          sumRange m (fun k =>
            (binom m (k + 1) : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j) := by
      rw [← sumRange_add]
      refine sumRange_congr (fun k _ => add_mul _ _ _)
    rw [hA_split, hB_split, hMid]
    let T1 := (binom m 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G (m + 1)) i j
    let T2 := (binom m m : A) * fps2Mul (fps2Pow F (m + 1)) (fps2Pow G 0) i j
    let S1 := sumRange m (fun k => (binom m k : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j)
    let S2 := sumRange m (fun k => (binom m (k + 1) : A) * fps2Mul (fps2Pow F (k + 1)) (fps2Pow G (m - k)) i j)
    change (S1 + T2) + (T1 + S2) = T1 + (S1 + S2) + T2
    calc
      (S1 + T2) + (T1 + S2) = (T1 + S2) + (S1 + T2) := add_comm _ _
      _ = T1 + (S2 + S1) + T2 := by rw [add_assoc, ← add_assoc S2 S1 T2, ← add_assoc]
      _ = T1 + (S1 + S2) + T2 := by rw [add_comm S2 S1]

private lemma congMod_fps2Pow_add {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) (F G : FPS2 A) (i j : Nat) :
    CongMod π (fps2Pow (fps2Add F G) q i j) (fps2Pow F q i j + fps2Pow G q i j) := by
  rcases hLT with ⟨hq, _, _, hbin, _⟩
  rw [fps2Pow_add_binom]
  have hqshift :
      sumRange q (fun k => (binom q k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (q - k)) i j) =
        (binom q 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G q) i j +
        sumRange (q - 1) (fun r =>
          (binom q (r + 1) : A) * fps2Mul (fps2Pow F (r + 1)) (fps2Pow G (q - (r + 1))) i j) := by
    have hqeq : q = (q - 1) + 1 := by omega
    have hs := sumRange_succ_shift (q - 1) (fun k =>
      (binom q k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (q - k)) i j)
    rw [← hqeq] at hs
    have h0 : q - 0 = q := by omega
    rw [h0] at hs
    exact hs
  have hsplit :
      sumRange (q + 1) (fun k =>
          (binom q k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (q - k)) i j) =
        fps2Pow G q i j +
        sumRange (q - 1) (fun r =>
          (binom q (r + 1) : A) * fps2Mul (fps2Pow F (r + 1)) (fps2Pow G (q - (r + 1))) i j) +
        fps2Pow F q i j := by
    calc
      sumRange (q + 1) (fun k =>
          (binom q k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (q - k)) i j)
          = sumRange q (fun k =>
              (binom q k : A) * fps2Mul (fps2Pow F k) (fps2Pow G (q - k)) i j) +
            (binom q q : A) * fps2Mul (fps2Pow F q) (fps2Pow G 0) i j := by
            simp only [sumRange]
            have : q - q = 0 := by omega
            rw [this]
      _ = ((binom q 0 : A) * fps2Mul (fps2Pow F 0) (fps2Pow G q) i j +
            sumRange (q - 1) (fun r =>
              (binom q (r + 1) : A) * fps2Mul (fps2Pow F (r + 1)) (fps2Pow G (q - (r + 1))) i j)) +
          (binom q q : A) * fps2Mul (fps2Pow F q) (fps2Pow G 0) i j := by rw [hqshift]
      _ = fps2Pow G q i j +
          sumRange (q - 1) (fun r =>
            (binom q (r + 1) : A) * fps2Mul (fps2Pow F (r + 1)) (fps2Pow G (q - (r + 1))) i j) +
          fps2Pow F q i j := by
            rw [binom_zero, binom_self, Nat.cast_one, one_mul, one_mul]
            simp only [fps2Pow, fps2Mul_one_left, fps2Mul_one_right]
  rw [hsplit]
  have hmid :
      CongMod π
        (sumRange (q - 1) (fun r =>
          (binom q (r + 1) : A) * fps2Mul (fps2Pow F (r + 1)) (fps2Pow G (q - (r + 1))) i j)) 0 := by
    rw [← sumRange_eq_zero (n := q - 1) (f := fun _ => (0 : A)) (fun _ _ => rfl)]
    refine congMod_sumRange (fun r hr => ?_)
    rcases hbin (r + 1) (by omega) (by omega) with ⟨t, ht⟩
    refine ⟨t * fps2Mul (fps2Pow F (r + 1)) (fps2Pow G (q - (r + 1))) i j, ?_⟩
    rw [ring_sub_zero, ht, mul_assoc]
  have h1 := congMod_add (congMod_add (congMod_refl π (fps2Pow G q i j)) hmid)
    (congMod_refl π (fps2Pow F q i j))
  rw [add_zero, add_comm (fps2Pow G q i j) (fps2Pow F q i j)] at h1
  exact h1

private def fps2Monom {A : Type} [CommRing A] (c : A) (a b : Nat) : FPS2 A :=
  fun i j => if i = a ∧ j = b then c else 0

private lemma fps2Pow_fps2Monom {A : Type} [CommRing A] (c : A) (a b k i j : Nat) :
    fps2Pow (fps2Monom c a b) k i j = if i = k * a ∧ j = k * b then c ^ k else 0 := by
  induction k generalizing i j with
  | zero => simp [fps2Pow, fps2One]
  | succ k ih =>
    simp only [fps2Pow, fps2Mul]
    by_cases hij : i = (k + 1) * a ∧ j = (k + 1) * b
    · rw [hij.1, hij.2, if_pos ⟨rfl, rfl⟩]
      have hka_lt : k * a < (k + 1) * a + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hkb_lt : k * b < (k + 1) * b + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      rw [sumRange_single (k := k * a) hka_lt]
      · rw [sumRange_single (k := k * b) hkb_lt]
        · have hsa : (k + 1) * a - k * a = a := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hsb : (k + 1) * b - k * b = b := by rw [Nat.add_mul, Nat.one_mul]; omega
          rw [ih, if_pos ⟨rfl, rfl⟩, fps2Monom, if_pos ⟨hsa, hsb⟩, pow_succ]
        · intro j1 _ hne
          rw [ih, if_neg (fun h => hne h.2), zero_mul]
      · intro i1 _ hne
        exact sumRange_eq_zero (fun j1 _ => by
          rw [ih, if_neg (fun h => hne h.1), zero_mul])
    · rw [if_neg hij]
      refine sumRange_eq_zero (fun i1 _ => sumRange_eq_zero (fun j1 _ => ?_))
      by_cases h1 : i1 = k * a ∧ j1 = k * b
      · rw [h1.1, h1.2]
        have hsub : ¬ (i - k * a = a ∧ j - k * b = b) := by
          intro h2
          apply hij
          constructor
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [Nat.add_mul, Nat.one_mul]; omega
        rw [fps2Monom, if_neg hsub, mul_zero]
      · rw [ih, if_neg h1, zero_mul]

private def fps2RowTrunc {A : Type} [CommRing A] (F : FPS2 A) (a : Nat) : Nat → FPS2 A
  | 0 => fps2Zero
  | n + 1 => fps2Add (fps2RowTrunc F a n) (fps2Monom (F a n) a n)

private lemma fps2RowTrunc_eq {A : Type} [CommRing A] (F : FPS2 A) (a n i j : Nat) :
    fps2RowTrunc F a n i j = if i = a ∧ j < n then F a j else 0 := by
  induction n with
  | zero => simp [fps2RowTrunc, fps2Zero]
  | succ n ih =>
    simp only [fps2RowTrunc, fps2Add, fps2Monom, ih]
    by_cases hi : i = a
    · rw [hi]
      by_cases hj : j = n
      · rw [hj]; simp
      · by_cases hlt : j < n
        · have hlt' : j < n + 1 := by omega
          simp [hlt, hlt', hj]
        · have hlt' : ¬ (j < n + 1) := by omega
          simp [hlt, hlt', hj]
    · simp [hi]

private def fps2BoxTrunc {A : Type} [CommRing A] (F : FPS2 A) (n : Nat) : Nat → FPS2 A
  | 0 => fps2Zero
  | m + 1 => fps2Add (fps2BoxTrunc F n m) (fps2RowTrunc F m n)

private lemma fps2BoxTrunc_eq {A : Type} [CommRing A] (F : FPS2 A) (n m i j : Nat) :
    fps2BoxTrunc F n m i j = if i < m ∧ j < n then F i j else 0 := by
  induction m with
  | zero => simp [fps2BoxTrunc, fps2Zero]
  | succ m ih =>
    simp only [fps2BoxTrunc, fps2Add, fps2RowTrunc_eq, ih]
    by_cases him : i = m
    · rw [him]
      by_cases hj : j < n
      · simp [hj]
      · simp [hj]
    · by_cases hlt : i < m
      · have hlt' : i < m + 1 := by omega
        by_cases hj : j < n
        · simp [hlt, hlt', him, hj]
        · simp [hlt, hlt', him, hj]
      · have hlt' : ¬ (i < m + 1) := by omega
        simp [hlt, hlt', him]

private lemma congMod_fps2Pow_q {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) (F : FPS2 A) (i j : Nat) :
    CongMod π (fps2Pow F q i j)
      (sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
        if i = q * a ∧ j = q * b then F a b else 0))) := by
  have heq : fps2Pow F q i j = fps2Pow (fps2BoxTrunc F (j + 1) (i + 1)) q i j := by
    refine fps2Pow_congr_box i j (fun a b ha hb => ?_) q i j (Nat.le_refl i) (Nat.le_refl j)
    rw [fps2BoxTrunc_eq, if_pos ⟨by omega, by omega⟩]
  rw [heq]
  have hrow : ∀ (a n : Nat),
      CongMod π (fps2Pow (fps2RowTrunc F a n) q i j)
        (sumRange n (fun b => if i = q * a ∧ j = q * b then F a b else 0)) := by
    intro a n
    induction n with
    | zero =>
      simp only [fps2RowTrunc, sumRange]
      rw [fps2Pow_fps2Zero (by have := hLT.1; omega)]
      exact congMod_refl π 0
    | succ n ih =>
      simp only [fps2RowTrunc, sumRange]
      have h1 := congMod_fps2Pow_add hLT (fps2RowTrunc F a n) (fps2Monom (F a n) a n) i j
      have h2 : CongMod π (fps2Pow (fps2Monom (F a n) a n) q i j)
          (if i = q * a ∧ j = q * n then F a n else 0) := by
        rw [fps2Pow_fps2Monom]
        by_cases h : i = q * a ∧ j = q * n
        · rw [if_pos h, if_pos h]
          exact hLT.2.2.2.2 (F a n)
        · rw [if_neg h, if_neg h]
          exact congMod_refl π 0
      exact congMod_trans h1 (congMod_add ih h2)
  have hbox : ∀ (m : Nat),
      CongMod π (fps2Pow (fps2BoxTrunc F (j + 1) m) q i j)
        (sumRange m (fun a => sumRange (j + 1) (fun b =>
          if i = q * a ∧ j = q * b then F a b else 0))) := by
    intro m
    induction m with
    | zero =>
      simp only [fps2BoxTrunc, sumRange]
      rw [fps2Pow_fps2Zero (by have := hLT.1; omega)]
      exact congMod_refl π 0
    | succ m ih =>
      simp only [fps2BoxTrunc, sumRange]
      have h1 := congMod_fps2Pow_add hLT (fps2BoxTrunc F (j + 1) m) (fps2RowTrunc F m (j + 1)) i j
      exact congMod_trans h1 (congMod_add ih (hrow m (j + 1)))
  exact hbox (i + 1)

private lemma congMod_fpsComp2_lt {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f)
    (F : FPS2 A) (hF0 : F 0 0 = 0) (i j : Nat) :
    CongMod π (fpsComp2 f F i j) (fps2PreComp F f f i j) := by
  have hLHS : CongMod π (fpsComp2 f F i j) (fps2Pow F q i j) := by
    simp only [fpsComp2]
    have h1 : CongMod π (sumRange (i + j + 1) (fun k => f k * fps2Pow F k i j))
        (sumRange (i + j + 1) (fun k => (if k = q then 1 else 0) * fps2Pow F k i j)) :=
      congMod_sumRange (fun k _ => congMod_mul (hf.2.2 k) (congMod_refl π _))
    refine congMod_trans h1 ?_
    by_cases hqd : q ≤ i + j
    · rw [sumRange_single (k := q) (by omega)]
      · simp [congMod_refl]
      · intro k _ hne; simp [hne]
    · rw [sumRange_eq_zero (fun k hk => by
        have hne : k ≠ q := by omega
        simp [hne])]
      rw [fps2Pow_zero_of_lt hF0 q i j (by omega)]
      exact congMod_refl π 0
  have hRHS : CongMod π (fps2PreComp F f f i j)
      (sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
        if i = q * a ∧ j = q * b then F a b else 0))) := by
    simp only [fps2PreComp]
    have hfX : ∀ k, CongMod π (f k) (fpsMonom (1 : A) q k) := fun k => hf.2.2 k
    refine congMod_sumRange (fun a _ => congMod_sumRange (fun b _ => ?_))
    have hpa := congMod_fpsPow hfX a i
    have hpb := congMod_fpsPow hfX b j
    rw [fpsPow_fpsMonom, one_pow] at hpa hpb
    have hmul := congMod_mul (congMod_mul (congMod_refl π (F a b)) hpa) hpb
    by_cases h : i = q * a ∧ j = q * b
    · have ha : i = a * q := by rw [Nat.mul_comm]; exact h.1
      have hb : j = b * q := by rw [Nat.mul_comm]; exact h.2
      rw [if_pos ha, if_pos hb, mul_one, mul_one] at hmul
      rw [if_pos h]
      exact hmul
    · rw [if_neg h]
      by_cases ha : i = a * q
      · have hb : j ≠ b * q := by
          intro hb'
          apply h
          exact ⟨by rw [Nat.mul_comm]; exact ha, by rw [Nat.mul_comm]; exact hb'⟩
        rw [if_neg hb, mul_zero] at hmul
        exact hmul
      · rw [if_neg ha, mul_zero, zero_mul] at hmul
        exact hmul
  exact congMod_trans hLHS (congMod_trans (congMod_fps2Pow_q hLT F i j) (congMod_symm hRHS))

private lemma biv_step_decomp {A : Type} [CommRing A] {π : A} {q : Nat}
    {f : FPS A} (hf : IsLubinTateSeries π q f)
    (F : FPS2 A) (hF0 : F 0 0 = 0) {i j : Nat} (hd : 2 ≤ i + j) :
    let Fprev : FPS2 A := fun a b => if a + b < i + j then F a b else 0
    fps2PreComp F f f i j - fpsComp2 f F i j =
      (π ^ (i + j) - π) * F i j + (fps2PreComp Fprev f f i j - fpsComp2 f Fprev i j) := by
  intro Fprev
  have hp0 : Fprev 0 0 = 0 := by simp [Fprev, show (0 : Nat) + 0 < i + j by omega, hF0]
  have hR : fps2PreComp F f f i j = F i j * π ^ (i + j) + fps2PreComp Fprev f f i j := by
    have hsum1 : sumRange i (fun a => sumRange (j + 1) (fun b =>
          F a b * fpsPow f a i * fpsPow f b j)) =
        sumRange i (fun a => sumRange (j + 1) (fun b =>
          Fprev a b * fpsPow f a i * fpsPow f b j)) := by
      refine sumRange_congr (fun a ha => sumRange_congr (fun b hb => ?_))
      have hab : a + b < i + j := by omega
      simp [Fprev, hab]
    have hsum2 : sumRange j (fun b => F i b * fpsPow f i i * fpsPow f b j) =
        sumRange j (fun b => Fprev i b * fpsPow f i i * fpsPow f b j) := by
      refine sumRange_congr (fun b hb => ?_)
      have hab : i + b < i + j := by omega
      simp [Fprev, hab]
    have hlast_prev : Fprev i j * fpsPow f i i * fpsPow f j j = 0 := by simp [Fprev]
    have hdiag : F i j * fpsPow f i i * fpsPow f j j = F i j * π ^ (i + j) := by
      rw [fpsPow_diag hf.1 i, fpsPow_diag hf.1 j, hf.2.1, mul_assoc, pow_add]
    change (sumRange i (fun a => sumRange (j + 1) (fun b => F a b * fpsPow f a i * fpsPow f b j)) +
            (sumRange j (fun b => F i b * fpsPow f i i * fpsPow f b j) +
              F i j * fpsPow f i i * fpsPow f j j)) =
           F i j * π ^ (i + j) +
           (sumRange i (fun a => sumRange (j + 1) (fun b => Fprev a b * fpsPow f a i * fpsPow f b j)) +
            (sumRange j (fun b => Fprev i b * fpsPow f i i * fpsPow f b j) +
              Fprev i j * fpsPow f i i * fpsPow f j j))
    rw [hsum1, hsum2, hlast_prev, add_zero, hdiag, ← add_assoc, add_comm]
  have hL : fpsComp2 f F i j = π * F i j + fpsComp2 f Fprev i j := by
    simp only [fpsComp2]
    have hq_split : ∀ (U : FPS2 A), U 0 0 = 0 →
        sumRange (i + j + 1) (fun k => f k * fps2Pow U k i j) =
          π * U i j + sumRange (i + j - 1) (fun r => f (r + 2) * fps2Pow U (r + 2) i j) := by
      intro U _
      have hd2 : i + j + 1 = ((i + j - 1) + 1) + 1 := by omega
      rw [hd2, sumRange_succ_shift, sumRange_succ_shift]
      rw [hf.1, zero_mul, zero_add, hf.2.1]
      have hp1 : fps2Pow U 1 i j = U i j := by simp [fps2Pow, fps2Mul_one_left]
      rw [hp1]
    rw [hq_split F hF0, hq_split Fprev hp0]
    have hprevij : Fprev i j = 0 := by simp [Fprev]
    rw [hprevij, mul_zero, zero_add]
    congr 1
    refine sumRange_congr (fun r _ => ?_)
    congr 1
    exact fps2Pow_congr_strict_deg hF0 hp0 (fun a b hab => by simp [Fprev, hab]) (by omega)
  rw [hR, hL, mul_comm (F i j) (π ^ (i + j))]
  simp only [sub_eq_add_neg, add_mul, neg_mul, ring_neg_add]
  rw [add_assoc, add_assoc]
  congr 1
  rw [← add_assoc, add_comm (fps2PreComp Fprev f f i j), add_assoc]

private lemma biv_lt_unique {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f)
    {F1 F2 : FPS2 A} (hF10 : F1 0 0 = 0) (hF20 : F2 0 0 = 0)
    (h10 : F1 1 0 = F2 1 0) (h01 : F1 0 1 = F2 0 1)
    (heq1 : fpsComp2 f F1 = fps2PreComp F1 f f) (heq2 : fpsComp2 f F2 = fps2PreComp F2 f f) :
    F1 = F2 := by
  have hdeg : ∀ d : Nat, ∀ i j : Nat, i + j = d → F1 i j = F2 i j := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hij
      match d with
      | 0 =>
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        rw [hi, hj, hF10, hF20]
      | 1 =>
        by_cases hi : i = 1
        · have hj : j = 0 := by omega
          rw [hi, hj, h10]
        · have hi0 : i = 0 := by omega
          have hj1 : j = 1 := by omega
          rw [hi0, hj1, h01]
      | d + 2 =>
        have hd1 := biv_step_decomp hf F1 hF10 (i := i) (j := j) (by omega)
        have hd2 := biv_step_decomp hf F2 hF20 (i := i) (j := j) (by omega)
        have hprev_eq : (fun a b => if a + b < i + j then F1 a b else 0) =
            (fun a b => if a + b < i + j then F2 a b else 0) := by
          funext a b
          by_cases hab : a + b < i + j
          · simp [hab, ih (a + b) (by omega) a b rfl]
          · simp [hab]
        have hz1 : fps2PreComp F1 f f i j - fpsComp2 f F1 i j = 0 := by rw [heq1, sub_self]
        have hz2 : fps2PreComp F2 f f i j - fpsComp2 f F2 i j = 0 := by rw [heq2, sub_self]
        rw [hz1] at hd1
        rw [hz2, ← hprev_eq] at hd2
        have hdiff : (π ^ (i + j) - π) * (F1 i j - F2 i j) = 0 := by
          rw [mul_sub]
          have h1' : (π ^ (i + j) - π) * F1 i j =
              -(fps2PreComp (fun a b => if a + b < i + j then F1 a b else 0) f f i j -
                fpsComp2 f (fun a b => if a + b < i + j then F1 a b else 0) i j) :=
            eq_neg_of_add_eq_zero_left hd1.symm
          have h2' : (π ^ (i + j) - π) * F2 i j =
              -(fps2PreComp (fun a b => if a + b < i + j then F1 a b else 0) f f i j -
                fpsComp2 f (fun a b => if a + b < i + j then F1 a b else 0) i j) :=
            eq_neg_of_add_eq_zero_left hd2.symm
          rw [h1', h2', sub_self]
        exact ring_sub_eq_zero (lt_cancel_coeff hLT (by omega) hdiff)
  funext i j
  exact hdeg (i + j) i j rfl

private noncomputable def bivLTBuild {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f) :
    Nat → Nat → A :=
  Nat.strongRec (fun d rec =>
    match d with
    | 0 => fun _ => 0
    | 1 => fun i => if i ≤ 1 then 1 else 0
    | d + 2 =>
      let Fprev : FPS2 A := fun a b =>
        if hab : 0 < a + b ∧ a + b < d + 2 then rec (a + b) hab.2 a else 0
      let hp0 : Fprev 0 0 = 0 := by simp [Fprev]
      fun i =>
        let j := d + 2 - i
        let hcong := congMod_fpsComp2_lt hLT hf Fprev hp0 i j
        let u := Classical.choose (hLT.2.2.1 (d + 1) (by omega))
        let t := Classical.choose (congMod_symm hcong)
        Neg.neg (u * t))

private noncomputable def bivLT {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f) : FPS2 A :=
  fun i j => bivLTBuild hLT hf (i + j) i

private lemma bivLT_zero {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f) :
    bivLT hLT hf 0 0 = 0 := by
  unfold bivLT bivLTBuild
  rw [Nat.strongRec]

private lemma bivLT_one_zero {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f) :
    bivLT hLT hf 1 0 = 1 := by
  unfold bivLT bivLTBuild
  rw [Nat.strongRec]
  simp

private lemma bivLT_zero_one {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f) :
    bivLT hLT hf 0 1 = 1 := by
  unfold bivLT bivLTBuild
  rw [Nat.strongRec]
  simp

private lemma bivLT_comm {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) {f : FPS A} (hf : IsLubinTateSeries π q f) :
    fpsComp2 f (bivLT hLT hf) = fps2PreComp (bivLT hLT hf) f f := by
  let F := bivLT hLT hf
  have hF0 : F 0 0 = 0 := bivLT_zero hLT hf
  have hF10 : F 1 0 = 1 := bivLT_one_zero hLT hf
  have hF01 : F 0 1 = 1 := bivLT_zero_one hLT hf
  funext i j
  change fpsComp2 f F i j = fps2PreComp F f f i j
  cases hd : i + j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    rw [hi, hj, fpsComp2_at_zero, fps2PreComp_at_zero, hf.1, hF0]
  | succ d1 =>
    cases d1 with
    | zero =>
      by_cases hi : i = 1
      · have hj : j = 0 := by omega
        rw [hi, hj, fpsComp2_at_one_zero, fps2PreComp_at_one_zero _ _ _ hf.1, hF10, mul_comm]
      · have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        rw [hi0, hj1, fpsComp2_at_zero_one, fps2PreComp_at_zero_one _ _ _ hf.1, hF01, mul_comm]
    | succ d =>
      have hdecomp := biv_step_decomp hf F hF0 (i := i) (j := j) (by omega)
      have hprev_eq : (fun a b => if a + b < i + j then F a b else 0) =
          (fun a b => if hab : 0 < a + b ∧ a + b < d + 2 then bivLTBuild hLT hf (a + b) a else 0) := by
        funext a b
        by_cases h0 : a + b = 0
        · have ha : a = 0 := by omega
          have hb : b = 0 := by omega
          rw [ha, hb]; simp [hF0]
        · by_cases hlt : a + b < d + 2
          · have hlt' : a + b < i + j := by omega
            have hpos : 0 < a + b := by omega
            simp [hlt', hlt, hpos, F, bivLT]
          · have hlt' : ¬ (a + b < i + j) := by omega
            simp [hlt', hlt]
      have hj_eq : d + 2 - i = j := by omega
      have hval : F i j =
          let Fprev : FPS2 A := fun a b =>
            if hab : 0 < a + b ∧ a + b < d + 2 then bivLTBuild hLT hf (a + b) a else 0
          let hp0 : Fprev 0 0 = 0 := by simp [Fprev]
          let hcong := congMod_fpsComp2_lt hLT hf Fprev hp0 i j
          let u := Classical.choose (hLT.2.2.1 (d + 1) (by omega))
          let t := Classical.choose (congMod_symm hcong)
          Neg.neg (u * t) := by
        change bivLTBuild hLT hf (i + j) i = _
        rw [hd]
        unfold bivLTBuild
        rw [Nat.strongRec]
        simp only [hj_eq]
      have hzero : fps2PreComp F f f i j - fpsComp2 f F i j = 0 := by
        rw [hdecomp, hprev_eq, hval, hd]
        let Fprev : FPS2 A := fun a b =>
          if hab : 0 < a + b ∧ a + b < d + 2 then bivLTBuild hLT hf (a + b) a else 0
        let hp0 : Fprev 0 0 = 0 := by simp [Fprev]
        exact lt_solve_step hLT (n := d + 2) (by omega) (congMod_fpsComp2_lt hLT hf Fprev hp0 i j)
      exact (ring_sub_eq_zero hzero).symm

/-!
## Section 9: Canonical Lubin–Tate Polynomial & Cyclic Torsion Reciprocity
-/

private lemma canonicalLT_isLT {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) : IsLubinTateSeries π q (canonicalLT π q) := by
  have hq : 2 ≤ q := hLT.1
  refine ⟨?_, ?_, ?_⟩
  · simp [canonicalLT, show (0 : Nat) ≠ 1 by omega, show (0 : Nat) ≠ q by omega]
  · simp [canonicalLT]
  · intro k
    by_cases hk1 : k = 1
    · rw [hk1]
      have h1q : (1 : Nat) ≠ q := by omega
      refine ⟨1, ?_⟩
      simp [canonicalLT, h1q, ring_sub_zero]
    · by_cases hkq : k = q
      · rw [hkq]
        refine ⟨0, ?_⟩
        simp [canonicalLT, show q ≠ 1 by omega]
      · refine ⟨0, ?_⟩
        simp [canonicalLT, hk1, hkq]

private lemma canonicalLT_iter {A : Type} [CommRing A] {π : A} {q : Nat}
    (hLT : IsLubinTateRing π q) (n : Nat) :
    fpsIter (canonicalLT π q) n 0 = 0 ∧ fpsIter (canonicalLT π q) n 1 = π ^ n := by
  have hf := canonicalLT_isLT hLT
  induction n with
  | zero => simp [fpsIter, fpsX]
  | succ n ih =>
    simp only [fpsIter]
    constructor
    · rw [fpsComp_at_zero, hf.1]
    · rw [fpsComp_at_one _ _ ih.1, hf.2.1, ih.2, pow_succ, mul_comm]

private lemma cyclic_torsion_reciprocity {A Λ : Type} [CommRing A] [AddCommGroup Λ]
    (π : A) (n : Nat) (smul : A → Λ → Λ) (gen : Λ)
    (h1 : ∀ x : Λ, smul 1 x = x)
    (hmul : ∀ a b : A, ∀ x : Λ, smul (a * b) x = smul a (smul b x))
    (hadd : ∀ a b : A, ∀ x : Λ, smul (a + b) x = smul a x + smul b x)
    (hgen : ∀ x : Λ, ∃ a : A, x = smul a gen)
    (hann : ∀ a : A, smul a gen = 0 ↔ ∃ c : A, a = π ^ n * c)
    (σ τ : Λ → Λ)
    (hσ : ∀ a : A, ∀ x : Λ, σ (smul a x) = smul a (σ x))
    (hτ : ∀ a : A, ∀ x : Λ, τ (smul a x) = smul a (τ x))
    (hσinv : ∃ σinv : Λ → Λ, ∀ x : Λ, σ (σinv x) = x ∧ σinv (σ x) = x)
    (_hτinv : ∃ τinv : Λ → Λ, ∀ x : Λ, τ (τinv x) = x ∧ τinv (τ x) = x) :
    (∃ u : A, (∀ x : Λ, σ x = smul u x) ∧ ∃ v c : A, u * v - 1 = π ^ n * c) ∧
    (∀ x : Λ, σ (τ x) = τ (σ x)) := by
  have hsmul0 : ∀ x : Λ, smul 0 x = 0 := by
    intro x
    have h0 : smul (0 + 0) x = smul 0 x + smul 0 x := hadd 0 0 x
    rw [add_zero] at h0
    have h0' : smul 0 x + -(smul 0 x) = (smul 0 x + smul 0 x) + -(smul 0 x) :=
      congrArg (· + -(smul 0 x)) h0
    rw [add_neg_cancel, add_assoc, add_neg_cancel, add_zero] at h0'
    exact h0'.symm
  have hsmul_neg : ∀ a : A, ∀ x : Λ, smul (-a) x = -(smul a x) := by
    intro a x
    have h0 : smul a x + smul (-a) x = 0 := by
      rw [← hadd, add_neg_cancel, hsmul0]
    exact ring_eq_neg_of_add_eq_zero_right h0
  rcases hgen (σ gen) with ⟨u, hu⟩
  rcases hgen (τ gen) with ⟨w, hw⟩
  have hσ_eq : ∀ x : Λ, σ x = smul u x := by
    intro x
    rcases hgen x with ⟨a, rfl⟩
    rw [hσ, hu, ← hmul, mul_comm a u, hmul]
  have hτ_eq : ∀ x : Λ, τ x = smul w x := by
    intro x
    rcases hgen x with ⟨a, rfl⟩
    rw [hτ, hw, ← hmul, mul_comm a w, hmul]
  constructor
  · rcases hσinv with ⟨σinv, hinv⟩
    rcases hgen (σinv gen) with ⟨v, hv⟩
    have huv : smul (u * v - 1) gen = 0 := by
      rw [sub_eq_add_neg, hadd, hsmul_neg, hmul, ← hv, ← hσ_eq, (hinv gen).1, h1, add_neg_cancel]
    rcases (hann (u * v - 1)).mp huv with ⟨c, hc⟩
    exact ⟨u, hσ_eq, v, c, hc⟩
  · intro x
    rw [hσ_eq, hτ_eq, hσ_eq, hτ_eq, ← hmul, ← hmul, mul_comm u w]

/-!
## Section 10: Main Theorem Assembly
-/

private lemma main_proof : type_of% @OMA.S_mo_328341.main := by
  constructor
  · intro A _ π q hLT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g hf hg a
      exact univ_lt_exists_unique hLT hf hg a
    · intro f g hf hg
      let φ := univLTBuild hLT hg hf 1
      let ψ := univLTBuild hLT hf hg 1
      have hφ0 : φ 0 = 0 := univLTBuild_zero hLT hg hf 1
      have hφ1 : φ 1 = 1 := univLTBuild_one hLT hg hf 1
      have hψ0 : ψ 0 = 0 := univLTBuild_zero hLT hf hg 1
      have hψ1 : ψ 1 = 1 := univLTBuild_one hLT hf hg 1
      have hφc : fpsComp g φ = fpsComp φ f := univLTBuild_comm hLT hg hf 1
      have hψc : fpsComp f ψ = fpsComp ψ g := univLTBuild_comm hLT hf hg 1
      have hφψ : fpsComp φ ψ = fpsX := by
        refine univ_lt_unique hLT hg hg ?_ rfl ?_ ?_ ?_
        · rw [fpsComp_at_zero, hφ0]
        · rw [fpsComp_at_one φ ψ hψ0, hφ1, hψ1, mul_one]; rfl
        · rw [← fpsComp_assoc g φ ψ hφ0 hψ0, hφc, fpsComp_assoc φ f ψ hf.1 hψ0,
              hψc, ← fpsComp_assoc φ ψ g hψ0 hg.1]
        · rw [fpsComp_fpsX_right, fpsComp_fpsX_left g hg.1]
      have hψφ : fpsComp ψ φ = fpsX := by
        refine univ_lt_unique hLT hf hf ?_ rfl ?_ ?_ ?_
        · rw [fpsComp_at_zero, hψ0]
        · rw [fpsComp_at_one ψ φ hφ0, hψ1, hφ1, mul_one]; rfl
        · rw [← fpsComp_assoc f ψ φ hψ0 hφ0, hψc, fpsComp_assoc ψ g φ hg.1 hφ0,
              hφc, ← fpsComp_assoc ψ φ f hφ0 hf.1]
        · rw [fpsComp_fpsX_right, fpsComp_fpsX_left f hf.1]
      exact ⟨φ, ψ, hφ0, hφ1, hψ0, hψ1, hφc, hψc, hφψ, hψφ⟩
    · intro f hf
      let endF : A → FPS A := fun a => univLTBuild hLT hf hf a
      let F : FPS2 A := bivLT hLT hf
      have hend : ∀ a : A, endF a 0 = 0 ∧ endF a 1 = a ∧ fpsComp f (endF a) = fpsComp (endF a) f :=
        fun a => ⟨univLTBuild_zero hLT hf hf a, univLTBuild_one hLT hf hf a,
          univLTBuild_comm hLT hf hf a⟩
      have hend0 : endF 0 = fpsZero := by
        refine univ_lt_unique hLT hf hf (hend 0).1 rfl (hend 0).2.1 (hend 0).2.2 ?_
        rw [fpsComp_zero_right hf.1, fpsComp_zero_left]
      have hend1 : endF 1 = fpsX := by
        refine univ_lt_unique hLT hf hf (hend 1).1 rfl (hend 1).2.1 (hend 1).2.2 ?_
        rw [fpsComp_fpsX_right, fpsComp_fpsX_left f hf.1]
      have hendπ : endF π = f := by
        refine univ_lt_unique hLT hf hf (hend π).1 hf.1 ?_ (hend π).2.2 rfl
        rw [(hend π).2.1, hf.2.1]
      have hend_mul : ∀ a b : A, endF (a * b) = fpsComp (endF a) (endF b) := by
        intro a b
        refine univ_lt_unique hLT hf hf (hend (a * b)).1 ?_ ?_ (hend (a * b)).2.2 ?_
        · rw [fpsComp_at_zero, (hend a).1]
        · rw [fpsComp_at_one _ _ (hend b).1, (hend a).2.1, (hend b).2.1, (hend (a * b)).2.1]
        · rw [← fpsComp_assoc f (endF a) (endF b) (hend a).1 (hend b).1, (hend a).2.2,
              fpsComp_assoc (endF a) f (endF b) hf.1 (hend b).1, (hend b).2.2,
              ← fpsComp_assoc (endF a) (endF b) f (hend b).1 hf.1]
      have hend_comm : ∀ a b : A, fpsComp (endF a) (endF b) = fpsComp (endF b) (endF a) := by
        intro a b
        rw [← hend_mul, ← hend_mul, mul_comm]
      have hF0 : F 0 0 = 0 := bivLT_zero hLT hf
      have hF10 : F 1 0 = 1 := bivLT_one_zero hLT hf
      have hF01 : F 0 1 = 1 := bivLT_zero_one hLT hf
      have hFc : fpsComp2 f F = fps2PreComp F f f := bivLT_comm hLT hf
      have hFuniq : ∀ F' : FPS2 A, F' 0 0 = 0 → F' 1 0 = 1 → F' 0 1 = 1 →
          fpsComp2 f F' = fps2PreComp F' f f → F' = F := by
        intro F' h0 h10 h01 hc
        exact biv_lt_unique hLT hf h0 hF0 (by rw [h10, hF10]) (by rw [h01, hF01]) hc hFc
      have hFsymm : ∀ i j : Nat, F i j = F j i := by
        let FT : FPS2 A := fun i j => F j i
        have hFT : FT = F := by
          refine hFuniq FT hF0 hF01 hF10 ?_
          funext i j
          have h1 : fpsComp2 f FT i j = fpsComp2 f F j i := by
            simp only [fpsComp2]
            have hcomm : i + j + 1 = j + i + 1 := by omega
            rw [hcomm]
            refine sumRange_congr (fun k _ => ?_)
            rw [fps2Pow_transpose F k i j]
          have h2 : fps2PreComp FT f f i j = fps2PreComp F f f j i := by
            simp only [fps2PreComp]
            rw [sumRange_comm]
            refine sumRange_congr (fun b _ => sumRange_congr (fun a _ => ?_))
            rw [mul_assoc, mul_comm (fpsPow f a i) (fpsPow f b j), ← mul_assoc]
          rw [h1, h2, hFc]
        intro i j
        have := congrFun (congrFun hFT i) j
        exact this.symm
      have hEndHom : ∀ a : A, fpsComp2 (endF a) F = fps2PreComp F (endF a) (endF a) := by
        intro a
        let G1 := fpsComp2 (endF a) F
        let G2 := fps2PreComp F (endF a) (endF a)
        have hG10 : G1 0 0 = 0 := by dsimp only [G1]; rw [fpsComp2_at_zero, (hend a).1]
        have hG20 : G2 0 0 = 0 := by dsimp only [G2]; rw [fps2PreComp_at_zero, hF0]
        have hG10' : G1 1 0 = G2 1 0 := by
          dsimp only [G1, G2]
          rw [fpsComp2_at_one_zero, fps2PreComp_at_one_zero _ _ _ (hend a).1, hF10, mul_comm]
        have hG01' : G1 0 1 = G2 0 1 := by
          dsimp only [G1, G2]
          rw [fpsComp2_at_zero_one, fps2PreComp_at_zero_one _ _ _ (hend a).1, hF01, mul_comm]
        have hG1c : fpsComp2 f G1 = fps2PreComp G1 f f := by
          calc
            fpsComp2 f (fpsComp2 (endF a) F)
                = fpsComp2 (fpsComp f (endF a)) F := fpsComp2_fpsComp2 f (endF a) F (hend a).1 hF0
            _ = fpsComp2 (fpsComp (endF a) f) F := by rw [(hend a).2.2]
            _ = fpsComp2 (endF a) (fpsComp2 f F) := (fpsComp2_fpsComp2 (endF a) f F hf.1 hF0).symm
            _ = fpsComp2 (endF a) (fps2PreComp F f f) := by rw [hFc]
            _ = fps2PreComp (fpsComp2 (endF a) F) f f :=
              fpsComp2_fps2PreComp (endF a) F f f hF0 hf.1 hf.1
        have hG2c : fpsComp2 f G2 = fps2PreComp G2 f f := by
          calc
            fpsComp2 f (fps2PreComp F (endF a) (endF a))
                = fps2PreComp (fpsComp2 f F) (endF a) (endF a) :=
                  fpsComp2_fps2PreComp f F (endF a) (endF a) hF0 (hend a).1 (hend a).1
            _ = fps2PreComp (fps2PreComp F f f) (endF a) (endF a) := by rw [hFc]
            _ = fps2PreComp F (fpsComp f (endF a)) (fpsComp f (endF a)) :=
                  fps2PreComp_fps2PreComp F f f (endF a) (endF a) hf.1 hf.1 (hend a).1 (hend a).1
            _ = fps2PreComp F (fpsComp (endF a) f) (fpsComp (endF a) f) := by rw [(hend a).2.2]
            _ = fps2PreComp (fps2PreComp F (endF a) (endF a)) f f :=
                  (fps2PreComp_fps2PreComp F (endF a) (endF a) f f (hend a).1 (hend a).1 hf.1 hf.1).symm
        exact biv_lt_unique hLT hf hG10 hG20 hG10' hG01' hG1c hG2c
      have hDiagAdd : ∀ a b : A, fps2Diag F (endF a) (endF b) = endF (a + b) := by
        intro a b
        let h := fps2Diag F (endF a) (endF b)
        have hh0 : h 0 = 0 := by dsimp only [h]; rw [fps2Diag_at_zero, hF0]
        have hh1 : h 1 = a + b := by
          dsimp only [h]
          rw [fps2Diag_at_one F (endF a) (endF b) hF0 (hend a).1 (hend b).1,
              hF10, hF01, (hend a).2.1, (hend b).2.1, one_mul, one_mul]
        have hhc : fpsComp f h = fpsComp h f := by
          calc
            fpsComp f (fps2Diag F (endF a) (endF b))
                = fps2Diag (fpsComp2 f F) (endF a) (endF b) :=
                  fpsComp_fps2Diag f F (endF a) (endF b) hF0 (hend a).1 (hend b).1
            _ = fps2Diag (fps2PreComp F f f) (endF a) (endF b) := by rw [hFc]
            _ = fps2Diag F (fpsComp f (endF a)) (fpsComp f (endF b)) :=
                  fps2Diag_fps2PreComp F f f (endF a) (endF b) hf.1 hf.1 (hend a).1 (hend b).1
            _ = fps2Diag F (fpsComp (endF a) f) (fpsComp (endF b) f) := by
                  rw [(hend a).2.2, (hend b).2.2]
            _ = fpsComp (fps2Diag F (endF a) (endF b)) f :=
                  fps2Diag_fpsComp F (endF a) (endF b) f (hend a).1 (hend b).1 hf.1
        exact univ_lt_unique hLT hf hf hh0 (hend (a + b)).1
          (by change h 1 = endF (a + b) 1; rw [hh1, (hend (a + b)).2.1]) hhc (hend (a + b)).2.2
      have hIdRight : fps2Diag F fpsX fpsZero = fpsX := by
        rw [← hend1, ← hend0, hDiagAdd 1 0, add_zero]
      have hIdLeft : fps2Diag F fpsZero fpsX = fpsX := by
        rw [← hend0, ← hend1, hDiagAdd 0 1, zero_add]
      have hInv : fps2Diag F fpsX (endF (-1)) = fpsZero := by
        rw [← hend1, hDiagAdd 1 (-1), add_neg_cancel, hend0]
      exact ⟨endF, F, hend, hend0, hend1, hendπ, hend_mul, hend_comm,
        hF0, hF10, hF01, hFc, hFuniq, hFsymm, hIdRight, hIdLeft, hEndHom, hDiagAdd, hInv⟩
    · exact ⟨canonicalLT_isLT hLT, canonicalLT_iter hLT⟩
  · intro A Λ _ _ π n smul gen h1 hmul hadd hgen hann σ τ hσ hτ hσinv hτinv
    exact cyclic_torsion_reciprocity π n smul gen h1 hmul hadd hgen hann σ τ hσ hτ hσinv hτinv

end OMA.S_mo_328341

theorem OMA.solution : type_of% @OMA.S_mo_328341.main := OMA.S_mo_328341.main_proof
