import OMAStatements.S_mo_433126
import Mathlib.Logic.Basic

namespace OMA.P_mo_433126

open OMA.S_mo_433126

private theorem strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have aux : ∀ n m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ k ih =>
      intro m hm
      if hlt : m < k then
        exact ih m hlt
      else
        have heq : m = k := by omega
        subst heq
        exact h m ih
  intro n
  exact aux (n + 1) n (Nat.lt_succ_self n)

/-! ## Section 1: Finite sums (`sumNat`) -/

private theorem sumNat_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k < n → f k = g k) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem sumNat_zero {n : Nat} {f : Nat → Int}
    (h : ∀ k, k < n → f k = 0) : sumNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]
    omega

private theorem sumNat_add (n : Nat) (f g : Nat → Int) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih]
    omega

private theorem sumNat_sub (n : Nat) (f g : Nat → Int) :
    sumNat n (fun k => f k - g k) = sumNat n f - sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih]
    omega

private theorem sumNat_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNat n (fun k => c * f k) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    rw [ih, Int.mul_add]

private theorem sumNat_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumNat n (fun k => f k * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    rw [ih, Int.add_mul]

private theorem sumNat_succ_shift (n : Nat) (f : Nat → Int) :
    sumNat (n + 1) f = f 0 + sumNat n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    change sumNat (m + 1) f + f (m + 1) = f 0 + (sumNat m (fun k => f (k + 1)) + f (m + 1))
    rw [ih]
    omega

private theorem sumNat_rev (n : Nat) (f : Nat → Int) :
    sumNat n (fun k => f (n - 1 - k)) = sumNat n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [sumNat_succ_shift]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have hrest :
        sumNat m (fun k => f (m + 1 - 1 - (k + 1))) =
        sumNat m (fun k => f (m - 1 - k)) := by
      apply sumNat_congr
      intro k hk
      have heq : m + 1 - 1 - (k + 1) = m - 1 - k := by omega
      rw [heq]
    rw [hrest, ih f]
    simp only [sumNat]
    omega

private theorem sumNat_single {n m : Nat} {f : Nat → Int}
    (hm : m < n) (hz : ∀ k, k < n → k ≠ m → f k = 0) :
    sumNat n f = f m := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumNat]
    if hmk : m = k then
      subst hmk
      have h1 : sumNat m f = 0 :=
        sumNat_zero (fun j hj => hz j (Nat.lt_succ_of_lt hj) (by omega))
      rw [h1]
      omega
    else
      have hmlt : m < k := by omega
      rw [ih hmlt (fun j hj hne => hz j (Nat.lt_succ_of_lt hj) hne),
          hz k (Nat.lt_succ_self k) (fun heq => hmk heq.symm)]
      omega

private theorem sumNat_truncate {m n : Nat} {f : Nat → Int}
    (hmn : m ≤ n) (hz : ∀ k, m ≤ k → k < n → f k = 0) :
    sumNat n f = sumNat m f := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ k ih =>
    if hmk : m = k + 1 then
      subst hmk
      rfl
    else
      have hmle : m ≤ k := by omega
      simp only [sumNat]
      rw [ih hmle (fun j hj1 hj2 => hz j hj1 (Nat.lt_succ_of_lt hj2)),
          hz k hmle (Nat.lt_succ_self k)]
      omega

private theorem sumNat_swap_rect (m n : Nat) (F : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => F i j)) =
    sumNat n (fun j => sumNat m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    symm
    exact sumNat_zero (fun _ _ => rfl)
  | succ m' ih =>
    simp only [sumNat]
    rw [ih, ← sumNat_add]

private theorem sumNat_swap_tri (n : Nat) (F : Nat → Nat → Nat → Int) :
    sumNat (n + 1) (fun i => sumNat (i + 1) (fun j => F j (i - j) (n - i))) =
    sumNat (n + 1) (fun j => sumNat (n - j + 1) (fun k => F j k (n - j - k))) := by
  induction n generalizing F with
  | zero => simp [sumNat]
  | succ m ih =>
    change
      sumNat (m + 1) (fun i => sumNat (i + 1) (fun j => F j (i - j) (m + 1 - i))) +
        (sumNat (m + 1) (fun j => F j (m + 1 - j) (m + 1 - (m + 1))) +
          F (m + 1) (m + 1 - (m + 1)) (m + 1 - (m + 1))) =
      sumNat (m + 1) (fun j => sumNat (m + 1 - j + 1) (fun k => F j k (m + 1 - j - k))) +
        sumNat (m + 1 - (m + 1) + 1) (fun k => F (m + 1) k (m + 1 - (m + 1) - k))
    have hfirst :
        sumNat (m + 1) (fun i => sumNat (i + 1) (fun j => F j (i - j) (m + 1 - i))) =
        sumNat (m + 1) (fun j => sumNat (m - j + 1) (fun k => F j k (m + 1 - j - k))) := by
      have h1 :
          sumNat (m + 1) (fun i => sumNat (i + 1) (fun j => F j (i - j) (m + 1 - i))) =
          sumNat (m + 1) (fun i => sumNat (i + 1) (fun j => F j (i - j) (m - i + 1))) := by
        apply sumNat_congr
        intro i hi
        apply sumNat_congr
        intro j _
        have heq : m + 1 - i = m - i + 1 := by omega
        rw [heq]
      rw [h1, ih (fun j k l => F j k (l + 1))]
      apply sumNat_congr
      intro j hj
      apply sumNat_congr
      intro k hk
      have heq : m - j - k + 1 = m + 1 - j - k := by omega
      rw [heq]
    rw [hfirst]
    have hsplit :
        sumNat (m + 1) (fun j => sumNat (m - j + 1) (fun k => F j k (m + 1 - j - k))) +
          (sumNat (m + 1) (fun j => F j (m + 1 - j) (m + 1 - (m + 1))) +
            F (m + 1) (m + 1 - (m + 1)) (m + 1 - (m + 1))) =
        (sumNat (m + 1) (fun j => sumNat (m - j + 1) (fun k => F j k (m + 1 - j - k))) +
          sumNat (m + 1) (fun j => F j (m + 1 - j) 0)) +
          F (m + 1) 0 0 := by
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
      omega
    rw [hsplit, ← sumNat_add]
    have hcomb :
        sumNat (m + 1) (fun j =>
          sumNat (m - j + 1) (fun k => F j k (m + 1 - j - k)) + F j (m + 1 - j) 0) =
        sumNat (m + 1) (fun j =>
          sumNat (m + 1 - j + 1) (fun k => F j k (m + 1 - j - k))) := by
      apply sumNat_congr
      intro j hj
      have hlen : m + 1 - j = m - j + 1 := by omega
      rw [hlen]
      change
        sumNat (m - j + 1) (fun k => F j k (m - j + 1 - k)) + F j (m - j + 1) 0 =
        sumNat (m - j + 1) (fun k => F j k (m - j + 1 - k)) + F j (m - j + 1) (m - j + 1 - (m - j + 1))
      have hz : m - j + 1 - (m - j + 1) = 0 := by omega
      rw [hz]
    rw [hcomb]
    have hlast :
        sumNat (m + 1 - (m + 1) + 1) (fun k => F (m + 1) k (m + 1 - (m + 1) - k)) =
        F (m + 1) 0 0 := by
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
      simp [sumNat]
    rw [hlast]

/-! ## Section 2: Formal power series (`FPS`) algebra -/

private theorem fpsRefl (f : FPS) : FPSEq f f := fun _ => rfl

private theorem fpsSymm {f g : FPS} (h : FPSEq f g) : FPSEq g f :=
  fun n => (h n).symm

private theorem fpsTrans {f g h : FPS} (h1 : FPSEq f g) (h2 : FPSEq g h) : FPSEq f h :=
  fun n => (h1 n).trans (h2 n)

private theorem fpsAdd_congr {f1 f2 g1 g2 : FPS}
    (hf : FPSEq f1 f2) (hg : FPSEq g1 g2) : FPSEq (fpsAdd f1 g1) (fpsAdd f2 g2) :=
  fun n => by simp only [fpsAdd, hf n, hg n]

private theorem fpsSub_congr {f1 f2 g1 g2 : FPS}
    (hf : FPSEq f1 f2) (hg : FPSEq g1 g2) : FPSEq (fpsSub f1 g1) (fpsSub f2 g2) :=
  fun n => by simp only [fpsSub, hf n, hg n]

private theorem fpsScale_congr {c : Int} {f g : FPS}
    (h : FPSEq f g) : FPSEq (fpsScale c f) (fpsScale c g) :=
  fun n => by simp only [fpsScale, h n]

private theorem fpsMul_congr {f1 f2 g1 g2 : FPS}
    (hf : FPSEq f1 f2) (hg : FPSEq g1 g2) : FPSEq (fpsMul f1 g1) (fpsMul f2 g2) := by
  intro n
  simp only [fpsMul]
  apply sumNat_congr
  intro k _
  rw [hf k, hg (n - k)]

private theorem fpsPow_congr {f g : FPS} (h : FPSEq f g) (k : Nat) :
    FPSEq (fpsPow f k) (fpsPow g k) := by
  induction k with
  | zero => exact fpsRefl _
  | succ k' ih => exact fpsMul_congr ih h

private theorem fpsShift_congr {f g : FPS} (h : FPSEq f g) :
    FPSEq (fpsShift f) (fpsShift g) := by
  intro n
  cases n with
  | zero => rfl
  | succ k => exact h k

private theorem fpsMul_comm (f g : FPS) : FPSEq (fpsMul f g) (fpsMul g f) := by
  intro n
  simp only [fpsMul]
  rw [← sumNat_rev (n + 1) (fun k => f k * g (n - k))]
  apply sumNat_congr
  intro k hk
  have h1 : n + 1 - 1 - k = n - k := by omega
  have h2 : n - (n - k) = k := by omega
  rw [h1, h2, Int.mul_comm]

private theorem fpsMul_assoc (f g h : FPS) :
    FPSEq (fpsMul (fpsMul f g) h) (fpsMul f (fpsMul g h)) := by
  intro n
  simp only [fpsMul]
  have hL :
      sumNat (n + 1) (fun i => sumNat (i + 1) (fun j => f j * g (i - j)) * h (n - i)) =
      sumNat (n + 1) (fun i => sumNat (i + 1) (fun j => f j * g (i - j) * h (n - i))) := by
    apply sumNat_congr
    intro i _
    rw [← sumNat_mul_right]
  have hR :
      sumNat (n + 1) (fun j => f j * sumNat (n - j + 1) (fun k => g k * h (n - j - k))) =
      sumNat (n + 1) (fun j => sumNat (n - j + 1) (fun k => f j * (g k * h (n - j - k)))) := by
    apply sumNat_congr
    intro j _
    rw [← sumNat_mul_left]
  rw [hL, hR, sumNat_swap_tri n (fun j k l => f j * g k * h l)]
  apply sumNat_congr
  intro j _
  apply sumNat_congr
  intro k _
  exact Int.mul_assoc _ _ _

private theorem fpsMul_one_left (f : FPS) : FPSEq (fpsMul (fpsConst 1) f) f := by
  intro n
  simp only [fpsMul]
  rw [sumNat_single (m := 0) (by omega) (fun k _ hne => by
    cases k with
    | zero => exact False.elim (hne rfl)
    | succ _ => simp [fpsConst])]
  simp [fpsConst]

private theorem fpsMul_one_right (f : FPS) : FPSEq (fpsMul f (fpsConst 1)) f :=
  fpsTrans (fpsMul_comm f (fpsConst 1)) (fpsMul_one_left f)

private theorem fpsMul_add_left (f g h : FPS) :
    FPSEq (fpsMul f (fpsAdd g h)) (fpsAdd (fpsMul f g) (fpsMul f h)) := by
  intro n
  simp only [fpsMul, fpsAdd]
  rw [← sumNat_add]
  apply sumNat_congr
  intro k _
  exact Int.mul_add _ _ _

private theorem fpsMul_add_right (f g h : FPS) :
    FPSEq (fpsMul (fpsAdd f g) h) (fpsAdd (fpsMul f h) (fpsMul g h)) := by
  intro n
  simp only [fpsMul, fpsAdd]
  rw [← sumNat_add]
  apply sumNat_congr
  intro k _
  exact Int.add_mul _ _ _

private theorem fpsMul_sub_left (f g h : FPS) :
    FPSEq (fpsMul f (fpsSub g h)) (fpsSub (fpsMul f g) (fpsMul f h)) := by
  intro n
  simp only [fpsMul, fpsSub]
  rw [← sumNat_sub]
  apply sumNat_congr
  intro k _
  exact Int.mul_sub _ _ _

private theorem fpsMul_sub_right (f g h : FPS) :
    FPSEq (fpsMul (fpsSub f g) h) (fpsSub (fpsMul f h) (fpsMul g h)) := by
  intro n
  simp only [fpsMul, fpsSub]
  rw [← sumNat_sub]
  apply sumNat_congr
  intro k _
  exact Int.sub_mul _ _ _

private theorem fpsMul_scale_left (c : Int) (f g : FPS) :
    FPSEq (fpsMul (fpsScale c f) g) (fpsScale c (fpsMul f g)) := by
  intro n
  simp only [fpsMul, fpsScale]
  rw [← sumNat_mul_left]
  apply sumNat_congr
  intro k _
  exact Int.mul_assoc _ _ _

private theorem fpsMul_shift_left (f g : FPS) :
    FPSEq (fpsMul (fpsShift f) g) (fpsShift (fpsMul f g)) := by
  intro n
  cases n with
  | zero => simp [fpsMul, fpsShift, sumNat]
  | succ m =>
    simp only [fpsMul, fpsShift]
    rw [sumNat_succ_shift]
    simp only [Int.zero_mul, Int.zero_add]
    apply sumNat_congr
    intro k _
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub]

private theorem fpsMul_shift_right (f g : FPS) :
    FPSEq (fpsMul f (fpsShift g)) (fpsShift (fpsMul f g)) :=
  fpsTrans (fpsMul_comm f (fpsShift g))
    (fpsTrans (fpsMul_shift_left g f) (fpsShift_congr (fpsMul_comm g f)))

private theorem fpsShift_one : FPSEq (fpsShift (fpsConst 1)) fpsX := by
  intro n
  cases n with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ _ => rfl

private theorem fpsPow_add (f : FPS) (a b : Nat) :
    FPSEq (fpsPow f (a + b)) (fpsMul (fpsPow f a) (fpsPow f b)) := by
  induction b with
  | zero =>
    simpa [fpsPow] using fpsSymm (fpsMul_one_right (fpsPow f a))
  | succ b' ih =>
    have hstep : a + (b' + 1) = (a + b') + 1 := by omega
    rw [hstep]
    simp only [fpsPow]
    exact fpsTrans (fpsMul_congr ih (fpsRefl f)) (fpsMul_assoc (fpsPow f a) (fpsPow f b') f)

private theorem fpsPow_mul (f g : FPS) (k : Nat) :
    FPSEq (fpsPow (fpsMul f g) k) (fpsMul (fpsPow f k) (fpsPow g k)) := by
  induction k with
  | zero =>
    simp only [fpsPow]
    exact fpsSymm (fpsMul_one_left (fpsConst 1))
  | succ k' ih =>
    simp only [fpsPow]
    have h1 : FPSEq (fpsMul (fpsPow (fpsMul f g) k') (fpsMul f g))
        (fpsMul (fpsMul (fpsPow f k') (fpsPow g k')) (fpsMul f g)) :=
      fpsMul_congr ih (fpsRefl _)
    have h2' : FPSEq (fpsMul (fpsMul (fpsPow f k') (fpsPow g k')) (fpsMul f g))
        (fpsMul (fpsMul (fpsPow f k') f) (fpsMul (fpsPow g k') g)) :=
      fpsTrans (fpsMul_assoc _ _ _)
        (fpsTrans
          (fpsMul_congr (fpsRefl _)
            (fpsTrans (fpsSymm (fpsMul_assoc _ _ _))
              (fpsTrans (fpsMul_congr (fpsMul_comm _ _) (fpsRefl _))
                (fpsMul_assoc _ _ _))))
          (fpsSymm (fpsMul_assoc _ _ _)))
    exact fpsTrans h1 h2'

private theorem fpsPow_one (f : FPS) : FPSEq (fpsPow f 1) f :=
  fpsMul_one_left f

private theorem fpsPow_const_one (k : Nat) : FPSEq (fpsPow (fpsConst 1) k) (fpsConst 1) := by
  induction k with
  | zero => exact fpsRefl _
  | succ k' ih =>
    simp only [fpsPow]
    exact fpsTrans (fpsMul_congr ih (fpsRefl _)) (fpsMul_one_left _)

private theorem fpsMul_eq_upto {n : Nat} {f1 f2 g1 g2 : FPS}
    (hf : ∀ m, m ≤ n → f1 m = f2 m) (hg : ∀ m, m ≤ n → g1 m = g2 m) :
    fpsMul f1 g1 n = fpsMul f2 g2 n := by
  simp only [fpsMul]
  apply sumNat_congr
  intro k hk
  rw [hf k (by omega), hg (n - k) (by omega)]

private theorem fpsPow_eq_upto {n : Nat} {f g : FPS}
    (h : ∀ m, m ≤ n → f m = g m) (k : Nat) :
    ∀ m, m ≤ n → fpsPow f k m = fpsPow g k m := by
  induction k with
  | zero => intro m _; rfl
  | succ k' ih =>
    intro m hm
    exact fpsMul_eq_upto (fun j hj => ih j (by omega)) (fun j hj => h j (by omega))

private theorem fpsMul_vanish_eq_lt {n : Nat} {f1 f2 g1 g2 : FPS}
    (hf0 : f1 0 = 0) (hf0' : f2 0 = 0) (hg0 : g1 0 = 0) (hg0' : g2 0 = 0)
    (hf : ∀ m, m < n → f1 m = f2 m) (hg : ∀ m, m < n → g1 m = g2 m) :
    fpsMul f1 g1 n = fpsMul f2 g2 n := by
  simp only [fpsMul]
  apply sumNat_congr
  intro k hk
  if hk0 : k = 0 then
    subst hk0
    rw [hf0, hf0']
    simp
  else if hkn : k = n then
    subst hkn
    have hsub : k - k = 0 := by omega
    rw [hsub, hg0, hg0']
    simp
  else
    rw [hf k (by omega), hg (n - k) (by omega)]

private theorem fpsPow_vanish_lt {g : FPS} (hg0 : g 0 = 0) :
    ∀ k n, n < k → fpsPow g k n = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k' ih =>
    intro n hn
    simp only [fpsPow, fpsMul]
    apply sumNat_zero
    intro j hj
    if hjk : j < k' then
      rw [ih j hjk]
      simp
    else
      have hnj : n - j = 0 := by omega
      rw [hnj, hg0]
      simp

private theorem fpsPow_zero_of_zero {g : FPS} (hg0 : g 0 = 0) {k : Nat} (hk : k ≥ 1) :
    fpsPow g k 0 = 0 :=
  fpsPow_vanish_lt hg0 k 0 (by omega)

private theorem fpsPow_vanish_eq_lt {n : Nat} {f g : FPS}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (h : ∀ m, m < n → f m = g m) :
    ∀ k, k ≥ 2 → fpsPow f k n = fpsPow g k n := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => omega
    | succ k'' =>
      cases k'' with
      | zero =>
        change fpsMul (fpsPow f 1) f n = fpsMul (fpsPow g 1) g n
        have hmul := fpsMul_vanish_eq_lt (n := n) (f1 := f) (f2 := g) (g1 := f) (g2 := g)
          hf0 hg0 hf0 hg0 h h
        have hl : fpsMul (fpsPow f 1) f n = fpsMul f f n :=
          fpsMul_congr (fpsPow_one f) (fpsRefl f) n
        have hr : fpsMul (fpsPow g 1) g n = fpsMul g g n :=
          fpsMul_congr (fpsPow_one g) (fpsRefl g) n
        rw [hl, hr, hmul]
      | succ k''' =>
        have hkge : k''' + 2 ≥ 2 := by omega
        have hfpow0 : fpsPow f (k''' + 2) 0 = 0 := fpsPow_zero_of_zero hf0 (by omega)
        have hgpow0 : fpsPow g (k''' + 2) 0 = 0 := fpsPow_zero_of_zero hg0 (by omega)
        have hlt : ∀ m, m < n → fpsPow f (k''' + 2) m = fpsPow g (k''' + 2) m := by
          intro m hm
          exact fpsPow_eq_upto (n := m) (fun j hj => h j (by omega)) (k''' + 2) m (Nat.le_refl m)
        exact fpsMul_vanish_eq_lt hfpow0 hgpow0 hf0 hg0 hlt h

private theorem fpsComp_const (c : Int) (g : FPS) :
    FPSEq (fpsComp (fpsConst c) g) (fpsConst c) := by
  intro n
  simp only [fpsComp]
  rw [sumNat_single (m := 0) (by omega) (fun k _ hne => by
    cases k with
    | zero => exact False.elim (hne rfl)
    | succ _ => simp [fpsConst])]
  cases n with
  | zero => simp [fpsConst, fpsPow]
  | succ _ => simp [fpsConst, fpsPow]

private theorem fpsComp_x {g : FPS} (hg0 : g 0 = 0) :
    FPSEq (fpsComp fpsX g) g := by
  intro n
  cases n with
  | zero =>
    simp [fpsComp, fpsX, sumNat, hg0]
  | succ m =>
    simp only [fpsComp]
    rw [sumNat_single (m := 1) (by omega) (fun k _ hne => by
      cases k with
      | zero => simp [fpsX]
      | succ k' =>
        cases k' with
        | zero => exact False.elim (hne rfl)
        | succ _ => simp [fpsX])]
    simp only [fpsX, Int.one_mul]
    exact fpsPow_one g (m + 1)

private theorem fpsComp_sub (f1 f2 g : FPS) :
    FPSEq (fpsComp (fpsSub f1 f2) g) (fpsSub (fpsComp f1 g) (fpsComp f2 g)) := by
  intro n
  simp only [fpsComp, fpsSub]
  rw [← sumNat_sub]
  apply sumNat_congr
  intro k _
  exact Int.sub_mul _ _ _

private theorem fpsComp_scale (c : Int) (f g : FPS) :
    FPSEq (fpsComp (fpsScale c f) g) (fpsScale c (fpsComp f g)) := by
  intro n
  simp only [fpsComp, fpsScale]
  rw [← sumNat_mul_left]
  apply sumNat_congr
  intro k _
  exact Int.mul_assoc _ _ _

private theorem fpsComp_mul {g : FPS} (hg0 : g 0 = 0) (f1 f2 : FPS) :
    FPSEq (fpsComp (fpsMul f1 f2) g) (fpsMul (fpsComp f1 g) (fpsComp f2 g)) := by
  intro n
  simp only [fpsComp, fpsMul]
  have hL :
      sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => f1 i * f2 (k - i)) * fpsPow g k n) =
      sumNat (n + 1) (fun i => sumNat (n + 1) (fun j => f1 i * f2 j * fpsPow g (i + j) n)) := by
    have h1 :
        sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => f1 i * f2 (k - i)) * fpsPow g k n) =
        sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => f1 i * f2 (k - i) * fpsPow g k n)) := by
      apply sumNat_congr
      intro k _
      rw [← sumNat_mul_right]
    rw [h1]
    have h2 :
        sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => f1 i * f2 (k - i) * fpsPow g k n)) =
        sumNat (n + 1) (fun k => sumNat (k + 1) (fun i => f1 i * f2 (k - i) * fpsPow g (i + (k - i)) n)) := by
      apply sumNat_congr
      intro k _
      apply sumNat_congr
      intro i hi
      have heq : i + (k - i) = k := by omega
      rw [heq]
    rw [h2, sumNat_swap_tri n (fun i j _ => f1 i * f2 j * fpsPow g (i + j) n)]
    apply sumNat_congr
    intro i hi
    symm
    apply sumNat_truncate (by omega)
    intro j hj _
    rw [fpsPow_vanish_lt hg0 (i + j) n (by omega), Int.mul_zero]
  have hR :
      sumNat (n + 1) (fun m =>
        sumNat (m + 1) (fun i => f1 i * fpsPow g i m) *
        sumNat (n - m + 1) (fun j => f2 j * fpsPow g j (n - m))) =
      sumNat (n + 1) (fun i => sumNat (n + 1) (fun j => f1 i * f2 j * fpsPow g (i + j) n)) := by
    have hext :
        sumNat (n + 1) (fun m =>
          sumNat (m + 1) (fun i => f1 i * fpsPow g i m) *
          sumNat (n - m + 1) (fun j => f2 j * fpsPow g j (n - m))) =
        sumNat (n + 1) (fun m =>
          sumNat (n + 1) (fun i => f1 i * fpsPow g i m) *
          sumNat (n + 1) (fun j => f2 j * fpsPow g j (n - m))) := by
      apply sumNat_congr
      intro m hm
      have h1 :
          sumNat (n + 1) (fun i => f1 i * fpsPow g i m) =
          sumNat (m + 1) (fun i => f1 i * fpsPow g i m) := by
        apply sumNat_truncate (by omega)
        intro i hi _
        rw [fpsPow_vanish_lt hg0 i m (by omega), Int.mul_zero]
      have h2 :
          sumNat (n + 1) (fun j => f2 j * fpsPow g j (n - m)) =
          sumNat (n - m + 1) (fun j => f2 j * fpsPow g j (n - m)) := by
        apply sumNat_truncate (by omega)
        intro j hj _
        rw [fpsPow_vanish_lt hg0 j (n - m) (by omega), Int.mul_zero]
      rw [h1, h2]
    rw [hext]
    have hexp :
        sumNat (n + 1) (fun m =>
          sumNat (n + 1) (fun i => f1 i * fpsPow g i m) *
          sumNat (n + 1) (fun j => f2 j * fpsPow g j (n - m))) =
        sumNat (n + 1) (fun m =>
          sumNat (n + 1) (fun i =>
            sumNat (n + 1) (fun j => f1 i * f2 j * (fpsPow g i m * fpsPow g j (n - m))))) := by
      apply sumNat_congr
      intro m _
      rw [← sumNat_mul_right]
      apply sumNat_congr
      intro i _
      rw [← sumNat_mul_left]
      apply sumNat_congr
      intro j _
      have hring : (f1 i * fpsPow g i m) * (f2 j * fpsPow g j (n - m)) =
          f1 i * f2 j * (fpsPow g i m * fpsPow g j (n - m)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (fpsPow g i m) (f2 j),
            Int.mul_comm (fpsPow g i m) (f2 j), Int.mul_assoc (f2 j), ← Int.mul_assoc]
      exact hring
    rw [hexp, sumNat_swap_rect]
    apply sumNat_congr
    intro i _
    rw [sumNat_swap_rect]
    apply sumNat_congr
    intro j _
    rw [sumNat_mul_left]
    have hpow := fpsPow_add g i j n
    simp only [fpsMul] at hpow
    rw [← hpow]
  rw [hL, hR]

private theorem fpsComp_pow {g : FPS} (hg0 : g 0 = 0) (f : FPS) (k : Nat) :
    FPSEq (fpsComp (fpsPow f k) g) (fpsPow (fpsComp f g) k) := by
  induction k with
  | zero => exact fpsComp_const 1 g
  | succ k' ih =>
    simp only [fpsPow]
    exact fpsTrans (fpsComp_mul hg0 (fpsPow f k') f) (fpsMul_congr ih (fpsRefl _))

/-! ## Section 3: Binomial identities & Raney / Fuss-Catalan Lagrange inversion -/

private theorem binom_mul_eq (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [binom]
  | succ m ih =>
    change (k + 1) * (binom (m + 1) k + binom (m + 1) (k + 1)) = (m + 1 + 1) * binom (m + 1) k
    rw [Nat.mul_add, ih k]
    cases k with
    | zero =>
      simp only [binom]
      omega
    | succ j =>
      have h1 : (j + 1 + 1) * binom (m + 1) (j + 1) =
          (j + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, ih j]
      have h2 : (m + 1) * binom m j + binom (m + 1) (j + 1) + (m + 1) * binom m (j + 1) =
          (m + 1) * (binom m j + binom m (j + 1)) + binom (m + 1) (j + 1) := by
        rw [Nat.mul_add]
        omega
      rw [h2]
      have h3 : binom m j + binom m (j + 1) = binom (m + 1) (j + 1) := rfl
      rw [h3]
      simp only [Nat.add_mul, Nat.one_mul]

private theorem binom_absorb {N k : Nat} (hN : N ≥ 1) (hk : k ≥ 1) :
    k * binom N k = N * binom (N - 1) (k - 1) := by
  cases N with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ j =>
      exact binom_mul_eq n j

private theorem binom_mul_sub {N j : Nat} (hj : j ≤ N) :
    (N + 1 - j) * binom (N + 1) j = (N + 1) * binom N j := by
  cases j with
  | zero => simp [binom]
  | succ k =>
    have h1 : (k + 1) * binom (N + 1) (k + 1) = (N + 1) * binom N k := binom_mul_eq N k
    have h2 : binom (N + 1) (k + 1) = binom N k + binom N (k + 1) := rfl
    have h3 : (N + 1) * binom (N + 1) (k + 1) =
        (N + 1) * binom N k + (N + 1) * binom N (k + 1) := by
      rw [h2, Nat.mul_add]
    have h4 : (N + 1 - (k + 1)) * binom (N + 1) (k + 1) + (k + 1) * binom (N + 1) (k + 1) =
        (N + 1) * binom (N + 1) (k + 1) := by
      rw [← Nat.add_mul]
      have hsum : N + 1 - (k + 1) + (k + 1) = N + 1 := by omega
      rw [hsum]
    omega

private theorem binom_step_left {N j : Nat} (hj : j ≥ 1) (hle : j ≤ N) :
    (N + 1 - j) * binom N (j - 1) = j * binom N j := by
  have h1 : j * binom (N + 1) j = (N + 1) * binom N (j - 1) :=
    binom_absorb (by omega) hj
  have h2 : (N + 1 - j) * binom (N + 1) j = (N + 1) * binom N j :=
    binom_mul_sub hle
  have h3 : (N + 1) * ((N + 1 - j) * binom N (j - 1)) = (N + 1) * (j * binom N j) := by
    calc (N + 1) * ((N + 1 - j) * binom N (j - 1))
        = (N + 1 - j) * ((N + 1) * binom N (j - 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (N + 1) (N + 1 - j), Nat.mul_assoc]
      _ = (N + 1 - j) * (j * binom (N + 1) j) := by rw [← h1]
      _ = j * ((N + 1 - j) * binom (N + 1) j) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (N + 1 - j) j, Nat.mul_assoc]
      _ = j * ((N + 1) * binom N j) := by rw [h2]
      _ = (N + 1) * (j * binom N j) := by
            rw [← Nat.mul_assoc, Nat.mul_comm j (N + 1), Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < N + 1) h3

/-- Raney numbers R_r(p, n) = C(p + r*n, n) - r * C(p + r*n - 1, n - 1). -/
private def raney (r p n : Nat) : Int :=
  (binom (p + r * n) n : Int) -
    match n with
    | 0 => 0
    | k + 1 => (r : Int) * (binom (p + r * (k + 1) - 1) k : Int)

private theorem raney_zero_right (r p : Nat) : raney r p 0 = 1 := by
  simp [raney, binom]

private theorem raney_zero_left_succ {r : Nat} (hr : r ≥ 1) (k : Nat) :
    raney r 0 (k + 1) = 0 := by
  simp only [raney, Nat.zero_add]
  have habs : (k + 1) * binom (r * (k + 1)) (k + 1) =
      (r * (k + 1)) * binom (r * (k + 1) - 1) k :=
    binom_absorb (by have : r * (k + 1) ≥ 1 * 1 := Nat.mul_le_mul hr (by omega); omega) (by omega)
  have heq : (k + 1) * binom (r * (k + 1)) (k + 1) =
      (k + 1) * (r * binom (r * (k + 1) - 1) k) := by
    rw [habs, Nat.mul_comm r (k + 1), Nat.mul_assoc]
  have hcancel : binom (r * (k + 1)) (k + 1) = r * binom (r * (k + 1) - 1) k :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) heq
  rw [hcancel]
  push_cast
  omega

private theorem raney_pascal {r : Nat} (hr : r ≥ 1) (p k : Nat) :
    raney r (p + 1) (k + 1) = raney r p (k + 1) + raney r (p + r) k := by
  have h1 : p + 1 + r * (k + 1) = (p + r * (k + 1)) + 1 := by omega
  have h2 : p + r * (k + 1) = (p + r) + r * k := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  cases k with
  | zero =>
    simp only [raney, Nat.mul_zero, Nat.add_zero]
    rw [h1]
    simp only [binom]
    push_cast
    omega
  | succ j =>
    simp only [raney]
    rw [h1]
    have hbin1 : binom ((p + r * (j + 1 + 1)) + 1) (j + 1 + 1) =
        binom ((p + r) + r * (j + 1)) (j + 1) + binom (p + r * (j + 1 + 1)) (j + 1 + 1) := by
      simp only [binom]
      rw [h2]
    have hpos : p + r * (j + 1 + 1) ≥ 1 := by
      have : r * (j + 1 + 1) ≥ 1 * 2 := Nat.mul_le_mul hr (by omega)
      omega
    have hsubA : p + r * (j + 1 + 1) + 1 - 1 = (p + r * (j + 1 + 1) - 1) + 1 := by omega
    have hsubB : p + r * (j + 1 + 1) - 1 = (p + r) + r * (j + 1) - 1 := by omega
    have hbin2 : binom (p + r * (j + 1 + 1) + 1 - 1) (j + 1) =
        binom ((p + r) + r * (j + 1) - 1) j + binom (p + r * (j + 1 + 1) - 1) (j + 1) := by
      rw [hsubA]
      simp only [binom]
      rw [hsubB]
    rw [hbin1, hbin2]
    push_cast
    rw [Int.mul_add]
    omega

private theorem raney_identity {r : Nat} (hr : r ≥ 1) (p n : Nat) :
    ((p + r * n : Nat) : Int) * raney r p n = (p : Int) * (binom (p + r * n) n : Int) := by
  cases n with
  | zero =>
    simp [raney, binom]
  | succ k =>
    simp only [raney]
    have hpos : p + r * (k + 1) ≥ 1 := by
      have : r * (k + 1) ≥ 1 * 1 := Nat.mul_le_mul hr (by omega)
      omega
    have habs : (k + 1) * binom (p + r * (k + 1)) (k + 1) =
        (p + r * (k + 1)) * binom (p + r * (k + 1) - 1) k :=
      binom_absorb hpos (by omega)
    have habsZ : ((p + r * (k + 1) : Nat) : Int) * (binom (p + r * (k + 1) - 1) k : Int) =
        ((k + 1 : Nat) : Int) * (binom (p + r * (k + 1)) (k + 1) : Int) := by
      exact_mod_cast habs.symm
    rw [Int.mul_sub]
    have hswap : ((p + r * (k + 1) : Nat) : Int) * ((r : Int) * (binom (p + r * (k + 1) - 1) k : Int)) =
        (r : Int) * (((p + r * (k + 1) : Nat) : Int) * (binom (p + r * (k + 1) - 1) k : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm ((p + r * (k + 1) : Nat) : Int) (r : Int), Int.mul_assoc]
    rw [hswap, habsZ]
    have hcast1 : ((p + r * (k + 1) : Nat) : Int) = (p : Int) + (r : Int) * ((k + 1 : Nat) : Int) := by
      push_cast
      rfl
    rw [hcast1, Int.add_mul, ← Int.mul_assoc]
    omega

/-- The Fuss-Catalan power series F_r = 1 + t F_r^r. -/
private def fussCat (r : Nat) : FPS := fun n => raney r 1 n

private theorem fussCat_pow_eq {r : Nat} (hr : r ≥ 1) :
    ∀ n p, fpsPow (fussCat r) p n = raney r p n := by
  apply strong_ind
  intro n ih
  cases n with
  | zero =>
    intro p
    rw [raney_zero_right]
    induction p with
    | zero => rfl
    | succ p' ihp =>
      simp only [fpsPow, fpsMul, sumNat]
      rw [ihp]
      simp [fussCat, raney, binom]
  | succ m =>
    have hF_upto : ∀ j, j ≤ m + 1 →
        fussCat r j = fpsAdd (fpsConst 1) (fpsShift (fpsPow (fussCat r) r)) j := by
      intro j hj
      cases j with
      | zero => simp [fussCat, raney, binom, fpsAdd, fpsConst, fpsShift]
      | succ j' =>
        simp only [fussCat, fpsAdd, fpsConst, fpsShift, Int.zero_add]
        rw [raney_pascal hr 0 j', raney_zero_left_succ hr j', Int.zero_add, Nat.zero_add]
        exact (ih j' (by omega) r).symm
    intro p
    induction p with
    | zero =>
      simp only [fpsPow, fpsConst]
      exact (raney_zero_left_succ hr m).symm
    | succ p' ihp =>
      simp only [fpsPow]
      have hstep :
          fpsMul (fpsPow (fussCat r) p') (fussCat r) (m + 1) =
          fpsMul (fpsPow (fussCat r) p')
            (fpsAdd (fpsConst 1) (fpsShift (fpsPow (fussCat r) r))) (m + 1) :=
        fpsMul_eq_upto (fun _ _ => rfl) hF_upto
      rw [hstep]
      have hdist := fpsMul_add_left (fpsPow (fussCat r) p') (fpsConst 1)
        (fpsShift (fpsPow (fussCat r) r)) (m + 1)
      rw [hdist]
      simp only [fpsAdd]
      rw [fpsMul_one_right (fpsPow (fussCat r) p') (m + 1)]
      rw [fpsMul_shift_right (fpsPow (fussCat r) p') (fpsPow (fussCat r) r) (m + 1)]
      simp only [fpsShift]
      rw [← fpsPow_add (fussCat r) p' r m]
      rw [ihp, ih m (by omega) (p' + r)]
      exact (raney_pascal hr p' m).symm

private theorem fussCat_eq {r : Nat} (hr : r ≥ 1) :
    FPSEq (fussCat r) (fpsAdd (fpsConst 1) (fpsShift (fpsPow (fussCat r) r))) := by
  intro n
  cases n with
  | zero => simp [fussCat, raney, binom, fpsAdd, fpsConst, fpsShift]
  | succ m =>
    simp only [fussCat, fpsAdd, fpsConst, fpsShift, Int.zero_add]
    rw [raney_pascal hr 0 m, raney_zero_left_succ hr m, Int.zero_add, Nat.zero_add]
    exact (fussCat_pow_eq hr m r).symm

private theorem fussCat_unique (r : Nat) (F G : FPS)
    (hF : FPSEq F (fpsAdd (fpsConst 1) (fpsShift (fpsPow F r))))
    (hG : FPSEq G (fpsAdd (fpsConst 1) (fpsShift (fpsPow G r)))) :
    FPSEq G F := by
  apply strong_ind
  intro n ih
  rw [hG n, hF n]
  cases n with
  | zero => rfl
  | succ m =>
    simp only [fpsAdd, fpsConst, fpsShift, Int.zero_add]
    exact fpsPow_eq_upto (fun j hj => ih j (by omega)) r m (Nat.le_refl m)

/-! ## Section 4: Rooted planar maps & Tutte's catalytic equation -/

private theorem fpsMul_geom_scale (c : Int) (f g : FPS) (n : Nat) :
    fpsMul (fun k => c ^ k * f k) (fun k => c ^ k * g k) n = c ^ n * fpsMul f g n := by
  simp only [fpsMul]
  rw [← sumNat_mul_left]
  apply sumNat_congr
  intro k hk
  have hpow : c ^ k * c ^ (n - k) = c ^ n := by
    rw [← Int.pow_add]
    have hsum : k + (n - k) = n := by omega
    rw [hsum]
  calc (c ^ k * f k) * (c ^ (n - k) * g (n - k))
      = (c ^ k * c ^ (n - k)) * (f k * g (n - k)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (f k), Int.mul_comm (f k),
              Int.mul_assoc (c ^ (n - k)), ← Int.mul_assoc]
    _ = c ^ n * (f k * g (n - k)) := by rw [hpow]

private theorem fpsPow_geom_scale (c : Int) (f : FPS) (k : Nat) :
    ∀ n, fpsPow (fun m => c ^ m * f m) k n = c ^ n * fpsPow f k n := by
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simp [fpsPow, fpsConst]
    | succ _ => simp [fpsPow, fpsConst]
  | succ k' ih =>
    intro n
    simp only [fpsPow]
    have h1 : fpsMul (fpsPow (fun m => c ^ m * f m) k') (fun m => c ^ m * f m) n =
        fpsMul (fun m => c ^ m * fpsPow f k' m) (fun m => c ^ m * f m) n :=
      fpsMul_congr ih (fpsRefl _) n
    rw [h1, fpsMul_geom_scale]

private def mapT : FPS := fun n => (3 : Int) ^ n * fussCat 2 n

private def mapM : FPS
  | 0 => 1
  | n + 1 => (3 : Int) ^ n * (4 * raney 2 1 (n + 1) - raney 2 2 (n + 1))

private theorem mapT_eq :
    FPSEq mapT (fpsAdd (fpsConst 1) (fpsShift (fpsScale 3 (fpsPow mapT 2)))) := by
  intro n
  cases n with
  | zero => simp [mapT, fussCat, raney, binom, fpsAdd, fpsConst, fpsShift]
  | succ m =>
    simp only [mapT, fpsAdd, fpsConst, fpsShift, fpsScale, Int.zero_add]
    rw [fussCat_eq (by omega : 2 ≥ 1) (m + 1)]
    simp only [fpsAdd, fpsConst, fpsShift, Int.zero_add]
    change (3 : Int) ^ (m + 1) * fpsPow (fussCat 2) 2 m = 3 * fpsPow (fun k => (3 : Int) ^ k * fussCat 2 k) 2 m
    rw [fpsPow_geom_scale (3 : Int) (fussCat 2) 2 m]
    have hpow : (3 : Int) ^ (m + 1) = 3 * (3 : Int) ^ m := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow, Int.mul_assoc]

private theorem mapM_rel :
    FPSEq (fpsScale 3 mapM) (fpsSub (fpsScale 4 mapT) (fpsPow mapT 2)) := by
  intro n
  have hT2 : fpsPow mapT 2 n = (3 : Int) ^ n * raney 2 2 n := by
    change fpsPow (fun k => (3 : Int) ^ k * fussCat 2 k) 2 n = (3 : Int) ^ n * raney 2 2 n
    rw [fpsPow_geom_scale, fussCat_pow_eq (by omega : 2 ≥ 1) n 2]
  cases n with
  | zero =>
    simp only [fpsScale, fpsSub, mapM, mapT, fussCat]
    rw [hT2]
    simp [raney, binom]
  | succ m =>
    simp only [fpsScale, fpsSub, mapM, mapT, fussCat]
    rw [hT2]
    have hpow : (3 : Int) ^ (m + 1) = 3 * (3 : Int) ^ m := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hpow]
    have hring : 3 * ((3 : Int) ^ m * (4 * raney 2 1 (m + 1) - raney 2 2 (m + 1))) =
        4 * (3 * (3 : Int) ^ m * raney 2 1 (m + 1)) - 3 * (3 : Int) ^ m * raney 2 2 (m + 1) := by
      rw [← Int.mul_assoc, Int.mul_sub, ← Int.mul_assoc (3 * (3 : Int) ^ m) 4,
          Int.mul_comm (3 * (3 : Int) ^ m) 4, Int.mul_assoc 4]
    exact hring

private theorem raney2_catalan (n : Nat) :
    ((n + 1 : Nat) : Int) * raney 2 1 n = (binom (2 * n) n : Int) := by
  have hid := raney_identity (by omega : 2 ≥ 1) 1 n
  have h1 : 1 + 2 * n = 2 * n + 1 := by omega
  rw [h1] at hid
  have hmul : (n + 1) * binom (2 * n + 1) n = (2 * n + 1) * binom (2 * n) n := by
    have hsub := binom_mul_sub (N := 2 * n) (j := n) (by omega)
    have heq : 2 * n + 1 - n = n + 1 := by omega
    rw [heq] at hsub
    exact hsub
  have hmulZ : ((n + 1 : Nat) : Int) * (binom (2 * n + 1) n : Int) =
      ((2 * n + 1 : Nat) : Int) * (binom (2 * n) n : Int) := by
    exact_mod_cast hmul
  have hboth : ((2 * n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) * raney 2 1 n) =
      ((2 * n + 1 : Nat) : Int) * (binom (2 * n) n : Int) := by
    calc ((2 * n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) * raney 2 1 n)
        = ((n + 1 : Nat) : Int) * (((2 * n + 1 : Nat) : Int) * raney 2 1 n) := by
            rw [← Int.mul_assoc, Int.mul_comm ((2 * n + 1 : Nat) : Int), Int.mul_assoc]
      _ = ((n + 1 : Nat) : Int) * ((1 : Int) * (binom (2 * n + 1) n : Int)) := by rw [hid]; rfl
      _ = ((n + 1 : Nat) : Int) * (binom (2 * n + 1) n : Int) := by rw [Int.one_mul]
      _ = ((2 * n + 1 : Nat) : Int) * (binom (2 * n) n : Int) := hmulZ
  exact Int.eq_of_mul_eq_mul_left (by omega : ((2 * n + 1 : Nat) : Int) ≠ 0) hboth

private theorem mapM_closed (n : Nat) :
    (((n + 1) * (n + 2) : Nat) : Int) * mapM n = (2 * 3 ^ n * binom (2 * n) n : Int) := by
  have hC0 : ((n + 1 : Nat) : Int) * raney 2 1 n = (binom (2 * n) n : Int) := raney2_catalan n
  have hR2 : raney 2 2 n = raney 2 1 (n + 1) := by
    have hp := raney_pascal (by omega : 2 ≥ 1) 0 n
    rw [raney_zero_left_succ (by omega : 2 ≥ 1) n, Int.zero_add, Nat.zero_add] at hp
    exact hp.symm
  have hC1 : ((n + 2 : Nat) : Int) * raney 2 2 n = (binom (2 * (n + 1)) (n + 1) : Int) := by
    rw [hR2]
    exact raney2_catalan (n + 1)
  have hbin : (n + 1) * binom (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * binom (2 * n) n := by
    have h1 : (n + 1) * binom (2 * n + 2) (n + 1) = (2 * n + 2) * binom (2 * n + 1) n :=
      binom_mul_eq (2 * n + 1) n
    have h2 : (n + 1) * binom (2 * n + 1) n = (2 * n + 1) * binom (2 * n) n := by
      have hs := binom_mul_sub (N := 2 * n) (j := n) (by omega)
      have heq : 2 * n + 1 - n = n + 1 := by omega
      rw [heq] at hs
      exact hs
    have h3 : (n + 1) * ((n + 1) * binom (2 * n + 2) (n + 1)) =
        (n + 1) * (2 * (2 * n + 1) * binom (2 * n) n) := by
      calc (n + 1) * ((n + 1) * binom (2 * n + 2) (n + 1))
          = (n + 1) * ((2 * n + 2) * binom (2 * n + 1) n) := by rw [h1]
        _ = (2 * n + 2) * ((n + 1) * binom (2 * n + 1) n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (n + 1) (2 * n + 2), Nat.mul_assoc]
        _ = (2 * (n + 1)) * ((2 * n + 1) * binom (2 * n) n) := by
            have h2n : 2 * n + 2 = 2 * (n + 1) := by omega
            rw [h2, h2n]
        _ = (n + 1) * (2 * (2 * n + 1) * binom (2 * n) n) := by
            rw [Nat.mul_comm 2 (n + 1), Nat.mul_assoc, ← Nat.mul_assoc 2]
    have heq2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [heq2]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1) h3
  have hbinZ : ((n + 1 : Nat) : Int) * (binom (2 * (n + 1)) (n + 1) : Int) =
      (2 * (2 * (n : Int) + 1)) * (binom (2 * n) n : Int) := by
    exact_mod_cast hbin
  have hmain : (((n + 1) * (n + 2) : Nat) : Int) * (4 * raney 2 1 n - raney 2 2 n) =
      6 * (binom (2 * n) n : Int) := by
    have hsplit : (((n + 1) * (n + 2) : Nat) : Int) = ((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int) := by
      push_cast; rfl
    rw [hsplit, Int.mul_sub]
    have t1 : ((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int) * (4 * raney 2 1 n) =
        4 * ((n + 2 : Nat) : Int) * (binom (2 * n) n : Int) := by
      calc ((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int) * (4 * raney 2 1 n)
          = 4 * ((n + 2 : Nat) : Int) * (((n + 1 : Nat) : Int) * raney 2 1 n) := by
              rw [Int.mul_comm ((n + 1 : Nat) : Int) ((n + 2 : Nat) : Int),
                  Int.mul_assoc, ← Int.mul_assoc ((n + 1 : Nat) : Int) 4,
                  Int.mul_comm ((n + 1 : Nat) : Int) 4, Int.mul_assoc 4,
                  ← Int.mul_assoc ((n + 2 : Nat) : Int) 4,
                  Int.mul_comm ((n + 2 : Nat) : Int) 4, Int.mul_assoc]
        _ = 4 * ((n + 2 : Nat) : Int) * (binom (2 * n) n : Int) := by rw [hC0]
    have t2 : ((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int) * raney 2 2 n =
        (2 * (2 * (n : Int) + 1)) * (binom (2 * n) n : Int) := by
      rw [Int.mul_assoc, hC1, hbinZ]
    rw [t1, t2, ← Int.sub_mul]
    have hcoef : 4 * ((n + 2 : Nat) : Int) - 2 * (2 * (n : Int) + 1) = 6 := by
      push_cast; omega
    rw [hcoef]
  have hrel := mapM_rel n
  have hT2 : fpsPow mapT 2 n = (3 : Int) ^ n * raney 2 2 n := by
    change fpsPow (fun k => (3 : Int) ^ k * fussCat 2 k) 2 n = (3 : Int) ^ n * raney 2 2 n
    rw [fpsPow_geom_scale, fussCat_pow_eq (by omega : 2 ≥ 1) n 2]
  simp only [fpsScale, fpsSub, mapT, fussCat] at hrel
  rw [hT2] at hrel
  have h3M : 3 * mapM n = (3 : Int) ^ n * (4 * raney 2 1 n - raney 2 2 n) := by
    rw [hrel, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm 4 ((3 : Int) ^ n), Int.mul_assoc]
  have h3both : 3 * ((((n + 1) * (n + 2) : Nat) : Int) * mapM n) =
      3 * ((2 * 3 ^ n * binom (2 * n) n : Int)) := by
    calc 3 * ((((n + 1) * (n + 2) : Nat) : Int) * mapM n)
        = (((n + 1) * (n + 2) : Nat) : Int) * (3 * mapM n) := by
            rw [← Int.mul_assoc, Int.mul_comm 3, Int.mul_assoc]
      _ = (((n + 1) * (n + 2) : Nat) : Int) * ((3 : Int) ^ n * (4 * raney 2 1 n - raney 2 2 n)) := by
            rw [h3M]
      _ = (3 : Int) ^ n * ((((n + 1) * (n + 2) : Nat) : Int) * (4 * raney 2 1 n - raney 2 2 n)) := by
            rw [← Int.mul_assoc, Int.mul_comm _ ((3 : Int) ^ n), Int.mul_assoc]
      _ = (3 : Int) ^ n * (6 * (binom (2 * n) n : Int)) := by rw [hmain]
      _ = 3 * ((2 * 3 ^ n * binom (2 * n) n : Int)) := by
            have h6 : (6 : Int) = 3 * 2 := rfl
            rw [h6, ← Int.mul_assoc, Int.mul_comm ((3 : Int) ^ n) (3 * 2),
                Int.mul_assoc 3 2, Int.mul_assoc 3]
  exact Int.eq_of_mul_eq_mul_left (by omega : (3 : Int) ≠ 0) h3both

/-- Structurally recursive table for Tutte's catalytic equation up to row N. -/
private def tutteRows : Nat → Nat → Nat → Int
  | 0 => fun n k => match n, k with | 0, 0 => 1 | _, _ => 0
  | N + 1 =>
    let prev := tutteRows N
    fun n k =>
      if n ≤ N then prev n k
      else if n = N + 1 then
        match k with
        | 0 => 0
        | k1 + 1 =>
          (match k1 with
           | 0 => 0
           | k' + 1 =>
             sumNat (N + 1) (fun n1 =>
               sumNat (k' + 1) (fun j1 => prev n1 j1 * prev (N - n1) (k' - j1)))) +
          sumNat (2 * N + 1 - k1) (fun j => prev N (k1 + j))
      else 0

/-- Explicit solution to Tutte's catalytic equation. -/
private def tutteM (n k : Nat) : Int := tutteRows n n k

private theorem tutteRows_eq (N M n k : Nat) (hn : n ≤ N) (hNM : N ≤ M) :
    tutteRows M n k = tutteRows N n k := by
  induction M with
  | zero =>
    have hN0 : N = 0 := by omega
    subst hN0
    rfl
  | succ M' ih =>
    if hEq : N = M' + 1 then
      subst hEq
      rfl
    else
      have hle : N ≤ M' := by omega
      have hnM : n ≤ M' := by omega
      simp only [tutteRows, hnM, ite_true]
      exact ih hle

private theorem tutteM_zero_succ (k : Nat) : tutteM 0 (k + 1) = 0 := rfl

private theorem tutteM_succ_zero (n : Nat) : tutteM (n + 1) 0 = 0 := by
  have hnotle : ¬ (n + 1 ≤ n) := by omega
  simp [tutteM, tutteRows, hnotle]

private theorem tutteM_succ_succ (n k : Nat) :
    tutteM (n + 1) (k + 1) =
      (match k with
       | 0 => 0
       | k' + 1 =>
         sumNat (n + 1) (fun n1 =>
           sumNat (k' + 1) (fun k1 => tutteM n1 k1 * tutteM (n - n1) (k' - k1)))) +
      sumNat (2 * n + 1 - k) (fun j => tutteM n (k + j)) := by
  have hnotle : ¬ (n + 1 ≤ n) := by omega
  simp only [tutteM, tutteRows, hnotle, ite_false, ite_true]
  congr 1
  · cases k with
    | zero => rfl
    | succ k' =>
      apply sumNat_congr
      intro n1 hn1
      apply sumNat_congr
      intro j1 _
      rw [tutteRows_eq n1 n n1 j1 (Nat.le_refl n1) (by omega),
          tutteRows_eq (n - n1) n (n - n1) (k' - j1) (Nat.le_refl _) (by omega)]


private theorem tutteM_support : ∀ n k, 2 * n < k → tutteM n k = 0 := by
  apply strong_ind
  intro n ih k hk
  cases n with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => exact tutteM_zero_succ k'
  | succ m =>
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k' =>
        rw [tutteM_succ_succ]
        have hz1 :
            sumNat (m + 1) (fun n1 =>
              sumNat (k' + 1) (fun j1 => tutteM n1 j1 * tutteM (m - n1) (k' - j1))) = 0 := by
          apply sumNat_zero
          intro n1 hn1
          apply sumNat_zero
          intro j1 hj1
          if hgt : 2 * n1 < j1 then
            rw [ih n1 (by omega) j1 hgt, Int.zero_mul]
          else
            have hgt2 : 2 * (m - n1) < k' - j1 := by omega
            rw [ih (m - n1) (by omega) (k' - j1) hgt2, Int.mul_zero]
        have hsub0 : 2 * m + 1 - (k' + 1) = 0 := by omega
        dsimp only; rw [hz1, hsub0]
        rfl

private theorem tutteM_isCatalytic : IsTutteCatalytic tutteM := by
  refine ⟨tutteM_support, rfl, tutteM_succ_zero, tutteM_succ_succ⟩

private theorem tutteM_unique (m' : FPS2) (hm' : IsTutteCatalytic m') :
    ∀ n k, m' n k = tutteM n k := by
  rcases hm' with ⟨hsupp, h00, hzero, hrec⟩
  apply strong_ind
  intro n ih k
  cases n with
  | zero =>
    cases k with
    | zero => exact h00
    | succ k' => exact hsupp 0 (k' + 1) (by omega)
  | succ m =>
    cases k with
    | zero => rw [hzero m, tutteM_succ_zero]
    | succ k1 =>
      rw [hrec m k1, tutteM_succ_succ]
      have hsum2 :
          sumNat (2 * m + 1 - k1) (fun j => m' m (k1 + j)) =
          sumNat (2 * m + 1 - k1) (fun j => tutteM m (k1 + j)) :=
        sumNat_congr (fun j _ => ih m (by omega) (k1 + j))
      rw [hsum2]
      cases k1 with
      | zero => rfl
      | succ k' =>
        have hsum1 :
            sumNat (m + 1) (fun n1 =>
              sumNat (k' + 1) (fun j1 => m' n1 j1 * m' (m - n1) (k' - j1))) =
            sumNat (m + 1) (fun n1 =>
              sumNat (k' + 1) (fun j1 => tutteM n1 j1 * tutteM (m - n1) (k' - j1))) := by
          apply sumNat_congr
          intro n1 hn1
          apply sumNat_congr
          intro j1 _
          rw [ih n1 (by omega) j1, ih (m - n1) (by omega) (k' - j1)]
        dsimp only; rw [hsum1]

private theorem catalytic_matches_upto5 (n : Nat) (hn : n ≤ 5) :
    catalyticTotal tutteM n = mapM n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | _ + 6 => omega

/-! ## Section 5: 2-connected planar maps & Tutte's composition identity -/

private def mapU : FPS := fpsShift (fpsPow (fussCat 3) 2)

private def mapB : FPS := fpsSub (fpsScale 2 mapU) (fpsScale 3 (fpsPow mapU 2))

private theorem mapU_eq :
    FPSEq (fpsMul mapU (fpsPow (fpsSub (fpsConst 1) mapU) 2)) fpsX := by
  let F3 := fussCat 3
  have hF3 : FPSEq F3 (fpsAdd (fpsConst 1) (fpsShift (fpsPow F3 3))) := fussCat_eq (by omega)
  have hinv : FPSEq (fpsMul F3 (fpsSub (fpsConst 1) mapU)) (fpsConst 1) := by
    have h1 : FPSEq (fpsMul F3 (fpsSub (fpsConst 1) mapU))
        (fpsSub (fpsMul F3 (fpsConst 1)) (fpsMul F3 mapU)) :=
      fpsMul_sub_left F3 (fpsConst 1) mapU
    have h2 : FPSEq (fpsMul F3 mapU) (fpsShift (fpsPow F3 3)) :=
      fpsTrans (fpsMul_shift_right F3 (fpsPow F3 2))
        (fpsShift_congr
          (fpsTrans (fpsMul_congr (fpsSymm (fpsPow_one F3)) (fpsRefl _))
            (fpsSymm (fpsPow_add F3 1 2))))
    have h3 : FPSEq (fpsSub (fpsMul F3 (fpsConst 1)) (fpsMul F3 mapU))
        (fpsSub F3 (fpsShift (fpsPow F3 3))) :=
      fpsSub_congr (fpsMul_one_right F3) h2
    refine fpsTrans (fpsTrans h1 h3) ?_
    intro n
    simp only [fpsSub]
    have hfn := hF3 n
    simp only [fpsAdd] at hfn
    omega
  have hsq : FPSEq (fpsMul (fpsPow F3 2) (fpsPow (fpsSub (fpsConst 1) mapU) 2)) (fpsConst 1) :=
    fpsTrans (fpsSymm (fpsPow_mul F3 (fpsSub (fpsConst 1) mapU) 2))
      (fpsTrans (fpsPow_congr hinv 2) (fpsPow_const_one 2))
  exact fpsTrans (fpsMul_shift_left (fpsPow F3 2) (fpsPow (fpsSub (fpsConst 1) mapU) 2))
    (fpsTrans (fpsShift_congr hsq) fpsShift_one)

private theorem expand_u_cubic (w : FPS) :
    FPSEq (fpsMul w (fpsPow (fpsSub (fpsConst 1) w) 2))
      (fpsAdd (fpsSub w (fpsScale 2 (fpsPow w 2))) (fpsPow w 3)) := by
  intro n
  have h1 : FPSEq (fpsPow (fpsSub (fpsConst 1) w) 2)
      (fpsMul (fpsSub (fpsConst 1) w) (fpsSub (fpsConst 1) w)) := by
    simp only [fpsPow]
    exact fpsMul_congr (fpsPow_one _) (fpsRefl _)
  have h2 : FPSEq (fpsMul (fpsSub (fpsConst 1) w) (fpsSub (fpsConst 1) w))
      (fpsAdd (fpsSub (fpsConst 1) (fpsScale 2 w)) (fpsPow w 2)) := by
    have ha := fpsMul_sub_right (fpsConst 1) w (fpsSub (fpsConst 1) w)
    have hb := fpsMul_one_left (fpsSub (fpsConst 1) w)
    have hc := fpsMul_sub_left w (fpsConst 1) w
    have hd := fpsMul_one_right w
    have he : FPSEq (fpsMul w w) (fpsPow w 2) := by
      simp only [fpsPow]
      exact fpsSymm (fpsMul_congr (fpsPow_one w) (fpsRefl w))
    intro m
    have hha := ha m
    have hhb := hb m
    have hhc := hc m
    have hhd := hd m
    have hhe := he m
    simp only [fpsSub, fpsAdd, fpsScale] at hha hhb hhc hhd hhe ⊢
    omega
  have h3 : FPSEq (fpsMul w (fpsPow (fpsSub (fpsConst 1) w) 2))
      (fpsMul w (fpsAdd (fpsSub (fpsConst 1) (fpsScale 2 w)) (fpsPow w 2))) :=
    fpsMul_congr (fpsRefl w) (fpsTrans h1 h2)
  have h4 := fpsMul_add_left w (fpsSub (fpsConst 1) (fpsScale 2 w)) (fpsPow w 2)
  have h5 := fpsMul_sub_left w (fpsConst 1) (fpsScale 2 w)
  have h6 : FPSEq (fpsMul w (fpsScale 2 w)) (fpsScale 2 (fpsPow w 2)) :=
    fpsTrans (fpsMul_comm w (fpsScale 2 w))
      (fpsTrans (fpsMul_scale_left 2 w w)
        (fpsScale_congr (fpsSymm (fpsMul_congr (fpsPow_one w) (fpsRefl w)))))
  have h7 : FPSEq (fpsMul w (fpsPow w 2)) (fpsPow w 3) :=
    fpsMul_comm w (fpsPow w 2)
  have h3n := h3 n
  have h4n := h4 n
  have h5n := h5 n
  have h6n := h6 n
  have h7n := h7 n
  have h1n := fpsMul_one_right w n
  simp only [fpsAdd, fpsSub, fpsScale] at h3n h4n h5n h6n h7n ⊢
  omega

private theorem u_cubic_unique {g u1 u2 : FPS}
    (hu1 : u1 0 = 0) (hu2 : u2 0 = 0)
    (heq1 : FPSEq (fpsMul u1 (fpsPow (fpsSub (fpsConst 1) u1) 2)) g)
    (heq2 : FPSEq (fpsMul u2 (fpsPow (fpsSub (fpsConst 1) u2) 2)) g) :
    FPSEq u1 u2 := by
  apply strong_ind
  intro n ih
  have h1 := fpsTrans (fpsSymm (expand_u_cubic u1)) heq1 n
  have h2 := fpsTrans (fpsSymm (expand_u_cubic u2)) heq2 n
  have hp2 : fpsPow u1 2 n = fpsPow u2 2 n :=
    fpsPow_vanish_eq_lt hu1 hu2 (fun m hm => ih m hm) 2 (by omega)
  have hp3 : fpsPow u1 3 n = fpsPow u2 3 n :=
    fpsPow_vanish_eq_lt hu1 hu2 (fun m hm => ih m hm) 3 (by omega)
  simp only [fpsAdd, fpsSub, fpsScale] at h1 h2
  omega

private theorem mapB_closed (n : Nat) (hn : n ≥ 1) :
    ((n * (2 * n - 1) : Nat) : Int) * mapB n = (2 * binom (3 * n - 3) (n - 1) : Int) := by
  cases n with
  | zero => omega
  | succ m =>
    have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hsub2 : 3 * (m + 1) - 3 = 3 * m := by omega
    have hsub3 : m + 1 - 1 = m := by omega
    rw [hsub1, hsub2, hsub3]
    cases m with
    | zero =>
      rfl
    | succ k =>
      let m := k + 1
      have hu_val : mapU (m + 1) = raney 3 2 m := by
        simp only [mapU, fpsShift]
        exact fussCat_pow_eq (by omega : 3 ≥ 1) m 2
      have hu2_val : fpsPow mapU 2 (m + 1) = raney 3 4 k := by
        have hmul : FPSEq (fpsPow mapU 2) (fpsShift (fpsShift (fpsPow (fussCat 3) 4))) := by
          have h1 : FPSEq (fpsPow mapU 2) (fpsMul mapU mapU) :=
            fpsMul_congr (fpsPow_one mapU) (fpsRefl mapU)
          have h2 : FPSEq (fpsMul mapU mapU)
              (fpsShift (fpsShift (fpsMul (fpsPow (fussCat 3) 2) (fpsPow (fussCat 3) 2)))) :=
            fpsTrans (fpsMul_shift_left _ _) (fpsShift_congr (fpsMul_shift_right _ _))
          exact fpsTrans h1 (fpsTrans h2 (fpsShift_congr (fpsShift_congr (fpsSymm (fpsPow_add (fussCat 3) 2 2)))))
        rw [hmul (m + 1)]
        simp only [fpsShift]
        exact fussCat_pow_eq (by omega : 3 ≥ 1) k 4
      -- Identity 1: (m + 1) * (2*m + 1) * raney 3 2 m = (3*m + 1) * binom (3*m) m
      have hterm1 : (((m + 1) * (2 * m + 1) : Nat) : Int) * raney 3 2 m =
          ((3 * m + 1 : Nat) : Int) * (binom (3 * m) m : Int) := by
        have hid := raney_identity (by omega : 3 ≥ 1) 2 m
        have harg : 2 + 3 * m = 3 * m + 2 := by omega
        rw [harg] at hid
        have hb1 : (2 * m + 2) * binom (3 * m + 2) m = (3 * m + 2) * binom (3 * m + 1) m := by
          have hs := binom_mul_sub (N := 3 * m + 1) (j := m) (by omega)
          have heq : 3 * m + 1 + 1 - m = 2 * m + 2 := by omega
          rw [heq] at hs
          exact hs
        have hb2 : (2 * m + 1) * binom (3 * m + 1) m = (3 * m + 1) * binom (3 * m) m := by
          have hs := binom_mul_sub (N := 3 * m) (j := m) (by omega)
          have heq : 3 * m + 1 - m = 2 * m + 1 := by omega
          rw [heq] at hs
          exact hs
        have hb : (2 * m + 2) * (2 * m + 1) * binom (3 * m + 2) m =
            (3 * m + 2) * (3 * m + 1) * binom (3 * m) m := by
          calc (2 * m + 2) * (2 * m + 1) * binom (3 * m + 2) m
              = (2 * m + 1) * ((2 * m + 2) * binom (3 * m + 2) m) := by
                  rw [Nat.mul_comm (2 * m + 2), Nat.mul_assoc]
            _ = (2 * m + 1) * ((3 * m + 2) * binom (3 * m + 1) m) := by rw [hb1]
            _ = (3 * m + 2) * ((2 * m + 1) * binom (3 * m + 1) m) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 1), Nat.mul_assoc]
            _ = (3 * m + 2) * ((3 * m + 1) * binom (3 * m) m) := by rw [hb2]
            _ = (3 * m + 2) * (3 * m + 1) * binom (3 * m) m := by rw [Nat.mul_assoc]
        have hbZ : ((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) * (binom (3 * m + 2) m : Int) =
            ((3 * m + 2 : Nat) : Int) * ((3 * m + 1 : Nat) : Int) * (binom (3 * m) m : Int) := by
          exact_mod_cast hb
        have hboth : (2 * ((3 * m + 2 : Nat) : Int)) * ((((m + 1) * (2 * m + 1) : Nat) : Int) * raney 3 2 m) =
            (2 * ((3 * m + 2 : Nat) : Int)) * (((3 * m + 1 : Nat) : Int) * (binom (3 * m) m : Int)) := by
          have h2m : (2 : Int) * (((m + 1) * (2 * m + 1) : Nat) : Int) =
              ((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
            push_cast; rw [← Int.mul_assoc]; congr 1
          calc (2 * ((3 * m + 2 : Nat) : Int)) * ((((m + 1) * (2 * m + 1) : Nat) : Int) * raney 3 2 m)
              = (2 * (((m + 1) * (2 * m + 1) : Nat) : Int)) * (((3 * m + 2 : Nat) : Int) * raney 3 2 m) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc ((3 * m + 2 : Nat) : Int),
                      Int.mul_comm ((3 * m + 2 : Nat) : Int), Int.mul_assoc, ← Int.mul_assoc 2]
            _ = ((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) * (2 * (binom (3 * m + 2) m : Int)) := by
                  rw [h2m, hid]; rfl
            _ = 2 * (((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) * (binom (3 * m + 2) m : Int)) := by
                  rw [← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc, Int.mul_assoc]
            _ = 2 * (((3 * m + 2 : Nat) : Int) * ((3 * m + 1 : Nat) : Int) * (binom (3 * m) m : Int)) := by
                  rw [hbZ]
            _ = (2 * ((3 * m + 2 : Nat) : Int)) * (((3 * m + 1 : Nat) : Int) * (binom (3 * m) m : Int)) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc 2]
        exact Int.eq_of_mul_eq_mul_left (by omega : 2 * ((3 * m + 2 : Nat) : Int) ≠ 0) hboth
      -- Identity 2: (m + 1) * (2*m + 1) * raney 3 4 k = (2*m) * binom (3*m) m
      have hterm2 : (((m + 1) * (2 * m + 1) : Nat) : Int) * raney 3 4 k =
          ((2 * m : Nat) : Int) * (binom (3 * m) m : Int) := by
        have hid := raney_identity (by omega : 3 ≥ 1) 4 k
        have harg : 4 + 3 * k = 3 * m + 1 := by omega
        rw [harg] at hid
        have hb1 : (2 * m + 2) * binom (3 * m + 1) k = (3 * m + 1) * binom (3 * m) k := by
          have hs := binom_mul_sub (N := 3 * m) (j := k) (by omega)
          have heq : 3 * m + 1 - k = 2 * m + 2 := by omega
          rw [heq] at hs
          exact hs
        have hb2 : (2 * m + 1) * binom (3 * m) k = m * binom (3 * m) m := by
          have hs := binom_step_left (N := 3 * m) (j := m) (by omega) (by omega)
          have heq1 : 3 * m + 1 - m = 2 * m + 1 := by omega
          have heq2 : m - 1 = k := by omega
          rw [heq1, heq2] at hs
          exact hs
        have hb : (2 * m + 2) * (2 * m + 1) * binom (3 * m + 1) k =
            (3 * m + 1) * m * binom (3 * m) m := by
          calc (2 * m + 2) * (2 * m + 1) * binom (3 * m + 1) k
              = (2 * m + 1) * ((2 * m + 2) * binom (3 * m + 1) k) := by
                  rw [Nat.mul_comm (2 * m + 2), Nat.mul_assoc]
            _ = (2 * m + 1) * ((3 * m + 1) * binom (3 * m) k) := by rw [hb1]
            _ = (3 * m + 1) * ((2 * m + 1) * binom (3 * m) k) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 1), Nat.mul_assoc]
            _ = (3 * m + 1) * (m * binom (3 * m) m) := by rw [hb2]
            _ = (3 * m + 1) * m * binom (3 * m) m := by rw [Nat.mul_assoc]
        have hbZ : ((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) * (binom (3 * m + 1) k : Int) =
            ((3 * m + 1 : Nat) : Int) * (m : Int) * (binom (3 * m) m : Int) := by
          exact_mod_cast hb
        have hboth : (2 * ((3 * m + 1 : Nat) : Int)) * ((((m + 1) * (2 * m + 1) : Nat) : Int) * raney 3 4 k) =
            (2 * ((3 * m + 1 : Nat) : Int)) * (((2 * m : Nat) : Int) * (binom (3 * m) m : Int)) := by
          have h2m : (2 : Int) * (((m + 1) * (2 * m + 1) : Nat) : Int) =
              ((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) := by
            push_cast; rw [← Int.mul_assoc]; congr 1
          calc (2 * ((3 * m + 1 : Nat) : Int)) * ((((m + 1) * (2 * m + 1) : Nat) : Int) * raney 3 4 k)
              = (2 * (((m + 1) * (2 * m + 1) : Nat) : Int)) * (((3 * m + 1 : Nat) : Int) * raney 3 4 k) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc ((3 * m + 1 : Nat) : Int),
                      Int.mul_comm ((3 * m + 1 : Nat) : Int), Int.mul_assoc, ← Int.mul_assoc 2]
            _ = ((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) * (4 * (binom (3 * m + 1) k : Int)) := by
                  rw [h2m, hid]; rfl
            _ = 4 * (((2 * m + 2 : Nat) : Int) * ((2 * m + 1 : Nat) : Int) * (binom (3 * m + 1) k : Int)) := by
                  rw [← Int.mul_assoc, Int.mul_comm _ 4, Int.mul_assoc, Int.mul_assoc]
            _ = 4 * (((3 * m + 1 : Nat) : Int) * (m : Int) * (binom (3 * m) m : Int)) := by
                  rw [hbZ]
            _ = (2 * ((3 * m + 1 : Nat) : Int)) * (((2 * m : Nat) : Int) * (binom (3 * m) m : Int)) := by
                  have h4 : (4 : Int) = 2 * 2 := rfl
                  have h2m' : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; rfl
                  rw [h4, h2m']
                  calc 2 * 2 * (((3 * m + 1 : Nat) : Int) * (m : Int) * (binom (3 * m) m : Int))
                      = 2 * (2 * (((3 * m + 1 : Nat) : Int) * (m : Int) * (binom (3 * m) m : Int))) := by
                          rw [Int.mul_assoc]
                    _ = 2 * (((3 * m + 1 : Nat) : Int) * (2 * (m : Int) * (binom (3 * m) m : Int))) := by
                          congr 1
                          rw [Int.mul_assoc ((3 * m + 1 : Nat) : Int),
                              ← Int.mul_assoc 2 ((3 * m + 1 : Nat) : Int),
                              Int.mul_comm 2 ((3 * m + 1 : Nat) : Int),
                              Int.mul_assoc ((3 * m + 1 : Nat) : Int),
                              ← Int.mul_assoc 2 (m : Int)]
                    _ = (2 * ((3 * m + 1 : Nat) : Int)) * (2 * (m : Int) * (binom (3 * m) m : Int)) := by
                          rw [← Int.mul_assoc]
        exact Int.eq_of_mul_eq_mul_left (by omega : 2 * ((3 * m + 1 : Nat) : Int) ≠ 0) hboth
      simp only [mapB, fpsSub, fpsScale]
      rw [hu_val, hu2_val, Int.mul_sub]
      have hL1 : (((m + 1) * (2 * m + 1) : Nat) : Int) * (2 * raney 3 2 m) =
          2 * (((3 * m + 1 : Nat) : Int) * (binom (3 * m) m : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc, hterm1]
      have hL2 : (((m + 1) * (2 * m + 1) : Nat) : Int) * (3 * raney 3 4 k) =
          3 * (((2 * m : Nat) : Int) * (binom (3 * m) m : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm _ 3, Int.mul_assoc, hterm2]
      rw [hL1, hL2, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_mul]
      have hcoef : 2 * ((3 * m + 1 : Nat) : Int) - 3 * ((2 * m : Nat) : Int) = 2 := by
        push_cast; omega
      rw [hcoef]

private def tutteV : FPS := fpsShift (fpsPow mapT 2)

private theorem tutteV_rel_T :
    FPSEq mapT (fpsAdd (fpsConst 1) (fpsScale 3 tutteV)) := by
  intro n
  rw [mapT_eq n]
  cases n with
  | zero => simp [tutteV, fpsAdd, fpsConst, fpsShift, fpsScale]
  | succ m => simp [tutteV, fpsAdd, fpsConst, fpsShift, fpsScale]

private theorem mapM_eq_poly_V :
    FPSEq mapM (fpsAdd (fpsConst 1) (fpsSub (fpsScale 2 tutteV) (fpsScale 3 (fpsPow tutteV 2)))) := by
  intro n
  have hrel := mapM_rel n
  have hT := tutteV_rel_T
  have hT2 : FPSEq (fpsPow mapT 2)
      (fpsAdd (fpsConst 1) (fpsAdd (fpsScale 6 tutteV) (fpsScale 9 (fpsPow tutteV 2)))) := by
    have h1 : FPSEq (fpsPow mapT 2) (fpsMul mapT mapT) :=
      fpsMul_congr (fpsPow_one mapT) (fpsRefl mapT)
    have h2 : FPSEq (fpsMul mapT mapT)
        (fpsMul (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))
          (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))) :=
      fpsMul_congr hT hT
    have h3 := fpsMul_add_right (fpsConst 1) (fpsScale 3 tutteV)
      (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))
    have h4 := fpsMul_one_left (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))
    have h5 := fpsMul_add_left (fpsScale 3 tutteV) (fpsConst 1) (fpsScale 3 tutteV)
    have h6 := fpsMul_one_right (fpsScale 3 tutteV)
    have h7 : FPSEq (fpsMul (fpsScale 3 tutteV) (fpsScale 3 tutteV)) (fpsScale 9 (fpsPow tutteV 2)) :=
      fpsTrans (fpsMul_scale_left 3 tutteV (fpsScale 3 tutteV))
        (fpsTrans (fpsScale_congr
          (fpsTrans (fpsMul_comm tutteV (fpsScale 3 tutteV))
            (fpsMul_scale_left 3 tutteV tutteV)))
          (fun m => by
            simp only [fpsScale]
            have hp : fpsMul tutteV tutteV m = fpsPow tutteV 2 m :=
              fpsSymm (fpsMul_congr (fpsPow_one tutteV) (fpsRefl tutteV)) m
            rw [hp, ← Int.mul_assoc]
            rfl))
    intro m
    have hh1 := h1 m
    have hh2 := h2 m
    have hh3 := h3 m
    have hh4 := h4 m
    have hh5 := h5 m
    have hh6 := h6 m
    have hh7 := h7 m
    simp only [fpsAdd, fpsScale] at hh1 hh2 hh3 hh4 hh5 hh6 hh7 ⊢
    omega
  have hT_n := hT n
  have hT2_n := hT2 n
  simp only [fpsAdd, fpsSub, fpsScale] at hrel hT_n hT2_n ⊢
  omega

private theorem mapM_factor_VT :
    FPSEq mapM (fpsMul (fpsSub (fpsConst 1) tutteV) mapT) := by
  have h1 : FPSEq (fpsMul (fpsSub (fpsConst 1) tutteV) mapT)
      (fpsMul (fpsSub (fpsConst 1) tutteV) (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))) :=
    fpsMul_congr (fpsRefl _) tutteV_rel_T
  have h2 := fpsMul_sub_right (fpsConst 1) tutteV (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))
  have h3 := fpsMul_one_left (fpsAdd (fpsConst 1) (fpsScale 3 tutteV))
  have h4 := fpsMul_add_left tutteV (fpsConst 1) (fpsScale 3 tutteV)
  have h5 := fpsMul_one_right tutteV
  have h6 : FPSEq (fpsMul tutteV (fpsScale 3 tutteV)) (fpsScale 3 (fpsPow tutteV 2)) :=
    fpsTrans (fpsMul_comm tutteV (fpsScale 3 tutteV))
      (fpsTrans (fpsMul_scale_left 3 tutteV tutteV)
        (fpsScale_congr (fpsSymm (fpsMul_congr (fpsPow_one tutteV) (fpsRefl tutteV)))))
  refine fpsTrans mapM_eq_poly_V ?_
  intro n
  have hh1 := h1 n
  have hh2 := h2 n
  have hh3 := h3 n
  have hh4 := h4 n
  have hh5 := h5 n
  have hh6 := h6 n
  simp only [fpsAdd, fpsSub, fpsScale] at hh1 hh2 hh3 hh4 hh5 hh6 ⊢
  omega

private theorem tutteV_cubic_eq :
    FPSEq (fpsMul tutteV (fpsPow (fpsSub (fpsConst 1) tutteV) 2)) (fpsShift (fpsPow mapM 2)) := by
  have hM2 : FPSEq (fpsPow mapM 2)
      (fpsMul (fpsPow (fpsSub (fpsConst 1) tutteV) 2) (fpsPow mapT 2)) :=
    fpsTrans (fpsPow_congr mapM_factor_VT 2) (fpsPow_mul _ _ 2)
  have hsh : FPSEq (fpsShift (fpsPow mapM 2))
      (fpsMul (fpsPow (fpsSub (fpsConst 1) tutteV) 2) tutteV) :=
    fpsTrans (fpsShift_congr hM2) (fpsSymm (fpsMul_shift_right _ _))
  exact fpsTrans (fpsMul_comm tutteV _) (fpsSymm hsh)

private theorem tutte_composition_identity :
    FPSEq mapM (fpsAdd (fpsConst 1) (fpsComp mapB (fpsShift (fpsPow mapM 2)))) := by
  let g := fpsShift (fpsPow mapM 2)
  have hg0 : g 0 = 0 := rfl
  let ucomp := fpsComp mapU g
  have hucomp0 : ucomp 0 = 0 := by
    simp [ucomp, fpsComp, sumNat, mapU, fpsShift]
  have hucomp_eq : FPSEq (fpsMul ucomp (fpsPow (fpsSub (fpsConst 1) ucomp) 2)) g := by
    have hcomp_eq : FPSEq (fpsComp (fpsMul mapU (fpsPow (fpsSub (fpsConst 1) mapU) 2)) g) g :=
      fpsTrans (fun n => by
        simp only [fpsComp]
        apply sumNat_congr
        intro k _
        rw [mapU_eq k]) (fpsComp_x hg0)
    have h1 := fpsComp_mul hg0 mapU (fpsPow (fpsSub (fpsConst 1) mapU) 2)
    have h2 := fpsComp_pow hg0 (fpsSub (fpsConst 1) mapU) 2
    have h3 := fpsTrans (fpsComp_sub (fpsConst 1) mapU g)
      (fpsSub_congr (fpsComp_const 1 g) (fpsRefl _))
    have h4 : FPSEq (fpsComp (fpsMul mapU (fpsPow (fpsSub (fpsConst 1) mapU) 2)) g)
        (fpsMul ucomp (fpsPow (fpsSub (fpsConst 1) ucomp) 2)) :=
      fpsTrans h1 (fpsMul_congr (fpsRefl _) (fpsTrans h2 (fpsPow_congr h3 2)))
    exact fpsTrans (fpsSymm h4) hcomp_eq
  have huV : FPSEq ucomp tutteV :=
    u_cubic_unique hucomp0 rfl hucomp_eq tutteV_cubic_eq
  have hBcomp : FPSEq (fpsComp mapB g)
      (fpsSub (fpsScale 2 tutteV) (fpsScale 3 (fpsPow tutteV 2))) := by
    have h1 := fpsComp_sub (fpsScale 2 mapU) (fpsScale 3 (fpsPow mapU 2)) g
    have h2 := fpsComp_scale 2 mapU g
    have h3 := fpsTrans (fpsComp_scale 3 (fpsPow mapU 2) g)
      (fpsScale_congr (fpsComp_pow hg0 mapU 2))
    exact fpsTrans h1 (fpsSub_congr
      (fpsTrans h2 (fpsScale_congr huV))
      (fpsTrans h3 (fpsScale_congr (fpsPow_congr huV 2))))
  exact fpsTrans mapM_eq_poly_V (fpsAdd_congr (fpsRefl _) (fpsSymm hBcomp))

/-! ## Section 6: 3-connected planar triangulations -/

private def triS : FPS := fpsShift (fpsPow (fussCat 4) 3)

private def triTau : FPS := fpsSub triS (fpsScale 2 (fpsPow triS 2))

private theorem triS_eq :
    FPSEq (fpsMul triS (fpsPow (fpsSub (fpsConst 1) triS) 3)) fpsX := by
  let F4 := fussCat 4
  have hF4 : FPSEq F4 (fpsAdd (fpsConst 1) (fpsShift (fpsPow F4 4))) := fussCat_eq (by omega)
  have hinv : FPSEq (fpsMul F4 (fpsSub (fpsConst 1) triS)) (fpsConst 1) := by
    have h1 := fpsMul_sub_left F4 (fpsConst 1) triS
    have h2 : FPSEq (fpsMul F4 triS) (fpsShift (fpsPow F4 4)) :=
      fpsTrans (fpsMul_shift_right F4 (fpsPow F4 3))
        (fpsShift_congr
          (fpsTrans (fpsMul_congr (fpsSymm (fpsPow_one F4)) (fpsRefl _))
            (fpsSymm (fpsPow_add F4 1 3))))
    have h3 : FPSEq (fpsSub (fpsMul F4 (fpsConst 1)) (fpsMul F4 triS))
        (fpsSub F4 (fpsShift (fpsPow F4 4))) :=
      fpsSub_congr (fpsMul_one_right F4) h2
    refine fpsTrans (fpsTrans h1 h3) ?_
    intro n
    simp only [fpsSub]
    have hfn := hF4 n
    simp only [fpsAdd] at hfn
    omega
  have hcube : FPSEq (fpsMul (fpsPow F4 3) (fpsPow (fpsSub (fpsConst 1) triS) 3)) (fpsConst 1) :=
    fpsTrans (fpsSymm (fpsPow_mul F4 (fpsSub (fpsConst 1) triS) 3))
      (fpsTrans (fpsPow_congr hinv 3) (fpsPow_const_one 3))
  exact fpsTrans (fpsMul_shift_left (fpsPow F4 3) (fpsPow (fpsSub (fpsConst 1) triS) 3))
    (fpsTrans (fpsShift_congr hcube) fpsShift_one)

private theorem expand_s_quartic (w : FPS) :
    FPSEq (fpsMul w (fpsPow (fpsSub (fpsConst 1) w) 3))
      (fpsSub (fpsAdd (fpsSub w (fpsScale 3 (fpsPow w 2))) (fpsScale 3 (fpsPow w 3))) (fpsPow w 4)) := by
  have h3 : FPSEq (fpsMul w (fpsPow (fpsSub (fpsConst 1) w) 3))
      (fpsMul (fpsMul w (fpsPow (fpsSub (fpsConst 1) w) 2)) (fpsSub (fpsConst 1) w)) := by
    simp only [fpsPow]
    exact fpsSymm (fpsMul_assoc _ _ _)
  have hstep : FPSEq (fpsMul (fpsMul w (fpsPow (fpsSub (fpsConst 1) w) 2)) (fpsSub (fpsConst 1) w))
      (fpsMul (fpsAdd (fpsSub w (fpsScale 2 (fpsPow w 2))) (fpsPow w 3)) (fpsSub (fpsConst 1) w)) :=
    fpsMul_congr (expand_u_cubic w) (fpsRefl _)
  have ha := fpsMul_sub_left (fpsAdd (fpsSub w (fpsScale 2 (fpsPow w 2))) (fpsPow w 3)) (fpsConst 1) w
  have hb := fpsMul_one_right (fpsAdd (fpsSub w (fpsScale 2 (fpsPow w 2))) (fpsPow w 3))
  have hc := fpsMul_add_right (fpsSub w (fpsScale 2 (fpsPow w 2))) (fpsPow w 3) w
  have hd := fpsMul_sub_right w (fpsScale 2 (fpsPow w 2)) w
  have hw2 : FPSEq (fpsMul w w) (fpsPow w 2) :=
    fpsSymm (fpsMul_congr (fpsPow_one w) (fpsRefl w))
  have hw3 : FPSEq (fpsMul (fpsScale 2 (fpsPow w 2)) w) (fpsScale 2 (fpsPow w 3)) :=
    fpsMul_scale_left 2 (fpsPow w 2) w
  intro n
  have hh3 := fpsTrans h3 hstep n
  have hha := ha n
  have hhb := hb n
  have hhc := hc n
  have hhd := hd n
  have hhw2 := hw2 n
  have hhw3 := hw3 n
  simp only [fpsAdd, fpsSub, fpsScale, fpsPow] at hh3 hha hhb hhc hhd hhw2 hhw3 ⊢
  omega

private theorem triS_unique (s' : FPS) (hs0 : s' 0 = 0)
    (heq : FPSEq (fpsMul s' (fpsPow (fpsSub (fpsConst 1) s') 3)) fpsX) :
    FPSEq s' triS := by
  apply strong_ind
  intro n ih
  have h1 := fpsTrans (fpsSymm (expand_s_quartic s')) heq n
  have h2 := fpsTrans (fpsSymm (expand_s_quartic triS)) triS_eq n
  have htriS0 : triS 0 = 0 := rfl
  have hp2 : fpsPow s' 2 n = fpsPow triS 2 n :=
    fpsPow_vanish_eq_lt hs0 htriS0 (fun m hm => ih m hm) 2 (by omega)
  have hp3 : fpsPow s' 3 n = fpsPow triS 3 n :=
    fpsPow_vanish_eq_lt hs0 htriS0 (fun m hm => ih m hm) 3 (by omega)
  have hp4 : fpsPow s' 4 n = fpsPow triS 4 n :=
    fpsPow_vanish_eq_lt hs0 htriS0 (fun m hm => ih m hm) 4 (by omega)
  simp only [fpsAdd, fpsSub, fpsScale] at h1 h2
  omega

private theorem triTau_closed (n : Nat) :
    (((n + 1) * (3 * n + 2) : Nat) : Int) * triTau (n + 1) = (2 * binom (4 * n + 1) n : Int) := by
  cases n with
  | zero => rfl
  | succ k =>
    let n := k + 1
    have hs_val : triS (n + 1) = raney 4 3 n := by
      simp only [triS, fpsShift]
      exact fussCat_pow_eq (by omega : 4 ≥ 1) n 3
    have hs2_val : fpsPow triS 2 (n + 1) = raney 4 6 k := by
      have hmul : FPSEq (fpsPow triS 2) (fpsShift (fpsShift (fpsPow (fussCat 4) 6))) := by
        have h1 : FPSEq (fpsPow triS 2) (fpsMul triS triS) :=
          fpsMul_congr (fpsPow_one triS) (fpsRefl triS)
        have h2 : FPSEq (fpsMul triS triS)
            (fpsShift (fpsShift (fpsMul (fpsPow (fussCat 4) 3) (fpsPow (fussCat 4) 3)))) :=
          fpsTrans (fpsMul_shift_left _ _) (fpsShift_congr (fpsMul_shift_right _ _))
        exact fpsTrans h1 (fpsTrans h2 (fpsShift_congr (fpsShift_congr (fpsSymm (fpsPow_add (fussCat 4) 3 3)))))
      rw [hmul (n + 1)]
      simp only [fpsShift]
      exact fussCat_pow_eq (by omega : 4 ≥ 1) k 6
    -- Identity 1: (n + 1) * (3*n + 2) * raney 4 3 n = (4*n + 2) * binom (4*n + 1) n
    have hterm1 : (((n + 1) * (3 * n + 2) : Nat) : Int) * raney 4 3 n =
        ((4 * n + 2 : Nat) : Int) * (binom (4 * n + 1) n : Int) := by
      have hid := raney_identity (by omega : 4 ≥ 1) 3 n
      have harg : 3 + 4 * n = 4 * n + 3 := by omega
      rw [harg] at hid
      have hb1 : (3 * n + 3) * binom (4 * n + 3) n = (4 * n + 3) * binom (4 * n + 2) n := by
        have hs := binom_mul_sub (N := 4 * n + 2) (j := n) (by omega)
        have heq : 4 * n + 2 + 1 - n = 3 * n + 3 := by omega
        rw [heq] at hs
        exact hs
      have hb2 : (3 * n + 2) * binom (4 * n + 2) n = (4 * n + 2) * binom (4 * n + 1) n := by
        have hs := binom_mul_sub (N := 4 * n + 1) (j := n) (by omega)
        have heq : 4 * n + 1 + 1 - n = 3 * n + 2 := by omega
        rw [heq] at hs
        exact hs
      have hb : (3 * n + 3) * (3 * n + 2) * binom (4 * n + 3) n =
          (4 * n + 3) * (4 * n + 2) * binom (4 * n + 1) n := by
        calc (3 * n + 3) * (3 * n + 2) * binom (4 * n + 3) n
            = (3 * n + 2) * ((3 * n + 3) * binom (4 * n + 3) n) := by
                rw [Nat.mul_comm (3 * n + 3), Nat.mul_assoc]
          _ = (3 * n + 2) * ((4 * n + 3) * binom (4 * n + 2) n) := by rw [hb1]
          _ = (4 * n + 3) * ((3 * n + 2) * binom (4 * n + 2) n) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (3 * n + 2), Nat.mul_assoc]
          _ = (4 * n + 3) * ((4 * n + 2) * binom (4 * n + 1) n) := by rw [hb2]
          _ = (4 * n + 3) * (4 * n + 2) * binom (4 * n + 1) n := by rw [Nat.mul_assoc]
      have hbZ : ((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) * (binom (4 * n + 3) n : Int) =
          ((4 * n + 3 : Nat) : Int) * ((4 * n + 2 : Nat) : Int) * (binom (4 * n + 1) n : Int) := by
        exact_mod_cast hb
      have hboth : (3 * ((4 * n + 3 : Nat) : Int)) * ((((n + 1) * (3 * n + 2) : Nat) : Int) * raney 4 3 n) =
          (3 * ((4 * n + 3 : Nat) : Int)) * (((4 * n + 2 : Nat) : Int) * (binom (4 * n + 1) n : Int)) := by
        have h3n : (3 : Int) * (((n + 1) * (3 * n + 2) : Nat) : Int) =
            ((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) := by
          push_cast; rw [← Int.mul_assoc]; congr 1
        calc (3 * ((4 * n + 3 : Nat) : Int)) * ((((n + 1) * (3 * n + 2) : Nat) : Int) * raney 4 3 n)
            = (3 * (((n + 1) * (3 * n + 2) : Nat) : Int)) * (((4 * n + 3 : Nat) : Int) * raney 4 3 n) := by
                rw [Int.mul_assoc, ← Int.mul_assoc ((4 * n + 3 : Nat) : Int),
                    Int.mul_comm ((4 * n + 3 : Nat) : Int), Int.mul_assoc, ← Int.mul_assoc 3]
          _ = ((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) * (3 * (binom (4 * n + 3) n : Int)) := by
                rw [h3n, hid]; rfl
          _ = 3 * (((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) * (binom (4 * n + 3) n : Int)) := by
                rw [← Int.mul_assoc, Int.mul_comm _ 3, Int.mul_assoc, Int.mul_assoc]
          _ = 3 * (((4 * n + 3 : Nat) : Int) * ((4 * n + 2 : Nat) : Int) * (binom (4 * n + 1) n : Int)) := by
                rw [hbZ]
          _ = (3 * ((4 * n + 3 : Nat) : Int)) * (((4 * n + 2 : Nat) : Int) * (binom (4 * n + 1) n : Int)) := by
                rw [Int.mul_assoc, ← Int.mul_assoc 3]
      exact Int.eq_of_mul_eq_mul_left (by omega : 3 * ((4 * n + 3 : Nat) : Int) ≠ 0) hboth
    -- Identity 2: (n + 1) * (3*n + 2) * raney 4 6 k = (2*n) * binom (4*n + 1) n
    have hterm2 : (((n + 1) * (3 * n + 2) : Nat) : Int) * raney 4 6 k =
        ((2 * n : Nat) : Int) * (binom (4 * n + 1) n : Int) := by
      have hid := raney_identity (by omega : 4 ≥ 1) 6 k
      have harg : 6 + 4 * k = 4 * n + 2 := by omega
      rw [harg] at hid
      have hb1 : (3 * n + 3) * binom (4 * n + 2) k = (4 * n + 2) * binom (4 * n + 1) k := by
        have hs := binom_mul_sub (N := 4 * n + 1) (j := k) (by omega)
        have heq : 4 * n + 1 + 1 - k = 3 * n + 3 := by omega
        rw [heq] at hs
        exact hs
      have hb2 : (3 * n + 2) * binom (4 * n + 1) k = n * binom (4 * n + 1) n := by
        have hs := binom_step_left (N := 4 * n + 1) (j := n) (by omega) (by omega)
        have heq1 : 4 * n + 1 + 1 - n = 3 * n + 2 := by omega
        have heq2 : n - 1 = k := by omega
        rw [heq1, heq2] at hs
        exact hs
      have hb : (3 * n + 3) * (3 * n + 2) * binom (4 * n + 2) k =
          (4 * n + 2) * n * binom (4 * n + 1) n := by
        calc (3 * n + 3) * (3 * n + 2) * binom (4 * n + 2) k
            = (3 * n + 2) * ((3 * n + 3) * binom (4 * n + 2) k) := by
                rw [Nat.mul_comm (3 * n + 3), Nat.mul_assoc]
          _ = (3 * n + 2) * ((4 * n + 2) * binom (4 * n + 1) k) := by rw [hb1]
          _ = (4 * n + 2) * ((3 * n + 2) * binom (4 * n + 1) k) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (3 * n + 2), Nat.mul_assoc]
          _ = (4 * n + 2) * (n * binom (4 * n + 1) n) := by rw [hb2]
          _ = (4 * n + 2) * n * binom (4 * n + 1) n := by rw [Nat.mul_assoc]
      have hbZ : ((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) * (binom (4 * n + 2) k : Int) =
          ((4 * n + 2 : Nat) : Int) * (n : Int) * (binom (4 * n + 1) n : Int) := by
        exact_mod_cast hb
      have hboth : (3 * ((4 * n + 2 : Nat) : Int)) * ((((n + 1) * (3 * n + 2) : Nat) : Int) * raney 4 6 k) =
          (3 * ((4 * n + 2 : Nat) : Int)) * (((2 * n : Nat) : Int) * (binom (4 * n + 1) n : Int)) := by
        have h3n : (3 : Int) * (((n + 1) * (3 * n + 2) : Nat) : Int) =
            ((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) := by
          push_cast; rw [← Int.mul_assoc]; congr 1
        calc (3 * ((4 * n + 2 : Nat) : Int)) * ((((n + 1) * (3 * n + 2) : Nat) : Int) * raney 4 6 k)
            = (3 * (((n + 1) * (3 * n + 2) : Nat) : Int)) * (((4 * n + 2 : Nat) : Int) * raney 4 6 k) := by
                rw [Int.mul_assoc, ← Int.mul_assoc ((4 * n + 2 : Nat) : Int),
                    Int.mul_comm ((4 * n + 2 : Nat) : Int), Int.mul_assoc, ← Int.mul_assoc 3]
          _ = ((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) * (6 * (binom (4 * n + 2) k : Int)) := by
                rw [h3n, hid]; rfl
          _ = 6 * (((3 * n + 3 : Nat) : Int) * ((3 * n + 2 : Nat) : Int) * (binom (4 * n + 2) k : Int)) := by
                rw [← Int.mul_assoc, Int.mul_comm _ 6, Int.mul_assoc, Int.mul_assoc]
          _ = 6 * (((4 * n + 2 : Nat) : Int) * (n : Int) * (binom (4 * n + 1) n : Int)) := by
                rw [hbZ]
          _ = (3 * ((4 * n + 2 : Nat) : Int)) * (((2 * n : Nat) : Int) * (binom (4 * n + 1) n : Int)) := by
                have h6 : (6 : Int) = 3 * 2 := rfl
                have h2n' : ((2 * n : Nat) : Int) = 2 * (n : Int) := by push_cast; rfl
                rw [h6, h2n']
                calc 3 * 2 * (((4 * n + 2 : Nat) : Int) * (n : Int) * (binom (4 * n + 1) n : Int))
                    = 3 * (2 * (((4 * n + 2 : Nat) : Int) * (n : Int) * (binom (4 * n + 1) n : Int))) := by
                        rw [Int.mul_assoc]
                  _ = 3 * (((4 * n + 2 : Nat) : Int) * (2 * (n : Int) * (binom (4 * n + 1) n : Int))) := by
                        congr 1
                        rw [Int.mul_assoc ((4 * n + 2 : Nat) : Int),
                            ← Int.mul_assoc 2 ((4 * n + 2 : Nat) : Int),
                            Int.mul_comm 2 ((4 * n + 2 : Nat) : Int),
                            Int.mul_assoc ((4 * n + 2 : Nat) : Int),
                            ← Int.mul_assoc 2 (n : Int)]
                  _ = (3 * ((4 * n + 2 : Nat) : Int)) * (2 * (n : Int) * (binom (4 * n + 1) n : Int)) := by
                        rw [← Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left (by omega : 3 * ((4 * n + 2 : Nat) : Int) ≠ 0) hboth
    simp only [triTau, fpsSub, fpsScale]
    rw [hs_val, hs2_val, Int.mul_sub]
    have hL2 : (((n + 1) * (3 * n + 2) : Nat) : Int) * (2 * raney 4 6 k) =
        2 * (((2 * n : Nat) : Int) * (binom (4 * n + 1) n : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm _ 2, Int.mul_assoc, hterm2]
    rw [hterm1, hL2, ← Int.mul_assoc, ← Int.sub_mul]
    have hcoef : ((4 * n + 2 : Nat) : Int) - 2 * ((2 * n : Nat) : Int) = 2 := by
      push_cast; omega
    rw [hcoef]

end OMA.P_mo_433126

theorem OMA.solution : type_of% @OMA.S_mo_433126.main := by
  open OMA.S_mo_433126 OMA.P_mo_433126 in
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    refine ⟨fussCat r, fussCat_eq hr, ?_, ?_⟩
    · intro G hG
      exact fussCat_unique r (fussCat r) G (fussCat_eq hr) hG
    · intro p n
      rw [fussCat_pow_eq hr n p]
      exact raney_identity hr p n
  · refine ⟨mapT, mapM, mapT_eq, mapM_rel, mapM_closed, ?_, ?_⟩
    · exact ⟨tutteM, tutteM_isCatalytic, tutteM_unique, catalytic_matches_upto5⟩
    · refine ⟨mapU, mapB, rfl, mapU_eq, ?_, fpsRefl mapB, mapB_closed, tutte_composition_identity⟩
      intro u' hu0 hu'
      exact u_cubic_unique hu0 rfl hu' mapU_eq
  · exact ⟨triS, triTau, rfl, triS_eq, triS_unique, fpsRefl triTau, triTau_closed⟩
