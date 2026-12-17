import OMAStatements.S_mo_104397

namespace OMA.S_mo_104397

/-! ## Section 1: Finite Sums, Products & Formal Power Series Algebra -/

private lemma finSum_congr {R : Type} [Add R] [Zero R] {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma finSum_zero {R : Type} [CommRing R] (n : Nat) :
    finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, add_zero]

private lemma finSum_const {R : Type} [CommRing R] (n : Nat) (c : R) :
    finSum n (fun _ => c) = (n : R) * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.cast_succ]
    ring

private lemma finSum_add {R : Type} [CommRing R] (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_mul_left {R : Type} [CommRing R] (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_mul_right {R : Type} [CommRing R] (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih]
    ring

private lemma finSum_single {R : Type} [CommRing R] (n k : Nat) (hk : k < n) (f : Nat → R)
    (hzero : ∀ i, i < n → i ≠ k → f i = 0) : finSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [finSum]
    by_cases hkn : k = n
    · subst hkn
      have h0 : finSum k f = 0 := by
        rw [finSum_congr (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact finSum_zero k
      rw [h0, zero_add]
    · have hk' : k < n := by omega
      have hfn : f n = 0 := hzero n (Nat.lt_succ_self n) (Ne.symm hkn)
      rw [ih hk' (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne), hfn, add_zero]

private lemma finSum_succ_shift {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum] at ih ⊢
    rw [ih]
    ring

private lemma finSum_rev {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    finSum n (fun i => f (n - 1 - i)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_shift]
    simp only [finSum]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hrest : finSum n (fun i => f (n + 1 - 1 - (i + 1))) = finSum n f := by
      rw [← ih]
      apply finSum_congr
      intro i _
      congr 1
      omega
    rw [hrest, add_comm]

private lemma finProd_congr {R : Type} [Mul R] [One R] {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : finProd n f = finProd n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finProd]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma finProd_add {R : Type} [CommRing R] (a b : Nat) (f : Nat → R) :
    finProd (a + b) f = finProd a f * finProd b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [finProd]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, finProd, finProd, ih]
    ring

private lemma finProd_const {R : Type} [CommRing R] (n : Nat) (c : R) :
    finProd n (fun _ => c) = c ^ n := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih, pow_succ]

private lemma finProd_mul {R : Type} [CommRing R] (n : Nat) (f g : Nat → R) :
    finProd n (fun i => f i * g i) = finProd n f * finProd n g := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih]
    ring

private lemma finProd_pow {R : Type} [CommRing R] (n : Nat) (z : R) :
    finProd n (fun j => z ^ j) = z ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih, ← pow_add]
    congr 1
    have h2 : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨k * (k + k - 1), ?_⟩
        have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
        omega
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have h1 : 2 * k + 1 - 1 = 2 * k := by omega
        rw [h1]
        ring
    have hmul : 2 * (n * (n - 1) / 2 + n) = (n + 1) * n := by
      have hdiv := Nat.mul_div_cancel' h2
      rcases n with _ | n'
      · simp
      · have hsub : n' + 1 - 1 = n' := by omega
        rw [hsub] at hdiv ⊢
        have : 2 * ((n' + 1) * n' / 2 + (n' + 1)) = (n' + 1) * n' + 2 * (n' + 1) := by omega
        rw [this]
        ring
    have hsub2 : n + 1 - 1 = n := by omega
    rw [hsub2]
    omega

private lemma fpsMul_comm {R : Type} [CommRing R] (p q : FPS R) :
    fpsMul p q = fpsMul q p := by
  funext n
  unfold fpsMul
  rw [← finSum_rev (n + 1) (fun i => p i * q (n - i))]
  apply finSum_congr
  intro i hi
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, mul_comm]

private lemma fpsOne_mul {R : Type} [CommRing R] (p : FPS R) :
    fpsMul fpsOne p = p := by
  funext n
  unfold fpsMul
  rw [finSum_single (n + 1) 0 (Nat.zero_lt_succ n)]
  · simp [fpsOne]
  · intro i _ hne
    rcases i with _ | i'
    · exact False.elim (hne rfl)
    · simp [fpsOne]

private lemma fpsMul_one {R : Type} [CommRing R] (p : FPS R) :
    fpsMul p fpsOne = p := by
  rw [fpsMul_comm, fpsOne_mul]

private lemma fpsMul_eulerPoly_one {R : Type} [CommRing R] (p : FPS R) (a : R) (n : Nat) :
    fpsMul p (eulerPoly a 1) n =
      match n with
      | 0 => p 0
      | m + 1 => p (m + 1) - a * p m := by
  cases n with
  | zero =>
    simp [fpsMul, finSum, eulerPoly]
  | succ m =>
    unfold fpsMul
    simp only [finSum]
    have hrest : finSum m (fun i => p i * eulerPoly a 1 (m + 1 - i)) = 0 := by
      have hz : finSum m (fun i => p i * eulerPoly a 1 (m + 1 - i)) = finSum m (fun _ => (0 : R)) := by
        apply finSum_congr
        intro i hi
        have hgt : m + 1 - i ≠ 0 ∧ m + 1 - i ≠ 1 := by omega
        simp [eulerPoly, hgt.1, hgt.2]
      rw [hz, finSum_zero]
    have h1 : m + 1 - m = 1 := by omega
    have h0 : m + 1 - (m + 1) = 0 := by omega
    rw [hrest, h1, h0]
    simp only [eulerPoly, zero_add]
    have h10 : (1 : Nat) ≠ 0 := by decide
    simp only [h10, ite_false, ite_true]
    ring

private lemma fpsMul_assoc {R : Type} [CommRing R] (p q r : FPS R) :
    fpsMul (fpsMul p q) r = fpsMul p (fpsMul q r) := by
  funext n
  unfold fpsMul
  have hL : finSum (n + 1) (fun k => finSum (k + 1) (fun i => p i * q (k - i)) * r (n - k)) =
      finSum (n + 1) (fun k => finSum (n + 1) (fun i => if i ≤ k then p i * q (k - i) * r (n - k) else 0)) := by
    apply finSum_congr
    intro k hk
    rw [← finSum_mul_right]
    have hsplit : ∀ m, k < m →
        finSum m (fun i => if i ≤ k then p i * q (k - i) * r (n - k) else 0) =
        finSum (k + 1) (fun i => p i * q (k - i) * r (n - k)) := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ih =>
        intro hm
        by_cases hkm : k + 1 = m + 1
        · have hkeq : k = m := by omega
          subst hkeq
          apply finSum_congr
          intro i hi
          have hle : i ≤ k := by omega
          simp [hle]
        · have hklt : k < m := by omega
          simp only [finSum]
          have hnot : ¬ m ≤ k := by omega
          simp only [hnot, ite_false, add_zero]
          exact ih hklt
    exact (hsplit (n + 1) hk).symm
  have hswap : ∀ (a b : Nat) (F : Nat → Nat → R),
      finSum a (fun k => finSum b (fun i => F k i)) =
      finSum b (fun i => finSum a (fun k => F k i)) := by
    intro a b F
    induction a with
    | zero =>
      simp only [finSum]
      exact (finSum_zero b).symm
    | succ a ih =>
      simp only [finSum, ih, finSum_add]
  rw [hL, hswap]
  apply finSum_congr
  intro i hi
  rw [← finSum_mul_left]
  have hshift : ∀ m, i ≤ m →
      finSum (m + 1) (fun k => if i ≤ k then p i * q (k - i) * r (n - k) else 0) =
      finSum (m - i + 1) (fun j => p i * (q j * r (n - (i + j)))) := by
    intro m
    induction m with
    | zero =>
      intro him
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [finSum, Nat.sub_zero, Nat.le_refl, ite_true, Nat.zero_add]
      ring
    | succ m ih =>
      intro him
      by_cases himeq : i = m + 1
      · rw [himeq]
        have h0 : finSum (m + 1) (fun k => if m + 1 ≤ k then p (m + 1) * q (k - (m + 1)) * r (n - k) else 0) = 0 := by
          have hz : finSum (m + 1) (fun k => if m + 1 ≤ k then p (m + 1) * q (k - (m + 1)) * r (n - k) else 0) =
              finSum (m + 1) (fun _ => (0 : R)) := by
            apply finSum_congr
            intro k hk
            have hnot : ¬ m + 1 ≤ k := by omega
            simp [hnot]
          rw [hz, finSum_zero]
        have hLHS : finSum (m + 1 + 1) (fun k => if m + 1 ≤ k then p (m + 1) * q (k - (m + 1)) * r (n - k) else 0) =
            finSum (m + 1) (fun k => if m + 1 ≤ k then p (m + 1) * q (k - (m + 1)) * r (n - k) else 0) +
              (if m + 1 ≤ m + 1 then p (m + 1) * q (m + 1 - (m + 1)) * r (n - (m + 1)) else 0) := rfl
        rw [hLHS, h0, zero_add, Nat.sub_self]
        simp only [Nat.le_refl, ite_true, finSum, zero_add, Nat.add_zero]
        ring
      · have hilt : i ≤ m := by omega
        have hsub : m + 1 - i + 1 = (m - i + 1) + 1 := by omega
        rw [hsub]
        have hLHS : finSum (m + 1 + 1) (fun k => if i ≤ k then p i * q (k - i) * r (n - k) else 0) =
            finSum (m + 1) (fun k => if i ≤ k then p i * q (k - i) * r (n - k) else 0) +
              (if i ≤ m + 1 then p i * q (m + 1 - i) * r (n - (m + 1)) else 0) := rfl
        have hRHS : finSum ((m - i + 1) + 1) (fun j => p i * (q j * r (n - (i + j)))) =
            finSum (m - i + 1) (fun j => p i * (q j * r (n - (i + j)))) +
              p i * (q (m - i + 1) * r (n - (i + (m - i + 1)))) := rfl
        rw [hLHS, hRHS, ih hilt]
        have hle : i ≤ m + 1 := by omega
        have hadd : i + (m - i + 1) = m + 1 := by omega
        have hsub' : m + 1 - i = m - i + 1 := by omega
        simp only [hle, ite_true, hadd, hsub']
        ring
  have hres := hshift n (Nat.lt_succ_iff.mp hi)
  rw [hres]
  apply finSum_congr
  intro j _
  have : n - (i + j) = n - i - j := by omega
  rw [this]

/-! ## Section 2: Part 1 — Base-Change Local Euler-Factor Factorization -/

private def fpsScale {R : Type} [CommRing R] (c : R) (p : FPS R) : FPS R :=
  fun k => c ^ k * p k

private lemma fpsScale_one {R : Type} [CommRing R] (c : R) :
    fpsScale c (fpsOne : FPS R) = fpsOne := by
  funext k
  cases k with
  | zero => simp [fpsScale, fpsOne]
  | succ k => simp [fpsScale, fpsOne]

private lemma fpsScale_mul {R : Type} [CommRing R] (c : R) (p q : FPS R) :
    fpsScale c (fpsMul p q) = fpsMul (fpsScale c p) (fpsScale c q) := by
  funext n
  unfold fpsScale fpsMul
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i hi
  have hadd : i + (n - i) = n := by omega
  calc
    c ^ n * (p i * q (n - i)) = c ^ (i + (n - i)) * (p i * q (n - i)) := by rw [hadd]
    _ = (c ^ i * c ^ (n - i)) * (p i * q (n - i)) := by rw [pow_add]
    _ = (c ^ i * p i) * (c ^ (n - i) * q (n - i)) := by ring

private lemma fpsScale_eulerPoly_one {R : Type} [CommRing R] (c a : R) :
    fpsScale c (eulerPoly a 1) = eulerPoly (a * c) 1 := by
  funext k
  cases k with
  | zero => simp [fpsScale, eulerPoly]
  | succ k =>
    cases k with
    | zero =>
      simp only [fpsScale, eulerPoly]
      have h10 : (1 : Nat) ≠ 0 := by decide
      simp only [h10, ite_false, ite_true]
      ring
    | succ k =>
      simp [fpsScale, eulerPoly]

private lemma fpsScale_finProd {R : Type} [CommRing R] (c : R) (m : Nat) (F : Nat → FPS R) :
    fpsScale c (fpsFinProd m F) = fpsFinProd m (fun j => fpsScale c (F j)) := by
  induction m with
  | zero => exact fpsScale_one c
  | succ m ih =>
    simp only [fpsFinProd, fpsScale_mul, ih]

private lemma fpsFinProd_succ_shift {R : Type} [CommRing R] (m : Nat) (F : Nat → FPS R) :
    fpsFinProd (m + 1) F = fpsMul (F 0) (fpsFinProd m (fun j => F (j + 1))) := by
  induction m with
  | zero =>
    simp only [fpsFinProd, fpsOne_mul, fpsMul_one]
  | succ m ih =>
    simp only [fpsFinProd] at ih ⊢
    rw [ih, fpsMul_assoc]

private lemma fpsFinProd_cyclic_shift {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (F : Nat → FPS R) (hper : F f = F 0) :
    fpsFinProd f (fun j => F (j + 1)) = fpsFinProd f F := by
  rcases f with _ | m
  · omega
  · rw [fpsFinProd_succ_shift m F]
    simp only [fpsFinProd]
    rw [hper, fpsMul_comm]

private lemma fpsFinProd_euler_zero {R : Type} [CommRing R] (m : Nat) (a : Nat → R) :
    fpsFinProd m (fun j => eulerPoly (a j) 1) 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [fpsFinProd, fpsMul_eulerPoly_one, ih]

private lemma fpsFinProd_euler_gt {R : Type} [CommRing R] (m : Nat) (a : Nat → R) :
    ∀ k, m < k → fpsFinProd m (fun j => eulerPoly (a j) 1) k = 0 := by
  induction m with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [fpsFinProd, fpsMul_eulerPoly_one]
      have h1 : m < k + 1 := by omega
      have h2 : m < k := by omega
      rw [ih (k + 1) h1, ih k h2]
      ring

private lemma fpsFinProd_euler_top {R : Type} [CommRing R] (m : Nat) (a : Nat → R) :
    fpsFinProd m (fun j => eulerPoly (a j) 1) m = finProd m (fun j => -a j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [fpsFinProd, fpsMul_eulerPoly_one, finProd]
    rw [fpsFinProd_euler_gt m a (m + 1) (Nat.lt_succ_self m), ih]
    ring

private lemma primRoot_top_sign {R : Type} [CommRing R] [NoZeroDivisors R]
    {f : Nat} {zeta : R} (hprim : IsPrimitiveRootOfUnity f zeta) :
    (-1 : R) ^ f * zeta ^ (f * (f - 1) / 2) = -1 := by
  rcases hprim with ⟨hf, hzf, hne⟩
  rcases Nat.even_or_odd f with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hqpos : 0 < q := by omega
    have hqlt : q < f := by omega
    have hzq_ne : zeta ^ q ≠ 1 := hne q hqpos hqlt
    have hzq2 : (zeta ^ q) ^ 2 = 1 := by
      rw [← pow_mul]
      have h2q : q * 2 = f := by omega
      rw [h2q, hzf]
    have hprod0 : (zeta ^ q - 1) * (zeta ^ q + 1) = 0 := by
      have : (zeta ^ q - 1) * (zeta ^ q + 1) = (zeta ^ q) ^ 2 - 1 := by ring
      rw [this, hzq2, sub_self]
    have hzq_neg : zeta ^ q = -1 := by
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · exfalso; exact hzq_ne (sub_eq_zero.mp h1)
      · exact eq_neg_of_add_eq_zero_left h2
    have hexp : f * (f - 1) / 2 = q * (f - 1) := by
      have h1 : f * (f - 1) = 2 * (q * (f - 1)) := by
        rw [hq]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    rw [hexp, pow_mul, hzq_neg]
    have hneg1_f : (-1 : R) ^ f = 1 := by
      rw [hq, ← two_mul, pow_mul]
      norm_num
    have hneg1_odd : (-1 : R) ^ (f - 1) = -1 := by
      have hf1 : f - 1 = 2 * (q - 1) + 1 := by omega
      rw [hf1, pow_succ, pow_mul]
      norm_num
    rw [hneg1_f, hneg1_odd, one_mul]
  · have hexp : f * (f - 1) / 2 = f * q := by
      have h1 : f * (f - 1) = 2 * (f * q) := by
        have : f - 1 = 2 * q := by omega
        rw [this]; ring
      rw [h1, Nat.mul_div_cancel_left _ (by decide)]
    rw [hexp, pow_mul, hzf, one_pow, mul_one]
    rw [hq, pow_succ, pow_mul]
    norm_num

private lemma baseChange_euler_factor {R : Type} [CommRing R] [NoZeroDivisors R]
    (f : Nat) (zeta alpha : R) (hprim : IsPrimitiveRootOfUnity f zeta) :
    fpsFinProd f (fun j => eulerPoly (alpha * zeta ^ j) 1) = eulerPoly (alpha ^ f) f := by
  rcases hprim with ⟨hf, hzf, hne⟩
  set P := fpsFinProd f (fun j => eulerPoly (alpha * zeta ^ j) 1)
  have hshift : fpsScale zeta P = P := by
    dsimp only [P]
    rw [fpsScale_finProd]
    have hcongr : (fun j => fpsScale zeta (eulerPoly (alpha * zeta ^ j) 1)) =
        (fun j => eulerPoly (alpha * zeta ^ (j + 1)) 1) := by
      funext j
      rw [fpsScale_eulerPoly_one, mul_assoc, ← pow_succ]
    rw [hcongr]
    exact fpsFinProd_cyclic_shift hf (fun j => eulerPoly (alpha * zeta ^ j) 1) (by
      rw [hzf, pow_zero])
  funext k
  by_cases hk0 : k = 0
  · subst hk0
    simp only [eulerPoly, ite_true]
    exact fpsFinProd_euler_zero f (fun j => alpha * zeta ^ j)
  · by_cases hkf : k = f
    · subst k
      simp only [eulerPoly, hk0, ite_false, ite_true]
      dsimp only [P]
      rw [fpsFinProd_euler_top]
      have hsplit : finProd f (fun j => -(alpha * zeta ^ j)) =
          finProd f (fun _ => (-1 : R)) * (finProd f (fun _ => alpha) * finProd f (fun j => zeta ^ j)) := by
        rw [← finProd_mul, ← finProd_mul]
        apply finProd_congr
        intro j _
        ring
      rw [hsplit, finProd_const, finProd_const, finProd_pow]
      have hsign := primRoot_top_sign ⟨hf, hzf, hne⟩
      calc
        (-1 : R) ^ f * (alpha ^ f * zeta ^ (f * (f - 1) / 2))
            = ((-1 : R) ^ f * zeta ^ (f * (f - 1) / 2)) * alpha ^ f := by ring
        _ = (-1 : R) * alpha ^ f := by rw [hsign]
        _ = -(alpha ^ f) := by ring
    · simp only [eulerPoly, hk0, hkf, ite_false]
      by_cases hklt : k < f
      · have hck : zeta ^ k * P k = P k := congrFun hshift k
        have hzero : (zeta ^ k - 1) * P k = 0 := by
          have : (zeta ^ k - 1) * P k = zeta ^ k * P k - P k := by ring
          rw [this, hck, sub_self]
        rcases mul_eq_zero.mp hzero with hz | hp
        · exfalso
          exact hne k (Nat.pos_of_ne_zero hk0) hklt (sub_eq_zero.mp hz)
        · exact hp
      · exact fpsFinProd_euler_gt f (fun j => alpha * zeta ^ j) k (by omega)

/-! ## Section 3: Part 2 — Cyclic Descent & Gamma-Torsor -/

private lemma ab_mul_one {G : Type} (gG : AbGroupData G) (a : G) :
    gG.mul a gG.one = a := by
  rw [gG.mul_comm, gG.one_mul]

private lemma ab_mul_right_inv {G : Type} (gG : AbGroupData G) (a : G) :
    gG.mul a (gG.inv a) = gG.one := by
  rw [gG.mul_comm, gG.mul_left_inv]

private lemma ab_hom_one {G H : Type} {gG : AbGroupData G} {gH : AbGroupData H}
    (f : AbHom gG gH) : f.toFun gG.one = gH.one := by
  have h1 : f.toFun gG.one = gH.mul (f.toFun gG.one) (f.toFun gG.one) := by
    rw [← f.map_mul, gG.one_mul]
  have h2 := congrArg (gH.mul (gH.inv (f.toFun gG.one))) h1
  rw [gH.mul_left_inv, ← gH.mul_assoc, gH.mul_left_inv, gH.one_mul] at h2
  exact h2.symm

private lemma ab_hom_inv {G H : Type} {gG : AbGroupData G} {gH : AbGroupData H}
    (f : AbHom gG gH) (x : G) : f.toFun (gG.inv x) = gH.inv (f.toFun x) := by
  have h1 : gH.mul (f.toFun (gG.inv x)) (f.toFun x) = gH.one := by
    rw [← f.map_mul, gG.mul_left_inv, ab_hom_one]
  have h2 := congrArg (fun z => gH.mul z (gH.inv (f.toFun x))) h1
  rw [gH.mul_assoc, ab_mul_right_inv, ab_mul_one, gH.one_mul] at h2
  exact h2

private lemma abPow_add {G : Type} (gG : AbGroupData G) (x : G) (a b : Nat) :
    abPow gG x (a + b) = gG.mul (abPow gG x a) (abPow gG x b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, abPow]
    exact (ab_mul_one gG _).symm
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, abPow, abPow, ih, gG.mul_assoc]

private lemma cyclic_descent {A B U : Type} (D : CyclicNormData A B) (gU : AbGroupData U)
    (hdiv : IsDivisibleAt gU D.n) (chi' : AbHom D.gA gU)
    (hinv : ∀ x, chi'.toFun (D.sigma x) = chi'.toFun x) :
    ∃ chi : AbHom D.gB gU, ∀ x, chi.toFun (D.norm.toFun x) = chi'.toFun x := by
  have hker : ∀ x, D.norm.toFun x = D.gB.one → chi'.toFun x = gU.one := by
    intro x hx
    rcases D.hTate x hx with ⟨y, rfl⟩
    rw [chi'.map_mul, ab_hom_inv, hinv y, ab_mul_right_inv]
  have hwell_norm : ∀ x1 x2, D.norm.toFun x1 = D.norm.toFun x2 →
      chi'.toFun x1 = chi'.toFun x2 := by
    intro x1 x2 heq
    have h1 : D.norm.toFun (D.gA.mul x1 (D.gA.inv x2)) = D.gB.one := by
      rw [D.norm.map_mul, ab_hom_inv, heq, ab_mul_right_inv]
    have h2 := hker _ h1
    rw [chi'.map_mul, ab_hom_inv] at h2
    have h3 := congrArg (fun z => gU.mul z (chi'.toFun x2)) h2
    rw [gU.mul_assoc, gU.mul_left_inv, ab_mul_one, gU.one_mul] at h3
    exact h3
  rcases D.hb0_pow with ⟨a0, ha0⟩
  rcases hdiv (chi'.toFun a0) with ⟨eta, heta⟩
  let rOf : B → Nat := fun b => Classical.choose (D.hcoset b)
  let xOf : B → A := fun b => Classical.choose (Classical.choose_spec (D.hcoset b)).2
  let chiFun : B → U := fun b => gU.mul (abPow gU eta (rOf b)) (chi'.toFun (xOf b))
  have hchi_eval : ∀ (b : B) (r : Nat) (hr : r < D.n) (x : A),
      b = D.gB.mul (abPow D.gB D.b0 r) (D.norm.toFun x) →
      chiFun b = gU.mul (abPow gU eta r) (chi'.toFun x) := by
    intro b r hr x hb
    have hspec := Classical.choose_spec (D.hcoset b)
    have hr0 : rOf b < D.n := hspec.1
    have hb0 : b = D.gB.mul (abPow D.gB D.b0 (rOf b)) (D.norm.toFun (xOf b)) :=
      Classical.choose_spec hspec.2
    have heq_b : D.gB.mul (abPow D.gB D.b0 (rOf b)) (D.norm.toFun (xOf b)) =
        D.gB.mul (abPow D.gB D.b0 r) (D.norm.toFun x) := hb0.symm.trans hb
    have hleft_cancel : ∀ a y z : B, D.gB.mul a y = D.gB.mul a z → y = z := by
      intro a y z h
      have h1 := congrArg (D.gB.mul (D.gB.inv a)) h
      have hL : D.gB.mul (D.gB.inv a) (D.gB.mul a y) = y := by
        rw [← D.gB.mul_assoc, D.gB.mul_left_inv, D.gB.one_mul]
      have hR : D.gB.mul (D.gB.inv a) (D.gB.mul a z) = z := by
        rw [← D.gB.mul_assoc, D.gB.mul_left_inv, D.gB.one_mul]
      rw [hL, hR] at h1
      exact h1
    have hr_eq : rOf b = r := by
      by_cases hle : r ≤ rOf b
      · have hdiff : abPow D.gB D.b0 (rOf b - r) =
            D.norm.toFun (D.gA.mul x (D.gA.inv (xOf b))) := by
          have hpow : abPow D.gB D.b0 (rOf b) =
              D.gB.mul (abPow D.gB D.b0 r) (abPow D.gB D.b0 (rOf b - r)) := by
            rw [← abPow_add]
            congr 1
            omega
          rw [hpow, D.gB.mul_assoc] at heq_b
          have hcancel := hleft_cancel _ _ _ heq_b
          have hcancel2 := congrArg (fun z => D.gB.mul z (D.gB.inv (D.norm.toFun (xOf b)))) hcancel
          rw [D.gB.mul_assoc, ab_mul_right_inv, ab_mul_one] at hcancel2
          rw [D.norm.map_mul, ab_hom_inv]
          exact hcancel2
        have hzero := D.hcoset_inj (rOf b - r) (by omega) ⟨D.gA.mul x (D.gA.inv (xOf b)), hdiff⟩
        omega
      · have hdiff : abPow D.gB D.b0 (r - rOf b) =
            D.norm.toFun (D.gA.mul (xOf b) (D.gA.inv x)) := by
          have hpow : abPow D.gB D.b0 r =
              D.gB.mul (abPow D.gB D.b0 (rOf b)) (abPow D.gB D.b0 (r - rOf b)) := by
            rw [← abPow_add]
            congr 1
            omega
          rw [hpow, D.gB.mul_assoc] at heq_b
          have hcancel := hleft_cancel _ _ _ heq_b
          have hcancel2 := congrArg (fun z => D.gB.mul z (D.gB.inv (D.norm.toFun x))) hcancel.symm
          rw [D.gB.mul_assoc, ab_mul_right_inv, ab_mul_one] at hcancel2
          rw [D.norm.map_mul, ab_hom_inv]
          exact hcancel2
        have hzero := D.hcoset_inj (r - rOf b) (by omega) ⟨D.gA.mul (xOf b) (D.gA.inv x), hdiff⟩
        omega
    rw [hr_eq] at heq_b
    have hnorm_eq : D.norm.toFun (xOf b) = D.norm.toFun x :=
      hleft_cancel _ _ _ heq_b
    dsimp only [chiFun]
    rw [hr_eq, hwell_norm _ _ hnorm_eq]
  refine ⟨⟨chiFun, ?_⟩, ?_⟩
  · intro b1 b2
    rcases D.hcoset b1 with ⟨r1, hr1, x1, hb1⟩
    rcases D.hcoset b2 with ⟨r2, hr2, x2, hb2⟩
    rw [hchi_eval b1 r1 hr1 x1 hb1, hchi_eval b2 r2 hr2 x2 hb2]
    have hprod_b : D.gB.mul b1 b2 =
        D.gB.mul (abPow D.gB D.b0 (r1 + r2)) (D.norm.toFun (D.gA.mul x1 x2)) := by
      rw [hb1, hb2, abPow_add, D.norm.map_mul]
      rw [D.gB.mul_assoc, ← D.gB.mul_assoc (D.norm.toFun x1),
        D.gB.mul_comm (D.norm.toFun x1) (abPow D.gB D.b0 r2),
        D.gB.mul_assoc (abPow D.gB D.b0 r2), ← D.gB.mul_assoc]
    by_cases hsum : r1 + r2 < D.n
    · rw [hchi_eval _ (r1 + r2) hsum (D.gA.mul x1 x2) hprod_b, abPow_add, chi'.map_mul]
      rw [gU.mul_assoc, ← gU.mul_assoc (abPow gU eta r2),
        gU.mul_comm (abPow gU eta r2) (chi'.toFun x1),
        gU.mul_assoc (chi'.toFun x1), ← gU.mul_assoc]
    · have hlt : r1 + r2 - D.n < D.n := by omega
      have hprod_b' : D.gB.mul b1 b2 =
          D.gB.mul (abPow D.gB D.b0 (r1 + r2 - D.n))
            (D.norm.toFun (D.gA.mul a0 (D.gA.mul x1 x2))) := by
        rw [hprod_b]
        rw [D.norm.map_mul a0 (D.gA.mul x1 x2), ha0, ← D.gB.mul_assoc, ← abPow_add]
        congr 2
        omega
      rw [hchi_eval _ (r1 + r2 - D.n) hlt (D.gA.mul a0 (D.gA.mul x1 x2)) hprod_b',
        chi'.map_mul, ← heta, ← gU.mul_assoc, ← abPow_add]
      have hre : r1 + r2 - D.n + D.n = r1 + r2 := by omega
      rw [hre, abPow_add, chi'.map_mul]
      rw [gU.mul_assoc, ← gU.mul_assoc (abPow gU eta r2),
        gU.mul_comm (abPow gU eta r2) (chi'.toFun x1),
        gU.mul_assoc (chi'.toFun x1), ← gU.mul_assoc]
  · intro x
    have h0 : D.norm.toFun x = D.gB.mul (abPow D.gB D.b0 0) (D.norm.toFun x) := by
      simp only [abPow]
      exact (D.gB.one_mul _).symm
    dsimp only
    rw [hchi_eval (D.norm.toFun x) 0 D.hn x h0]
    simp only [abPow, gU.one_mul]

private lemma baseChange_torsor_iff {A B U : Type} (D : CyclicNormData A B) (gU : AbGroupData U)
    (chi1 chi2 : AbHom D.gB gU) :
    (∀ x, chi1.toFun (D.norm.toFun x) = chi2.toFun (D.norm.toFun x)) ↔
    (∀ x, gU.mul (chi1.toFun (D.norm.toFun x)) (gU.inv (chi2.toFun (D.norm.toFun x))) = gU.one) := by
  constructor
  · intro h x
    rw [h x, ab_mul_right_inv]
  · intro h x
    have h1 := congrArg (fun z => gU.mul z (chi2.toFun (D.norm.toFun x))) (h x)
    rw [gU.mul_assoc, gU.mul_left_inv, ab_mul_one, gU.one_mul] at h1
    exact h1

/-! ## Section 4: Part 3 — Monomial Cycle Matrices & Cubic S_3 Induction -/

private def shiftedProd {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) (j k : Nat) : R :=
  finProd k (fun t => w ⟨(j + t) % f, Nat.mod_lt _ hf⟩)

private lemma cycleMat_pow {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) :
    ∀ (k : Nat) (i j : Fin f),
      matPow (cycleMat w) k i j =
        if i.val = (j.val + k) % f then shiftedProd hf w j.val k else 0 := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [matPow, matOne, Nat.add_zero, Nat.mod_eq_of_lt j.isLt, shiftedProd, finProd]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  | succ k ih =>
    intro i j
    simp only [matPow, matMul]
    set next := (j.val + 1) % f
    have hnext : next < f := Nat.mod_lt _ hf
    rw [finSum_single f next hnext]
    · simp only [hnext, dite_true, ih, cycleMat]
      have hnext_eq : next = (j.val + 1) % f := rfl
      simp only [hnext_eq, ite_true]
      have hmod : ((j.val + 1) % f + k) % f = (j.val + (k + 1)) % f := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [hmod]
      by_cases hi : i.val = (j.val + (k + 1)) % f
      · simp only [hi, ite_true]
        unfold shiftedProd
        have hadd1 : k + 1 = 1 + k := by omega
        rw [hadd1, finProd_add 1 k, mul_comm]
        have h1 : finProd 1 (fun t => w ⟨(j.val + t) % f, Nat.mod_lt _ hf⟩) = w j := by
          simp only [finProd, one_mul, Nat.add_zero]
          congr 1
          apply Fin.ext
          exact Nat.mod_eq_of_lt j.isLt
        rw [h1]
        congr 1
        apply finProd_congr
        intro t _
        congr 1
        apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        congr 1
        omega
      · simp [hi]
    · intro l hl hne
      dsimp only [next] at hne
      simp only [hl, dite_true, cycleMat, hne, ite_false, mul_zero]

private lemma shiftedProd_full {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) (j : Nat) (hj : j < f) :
    shiftedProd hf w j f = cycleProd w := by
  unfold shiftedProd cycleProd
  have hL : finProd f (fun i => w ⟨(j + i) % f, Nat.mod_lt _ hf⟩) =
      finProd ((f - j) + j) (fun i => w ⟨(j + i) % f, Nat.mod_lt _ hf⟩) := by
    congr 1; omega
  have hR : finProd f (fun t => if h : t < f then w ⟨t, h⟩ else 1) =
      finProd (j + (f - j)) (fun t => if h : t < f then w ⟨t, h⟩ else 1) := by
    congr 1; omega
  rw [hL, hR, finProd_add, finProd_add, mul_comm]
  congr 1
  · apply finProd_congr
    intro t ht
    have hlt : t < f := by omega
    simp only [hlt, dite_true]
    congr 1
    apply Fin.ext
    dsimp only
    have hsum : j + (f - j + t) = f + t := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · apply finProd_congr
    intro t ht
    have hlt : j + t < f := by omega
    simp only [hlt, dite_true]
    congr 1
    apply Fin.ext
    dsimp only
    exact Nat.mod_eq_of_lt hlt

private lemma shiftedProd_mul {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) (j : Nat) (hj : j < f) (q : Nat) :
    shiftedProd hf w j (f * q) = (cycleProd w) ^ q := by
  induction q with
  | zero =>
    simp [shiftedProd, finProd]
  | succ q ih =>
    unfold shiftedProd at ih ⊢
    have hmul : f * (q + 1) = f * q + f := by ring
    rw [hmul, finProd_add, ih, pow_succ]
    congr 1
    have hcongr : finProd f (fun i => w ⟨(j + (f * q + i)) % f, Nat.mod_lt _ hf⟩) =
        shiftedProd hf w j f := by
      unfold shiftedProd
      apply finProd_congr
      intro i _
      congr 1
      apply Fin.ext
      dsimp only
      have h1 : j + (f * q + i) = f * q + (j + i) := by omega
      rw [h1, Nat.mul_add_mod]
    rw [hcongr, shiftedProd_full hf w j hj]

private lemma cycleMat_pow_f {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) (i j : Fin f) :
    matPow (cycleMat w) f i j = if i = j then cycleProd w else 0 := by
  rw [cycleMat_pow hf w f i j, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    exact shiftedProd_full hf w i.val i.isLt
  · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

private lemma cycleMat_trace_pow {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) (k : Nat) :
    matTrace (matPow (cycleMat w) k) =
      if f ∣ k then (f : R) * (cycleProd w) ^ (k / f) else 0 := by
  unfold matTrace
  by_cases hdvd : f ∣ k
  · simp only [hdvd, ite_true]
    have hcongr : finSum f (fun i => if h : i < f then matPow (cycleMat w) k ⟨i, h⟩ ⟨i, h⟩ else 0) =
        finSum f (fun _ => (cycleProd w) ^ (k / f)) := by
      apply finSum_congr
      intro i hi
      simp only [hi, dite_true, cycleMat_pow hf w k]
      rcases hdvd with ⟨q, hq⟩
      have hmod : (i + k) % f = i := by
        rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have hdiv : k / f = q := by
        rw [hq, Nat.mul_div_cancel_left q hf]
      simp only [hmod, ite_true, hdiv]
      rw [hq]
      exact shiftedProd_mul hf w i hi q
    rw [hcongr, finSum_const]
  · simp only [hdvd, ite_false]
    have hcongr : finSum f (fun i => if h : i < f then matPow (cycleMat w) k ⟨i, h⟩ ⟨i, h⟩ else 0) =
        finSum f (fun _ => (0 : R)) := by
      apply finSum_congr
      intro i hi
      simp only [hi, dite_true, cycleMat_pow hf w k]
      have hne : i ≠ (i + k) % f := by
        intro heq
        have hmod0 : k % f = 0 := by
          have h1 : (i + k % f) % f = i % f := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← heq, Nat.mod_eq_of_lt hi]
          have hlt : k % f < f := Nat.mod_lt k hf
          have : i + k % f = i ∨ i + k % f = i + f := by
            by_cases hlt2 : i + k % f < f
            · left
              rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hi] at h1
              exact h1
            · right
              have hsub : i + k % f - f < f := by omega
              have h2 : (i + k % f) % f = i + k % f - f := by
                have : i + k % f = (i + k % f - f) + f := by omega
                conv_lhs => rw [this]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
              rw [h2, Nat.mod_eq_of_lt hi] at h1
              omega
          omega
        exact hdvd (Nat.dvd_of_mod_eq_zero hmod0)
      simp [hne]
    rw [hcongr, finSum_zero]

private lemma fpsMul_eulerPoly_general {R : Type} [CommRing R] (a : R) {f : Nat} (hf : 0 < f)
    (S : FPS R) (n : Nat) :
    fpsMul (eulerPoly a f) S n =
      if f ≤ n then S n - a * S (n - f) else S n := by
  unfold fpsMul
  by_cases hle : f ≤ n
  · simp only [hle, ite_true]
    have hsplit : finSum (n + 1) (fun i => eulerPoly a f i * S (n - i)) =
        eulerPoly a f 0 * S (n - 0) + eulerPoly a f f * S (n - f) := by
      have h0lt : 0 < n + 1 := Nat.zero_lt_succ n
      have hflt : f < n + 1 := by omega
      have hF : ∀ i, i < n + 1 →
          eulerPoly a f i * S (n - i) =
            (if i = 0 then eulerPoly a f 0 * S (n - 0) else 0) +
            (if i = f then eulerPoly a f f * S (n - f) else 0) := by
        intro i _
        by_cases hi0 : i = 0
        · subst hi0
          have h0f : (0 : Nat) ≠ f := Nat.ne_of_lt hf
          simp [h0f]
        · by_cases hif : i = f
          · subst hif
            simp [hi0]
          · simp [eulerPoly, hi0, hif]
      rw [finSum_congr hF, finSum_add]
      rw [finSum_single (n + 1) 0 h0lt _ (fun i _ hne => by simp [hne]),
          finSum_single (n + 1) f hflt _ (fun i _ hne => by simp [hne])]
      simp
    rw [hsplit]
    have hf0 : f ≠ 0 := Nat.ne_of_gt hf
    simp only [eulerPoly, ite_true, hf0, ite_false, Nat.sub_zero]
    ring
  · simp only [hle, ite_false]
    rw [finSum_single (n + 1) 0 (Nat.zero_lt_succ n)]
    · simp [eulerPoly]
    · intro i hi hi0
      have hif : i ≠ f := by omega
      simp [eulerPoly, hi0, hif]

private lemma cycleMat_artin_log_deriv {R : Type} [CommRing R] {f : Nat} (hf : 0 < f)
    (w : Fin f → R) :
    fpsMul (eulerPoly (cycleProd w) f) (traceSeries (cycleMat w)) =
      negTDeriv (eulerPoly (cycleProd w) f) := by
  funext n
  rw [fpsMul_eulerPoly_general (cycleProd w) hf]
  unfold negTDeriv
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ f ≤ 0 := by omega
    simp [hnot, traceSeries, eulerPoly]
  · by_cases hnf : n = f
    · subst n
      have hf0 : f ≠ 0 := Nat.ne_of_gt hf
      simp only [Nat.le_refl, ite_true, Nat.sub_self, traceSeries, hf0, ite_false,
        cycleMat_trace_pow hf w f, dvd_refl, Nat.div_self hf, pow_one, mul_zero, sub_zero,
        eulerPoly]
      ring
    · by_cases hle : f ≤ n
      · have hsub0 : n - f ≠ 0 := by omega
        simp only [hle, ite_true, traceSeries, hn0, hsub0, ite_false,
          cycleMat_trace_pow hf w n, cycleMat_trace_pow hf w (n - f), eulerPoly, hnf]
        by_cases hdvd : f ∣ n
        · have hdvd' : f ∣ (n - f) := by
            rcases hdvd with ⟨q, hq⟩
            refine ⟨q - 1, ?_⟩
            cases q with
            | zero => omega
            | succ q' => simp [Nat.mul_succ] at hq ⊢; omega
          simp only [hdvd, hdvd', ite_true]
          have hdiv : n / f = (n - f) / f + 1 := by
            rcases hdvd with ⟨q, hq⟩
            have hqpos : 1 ≤ q := by
              rcases q with _ | q'
              · omega
              · omega
            have hsub : n - f = f * (q - 1) := by
              rw [hq]
              cases q with
              | zero => omega
              | succ q' => simp [Nat.mul_succ]
            rw [hsub, hq, Nat.mul_div_cancel_left q hf, Nat.mul_div_cancel_left (q - 1) hf]
            omega
          rw [hdiv, pow_succ]
          ring
        · have hndvd' : ¬ f ∣ (n - f) := by
            intro ⟨q, hq⟩
            exact hdvd ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
          simp [hdvd, hndvd']
      · have hndvd : ¬ f ∣ n := by
          intro h
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h
          omega
        simp [hle, traceSeries, hn0, cycleMat_trace_pow hf w n, hndvd, eulerPoly, hnf]

/-! ## Section 5: Cubic Non-Galois S_3 Induction (3 = 1 + 2) -/

private lemma matMul_one_left {R : Type} [CommRing R] {m : Nat} (M : Fin m → Fin m → R) :
    matMul matOne M = M := by
  funext i j
  unfold matMul
  rw [finSum_single m i.val i.isLt]
  · simp [matOne]
  · intro k hk hne
    have hne' : i ≠ ⟨k, hk⟩ := fun h => hne (congrArg Fin.val h).symm
    simp [hk, matOne, hne']

private lemma matPow_one {R : Type} [CommRing R] {m : Nat} (k : Nat) :
    matPow (matOne : Fin m → Fin m → R) k = matOne := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [matPow, ih, matMul_one_left]

private lemma matPow_add {R : Type} [CommRing R] {m : Nat} (M : Fin m → Fin m → R) (a b : Nat) :
    matPow M (a + b) = matMul (matPow M a) (matPow M b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, matPow]
    funext i j
    unfold matMul
    rw [finSum_single m j.val j.isLt]
    · simp [matOne]
    · intro k hk hne
      have hne' : (⟨k, hk⟩ : Fin m) ≠ j := fun h => hne (congrArg Fin.val h)
      simp [hk, matOne, hne']
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, matPow, matPow, ih]
    funext i j
    unfold matMul
    have hswap : ∀ (x y : Nat) (F : Nat → Nat → R),
        finSum x (fun k => finSum y (fun l => F k l)) =
        finSum y (fun l => finSum x (fun k => F k l)) := by
      intro x y F
      induction x with
      | zero =>
        simp only [finSum]
        exact (finSum_zero y).symm
      | succ x ihx =>
        simp only [finSum, ihx, finSum_add]
    have hL : finSum m (fun k => if hk : k < m then
          finSum m (fun l => if hl : l < m then matPow M a i ⟨l, hl⟩ * matPow M b ⟨l, hl⟩ ⟨k, hk⟩ else 0) *
            M ⟨k, hk⟩ j else 0) =
        finSum m (fun k => finSum m (fun l =>
          if hk : k < m then
            if hl : l < m then matPow M a i ⟨l, hl⟩ * matPow M b ⟨l, hl⟩ ⟨k, hk⟩ * M ⟨k, hk⟩ j else 0
          else 0)) := by
      apply finSum_congr
      intro k hk
      simp only [hk, dite_true, ← finSum_mul_right]
      apply finSum_congr
      intro l hl
      simp [hl]
    rw [hL, hswap]
    apply finSum_congr
    intro l hl
    simp only [hl, dite_true, ← finSum_mul_left]
    apply finSum_congr
    intro k hk
    simp only [hk, dite_true]
    ring

private lemma matPow_mod_period {R : Type} [CommRing R] {m : Nat} (M : Fin m → Fin m → R)
    {p : Nat} (hper : matPow M p = matOne) :
    ∀ k : Nat, matPow M k = matPow M (k % p) := by
  intro k
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  have hmul : ∀ q, matPow M (p * q) = matOne := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      have : p * (q + 1) = p * q + p := by ring
      rw [this, matPow_add, ih, hper, matMul_one_left]
  conv_lhs => rw [hdiv]
  rw [matPow_add, hmul, matMul_one_left]

private lemma s3_ind_trans_sq : matPow (s3IndMat S3Class.trans) 2 = matOne := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    simp [matPow, matMul, matOne, finSum, s3IndMat]

private lemma s3_std_trans_sq : matPow (s3StdMat S3Class.trans) 2 = matOne := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    simp [matPow, matMul, matOne, finSum, s3StdMat]

private lemma s3_ind_cycle3_cube : matPow (s3IndMat S3Class.cycle3) 3 = matOne := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    simp [matPow, matMul, matOne, finSum, s3IndMat]

private lemma s3_std_cycle3_cube : matPow (s3StdMat S3Class.cycle3) 3 = matOne := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
    simp [matPow, matMul, matOne, finSum, s3StdMat]

private lemma s3_trace_decomp (g : S3Class) (k : Nat) :
    matTrace (matPow (s3IndMat g) k) = 1 + matTrace (matPow (s3StdMat g) k) := by
  cases g with
  | id =>
    simp only [s3IndMat, s3StdMat, matPow_one]
    decide
  | trans =>
    rw [matPow_mod_period (s3IndMat S3Class.trans) s3_ind_trans_sq k,
        matPow_mod_period (s3StdMat S3Class.trans) s3_std_trans_sq k]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h | h <;> rw [h] <;> decide
  | cycle3 =>
    rw [matPow_mod_period (s3IndMat S3Class.cycle3) s3_ind_cycle3_cube k,
        matPow_mod_period (s3StdMat S3Class.cycle3) s3_std_cycle3_cube k]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h | h | h <;> rw [h] <;> decide

private lemma s3_euler_decomp (g : S3Class) :
    s3IndEuler g = fpsMul (eulerPoly (1 : Int) 1) (s3StdEuler g) := by
  cases g with
  | id =>
    unfold s3IndEuler s3StdEuler
    simp only [fpsPow]
    rw [fpsMul_comm]
  | trans =>
    rfl
  | cycle3 =>
    funext n
    unfold s3IndEuler s3StdEuler
    dsimp only
    rw [fpsMul_comm, fpsMul_eulerPoly_one]
    rcases n with _ | _ | _ | _ | n'
    · decide
    · decide
    · decide
    · decide
    · have h1 : ¬ (n' + 4 ≤ 2) := by omega
      have h2 : ¬ (n' + 3 ≤ 2) := by omega
      have h4 : n' + 4 ≠ 3 := by omega
      simp [eulerPoly, h1, h2, h4]

end OMA.S_mo_104397

theorem OMA.solution : type_of% @OMA.S_mo_104397.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Base-Change local Euler-factor factorization
    intro R _ _ f g zeta alpha hprim
    rw [OMA.S_mo_104397.baseChange_euler_factor f zeta alpha hprim]
  · -- Part 2: Converse of Base-Change (Cyclic Descent & Gamma-Torsor)
    intro A B U D gU hdiv
    exact ⟨OMA.S_mo_104397.cyclic_descent D gU hdiv,
      OMA.S_mo_104397.baseChange_torsor_iff D gU⟩
  · -- Part 3: Automorphic Induction (monomial cycle Euler factors & cubic S_3)
    refine ⟨?_, ?_⟩
    · intro R _ f hf w
      refine ⟨OMA.S_mo_104397.cycleMat_pow_f hf w, ?_, OMA.S_mo_104397.cycleMat_artin_log_deriv hf w⟩
      intro k _
      exact OMA.S_mo_104397.cycleMat_trace_pow hf w k
    · intro g
      exact ⟨OMA.S_mo_104397.s3_trace_decomp g, OMA.S_mo_104397.s3_euler_decomp g⟩
