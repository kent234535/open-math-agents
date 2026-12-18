import OMAStatements.S_mo_146936
import Mathlib.Init

/-!
# Proof for MathOverflow 146936: Is the derived Fukaya category a derived category in the classical sense?

We prove all five parts of the main theorem constructively (zero `Classical.choice`,
pure `Mathlib.Init`, concrete matrix models throughout):
1. `D_Tw^2 = 0` on `Tw({K})` directly from the Maurer-Cartan equations `delta^2 = 0`.
2. Explicit Bondal-Kapranov conversion `BoundedCpx -> TwistedCpx` (reverse-degree block
   indexing so `d^n` is strictly upper-triangular) with bijection on closed degree-0 maps
   preserving and reflecting homotopy.
3. `Perf(A) != D^b(mod-A)` over the dual numbers `A = K[eps]/(eps^2)`.
4. `Z/2`-periodicity obstruction proving `PeriodicCpx` cannot embed into `BoundedCpx`
   preserving even shifts and non-nullhomotopic morphisms.
5. Constructive `BaseField (Fin 2)` witness.
-/

open OMA.S_mo_146936

/-! ## Section 1: Basic Field Arithmetic and `matSum` Linearity -/

private theorem f_add_zero {K : Type} (F : BaseField K) (a : K) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg {K : Type} (F : BaseField K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_neg_zero {K : Type} (F : BaseField K) :
    F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [f_add_zero] at h
  exact h

private theorem f_neg_neg {K : Type} (F : BaseField K) (a : K) :
    F.neg (F.neg a) = a := by
  have h : F.add (F.neg (F.neg a)) (F.add (F.neg a) a) = F.neg (F.neg a) := by
    rw [F.add_left_neg, f_add_zero]
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h
  exact h.symm

private theorem f_neg_add {K : Type} (F : BaseField K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have hsum : F.add (F.add (F.neg a) (F.neg b)) (F.add a b) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc (F.neg b) a b, F.add_comm (F.neg b) a,
        F.add_assoc a (F.neg b) b, F.add_left_neg, f_add_zero, F.add_left_neg]
  have h := congrArg (fun z => F.add z (F.neg (F.add a b))) hsum
  rw [F.zero_add, F.add_assoc, f_add_right_neg, f_add_zero] at h
  exact h.symm

private theorem f_mul_zero {K : Type} (F : BaseField K) (a : K) :
    F.mul a F.zero = F.zero := by
  have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h1
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2.symm

private theorem f_zero_mul {K : Type} (F : BaseField K) (a : K) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_right_distrib {K : Type} (F : BaseField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_neg_mul {K : Type} (F : BaseField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have hsum : F.add (F.mul (F.neg a) b) (F.mul a b) = F.zero := by
    rw [← f_right_distrib, F.add_left_neg, f_zero_mul]
  have h := congrArg (fun z => F.add z (F.neg (F.mul a b))) hsum
  rw [F.zero_add, F.add_assoc, f_add_right_neg, f_add_zero] at h
  exact h

private theorem f_mul_neg {K : Type} (F : BaseField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_neg_mul, F.mul_comm]

private theorem f_sub_eq_zero_iff {K : Type} (F : BaseField K) (a b : K) :
    fSub F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    unfold fSub at h
    have h1 := congrArg (fun z => F.add z b) h
    rw [F.zero_add, F.add_assoc, F.add_left_neg, f_add_zero] at h1
    exact h1
  · intro h
    subst h
    exact f_add_right_neg F a

private theorem signTwist_zero {K : Type} (F : BaseField K) (a : K) :
    signTwist F 0 a = a := by
  unfold signTwist
  simp

private theorem signTwist_neg_one {K : Type} (F : BaseField K) (a : K) :
    signTwist F (-1) a = F.neg a := by
  unfold signTwist
  simp

private theorem signTwist_succ {K : Type} (F : BaseField K) (r : Int) (a : K) :
    signTwist F (r + 1) a = F.neg (signTwist F r a) := by
  unfold signTwist
  by_cases h : r % 2 = 0
  · have h1 : (r + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (r + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, f_neg_neg]

private theorem signTwist_neg {K : Type} (F : BaseField K) (r : Int) (a : K) :
    signTwist F r (F.neg a) = F.neg (signTwist F r a) := by
  unfold signTwist
  split
  · rfl
  · rfl

private theorem matSum_congr {K : Type} (F : BaseField K) (n : Nat) (f g : Nat → K)
    (h : ∀ k : Nat, k < n → f k = g k) : matSum F n f = matSum F n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold matSum
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem matSum_zero {K : Type} (F : BaseField K) (n : Nat) (f : Nat → K)
    (h : ∀ k : Nat, k < n → f k = F.zero) : matSum F n f = F.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold matSum
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m), F.zero_add]

private theorem matSum_add {K : Type} (F : BaseField K) (n : Nat) (f g : Nat → K) :
    matSum F n (fun k => F.add (f k) (g k)) = F.add (matSum F n f) (matSum F n g) := by
  induction n with
  | zero =>
    unfold matSum
    rw [F.zero_add]
  | succ m ih =>
    unfold matSum
    rw [ih, F.add_assoc, ← F.add_assoc (matSum F m g) (f m) (g m),
        F.add_comm (matSum F m g) (f m), F.add_assoc (f m) (matSum F m g) (g m),
        ← F.add_assoc]

private theorem matSum_neg {K : Type} (F : BaseField K) (n : Nat) (f : Nat → K) :
    matSum F n (fun k => F.neg (f k)) = F.neg (matSum F n f) := by
  induction n with
  | zero =>
    unfold matSum
    exact (f_neg_zero F).symm
  | succ m ih =>
    unfold matSum
    rw [ih, f_neg_add]

private theorem matSum_mul_left {K : Type} (F : BaseField K) (n : Nat) (a : K) (f : Nat → K) :
    matSum F n (fun k => F.mul a (f k)) = F.mul a (matSum F n f) := by
  induction n with
  | zero =>
    unfold matSum
    exact (f_mul_zero F a).symm
  | succ m ih =>
    unfold matSum
    rw [ih, F.left_distrib]

private theorem matSum_mul_right {K : Type} (F : BaseField K) (n : Nat) (f : Nat → K) (a : K) :
    matSum F n (fun k => F.mul (f k) a) = F.mul (matSum F n f) a := by
  induction n with
  | zero =>
    unfold matSum
    exact (f_zero_mul F a).symm
  | succ m ih =>
    unfold matSum
    rw [ih, f_right_distrib]

private theorem matSum_swap {K : Type} (F : BaseField K) (m n : Nat) (g : Nat → Nat → K) :
    matSum F m (fun i => matSum F n (fun j => g i j)) =
    matSum F n (fun j => matSum F m (fun i => g i j)) := by
  induction m with
  | zero =>
    change F.zero = matSum F n (fun _ => F.zero)
    exact (matSum_zero F n (fun _ => F.zero) (fun _ _ => rfl)).symm
  | succ k ih =>
    change F.add (matSum F k (fun i => matSum F n (fun j => g i j))) (matSum F n (fun j => g k j)) =
      matSum F n (fun j => F.add (matSum F k (fun i => g i j)) (g k j))
    rw [ih, ← matSum_add]

private theorem matSum_split {K : Type} (F : BaseField K) (a b : Nat) (f : Nat → K) :
    matSum F (a + b) f = F.add (matSum F a f) (matSum F b (fun k => f (a + k))) := by
  induction b with
  | zero =>
    change matSum F a f = F.add (matSum F a f) F.zero
    rw [f_add_zero]
  | succ m ih =>
    have h : a + (m + 1) = (a + m) + 1 := by omega
    rw [h]
    change F.add (matSum F (a + m) f) (f (a + m)) =
      F.add (matSum F a f) (F.add (matSum F m (fun k => f (a + k))) (f (a + m)))
    rw [ih, F.add_assoc]

private theorem matSum_single {K : Type} (F : BaseField K) (n p : Nat) (hp : p < n)
    (f : Nat → K) (hzero : ∀ k : Nat, k < n → k ≠ p → f k = F.zero) :
    matSum F n f = f p := by
  induction n with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ m ih =>
    unfold matSum
    by_cases hpm : p = m
    · subst hpm
      rw [matSum_zero F p f (fun k hk => hzero k (Nat.lt_succ_of_lt hk) (by omega)), F.zero_add]
    · have hplt : p < m := by omega
      rw [ih hplt (fun k hk hne => hzero k (Nat.lt_succ_of_lt hk) hne),
          hzero m (Nat.lt_succ_self m) (by omega), f_add_zero]

/-! ## Section 2: Part 1 — Maurer-Cartan `D_Tw^2 = 0` on `Tw({K})` -/

private theorem part1_twDiff_sq_zero (K : Type) (F : BaseField K)
    (T1 T2 : TwistedCpx F) (r : Int) (f : Nat → Nat → K)
    (i j : Nat) (hi : i < T2.size) (hj : j < T1.size) :
    twDiffMat F T1 T2 (r + 1) (twDiffMat F T1 T2 r f) i j = F.zero := by
  unfold twDiffMat fSub
  have h1 : matSum F T2.size (fun k => F.mul (T2.delta i k)
      (F.add (matSum F T2.size (fun l => F.mul (T2.delta k l) (f l j)))
             (F.neg (signTwist F r (matSum F T1.size (fun l => F.mul (f k l) (T1.delta l j))))))) =
      F.add
        (matSum F T2.size (fun k => F.mul (T2.delta i k) (matSum F T2.size (fun l => F.mul (T2.delta k l) (f l j)))))
        (F.neg (signTwist F r (matSum F T2.size (fun k => matSum F T1.size (fun l => F.mul (T2.delta i k) (F.mul (f k l) (T1.delta l j))))))) := by
    rw [matSum_congr F T2.size _ (fun k =>
          F.add (F.mul (T2.delta i k) (matSum F T2.size (fun l => F.mul (T2.delta k l) (f l j))))
                (F.neg (F.mul (T2.delta i k) (signTwist F r (matSum F T1.size (fun l => F.mul (f k l) (T1.delta l j)))))))
        (fun k _ => by rw [F.left_distrib, f_mul_neg])]
    rw [matSum_add, matSum_neg]
    congr 2
    unfold signTwist
    split
    · rw [matSum_congr F T2.size _ (fun k => matSum F T1.size (fun l => F.mul (T2.delta i k) (F.mul (f k l) (T1.delta l j))))
            (fun k _ => (matSum_mul_left F T1.size (T2.delta i k) _).symm)]
    · rw [matSum_congr F T2.size _ (fun k => F.neg (matSum F T1.size (fun l => F.mul (T2.delta i k) (F.mul (f k l) (T1.delta l j)))))
            (fun k _ => by rw [f_mul_neg, ← matSum_mul_left])]
      rw [matSum_neg]
  have hA : matSum F T2.size (fun k => F.mul (T2.delta i k) (matSum F T2.size (fun l => F.mul (T2.delta k l) (f l j)))) = F.zero := by
    rw [matSum_congr F T2.size _ (fun k => matSum F T2.size (fun l => F.mul (F.mul (T2.delta i k) (T2.delta k l)) (f l j)))
        (fun k _ => by
          rw [← matSum_mul_left]
          exact matSum_congr F T2.size _ _ (fun l _ => (F.mul_assoc _ _ _).symm))]
    rw [matSum_swap]
    exact matSum_zero F T2.size _ (fun l hl => by
      rw [matSum_mul_right, T2.mc_eq i l hi hl, f_zero_mul])
  have h2 : F.neg (signTwist F (r + 1)
      (matSum F T1.size (fun l => F.mul
        (F.add (matSum F T2.size (fun k => F.mul (T2.delta i k) (f k l)))
               (F.neg (signTwist F r (matSum F T1.size (fun k => F.mul (f i k) (T1.delta k l))))))
        (T1.delta l j)))) =
      F.add
        (signTwist F r (matSum F T2.size (fun k => matSum F T1.size (fun l => F.mul (T2.delta i k) (F.mul (f k l) (T1.delta l j))))))
        (F.neg (signTwist F r (signTwist F r
          (matSum F T1.size (fun l => F.mul (matSum F T1.size (fun k => F.mul (f i k) (T1.delta k l))) (T1.delta l j)))))) := by
    rw [signTwist_succ, f_neg_neg]
    rw [matSum_congr F T1.size _ (fun l =>
          F.add (F.mul (matSum F T2.size (fun k => F.mul (T2.delta i k) (f k l))) (T1.delta l j))
                (F.neg (F.mul (signTwist F r (matSum F T1.size (fun k => F.mul (f i k) (T1.delta k l)))) (T1.delta l j))))
        (fun l _ => by rw [f_right_distrib, f_neg_mul])]
    rw [matSum_add, matSum_neg]
    have hsign_add : ∀ x y : K, signTwist F r (F.add x y) = F.add (signTwist F r x) (signTwist F r y) := by
      intro x y
      unfold signTwist
      split
      · rfl
      · exact f_neg_add F x y
    rw [hsign_add, signTwist_neg]
    congr 1
    · congr 1
      rw [matSum_congr F T1.size _ (fun l => matSum F T2.size (fun k => F.mul (T2.delta i k) (F.mul (f k l) (T1.delta l j))))
          (fun l _ => by
            rw [← matSum_mul_right]
            exact matSum_congr F T2.size _ _ (fun k _ => F.mul_assoc _ _ _))]
      exact matSum_swap F T1.size T2.size _
    · congr 2
      unfold signTwist
      split
      · rfl
      · rw [matSum_congr F T1.size _ (fun l => F.neg (F.mul (matSum F T1.size (fun k => F.mul (f i k) (T1.delta k l))) (T1.delta l j)))
            (fun l _ => f_neg_mul F _ _), matSum_neg]
  have hD : matSum F T1.size (fun l => F.mul (matSum F T1.size (fun k => F.mul (f i k) (T1.delta k l))) (T1.delta l j)) = F.zero := by
    rw [matSum_congr F T1.size _ (fun l => matSum F T1.size (fun k => F.mul (f i k) (F.mul (T1.delta k l) (T1.delta l j))))
        (fun l _ => by
          rw [← matSum_mul_right]
          exact matSum_congr F T1.size _ _ (fun k _ => F.mul_assoc _ _ _))]
    rw [matSum_swap]
    exact matSum_zero F T1.size _ (fun k hk => by
      rw [matSum_mul_left, T1.mc_eq k j hk hj, f_mul_zero])
  have hsign0 : ∀ s : Int, signTwist F s F.zero = F.zero := by
    intro s
    unfold signTwist
    split
    · rfl
    · exact f_neg_zero F
  rw [h1, hA, F.zero_add, h2, hD, hsign0, hsign0, f_neg_zero, f_add_zero, F.add_left_neg]

/-! ## Section 3: Part 2 — Explicit Bondal-Kapranov Bridge `BoundedCpx <-> TwistedCpx` -/

private def cpxSpan {K : Type} {F : BaseField K} (C : BoundedCpx F) : Nat :=
  if C.lo ≤ C.hi then (C.hi - C.lo).toNat + 1 else 0

private def degAt {K : Type} {F : BaseField K} (C : BoundedCpx F) (s : Nat) : Int :=
  C.hi - (s : Int)

private def cpxOffset {K : Type} {F : BaseField K} (C : BoundedCpx F) : Nat → Nat
  | 0 => 0
  | s + 1 => cpxOffset C s + C.dim (degAt C s)

private def cpxTotal {K : Type} {F : BaseField K} (C : BoundedCpx F) : Nat :=
  cpxOffset C (cpxSpan C)

private def cpxDecodeAux {K : Type} {F : BaseField K} (C : BoundedCpx F) : Nat → Nat → Nat × Nat
  | 0, idx => (0, idx)
  | s + 1, idx =>
    if cpxOffset C s ≤ idx then (s, idx - cpxOffset C s)
    else cpxDecodeAux C s idx

private def cpxDecode {K : Type} {F : BaseField K} (C : BoundedCpx F) (idx : Nat) : Nat × Nat :=
  cpxDecodeAux C (cpxSpan C) idx

private theorem cpxOffset_succ {K : Type} {F : BaseField K} (C : BoundedCpx F) (s : Nat) :
    cpxOffset C (s + 1) = cpxOffset C s + C.dim (degAt C s) := rfl

private theorem cpxOffset_mono {K : Type} {F : BaseField K} (C : BoundedCpx F)
    {s1 s2 : Nat} (h : s1 ≤ s2) : cpxOffset C s1 ≤ cpxOffset C s2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have hs : cpxOffset C m.succ = cpxOffset C m + C.dim (degAt C m) := rfl
    omega

private theorem cpxDecodeAux_spec {K : Type} {F : BaseField K} (C : BoundedCpx F)
    (n idx : Nat) (h : idx < cpxOffset C n) :
    (cpxDecodeAux C n idx).1 < n ∧
    (cpxDecodeAux C n idx).2 < C.dim (degAt C (cpxDecodeAux C n idx).1) ∧
    cpxOffset C (cpxDecodeAux C n idx).1 + (cpxDecodeAux C n idx).2 = idx := by
  induction n with
  | zero =>
    exact absurd h (Nat.not_lt_zero _)
  | succ s ih =>
    have hstep : cpxDecodeAux C (s + 1) idx = if cpxOffset C s ≤ idx then (s, idx - cpxOffset C s) else cpxDecodeAux C s idx := rfl
    rw [hstep]
    by_cases hge : cpxOffset C s ≤ idx
    · rw [if_pos hge]
      rw [cpxOffset_succ] at h
      exact ⟨Nat.lt_succ_self s, by simp only; omega, by simp only; omega⟩
    · rw [if_neg hge]
      have hlt : idx < cpxOffset C s := by omega
      rcases ih hlt with ⟨h1, h2, h3⟩
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private theorem cpxDecode_spec {K : Type} {F : BaseField K} (C : BoundedCpx F)
    (idx : Nat) (h : idx < cpxTotal C) :
    (cpxDecode C idx).1 < cpxSpan C ∧
    (cpxDecode C idx).2 < C.dim (degAt C (cpxDecode C idx).1) ∧
    cpxOffset C (cpxDecode C idx).1 + (cpxDecode C idx).2 = idx :=
  cpxDecodeAux_spec C (cpxSpan C) idx h

private theorem cpxDecode_unique {K : Type} {F : BaseField K} (C : BoundedCpx F)
    {s1 s2 l1 l2 : Nat} (hl1 : l1 < C.dim (degAt C s1)) (hl2 : l2 < C.dim (degAt C s2))
    (heq : cpxOffset C s1 + l1 = cpxOffset C s2 + l2) : s1 = s2 ∧ l1 = l2 := by
  by_cases hlt : s1 < s2
  · have hle : cpxOffset C (s1 + 1) ≤ cpxOffset C s2 := cpxOffset_mono C hlt
    rw [cpxOffset_succ] at hle
    omega
  · by_cases hgt : s2 < s1
    · have hle : cpxOffset C (s2 + 1) ≤ cpxOffset C s1 := cpxOffset_mono C hgt
      rw [cpxOffset_succ] at hle
      omega
    · have hs : s1 = s2 := by omega
      subst hs
      exact ⟨rfl, by omega⟩

private theorem cpxDecode_encode {K : Type} {F : BaseField K} (C : BoundedCpx F)
    {s l : Nat} (hs : s < cpxSpan C) (hl : l < C.dim (degAt C s)) :
    cpxDecode C (cpxOffset C s + l) = (s, l) := by
  have hlt : cpxOffset C s + l < cpxTotal C := by
    have hle : cpxOffset C (s + 1) ≤ cpxOffset C (cpxSpan C) := cpxOffset_mono C hs
    rw [cpxOffset_succ] at hle
    change cpxOffset C s + l < cpxOffset C (cpxSpan C)
    omega
  rcases cpxDecode_spec C (cpxOffset C s + l) hlt with ⟨_, hl', heq'⟩
  rcases cpxDecode_unique C hl' hl heq' with ⟨hs1, hl1⟩
  cases hd : cpxDecode C (cpxOffset C s + l) with
  | mk a b =>
    rw [hd] at hs1 hl1
    simp only at hs1 hl1
    rw [hs1, hl1]

private theorem matSum_cpxOffset {K : Type} (F : BaseField K) (C : BoundedCpx F)
    (n : Nat) (g : Nat → K) :
    matSum F (cpxOffset C n) g =
    matSum F n (fun s => matSum F (C.dim (degAt C s)) (fun l => g (cpxOffset C s + l))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change matSum F (cpxOffset C m + C.dim (degAt C m)) g =
      F.add (matSum F m (fun s => matSum F (C.dim (degAt C s)) (fun l => g (cpxOffset C s + l))))
            (matSum F (C.dim (degAt C m)) (fun l => g (cpxOffset C m + l)))
    rw [matSum_split, ih]

private theorem degAt_in_range {K : Type} {F : BaseField K} (C : BoundedCpx F)
    (n : Int) (hpos : 0 < C.dim n) :
    C.lo ≤ n ∧ n ≤ C.hi ∧ (C.hi - n).toNat < cpxSpan C ∧ degAt C (C.hi - n).toNat = n := by
  have hlo : C.lo ≤ n := by
    by_cases h : n < C.lo
    · have h0 := C.bounded n (Or.inl h)
      omega
    · omega
  have hhi : n ≤ C.hi := by
    by_cases h : C.hi < n
    · have h0 := C.bounded n (Or.inr h)
      omega
    · omega
  have hspan : (C.hi - n).toNat < cpxSpan C := by
    unfold cpxSpan
    rw [if_pos (by omega)]
    omega
  have hdeg : degAt C (C.hi - n).toNat = n := by
    unfold degAt
    omega
  exact ⟨hlo, hhi, hspan, hdeg⟩

private def boundedToTwisted {K : Type} (F : BaseField K) (C : BoundedCpx F) : TwistedCpx F where
  size := cpxTotal C
  deg := fun idx => degAt C (cpxDecode C idx).1
  delta := fun i j =>
    if i < cpxTotal C ∧ j < cpxTotal C ∧ (cpxDecode C j).1 = (cpxDecode C i).1 + 1 then
      C.d (degAt C (cpxDecode C j).1) (cpxDecode C i).2 (cpxDecode C j).2
    else F.zero
  supp := fun i j h => by
    rw [if_neg (by omega)]
  strict_tri := fun i j hne => by
    by_cases hcond : i < cpxTotal C ∧ j < cpxTotal C ∧ (cpxDecode C j).1 = (cpxDecode C i).1 + 1
    · rcases hcond with ⟨hi, hj, hs⟩
      rcases cpxDecode_spec C i hi with ⟨_, hli, hei⟩
      rcases cpxDecode_spec C j hj with ⟨_, hlj, hej⟩
      have hle : cpxOffset C ((cpxDecode C i).1 + 1) ≤ cpxOffset C (cpxDecode C j).1 := by
        rw [hs]
        exact Nat.le_refl _
      rw [cpxOffset_succ] at hle
      omega
    · rw [if_neg hcond] at hne
      exact absurd rfl hne
  deg_one := fun i j hne => by
    by_cases hcond : i < cpxTotal C ∧ j < cpxTotal C ∧ (cpxDecode C j).1 = (cpxDecode C i).1 + 1
    · rcases hcond with ⟨_, _, hs⟩
      unfold degAt
      omega
    · rw [if_neg hcond] at hne
      exact absurd rfl hne
  mc_eq := fun i j hi hj => by
    change matSum F (cpxOffset C (cpxSpan C)) _ = F.zero
    rw [matSum_cpxOffset]
    rcases cpxDecode_spec C i hi with ⟨hsi, hli, _⟩
    rcases cpxDecode_spec C j hj with ⟨hsj, hlj, _⟩
    by_cases hstep : (cpxDecode C j).1 = (cpxDecode C i).1 + 2
    · have hmid_lt : (cpxDecode C i).1 + 1 < cpxSpan C := by omega
      rw [matSum_single F (cpxSpan C) ((cpxDecode C i).1 + 1) hmid_lt _ (fun s hs hne => by
        exact matSum_zero F (C.dim (degAt C s)) _ (fun l hl => by
          have hd : cpxDecode C (cpxOffset C s + l) = (s, l) := cpxDecode_encode C hs hl
          have hcond : ¬ (i < cpxTotal C ∧ cpxOffset C s + l < cpxTotal C ∧
              (cpxDecode C (cpxOffset C s + l)).1 = (cpxDecode C i).1 + 1) := by
            rw [hd]
            intro ⟨_, _, he⟩
            exact hne he
          rw [if_neg hcond, f_zero_mul]))]
      have hinner : matSum F (C.dim (degAt C ((cpxDecode C i).1 + 1))) (fun l =>
          F.mul
            (if i < cpxTotal C ∧ cpxOffset C ((cpxDecode C i).1 + 1) + l < cpxTotal C ∧
                (cpxDecode C (cpxOffset C ((cpxDecode C i).1 + 1) + l)).1 = (cpxDecode C i).1 + 1 then
              C.d (degAt C (cpxDecode C (cpxOffset C ((cpxDecode C i).1 + 1) + l)).1)
                  (cpxDecode C i).2 (cpxDecode C (cpxOffset C ((cpxDecode C i).1 + 1) + l)).2
            else F.zero)
            (if cpxOffset C ((cpxDecode C i).1 + 1) + l < cpxTotal C ∧ j < cpxTotal C ∧
                (cpxDecode C j).1 = (cpxDecode C (cpxOffset C ((cpxDecode C i).1 + 1) + l)).1 + 1 then
              C.d (degAt C (cpxDecode C j).1)
                  (cpxDecode C (cpxOffset C ((cpxDecode C i).1 + 1) + l)).2 (cpxDecode C j).2
            else F.zero)) =
          matSum F (C.dim (degAt C (cpxDecode C j).1 + 1)) (fun l =>
            F.mul (C.d (degAt C (cpxDecode C j).1 + 1) (cpxDecode C i).2 l)
                  (C.d (degAt C (cpxDecode C j).1) l (cpxDecode C j).2)) := by
        have hd1 : degAt C ((cpxDecode C i).1 + 1) = degAt C (cpxDecode C j).1 + 1 := by
          unfold degAt; omega
        rw [hd1]
        refine matSum_congr F _ _ _ (fun l hl => ?_)
        have hl' : l < C.dim (degAt C ((cpxDecode C i).1 + 1)) := by rw [hd1]; exact hl
        have hlt_tot : cpxOffset C ((cpxDecode C i).1 + 1) + l < cpxTotal C := by
          have hle := cpxOffset_mono C hmid_lt
          unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
        have hd : cpxDecode C (cpxOffset C ((cpxDecode C i).1 + 1) + l) = ((cpxDecode C i).1 + 1, l) :=
          cpxDecode_encode C hmid_lt hl'
        rw [if_pos ⟨hi, hlt_tot, by rw [hd]⟩, if_pos ⟨hlt_tot, hj, by rw [hd]; exact hstep⟩, hd]
        simp only [hd1]
      rw [hinner]
      have hd2 : degAt C (cpxDecode C i).1 = degAt C (cpxDecode C j).1 + 2 := by
        unfold degAt; omega
      have hli' : (cpxDecode C i).2 < C.dim (degAt C (cpxDecode C j).1 + 2) := by
        rw [← hd2]; exact hli
      exact C.d_sq (degAt C (cpxDecode C j).1) (cpxDecode C i).2 (cpxDecode C j).2 hli' hlj
    · exact matSum_zero F (cpxSpan C) _ (fun s hs =>
        matSum_zero F (C.dim (degAt C s)) _ (fun l hl => by
          have hd : cpxDecode C (cpxOffset C s + l) = (s, l) := cpxDecode_encode C hs hl
          by_cases h1 : s = (cpxDecode C i).1 + 1
          · have h2 : ¬ (cpxOffset C s + l < cpxTotal C ∧ j < cpxTotal C ∧
                (cpxDecode C j).1 = (cpxDecode C (cpxOffset C s + l)).1 + 1) := by
              rw [hd]
              intro ⟨_, _, he⟩
              exact hstep (by omega)
            rw [if_neg h2, f_mul_zero]
          · have h2 : ¬ (i < cpxTotal C ∧ cpxOffset C s + l < cpxTotal C ∧
                (cpxDecode C (cpxOffset C s + l)).1 = (cpxDecode C i).1 + 1) := by
              rw [hd]
              intro ⟨_, _, he⟩
              exact h1 he
            rw [if_neg h2, f_zero_mul]))

private def chainMapToTwHom {K : Type} (F : BaseField K) {C1 C2 : BoundedCpx F}
    (f : ChainMap F C1 C2) : TwHom F (boundedToTwisted F C1) (boundedToTwisted F C2) 0 where
  mat := fun i j =>
    if i < cpxTotal C2 ∧ j < cpxTotal C1 ∧
       degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1 then
      f.f (degAt C1 (cpxDecode C1 j).1) (cpxDecode C2 i).2 (cpxDecode C1 j).2
    else F.zero
  supp := fun i j h => by
    change (cpxTotal C2 ≤ i ∨ cpxTotal C1 ≤ j) at h
    rw [if_neg (by omega)]
  deg_ok := fun i j hne => by
    by_cases hcond : i < cpxTotal C2 ∧ j < cpxTotal C1 ∧
        degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1
    · rcases hcond with ⟨_, _, hdeg⟩
      change degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1 + 0
      omega
    · rw [if_neg hcond] at hne
      exact absurd rfl hne

private theorem chainMapToTwHom_closed {K : Type} (F : BaseField K) {C1 C2 : BoundedCpx F}
    (f : ChainMap F C1 C2) :
    IsTwClosed F (chainMapToTwHom F f) := by
  intro i j hi hj
  unfold twDiffMat
  rw [signTwist_zero, f_sub_eq_zero_iff]
  change matSum F (cpxTotal C2) _ = matSum F (cpxTotal C1) _
  unfold cpxTotal
  rw [matSum_cpxOffset, matSum_cpxOffset]
  rcases cpxDecode_spec C2 i hi with ⟨hsi, hli, _⟩
  rcases cpxDecode_spec C1 j hj with ⟨hsj, hlj, _⟩
  let n : Int := degAt C1 (cpxDecode C1 j).1
  by_cases hdeg : degAt C2 (cpxDecode C2 i).1 = n + 1
  · have hL : matSum F (cpxSpan C2) (fun s => matSum F (C2.dim (degAt C2 s)) (fun l =>
        F.mul ((boundedToTwisted F C2).delta i (cpxOffset C2 s + l))
              ((chainMapToTwHom F f).mat (cpxOffset C2 s + l) j))) =
        matSum F (C2.dim n) (fun l => F.mul (C2.d n (cpxDecode C2 i).2 l) (f.f n l (cpxDecode C1 j).2)) := by
      by_cases hdim2 : 0 < C2.dim n
      · rcases degAt_in_range C2 n hdim2 with ⟨_, _, hs2_lt, hs2_deg⟩
        have hs2_eq : (C2.hi - n).toNat = (cpxDecode C2 i).1 + 1 := by
          unfold degAt at hdeg hs2_deg; omega
        rw [matSum_single F (cpxSpan C2) ((cpxDecode C2 i).1 + 1) (by rw [← hs2_eq]; exact hs2_lt) _
          (fun s hs hne => matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C2 hs hl
            have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 i).1 + 1) := by
              rw [hd]; intro ⟨_, _, he⟩; exact hne he
            change F.mul (if _ then _ else F.zero) _ = F.zero
            rw [if_neg hc, f_zero_mul]))]
        have hdn : degAt C2 ((cpxDecode C2 i).1 + 1) = n := by rw [← hs2_eq]; exact hs2_deg
        rw [hdn]
        refine matSum_congr F (C2.dim n) _ _ (fun l hl => ?_)
        have hl' : l < C2.dim (degAt C2 ((cpxDecode C2 i).1 + 1)) := by rw [hdn]; exact hl
        have hs2' : (cpxDecode C2 i).1 + 1 < cpxSpan C2 := by rw [← hs2_eq]; exact hs2_lt
        have hlt_tot : cpxOffset C2 ((cpxDecode C2 i).1 + 1) + l < cpxTotal C2 := by
          have hle := cpxOffset_mono C2 hs2'
          unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
        have hd := cpxDecode_encode C2 hs2' hl'
        change F.mul (if _ then _ else F.zero) (if _ then _ else F.zero) = _
        rw [if_pos ⟨hi, hlt_tot, by rw [hd]⟩,
            if_pos ⟨hlt_tot, hj, by rw [hd]; exact hdn⟩, hd]
        simp only [hdn]; rfl
      · have hd0 : C2.dim n = 0 := by omega
        rw [hd0]
        change matSum F (cpxSpan C2) _ = F.zero
        exact matSum_zero F (cpxSpan C2) _ (fun s hs =>
          matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C2 hs hl
            by_cases heq : degAt C2 s = n
            · rw [heq, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
            · have hc : ¬ (cpxOffset C2 s + l < cpxTotal C2 ∧ j < cpxTotal C1 ∧
                  degAt C2 (cpxDecode C2 (cpxOffset C2 s + l)).1 = degAt C1 (cpxDecode C1 j).1) := by
                rw [hd]; intro ⟨_, _, he⟩; exact heq he
              change F.mul _ (if _ then _ else F.zero) = F.zero
              rw [if_neg hc, f_mul_zero]))
    have hR : matSum F (cpxSpan C1) (fun s => matSum F (C1.dim (degAt C1 s)) (fun l =>
        F.mul ((chainMapToTwHom F f).mat i (cpxOffset C1 s + l))
              ((boundedToTwisted F C1).delta (cpxOffset C1 s + l) j))) =
        matSum F (C1.dim (n + 1)) (fun l => F.mul (f.f (n + 1) (cpxDecode C2 i).2 l) (C1.d n l (cpxDecode C1 j).2)) := by
      by_cases hdim1 : 0 < C1.dim (n + 1)
      · rcases degAt_in_range C1 (n + 1) hdim1 with ⟨_, _, hs1_lt, hs1_deg⟩
        have hs1_eq : (C1.hi - (n + 1)).toNat + 1 = (cpxDecode C1 j).1 := by
          dsimp only [n] at hs1_deg ⊢; unfold degAt at hs1_deg ⊢; omega
        rw [matSum_single F (cpxSpan C1) (C1.hi - (n + 1)).toNat hs1_lt _
          (fun s hs hne => matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C1 hs hl
            have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ j < cpxTotal C1 ∧
                (cpxDecode C1 j).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
              rw [hd]; intro ⟨_, _, he⟩; exact hne (by omega)
            change F.mul _ (if _ then _ else F.zero) = F.zero
            rw [if_neg hc, f_mul_zero]))]
        rw [hs1_deg]
        refine matSum_congr F (C1.dim (n + 1)) _ _ (fun l hl => ?_)
        have hl' : l < C1.dim (degAt C1 (C1.hi - (n + 1)).toNat) := by rw [hs1_deg]; exact hl
        have hlt_tot : cpxOffset C1 (C1.hi - (n + 1)).toNat + l < cpxTotal C1 := by
          have hle := cpxOffset_mono C1 hs1_lt
          unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
        have hd := cpxDecode_encode C1 hs1_lt hl'
        change F.mul (if _ then _ else F.zero) (if _ then _ else F.zero) = _
        rw [if_pos ⟨hi, hlt_tot, by rw [hd, hs1_deg]; exact hdeg⟩,
            if_pos ⟨hlt_tot, hj, by rw [hd]; exact hs1_eq.symm⟩, hd]
        simp only [hs1_deg]; rfl
      · have hd0 : C1.dim (n + 1) = 0 := by omega
        rw [hd0]
        change matSum F (cpxSpan C1) _ = F.zero
        exact matSum_zero F (cpxSpan C1) _ (fun s hs =>
          matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C1 hs hl
            by_cases heq : degAt C1 s = n + 1
            · rw [heq, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
            · have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C1 s + l < cpxTotal C1 ∧
                  degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 (cpxOffset C1 s + l)).1) := by
                rw [hd]; intro ⟨_, _, he⟩; dsimp only at he; exact heq (by omega)
              change F.mul (if _ then _ else F.zero) _ = F.zero
              rw [if_neg hc, f_zero_mul]))
    rw [hL, hR]
    have hli' : (cpxDecode C2 i).2 < C2.dim (n + 1) := by rw [← hdeg]; exact hli
    exact f.comm n (cpxDecode C2 i).2 (cpxDecode C1 j).2 hli' hlj
  · have hL : matSum F (cpxSpan C2) (fun s => matSum F (C2.dim (degAt C2 s)) (fun l =>
        F.mul ((boundedToTwisted F C2).delta i (cpxOffset C2 s + l))
              ((chainMapToTwHom F f).mat (cpxOffset C2 s + l) j))) = F.zero := by
      exact matSum_zero F (cpxSpan C2) _ (fun s hs =>
        matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
          have hd := cpxDecode_encode C2 hs hl
          by_cases h1 : s = (cpxDecode C2 i).1 + 1
          · have hc : ¬ (cpxOffset C2 s + l < cpxTotal C2 ∧ j < cpxTotal C1 ∧
                degAt C2 (cpxDecode C2 (cpxOffset C2 s + l)).1 = degAt C1 (cpxDecode C1 j).1) := by
              rw [hd]; intro ⟨_, _, he⟩
              dsimp only [n] at hdeg; dsimp only at he; unfold degAt at he hdeg; omega
            change F.mul _ (if _ then _ else F.zero) = F.zero
            rw [if_neg hc, f_mul_zero]
          · have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 i).1 + 1) := by
              rw [hd]; intro ⟨_, _, he⟩; exact h1 he
            change F.mul (if _ then _ else F.zero) _ = F.zero
            rw [if_neg hc, f_zero_mul]))
    have hR : matSum F (cpxSpan C1) (fun s => matSum F (C1.dim (degAt C1 s)) (fun l =>
        F.mul ((chainMapToTwHom F f).mat i (cpxOffset C1 s + l))
              ((boundedToTwisted F C1).delta (cpxOffset C1 s + l) j))) = F.zero := by
      exact matSum_zero F (cpxSpan C1) _ (fun s hs =>
        matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
          have hd := cpxDecode_encode C1 hs hl
          by_cases h1 : (cpxDecode C1 j).1 = s + 1
          · have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C1 s + l < cpxTotal C1 ∧
                degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 (cpxOffset C1 s + l)).1) := by
              rw [hd]; intro ⟨_, _, he⟩
              dsimp only [n] at hdeg; dsimp only at he; unfold degAt at he hdeg; omega
            change F.mul (if _ then _ else F.zero) _ = F.zero
            rw [if_neg hc, f_zero_mul]
          · have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ j < cpxTotal C1 ∧
                (cpxDecode C1 j).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
              rw [hd]; intro ⟨_, _, he⟩; exact h1 he
            change F.mul _ (if _ then _ else F.zero) = F.zero
            rw [if_neg hc, f_mul_zero]))
    rw [hL, hR]

private def twHomToChainMap {K : Type} (F : BaseField K) {C1 C2 : BoundedCpx F}
    (g : { f : TwHom F (boundedToTwisted F C1) (boundedToTwisted F C2) 0 // IsTwClosed F f }) :
    ChainMap F C1 C2 where
  f := fun n i j =>
    if i < C2.dim n ∧ j < C1.dim n then
      g.1.mat (cpxOffset C2 (C2.hi - n).toNat + i) (cpxOffset C1 (C1.hi - n).toNat + j)
    else F.zero
  supp := fun n i j h => by
    rw [if_neg (by omega)]
  comm := fun n i j hi hj => by
    rcases degAt_in_range C2 (n + 1) (by omega) with ⟨_, _, hs2_lt, hs2_deg⟩
    rcases degAt_in_range C1 n (by omega) with ⟨_, _, hs1_lt, hs1_deg⟩
    let idxI : Nat := cpxOffset C2 (C2.hi - (n + 1)).toNat + i
    let idxJ : Nat := cpxOffset C1 (C1.hi - n).toNat + j
    have hI_lt : idxI < cpxTotal C2 := by
      have hle := cpxOffset_mono C2 hs2_lt
      unfold cpxTotal; rw [cpxOffset_succ] at hle; rw [hs2_deg] at hle; omega
    have hJ_lt : idxJ < cpxTotal C1 := by
      have hle := cpxOffset_mono C1 hs1_lt
      unfold cpxTotal; rw [cpxOffset_succ] at hle; rw [hs1_deg] at hle; omega
    have hdI : cpxDecode C2 idxI = ((C2.hi - (n + 1)).toNat, i) :=
      cpxDecode_encode C2 hs2_lt (by rw [hs2_deg]; exact hi)
    have hdJ : cpxDecode C1 idxJ = ((C1.hi - n).toNat, j) :=
      cpxDecode_encode C1 hs1_lt (by rw [hs1_deg]; exact hj)
    have hcl := g.2 idxI idxJ hI_lt hJ_lt
    unfold twDiffMat at hcl
    rw [signTwist_zero, f_sub_eq_zero_iff] at hcl
    change matSum F (cpxTotal C2) _ = matSum F (cpxTotal C1) _ at hcl
    unfold cpxTotal at hcl
    rw [matSum_cpxOffset, matSum_cpxOffset] at hcl
    have hL : matSum F (cpxSpan C2) (fun s => matSum F (C2.dim (degAt C2 s)) (fun l =>
        F.mul ((boundedToTwisted F C2).delta idxI (cpxOffset C2 s + l))
              (g.1.mat (cpxOffset C2 s + l) idxJ))) =
        matSum F (C2.dim n) (fun l =>
          F.mul (C2.d n i l)
                (if l < C2.dim n ∧ j < C1.dim n then
                  g.1.mat (cpxOffset C2 (C2.hi - n).toNat + l) idxJ else F.zero)) := by
      by_cases hdim2 : 0 < C2.dim n
      · rcases degAt_in_range C2 n hdim2 with ⟨_, _, hs2n_lt, hs2n_deg⟩
        have hs_eq : (C2.hi - n).toNat = (C2.hi - (n + 1)).toNat + 1 := by
          unfold degAt at hs2_deg hs2n_deg; omega
        rw [matSum_single F (cpxSpan C2) (C2.hi - n).toNat hs2n_lt _
          (fun s hs hne => matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C2 hs hl
            have hc : ¬ (idxI < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 idxI).1 + 1) := by
              rw [hd, hdI]; intro ⟨_, _, he⟩; exact hne (by omega)
            change F.mul (if _ then _ else F.zero) _ = F.zero
            rw [if_neg hc, f_zero_mul]))]
        rw [hs2n_deg]
        refine matSum_congr F (C2.dim n) _ _ (fun l hl => ?_)
        have hl' : l < C2.dim (degAt C2 (C2.hi - n).toNat) := by rw [hs2n_deg]; exact hl
        have hlt_tot : cpxOffset C2 (C2.hi - n).toNat + l < cpxTotal C2 := by
          have hle := cpxOffset_mono C2 hs2n_lt
          unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
        have hd := cpxDecode_encode C2 hs2n_lt hl'
        change F.mul (if _ then _ else F.zero) _ = _
        rw [if_pos ⟨hI_lt, hlt_tot, by rw [hd, hdI]; exact hs_eq⟩, hd, hdI, if_pos ⟨hl, hj⟩]
        simp only [hs2n_deg]
      · have hd0 : C2.dim n = 0 := by omega
        rw [hd0]
        change matSum F (cpxSpan C2) _ = F.zero
        exact matSum_zero F (cpxSpan C2) _ (fun s hs =>
          matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C2 hs hl
            by_cases heq : s = (C2.hi - (n + 1)).toNat + 1
            · have hdn : degAt C2 s = n := by unfold degAt at hs2_deg ⊢; omega
              rw [hdn, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
            · have hc : ¬ (idxI < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                  (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 idxI).1 + 1) := by
                rw [hd, hdI]; intro ⟨_, _, he⟩; exact heq he
              change F.mul (if _ then _ else F.zero) _ = F.zero
              rw [if_neg hc, f_zero_mul]))
    have hR : matSum F (cpxSpan C1) (fun s => matSum F (C1.dim (degAt C1 s)) (fun l =>
        F.mul (g.1.mat idxI (cpxOffset C1 s + l))
              ((boundedToTwisted F C1).delta (cpxOffset C1 s + l) idxJ))) =
        matSum F (C1.dim (n + 1)) (fun l =>
          F.mul (if i < C2.dim (n + 1) ∧ l < C1.dim (n + 1) then
                  g.1.mat idxI (cpxOffset C1 (C1.hi - (n + 1)).toNat + l) else F.zero)
                (C1.d n l j)) := by
      by_cases hdim1 : 0 < C1.dim (n + 1)
      · rcases degAt_in_range C1 (n + 1) hdim1 with ⟨_, _, hs1n_lt, hs1n_deg⟩
        have hs_eq : (C1.hi - n).toNat = (C1.hi - (n + 1)).toNat + 1 := by
          unfold degAt at hs1_deg hs1n_deg; omega
        rw [matSum_single F (cpxSpan C1) (C1.hi - (n + 1)).toNat hs1n_lt _
          (fun s hs hne => matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C1 hs hl
            have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ idxJ < cpxTotal C1 ∧
                (cpxDecode C1 idxJ).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
              rw [hd, hdJ]; intro ⟨_, _, he⟩; exact hne (by omega)
            change F.mul _ (if _ then _ else F.zero) = F.zero
            rw [if_neg hc, f_mul_zero]))]
        rw [hs1n_deg]
        refine matSum_congr F (C1.dim (n + 1)) _ _ (fun l hl => ?_)
        have hl' : l < C1.dim (degAt C1 (C1.hi - (n + 1)).toNat) := by rw [hs1n_deg]; exact hl
        have hlt_tot : cpxOffset C1 (C1.hi - (n + 1)).toNat + l < cpxTotal C1 := by
          have hle := cpxOffset_mono C1 hs1n_lt
          unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
        have hd := cpxDecode_encode C1 hs1n_lt hl'
        change F.mul _ (if _ then _ else F.zero) = _
        rw [if_pos ⟨hlt_tot, hJ_lt, by rw [hd, hdJ]; exact hs_eq⟩, hd, hdJ, if_pos ⟨hi, hl⟩]
        simp only [hs1_deg]
      · have hd0 : C1.dim (n + 1) = 0 := by omega
        rw [hd0]
        change matSum F (cpxSpan C1) _ = F.zero
        exact matSum_zero F (cpxSpan C1) _ (fun s hs =>
          matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
            have hd := cpxDecode_encode C1 hs hl
            by_cases heq : (C1.hi - n).toNat = s + 1
            · have hdn : degAt C1 s = n + 1 := by unfold degAt at hs1_deg ⊢; omega
              rw [hdn, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
            · have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ idxJ < cpxTotal C1 ∧
                  (cpxDecode C1 idxJ).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
                rw [hd, hdJ]; intro ⟨_, _, he⟩; exact heq he
              change F.mul _ (if _ then _ else F.zero) = F.zero
              rw [if_neg hc, f_mul_zero]))
    rw [← hL, ← hR]
    exact hcl

private theorem part2_bondal_kapranov (K : Type) (F : BaseField K) (C1 C2 : BoundedCpx F) :
    ∃ (T1 T2 : TwistedCpx F)
      (toTw : ChainMap F C1 C2 → { f : TwHom F T1 T2 0 // IsTwClosed F f })
      (ofTw : { f : TwHom F T1 T2 0 // IsTwClosed F f } → ChainMap F C1 C2),
      (∀ f, ofTw (toTw f) = f) ∧
      (∀ g, toTw (ofTw g) = g) ∧
      (∀ f1 f2, ChainHomotopic F f1 f2 ↔ TwHomotopic F (toTw f1).1 (toTw f2).1) := by
  refine ⟨boundedToTwisted F C1, boundedToTwisted F C2,
          fun f => ⟨chainMapToTwHom F f, chainMapToTwHom_closed F f⟩,
          twHomToChainMap F, ?_, ?_, ?_⟩
  · intro f
    cases f with
    | mk ffun fsupp fcomm =>
      simp only [twHomToChainMap, chainMapToTwHom]
      congr 1
      funext n i j
      by_cases h : i < C2.dim n ∧ j < C1.dim n
      · rw [if_pos h]
        rcases degAt_in_range C2 n (by omega) with ⟨_, _, hs2_lt, hs2_deg⟩
        rcases degAt_in_range C1 n (by omega) with ⟨_, _, hs1_lt, hs1_deg⟩
        have hi_tot : cpxOffset C2 (C2.hi - n).toNat + i < cpxTotal C2 := by
          have hle := cpxOffset_mono C2 hs2_lt
          unfold cpxTotal; rw [cpxOffset_succ] at hle; rw [hs2_deg] at hle; omega
        have hj_tot : cpxOffset C1 (C1.hi - n).toNat + j < cpxTotal C1 := by
          have hle := cpxOffset_mono C1 hs1_lt
          unfold cpxTotal; rw [cpxOffset_succ] at hle; rw [hs1_deg] at hle; omega
        have hd2 := cpxDecode_encode C2 hs2_lt (by rw [hs2_deg]; exact h.1)
        have hd1 := cpxDecode_encode C1 hs1_lt (by rw [hs1_deg]; exact h.2)
        rw [if_pos ⟨hi_tot, hj_tot, by rw [hd2, hd1, hs2_deg, hs1_deg]⟩, hd2, hd1]
        simp only [hs1_deg]
      · rw [if_neg h]
        exact (fsupp n i j (by omega)).symm
  · intro g
    rcases g with ⟨⟨gmat, gsupp, gdeg⟩, gcl⟩
    apply Subtype.ext
    simp only [chainMapToTwHom, twHomToChainMap]
    congr 1
    funext i j
    by_cases hcond : i < cpxTotal C2 ∧ j < cpxTotal C1 ∧
        degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1
    · rw [if_pos hcond]
      rcases hcond with ⟨hi, hj, hdeg⟩
      rcases cpxDecode_spec C2 i hi with ⟨hsi, hli, hei⟩
      rcases cpxDecode_spec C1 j hj with ⟨hsj, hlj, hej⟩
      rw [if_pos ⟨by rw [← hdeg]; exact hli, hlj⟩]
      have hs2_eq : (C2.hi - degAt C1 (cpxDecode C1 j).1).toNat = (cpxDecode C2 i).1 := by
        unfold degAt at hdeg ⊢; omega
      have hs1_eq : (C1.hi - degAt C1 (cpxDecode C1 j).1).toNat = (cpxDecode C1 j).1 := by
        unfold degAt; omega
      rw [hs2_eq, hs1_eq, hei, hej]
    · rw [if_neg hcond]
      by_cases hbd : i < cpxTotal C2 ∧ j < cpxTotal C1
      · by_cases hzero : gmat i j = F.zero
        · exact hzero.symm
        · have hd := gdeg i j hzero
          change degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1 + 0 at hd
          exact False.elim (hcond ⟨hbd.1, hbd.2, by omega⟩)
      · exact (gsupp i j (by change cpxTotal C2 ≤ i ∨ cpxTotal C1 ≤ j; omega)).symm
  · intro f1 f2
    constructor
    · rintro ⟨h, hsupp, hhom⟩
      let hTw : TwHom F (boundedToTwisted F C1) (boundedToTwisted F C2) (-1) := {
        mat := fun i j =>
          if i < cpxTotal C2 ∧ j < cpxTotal C1 ∧
             degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1 - 1 then
            h (degAt C1 (cpxDecode C1 j).1) (cpxDecode C2 i).2 (cpxDecode C1 j).2
          else F.zero
        supp := fun i j hbd => by
          change (cpxTotal C2 ≤ i ∨ cpxTotal C1 ≤ j) at hbd
          rw [if_neg (by omega)]
        deg_ok := fun i j hne => by
          by_cases hc : i < cpxTotal C2 ∧ j < cpxTotal C1 ∧
              degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1 - 1
          · change degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 j).1 + (-1)
            omega
          · rw [if_neg hc] at hne; exact absurd rfl hne
      }
      refine ⟨hTw, fun i j hi hj => ?_⟩
      unfold twDiffMat
      rw [signTwist_neg_one]
      change fSub F ((chainMapToTwHom F f1).mat i j) ((chainMapToTwHom F f2).mat i j) =
        F.add (matSum F (cpxTotal C2) _) (F.neg (F.neg (matSum F (cpxTotal C1) _)))
      rw [f_neg_neg]
      unfold cpxTotal
      rw [matSum_cpxOffset, matSum_cpxOffset]
      rcases cpxDecode_spec C2 i hi with ⟨hsi, hli, _⟩
      rcases cpxDecode_spec C1 j hj with ⟨hsj, hlj, _⟩
      let n : Int := degAt C1 (cpxDecode C1 j).1
      by_cases hdeg : degAt C2 (cpxDecode C2 i).1 = n
      · have hL : matSum F (cpxSpan C2) (fun s => matSum F (C2.dim (degAt C2 s)) (fun l =>
            F.mul ((boundedToTwisted F C2).delta i (cpxOffset C2 s + l))
                  (hTw.mat (cpxOffset C2 s + l) j))) =
            matSum F (C2.dim (n - 1)) (fun l => F.mul (C2.d (n - 1) (cpxDecode C2 i).2 l) (h n l (cpxDecode C1 j).2)) := by
          by_cases hdim2 : 0 < C2.dim (n - 1)
          · rcases degAt_in_range C2 (n - 1) hdim2 with ⟨_, _, hs2_lt, hs2_deg⟩
            have hs2_eq : (C2.hi - (n - 1)).toNat = (cpxDecode C2 i).1 + 1 := by
              unfold degAt at hdeg hs2_deg; omega
            rw [matSum_single F (cpxSpan C2) ((cpxDecode C2 i).1 + 1) (by rw [← hs2_eq]; exact hs2_lt) _
              (fun s hs hne => matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
                have hd := cpxDecode_encode C2 hs hl
                have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                    (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 i).1 + 1) := by
                  rw [hd]; intro ⟨_, _, he⟩; exact hne he
                change F.mul (if _ then _ else F.zero) _ = F.zero
                rw [if_neg hc, f_zero_mul]))]
            have hdn : degAt C2 ((cpxDecode C2 i).1 + 1) = n - 1 := by rw [← hs2_eq]; exact hs2_deg
            rw [hdn]
            refine matSum_congr F (C2.dim (n - 1)) _ _ (fun l hl => ?_)
            have hl' : l < C2.dim (degAt C2 ((cpxDecode C2 i).1 + 1)) := by rw [hdn]; exact hl
            have hs2' : (cpxDecode C2 i).1 + 1 < cpxSpan C2 := by rw [← hs2_eq]; exact hs2_lt
            have hlt_tot : cpxOffset C2 ((cpxDecode C2 i).1 + 1) + l < cpxTotal C2 := by
              have hle := cpxOffset_mono C2 hs2'
              unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
            have hd := cpxDecode_encode C2 hs2' hl'
            change F.mul (if _ then _ else F.zero) (if _ then _ else F.zero) = _
            rw [if_pos ⟨hi, hlt_tot, by rw [hd]⟩,
                if_pos ⟨hlt_tot, hj, by rw [hd]; exact hdn⟩, hd]
            simp only [hdn]; rfl
          · have hd0 : C2.dim (n - 1) = 0 := by omega
            rw [hd0]
            change matSum F (cpxSpan C2) _ = F.zero
            exact matSum_zero F (cpxSpan C2) _ (fun s hs =>
              matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
                have hd := cpxDecode_encode C2 hs hl
                by_cases heq : degAt C2 s = n - 1
                · rw [heq, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
                · have hc : ¬ (cpxOffset C2 s + l < cpxTotal C2 ∧ j < cpxTotal C1 ∧
                      degAt C2 (cpxDecode C2 (cpxOffset C2 s + l)).1 = degAt C1 (cpxDecode C1 j).1 - 1) := by
                    rw [hd]; intro ⟨_, _, he⟩; exact heq he
                  change F.mul _ (if _ then _ else F.zero) = F.zero
                  rw [if_neg hc, f_mul_zero]))
        have hR : matSum F (cpxSpan C1) (fun s => matSum F (C1.dim (degAt C1 s)) (fun l =>
            F.mul (hTw.mat i (cpxOffset C1 s + l))
                  ((boundedToTwisted F C1).delta (cpxOffset C1 s + l) j))) =
            matSum F (C1.dim (n + 1)) (fun l => F.mul (h (n + 1) (cpxDecode C2 i).2 l) (C1.d n l (cpxDecode C1 j).2)) := by
          by_cases hdim1 : 0 < C1.dim (n + 1)
          · rcases degAt_in_range C1 (n + 1) hdim1 with ⟨_, _, hs1_lt, hs1_deg⟩
            have hs1_eq : (C1.hi - (n + 1)).toNat + 1 = (cpxDecode C1 j).1 := by
              dsimp only [n] at hs1_deg ⊢; unfold degAt at hs1_deg ⊢; omega
            rw [matSum_single F (cpxSpan C1) (C1.hi - (n + 1)).toNat hs1_lt _
              (fun s hs hne => matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
                have hd := cpxDecode_encode C1 hs hl
                have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ j < cpxTotal C1 ∧
                    (cpxDecode C1 j).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
                  rw [hd]; intro ⟨_, _, he⟩; exact hne (by omega)
                change F.mul _ (if _ then _ else F.zero) = F.zero
                rw [if_neg hc, f_mul_zero]))]
            rw [hs1_deg]
            refine matSum_congr F (C1.dim (n + 1)) _ _ (fun l hl => ?_)
            have hl' : l < C1.dim (degAt C1 (C1.hi - (n + 1)).toNat) := by rw [hs1_deg]; exact hl
            have hlt_tot : cpxOffset C1 (C1.hi - (n + 1)).toNat + l < cpxTotal C1 := by
              have hle := cpxOffset_mono C1 hs1_lt
              unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
            have hd := cpxDecode_encode C1 hs1_lt hl'
            change F.mul (if _ then _ else F.zero) (if _ then _ else F.zero) = _
            rw [if_pos ⟨hi, hlt_tot, by rw [hd, hs1_deg]; omega⟩,
                if_pos ⟨hlt_tot, hj, by rw [hd]; exact hs1_eq.symm⟩, hd]
            simp only [hs1_deg]; rfl
          · have hd0 : C1.dim (n + 1) = 0 := by omega
            rw [hd0]
            change matSum F (cpxSpan C1) _ = F.zero
            exact matSum_zero F (cpxSpan C1) _ (fun s hs =>
              matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
                have hd := cpxDecode_encode C1 hs hl
                by_cases heq : degAt C1 s = n + 1
                · rw [heq, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
                · have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C1 s + l < cpxTotal C1 ∧
                      degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 (cpxOffset C1 s + l)).1 - 1) := by
                    rw [hd]; intro ⟨_, _, he⟩; dsimp only at he; exact heq (by omega)
                  change F.mul (if _ then _ else F.zero) _ = F.zero
                  rw [if_neg hc, f_zero_mul]))
        rw [hL, hR]
        change fSub F (if _ then _ else F.zero) (if _ then _ else F.zero) = _
        rw [if_pos ⟨hi, hj, hdeg⟩, if_pos ⟨hi, hj, hdeg⟩]
        exact hhom n (cpxDecode C2 i).2 (cpxDecode C1 j).2 (by rw [← hdeg]; exact hli) hlj
      · have hL : matSum F (cpxSpan C2) (fun s => matSum F (C2.dim (degAt C2 s)) (fun l =>
            F.mul ((boundedToTwisted F C2).delta i (cpxOffset C2 s + l))
                  (hTw.mat (cpxOffset C2 s + l) j))) = F.zero := by
          exact matSum_zero F (cpxSpan C2) _ (fun s hs =>
            matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
              have hd := cpxDecode_encode C2 hs hl
              by_cases h1 : s = (cpxDecode C2 i).1 + 1
              · have hc : ¬ (cpxOffset C2 s + l < cpxTotal C2 ∧ j < cpxTotal C1 ∧
                    degAt C2 (cpxDecode C2 (cpxOffset C2 s + l)).1 = degAt C1 (cpxDecode C1 j).1 - 1) := by
                  rw [hd]; intro ⟨_, _, he⟩; dsimp only [n] at hdeg; dsimp only at he; unfold degAt at he hdeg; omega
                change F.mul _ (if _ then _ else F.zero) = F.zero
                rw [if_neg hc, f_mul_zero]
              · have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                    (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 i).1 + 1) := by
                  rw [hd]; intro ⟨_, _, he⟩; exact h1 he
                change F.mul (if _ then _ else F.zero) _ = F.zero
                rw [if_neg hc, f_zero_mul]))
        have hR : matSum F (cpxSpan C1) (fun s => matSum F (C1.dim (degAt C1 s)) (fun l =>
            F.mul (hTw.mat i (cpxOffset C1 s + l))
                  ((boundedToTwisted F C1).delta (cpxOffset C1 s + l) j))) = F.zero := by
          exact matSum_zero F (cpxSpan C1) _ (fun s hs =>
            matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
              have hd := cpxDecode_encode C1 hs hl
              by_cases h1 : (cpxDecode C1 j).1 = s + 1
              · have hc : ¬ (i < cpxTotal C2 ∧ cpxOffset C1 s + l < cpxTotal C1 ∧
                    degAt C2 (cpxDecode C2 i).1 = degAt C1 (cpxDecode C1 (cpxOffset C1 s + l)).1 - 1) := by
                  rw [hd]; intro ⟨_, _, he⟩; dsimp only [n] at hdeg; dsimp only at he; unfold degAt at he hdeg; omega
                change F.mul (if _ then _ else F.zero) _ = F.zero
                rw [if_neg hc, f_zero_mul]
              · have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ j < cpxTotal C1 ∧
                    (cpxDecode C1 j).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
                  rw [hd]; intro ⟨_, _, he⟩; exact h1 he
                change F.mul _ (if _ then _ else F.zero) = F.zero
                rw [if_neg hc, f_mul_zero]))
        rw [hL, hR, F.zero_add]
        change fSub F (if _ then _ else F.zero) (if _ then _ else F.zero) = F.zero
        rw [if_neg (fun ⟨_, _, he⟩ => hdeg he), if_neg (fun ⟨_, _, he⟩ => hdeg he)]
        exact (f_sub_eq_zero_iff F F.zero F.zero).mpr rfl
    · rintro ⟨hTw, hhom⟩
      let h : Int → Nat → Nat → K := fun n i j =>
        if i < C2.dim (n - 1) ∧ j < C1.dim n then
          hTw.mat (cpxOffset C2 (C2.hi - (n - 1)).toNat + i) (cpxOffset C1 (C1.hi - n).toNat + j)
        else F.zero
      refine ⟨h, fun n i j hbd => by unfold h; rw [if_neg (by omega)], fun n i j hi hj => ?_⟩
      rcases degAt_in_range C2 n (by omega) with ⟨_, _, hs2_lt, hs2_deg⟩
      rcases degAt_in_range C1 n (by omega) with ⟨_, _, hs1_lt, hs1_deg⟩
      let idxI : Nat := cpxOffset C2 (C2.hi - n).toNat + i
      let idxJ : Nat := cpxOffset C1 (C1.hi - n).toNat + j
      have hI_lt : idxI < cpxTotal C2 := by
        have hle := cpxOffset_mono C2 hs2_lt
        unfold cpxTotal; rw [cpxOffset_succ] at hle; rw [hs2_deg] at hle; omega
      have hJ_lt : idxJ < cpxTotal C1 := by
        have hle := cpxOffset_mono C1 hs1_lt
        unfold cpxTotal; rw [cpxOffset_succ] at hle; rw [hs1_deg] at hle; omega
      have hdI : cpxDecode C2 idxI = ((C2.hi - n).toNat, i) :=
        cpxDecode_encode C2 hs2_lt (by rw [hs2_deg]; exact hi)
      have hdJ : cpxDecode C1 idxJ = ((C1.hi - n).toNat, j) :=
        cpxDecode_encode C1 hs1_lt (by rw [hs1_deg]; exact hj)
      have htw := hhom idxI idxJ hI_lt hJ_lt
      unfold twDiffMat at htw
      rw [signTwist_neg_one] at htw
      change fSub F (if _ then _ else F.zero) (if _ then _ else F.zero) =
        F.add (matSum F (cpxTotal C2) _) (F.neg (F.neg (matSum F (cpxTotal C1) _))) at htw
      rw [if_pos ⟨hI_lt, hJ_lt, by rw [hdI, hdJ, hs2_deg, hs1_deg]⟩,
          if_pos ⟨hI_lt, hJ_lt, by rw [hdI, hdJ, hs2_deg, hs1_deg]⟩,
          hdI, hdJ, f_neg_neg] at htw
      simp only [hs1_deg] at htw
      unfold cpxTotal at htw
      rw [matSum_cpxOffset, matSum_cpxOffset] at htw
      have hL : matSum F (cpxSpan C2) (fun s => matSum F (C2.dim (degAt C2 s)) (fun l =>
          F.mul ((boundedToTwisted F C2).delta idxI (cpxOffset C2 s + l))
                (hTw.mat (cpxOffset C2 s + l) idxJ))) =
          matSum F (C2.dim (n - 1)) (fun l => F.mul (C2.d (n - 1) i l) (h n l j)) := by
        by_cases hdim2 : 0 < C2.dim (n - 1)
        · rcases degAt_in_range C2 (n - 1) hdim2 with ⟨_, _, hs2m_lt, hs2m_deg⟩
          have hs_eq : (C2.hi - (n - 1)).toNat = (C2.hi - n).toNat + 1 := by
            unfold degAt at hs2_deg hs2m_deg; omega
          rw [matSum_single F (cpxSpan C2) (C2.hi - (n - 1)).toNat hs2m_lt _
            (fun s hs hne => matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
              have hd := cpxDecode_encode C2 hs hl
              have hc : ¬ (idxI < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                  (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 idxI).1 + 1) := by
                rw [hd, hdI]; intro ⟨_, _, he⟩; exact hne (by omega)
              change F.mul (if _ then _ else F.zero) _ = F.zero
              rw [if_neg hc, f_zero_mul]))]
          rw [hs2m_deg]
          refine matSum_congr F (C2.dim (n - 1)) _ _ (fun l hl => ?_)
          have hl' : l < C2.dim (degAt C2 (C2.hi - (n - 1)).toNat) := by rw [hs2m_deg]; exact hl
          have hlt_tot : cpxOffset C2 (C2.hi - (n - 1)).toNat + l < cpxTotal C2 := by
            have hle := cpxOffset_mono C2 hs2m_lt
            unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
          have hd := cpxDecode_encode C2 hs2m_lt hl'
          change F.mul (if _ then _ else F.zero) _ = _
          rw [if_pos ⟨hI_lt, hlt_tot, by rw [hd, hdI]; exact hs_eq⟩, hd, hdI]
          unfold h
          rw [if_pos ⟨hl, hj⟩]
          simp only [hs2m_deg]; rfl
        · have hd0 : C2.dim (n - 1) = 0 := by omega
          rw [hd0]
          change matSum F (cpxSpan C2) _ = F.zero
          exact matSum_zero F (cpxSpan C2) _ (fun s hs =>
            matSum_zero F (C2.dim (degAt C2 s)) _ (fun l hl => by
              have hd := cpxDecode_encode C2 hs hl
              by_cases heq : s = (C2.hi - n).toNat + 1
              · have hdn : degAt C2 s = n - 1 := by unfold degAt at hs2_deg ⊢; omega
                rw [hdn, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
              · have hc : ¬ (idxI < cpxTotal C2 ∧ cpxOffset C2 s + l < cpxTotal C2 ∧
                    (cpxDecode C2 (cpxOffset C2 s + l)).1 = (cpxDecode C2 idxI).1 + 1) := by
                  rw [hd, hdI]; intro ⟨_, _, he⟩; exact heq he
                change F.mul (if _ then _ else F.zero) _ = F.zero
                rw [if_neg hc, f_zero_mul]))
      have hR : matSum F (cpxSpan C1) (fun s => matSum F (C1.dim (degAt C1 s)) (fun l =>
          F.mul (hTw.mat idxI (cpxOffset C1 s + l))
                ((boundedToTwisted F C1).delta (cpxOffset C1 s + l) idxJ))) =
          matSum F (C1.dim (n + 1)) (fun l => F.mul (h (n + 1) i l) (C1.d n l j)) := by
        by_cases hdim1 : 0 < C1.dim (n + 1)
        · rcases degAt_in_range C1 (n + 1) hdim1 with ⟨_, _, hs1p_lt, hs1p_deg⟩
          have hs_eq : (C1.hi - n).toNat = (C1.hi - (n + 1)).toNat + 1 := by
            unfold degAt at hs1_deg hs1p_deg; omega
          rw [matSum_single F (cpxSpan C1) (C1.hi - (n + 1)).toNat hs1p_lt _
            (fun s hs hne => matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
              have hd := cpxDecode_encode C1 hs hl
              have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ idxJ < cpxTotal C1 ∧
                  (cpxDecode C1 idxJ).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
                rw [hd, hdJ]; intro ⟨_, _, he⟩; exact hne (by omega)
              change F.mul _ (if _ then _ else F.zero) = F.zero
              rw [if_neg hc, f_mul_zero]))]
          rw [hs1p_deg]
          refine matSum_congr F (C1.dim (n + 1)) _ _ (fun l hl => ?_)
          have hl' : l < C1.dim (degAt C1 (C1.hi - (n + 1)).toNat) := by rw [hs1p_deg]; exact hl
          have hlt_tot : cpxOffset C1 (C1.hi - (n + 1)).toNat + l < cpxTotal C1 := by
            have hle := cpxOffset_mono C1 hs1p_lt
            unfold cpxTotal; rw [cpxOffset_succ] at hle; omega
          have hd := cpxDecode_encode C1 hs1p_lt hl'
          change F.mul _ (if _ then _ else F.zero) = _
          rw [if_pos ⟨hlt_tot, hJ_lt, by rw [hd, hdJ]; exact hs_eq⟩, hd, hdJ]
          unfold h
          have hnm : n + 1 - 1 = n := by omega
          rw [hnm, if_pos ⟨hi, hl⟩]
          simp only [hs1_deg]; rfl
        · have hd0 : C1.dim (n + 1) = 0 := by omega
          rw [hd0]
          change matSum F (cpxSpan C1) _ = F.zero
          exact matSum_zero F (cpxSpan C1) _ (fun s hs =>
            matSum_zero F (C1.dim (degAt C1 s)) _ (fun l hl => by
              have hd := cpxDecode_encode C1 hs hl
              by_cases heq : (C1.hi - n).toNat = s + 1
              · have hdn : degAt C1 s = n + 1 := by unfold degAt at hs1_deg ⊢; omega
                rw [hdn, hd0] at hl; exact absurd hl (Nat.not_lt_zero _)
              · have hc : ¬ (cpxOffset C1 s + l < cpxTotal C1 ∧ idxJ < cpxTotal C1 ∧
                    (cpxDecode C1 idxJ).1 = (cpxDecode C1 (cpxOffset C1 s + l)).1 + 1) := by
                  rw [hd, hdJ]; intro ⟨_, _, he⟩; exact heq he
                change F.mul _ (if _ then _ else F.zero) = F.zero
                rw [if_neg hc, f_mul_zero]))
      rw [← hL, ← hR]
      exact htw

/-! ## Section 4: Part 3 — Dual Numbers `Perf(A) != D^b(mod-A)` -/

private theorem part3_dual_numbers (K : Type) (F : BaseField K) :
    dualMul F (F.zero, F.one) (F.zero, F.one) = (F.zero, F.zero) ∧
    (∀ h : K, F.one ≠ simpleResCoboundary F h) ∧
    (∀ (P : FreeDualCpx F) (m : Int), -P.lo < m →
      ∀ (φ : FreeToSimpleMap F P m) (i : Fin (P.rank (-m))), φ i = F.zero) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dualMul
    simp only [f_zero_mul, f_mul_zero, F.zero_add]
  · intro h heq
    unfold simpleResCoboundary at heq
    rw [f_zero_mul] at heq
    exact F.one_ne_zero heq
  · intro P m hm _ i
    have h0 : P.rank (-m) = 0 := P.bounded (-m) (Or.inl (by omega))
    have hlt := i.isLt
    omega

/-! ## Section 5: Part 4 — `Z/2`-Periodicity Obstruction -/

private theorem part4_periodicity_obstruction (K : Type) (F : BaseField K) :
    (∀ X : PeriodicCpx F, shiftPeriodic F (shiftPeriodic F X) = X) ∧
    (∀ m : Int, ∃ f : PeriodicMap F (pointPeriodic F) (shiftPeriodicInt F (2 * m) (pointPeriodic F)),
      ¬ PeriodicHomotopic F f (zeroPeriodicMap F _ _)) ∧
    (∀ (X Y : BoundedCpx F), ∃ N : Nat, ∀ n : Int,
      (n > (N : Int) ∨ n < -(N : Int)) →
      ∀ f : ChainMap F X (shiftBounded F n Y),
        ChainHomotopic F f (zeroChainMap F X (shiftBounded F n Y))) ∧
    (¬ ∃ Phi : PeriodicCpx F → BoundedCpx F,
      (∀ (X : PeriodicCpx F) (m : Int),
        Phi (shiftPeriodicInt F (2 * m) X) = shiftBounded F (2 * m) (Phi X)) ∧
      (∀ (X Y : PeriodicCpx F),
        (∃ f : PeriodicMap F X Y, ¬ PeriodicHomotopic F f (zeroPeriodicMap F X Y)) →
        ∃ g : ChainMap F (Phi X) (Phi Y), ¬ ChainHomotopic F g (zeroChainMap F (Phi X) (Phi Y)))) := by
  have hshift2 : ∀ X : PeriodicCpx F, shiftPeriodic F (shiftPeriodic F X) = X := by
    intro X
    cases X with
    | mk d0 d1 diff0 diff1 s0 s1 c01 c10 =>
      unfold shiftPeriodic
      simp only
      congr 1
      · funext i j; exact f_neg_neg F (diff0 i j)
      · funext i j; exact f_neg_neg F (diff1 i j)
  have hpoint : ∀ m : Int, ∃ f : PeriodicMap F (pointPeriodic F) (shiftPeriodicInt F (2 * m) (pointPeriodic F)),
      ¬ PeriodicHomotopic F f (zeroPeriodicMap F _ _) := by
    intro m
    have heven : shiftPeriodicInt F (2 * m) (pointPeriodic F) = pointPeriodic F := by
      unfold shiftPeriodicInt
      rw [if_pos (by omega)]
    rw [heven]
    let idPt : PeriodicMap F (pointPeriodic F) (pointPeriodic F) := {
      f0 := fun i j => if i = 0 ∧ j = 0 then F.one else F.zero
      f1 := fun _ _ => F.zero
      supp0 := fun i j h => by
        change (1 ≤ i ∨ 1 ≤ j) at h
        rw [if_neg (by omega)]
      supp1 := fun _ _ _ => rfl
      comm0 := fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)
      comm1 := fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)
    }
    refine ⟨idPt, ?_⟩
    rintro ⟨h0, h1, hhom0, _⟩
    have h00 := hhom0 0 0 Nat.zero_lt_one Nat.zero_lt_one
    change fSub F (if (0 : Nat) = 0 ∧ (0 : Nat) = 0 then F.one else F.zero) F.zero =
      F.add F.zero F.zero at h00
    rw [if_pos ⟨rfl, rfl⟩] at h00
    unfold fSub at h00
    rw [f_neg_zero, f_add_zero, F.zero_add] at h00
    exact F.one_ne_zero h00
  have hvanish : ∀ (X Y : BoundedCpx F), ∃ N : Nat, ∀ n : Int,
      (n > (N : Int) ∨ n < -(N : Int)) →
      ∀ f : ChainMap F X (shiftBounded F n Y),
        ChainHomotopic F f (zeroChainMap F X (shiftBounded F n Y)) := by
    intro X Y
    let N : Nat := X.lo.natAbs + X.hi.natAbs + Y.lo.natAbs + Y.hi.natAbs + 1
    refine ⟨N, fun n hn f => ?_⟩
    refine ⟨fun _ _ _ => F.zero, fun _ _ _ _ => rfl, fun k i j hi hj => ?_⟩
    have hx_lo : X.lo ≤ k := by
      by_cases hlt : k < X.lo
      · have h0 := X.bounded k (Or.inl hlt); omega
      · omega
    have hx_hi : k ≤ X.hi := by
      by_cases hgt : X.hi < k
      · have h0 := X.bounded k (Or.inr hgt); omega
      · omega
    have hy_lo : Y.lo ≤ k + n := by
      by_cases hlt : k + n < Y.lo
      · have h0 := Y.bounded (k + n) (Or.inl hlt)
        change i < Y.dim (k + n) at hi; omega
      · omega
    have hy_hi : k + n ≤ Y.hi := by
      by_cases hgt : Y.hi < k + n
      · have h0 := Y.bounded (k + n) (Or.inr hgt)
        change i < Y.dim (k + n) at hi; omega
      · omega
    omega
  have hno_embed : ¬ ∃ Phi : PeriodicCpx F → BoundedCpx F,
      (∀ (X : PeriodicCpx F) (m : Int),
        Phi (shiftPeriodicInt F (2 * m) X) = shiftBounded F (2 * m) (Phi X)) ∧
      (∀ (X Y : PeriodicCpx F),
        (∃ f : PeriodicMap F X Y, ¬ PeriodicHomotopic F f (zeroPeriodicMap F X Y)) →
        ∃ g : ChainMap F (Phi X) (Phi Y), ¬ ChainHomotopic F g (zeroChainMap F (Phi X) (Phi Y))) := by
    rintro ⟨Phi, hshift, hhom⟩
    rcases hvanish (Phi (pointPeriodic F)) (Phi (pointPeriodic F)) with ⟨N, hN⟩
    let m : Int := (N : Int) + 1
    have hgt : 2 * m > (N : Int) := by omega
    have hne := hhom (pointPeriodic F) (shiftPeriodicInt F (2 * m) (pointPeriodic F)) (hpoint m)
    rw [hshift (pointPeriodic F) m] at hne
    rcases hne with ⟨g, hg⟩
    exact hg (hN (2 * m) (Or.inl hgt) g)
  exact ⟨hshift2, hpoint, hvanish, hno_embed⟩

/-! ## Section 6: Part 5 — Constructive `BaseField (Fin 2)` Witness -/

private def f2Field : BaseField (Fin 2) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg a := a
  mul a b := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide

/-! ## Section 7: Main Solution Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_146936.main :=
  ⟨part1_twDiff_sq_zero,
   part2_bondal_kapranov,
   part3_dual_numbers,
   part4_periodicity_obstruction,
   ⟨Fin 2, ⟨f2Field⟩⟩⟩
