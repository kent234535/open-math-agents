import OMAStatements.S_mo_182581

/-!
# Proof of MathOverflow 182581: $G$-Equivariant Coherent Sheaves on Bott–Samelson Resolutions

Complete first-principles proof of all four pillars of `OMA.S_mo_182581.main`.
-/

namespace OMA.S_mo_182581

/-! ### Section 1: Pillar 1 — 0-Hecke / Demazure Monoid on `WeylS3` -/

private theorem demazureLeftStep_mul (s : SimpleRefl) (x y : WeylS3) :
    demazureLeftStep s (demazureMul x y) = demazureMul (demazureLeftStep s x) y := by
  cases s <;> cases x <;> cases y <;> rfl

private theorem demazureProd_append (w1 w2 : List SimpleRefl) :
    demazureProd (w1 ++ w2) = demazureMul (demazureProd w1) (demazureProd w2) := by
  induction w1 with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.cons_append, demazureProd, ih, demazureLeftStep_mul]

private theorem demazureProd_idem (s : SimpleRefl) :
    demazureProd [s, s] = demazureProd [s] := by
  cases s <;> rfl

private theorem len_mul_refl_le (s : SimpleRefl) (w : WeylS3) :
    (WeylS3.mul s.toWeyl w).len ≤ w.len + 1 := by
  cases s <;> cases w <;> decide

private theorem len_wordProd_le (word : List SimpleRefl) :
    (wordProd word).len ≤ word.length := by
  induction word with
  | nil => decide
  | cons s rest ih =>
      dsimp only [wordProd, List.length]
      have h1 := len_mul_refl_le s (wordProd rest)
      omega

private theorem demazureProd_reduced (word : List SimpleRefl)
    (h : word.length = (wordProd word).len) :
    demazureProd word = wordProd word := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [List.length, wordProd] at h
      have hle1 := len_mul_refl_le s (wordProd rest)
      have hle2 := len_wordProd_le rest
      have hrest : rest.length = (wordProd rest).len := by omega
      have hlt : (wordProd rest).len < (WeylS3.mul s.toWeyl (wordProd rest)).len := by omega
      dsimp only [demazureProd, demazureLeftStep, wordProd]
      rw [ih hrest, if_pos hlt]

/-! ### Section 2: `sumRange` / `sumInterval` and `Series3` Utilities -/

private theorem sumRange_congr (n : Nat) {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumRange_zero_fun (n : Nat) :
    sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [sumRange]
      rw [ih]
      rfl

private theorem sumRange_eq_zero (n : Nat) {f : Nat → Int} (h : ∀ k, k < n → f k = 0) :
    sumRange n f = 0 := by
  rw [sumRange_congr n h, sumRange_zero_fun]

private theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [sumRange]
      rw [ih]
      omega

private theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun k => f k - g k) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [sumRange]
      rw [ih]
      omega

private theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

private theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

private theorem sumRange_succ_front (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
      dsimp only [sumRange]
      omega
  | succ k ih =>
      rw [sumRange_succ (k + 1) f, ih, sumRange_succ k (fun i => f (i + 1))]
      omega

private theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp only [sumRange]
      exact (sumRange_zero_fun n).symm
  | succ k ih =>
      dsimp only [sumRange]
      rw [ih, ← sumRange_add]

private theorem sumInterval_self (n : Nat) (f : Nat → Int) :
    sumInterval n n f = f n := by
  dsimp only [sumInterval]
  have h : n + 1 - n = 1 := by omega
  rw [h]
  dsimp only [sumRange]
  have h0 : n + 0 = n := Nat.add_zero n
  rw [h0]
  omega

private theorem sumInterval_succ_front {lo hi : Nat} (h : lo ≤ hi) (f : Nat → Int) :
    sumInterval lo hi f = f lo + sumInterval (lo + 1) hi f := by
  dsimp only [sumInterval]
  have hlen : hi + 1 - lo = (hi + 1 - (lo + 1)) + 1 := by omega
  rw [hlen, sumRange_succ_front]
  have h0 : lo + 0 = lo := Nat.add_zero lo
  rw [h0]
  congr 1
  apply sumRange_congr
  intro k _
  have hk : lo + (k + 1) = (lo + 1) + k := by omega
  rw [hk]

/-! ### Section 3: Pillar 2 — Exact Polynomial Demazure Operators on `Series3` -/

private theorem mulSub12_demazureOp_s1 (p : Series3) :
    mulSub12 (demazureOp .s1 p) = subSeries (mulT1 p) (mulT2 (reflAct .s1 p)) := by
  funext a b c
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
          dsimp only [mulSub12, subSeries, mulT1, mulT2, reflAct, demazureOp]
          have hmin : Nat.min 0 b' = 0 := Nat.min_eq_left (Nat.zero_le b')
          have hmax : Nat.max 0 b' = b' := Nat.max_eq_right (Nat.zero_le b')
          have hsum : 0 + b' = b' := Nat.zero_add b'
          rw [hmin, hmax, hsum, sumInterval_self]
          dsimp only [sumRange]
          have hsub : b' - b' = 0 := Nat.sub_self b'
          rw [hsub]
          omega
  | succ a' =>
      cases b with
      | zero =>
          dsimp only [mulSub12, subSeries, mulT1, mulT2, reflAct, demazureOp]
          have hmin : Nat.min a' 0 = 0 := Nat.min_eq_right (Nat.zero_le a')
          have hmax : Nat.max a' 0 = a' := Nat.max_eq_left (Nat.zero_le a')
          have hsum : a' + 0 = a' := Nat.add_zero a'
          rw [hmin, hmax, hsum, sumInterval_self]
          dsimp only [sumRange]
          have hsub : a' - a' = 0 := Nat.sub_self a'
          rw [hsub]
          omega
      | succ b' =>
          dsimp only [mulSub12, subSeries, mulT1, mulT2, reflAct, demazureOp]
          have htot : a' + (b' + 1) = (a' + 1) + b' := by omega
          rw [htot]
          by_cases hlt : a' < b'
          · have hm1 : Nat.min a' (b' + 1) = a' := Nat.min_eq_left (by omega)
            have hM1 : Nat.max a' (b' + 1) = b' + 1 := Nat.max_eq_right (by omega)
            have hm2 : Nat.min (a' + 1) b' = a' + 1 := Nat.min_eq_left (by omega)
            have hM2 : Nat.max (a' + 1) b' = b' := Nat.max_eq_right (by omega)
            rw [hm1, hM1, hm2, hM2]
            have hI : sumInterval b' ((a' + 1) + b') (fun r => p r ((a' + 1) + b' - r) c) =
                p b' ((a' + 1) + b' - b') c +
                sumInterval (b' + 1) ((a' + 1) + b') (fun r => p r ((a' + 1) + b' - r) c) :=
              sumInterval_succ_front (by omega) (fun r => p r ((a' + 1) + b' - r) c)
            rw [hI]
            dsimp only [sumRange]
            have h1 : (a' + 1) + b' - b' = a' + 1 := by omega
            have h2 : (a' + 1) + b' - a' = b' + 1 := by omega
            rw [h1, h2]
            omega
          · by_cases heq : a' = b'
            · subst heq
              have hm1 : Nat.min a' (a' + 1) = a' := Nat.min_eq_left (by omega)
              have hM1 : Nat.max a' (a' + 1) = a' + 1 := Nat.max_eq_right (by omega)
              have hm2 : Nat.min (a' + 1) a' = a' := Nat.min_eq_right (by omega)
              have hM2 : Nat.max (a' + 1) a' = a' + 1 := Nat.max_eq_left (by omega)
              rw [hm1, hM1, hm2, hM2]
              omega
            · have hm1 : Nat.min a' (b' + 1) = b' + 1 := Nat.min_eq_right (by omega)
              have hM1 : Nat.max a' (b' + 1) = a' := Nat.max_eq_left (by omega)
              have hm2 : Nat.min (a' + 1) b' = b' := Nat.min_eq_right (by omega)
              have hM2 : Nat.max (a' + 1) b' = a' + 1 := Nat.max_eq_left (by omega)
              rw [hm1, hM1, hm2, hM2]
              have hI : sumInterval a' ((a' + 1) + b') (fun r => p r ((a' + 1) + b' - r) c) =
                  p a' ((a' + 1) + b' - a') c +
                  sumInterval (a' + 1) ((a' + 1) + b') (fun r => p r ((a' + 1) + b' - r) c) :=
                sumInterval_succ_front (by omega) (fun r => p r ((a' + 1) + b' - r) c)
              rw [hI]
              dsimp only [sumRange]
              have h1 : (a' + 1) + b' - a' = b' + 1 := by omega
              have h2 : (a' + 1) + b' - b' = a' + 1 := by omega
              rw [h1, h2]
              omega

private theorem mulSub23_demazureOp_s2 (p : Series3) :
    mulSub23 (demazureOp .s2 p) = subSeries (mulT2 p) (mulT3 (reflAct .s2 p)) := by
  funext a b c
  cases b with
  | zero =>
      cases c with
      | zero => rfl
      | succ c' =>
          dsimp only [mulSub23, subSeries, mulT2, mulT3, reflAct, demazureOp]
          have hmin : Nat.min 0 c' = 0 := Nat.min_eq_left (Nat.zero_le c')
          have hmax : Nat.max 0 c' = c' := Nat.max_eq_right (Nat.zero_le c')
          have hsum : 0 + c' = c' := Nat.zero_add c'
          rw [hmin, hmax, hsum, sumInterval_self]
          dsimp only [sumRange]
          have hsub : c' - c' = 0 := Nat.sub_self c'
          rw [hsub]
          omega
  | succ b' =>
      cases c with
      | zero =>
          dsimp only [mulSub23, subSeries, mulT2, mulT3, reflAct, demazureOp]
          have hmin : Nat.min b' 0 = 0 := Nat.min_eq_right (Nat.zero_le b')
          have hmax : Nat.max b' 0 = b' := Nat.max_eq_left (Nat.zero_le b')
          have hsum : b' + 0 = b' := Nat.add_zero b'
          rw [hmin, hmax, hsum, sumInterval_self]
          dsimp only [sumRange]
          have hsub : b' - b' = 0 := Nat.sub_self b'
          rw [hsub]
          omega
      | succ c' =>
          dsimp only [mulSub23, subSeries, mulT2, mulT3, reflAct, demazureOp]
          have htot : b' + (c' + 1) = (b' + 1) + c' := by omega
          rw [htot]
          by_cases hlt : b' < c'
          · have hm1 : Nat.min b' (c' + 1) = b' := Nat.min_eq_left (by omega)
            have hM1 : Nat.max b' (c' + 1) = c' + 1 := Nat.max_eq_right (by omega)
            have hm2 : Nat.min (b' + 1) c' = b' + 1 := Nat.min_eq_left (by omega)
            have hM2 : Nat.max (b' + 1) c' = c' := Nat.max_eq_right (by omega)
            rw [hm1, hM1, hm2, hM2]
            have hI : sumInterval c' ((b' + 1) + c') (fun r => p a r ((b' + 1) + c' - r)) =
                p a c' ((b' + 1) + c' - c') +
                sumInterval (c' + 1) ((b' + 1) + c') (fun r => p a r ((b' + 1) + c' - r)) :=
              sumInterval_succ_front (by omega) (fun r => p a r ((b' + 1) + c' - r))
            rw [hI]
            dsimp only [sumRange]
            have h1 : (b' + 1) + c' - c' = b' + 1 := by omega
            have h2 : (b' + 1) + c' - b' = c' + 1 := by omega
            rw [h1, h2]
            omega
          · by_cases heq : b' = c'
            · subst heq
              have hm1 : Nat.min b' (b' + 1) = b' := Nat.min_eq_left (by omega)
              have hM1 : Nat.max b' (b' + 1) = b' + 1 := Nat.max_eq_right (by omega)
              have hm2 : Nat.min (b' + 1) b' = b' := Nat.min_eq_right (by omega)
              have hM2 : Nat.max (b' + 1) b' = b' + 1 := Nat.max_eq_left (by omega)
              rw [hm1, hM1, hm2, hM2]
              omega
            · have hm1 : Nat.min b' (c' + 1) = c' + 1 := Nat.min_eq_right (by omega)
              have hM1 : Nat.max b' (c' + 1) = b' := Nat.max_eq_left (by omega)
              have hm2 : Nat.min (b' + 1) c' = c' := Nat.min_eq_right (by omega)
              have hM2 : Nat.max (b' + 1) c' = b' + 1 := Nat.max_eq_left (by omega)
              rw [hm1, hM1, hm2, hM2]
              have hI : sumInterval b' ((b' + 1) + c') (fun r => p a r ((b' + 1) + c' - r)) =
                  p a b' ((b' + 1) + c' - b') +
                  sumInterval (b' + 1) ((b' + 1) + c') (fun r => p a r ((b' + 1) + c' - r)) :=
                sumInterval_succ_front (by omega) (fun r => p a r ((b' + 1) + c' - r))
              rw [hI]
              dsimp only [sumRange]
              have h1 : (b' + 1) + c' - b' = c' + 1 := by omega
              have h2 : (b' + 1) + c' - c' = b' + 1 := by omega
              rw [h1, h2]
              omega

private def mulSub13 (p : Series3) : Series3 :=
  subSeries (mulT1 p) (mulT3 p)

private theorem mulSub12_inj {p q : Series3} (h : mulSub12 p = mulSub12 q) : p = q := by
  have hpt : ∀ b a c, p a b c = q a b c := by
    intro b
    induction b with
    | zero =>
        intro a c
        have h1 := congrFun (congrFun (congrFun h (a + 1)) 0) c
        dsimp only [mulSub12, subSeries, mulT1, mulT2] at h1
        omega
    | succ b' ih =>
        intro a c
        have h1 := congrFun (congrFun (congrFun h (a + 1)) (b' + 1)) c
        dsimp only [mulSub12, subSeries, mulT1, mulT2] at h1
        have h2 := ih (a + 1) c
        omega
  funext a b c
  exact hpt b a c

private theorem mulSub23_inj {p q : Series3} (h : mulSub23 p = mulSub23 q) : p = q := by
  have hpt : ∀ c a b, p a b c = q a b c := by
    intro c
    induction c with
    | zero =>
        intro a b
        have h1 := congrFun (congrFun (congrFun h a) (b + 1)) 0
        dsimp only [mulSub23, subSeries, mulT2, mulT3] at h1
        omega
    | succ c' ih =>
        intro a b
        have h1 := congrFun (congrFun (congrFun h a) (b + 1)) (c' + 1)
        dsimp only [mulSub23, subSeries, mulT2, mulT3] at h1
        have h2 := ih a (b + 1)
        omega
  funext a b c
  exact hpt c a b

private theorem mulSub13_inj {p q : Series3} (h : mulSub13 p = mulSub13 q) : p = q := by
  have hpt : ∀ c a b, p a b c = q a b c := by
    intro c
    induction c with
    | zero =>
        intro a b
        have h1 := congrFun (congrFun (congrFun h (a + 1)) b) 0
        dsimp only [mulSub13, subSeries, mulT1, mulT3] at h1
        omega
    | succ c' ih =>
        intro a b
        have h1 := congrFun (congrFun (congrFun h (a + 1)) b) (c' + 1)
        dsimp only [mulSub13, subSeries, mulT1, mulT3] at h1
        have h2 := ih (a + 1) b
        omega
  funext a b c
  exact hpt c a b

private theorem reflAct_demazureOp_self (s : SimpleRefl) (p : Series3) :
    reflAct s (demazureOp s p) = demazureOp s p := by
  cases s with
  | s1 =>
      apply mulSub12_inj
      funext a b c
      have h1 := congrFun (congrFun (congrFun (mulSub12_demazureOp_s1 p) b) a) c
      have h2 := congrFun (congrFun (congrFun (mulSub12_demazureOp_s1 p) a) b) c
      dsimp only [mulSub12, subSeries, mulT1, mulT2, reflAct] at h1 h2 ⊢
      cases a <;> cases b <;> omega
  | s2 =>
      apply mulSub23_inj
      funext a b c
      have h1 := congrFun (congrFun (congrFun (mulSub23_demazureOp_s2 p) a) c) b
      have h2 := congrFun (congrFun (congrFun (mulSub23_demazureOp_s2 p) a) b) c
      dsimp only [mulSub23, subSeries, mulT2, mulT3, reflAct] at h1 h2 ⊢
      cases b <;> cases c <;> omega

private theorem demazureOp_idem (s : SimpleRefl) (p : Series3) :
    demazureOp s (demazureOp s p) = demazureOp s p := by
  cases s with
  | s1 =>
      apply mulSub12_inj
      rw [mulSub12_demazureOp_s1, reflAct_demazureOp_self]
      rfl
  | s2 =>
      apply mulSub23_inj
      rw [mulSub23_demazureOp_s2, reflAct_demazureOp_self]
      rfl

private def addSeries (p q : Series3) : Series3 :=
  fun a b c => p a b c + q a b c

private def mulDelta (p : Series3) : Series3 :=
  mulSub12 (mulSub23 (mulSub13 p))

private def weylAlt (p : Series3) : Series3 :=
  subSeries
    (addSeries
      (addSeries (mulT1 (mulT1 (mulT2 p))) (mulT2 (mulT2 (mulT3 (reflAct .s1 (reflAct .s2 p))))))
      (mulT3 (mulT3 (mulT1 (reflAct .s2 (reflAct .s1 p))))))
    (addSeries
      (addSeries (mulT2 (mulT2 (mulT1 (reflAct .s1 p)))) (mulT1 (mulT1 (mulT3 (reflAct .s2 p)))))
      (mulT3 (mulT3 (mulT2 (reflAct .s1 (reflAct .s2 (reflAct .s1 p)))))))

private theorem mulT1_add (p q : Series3) :
    mulT1 (addSeries p q) = addSeries (mulT1 p) (mulT1 q) := by
  funext a b c; cases a <;> rfl

private theorem mulT1_sub (p q : Series3) :
    mulT1 (subSeries p q) = subSeries (mulT1 p) (mulT1 q) := by
  funext a b c; cases a <;> rfl

private theorem mulT2_add (p q : Series3) :
    mulT2 (addSeries p q) = addSeries (mulT2 p) (mulT2 q) := by
  funext a b c; cases b <;> rfl

private theorem mulT2_sub (p q : Series3) :
    mulT2 (subSeries p q) = subSeries (mulT2 p) (mulT2 q) := by
  funext a b c; cases b <;> rfl

private theorem mulT3_add (p q : Series3) :
    mulT3 (addSeries p q) = addSeries (mulT3 p) (mulT3 q) := by
  funext a b c; cases c <;> rfl

private theorem mulT3_sub (p q : Series3) :
    mulT3 (subSeries p q) = subSeries (mulT3 p) (mulT3 q) := by
  funext a b c; cases c <;> rfl

private theorem mulT2_mulT1 (p : Series3) :
    mulT2 (mulT1 p) = mulT1 (mulT2 p) := by
  funext a b c; cases a <;> cases b <;> rfl

private theorem mulT3_mulT1 (p : Series3) :
    mulT3 (mulT1 p) = mulT1 (mulT3 p) := by
  funext a b c; cases a <;> cases c <;> rfl

private theorem mulT3_mulT2 (p : Series3) :
    mulT3 (mulT2 p) = mulT2 (mulT3 p) := by
  funext a b c; cases b <;> cases c <;> rfl

private theorem reflAct_sub (s : SimpleRefl) (p q : Series3) :
    reflAct s (subSeries p q) = subSeries (reflAct s p) (reflAct s q) := by
  funext a b c; cases s <;> rfl

private theorem reflAct_s1_mulT1 (p : Series3) :
    reflAct .s1 (mulT1 p) = mulT2 (reflAct .s1 p) := by
  funext a b c; cases b <;> rfl

private theorem reflAct_s1_mulT2 (p : Series3) :
    reflAct .s1 (mulT2 p) = mulT1 (reflAct .s1 p) := by
  funext a b c; cases a <;> rfl

private theorem reflAct_s1_mulT3 (p : Series3) :
    reflAct .s1 (mulT3 p) = mulT3 (reflAct .s1 p) := by
  funext a b c; cases c <;> rfl

private theorem reflAct_s2_mulT1 (p : Series3) :
    reflAct .s2 (mulT1 p) = mulT1 (reflAct .s2 p) := by
  funext a b c; cases a <;> rfl

private theorem reflAct_s2_mulT2 (p : Series3) :
    reflAct .s2 (mulT2 p) = mulT3 (reflAct .s2 p) := by
  funext a b c; cases c <;> rfl

private theorem reflAct_s2_mulT3 (p : Series3) :
    reflAct .s2 (mulT3 p) = mulT2 (reflAct .s2 p) := by
  funext a b c; cases b <;> rfl

private theorem reflAct_s1_s1 (p : Series3) :
    reflAct .s1 (reflAct .s1 p) = p := by
  funext a b c; rfl

private theorem reflAct_s2_s2 (p : Series3) :
    reflAct .s2 (reflAct .s2 p) = p := by
  funext a b c; rfl

private theorem reflAct_braid (p : Series3) :
    reflAct .s2 (reflAct .s1 (reflAct .s2 p)) = reflAct .s1 (reflAct .s2 (reflAct .s1 p)) := by
  funext a b c; rfl

private theorem mulDelta_comm_12_23 (p : Series3) :
    mulSub12 (mulSub23 p) = mulSub23 (mulSub12 p) := by
  simp only [mulSub12, mulSub23, mulT1_sub, mulT2_sub, mulT3_sub, mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [subSeries]; omega

private theorem mulDelta_comm_12_13 (p : Series3) :
    mulSub12 (mulSub13 p) = mulSub13 (mulSub12 p) := by
  simp only [mulSub12, mulSub13, mulT1_sub, mulT2_sub, mulT3_sub, mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [subSeries]; omega

private theorem mulDelta_comm_23_13 (p : Series3) :
    mulSub23 (mulSub13 p) = mulSub13 (mulSub23 p) := by
  simp only [mulSub23, mulSub13, mulT1_sub, mulT2_sub, mulT3_sub, mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [subSeries]; omega

private theorem mulSub12_sub (p q : Series3) :
    mulSub12 (subSeries p q) = subSeries (mulSub12 p) (mulSub12 q) := by
  simp only [mulSub12, mulT1_sub, mulT2_sub]
  funext a b c; dsimp only [subSeries]; omega

private theorem mulSub23_sub (p q : Series3) :
    mulSub23 (subSeries p q) = subSeries (mulSub23 p) (mulSub23 q) := by
  simp only [mulSub23, mulT2_sub, mulT3_sub]
  funext a b c; dsimp only [subSeries]; omega

private theorem mulSub13_sub (p q : Series3) :
    mulSub13 (subSeries p q) = subSeries (mulSub13 p) (mulSub13 q) := by
  simp only [mulSub13, mulT1_sub, mulT3_sub]
  funext a b c; dsimp only [subSeries]; omega

private theorem mulSub12_mulT2 (p : Series3) :
    mulSub12 (mulT2 p) = mulT2 (mulSub12 p) := by
  simp only [mulSub12, mulT2_sub, mulT2_mulT1]

private theorem mulSub13_mulT3 (p : Series3) :
    mulSub13 (mulT3 p) = mulT3 (mulSub13 p) := by
  simp only [mulSub13, mulT3_sub, mulT3_mulT1]

private theorem mulSub23_mulT1 (p : Series3) :
    mulSub23 (mulT1 p) = mulT1 (mulSub23 p) := by
  simp only [mulSub23, mulT1_sub, mulT2_mulT1, mulT3_mulT1]

private theorem mulSub13_mulT2 (p : Series3) :
    mulSub13 (mulT2 p) = mulT2 (mulSub13 p) := by
  simp only [mulSub13, mulT2_sub, mulT2_mulT1, mulT3_mulT2]

private theorem mulSub13_reflAct_s2 (p : Series3) :
    mulSub13 (reflAct .s2 p) = reflAct .s2 (mulSub12 p) := by
  simp only [mulSub13, mulSub12, reflAct_sub, reflAct_s2_mulT1, reflAct_s2_mulT2]

private theorem mulSub13_reflAct_s1 (p : Series3) :
    mulSub13 (reflAct .s1 p) = reflAct .s1 (mulSub23 p) := by
  simp only [mulSub13, mulSub23, reflAct_sub, reflAct_s1_mulT2, reflAct_s1_mulT3]

private theorem mulDelta_D2_D1 (p : Series3) :
    mulDelta (demazureOp .s2 (demazureOp .s1 p)) =
    subSeries
      (mulSub13 (mulT2 (subSeries (mulT1 p) (mulT2 (reflAct .s1 p)))))
      (mulSub12 (mulT3 (subSeries (mulT1 (reflAct .s2 p)) (mulT3 (reflAct .s2 (reflAct .s1 p)))))) := by
  have h1 : mulDelta (demazureOp .s2 (demazureOp .s1 p)) =
      mulSub13 (mulSub12 (mulSub23 (demazureOp .s2 (demazureOp .s1 p)))) := by
    dsimp only [mulDelta]
    rw [mulDelta_comm_23_13, mulDelta_comm_12_13]
  rw [h1, mulSub23_demazureOp_s2, mulSub12_sub, mulSub13_sub,
      mulSub12_mulT2, mulSub12_demazureOp_s1,
      ← mulDelta_comm_12_13, mulSub13_mulT3, mulSub13_reflAct_s2,
      mulSub12_demazureOp_s1, reflAct_sub, reflAct_s2_mulT1, reflAct_s2_mulT2]

private theorem mulDelta_D1_D2 (p : Series3) :
    mulDelta (demazureOp .s1 (demazureOp .s2 p)) =
    subSeries
      (mulSub13 (mulT1 (subSeries (mulT2 p) (mulT3 (reflAct .s2 p)))))
      (mulSub23 (mulT2 (subSeries (mulT1 (reflAct .s1 p)) (mulT3 (reflAct .s1 (reflAct .s2 p)))))) := by
  have h1 : mulDelta (demazureOp .s1 (demazureOp .s2 p)) =
      mulSub13 (mulSub23 (mulSub12 (demazureOp .s1 (demazureOp .s2 p)))) := by
    dsimp only [mulDelta]
    rw [mulDelta_comm_12_23, mulDelta_comm_12_13, mulDelta_comm_23_13]
  rw [h1, mulSub12_demazureOp_s1, mulSub23_sub, mulSub13_sub,
      mulSub23_mulT1, mulSub23_demazureOp_s2,
      ← mulDelta_comm_23_13, mulSub13_mulT2, mulSub13_reflAct_s1,
      mulSub23_demazureOp_s2, reflAct_sub, reflAct_s1_mulT2, reflAct_s1_mulT3]

private theorem mulSub12_mulDelta_D1 (q : Series3) :
    mulSub12 (mulDelta (demazureOp .s1 q)) =
    addSeries (mulT1 (mulDelta q)) (mulT2 (reflAct .s1 (mulDelta q))) := by
  have h1 : mulSub12 (mulDelta (demazureOp .s1 q)) =
      mulSub23 (mulSub13 (mulSub12 (mulSub12 (demazureOp .s1 q)))) := by
    dsimp only [mulDelta]
    rw [mulDelta_comm_12_23, mulDelta_comm_12_13, mulDelta_comm_12_23, mulDelta_comm_12_13]
  rw [h1, mulSub12_demazureOp_s1]
  simp only [mulDelta, mulSub12, mulSub23, mulSub13,
    mulT1_sub, mulT2_sub, mulT3_sub,
    reflAct_sub, reflAct_s1_mulT1, reflAct_s1_mulT2, reflAct_s1_mulT3,
    mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [addSeries, subSeries]; omega

private theorem mulSub23_mulDelta_D2 (q : Series3) :
    mulSub23 (mulDelta (demazureOp .s2 q)) =
    addSeries (mulT2 (mulDelta q)) (mulT3 (reflAct .s2 (mulDelta q))) := by
  have h1 : mulSub23 (mulDelta (demazureOp .s2 q)) =
      mulSub12 (mulSub13 (mulSub23 (mulSub23 (demazureOp .s2 q)))) := by
    dsimp only [mulDelta]
    rw [mulDelta_comm_23_13, ← mulDelta_comm_12_23, mulDelta_comm_23_13]
  rw [h1, mulSub23_demazureOp_s2]
  simp only [mulDelta, mulSub12, mulSub23, mulSub13,
    mulT1_sub, mulT2_sub, mulT3_sub,
    reflAct_sub, reflAct_s2_mulT1, reflAct_s2_mulT2, reflAct_s2_mulT3,
    mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [addSeries, subSeries]; omega

private theorem mulDelta_D1_D2_D1 (p : Series3) :
    mulDelta (demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p))) = weylAlt p := by
  apply mulSub12_inj
  rw [mulSub12_mulDelta_D1, mulDelta_D2_D1]
  simp only [weylAlt, mulSub12, mulSub13,
    mulT1_add, mulT1_sub, mulT2_add, mulT2_sub, mulT3_sub,
    reflAct_sub,
    reflAct_s1_mulT1, reflAct_s1_mulT2, reflAct_s1_mulT3,
    reflAct_s1_s1,
    mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [addSeries, subSeries]; omega

private theorem mulDelta_D2_D1_D2 (p : Series3) :
    mulDelta (demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p))) = weylAlt p := by
  apply mulSub23_inj
  rw [mulSub23_mulDelta_D2, mulDelta_D1_D2]
  simp only [weylAlt, mulSub23, mulSub13,
    mulT1_sub, mulT2_add, mulT2_sub, mulT3_add, mulT3_sub,
    reflAct_sub,
    reflAct_s2_mulT1, reflAct_s2_mulT2, reflAct_s2_mulT3,
    reflAct_s2_s2, reflAct_braid,
    mulT2_mulT1, mulT3_mulT1, mulT3_mulT2]
  funext a b c; dsimp only [addSeries, subSeries]; omega

private theorem demazureOp_braid (p : Series3) :
    demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p)) =
    demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p)) := by
  have h : mulDelta (demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p))) =
      mulDelta (demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p))) := by
    rw [mulDelta_D1_D2_D1, mulDelta_D2_D1_D2]
  exact mulSub13_inj (mulSub23_inj (mulSub12_inj h))

private theorem demazureOp_demazureWeyl (s : SimpleRefl) (w : WeylS3) (p : Series3) :
    demazureOp s (demazureWeyl w p) = demazureWeyl (demazureLeftStep s w) p := by
  cases s with
  | s1 =>
      cases w with
      | e => rfl
      | s1 => exact demazureOp_idem .s1 p
      | s2 => rfl
      | s12 => exact demazureOp_idem .s1 (demazureOp .s2 p)
      | s21 => rfl
      | w0 => exact demazureOp_idem .s1 (demazureOp .s2 (demazureOp .s1 p))
  | s2 =>
      cases w with
      | e => rfl
      | s1 => rfl
      | s2 => exact demazureOp_idem .s2 p
      | s12 => exact (demazureOp_braid p).symm
      | s21 => exact demazureOp_idem .s2 (demazureOp .s1 p)
      | w0 =>
          change demazureOp .s2 (demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p))) =
            demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p))
          rw [demazureOp_braid p, demazureOp_idem .s2 (demazureOp .s1 (demazureOp .s2 p)), ← demazureOp_braid p]

private theorem demazureWord_eq_weyl (word : List SimpleRefl) (p : Series3) :
    demazureWord word p = demazureWeyl (demazureProd word) p := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [demazureWord, demazureProd]
      rw [ih, demazureOp_demazureWeyl]

private theorem mulT1_mulSeries (g p : Series3) :
    mulT1 (mulSeries g p) = mulSeries g (mulT1 p) := by
  funext a b c
  cases a with
  | zero =>
      dsimp only [mulT1, mulSeries]
      rw [sumRange_succ, sumRange_zero, Int.zero_add]
      symm
      exact sumRange_eq_zero (b + 1) (fun j _ =>
        sumRange_eq_zero (c + 1) (fun k _ => Int.mul_zero (g 0 j k)))
  | succ a' =>
      dsimp only [mulSeries]
      rw [sumRange_succ (a' + 1)]
      have hlast : sumRange (b + 1) (fun j => sumRange (c + 1) (fun k =>
          g (a' + 1) j k * mulT1 p (a' + 1 - (a' + 1)) (b - j) (c - k))) = 0 := by
        have hsub : a' + 1 - (a' + 1) = 0 := Nat.sub_self (a' + 1)
        exact sumRange_eq_zero (b + 1) (fun j _ =>
          sumRange_eq_zero (c + 1) (fun k _ => by rw [hsub]; exact Int.mul_zero (g (a' + 1) j k)))
      rw [hlast, Int.add_zero]
      apply sumRange_congr
      intro i hi
      apply sumRange_congr
      intro j _
      apply sumRange_congr
      intro k _
      have hsub : a' + 1 - i = (a' - i) + 1 := by omega
      rw [hsub]; rfl

private theorem mulT2_mulSeries (g p : Series3) :
    mulT2 (mulSeries g p) = mulSeries g (mulT2 p) := by
  funext a b c
  cases b with
  | zero =>
      dsimp only [mulT2, mulSeries]
      symm
      exact sumRange_eq_zero (a + 1) (fun i _ => by
        rw [sumRange_succ, sumRange_zero, Int.zero_add]
        exact sumRange_eq_zero (c + 1) (fun k _ => Int.mul_zero (g i 0 k)))
  | succ b' =>
      dsimp only [mulSeries]
      apply sumRange_congr
      intro i _
      rw [sumRange_succ (b' + 1)]
      have hlast : sumRange (c + 1) (fun k =>
          g i (b' + 1) k * mulT2 p (a - i) (b' + 1 - (b' + 1)) (c - k)) = 0 := by
        have hsub : b' + 1 - (b' + 1) = 0 := Nat.sub_self (b' + 1)
        exact sumRange_eq_zero (c + 1) (fun k _ => by rw [hsub]; exact Int.mul_zero (g i (b' + 1) k))
      rw [hlast, Int.add_zero]
      apply sumRange_congr
      intro j hj
      apply sumRange_congr
      intro k _
      have hsub : b' + 1 - j = (b' - j) + 1 := by omega
      rw [hsub]; rfl

private theorem mulT3_mulSeries (g p : Series3) :
    mulT3 (mulSeries g p) = mulSeries g (mulT3 p) := by
  funext a b c
  cases c with
  | zero =>
      dsimp only [mulT3, mulSeries]
      symm
      exact sumRange_eq_zero (a + 1) (fun i _ =>
        sumRange_eq_zero (b + 1) (fun j _ => by
          rw [sumRange_succ, sumRange_zero, Int.zero_add]
          exact Int.mul_zero (g i j 0)))
  | succ c' =>
      dsimp only [mulT3, mulSeries]
      apply sumRange_congr
      intro i _
      apply sumRange_congr
      intro j _
      rw [sumRange_succ (c' + 1)]
      have hsub0 : c' + 1 - (c' + 1) = 0 := Nat.sub_self (c' + 1)
      rw [hsub0, Int.mul_zero, Int.add_zero]
      apply sumRange_congr
      intro k hk
      have hsub : c' + 1 - k = (c' - k) + 1 := by omega
      rw [hsub]

private theorem subSeries_mulSeries (g p q : Series3) :
    subSeries (mulSeries g p) (mulSeries g q) = mulSeries g (subSeries p q) := by
  funext a b c
  dsimp only [subSeries, mulSeries]
  rw [← sumRange_sub]
  apply sumRange_congr
  intro i _
  rw [← sumRange_sub]
  apply sumRange_congr
  intro j _
  rw [← sumRange_sub]
  apply sumRange_congr
  intro k _
  exact (Int.mul_sub (g i j k) (p (a - i) (b - j) (c - k)) (q (a - i) (b - j) (c - k))).symm

private theorem reflAct_mulSeries (s : SimpleRefl) (g p : Series3) :
    reflAct s (mulSeries g p) = mulSeries (reflAct s g) (reflAct s p) := by
  cases s with
  | s1 =>
      funext a b c
      dsimp only [reflAct, mulSeries]
      exact sumRange_swap (b + 1) (a + 1)
        (fun j i => sumRange (c + 1) (fun k => g j i k * p (b - j) (a - i) (c - k)))
  | s2 =>
      funext a b c
      dsimp only [reflAct, mulSeries]
      apply sumRange_congr
      intro i _
      exact sumRange_swap (c + 1) (b + 1)
        (fun k j => g i k j * p (a - i) (c - k) (b - j))

private theorem demazureOp_projection (s : SimpleRefl) (g p : Series3)
    (hg : reflAct s g = g) :
    demazureOp s (mulSeries g p) = mulSeries g (demazureOp s p) := by
  cases s with
  | s1 =>
      apply mulSub12_inj
      rw [mulSub12_demazureOp_s1, reflAct_mulSeries, hg, mulT1_mulSeries, mulT2_mulSeries,
          subSeries_mulSeries, ← mulSub12_demazureOp_s1]
      dsimp only [mulSub12]
      rw [mulT1_mulSeries, mulT2_mulSeries, subSeries_mulSeries]
  | s2 =>
      apply mulSub23_inj
      rw [mulSub23_demazureOp_s2, reflAct_mulSeries, hg, mulT2_mulSeries, mulT3_mulSeries,
          subSeries_mulSeries, ← mulSub23_demazureOp_s2]
      dsimp only [mulSub23]
      rw [mulT2_mulSeries, mulT3_mulSeries, subSeries_mulSeries]

private theorem demazureOp_one (s : SimpleRefl) :
    demazureOp s oneSeries = oneSeries := by
  cases s with
  | s1 =>
      apply mulSub12_inj
      rw [mulSub12_demazureOp_s1]
      have h1 : reflAct .s1 oneSeries = oneSeries := by
        funext a b c
        dsimp only [reflAct, oneSeries]
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
      rw [h1]
      rfl
  | s2 =>
      apply mulSub23_inj
      rw [mulSub23_demazureOp_s2]
      have h2 : reflAct .s2 oneSeries = oneSeries := by
        funext a b c
        dsimp only [reflAct, oneSeries]
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
      rw [h2]
      rfl

private theorem demazureWord_one (word : List SimpleRefl) :
    demazureWord word oneSeries = oneSeries := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [demazureWord]
      rw [ih, demazureOp_one]

/-! ### Section 4: Pillar 3 — Steinberg Convolution on `(G/B × G/B)^T = S_3 × S_3` -/

private theorem sumS3_mul_left (c : Rat) (f : WeylS3 → Rat) :
    sumS3 (fun v => c * f v) = c * sumS3 f := by
  dsimp only [sumS3]
  simp only [Rat.mul_add]

private theorem sumS3_mul_right (f : WeylS3 → Rat) (c : Rat) :
    sumS3 (fun v => f v * c) = sumS3 f * c := by
  dsimp only [sumS3]
  simp only [Rat.add_mul]

private theorem sumS3_add (f g : WeylS3 → Rat) :
    sumS3 (fun v => f v + g v) = sumS3 f + sumS3 g := by
  dsimp only [sumS3]
  simp only [Rat.add_comm, Rat.add_left_comm]

private theorem sumS3_swap (f : WeylS3 → WeylS3 → Rat) :
    sumS3 (fun u => sumS3 (fun v => f u v)) = sumS3 (fun v => sumS3 (fun u => f u v)) := by
  change sumS3 (fun v => f .e v) + sumS3 (fun v => f .s1 v) + sumS3 (fun v => f .s2 v) +
         sumS3 (fun v => f .s12 v) + sumS3 (fun v => f .s21 v) + sumS3 (fun v => f .w0 v) =
         sumS3 (fun v => f .e v + f .s1 v + f .s2 v + f .s12 v + f .s21 v + f .w0 v)
  rw [← sumS3_add, ← sumS3_add, ← sumS3_add, ← sumS3_add, ← sumS3_add]

private theorem steinbergConv_assoc (A B C : SteinbergKernel) :
    steinbergConv (steinbergConv A B) C = steinbergConv A (steinbergConv B C) := by
  funext u w
  dsimp only [steinbergConv]
  have h1 : sumS3 (fun v => sumS3 (fun x => A u x * B x v) * C v w) =
      sumS3 (fun v => sumS3 (fun x => A u x * B x v * C v w)) := by
    congr 1; funext v; exact (sumS3_mul_right _ _).symm
  have h2 : sumS3 (fun x => A u x * sumS3 (fun v => B x v * C v w)) =
      sumS3 (fun x => sumS3 (fun v => A u x * (B x v * C v w))) := by
    congr 1; funext x; exact (sumS3_mul_left _ _).symm
  rw [h1, h2, sumS3_swap]
  congr 1; funext x; congr 1; funext v
  exact Rat.mul_assoc (A u x) (B x v) (C v w)

private theorem steinbergConv_diag_left (A : SteinbergKernel) :
    steinbergConv diagKernel A = A := by
  funext u w
  dsimp only [steinbergConv, diagKernel, sumS3]
  cases u <;> simp [Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero]

private theorem steinbergConv_diag_right (A : SteinbergKernel) :
    steinbergConv A diagKernel = A := by
  funext u w
  dsimp only [steinbergConv, diagKernel, sumS3]
  cases w <;> simp [Rat.mul_zero, Rat.mul_one, Rat.zero_add, Rat.add_zero]

private theorem applyKernel_conv (A B : SteinbergKernel) (f : WeylS3 → Rat) (u : WeylS3) :
    applyKernel (steinbergConv A B) f u = applyKernel A (applyKernel B f) u := by
  dsimp only [applyKernel, steinbergConv]
  have h1 : sumS3 (fun w => sumS3 (fun v => A u v * B v w) * f w) =
      sumS3 (fun w => sumS3 (fun v => A u v * B v w * f w)) := by
    congr 1; funext w; exact (sumS3_mul_right _ _).symm
  have h2 : sumS3 (fun v => A u v * sumS3 (fun w => B v w * f w)) =
      sumS3 (fun v => sumS3 (fun w => A u v * (B v w * f w))) := by
    congr 1; funext v; exact (sumS3_mul_left _ _).symm
  rw [h1, h2, sumS3_swap]
  congr 1; funext v; congr 1; funext w
  exact Rat.mul_assoc (A u v) (B v w) (f w)

private theorem weyl_mul_apply (g u : WeylS3) (i : Fin 3) :
    (WeylS3.mul g u).apply i = g.apply (u.apply i) := by
  cases g <;> cases u <;> rcases i with ⟨val, hval⟩ <;>
    (match val, hval with
     | 0, _ => rfl
     | 1, _ => rfl
     | 2, _ => rfl)

private theorem weyl_mul_assoc (a b c : WeylS3) :
    WeylS3.mul (WeylS3.mul a b) c = WeylS3.mul a (WeylS3.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem weyl_mul_refl_self (u : WeylS3) (s : SimpleRefl) :
    WeylS3.mul (WeylS3.mul u s.toWeyl) s.toWeyl = u := by
  cases u <;> cases s <;> rfl

private theorem weyl_mul_refl_ne (u : WeylS3) (s : SimpleRefl) :
    WeylS3.mul u s.toWeyl ≠ u := by
  cases u <;> cases s <;> decide

private theorem sumS3_mul_left_inv (g : WeylS3) (f : WeylS3 → Rat) :
    sumS3 (fun v => f (WeylS3.mul g v)) = sumS3 f := by
  dsimp only [sumS3]
  cases g <;> dsimp only [WeylS3.mul] <;>
    simp only [Rat.add_comm, Rat.add_left_comm]

private theorem fin3_cases (i : Fin 3) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)

private theorem distinctTorus_apply_ne {t : Fin 3 → Rat} (ht : DistinctTorus t)
    (u : WeylS3) (i j : Fin 3) (hij : i ≠ j) :
    t (u.apply i) ≠ t (u.apply j) := by
  rcases ht with ⟨h01, h12, h02⟩
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    (try exact absurd rfl hij) <;>
    cases u <;>
    first | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h02 | exact h02.symm

private theorem distinctTorus_act {t : Fin 3 → Rat} (ht : DistinctTorus t) (g : WeylS3) :
    DistinctTorus (fun i => t (g.apply i)) :=
  ⟨distinctTorus_apply_ne ht g ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
   distinctTorus_apply_ne ht g ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide),
   distinctTorus_apply_ne ht g ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)⟩

private theorem rat_sub_ne_zero {a b : Rat} (h : a ≠ b) : a - b ≠ 0 := by
  intro hsub
  apply h
  have h1 : a - b + b = 0 + b := congrArg (fun z => z + b) hsub
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
  exact h1

private theorem rat_neg_mul_neg (a b : Rat) : (-a) * (-b) = a * b := by
  rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

private theorem rat_mul_left_comm (a b c : Rat) : a * (b * c) = b * (a * c) := by
  rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]

private theorem rat_inv_neg_sub (a b : Rat) :
    (b - a)⁻¹ = -(a - b)⁻¹ := by
  by_cases h : a = b
  · subst h
    have h0 : a - a = 0 := by rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
    rw [h0, Rat.inv_zero]
    rfl
  · have hne : a - b ≠ 0 := rat_sub_ne_zero h
    have hne' : b - a ≠ 0 := rat_sub_ne_zero (Ne.symm h)
    have hba : b - a = -(a - b) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    have hmul : (b - a) * (-(a - b)⁻¹) = 1 := by
      rw [hba, rat_neg_mul_neg, Rat.mul_inv_cancel (a - b) hne]
    have h2 : (b - a)⁻¹ * ((b - a) * (-(a - b)⁻¹)) = (b - a)⁻¹ * 1 :=
      congrArg (fun z => (b - a)⁻¹ * z) hmul
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel (b - a) hne', Rat.one_mul, Rat.mul_one] at h2
    exact h2.symm

private theorem rat_add_sub_cancel_inv {a b : Rat} (h : a ≠ b) :
    a * (a - b)⁻¹ + (-b) * (a - b)⁻¹ = 1 := by
  rw [← Rat.add_mul, ← Rat.sub_eq_add_neg, Rat.mul_inv_cancel (a - b) (rat_sub_ne_zero h)]

private theorem minimalSchubertKernel_equiv (t : Fin 3 → Rat) (s : SimpleRefl) (g u v : WeylS3) :
    minimalSchubertKernel (fun i => t (g.apply i)) s u v =
    minimalSchubertKernel t s (WeylS3.mul g u) (WeylS3.mul g v) := by
  dsimp only [minimalSchubertKernel]
  rw [weyl_mul_apply, weyl_mul_apply, weyl_mul_apply, weyl_mul_assoc]
  have h1 : (v = u) ↔ (WeylS3.mul g v = WeylS3.mul g u) := by
    cases g <;> cases u <;> cases v <;> decide
  have h2 : (v = WeylS3.mul u s.toWeyl) ↔ (WeylS3.mul g v = WeylS3.mul g (WeylS3.mul u s.toWeyl)) := by
    cases g <;> cases u <;> cases v <;> cases s <;> decide
  by_cases hv1 : v = u
  · rw [if_pos hv1, if_pos (h1.mp hv1)]
  · rw [if_neg hv1, if_neg (fun hc => hv1 (h1.mpr hc))]
    by_cases hv2 : v = WeylS3.mul u s.toWeyl
    · rw [if_pos hv2, if_pos (h2.mp hv2)]
    · rw [if_neg hv2, if_neg (fun hc => hv2 (h2.mpr hc))]

private theorem steinbergConv_equiv (F G : (Fin 3 → Rat) → SteinbergKernel)
    (hF : ∀ t g u v, F (fun i => t (g.apply i)) u v = F t (WeylS3.mul g u) (WeylS3.mul g v))
    (hG : ∀ t g u v, G (fun i => t (g.apply i)) u v = G t (WeylS3.mul g u) (WeylS3.mul g v))
    (t : Fin 3 → Rat) (g u w : WeylS3) :
    steinbergConv (F (fun i => t (g.apply i))) (G (fun i => t (g.apply i))) u w =
    steinbergConv (F t) (G t) (WeylS3.mul g u) (WeylS3.mul g w) := by
  dsimp only [steinbergConv]
  have hfn : (fun v => F (fun i => t (g.apply i)) u v * G (fun i => t (g.apply i)) v w) =
      (fun v => F t (WeylS3.mul g u) (WeylS3.mul g v) * G t (WeylS3.mul g v) (WeylS3.mul g w)) := by
    funext v
    rw [hF, hG]
  rw [hfn]
  exact sumS3_mul_left_inv g (fun v => F t (WeylS3.mul g u) v * G t v (WeylS3.mul g w))

private theorem diagKernel_equiv (g u v : WeylS3) :
    diagKernel u v = diagKernel (WeylS3.mul g u) (WeylS3.mul g v) := by
  dsimp only [diagKernel]
  have h1 : (u = v) ↔ (WeylS3.mul g u = WeylS3.mul g v) := by
    cases g <;> cases u <;> cases v <;> decide
  by_cases huv : u = v
  · rw [if_pos huv, if_pos (h1.mp huv)]
  · rw [if_neg huv, if_neg (fun hc => huv (h1.mpr hc))]

private theorem schubertKernel_equiv (t : Fin 3 → Rat) (g u v w : WeylS3) :
    schubertKernel (fun i => t (g.apply i)) w u v =
    schubertKernel t w (WeylS3.mul g u) (WeylS3.mul g v) := by
  cases w with
  | e => exact diagKernel_equiv g u v
  | s1 => exact minimalSchubertKernel_equiv t .s1 g u v
  | s2 => exact minimalSchubertKernel_equiv t .s2 g u v
  | s12 =>
      exact steinbergConv_equiv
        (fun τ => minimalSchubertKernel τ .s1)
        (fun τ => minimalSchubertKernel τ .s2)
        (fun τ => minimalSchubertKernel_equiv τ .s1)
        (fun τ => minimalSchubertKernel_equiv τ .s2) t g u v
  | s21 =>
      exact steinbergConv_equiv
        (fun τ => minimalSchubertKernel τ .s2)
        (fun τ => minimalSchubertKernel τ .s1)
        (fun τ => minimalSchubertKernel_equiv τ .s2)
        (fun τ => minimalSchubertKernel_equiv τ .s1) t g u v
  | w0 =>
      exact steinbergConv_equiv
        (fun τ => minimalSchubertKernel τ .s1)
        (fun τ => steinbergConv (minimalSchubertKernel τ .s2) (minimalSchubertKernel τ .s1))
        (fun τ => minimalSchubertKernel_equiv τ .s1)
        (fun τ => steinbergConv_equiv
          (fun σ => minimalSchubertKernel σ .s2)
          (fun σ => minimalSchubertKernel σ .s1)
          (fun σ => minimalSchubertKernel_equiv σ .s2)
          (fun σ => minimalSchubertKernel_equiv σ .s1) τ) t g u v

private theorem applyKernel_minimal (t : Fin 3 → Rat) (s : SimpleRefl)
    (f : WeylS3 → Rat) (u : WeylS3) :
    applyKernel (minimalSchubertKernel t s) f u =
    let a := match s with
      | .s1 => t (u.apply ⟨0, by decide⟩)
      | .s2 => t (u.apply ⟨1, by decide⟩)
    let b := match s with
      | .s1 => t (u.apply ⟨1, by decide⟩)
      | .s2 => t (u.apply ⟨2, by decide⟩)
    a * (a - b)⁻¹ * f u + (-b) * (a - b)⁻¹ * f (WeylS3.mul u s.toWeyl) := by
  cases u <;> cases s <;>
    (dsimp only [applyKernel, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl];
     simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.zero_add, Rat.add_zero];
     try exact Rat.add_comm _ _)

private theorem minimalSchubertKernel_row_eq (t : Fin 3 → Rat) (s : SimpleRefl) (u w : WeylS3) :
    minimalSchubertKernel t s (WeylS3.mul u s.toWeyl) w = minimalSchubertKernel t s u w := by
  dsimp only [minimalSchubertKernel]
  rw [weyl_mul_refl_self]
  have hne := weyl_mul_refl_ne u s
  cases s with
  | s1 =>
      have h0 : (WeylS3.mul u SimpleRefl.s1.toWeyl).apply ⟨0, by decide⟩ = u.apply ⟨1, by decide⟩ := by
        cases u <;> rfl
      have h1 : (WeylS3.mul u SimpleRefl.s1.toWeyl).apply ⟨1, by decide⟩ = u.apply ⟨0, by decide⟩ := by
        cases u <;> rfl
      rw [h0, h1]
      by_cases hw1 : w = WeylS3.mul u SimpleRefl.s1.toWeyl
      · rw [if_pos hw1, if_neg (by rw [hw1]; exact hne), if_pos hw1]
        rw [rat_inv_neg_sub, Rat.mul_neg, Rat.neg_mul]
      · rw [if_neg hw1]
        by_cases hw2 : w = u
        · rw [if_pos hw2, if_pos hw2]
          rw [rat_inv_neg_sub, rat_neg_mul_neg]
        · rw [if_neg hw2, if_neg hw2, if_neg hw1]
  | s2 =>
      have h1 : (WeylS3.mul u SimpleRefl.s2.toWeyl).apply ⟨1, by decide⟩ = u.apply ⟨2, by decide⟩ := by
        cases u <;> rfl
      have h2 : (WeylS3.mul u SimpleRefl.s2.toWeyl).apply ⟨2, by decide⟩ = u.apply ⟨1, by decide⟩ := by
        cases u <;> rfl
      rw [h1, h2]
      by_cases hw1 : w = WeylS3.mul u SimpleRefl.s2.toWeyl
      · rw [if_pos hw1, if_neg (by rw [hw1]; exact hne), if_pos hw1]
        rw [rat_inv_neg_sub, Rat.mul_neg, Rat.neg_mul]
      · rw [if_neg hw1]
        by_cases hw2 : w = u
        · rw [if_pos hw2, if_pos hw2]
          rw [rat_inv_neg_sub, rat_neg_mul_neg]
        · rw [if_neg hw2, if_neg hw2, if_neg hw1]

private theorem minimalSchubertKernel_idem {t : Fin 3 → Rat} (ht : DistinctTorus t) (s : SimpleRefl) :
    steinbergConv (minimalSchubertKernel t s) (minimalSchubertKernel t s) =
    minimalSchubertKernel t s := by
  funext u w
  change applyKernel (minimalSchubertKernel t s) (fun v => minimalSchubertKernel t s v w) u =
    minimalSchubertKernel t s u w
  rw [applyKernel_minimal, minimalSchubertKernel_row_eq, ← Rat.add_mul]
  cases s with
  | s1 =>
      have hne := distinctTorus_apply_ne ht u ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      rw [rat_add_sub_cancel_inv hne, Rat.one_mul]
  | s2 =>
      have hne := distinctTorus_apply_ne ht u ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      rw [rat_add_sub_cancel_inv hne, Rat.one_mul]

private theorem rat_cancel_mul_left {c x y : Rat} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have h1 := congrArg (fun z => c⁻¹ * z) h
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel c hc, Rat.one_mul, Rat.one_mul] at h1
  exact h1

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 := congrArg (fun z => a⁻¹ * z) hab
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul, Rat.mul_zero] at h1
  exact hb h1

private theorem rat_sub_distrib_mul (x y z : Rat) :
    (x - y) * z = x * z - y * z := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

private theorem rat_mul_sub_distrib (x y z : Rat) :
    x * (y - z) = x * y - x * z := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

private theorem rat_braid_entry_e {x y z : Rat} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    x * (x - y)⁻¹ * (y * (y - z)⁻¹ * (x * (x - y)⁻¹)) +
    (-y) * (x - y)⁻¹ * (x * (x - z)⁻¹ * ((-x) * (y - x)⁻¹)) =
    y * (y - z)⁻¹ * (x * (x - y)⁻¹ * (y * (y - z)⁻¹)) +
    (-z) * (y - z)⁻¹ * (x * (x - z)⁻¹ * ((-y) * (z - y)⁻¹)) := by
  have h1 : x - y ≠ 0 := rat_sub_ne_zero hxy
  have h2 : y - z ≠ 0 := rat_sub_ne_zero hyz
  have h3 : x - z ≠ 0 := rat_sub_ne_zero hxz
  have hΔ : (x - y) * (y - z) * (x - z) ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero h1 h2) h3
  have hΔ2 : (x - y) * (y - z) * ((x - y) * (y - z) * (x - z)) ≠ 0 :=
    rat_mul_ne_zero (rat_mul_ne_zero h1 h2) hΔ
  rw [rat_inv_neg_sub x y, rat_inv_neg_sub y z, rat_neg_mul_neg, rat_neg_mul_neg]
  apply rat_cancel_mul_left hΔ2
  rw [Rat.mul_add, Rat.mul_add]
  have eL1 : (x - y) * (y - z) * ((x - y) * (y - z) * (x - z)) *
      (x * (x - y)⁻¹ * (y * (y - z)⁻¹ * (x * (x - y)⁻¹))) =
      x * x * y * (y - z) * (x - z) := by
    calc _ = ((x - y) * (x - y)⁻¹) * (((x - y) * (x - y)⁻¹) * (((y - z) * (y - z)⁻¹) * (x * x * y * (y - z) * (x - z)))) := by
              simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = 1 * (1 * (1 * (x * x * y * (y - z) * (x - z)))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h2]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eL2 : (x - y) * (y - z) * ((x - y) * (y - z) * (x - z)) *
      ((-y) * (x - y)⁻¹ * (x * (x - z)⁻¹ * (x * (x - y)⁻¹))) =
      -(x * x * y * (y - z) * (y - z)) := by
    calc _ = -(((x - y) * (x - y)⁻¹) * (((x - y) * (x - y)⁻¹) * (((x - z) * (x - z)⁻¹) * (x * x * y * (y - z) * (y - z))))) := by
              simp only [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = -(1 * (1 * (1 * (x * x * y * (y - z) * (y - z))))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h3]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eR1 : (x - y) * (y - z) * ((x - y) * (y - z) * (x - z)) *
      (y * (y - z)⁻¹ * (x * (x - y)⁻¹ * (y * (y - z)⁻¹))) =
      x * y * y * (x - y) * (x - z) := by
    calc _ = ((y - z) * (y - z)⁻¹) * (((y - z) * (y - z)⁻¹) * (((x - y) * (x - y)⁻¹) * (x * y * y * (x - y) * (x - z)))) := by
              simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = 1 * (1 * (1 * (x * y * y * (x - y) * (x - z)))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h2]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eR2 : (x - y) * (y - z) * ((x - y) * (y - z) * (x - z)) *
      ((-z) * (y - z)⁻¹ * (x * (x - z)⁻¹ * (y * (y - z)⁻¹))) =
      -(x * y * z * (x - y) * (x - y)) := by
    calc _ = -(((y - z) * (y - z)⁻¹) * (((y - z) * (y - z)⁻¹) * (((x - z) * (x - z)⁻¹) * (x * y * z * (x - y) * (x - y))))) := by
              simp only [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = -(1 * (1 * (1 * (x * y * z * (x - y) * (x - y))))) := by
              rw [Rat.mul_inv_cancel _ h2, Rat.mul_inv_cancel _ h3]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  rw [eL1, eL2, eR1, eR2]
  have hsub_id : (x - z) - (y - z) = x - y := by
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc x + -z + (-y + z) = x + -y + (-z + z) := by simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = x + -y + 0 := by rw [Rat.neg_add_cancel]
      _ = x + -y := Rat.add_zero _
  have hLHS : x * x * y * (y - z) * (x - z) + -(x * x * y * (y - z) * (y - z)) =
      x * x * y * (y - z) * (x - y) := by
    rw [← Rat.sub_eq_add_neg, ← rat_mul_sub_distrib, hsub_id]
  have hRHS : x * y * y * (x - y) * (x - z) + -(x * y * z * (x - y) * (x - y)) =
      x * x * y * (y - z) * (x - y) := by
    have h1f : x * y * y * (x - y) * (x - z) = x * y * (x - y) * (y * (x - z)) := by
      simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
    have h2f : x * y * z * (x - y) * (x - y) = x * y * (x - y) * (z * (x - y)) := by
      simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
    have hfactor : x * y * y * (x - y) * (x - z) + -(x * y * z * (x - y) * (x - y)) =
        x * y * (x - y) * (y * (x - z) - z * (x - y)) := by
      rw [h1f, h2f, ← Rat.sub_eq_add_neg, ← rat_mul_sub_distrib]
    rw [hfactor]
    have hmid : y * (x - z) - z * (x - y) = x * (y - z) := by
      rw [rat_mul_sub_distrib, rat_mul_sub_distrib, rat_mul_sub_distrib]
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
      calc y * x + -(y * z) + (-(z * x) + z * y)
          = x * y + -(x * z) + (-(y * z) + y * z) := by
              simp only [Rat.mul_comm, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
        _ = x * y + -(x * z) + 0 := by rw [Rat.neg_add_cancel]
        _ = x * y + -(x * z) := Rat.add_zero _
    rw [hmid]
    simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
  rw [hLHS, hRHS]

private theorem rat_braid_entry_s1 {x y z : Rat} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    x * (x - y)⁻¹ * (y * (y - z)⁻¹ * ((-y) * (x - y)⁻¹)) +
    (-y) * (x - y)⁻¹ * (x * (x - z)⁻¹ * (y * (y - x)⁻¹)) =
    y * (y - z)⁻¹ * ((-y) * (x - y)⁻¹ * (x * (x - z)⁻¹)) := by
  have h1 : x - y ≠ 0 := rat_sub_ne_zero hxy
  have h2 : y - z ≠ 0 := rat_sub_ne_zero hyz
  have h3 : x - z ≠ 0 := rat_sub_ne_zero hxz
  have hΔ : (x - y) * (y - z) * (x - z) ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero h1 h2) h3
  have hΔ2 : (x - y) * ((x - y) * (y - z) * (x - z)) ≠ 0 := rat_mul_ne_zero h1 hΔ
  rw [rat_inv_neg_sub x y]
  apply rat_cancel_mul_left hΔ2
  rw [Rat.mul_add]
  have eL1 : (x - y) * ((x - y) * (y - z) * (x - z)) *
      (x * (x - y)⁻¹ * (y * (y - z)⁻¹ * ((-y) * (x - y)⁻¹))) =
      -(x * y * y * (x - z)) := by
    calc _ = -(((x - y) * (x - y)⁻¹) * (((x - y) * (x - y)⁻¹) * (((y - z) * (y - z)⁻¹) * (x * y * y * (x - z))))) := by
              simp only [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = -(1 * (1 * (1 * (x * y * y * (x - z))))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h2]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eL2 : (x - y) * ((x - y) * (y - z) * (x - z)) *
      ((-y) * (x - y)⁻¹ * (x * (x - z)⁻¹ * (y * -(x - y)⁻¹))) =
      x * y * y * (y - z) := by
    calc _ = ((x - y) * (x - y)⁻¹) * (((x - y) * (x - y)⁻¹) * (((x - z) * (x - z)⁻¹) * (x * y * y * (y - z)))) := by
              simp only [Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = 1 * (1 * (1 * (x * y * y * (y - z)))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h3]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eR : (x - y) * ((x - y) * (y - z) * (x - z)) *
      (y * (y - z)⁻¹ * ((-y) * (x - y)⁻¹ * (x * (x - z)⁻¹))) =
      -(x * y * y * (x - y)) := by
    calc _ = -(((x - y) * (x - y)⁻¹) * (((y - z) * (y - z)⁻¹) * (((x - z) * (x - z)⁻¹) * (x * y * y * (x - y))))) := by
              simp only [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = -(1 * (1 * (1 * (x * y * y * (x - y))))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h2, Rat.mul_inv_cancel _ h3]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  rw [eL1, eL2, eR]
  rw [Rat.add_comm, ← Rat.sub_eq_add_neg, ← rat_mul_sub_distrib, ← Rat.mul_neg]
  congr 1
  simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  calc y + -z + (-x + z) = -x + y + (-z + z) := by simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
    _ = -x + y + 0 := by rw [Rat.neg_add_cancel]
    _ = -x + y := Rat.add_zero _

private theorem rat_braid_entry_s2 {x y z : Rat} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    x * (x - y)⁻¹ * ((-z) * (y - z)⁻¹ * (x * (x - z)⁻¹)) =
    y * (y - z)⁻¹ * (x * (x - y)⁻¹ * ((-z) * (y - z)⁻¹)) +
    (-z) * (y - z)⁻¹ * (x * (x - z)⁻¹ * (z * (z - y)⁻¹)) := by
  have h1 : x - y ≠ 0 := rat_sub_ne_zero hxy
  have h2 : y - z ≠ 0 := rat_sub_ne_zero hyz
  have h3 : x - z ≠ 0 := rat_sub_ne_zero hxz
  have hΔ : (x - y) * (y - z) * (x - z) ≠ 0 := rat_mul_ne_zero (rat_mul_ne_zero h1 h2) h3
  have hΔ2 : (y - z) * ((x - y) * (y - z) * (x - z)) ≠ 0 := rat_mul_ne_zero h2 hΔ
  rw [rat_inv_neg_sub y z]
  apply rat_cancel_mul_left hΔ2
  rw [Rat.mul_add]
  have eL : (y - z) * ((x - y) * (y - z) * (x - z)) *
      (x * (x - y)⁻¹ * ((-z) * (y - z)⁻¹ * (x * (x - z)⁻¹))) =
      -(x * x * z * (y - z)) := by
    calc _ = -(((x - y) * (x - y)⁻¹) * (((y - z) * (y - z)⁻¹) * (((x - z) * (x - z)⁻¹) * (x * x * z * (y - z))))) := by
              simp only [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = -(1 * (1 * (1 * (x * x * z * (y - z))))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h2, Rat.mul_inv_cancel _ h3]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eR1 : (y - z) * ((x - y) * (y - z) * (x - z)) *
      (y * (y - z)⁻¹ * (x * (x - y)⁻¹ * ((-z) * (y - z)⁻¹))) =
      -(x * y * z * (x - z)) := by
    calc _ = -(((y - z) * (y - z)⁻¹) * (((y - z) * (y - z)⁻¹) * (((x - y) * (x - y)⁻¹) * (x * y * z * (x - z))))) := by
              simp only [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = -(1 * (1 * (1 * (x * y * z * (x - z))))) := by
              rw [Rat.mul_inv_cancel _ h1, Rat.mul_inv_cancel _ h2]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have eR2 : (y - z) * ((x - y) * (y - z) * (x - z)) *
      ((-z) * (y - z)⁻¹ * (x * (x - z)⁻¹ * (z * -(y - z)⁻¹))) =
      x * z * z * (x - y) := by
    calc _ = ((y - z) * (y - z)⁻¹) * (((y - z) * (y - z)⁻¹) * (((x - z) * (x - z)⁻¹) * (x * z * z * (x - y)))) := by
              simp only [Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
      _ = 1 * (1 * (1 * (x * z * z * (x - y)))) := by
              rw [Rat.mul_inv_cancel _ h2, Rat.mul_inv_cancel _ h3]
      _ = _ := by rw [Rat.one_mul, Rat.one_mul, Rat.one_mul]
  rw [eL, eR1, eR2]
  have h1f : x * z * z * (x - y) = x * z * (z * (x - y)) := by
    simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
  have h2f : x * y * z * (x - z) = x * z * (y * (x - z)) := by
    simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
  have hfactor : -(x * y * z * (x - z)) + x * z * z * (x - y) =
      x * z * (z * (x - y) - y * (x - z)) := by
    rw [Rat.add_comm, h1f, h2f, ← Rat.sub_eq_add_neg, ← rat_mul_sub_distrib]
  rw [hfactor]
  have hmid : z * (x - y) - y * (x - z) = -(x * (y - z)) := by
    rw [rat_mul_sub_distrib, rat_mul_sub_distrib, rat_mul_sub_distrib]
    simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    calc z * x + -(z * y) + (-(y * x) + y * z)
        = -(x * y) + x * z + (-(y * z) + y * z) := by
            simp only [Rat.mul_comm, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]
      _ = -(x * y) + x * z + 0 := by rw [Rat.neg_add_cancel]
      _ = -(x * y) + x * z := Rat.add_zero _
  rw [hmid, Rat.mul_neg]
  congr 1
  simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private theorem minimalSchubertKernel_braid_at_e {t : Fin 3 → Rat} (ht : DistinctTorus t) (v : WeylS3) :
    steinbergConv (minimalSchubertKernel t .s1)
      (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)) .e v =
    steinbergConv (minimalSchubertKernel t .s2)
      (steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2)) .e v := by
  rcases ht with ⟨h01, h12, h02⟩
  cases v with
  | e =>
      dsimp only [steinbergConv, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply]
      simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      exact rat_braid_entry_e h01 h12 h02
  | s1 =>
      dsimp only [steinbergConv, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply]
      simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      exact rat_braid_entry_s1 h01 h12 h02
  | s2 =>
      dsimp only [steinbergConv, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply]
      simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      exact rat_braid_entry_s2 h01 h12 h02
  | s12 =>
      dsimp only [steinbergConv, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply]
      simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      simp only [Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
  | s21 =>
      dsimp only [steinbergConv, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply]
      simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      simp only [Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]
  | w0 =>
      dsimp only [steinbergConv, minimalSchubertKernel, sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply]
      simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
      simp only [Rat.mul_neg, Rat.neg_neg, Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private def weylInv : WeylS3 → WeylS3
  | .e => .e
  | .s1 => .s1
  | .s2 => .s2
  | .s12 => .s21
  | .s21 => .s12
  | .w0 => .w0

private theorem weyl_mul_inv_left (u v : WeylS3) :
    WeylS3.mul u (WeylS3.mul (weylInv u) v) = v := by
  cases u <;> cases v <;> rfl

private theorem minimalSchubertKernel_braid {t : Fin 3 → Rat} (ht : DistinctTorus t) :
    steinbergConv (minimalSchubertKernel t .s1)
      (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)) =
    steinbergConv (minimalSchubertKernel t .s2)
      (steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2)) := by
  funext u w
  have hL := steinbergConv_equiv
    (fun τ => minimalSchubertKernel τ .s1)
    (fun τ => steinbergConv (minimalSchubertKernel τ .s2) (minimalSchubertKernel τ .s1))
    (fun τ => minimalSchubertKernel_equiv τ .s1)
    (fun τ => steinbergConv_equiv
      (fun σ => minimalSchubertKernel σ .s2)
      (fun σ => minimalSchubertKernel σ .s1)
      (fun σ => minimalSchubertKernel_equiv σ .s2)
      (fun σ => minimalSchubertKernel_equiv σ .s1) τ)
    t u .e (WeylS3.mul (weylInv u) w)
  have hR := steinbergConv_equiv
    (fun τ => minimalSchubertKernel τ .s2)
    (fun τ => steinbergConv (minimalSchubertKernel τ .s1) (minimalSchubertKernel τ .s2))
    (fun τ => minimalSchubertKernel_equiv τ .s2)
    (fun τ => steinbergConv_equiv
      (fun σ => minimalSchubertKernel σ .s1)
      (fun σ => minimalSchubertKernel σ .s2)
      (fun σ => minimalSchubertKernel_equiv σ .s1)
      (fun σ => minimalSchubertKernel_equiv σ .s2) τ)
    t u .e (WeylS3.mul (weylInv u) w)
  have hu : WeylS3.mul u .e = u := by cases u <;> rfl
  rw [hu, weyl_mul_inv_left] at hL hR
  rw [← hL, ← hR]
  exact minimalSchubertKernel_braid_at_e (distinctTorus_act ht u) (WeylS3.mul (weylInv u) w)

private theorem minimalConv_schubertKernel {t : Fin 3 → Rat} (ht : DistinctTorus t)
    (s : SimpleRefl) (w : WeylS3) :
    steinbergConv (minimalSchubertKernel t s) (schubertKernel t w) =
    schubertKernel t (demazureLeftStep s w) := by
  cases s with
  | s1 =>
      cases w with
      | e => exact steinbergConv_diag_right _
      | s1 => exact minimalSchubertKernel_idem ht .s1
      | s2 => rfl
      | s12 =>
          change steinbergConv (minimalSchubertKernel t .s1)
            (steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2)) =
            steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2)
          rw [← steinbergConv_assoc, minimalSchubertKernel_idem ht .s1]
      | s21 => rfl
      | w0 =>
          change steinbergConv (minimalSchubertKernel t .s1)
            (steinbergConv (minimalSchubertKernel t .s1)
              (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1))) =
            steinbergConv (minimalSchubertKernel t .s1)
              (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1))
          rw [← steinbergConv_assoc, minimalSchubertKernel_idem ht .s1]
  | s2 =>
      cases w with
      | e => exact steinbergConv_diag_right _
      | s1 => rfl
      | s2 => exact minimalSchubertKernel_idem ht .s2
      | s12 => exact (minimalSchubertKernel_braid ht).symm
      | s21 =>
          change steinbergConv (minimalSchubertKernel t .s2)
            (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)) =
            steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)
          rw [← steinbergConv_assoc, minimalSchubertKernel_idem ht .s2]
      | w0 =>
          change steinbergConv (minimalSchubertKernel t .s2)
            (steinbergConv (minimalSchubertKernel t .s1)
              (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1))) =
            steinbergConv (minimalSchubertKernel t .s1)
              (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1))
          rw [minimalSchubertKernel_braid ht, ← steinbergConv_assoc,
              minimalSchubertKernel_idem ht .s2, ← minimalSchubertKernel_braid ht]

private theorem bsConvKernel_eq_schubert {t : Fin 3 → Rat} (ht : DistinctTorus t)
    (word : List SimpleRefl) :
    bsConvKernel t word = schubertKernel t (demazureProd word) := by
  induction word with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [bsConvKernel, demazureProd]
      rw [ih, minimalConv_schubertKernel ht]

private theorem applyKernel_diag_one (u : WeylS3) :
    applyKernel diagKernel (fun _ => 1) u = 1 := by
  cases u <;>
    (dsimp only [applyKernel, diagKernel, sumS3];
     simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero])

private theorem applyKernel_minimal_one {t : Fin 3 → Rat} (ht : DistinctTorus t)
    (s : SimpleRefl) (u : WeylS3) :
    applyKernel (minimalSchubertKernel t s) (fun _ => 1) u = 1 := by
  rw [applyKernel_minimal]
  cases s with
  | s1 =>
      dsimp only
      rw [Rat.mul_one, Rat.mul_one]
      exact rat_add_sub_cancel_inv (distinctTorus_apply_ne ht u ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  | s2 =>
      dsimp only
      rw [Rat.mul_one, Rat.mul_one]
      exact rat_add_sub_cancel_inv (distinctTorus_apply_ne ht u ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))

private theorem applyKernel_bs_one {t : Fin 3 → Rat} (ht : DistinctTorus t)
    (word : List SimpleRefl) (u : WeylS3) :
    applyKernel (bsConvKernel t word) (fun _ => 1) u = 1 := by
  induction word generalizing u with
  | nil => exact applyKernel_diag_one u
  | cons s rest ih =>
      dsimp only [bsConvKernel]
      rw [applyKernel_conv]
      have hfun : applyKernel (bsConvKernel t rest) (fun _ => 1) = fun _ => 1 := by
        funext v; exact ih v
      rw [hfun]
      exact applyKernel_minimal_one ht s u

private theorem bruhat_S3_invariant_iff (w : WeylS3) :
    (∀ g v : WeylS3, bruhatLe (WeylS3.mul g v) w = bruhatLe v w) ↔ w = .w0 := by
  constructor
  · intro h
    cases w with
    | w0 => rfl
    | e => have h0 := h .w0 .e; exact absurd h0 (by decide)
    | s1 => have h0 := h .w0 .e; exact absurd h0 (by decide)
    | s2 => have h0 := h .w0 .e; exact absurd h0 (by decide)
    | s12 => have h0 := h .w0 .e; exact absurd h0 (by decide)
    | s21 => have h0 := h .w0 .e; exact absurd h0 (by decide)
  · intro hw g v
    subst hw
    cases g <;> cases v <;> rfl

/-! ### Section 5: Pillar 4 — Bruhat Support and Intertwining with Demazure Operators -/

private theorem schubertKernel_bruhat_zero (t : Fin 3 → Rat) (w v : WeylS3)
    (h : bruhatLe v w = false) :
    schubertKernel t w .e v = 0 := by
  cases w <;> cases v <;> (try exact absurd h (by decide)) <;>
    (dsimp only [schubertKernel, steinbergConv, diagKernel, minimalSchubertKernel, sumS3,
                 WeylS3.mul, SimpleRefl.toWeyl];
     simp only [reduceCtorEq, ↓reduceIte, Rat.zero_mul, Rat.mul_zero, Rat.add_zero])

private theorem rat_intCast_ne_zero {n : Int} (hn : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro h
  have h0 : ((n : Int) : Rat) = ((0 : Int) : Rat) := h
  exact hn (Rat.intCast_inj.mp h0)

private theorem rat_ne_zero_of_mul {c x : Rat} (h : c * x ≠ 0) : x ≠ 0 := by
  intro hx
  rw [hx, Rat.mul_zero] at h
  exact h rfl

private theorem concreteTorus_bruhat_iff (w v : WeylS3) :
    schubertKernel concreteTorus w .e v ≠ 0 ↔ bruhatLe v w = true := by
  have hct0 : concreteTorus ⟨0, by decide⟩ = ((2 : Int) : Rat) := rfl
  have hct1 : concreteTorus ⟨1, by decide⟩ = ((3 : Int) : Rat) := rfl
  have hct2 : concreteTorus ⟨2, by decide⟩ = ((5 : Int) : Rat) := rfl
  have h23 : ((2 : Int) : Rat) - ((3 : Int) : Rat) = ((-1 : Int) : Rat) := (Rat.intCast_sub 2 3).symm
  have h32 : ((3 : Int) : Rat) - ((2 : Int) : Rat) = ((1 : Int) : Rat) := (Rat.intCast_sub 3 2).symm
  have h35 : ((3 : Int) : Rat) - ((5 : Int) : Rat) = ((-2 : Int) : Rat) := (Rat.intCast_sub 3 5).symm
  have h53 : ((5 : Int) : Rat) - ((3 : Int) : Rat) = ((2 : Int) : Rat) := (Rat.intCast_sub 5 3).symm
  have h25 : ((2 : Int) : Rat) - ((5 : Int) : Rat) = ((-3 : Int) : Rat) := (Rat.intCast_sub 2 5).symm
  have h52 : ((5 : Int) : Rat) - ((2 : Int) : Rat) = ((3 : Int) : Rat) := (Rat.intCast_sub 5 2).symm
  have h1eq : ((1 : Int) : Rat) = 1 := rfl
  have hi1 : (((1 : Int) : Rat))⁻¹ = ((1 : Int) : Rat) := by
    have h1 := Rat.mul_inv_cancel ((1 : Int) : Rat) (rat_intCast_ne_zero (by decide))
    rw [h1eq, Rat.one_mul] at h1
    exact h1.trans h1eq.symm
  have him1 : (((-1 : Int) : Rat))⁻¹ = ((-1 : Int) : Rat) := by
    have hne : ((-1 : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by decide)
    have hmul : ((-1 : Int) : Rat) * ((-1 : Int) : Rat) = 1 :=
      (Rat.intCast_mul (-1) (-1)).symm.trans h1eq
    have h1 := congrArg (fun z => (((-1 : Int) : Rat))⁻¹ * z) hmul
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h1
    exact h1.symm
  have hm2 : ((2 : Int) : Rat) * (((-2 : Int) : Rat))⁻¹ = ((-1 : Int) : Rat) := by
    have hne : ((-2 : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by decide)
    have hneg : ((2 : Int) : Rat) = -((-2 : Int) : Rat) := by rw [← Rat.intCast_neg]; rfl
    rw [hneg, Rat.neg_mul, Rat.mul_inv_cancel _ hne]; rfl
  have hm3 : ((3 : Int) : Rat) * (((-3 : Int) : Rat))⁻¹ = ((-1 : Int) : Rat) := by
    have hne : ((-3 : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (by decide)
    have hneg : ((3 : Int) : Rat) = -((-3 : Int) : Rat) := by rw [← Rat.intCast_neg]; rfl
    rw [hneg, Rat.neg_mul, Rat.mul_inv_cancel _ hne]; rfl
  have hm2_l : ∀ z : Rat, ((2 : Int) : Rat) * ((((-2 : Int) : Rat))⁻¹ * z) = ((-1 : Int) : Rat) * z := by
    intro z; rw [← Rat.mul_assoc, hm2]
  have hm3_l : ∀ z : Rat, ((3 : Int) : Rat) * ((((-3 : Int) : Rat))⁻¹ * z) = ((-1 : Int) : Rat) * z := by
    intro z; rw [← Rat.mul_assoc, hm3]
  have hm2_r : ∀ z : Rat, (((-2 : Int) : Rat))⁻¹ * (((2 : Int) : Rat) * z) = ((-1 : Int) : Rat) * z := by
    intro z; rw [← Rat.mul_assoc, Rat.mul_comm _ ((2 : Int) : Rat), hm2]
  have hm3_r : ∀ z : Rat, (((-3 : Int) : Rat))⁻¹ * (((3 : Int) : Rat) * z) = ((-1 : Int) : Rat) * z := by
    intro z; rw [← Rat.mul_assoc, Rat.mul_comm _ ((3 : Int) : Rat), hm3]
  by_cases hb : bruhatLe v w = true
  · rw [hb]
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    apply rat_ne_zero_of_mul (c := ((36 : Int) : Rat))
    have h36 : ((36 : Int) : Rat) = ((2 : Int) : Rat) * ((2 : Int) : Rat) * ((3 : Int) : Rat) * ((3 : Int) : Rat) := by
      simp only [← Rat.intCast_mul]; rfl
    cases w <;> cases v <;> (try exact absurd hb (by decide)) <;>
      (dsimp only [schubertKernel, steinbergConv, diagKernel, minimalSchubertKernel,
                   sumS3, WeylS3.mul, SimpleRefl.toWeyl, WeylS3.apply];
       simp only [reduceCtorEq, ↓reduceIte, hct0, hct1, hct2, h23, h32, h35, h53, h25, h52,
                  hi1, him1, Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero];
       rw [h36];
       simp only [Rat.mul_add, Rat.mul_neg, Rat.neg_mul, Rat.neg_neg,
                  Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm,
                  hm3, hm2_l, hm3_l, hm2_r, hm3_r, Rat.mul_one];
       simp only [← Rat.intCast_neg, ← Rat.intCast_mul, ← Rat.intCast_add];
       exact rat_intCast_ne_zero (by decide))
  · have hbf : bruhatLe v w = false := by cases h : bruhatLe v w <;> simp_all
    rw [schubertKernel_bruhat_zero concreteTorus w v hbf, hbf]
    exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩

private theorem ratSumRange_congr (n : Nat) {f g : Nat → Rat} (h : ∀ k, k < n → f k = g k) :
    ratSumRange n f = ratSumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [ratSumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem ratSumRange_zero_fun (n : Nat) :
    ratSumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [ratSumRange]
      rw [ih, Rat.add_zero]

private theorem ratSumRange_eq_zero (n : Nat) {f : Nat → Rat} (h : ∀ k, k < n → f k = 0) :
    ratSumRange n f = 0 := by
  rw [ratSumRange_congr n h, ratSumRange_zero_fun]

private theorem ratSumRange_succ (n : Nat) (f : Nat → Rat) :
    ratSumRange (n + 1) f = ratSumRange n f + f n := rfl

private theorem ratSumRange_add (n : Nat) (f g : Nat → Rat) :
    ratSumRange n (fun k => f k + g k) = ratSumRange n f + ratSumRange n g := by
  induction n with
  | zero => exact (Rat.add_zero 0).symm
  | succ k ih =>
      dsimp only [ratSumRange]
      rw [ih]
      simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

private theorem ratSumRange_sub (n : Nat) (f g : Nat → Rat) :
    ratSumRange n (fun k => f k - g k) = ratSumRange n f - ratSumRange n g := by
  induction n with
  | zero =>
      dsimp only [ratSumRange]
      rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]
  | succ k ih =>
      dsimp only [ratSumRange]
      rw [ih, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
      simp only [Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

private theorem ratSumRange_mul_left (c : Rat) (n : Nat) (f : Nat → Rat) :
    ratSumRange n (fun k => c * f k) = c * ratSumRange n f := by
  induction n with
  | zero => exact (Rat.mul_zero c).symm
  | succ k ih =>
      dsimp only [ratSumRange]
      rw [ih, Rat.mul_add]

private theorem ratSumRange_succ_front (n : Nat) (f : Nat → Rat) :
    ratSumRange (n + 1) f = f 0 + ratSumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero =>
      dsimp only [ratSumRange]
      rw [Rat.zero_add, Rat.add_zero]
  | succ k ih =>
      rw [ratSumRange_succ (k + 1) f, ih, ratSumRange_succ k (fun i => f (i + 1)), Rat.add_assoc]

private theorem ratSumRange_swap (m n : Nat) (f : Nat → Nat → Rat) :
    ratSumRange m (fun i => ratSumRange n (fun j => f i j)) =
    ratSumRange n (fun j => ratSumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp only [ratSumRange]
      exact (ratSumRange_zero_fun n).symm
  | succ k ih =>
      dsimp only [ratSumRange]
      rw [ih, ← ratSumRange_add]

private theorem totalDegLe_demazureOp (d : Nat) (s : SimpleRefl) (p : Series3)
    (hp : TotalDegLe d p) :
    TotalDegLe d (demazureOp s p) := by
  intro a b c habc
  cases s with
  | s1 =>
      dsimp only [demazureOp]
      have h1 : sumInterval (Nat.max a b) (a + b) (fun r => p r (a + b - r) c) = 0 := by
        dsimp only [sumInterval]
        rw [sumRange_congr _ (fun k hk => hp (Nat.max a b + k) (a + b - (Nat.max a b + k)) c (by omega))]
        exact sumRange_zero_fun _
      have h2 : sumRange (Nat.min a b) (fun r => p r (a + b - r) c) = 0 := by
        rw [sumRange_congr _ (fun r hr => hp r (a + b - r) c (by omega))]
        exact sumRange_zero_fun _
      rw [h1, h2]
      rfl
  | s2 =>
      dsimp only [demazureOp]
      have h1 : sumInterval (Nat.max b c) (b + c) (fun r => p a r (b + c - r)) = 0 := by
        dsimp only [sumInterval]
        rw [sumRange_congr _ (fun k hk => hp a (Nat.max b c + k) (b + c - (Nat.max b c + k)) (by omega))]
        exact sumRange_zero_fun _
      have h2 : sumRange (Nat.min b c) (fun r => p a r (b + c - r)) = 0 := by
        rw [sumRange_congr _ (fun r hr => hp a r (b + c - r) (by omega))]
        exact sumRange_zero_fun _
      rw [h1, h2]
      rfl

private theorem totalDegLe_demazureWord (d : Nat) (word : List SimpleRefl) (p : Series3)
    (hp : TotalDegLe d p) :
    TotalDegLe d (demazureWord word p) := by
  induction word with
  | nil => exact hp
  | cons s rest ih =>
      dsimp only [demazureWord]
      exact totalDegLe_demazureOp d s (demazureWord rest p) ih

private theorem evalPolyAt_sub (d : Nat) (p q : Series3) (x y z : Rat) :
    evalPolyAt d (subSeries p q) x y z = evalPolyAt d p x y z - evalPolyAt d q x y z := by
  dsimp only [evalPolyAt, subSeries]
  rw [← ratSumRange_sub]
  apply ratSumRange_congr
  intro a _
  rw [← ratSumRange_sub]
  apply ratSumRange_congr
  intro b _
  rw [← ratSumRange_sub]
  apply ratSumRange_congr
  intro c _
  have hcast : ((p a b c - q a b c : Int) : Rat) = (p a b c : Rat) - (q a b c : Rat) :=
    Rat.intCast_sub (p a b c) (q a b c)
  rw [hcast, rat_sub_distrib_mul, rat_sub_distrib_mul, rat_sub_distrib_mul]

private theorem evalPolyAt_mulT1 (d : Nat) (p : Series3) (hp : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d + 1) (mulT1 p) x y z = x * evalPolyAt d p x y z := by
  dsimp only [evalPolyAt]
  rw [ratSumRange_succ_front]
  have h0 : ratSumRange (d + 2) (fun b => ratSumRange (d + 2) (fun c =>
      ((mulT1 p 0 b c : Int) : Rat) * ratPow x 0 * ratPow y b * ratPow z c)) = 0 :=
    ratSumRange_eq_zero (d + 2) (fun b _ =>
      ratSumRange_eq_zero (d + 2) (fun c _ => by
        dsimp only [mulT1]
        have hcz : ((0 : Int) : Rat) = 0 := rfl
        rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]))
  rw [h0, Rat.zero_add, ← ratSumRange_mul_left]
  apply ratSumRange_congr
  intro a _
  rw [← ratSumRange_mul_left, ratSumRange_succ (d + 1)]
  have hb_last : ratSumRange (d + 2) (fun c =>
      ((mulT1 p (a + 1) (d + 1) c : Int) : Rat) * ratPow x (a + 1) * ratPow y (d + 1) * ratPow z c) = 0 :=
    ratSumRange_eq_zero (d + 2) (fun c _ => by
      dsimp only [mulT1]
      rw [hp a (d + 1) c (by omega)]
      have hcz : ((0 : Int) : Rat) = 0 := rfl
      rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul])
  rw [hb_last, Rat.add_zero]
  apply ratSumRange_congr
  intro b _
  rw [← ratSumRange_mul_left, ratSumRange_succ (d + 1)]
  have hc_last : ((mulT1 p (a + 1) b (d + 1) : Int) : Rat) * ratPow x (a + 1) * ratPow y b * ratPow z (d + 1) = 0 := by
    dsimp only [mulT1]
    rw [hp a b (d + 1) (by omega)]
    have hcz : ((0 : Int) : Rat) = 0 := rfl
    rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
  rw [hc_last, Rat.add_zero]
  apply ratSumRange_congr
  intro c _
  dsimp only [mulT1, ratPow]
  simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private theorem evalPolyAt_mulT2 (d : Nat) (p : Series3) (hp : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d + 1) (mulT2 p) x y z = y * evalPolyAt d p x y z := by
  dsimp only [evalPolyAt]
  rw [← ratSumRange_mul_left, ratSumRange_succ (d + 1)]
  have ha_last : ratSumRange (d + 2) (fun b => ratSumRange (d + 2) (fun c =>
      ((mulT2 p (d + 1) b c : Int) : Rat) * ratPow x (d + 1) * ratPow y b * ratPow z c)) = 0 :=
    ratSumRange_eq_zero (d + 2) (fun b _ =>
      ratSumRange_eq_zero (d + 2) (fun c _ => by
        cases b with
        | zero =>
            dsimp only [mulT2]
            have hcz : ((0 : Int) : Rat) = 0 := rfl
            rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
        | succ b' =>
            dsimp only [mulT2]
            rw [hp (d + 1) b' c (by omega)]
            have hcz : ((0 : Int) : Rat) = 0 := rfl
            rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]))
  rw [ha_last, Rat.add_zero]
  apply ratSumRange_congr
  intro a _
  rw [ratSumRange_succ_front]
  have hb0 : ratSumRange (d + 2) (fun c =>
      ((mulT2 p a 0 c : Int) : Rat) * ratPow x a * ratPow y 0 * ratPow z c) = 0 :=
    ratSumRange_eq_zero (d + 2) (fun c _ => by
      dsimp only [mulT2]
      have hcz : ((0 : Int) : Rat) = 0 := rfl
      rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul])
  rw [hb0, Rat.zero_add, ← ratSumRange_mul_left]
  apply ratSumRange_congr
  intro b _
  rw [← ratSumRange_mul_left, ratSumRange_succ (d + 1)]
  have hc_last : ((mulT2 p a (b + 1) (d + 1) : Int) : Rat) * ratPow x a * ratPow y (b + 1) * ratPow z (d + 1) = 0 := by
    dsimp only [mulT2]
    rw [hp a b (d + 1) (by omega)]
    have hcz : ((0 : Int) : Rat) = 0 := rfl
    rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
  rw [hc_last, Rat.add_zero]
  apply ratSumRange_congr
  intro c _
  dsimp only [mulT2, ratPow]
  simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private theorem evalPolyAt_mulT3 (d : Nat) (p : Series3) (hp : TotalDegLe d p) (x y z : Rat) :
    evalPolyAt (d + 1) (mulT3 p) x y z = z * evalPolyAt d p x y z := by
  dsimp only [evalPolyAt]
  rw [← ratSumRange_mul_left, ratSumRange_succ (d + 1)]
  have ha_last : ratSumRange (d + 2) (fun b => ratSumRange (d + 2) (fun c =>
      ((mulT3 p (d + 1) b c : Int) : Rat) * ratPow x (d + 1) * ratPow y b * ratPow z c)) = 0 :=
    ratSumRange_eq_zero (d + 2) (fun b _ =>
      ratSumRange_eq_zero (d + 2) (fun c _ => by
        cases c with
        | zero =>
            dsimp only [mulT3]
            have hcz : ((0 : Int) : Rat) = 0 := rfl
            rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
        | succ c' =>
            dsimp only [mulT3]
            rw [hp (d + 1) b c' (by omega)]
            have hcz : ((0 : Int) : Rat) = 0 := rfl
            rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]))
  rw [ha_last, Rat.add_zero]
  apply ratSumRange_congr
  intro a _
  rw [← ratSumRange_mul_left, ratSumRange_succ (d + 1)]
  have hb_last : ratSumRange (d + 2) (fun c =>
      ((mulT3 p a (d + 1) c : Int) : Rat) * ratPow x a * ratPow y (d + 1) * ratPow z c) = 0 :=
    ratSumRange_eq_zero (d + 2) (fun c _ => by
      cases c with
      | zero =>
          dsimp only [mulT3]
          have hcz : ((0 : Int) : Rat) = 0 := rfl
          rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
      | succ c' =>
          dsimp only [mulT3]
          rw [hp a (d + 1) c' (by omega)]
          have hcz : ((0 : Int) : Rat) = 0 := rfl
          rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul])
  rw [hb_last, Rat.add_zero]
  apply ratSumRange_congr
  intro b _
  rw [ratSumRange_succ_front]
  have hc0 : ((mulT3 p a b 0 : Int) : Rat) * ratPow x a * ratPow y b * ratPow z 0 = 0 := by
    dsimp only [mulT3]
    have hcz : ((0 : Int) : Rat) = 0 := rfl
    rw [hcz, Rat.zero_mul, Rat.zero_mul, Rat.zero_mul]
  rw [hc0, Rat.zero_add, ← ratSumRange_mul_left]
  apply ratSumRange_congr
  intro c _
  dsimp only [mulT3, ratPow]
  simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private theorem evalPolyAt_refl_s1 (d : Nat) (p : Series3) (x y z : Rat) :
    evalPolyAt d (reflAct .s1 p) x y z = evalPolyAt d p y x z := by
  dsimp only [evalPolyAt, reflAct]
  rw [ratSumRange_swap]
  apply ratSumRange_congr
  intro b _
  apply ratSumRange_congr
  intro a _
  apply ratSumRange_congr
  intro c _
  simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private theorem evalPolyAt_refl_s2 (d : Nat) (p : Series3) (x y z : Rat) :
    evalPolyAt d (reflAct .s2 p) x y z = evalPolyAt d p x z y := by
  dsimp only [evalPolyAt, reflAct]
  apply ratSumRange_congr
  intro a _
  rw [ratSumRange_swap]
  apply ratSumRange_congr
  intro c _
  apply ratSumRange_congr
  intro b _
  simp only [Rat.mul_assoc, Rat.mul_comm, rat_mul_left_comm]

private theorem totalDegLe_reflAct (d : Nat) (s : SimpleRefl) (p : Series3)
    (hp : TotalDegLe d p) :
    TotalDegLe d (reflAct s p) := by
  intro a b c habc
  cases s with
  | s1 => exact hp b a c (by omega)
  | s2 => exact hp a c b (by omega)

private theorem intertwine_step_s1 (d : Nat) (p : Series3) (hp : TotalDegLe d p)
    (x y z : Rat) (hxy : x ≠ y) :
    x * (x - y)⁻¹ * evalPolyAt d p x y z + (-y) * (x - y)⁻¹ * evalPolyAt d p y x z =
    evalPolyAt d (demazureOp .s1 p) x y z := by
  have hne : x - y ≠ 0 := rat_sub_ne_zero hxy
  apply rat_cancel_mul_left hne
  have hLHS : (x - y) * (x * (x - y)⁻¹ * evalPolyAt d p x y z + (-y) * (x - y)⁻¹ * evalPolyAt d p y x z) =
      x * evalPolyAt d p x y z - y * evalPolyAt d p y x z := by
    rw [Rat.mul_add]
    have t1 : (x - y) * (x * (x - y)⁻¹ * evalPolyAt d p x y z) = x * evalPolyAt d p x y z := by
      calc _ = ((x - y) * (x - y)⁻¹) * (x * evalPolyAt d p x y z) := by
                simp only [Rat.mul_assoc, rat_mul_left_comm]
        _ = 1 * (x * evalPolyAt d p x y z) := by rw [Rat.mul_inv_cancel _ hne]
        _ = _ := Rat.one_mul _
    have t2 : (x - y) * ((-y) * (x - y)⁻¹ * evalPolyAt d p y x z) = -(y * evalPolyAt d p y x z) := by
      calc _ = -(((x - y) * (x - y)⁻¹) * (y * evalPolyAt d p y x z)) := by
                simp only [Rat.neg_mul, Rat.mul_neg, Rat.mul_assoc, rat_mul_left_comm]
        _ = -(1 * (y * evalPolyAt d p y x z)) := by rw [Rat.mul_inv_cancel _ hne]
        _ = _ := by rw [Rat.one_mul]
    rw [t1, t2, ← Rat.sub_eq_add_neg]
  rw [hLHS]
  have hD := congrArg (fun q => evalPolyAt (d + 1) q x y z) (mulSub12_demazureOp_s1 p)
  dsimp only [mulSub12] at hD
  rw [evalPolyAt_sub, evalPolyAt_sub,
      evalPolyAt_mulT1 d (demazureOp .s1 p) (totalDegLe_demazureOp d .s1 p hp),
      evalPolyAt_mulT2 d (demazureOp .s1 p) (totalDegLe_demazureOp d .s1 p hp),
      evalPolyAt_mulT1 d p hp,
      evalPolyAt_mulT2 d (reflAct .s1 p) (totalDegLe_reflAct d .s1 p hp),
      evalPolyAt_refl_s1, ← rat_sub_distrib_mul] at hD
  exact hD.symm

private theorem intertwine_step_s2 (d : Nat) (p : Series3) (hp : TotalDegLe d p)
    (x y z : Rat) (hyz : y ≠ z) :
    y * (y - z)⁻¹ * evalPolyAt d p x y z + (-z) * (y - z)⁻¹ * evalPolyAt d p x z y =
    evalPolyAt d (demazureOp .s2 p) x y z := by
  have hne : y - z ≠ 0 := rat_sub_ne_zero hyz
  apply rat_cancel_mul_left hne
  have hLHS : (y - z) * (y * (y - z)⁻¹ * evalPolyAt d p x y z + (-z) * (y - z)⁻¹ * evalPolyAt d p x z y) =
      y * evalPolyAt d p x y z - z * evalPolyAt d p x z y := by
    rw [Rat.mul_add]
    have t1 : (y - z) * (y * (y - z)⁻¹ * evalPolyAt d p x y z) = y * evalPolyAt d p x y z := by
      calc _ = ((y - z) * (y - z)⁻¹) * (y * evalPolyAt d p x y z) := by
                simp only [Rat.mul_assoc, rat_mul_left_comm]
        _ = 1 * (y * evalPolyAt d p x y z) := by rw [Rat.mul_inv_cancel _ hne]
        _ = _ := Rat.one_mul _
    have t2 : (y - z) * ((-z) * (y - z)⁻¹ * evalPolyAt d p x z y) = -(z * evalPolyAt d p x z y) := by
      calc _ = -(((y - z) * (y - z)⁻¹) * (z * evalPolyAt d p x z y)) := by
                simp only [Rat.neg_mul, Rat.mul_neg, Rat.mul_assoc, rat_mul_left_comm]
        _ = -(1 * (z * evalPolyAt d p x z y)) := by rw [Rat.mul_inv_cancel _ hne]
        _ = _ := by rw [Rat.one_mul]
    rw [t1, t2, ← Rat.sub_eq_add_neg]
  rw [hLHS]
  have hD := congrArg (fun q => evalPolyAt (d + 1) q x y z) (mulSub23_demazureOp_s2 p)
  dsimp only [mulSub23] at hD
  rw [evalPolyAt_sub, evalPolyAt_sub,
      evalPolyAt_mulT2 d (demazureOp .s2 p) (totalDegLe_demazureOp d .s2 p hp),
      evalPolyAt_mulT3 d (demazureOp .s2 p) (totalDegLe_demazureOp d .s2 p hp),
      evalPolyAt_mulT2 d p hp,
      evalPolyAt_mulT3 d (reflAct .s2 p) (totalDegLe_reflAct d .s2 p hp),
      evalPolyAt_refl_s2, ← rat_sub_distrib_mul] at hD
  exact hD.symm

private theorem intertwine_step (d : Nat) (p : Series3) (hp : TotalDegLe d p)
    {t : Fin 3 → Rat} (ht : DistinctTorus t) (s : SimpleRefl) (u : WeylS3) :
    applyKernel (minimalSchubertKernel t s) (evalPolyOrbit d p t) u =
    evalPolyOrbit d (demazureOp s p) t u := by
  rw [applyKernel_minimal]
  dsimp only [evalPolyOrbit]
  cases s with
  | s1 =>
      dsimp only
      have h0 : (WeylS3.mul u SimpleRefl.s1.toWeyl).apply ⟨0, by decide⟩ = u.apply ⟨1, by decide⟩ := by
        cases u <;> rfl
      have h1 : (WeylS3.mul u SimpleRefl.s1.toWeyl).apply ⟨1, by decide⟩ = u.apply ⟨0, by decide⟩ := by
        cases u <;> rfl
      have h2 : (WeylS3.mul u SimpleRefl.s1.toWeyl).apply ⟨2, by decide⟩ = u.apply ⟨2, by decide⟩ := by
        cases u <;> rfl
      rw [h0, h1, h2]
      exact intertwine_step_s1 d p hp _ _ _
        (distinctTorus_apply_ne ht u ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  | s2 =>
      dsimp only
      have h0 : (WeylS3.mul u SimpleRefl.s2.toWeyl).apply ⟨0, by decide⟩ = u.apply ⟨0, by decide⟩ := by
        cases u <;> rfl
      have h1 : (WeylS3.mul u SimpleRefl.s2.toWeyl).apply ⟨1, by decide⟩ = u.apply ⟨2, by decide⟩ := by
        cases u <;> rfl
      have h2 : (WeylS3.mul u SimpleRefl.s2.toWeyl).apply ⟨2, by decide⟩ = u.apply ⟨1, by decide⟩ := by
        cases u <;> rfl
      rw [h0, h1, h2]
      exact intertwine_step_s2 d p hp _ _ _
        (distinctTorus_apply_ne ht u ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))

private theorem intertwine_word (d : Nat) (p : Series3) (hp : TotalDegLe d p)
    {t : Fin 3 → Rat} (ht : DistinctTorus t) (word : List SimpleRefl) (u : WeylS3) :
    applyKernel (bsConvKernel t word) (evalPolyOrbit d p t) u =
    evalPolyOrbit d (demazureWord word p) t u := by
  induction word generalizing u with
  | nil =>
      dsimp only [bsConvKernel, demazureWord, applyKernel, diagKernel, sumS3]
      cases u <;> simp [Rat.zero_mul, Rat.one_mul, Rat.zero_add, Rat.add_zero]
  | cons s rest ih =>
      dsimp only [bsConvKernel, demazureWord]
      rw [applyKernel_conv]
      have hfun : applyKernel (bsConvKernel t rest) (evalPolyOrbit d p t) =
          evalPolyOrbit d (demazureWord rest p) t := by
        funext v; exact ih v
      rw [hfun]
      exact intertwine_step d (demazureWord rest p) (totalDegLe_demazureWord d rest p hp) ht s u

/-! ### Section 6: Final Assembly -/

private theorem main_proof :
    ((∀ w1 w2 : List SimpleRefl,
        demazureProd (w1 ++ w2) = demazureMul (demazureProd w1) (demazureProd w2)) ∧
     (∀ s : SimpleRefl, demazureProd [s, s] = demazureProd [s]) ∧
     (demazureProd [.s1, .s2, .s1] = .w0 ∧ demazureProd [.s2, .s1, .s2] = .w0) ∧
     (∀ word : List SimpleRefl, word.length = (wordProd word).len →
        demazureProd word = wordProd word)) ∧
    ((∀ p : Series3,
        mulSub12 (demazureOp .s1 p) = subSeries (mulT1 p) (mulT2 (reflAct .s1 p)) ∧
        mulSub23 (demazureOp .s2 p) = subSeries (mulT2 p) (mulT3 (reflAct .s2 p))) ∧
     (∀ (s : SimpleRefl) (p : Series3), demazureOp s (demazureOp s p) = demazureOp s p) ∧
     (∀ p : Series3,
        demazureOp .s1 (demazureOp .s2 (demazureOp .s1 p)) =
        demazureOp .s2 (demazureOp .s1 (demazureOp .s2 p))) ∧
     (∀ (word : List SimpleRefl) (p : Series3),
        demazureWord word p = demazureWeyl (demazureProd word) p) ∧
     (∀ (s : SimpleRefl) (g p : Series3),
        reflAct s g = g → demazureOp s (mulSeries g p) = mulSeries g (demazureOp s p)) ∧
     (∀ word : List SimpleRefl, demazureWord word oneSeries = oneSeries)) ∧
    ((∀ A B C : SteinbergKernel,
        steinbergConv (steinbergConv A B) C = steinbergConv A (steinbergConv B C)) ∧
     (∀ A : SteinbergKernel,
        steinbergConv diagKernel A = A ∧ steinbergConv A diagKernel = A) ∧
     (∀ (t : Fin 3 → Rat), DistinctTorus t →
        (∀ s : SimpleRefl,
          steinbergConv (minimalSchubertKernel t s) (minimalSchubertKernel t s) =
          minimalSchubertKernel t s) ∧
        (steinbergConv (minimalSchubertKernel t .s1)
          (steinbergConv (minimalSchubertKernel t .s2) (minimalSchubertKernel t .s1)) =
         steinbergConv (minimalSchubertKernel t .s2)
          (steinbergConv (minimalSchubertKernel t .s1) (minimalSchubertKernel t .s2))) ∧
        (∀ word : List SimpleRefl,
          bsConvKernel t word = schubertKernel t (demazureProd word)) ∧
        (∀ (word : List SimpleRefl) (u : WeylS3),
          applyKernel (bsConvKernel t word) (fun _ => 1) u = 1) ∧
        (∀ (g u v w : WeylS3),
          schubertKernel (fun i => t (g.apply i)) w u v =
          schubertKernel t w (WeylS3.mul g u) (WeylS3.mul g v))) ∧
     (∀ w : WeylS3,
        (∀ g v : WeylS3, bruhatLe (WeylS3.mul g v) w = bruhatLe v w) ↔ w = .w0)) ∧
    ((∀ (t : Fin 3 → Rat), DistinctTorus t → ∀ w v : WeylS3,
        bruhatLe v w = false → schubertKernel t w .e v = 0) ∧
     (∀ w v : WeylS3,
        schubertKernel concreteTorus w .e v ≠ 0 ↔ bruhatLe v w = true) ∧
     (∀ (d : Nat) (p : Series3), TotalDegLe d p →
        ∀ (t : Fin 3 → Rat), DistinctTorus t →
          ∀ (word : List SimpleRefl) (u : WeylS3),
            applyKernel (bsConvKernel t word) (evalPolyOrbit d p t) u =
            evalPolyOrbit d (demazureWord word p) t u)) :=
  ⟨⟨demazureProd_append, demazureProd_idem, ⟨rfl, rfl⟩, demazureProd_reduced⟩,
   ⟨fun p => ⟨mulSub12_demazureOp_s1 p, mulSub23_demazureOp_s2 p⟩,
    demazureOp_idem, demazureOp_braid, demazureWord_eq_weyl, demazureOp_projection, demazureWord_one⟩,
   ⟨steinbergConv_assoc,
    fun A => ⟨steinbergConv_diag_left A, steinbergConv_diag_right A⟩,
    fun t ht =>
      ⟨minimalSchubertKernel_idem ht, minimalSchubertKernel_braid ht,
       bsConvKernel_eq_schubert ht, applyKernel_bs_one ht,
       schubertKernel_equiv t⟩,
    bruhat_S3_invariant_iff⟩,
   ⟨fun t _ w v h => schubertKernel_bruhat_zero t w v h,
    concreteTorus_bruhat_iff,
    fun d p hp _ ht word u => intertwine_word d p hp ht word u⟩⟩

end OMA.S_mo_182581

theorem OMA.solution : type_of% @OMA.S_mo_182581.main :=
  OMA.S_mo_182581.main_proof
