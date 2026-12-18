import OMAStatements.S_mo_258246
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

open OMA.S_mo_258246

/-!
Complete proof of `OMA.S_mo_258246.main`.
-/

-- ============================================================================
-- Section 1: Basic properties of jacobiApply, jacobiIter, l2Inner, l2NormSq
-- ============================================================================

private lemma jacobiApply_support (a b : ℕ → ℚ) {N : ℕ} {v : ℕ → ℚ} (hv : HasSupport N v) :
    HasSupport (N + 1) (jacobiApply a b v) := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    dsimp only [jacobiApply]
    rw [hv m (by omega), hv (m + 1) (by omega), hv (m + 2) (by omega)]
    ring

private lemma basisVec_support (m : ℕ) : HasSupport (m + 1) (basisVec m) := by
  intro k hk
  dsimp only [basisVec]
  rw [if_neg (by omega)]

private lemma jacobiIter_support (a b : ℕ → ℚ) (k : ℕ) :
    HasSupport (k + 1) (jacobiIter a b k (basisVec 0)) := by
  induction k with
  | zero => exact basisVec_support 0
  | succ k ih => exact jacobiApply_support a b ih

private lemma hasSupport_mono {M N : ℕ} (hMN : M ≤ N) {v : ℕ → ℚ} (hv : HasSupport M v) :
    HasSupport N v := fun k hk => hv k (le_trans hMN hk)

private lemma l2Inner_eq_of_support_left {M N : ℕ} (hMN : M ≤ N) {u v : ℕ → ℚ}
    (hu : HasSupport M u) : l2Inner N u v = l2Inner M u v := by
  unfold l2Inner
  symm
  refine Finset.sum_subset (Finset.range_mono hMN) ?_
  intro k _ hkM
  have hge : M ≤ k := by
    rw [Finset.mem_range] at hkM
    omega
  rw [hu k hge, zero_mul]

private lemma l2Inner_jacobiApply (a b : ℕ → ℚ) {N : ℕ} {u v : ℕ → ℚ}
    (hu : HasSupport N u) (hv : HasSupport N v) :
    l2Inner (N + 1) u (jacobiApply a b v) = l2Inner (N + 1) (jacobiApply a b u) v := by
  have hgen : ∀ M,
      l2Inner (M + 1) u (jacobiApply a b v) - l2Inner (M + 1) (jacobiApply a b u) v =
        a M * (u M * v (M + 1) - u (M + 1) * v M) := by
    intro M
    induction M with
    | zero =>
      unfold l2Inner jacobiApply
      rw [Finset.sum_range_succ, Finset.sum_range_zero,
        Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    | succ M ih =>
      unfold l2Inner at ih ⊢
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ]
      have hsub : (∑ k ∈ Finset.range (M + 1), u k * jacobiApply a b v k) +
          u (M + 1) * jacobiApply a b v (M + 1) -
          ((∑ k ∈ Finset.range (M + 1), jacobiApply a b u k * v k) +
            jacobiApply a b u (M + 1) * v (M + 1)) =
          ((∑ k ∈ Finset.range (M + 1), u k * jacobiApply a b v k) -
            (∑ k ∈ Finset.range (M + 1), jacobiApply a b u k * v k)) +
          (u (M + 1) * jacobiApply a b v (M + 1) - jacobiApply a b u (M + 1) * v (M + 1)) := by ring
      rw [hsub, ih]
      dsimp only [jacobiApply]
      ring
  have hN := hgen N
  rw [hu N (le_refl N), hv N (le_refl N)] at hN
  linarith

private lemma jacobiApply_add (a b : ℕ → ℚ) (u v : ℕ → ℚ) :
    jacobiApply a b (fun k => u k + v k) = fun k => jacobiApply a b u k + jacobiApply a b v k := by
  funext k
  cases k <;> dsimp only [jacobiApply] <;> ring

private lemma jacobiApply_smul (a b : ℕ → ℚ) (c : ℚ) (v : ℕ → ℚ) :
    jacobiApply a b (fun k => c * v k) = fun k => c * jacobiApply a b v k := by
  funext k
  cases k <;> dsimp only [jacobiApply] <;> ring

private lemma jacobiApply_zero (a b : ℕ → ℚ) :
    jacobiApply a b (fun _ => 0) = fun _ => 0 := by
  funext k
  cases k <;> dsimp only [jacobiApply] <;> ring

private lemma l2Inner_jacobiIter_basisVec (a b : ℕ → ℚ) (i j : ℕ) :
    l2Inner (i + j + 1) (jacobiIter a b i (basisVec 0)) (jacobiIter a b j (basisVec 0)) =
      spectralMoment a b (i + j) := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add, jacobiIter]
    unfold l2Inner spectralMoment basisVec
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [if_neg hk0, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h0
  | succ i ih =>
    have hsup1 : HasSupport (i + j + 1) (jacobiIter a b i (basisVec 0)) :=
      hasSupport_mono (by omega) (jacobiIter_support a b i)
    have hsup2 : HasSupport (i + j + 1) (jacobiIter a b j (basisVec 0)) :=
      hasSupport_mono (by omega) (jacobiIter_support a b j)
    have heq : i + 1 + j + 1 = (i + j + 1) + 1 := by omega
    rw [heq]
    dsimp only [jacobiIter]
    rw [← l2Inner_jacobiApply a b hsup1 hsup2]
    have hidx : i + 1 + j = i + (j + 1) := by omega
    have heq2 : i + j + 1 + 1 = i + (j + 1) + 1 := by omega
    rw [heq2, hidx]
    exact ih (j + 1)

-- ============================================================================
-- Section 2: Part 1 — Inverse Spectral Uniqueness from Moments
-- ============================================================================

private def polyCoeff (a b : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, d => if d = 0 then 1 else 0
  | 1, d => (if d = 1 then 1 else if d = 0 then -b 0 else 0) / a 0
  | n + 2, d =>
      ((if d = 0 then 0 else polyCoeff a b (n + 1) (d - 1)) -
        b (n + 1) * polyCoeff a b (n + 1) d - a n * polyCoeff a b n d) / a (n + 1)

private lemma polyCoeff_eq_zero_of_gt (a b : ℕ → ℚ) :
    ∀ n d, n < d → polyCoeff a b n d = 0
  | 0, d, hd => by
    dsimp only [polyCoeff]
    rw [if_neg (by omega)]
  | 1, d, hd => by
    dsimp only [polyCoeff]
    rw [if_neg (by omega), if_neg (by omega), zero_div]
  | n + 2, d, hd => by
    dsimp only [polyCoeff]
    have h1 : d ≠ 0 := by omega
    rw [if_neg h1, polyCoeff_eq_zero_of_gt a b (n + 1) (d - 1) (by omega),
      polyCoeff_eq_zero_of_gt a b (n + 1) d (by omega),
      polyCoeff_eq_zero_of_gt a b n d (by omega)]
    ring

private lemma polyCoeff_congr {a b a' b' : ℕ → ℚ} {n : ℕ}
    (h : ∀ k, k < n → a k = a' k ∧ b k = b' k) :
    ∀ d, polyCoeff a b n d = polyCoeff a' b' n d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d
    match n with
    | 0 => rfl
    | 1 =>
      dsimp only [polyCoeff]
      have h0 := h 0 (by omega)
      rw [h0.1, h0.2]
    | m + 2 =>
      dsimp only [polyCoeff]
      have hm := h m (by omega)
      have hm1 := h (m + 1) (by omega)
      have ih1 := ih (m + 1) (by omega) (fun k hk => h k (by omega))
      have ihm := ih m (by omega) (fun k hk => h k (by omega))
      rw [hm.1, hm1.1, hm1.2, ih1 d, ihm d]
      by_cases hd0 : d = 0
      · simp [hd0]
      · simp [hd0, ih1 (d - 1)]

private def evalOpPoly (a b : ℕ → ℚ) (c : ℕ → ℚ) (deg : ℕ) : ℕ → ℚ :=
  fun m => ∑ d ∈ Finset.range (deg + 1), c d * jacobiIter a b d (basisVec 0) m

private lemma jacobiApply_evalOpPoly (a b : ℕ → ℚ) (c : ℕ → ℚ) (deg : ℕ) :
    jacobiApply a b (evalOpPoly a b c deg) =
      fun m => ∑ d ∈ Finset.range (deg + 1), c d * jacobiIter a b (d + 1) (basisVec 0) m := by
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℚ),
      jacobiApply a b (fun m => ∑ d ∈ s, f d m) = fun m => ∑ d ∈ s, jacobiApply a b (f d) m := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun m => ∑ d ∈ (∅ : Finset ℕ), f d m) = fun _ => 0 := by
        funext m; simp
      have h1 : (fun m => ∑ d ∈ (∅ : Finset ℕ), jacobiApply a b (f d) m) = fun _ => 0 := by
        funext m; simp
      rw [h0, h1]
      exact jacobiApply_zero a b
    | insert x s hxs ih =>
      have hfun : (fun m => ∑ d ∈ insert x s, f d m) =
          fun m => f x m + ∑ d ∈ s, f d m := by
        funext m; exact Finset.sum_insert hxs
      rw [hfun, jacobiApply_add, ih]
      funext m
      exact (Finset.sum_insert (f := fun d => jacobiApply a b (f d) m) hxs).symm
  unfold evalOpPoly
  rw [hlin]
  funext m
  refine Finset.sum_congr rfl fun d _ => ?_
  exact congrFun (jacobiApply_smul a b (c d) (jacobiIter a b d (basisVec 0))) m

private lemma jacobiApply_basisVec_zero (a b : ℕ → ℚ) (m : ℕ) :
    jacobiApply a b (basisVec 0) m = b 0 * basisVec 0 m + a 0 * basisVec 1 m := by
  match m with
  | 0 => simp [jacobiApply, basisVec]
  | 1 => simp [jacobiApply, basisVec]
  | k + 2 => simp [jacobiApply, basisVec]

private lemma jacobiApply_basisVec_succ (a b : ℕ → ℚ) (n m : ℕ) :
    jacobiApply a b (basisVec (n + 1)) m =
      a n * basisVec n m + b (n + 1) * basisVec (n + 1) m + a (n + 1) * basisVec (n + 2) m := by
  cases m with
  | zero =>
    dsimp only [jacobiApply, basisVec]
    cases n with
    | zero => simp
    | succ k => simp
  | succ k =>
    dsimp only [jacobiApply, basisVec]
    by_cases h1 : k + 1 = n
    · subst h1; split_ifs <;> first | omega | ring
    · by_cases h2 : k = n
      · subst h2; split_ifs <;> first | omega | ring
      · by_cases h3 : k = n + 1
        · subst h3; split_ifs <;> first | omega | ring
        · split_ifs <;> first | omega | ring

private lemma evalOpPoly_polyCoeff (a b : ℕ → ℚ) (ha : ∀ n, a n ≠ 0) :
    ∀ n, evalOpPoly a b (polyCoeff a b n) n = basisVec n
  | 0 => by
    funext m
    unfold evalOpPoly polyCoeff
    simp [jacobiIter]
  | 1 => by
    funext m
    unfold evalOpPoly polyCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [jacobiIter, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte]
    rw [jacobiApply_basisVec_zero]
    have ha0 := ha 0
    field_simp
    ring
  | n + 2 => by
    have ih1 := evalOpPoly_polyCoeff a b ha (n + 1)
    have ih0 := evalOpPoly_polyCoeff a b ha n
    funext m
    have hshift :
        (∑ d ∈ Finset.range (n + 3),
            (if d = 0 then 0 else polyCoeff a b (n + 1) (d - 1)) *
              jacobiIter a b d (basisVec 0) m) =
        jacobiApply a b (evalOpPoly a b (polyCoeff a b (n + 1)) (n + 1)) m := by
      rw [jacobiApply_evalOpPoly]
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hcur :
        (∑ d ∈ Finset.range (n + 3),
            polyCoeff a b (n + 1) d * jacobiIter a b d (basisVec 0) m) =
        evalOpPoly a b (polyCoeff a b (n + 1)) (n + 1) m := by
      unfold evalOpPoly
      rw [Finset.sum_range_succ, polyCoeff_eq_zero_of_gt a b (n + 1) (n + 2) (by omega),
        zero_mul, add_zero]
    have hprev :
        (∑ d ∈ Finset.range (n + 3),
            polyCoeff a b n d * jacobiIter a b d (basisVec 0) m) =
        evalOpPoly a b (polyCoeff a b n) n m := by
      unfold evalOpPoly
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        polyCoeff_eq_zero_of_gt a b n (n + 2) (by omega),
        polyCoeff_eq_zero_of_gt a b n (n + 1) (by omega)]
      simp
    unfold evalOpPoly
    have hdecomp :
        (∑ d ∈ Finset.range (n + 3), polyCoeff a b (n + 2) d * jacobiIter a b d (basisVec 0) m) =
        ((∑ d ∈ Finset.range (n + 3),
            (if d = 0 then 0 else polyCoeff a b (n + 1) (d - 1)) *
              jacobiIter a b d (basisVec 0) m) -
          b (n + 1) * (∑ d ∈ Finset.range (n + 3),
            polyCoeff a b (n + 1) d * jacobiIter a b d (basisVec 0) m) -
          a n * (∑ d ∈ Finset.range (n + 3),
            polyCoeff a b n d * jacobiIter a b d (basisVec 0) m)) / a (n + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [polyCoeff]
      ring
    rw [hdecomp, hshift, hcur, hprev, ih1, ih0, jacobiApply_basisVec_succ]
    have ha1 := ha (n + 1)
    field_simp
    ring

private lemma l2Inner_evalOpPoly_jacobiApply (a b : ℕ → ℚ) (c : ℕ → ℚ) (n : ℕ) :
    l2Inner (n + 2) (evalOpPoly a b c n) (jacobiApply a b (evalOpPoly a b c n)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c i * c j * spectralMoment a b (i + j + 1) := by
  rw [jacobiApply_evalOpPoly]
  unfold l2Inner evalOpPoly
  calc ∑ k ∈ Finset.range (n + 2),
        (∑ i ∈ Finset.range (n + 1), c i * jacobiIter a b i (basisVec 0) k) *
        (∑ j ∈ Finset.range (n + 1), c j * jacobiIter a b (j + 1) (basisVec 0) k)
      = ∑ k ∈ Finset.range (n + 2), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i * c j * (jacobiIter a b i (basisVec 0) k * jacobiIter a b (j + 1) (basisVec 0) k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i * c j * l2Inner (n + 2) (jacobiIter a b i (basisVec 0))
            (jacobiIter a b (j + 1) (basisVec 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold l2Inner
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i * c j * spectralMoment a b (i + j + 1) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        have h1 : l2Inner (n + 2) (jacobiIter a b i (basisVec 0))
            (jacobiIter a b (j + 1) (basisVec 0)) =
            l2Inner (i + (j + 1) + 1) (jacobiIter a b i (basisVec 0))
              (jacobiIter a b (j + 1) (basisVec 0)) := by
          have hle : i + 1 ≤ n + 2 := by omega
          have hle2 : i + 1 ≤ i + (j + 1) + 1 := by omega
          rw [l2Inner_eq_of_support_left hle (jacobiIter_support a b i),
            l2Inner_eq_of_support_left hle2 (jacobiIter_support a b i)]
        rw [h1, l2Inner_jacobiIter_basisVec]
        have hidx : i + (j + 1) = i + j + 1 := by omega
        rw [hidx]

private lemma l2NormSq_jacobiApply_evalOpPoly (a b : ℕ → ℚ) (c : ℕ → ℚ) (n : ℕ) :
    l2NormSq (n + 2) (jacobiApply a b (evalOpPoly a b c n)) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c i * c j * spectralMoment a b (i + j + 2) := by
  rw [jacobiApply_evalOpPoly]
  unfold l2NormSq
  calc ∑ k ∈ Finset.range (n + 2),
        (∑ i ∈ Finset.range (n + 1), c i * jacobiIter a b (i + 1) (basisVec 0) k) ^ 2
      = ∑ k ∈ Finset.range (n + 2), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i * c j *
            (jacobiIter a b (i + 1) (basisVec 0) k * jacobiIter a b (j + 1) (basisVec 0) k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i * c j * l2Inner (n + 2) (jacobiIter a b (i + 1) (basisVec 0))
            (jacobiIter a b (j + 1) (basisVec 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold l2Inner
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          c i * c j * spectralMoment a b (i + j + 2) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        have h1 : l2Inner (n + 2) (jacobiIter a b (i + 1) (basisVec 0))
            (jacobiIter a b (j + 1) (basisVec 0)) =
            l2Inner ((i + 1) + (j + 1) + 1) (jacobiIter a b (i + 1) (basisVec 0))
              (jacobiIter a b (j + 1) (basisVec 0)) := by
          have hle : i + 1 + 1 ≤ n + 2 := by omega
          have hle2 : i + 1 + 1 ≤ (i + 1) + (j + 1) + 1 := by omega
          rw [l2Inner_eq_of_support_left hle (jacobiIter_support a b (i + 1)),
            l2Inner_eq_of_support_left hle2 (jacobiIter_support a b (i + 1))]
        rw [h1, l2Inner_jacobiIter_basisVec]
        have hidx : i + 1 + (j + 1) = i + j + 2 := by omega
        rw [hidx]

private lemma l2Inner_basisVec_jacobiApply (a b : ℕ → ℚ) (n : ℕ) :
    l2Inner (n + 2) (basisVec n) (jacobiApply a b (basisVec n)) = b n := by
  unfold l2Inner
  rw [Finset.sum_eq_single n]
  · cases n with
    | zero => simp [basisVec, jacobiApply]
    | succ m =>
      rw [jacobiApply_basisVec_succ]
      simp [basisVec]
  · intro k _ hkn
    dsimp only [basisVec]
    rw [if_neg hkn, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma l2NormSq_jacobiApply_basisVec_zero (a b : ℕ → ℚ) :
    l2NormSq 2 (jacobiApply a b (basisVec 0)) = b 0 ^ 2 + a 0 ^ 2 := by
  unfold l2NormSq
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp [jacobiApply, basisVec]

private lemma l2NormSq_jacobiApply_basisVec_succ (a b : ℕ → ℚ) (m : ℕ) :
    l2NormSq (m + 3) (jacobiApply a b (basisVec (m + 1))) =
      a m ^ 2 + b (m + 1) ^ 2 + a (m + 1) ^ 2 := by
  unfold l2NormSq
  have hzero : ∀ k ∈ Finset.range (m + 3),
      k ≠ m → k ≠ m + 1 → k ≠ m + 2 → jacobiApply a b (basisVec (m + 1)) k ^ 2 = 0 := by
    intro k _ h1 h2 h3
    rw [jacobiApply_basisVec_succ]
    dsimp only [basisVec]
    rw [if_neg h1, if_neg h2, if_neg h3]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hrest : ∑ k ∈ Finset.range m, jacobiApply a b (basisVec (m + 1)) k ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < m := Finset.mem_range.mp hk
    exact hzero k (Finset.mem_range.mpr (by omega)) (by omega) (by omega) (by omega)
  rw [hrest, zero_add]
  rw [jacobiApply_basisVec_succ, jacobiApply_basisVec_succ, jacobiApply_basisVec_succ]
  simp [basisVec]

private lemma inverse_spectral_uniqueness (a b a' b' : ℕ → ℚ)
    (ha : ∀ n, 0 < a n) (ha' : ∀ n, 0 < a' n)
    (hmom : ∀ k, spectralMoment a b k = spectralMoment a' b' k) :
    ∀ n, a n = a' n ∧ b n = b' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hcoeff : polyCoeff a b n = polyCoeff a' b' n :=
      funext (polyCoeff_congr ih)
    have hne : ∀ k, a k ≠ 0 := fun k => ne_of_gt (ha k)
    have hne' : ∀ k, a' k ≠ 0 := fun k => ne_of_gt (ha' k)
    have hb_eq : b n = b' n := by
      rw [← l2Inner_basisVec_jacobiApply a b n, ← l2Inner_basisVec_jacobiApply a' b' n]
      conv_lhs => rw [← evalOpPoly_polyCoeff a b hne n]
      conv_rhs => rw [← evalOpPoly_polyCoeff a' b' hne' n]
      rw [l2Inner_evalOpPoly_jacobiApply, l2Inner_evalOpPoly_jacobiApply, hcoeff]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hmom]
    have hnorm_eq : l2NormSq (n + 2) (jacobiApply a b (basisVec n)) =
        l2NormSq (n + 2) (jacobiApply a' b' (basisVec n)) := by
      conv_lhs => rw [← evalOpPoly_polyCoeff a b hne n]
      conv_rhs => rw [← evalOpPoly_polyCoeff a' b' hne' n]
      rw [l2NormSq_jacobiApply_evalOpPoly, l2NormSq_jacobiApply_evalOpPoly, hcoeff]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hmom]
    have ha_sq : a n ^ 2 = a' n ^ 2 := by
      cases n with
      | zero =>
        rw [l2NormSq_jacobiApply_basisVec_zero, l2NormSq_jacobiApply_basisVec_zero, hb_eq] at hnorm_eq
        linarith
      | succ m =>
        rw [l2NormSq_jacobiApply_basisVec_succ, l2NormSq_jacobiApply_basisVec_succ, hb_eq,
          (ih m (by omega)).1] at hnorm_eq
        linarith
    have ha_eq : a n = a' n := by
      have h1 : (a n - a' n) * (a n + a' n) = 0 := by linarith
      have hpos : 0 < a n + a' n := by linarith [ha n, ha' n]
      rcases mul_eq_zero.mp h1 with hsub | hadd
      · linarith
      · linarith
    exact ⟨ha_eq, hb_eq⟩

-- ============================================================================
-- Section 3: Part 2 — Christoffel-Darboux Identity
-- ============================================================================

private lemma christoffel_darboux (a b : ℕ → ℚ) (ha : ∀ n, a n ≠ 0) (n : ℕ) (x y : ℚ) :
    (x - y) * (∑ k ∈ Finset.range (n + 1), jacobiPolyEval a b k x * jacobiPolyEval a b k y) =
      a n * (jacobiPolyEval a b (n + 1) x * jacobiPolyEval a b n y -
        jacobiPolyEval a b n x * jacobiPolyEval a b (n + 1) y) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    dsimp only [jacobiPolyEval]
    have ha0 := ha 0
    field_simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    dsimp only [jacobiPolyEval]
    have ham1 := ha (m + 1)
    field_simp
    ring

-- ============================================================================
-- Section 4: Part 3 — Exact Spectrum [-2, 2] of the Free Jacobi Matrix J_0
-- ============================================================================

private lemma freeJacobiApply_normSq_le {N : ℕ} {v : ℕ → ℚ} (hv : HasSupport N v) :
    l2NormSq (N + 1) (freeJacobiApply v) ≤ 4 * l2NormSq N v := by
  have haux : ∀ M,
      l2NormSq (M + 1) (freeJacobiApply v) ≤
        2 * l2NormSq M v + 2 * ∑ k ∈ Finset.range M, v (k + 2) ^ 2 + v 1 ^ 2 := by
    intro M
    induction M with
    | zero =>
      unfold l2NormSq freeJacobiApply jacobiApply
      simp
    | succ M ih =>
      unfold l2NormSq at ih ⊢
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs =>
        arg 1
        arg 1
        arg 2
        rw [Finset.sum_range_succ]
      conv_rhs =>
        arg 1
        arg 2
        arg 2
        rw [Finset.sum_range_succ]
      have hterm : freeJacobiApply v (M + 1) ^ 2 ≤ 2 * v M ^ 2 + 2 * v (M + 2) ^ 2 := by
        dsimp only [freeJacobiApply, jacobiApply]
        nlinarith [sq_nonneg (v M - v (M + 2))]
      linarith
  have htail : ∑ k ∈ Finset.range N, v (k + 2) ^ 2 + v 1 ^ 2 ≤ l2NormSq N v := by
    cases N with
    | zero =>
      unfold l2NormSq
      rw [hv 1 (by omega)]
      simp
    | succ M =>
      cases M with
      | zero =>
        unfold l2NormSq
        rw [Finset.sum_range_one, Finset.sum_range_one]
        rw [hv 1 (by omega), hv 2 (by omega)]
        nlinarith [sq_nonneg (v 0)]
      | succ K =>
        have hshift : ∑ k ∈ Finset.range (K + 2), v (k + 2) ^ 2 =
            ∑ k ∈ Finset.range K, v (k + 2) ^ 2 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            hv (K + 3) (by omega), hv (K + 2) (by omega)]
          ring
        rw [hshift]
        unfold l2NormSq
        have hsplit : ∑ k ∈ Finset.range (K + 2), v k ^ 2 =
            v 0 ^ 2 + v 1 ^ 2 + ∑ k ∈ Finset.range K, v (k + 2) ^ 2 := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          ring
        rw [hsplit]
        nlinarith [sq_nonneg (v 0)]
  have h1 := haux N
  nlinarith [sq_nonneg (v 1)]

private lemma freeJacobi_coercive {lam : ℚ} (hlam : 2 < |lam|) {N : ℕ} {v : ℕ → ℚ}
    (hv : HasSupport N v) :
    (|lam| - 2) ^ 2 * l2NormSq N v ≤
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) := by
  set u := freeJacobiApply v
  have hu : l2NormSq (N + 1) u ≤ 4 * l2NormSq N v := freeJacobiApply_normSq_le hv
  have hvN : l2NormSq (N + 1) v = l2NormSq N v := by
    unfold l2NormSq
    rw [Finset.sum_range_succ, hv N (le_refl N)]
    ring
  have hlam_pos : 0 < |lam| := by linarith
  have hcross : ∀ k, -2 * lam * u k * v k ≥ -(|lam| / 2 * u k ^ 2 + 2 * |lam| * v k ^ 2) := by
    intro k
    have h1 : |lam * u k * v k| ≤ |lam| * (u k ^ 2 / 4 + v k ^ 2) := by
      have hsq : 0 ≤ (|u k| / 2 - |v k|) ^ 2 := sq_nonneg _
      have habs : |u k * v k| ≤ u k ^ 2 / 4 + v k ^ 2 := by
        rw [abs_mul]
        have hu2 : |u k| ^ 2 = u k ^ 2 := sq_abs _
        have hv2 : |v k| ^ 2 = v k ^ 2 := sq_abs _
        nlinarith
      rw [abs_mul, abs_mul]
      have : |lam| * |u k| * |v k| = |lam| * (|u k| * |v k|) := by ring
      rw [this, ← abs_mul]
      exact mul_le_mul_of_nonneg_left habs (le_of_lt hlam_pos)
    have h2 := le_abs_self (lam * u k * v k)
    linarith
  have hpoint : ∀ k,
      (1 - |lam| / 2) * u k ^ 2 + (lam ^ 2 - 2 * |lam|) * v k ^ 2 ≤ (u k - lam * v k) ^ 2 := by
    intro k
    have hc := hcross k
    nlinarith
  have hsum : (1 - |lam| / 2) * l2NormSq (N + 1) u + (lam ^ 2 - 2 * |lam|) * l2NormSq (N + 1) v ≤
      l2NormSq (N + 1) (fun k => u k - lam * v k) := by
    unfold l2NormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => hpoint k
  rw [hvN] at hsum
  have hneg : 1 - |lam| / 2 < 0 := by linarith
  have hmul : (1 - |lam| / 2) * (4 * l2NormSq N v) ≤ (1 - |lam| / 2) * l2NormSq (N + 1) u :=
    mul_le_mul_of_nonpos_left hu (le_of_lt hneg)
  have hsq_abs : |lam| ^ 2 = lam ^ 2 := sq_abs lam
  have hid : (|lam| - 2) ^ 2 * l2NormSq N v =
      (1 - |lam| / 2) * (4 * l2NormSq N v) + (lam ^ 2 - 2 * |lam|) * l2NormSq N v := by
    rw [← hsq_abs]; ring
  linarith

private lemma abs_sum_le_sum_abs_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ) :
    |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
    have h1 : |f x + ∑ y ∈ s, f y| ≤ |f x| + |∑ y ∈ s, f y| := abs_add_le (f x) (∑ y ∈ s, f y)
    linarith

private lemma freeJacobi_rayleigh {N : ℕ} {v : ℕ → ℚ} (hv : HasSupport N v) :
    |l2Inner N v (freeJacobiApply v)| ≤ 2 * l2NormSq N v := by
  have hsum_eq : l2Inner N v (freeJacobiApply v) =
      2 * ∑ k ∈ Finset.range (N - 1), v k * v (k + 1) := by
    cases N with
    | zero =>
      unfold l2Inner; simp
    | succ M =>
      have hgen : ∀ K,
          l2Inner (K + 1) v (freeJacobiApply v) =
            2 * (∑ k ∈ Finset.range K, v k * v (k + 1)) + v K * v (K + 1) := by
        intro K
        induction K with
        | zero =>
          unfold l2Inner freeJacobiApply jacobiApply
          simp
        | succ K ih =>
          unfold l2Inner at ih ⊢
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          dsimp only [freeJacobiApply, jacobiApply]
          ring
      have hM := hgen M
      rw [hv (M + 1) (le_refl (M + 1)), mul_zero, add_zero] at hM
      simpa using hM
  rw [hsum_eq, abs_le]
  have h2 : ∀ M,
      |∑ k ∈ Finset.range (M - 1), v k * v (k + 1)| ≤ l2NormSq M v := by
    intro M
    cases M with
    | zero => unfold l2NormSq; simp
    | succ K =>
      simp only [Nat.add_sub_cancel]
      have hpt : ∀ k, |v k * v (k + 1)| ≤ (v k ^ 2 + v (k + 1) ^ 2) / 2 := by
        intro k
        rw [abs_mul]
        have : 0 ≤ (|v k| - |v (k + 1)|) ^ 2 := sq_nonneg _
        have h1 : |v k| ^ 2 = v k ^ 2 := sq_abs _
        have h2 : |v (k + 1)| ^ 2 = v (k + 1) ^ 2 := sq_abs _
        nlinarith
      have htri : |∑ k ∈ Finset.range K, v k * v (k + 1)| ≤
          ∑ k ∈ Finset.range K, (v k ^ 2 + v (k + 1) ^ 2) / 2 := by
        calc |∑ k ∈ Finset.range K, v k * v (k + 1)|
            ≤ ∑ k ∈ Finset.range K, |v k * v (k + 1)| := abs_sum_le_sum_abs_rat _ _
          _ ≤ ∑ k ∈ Finset.range K, (v k ^ 2 + v (k + 1) ^ 2) / 2 :=
              Finset.sum_le_sum fun k _ => hpt k
      have hbd : ∑ k ∈ Finset.range K, (v k ^ 2 + v (k + 1) ^ 2) / 2 ≤ l2NormSq (K + 1) v := by
        unfold l2NormSq
        have hsplit : ∑ k ∈ Finset.range K, (v k ^ 2 + v (k + 1) ^ 2) / 2 =
            (∑ k ∈ Finset.range K, v k ^ 2) / 2 + (∑ k ∈ Finset.range K, v (k + 1) ^ 2) / 2 := by
          rw [← add_div, ← Finset.sum_add_distrib]
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsplit]
        have hle1 : ∑ k ∈ Finset.range K, v k ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), v k ^ 2 := by
          rw [Finset.sum_range_succ]; linarith [sq_nonneg (v K)]
        have hle2 : ∑ k ∈ Finset.range K, v (k + 1) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), v k ^ 2 := by
          rw [Finset.sum_range_succ']; linarith [sq_nonneg (v 0)]
        linarith
      exact le_trans htri hbd
  have hbd := abs_le.mp (h2 N)
  constructor <;> linarith

private def chebU (lam : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => lam
  | n + 2 => lam * chebU lam (n + 1) - chebU lam n

private lemma chebU_energy (lam : ℚ) (n : ℕ) :
    chebU lam n ^ 2 - lam * chebU lam n * chebU lam (n + 1) + chebU lam (n + 1) ^ 2 = 1 := by
  induction n with
  | zero =>
    dsimp only [chebU]; ring
  | succ k ih =>
    dsimp only [chebU]
    nlinarith

private lemma chebU_sq_le {lam : ℚ} (hlam : |lam| < 2) (n : ℕ) :
    chebU lam n ^ 2 ≤ 4 / (4 - lam ^ 2) := by
  have hden : 0 < 4 - lam ^ 2 := by
    have h1 := abs_lt.mp hlam
    nlinarith
  have he := chebU_energy lam n
  have hsq : 0 ≤ (2 * chebU lam (n + 1) - lam * chebU lam n) ^ 2 := sq_nonneg _
  have hmul : (4 - lam ^ 2) * chebU lam n ^ 2 ≤ 4 := by nlinarith
  exact (le_div_iff₀ hden).mpr (by linarith)

private lemma chebU_pair_ge {lam : ℚ} (hlam : |lam| ≤ 2) (n : ℕ) :
    1 / 2 ≤ chebU lam n ^ 2 + chebU lam (n + 1) ^ 2 := by
  have he := chebU_energy lam n
  have h1 := abs_le.mp hlam
  have hxy : 0 ≤ chebU lam n ^ 2 + lam * chebU lam n * chebU lam (n + 1) + chebU lam (n + 1) ^ 2 := by
    have h2 : |lam * chebU lam n * chebU lam (n + 1)| ≤ chebU lam n ^ 2 + chebU lam (n + 1) ^ 2 := by
      have ha : |chebU lam n * chebU lam (n + 1)| ≤ (chebU lam n ^ 2 + chebU lam (n + 1) ^ 2) / 2 := by
        rw [abs_mul]
        have : 0 ≤ (|chebU lam n| - |chebU lam (n + 1)|) ^ 2 := sq_nonneg _
        have hsq1 : |chebU lam n| ^ 2 = chebU lam n ^ 2 := sq_abs _
        have hsq2 : |chebU lam (n + 1)| ^ 2 = chebU lam (n + 1) ^ 2 := sq_abs _
        nlinarith
      rw [abs_mul, abs_mul]
      have hassoc : |lam| * |chebU lam n| * |chebU lam (n + 1)| =
          |lam| * |chebU lam n * chebU lam (n + 1)| := by rw [abs_mul]; ring
      rw [hassoc]
      have hpos : 0 ≤ |chebU lam n * chebU lam (n + 1)| := abs_nonneg _
      nlinarith
    have hneg := neg_abs_le (lam * chebU lam n * chebU lam (n + 1))
    linarith
  linarith

private lemma rat_exists_nat_gt (B : ℚ) : ∃ N : ℕ, 0 < N ∧ B < (N : ℚ) := by
  by_cases hB : 0 < B
  · refine ⟨B.num.toNat + 2, by omega, ?_⟩
    have hnum_pos : 0 < B.num := Rat.num_pos.mpr hB
    have hden_ge1 : (1 : ℚ) ≤ (B.den : ℚ) := by
      have : 1 ≤ B.den := B.den_pos
      exact_mod_cast this
    have hnum_nonneg : (0 : ℚ) ≤ (B.num : ℚ) := by exact_mod_cast le_of_lt hnum_pos
    have hle : B ≤ (B.num : ℚ) :=
      calc B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
        _ ≤ (B.num : ℚ) := div_le_self hnum_nonneg hden_ge1
    have h1 : (B.num : ℤ) ≤ (B.num.toNat : ℤ) := Int.self_le_toNat B.num
    have h2 : (B.num : ℚ) ≤ (B.num.toNat : ℚ) := by exact_mod_cast h1
    push_cast
    linarith
  · refine ⟨1, by omega, ?_⟩
    push_cast
    linarith

private lemma weyl_seq_free_with_boundary {lam : ℚ} (hlam : |lam| ≤ 2) {ε : ℚ} (hε : 0 < ε) :
    ∃ (L : ℕ) (w : ℕ → ℚ), 0 < L ∧ HasSupport L w ∧ 0 < l2NormSq L w ∧
      w 0 ^ 2 + l2NormSq (L + 1) (fun k => freeJacobiApply w k - lam * w k) < ε * l2NormSq L w := by
  by_cases hlt : |lam| < 2
  · have hden : 0 < 4 - lam ^ 2 := by
      have h1 := abs_lt.mp hlt; nlinarith
    obtain ⟨M, hMpos, hMgt⟩ := rat_exists_nat_gt ((1 + 8 / (4 - lam ^ 2)) * 2 / ε)
    let w : ℕ → ℚ := fun k => if k < 2 * M then chebU lam k else 0
    have hsup : HasSupport (2 * M) w := fun k hk => by dsimp only [w]; rw [if_neg (by omega)]
    have hnorm_ge : (M : ℚ) / 2 ≤ l2NormSq (2 * M) w := by
      have hge : ∀ K : ℕ, (K : ℚ) / 2 ≤ ∑ k ∈ Finset.range (2 * K), chebU lam k ^ 2 := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          have h2 : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
          rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
          have hp := chebU_pair_ge hlam (2 * K)
          push_cast
          linarith
      have heq : l2NormSq (2 * M) w = ∑ k ∈ Finset.range (2 * M), chebU lam k ^ 2 := by
        unfold l2NormSq
        refine Finset.sum_congr rfl fun k hk => ?_
        dsimp only [w]
        rw [if_pos (Finset.mem_range.mp hk)]
      rw [heq]
      exact hge M
    have hnorm_pos : 0 < l2NormSq (2 * M) w := by
      have : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hMpos
      linarith
    have hres_eq : l2NormSq (2 * M + 1) (fun k => freeJacobiApply w k - lam * w k) =
        chebU lam (2 * M) ^ 2 + chebU lam (2 * M - 1) ^ 2 := by
      unfold l2NormSq
      have hN2 : 2 * M = (2 * M - 1) + 1 := by omega
      conv_lhs =>
        rw [Finset.sum_range_succ]
        arg 1
        rw [hN2, Finset.sum_range_succ]
      have hmid : ∑ k ∈ Finset.range (2 * M - 1), (freeJacobiApply w k - lam * w k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < 2 * M - 1 := Finset.mem_range.mp hk
        cases k with
        | zero =>
          dsimp only [freeJacobiApply, jacobiApply, w]
          rw [if_pos (by omega), if_pos (by omega)]
          dsimp only [chebU]
          ring
        | succ j =>
          dsimp only [freeJacobiApply, jacobiApply, w]
          rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
          dsimp only [chebU]
          ring
      rw [hmid, zero_add]
      have hterm1 : (freeJacobiApply w (2 * M - 1) - lam * w (2 * M - 1)) ^ 2 =
          chebU lam (2 * M) ^ 2 := by
        have hm1 : 2 * M - 1 = (2 * M - 2) + 1 := by omega
        rw [hm1]
        dsimp only [freeJacobiApply, jacobiApply, w]
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
        have hcheb : chebU lam (2 * M) =
            lam * chebU lam ((2 * M - 2) + 1) - chebU lam (2 * M - 2) := by
          have : 2 * M = (2 * M - 2) + 2 := by omega
          rw [this]; rfl
        rw [hcheb]
        ring
      have hterm2 : (freeJacobiApply w (2 * M) - lam * w (2 * M)) ^ 2 =
          chebU lam (2 * M - 1) ^ 2 := by
        conv_lhs => rw [hN2]
        dsimp only [freeJacobiApply, jacobiApply, w]
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        ring
      rw [hterm1, hterm2]
    have hw0 : w 0 ^ 2 = 1 := by
      dsimp only [w]
      rw [if_pos (by omega)]
      dsimp only [chebU]; ring
    have hbd1 := chebU_sq_le hlt (2 * M)
    have hbd2 := chebU_sq_le hlt (2 * M - 1)
    have h8 : 4 / (4 - lam ^ 2) + 4 / (4 - lam ^ 2) = 8 / (4 - lam ^ 2) := by ring
    have hlt_eps : 1 + 8 / (4 - lam ^ 2) < ε * ((M : ℚ) / 2) := by
      have := (div_lt_iff₀ hε).mp hMgt
      linarith
    refine ⟨2 * M, w, by omega, hsup, hnorm_pos, ?_⟩
    rw [hw0, hres_eq]
    have hmul : ε * ((M : ℚ) / 2) ≤ ε * l2NormSq (2 * M) w :=
      mul_le_mul_of_nonneg_left hnorm_ge (le_of_lt hε)
    linarith
  · have habs_eq : |lam| = 2 := le_antisymm hlam (not_lt.mp hlt)
    let s : ℚ := if lam = 2 then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> ring
    have hlam_eq : lam = 2 * s := by
      dsimp only [s]
      rcases eq_or_eq_neg_of_abs_eq habs_eq with hpos | hneg
      · rw [if_pos hpos, hpos]; ring
      · rw [if_neg (by linarith), hneg]; ring
    obtain ⟨N, hNpos, hNgt⟩ := rat_exists_nat_gt (4 / ε + 2)
    have hN2 : 2 ≤ N := by
      have : (2 : ℚ) < (N : ℚ) := by
        have : 0 < 4 / ε := div_pos (by norm_num) hε
        linarith
      have : 2 < N := by exact_mod_cast this
      omega
    let w : ℕ → ℚ := fun k => if k < N then s ^ k else 0
    have hsup : HasSupport N w := fun k hk => by dsimp only [w]; rw [if_neg (by omega)]
    have hpow_sq : ∀ k, (s ^ k) ^ 2 = 1 := by
      intro k
      rw [← pow_mul, mul_comm, pow_mul, hs_sq, one_pow]
    have hnorm : l2NormSq N w = (N : ℚ) := by
      unfold l2NormSq
      calc ∑ k ∈ Finset.range N, w k ^ 2
          = ∑ _k ∈ Finset.range N, (1 : ℚ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            dsimp only [w]
            rw [if_pos (Finset.mem_range.mp hk), hpow_sq k]
        _ = (N : ℚ) := by simp
    have hnorm_pos : 0 < l2NormSq N w := by
      rw [hnorm]; exact Nat.cast_pos.mpr hNpos
    have hres_eq : l2NormSq (N + 1) (fun k => freeJacobiApply w k - lam * w k) = 3 := by
      unfold l2NormSq
      have hN1 : N = (N - 1) + 1 := by omega
      have hsub2 : N - 1 = (N - 2) + 1 := by omega
      conv_lhs =>
        rw [Finset.sum_range_succ]
        arg 1
        rw [hN1, Finset.sum_range_succ]
        arg 1
        rw [hsub2, Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range (N - 2),
          (freeJacobiApply w (k + 1) - lam * w (k + 1)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < N - 2 := Finset.mem_range.mp hk
        dsimp only [freeJacobiApply, jacobiApply, w]
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), hlam_eq]
        have hp1 : s ^ (k + 2) = s ^ k * s ^ 2 := by rw [pow_add]
        have hp2 : s ^ (k + 1) = s ^ k * s := by rw [pow_succ]
        rw [hp1, hp2]
        have halg : (1 * s ^ k + 0 * (s ^ k * s) + 1 * (s ^ k * s ^ 2) -
            2 * s * (s ^ k * s)) ^ 2 = (s ^ k) ^ 2 * (1 - s ^ 2) ^ 2 := by ring
        rw [halg, hs_sq]
        ring
      have h0 : (freeJacobiApply w 0 - lam * w 0) ^ 2 = 1 := by
        dsimp only [freeJacobiApply, jacobiApply, w]
        rw [if_pos (by omega), if_pos (by omega), hlam_eq]
        have : (0 * s ^ 0 + 1 * s ^ 1 - 2 * s * s ^ 0) ^ 2 = s ^ 2 := by ring
        rw [this, hs_sq]
      have hlast1 : (freeJacobiApply w (N - 1) - lam * w (N - 1)) ^ 2 = 1 := by
        rw [hsub2]
        dsimp only [freeJacobiApply, jacobiApply, w]
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), hlam_eq]
        have hp : s ^ ((N - 2) + 1) = s ^ (N - 2) * s := by rw [pow_succ]
        rw [hp]
        have halg : (1 * s ^ (N - 2) + 0 * (s ^ (N - 2) * s) + 1 * 0 -
            2 * s * (s ^ (N - 2) * s)) ^ 2 = (s ^ (N - 2)) ^ 2 * (1 - 2 * s ^ 2) ^ 2 := by ring
        rw [halg, hpow_sq, hs_sq]
        ring
      have hlast2 : (freeJacobiApply w N - lam * w N) ^ 2 = 1 := by
        rw [hN1]
        dsimp only [freeJacobiApply, jacobiApply, w]
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have halg : (1 * s ^ (N - 1) + 0 * 0 + 1 * 0 - lam * 0) ^ 2 = (s ^ (N - 1)) ^ 2 := by ring
        rw [halg, hpow_sq]
      rw [hmid, h0, hlast1, hlast2]
      ring
    have hw0 : w 0 ^ 2 = 1 := by
      dsimp only [w]
      rw [if_pos (by omega)]
      simp
    refine ⟨N, w, hNpos, hsup, hnorm_pos, ?_⟩
    rw [hw0, hres_eq, hnorm]
    have : 4 / ε < (N : ℚ) := by linarith
    have := (div_lt_iff₀ hε).mp this
    linarith

private lemma freeJacobi_weyl {lam : ℚ} (hlam : |lam| ≤ 2) {ε : ℚ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℚ), HasSupport N v ∧ 0 < l2NormSq N v ∧
      l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) < ε * l2NormSq N v := by
  obtain ⟨L, w, _, hsup, hpos, hlt⟩ := weyl_seq_free_with_boundary hlam hε
  refine ⟨L, w, hsup, hpos, ?_⟩
  linarith [sq_nonneg (w 0)]

-- ============================================================================
-- Section 5: Part 4 — Compactness Characterization of M & Hilbert-Schmidt
-- ============================================================================

private lemma tridiag_normSq_le {c d : ℕ → ℚ} {δ : ℚ}
    (hc : ∀ k, |c k| ≤ δ) (hd : ∀ k, |d k| ≤ δ) {N : ℕ} {v : ℕ → ℚ} (hv : HasSupport N v) :
    l2NormSq (N + 1) (jacobiApply c d v) ≤ 9 * δ ^ 2 * l2NormSq N v := by
  have hc2 : ∀ k, c k ^ 2 ≤ δ ^ 2 := fun k => by
    have h1 := abs_le.mp (hc k); nlinarith
  have hd2 : ∀ k, d k ^ 2 ≤ δ ^ 2 := fun k => by
    have h1 := abs_le.mp (hd k); nlinarith
  have haux : ∀ M,
      l2NormSq (M + 1) (jacobiApply c d v) ≤
        3 * δ ^ 2 * (l2NormSq (M + 1) v + l2NormSq M v + ∑ k ∈ Finset.range M, v (k + 2) ^ 2 + v 1 ^ 2) := by
    intro M
    induction M with
    | zero =>
      unfold l2NormSq
      rw [Finset.sum_range_succ, Finset.sum_range_zero,
        Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero]
      dsimp only [jacobiApply]
      have h0 : (d 0 * v 0 + c 0 * v 1) ^ 2 ≤ 2 * (d 0 ^ 2 * v 0 ^ 2) + 2 * (c 0 ^ 2 * v 1 ^ 2) := by
        nlinarith [sq_nonneg (d 0 * v 0 - c 0 * v 1)]
      nlinarith [hd2 0, hc2 0, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg δ]
    | succ M ih =>
      unfold l2NormSq at ih ⊢
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs =>
        arg 2
        arg 1
        arg 1
        arg 1
        rw [Finset.sum_range_succ]
      conv_rhs =>
        arg 2
        arg 1
        arg 1
        arg 2
        rw [Finset.sum_range_succ]
      conv_rhs =>
        arg 2
        arg 1
        arg 2
        rw [Finset.sum_range_succ]
      have hterm : jacobiApply c d v (M + 1) ^ 2 ≤
          3 * δ ^ 2 * (v M ^ 2 + v (M + 1) ^ 2 + v (M + 2) ^ 2) := by
        dsimp only [jacobiApply]
        have h3 : (c M * v M + d (M + 1) * v (M + 1) + c (M + 1) * v (M + 2)) ^ 2 ≤
            3 * (c M ^ 2 * v M ^ 2 + d (M + 1) ^ 2 * v (M + 1) ^ 2 +
              c (M + 1) ^ 2 * v (M + 2) ^ 2) := by
          nlinarith [sq_nonneg (c M * v M - d (M + 1) * v (M + 1)),
            sq_nonneg (c M * v M - c (M + 1) * v (M + 2)),
            sq_nonneg (d (M + 1) * v (M + 1) - c (M + 1) * v (M + 2))]
        nlinarith [hc2 M, hd2 (M + 1), hc2 (M + 1), sq_nonneg (v M), sq_nonneg (v (M + 1)),
          sq_nonneg (v (M + 2))]
      nlinarith [sq_nonneg δ, sq_nonneg (v M), sq_nonneg (v (M + 1)), sq_nonneg (v (M + 2))]
  have hvN : l2NormSq (N + 1) v = l2NormSq N v := by
    unfold l2NormSq
    rw [Finset.sum_range_succ, hv N (le_refl N)]
    ring
  have htail : ∑ k ∈ Finset.range N, v (k + 2) ^ 2 + v 1 ^ 2 ≤ l2NormSq N v := by
    cases N with
    | zero =>
      unfold l2NormSq; rw [hv 1 (by omega)]; simp
    | succ M =>
      cases M with
      | zero =>
        unfold l2NormSq
        rw [Finset.sum_range_one, Finset.sum_range_one, hv 1 (by omega), hv 2 (by omega)]
        nlinarith [sq_nonneg (v 0)]
      | succ K =>
        have hshift : ∑ k ∈ Finset.range (K + 2), v (k + 2) ^ 2 =
            ∑ k ∈ Finset.range K, v (k + 2) ^ 2 := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            hv (K + 3) (by omega), hv (K + 2) (by omega)]
          ring
        rw [hshift]
        unfold l2NormSq
        have hsplit : ∑ k ∈ Finset.range (K + 2), v k ^ 2 =
            v 0 ^ 2 + v 1 ^ 2 + ∑ k ∈ Finset.range K, v (k + 2) ^ 2 := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          ring
        rw [hsplit]
        nlinarith [sq_nonneg (v 0)]
  have h1 := haux N
  rw [hvN] at h1
  nlinarith [sq_nonneg δ]

private lemma perturb_sub_trunc_eq (a b : ℕ → ℚ) (M : ℕ) (v : ℕ → ℚ) :
    (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) =
      jacobiApply (fun k => if k < M then 0 else a k - 1) (fun k => if k < M then 0 else b k) v := by
  funext k
  cases k with
  | zero =>
    dsimp only [jacobiPerturb, jacobiPerturbTrunc, freeJacobiApply, jacobiApply]
    split_ifs <;> ring
  | succ m =>
    dsimp only [jacobiPerturb, jacobiPerturbTrunc, freeJacobiApply, jacobiApply]
    split_ifs <;> ring

private lemma szego_iff_compact (a b : ℕ → ℚ) :
    InSzegoClass a b ↔
      ∀ (ε : ℚ), 0 < ε → ∃ M : ℕ, ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
        l2NormSq (N + 1) (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ≤
          ε * l2NormSq N v := by
  constructor
  · intro hsz ε hε
    let δ : ℚ := min (ε / 9) 1
    have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
    have hδ_sq : 9 * δ ^ 2 ≤ ε := by
      have h1 : δ ≤ ε / 9 := min_le_left _ _
      have h2 : δ ≤ 1 := min_le_right _ _
      nlinarith
    obtain ⟨M, hM⟩ := hsz δ hδ_pos
    refine ⟨M, fun N v hv => ?_⟩
    rw [perturb_sub_trunc_eq]
    have hc : ∀ k, |(if k < M then 0 else a k - 1)| ≤ δ := by
      intro k
      split_ifs with hk
      · rw [abs_zero]; exact le_of_lt hδ_pos
      · exact le_of_lt (hM k (by omega)).2
    have hd : ∀ k, |(if k < M then 0 else b k)| ≤ δ := by
      intro k
      split_ifs with hk
      · rw [abs_zero]; exact le_of_lt hδ_pos
      · exact le_of_lt (hM k (by omega)).1
    have hbd := tridiag_normSq_le hc hd hv
    have hnorm_nonneg : 0 ≤ l2NormSq N v :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    exact le_trans hbd (mul_le_mul_of_nonneg_right hδ_sq hnorm_nonneg)
  · intro hcomp ε hε
    have hε2 : 0 < (ε / 2) ^ 2 := by nlinarith
    obtain ⟨M, hM⟩ := hcomp ((ε / 2) ^ 2) hε2
    refine ⟨M + 1, fun n hn => ?_⟩
    have hbd := hM (n + 1) (basisVec n) (basisVec_support n)
    rw [perturb_sub_trunc_eq] at hbd
    have hnorm : l2NormSq (n + 1) (basisVec n) = 1 := by
      unfold l2NormSq basisVec
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; rw [if_neg hkn]; ring
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hnorm, mul_one] at hbd
    set T := jacobiApply (fun k => if k < M then 0 else a k - 1)
      (fun k => if k < M then 0 else b k) (basisVec n)
    have hTn : T n = b n := by
      cases n with
      | zero => omega
      | succ m =>
        dsimp only [T]
        rw [jacobiApply_basisVec_succ]
        simp only [basisVec, show ¬ (m + 1 < M) by omega, ↓reduceIte,
          show ¬ (m + 1 = m) by omega, show ¬ (m + 1 = m + 2) by omega]
        ring
    have hTn1 : T (n + 1) = a n - 1 := by
      cases n with
      | zero => omega
      | succ m =>
        dsimp only [T]
        rw [jacobiApply_basisVec_succ]
        simp only [basisVec, show ¬ (m + 1 < M) by omega, ↓reduceIte,
          show ¬ (m + 2 = m) by omega, show ¬ (m + 2 = m + 1) by omega]
        ring
    have hle_b : b n ^ 2 ≤ l2NormSq (n + 2) T := by
      unfold l2NormSq
      rw [← hTn]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (T k)) (Finset.mem_range.mpr (by omega))
    have hle_a : (a n - 1) ^ 2 ≤ l2NormSq (n + 2) T := by
      unfold l2NormSq
      rw [← hTn1]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (T k)) (Finset.mem_range.mpr (by omega))
    constructor
    · have hb2 : b n ^ 2 ≤ (ε / 2) ^ 2 := le_trans hle_b hbd
      have h1 : |b n| ^ 2 ≤ (ε / 2) ^ 2 := by rw [sq_abs]; exact hb2
      nlinarith [abs_nonneg (b n)]
    · have ha2 : (a n - 1) ^ 2 ≤ (ε / 2) ^ 2 := le_trans hle_a hbd
      have h1 : |a n - 1| ^ 2 ≤ (ε / 2) ^ 2 := by rw [sq_abs]; exact ha2
      nlinarith [abs_nonneg (a n - 1)]

private lemma hilbertSchmidt_imp_szego (a b : ℕ → ℚ) (hhs : IsHilbertSchmidt a b) :
    InSzegoClass a b := by
  rcases hhs with ⟨C, hC⟩
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hε2 : 0 < ε ^ 2 := by nlinarith
  have hstep : ∀ N : ℕ, ∃ n, N ≤ n ∧ ε ^ 2 ≤ b n ^ 2 + (a n - 1) ^ 2 := by
    intro N
    obtain ⟨n, hn, hbad⟩ := hnot N
    refine ⟨n, hn, ?_⟩
    by_cases hb : ε ≤ |b n|
    · have : ε ^ 2 ≤ b n ^ 2 := by
        have hsq : ε ^ 2 ≤ |b n| ^ 2 := by nlinarith [abs_nonneg (b n)]
        rwa [sq_abs] at hsq
      linarith [sq_nonneg (a n - 1)]
    · have ha : ε ≤ |a n - 1| := hbad (not_le.mp hb)
      have : ε ^ 2 ≤ (a n - 1) ^ 2 := by
        have hsq : ε ^ 2 ≤ |a n - 1| ^ 2 := by nlinarith [abs_nonneg (a n - 1)]
        rwa [sq_abs] at hsq
      linarith [sq_nonneg (b n)]
  have hgrow : ∀ K : ℕ, ∃ N : ℕ, (K : ℚ) * ε ^ 2 ≤
      (∑ k ∈ Finset.range N, b k ^ 2) + (∑ k ∈ Finset.range N, (a k - 1) ^ 2) := by
    intro K
    induction K with
    | zero =>
      refine ⟨0, ?_⟩; simp
    | succ K ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, hterm⟩ := hstep N
      refine ⟨n + 1, ?_⟩
      have hmono : (∑ k ∈ Finset.range N, (b k ^ 2 + (a k - 1) ^ 2)) +
          (b n ^ 2 + (a n - 1) ^ 2) ≤
          ∑ k ∈ Finset.range (n + 1), (b k ^ 2 + (a k - 1) ^ 2) := by
        rw [Finset.sum_range_succ]
        have hsub : ∑ k ∈ Finset.range N, (b k ^ 2 + (a k - 1) ^ 2) ≤
            ∑ k ∈ Finset.range n, (b k ^ 2 + (a k - 1) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            (fun k _ _ => by linarith [sq_nonneg (b k), sq_nonneg (a k - 1)])
        linarith
      rw [← Finset.sum_add_distrib] at hN ⊢
      push_cast
      linarith
  obtain ⟨K, _, hKgt⟩ := rat_exists_nat_gt (C / ε ^ 2)
  obtain ⟨N, hN⟩ := hgrow K
  have hCN := hC N
  have hlt : C < (K : ℚ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hKgt
  linarith

-- ============================================================================
-- Section 6: Part 5 — Essential Spectrum Stability under M
-- ============================================================================

private lemma ess_spectrum_stable (a b : ℕ → ℚ) (hsz : InSzegoClass a b)
    {lam : ℚ} (hlam : |lam| ≤ 2) (M₀ : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : ℕ → ℚ), M₀ < N ∧ HasSupport N v ∧ (∀ k, k < M₀ → v k = 0) ∧
      0 < l2NormSq N v ∧
      l2NormSq (N + 1) (fun k => jacobiApply a b v k - lam * v k) < ε * l2NormSq N v := by
  let δ : ℚ := min (ε / 36) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_sq : 18 * δ ^ 2 ≤ ε / 2 := by
    have h1 : δ ≤ ε / 36 := min_le_left _ _
    have h2 : δ ≤ 1 := min_le_right _ _
    nlinarith
  obtain ⟨M₂, hM₂⟩ := hsz δ hδ_pos
  let M₁ : ℕ := max M₀ (M₂ + 1)
  have hM₁_pos : 1 ≤ M₁ := le_trans (by omega) (le_max_right M₀ (M₂ + 1))
  have hM₁_ge0 : M₀ ≤ M₁ := le_max_left M₀ (M₂ + 1)
  obtain ⟨L, w, hLpos, hw_sup, hw_pos, hw_lt⟩ := weyl_seq_free_with_boundary hlam (by linarith : 0 < ε / 4)
  let v : ℕ → ℚ := fun k => if M₁ ≤ k then w (k - M₁) else 0
  have hv_sup : HasSupport (M₁ + L) v := by
    intro k hk
    dsimp only [v]
    split_ifs with h1
    · exact hw_sup (k - M₁) (by omega)
    · rfl
  have hv_left : ∀ k, k < M₀ → v k = 0 := by
    intro k hk
    dsimp only [v]
    rw [if_neg (by omega)]
  have hv_norm : l2NormSq (M₁ + L) v = l2NormSq L w := by
    unfold l2NormSq
    rw [Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range M₁, v k ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have : k < M₁ := Finset.mem_range.mp hk
      dsimp only [v]
      rw [if_neg (by omega)]
      ring
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [v]
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have hv_free :
      l2NormSq (M₁ + L + 1) (fun k => freeJacobiApply v k - lam * v k) =
        w 0 ^ 2 + l2NormSq (L + 1) (fun k => freeJacobiApply w k - lam * w k) := by
    unfold l2NormSq
    have hsplit : M₁ + L + 1 = M₁ + (L + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hM₁_sub : M₁ = (M₁ - 1) + 1 := by omega
    have hhead : ∑ k ∈ Finset.range M₁, (freeJacobiApply v k - lam * v k) ^ 2 = w 0 ^ 2 := by
      rw [hM₁_sub, Finset.sum_range_succ]
      have hprev : ∑ k ∈ Finset.range (M₁ - 1), (freeJacobiApply v k - lam * v k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hklt : k < M₁ - 1 := Finset.mem_range.mp hk
        cases k with
        | zero =>
          dsimp only [freeJacobiApply, jacobiApply, v]
          rw [if_neg (by omega), if_neg (by omega)]
          ring
        | succ j =>
          dsimp only [freeJacobiApply, jacobiApply, v]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
      rw [hprev, zero_add]
      cases hM : M₁ - 1 with
      | zero =>
        dsimp only [freeJacobiApply, jacobiApply, v]
        rw [if_neg (by omega), if_pos (by omega), show 1 - M₁ = 0 by omega]
        ring
      | succ j =>
        dsimp only [freeJacobiApply, jacobiApply, v]
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show j + 2 - M₁ = 0 by omega]
        ring
    have htail : ∑ k ∈ Finset.range (L + 1),
        (freeJacobiApply v (M₁ + k) - lam * v (M₁ + k)) ^ 2 =
        ∑ k ∈ Finset.range (L + 1), (freeJacobiApply w k - lam * w k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      cases k with
      | zero =>
        rw [Nat.add_zero]
        have hM1 : M₁ = (M₁ - 1) + 1 := by omega
        conv_lhs => rw [hM1]
        dsimp only [freeJacobiApply, jacobiApply, v]
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega),
          show (M₁ - 1) + 1 - M₁ = 0 by omega, show (M₁ - 1) + 2 - M₁ = 1 by omega]
        ring
      | succ j =>
        have hidx : M₁ + (j + 1) = (M₁ + j) + 1 := by omega
        rw [hidx]
        dsimp only [freeJacobiApply, jacobiApply, v]
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
          show M₁ + j - M₁ = j by omega, show (M₁ + j) + 1 - M₁ = j + 1 by omega,
          show (M₁ + j) + 2 - M₁ = j + 2 by omega]
    rw [hhead, htail]
  have hv_pert : l2NormSq (M₁ + L + 1) (jacobiPerturb a b v) ≤ 9 * δ ^ 2 * l2NormSq (M₁ + L) v := by
    have heq : jacobiPerturb a b v =
        jacobiApply (fun k => if k < M₂ then 0 else a k - 1)
          (fun k => if k < M₂ then 0 else b k) v := by
      funext k
      cases k with
      | zero =>
        dsimp only [jacobiPerturb, freeJacobiApply, jacobiApply]
        split_ifs with h0
        · have hv0 : v 0 = 0 := by dsimp only [v]; rw [if_neg (by omega)]
          have hv1 : v 1 = 0 := by dsimp only [v]; rw [if_neg (by omega)]
          rw [hv0, hv1]; ring
        · ring
      | succ m =>
        dsimp only [jacobiPerturb, freeJacobiApply, jacobiApply]
        by_cases hm : m < M₂
        · have hvm : v m = 0 := by dsimp only [v]; rw [if_neg (by omega)]
          have hvm1 : v (m + 1) = 0 := by dsimp only [v]; rw [if_neg (by omega)]
          rw [hvm, hvm1]
          by_cases hm1 : m + 1 < M₂
          · have hvm2 : v (m + 2) = 0 := by dsimp only [v]; rw [if_neg (by omega)]
            rw [hvm2]
            simp only [if_pos hm, if_pos hm1]
            ring
          · simp only [if_pos hm, if_neg hm1]
            ring
        · simp only [if_neg hm, if_neg (show ¬ (m + 1 < M₂) by omega)]
          ring
    rw [heq]
    have hc : ∀ k, |(if k < M₂ then 0 else a k - 1)| ≤ δ := by
      intro k; split_ifs with hk
      · rw [abs_zero]; exact le_of_lt hδ_pos
      · exact le_of_lt (hM₂ k (by omega)).2
    have hd : ∀ k, |(if k < M₂ then 0 else b k)| ≤ δ := by
      intro k; split_ifs with hk
      · rw [abs_zero]; exact le_of_lt hδ_pos
      · exact le_of_lt (hM₂ k (by omega)).1
    exact tridiag_normSq_le hc hd hv_sup
  have htri : l2NormSq (M₁ + L + 1) (fun k => jacobiApply a b v k - lam * v k) ≤
      2 * l2NormSq (M₁ + L + 1) (fun k => freeJacobiApply v k - lam * v k) +
      2 * l2NormSq (M₁ + L + 1) (jacobiPerturb a b v) := by
    unfold l2NormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [jacobiPerturb]
    nlinarith [sq_nonneg ((freeJacobiApply v k - lam * v k) - (jacobiApply a b v k - freeJacobiApply v k))]
  refine ⟨M₁ + L, v, by omega, hv_sup, hv_left, by rw [hv_norm]; exact hw_pos, ?_⟩
  rw [hv_free] at htri
  rw [hv_norm] at hv_pert ⊢
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_258246.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inverse_spectral_uniqueness
  · exact christoffel_darboux
  · refine ⟨fun lam hlam N v hv => freeJacobi_coercive hlam hv,
      fun N v hv => freeJacobi_rayleigh hv,
      fun lam hlam ε hε => freeJacobi_weyl hlam hε⟩
  · exact ⟨szego_iff_compact, hilbertSchmidt_imp_szego⟩
  · exact fun a b hsz lam hlam M₀ ε hε => ess_spectrum_stable a b hsz hlam M₀ hε
