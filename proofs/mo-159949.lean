import OMAStatements.S_mo_159949

open OMA.S_mo_159949

namespace OMA.P_mo_159949

/-! ### Section 1: Elementary Complex & Finite-Sum Helpers -/

section ComplexHelpers

private theorem cAdd_comm (x y : Real × Real) : cAdd x y = cAdd y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only [cAdd]; exact Prod.ext (by ring) (by ring)

private theorem cAdd_assoc (x y z : Real × Real) : cAdd (cAdd x y) z = cAdd x (cAdd y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  dsimp only [cAdd]; exact Prod.ext (by ring) (by ring)

private theorem cZero_add (x : Real × Real) : cAdd cZero x = x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cAdd, cZero]; exact Prod.ext (by ring) (by ring)

private theorem cAdd_zero (x : Real × Real) : cAdd x cZero = x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cAdd, cZero]; exact Prod.ext (by ring) (by ring)

private theorem cMul_comm (x y : Real × Real) : cMul x y = cMul y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only [cMul]; exact Prod.ext (by ring) (by ring)

private theorem cMul_assoc (x y z : Real × Real) : cMul (cMul x y) z = cMul x (cMul y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  dsimp only [cMul]; exact Prod.ext (by ring) (by ring)

private theorem cOne_mul (x : Real × Real) : cMul cOne x = x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cMul, cOne]; exact Prod.ext (by ring) (by ring)

private theorem cMul_one (x : Real × Real) : cMul x cOne = x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cMul, cOne]; exact Prod.ext (by ring) (by ring)

private theorem cZero_mul (x : Real × Real) : cMul cZero x = cZero := by
  rcases x with ⟨x1, x2⟩; dsimp only [cMul, cZero]; exact Prod.ext (by ring) (by ring)

private theorem cMul_zero (x : Real × Real) : cMul x cZero = cZero := by
  rcases x with ⟨x1, x2⟩; dsimp only [cMul, cZero]; exact Prod.ext (by ring) (by ring)

private theorem cMul_add (x y z : Real × Real) : cMul x (cAdd y z) = cAdd (cMul x y) (cMul x z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  dsimp only [cMul, cAdd]; exact Prod.ext (by ring) (by ring)

private theorem cAdd_mul (x y z : Real × Real) : cMul (cAdd x y) z = cAdd (cMul x z) (cMul y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  dsimp only [cMul, cAdd]; exact Prod.ext (by ring) (by ring)

private theorem cConj_mul (x y : Real × Real) : cConj (cMul x y) = cMul (cConj x) (cConj y) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only [cConj, cMul]; exact Prod.ext (by ring) (by ring)

private theorem cConj_conj (x : Real × Real) : cConj (cConj x) = x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cConj]; exact Prod.ext rfl (by ring)

private theorem cMul_conj_self (x : Real × Real) : cMul (cConj x) x = cOfReal (cNormSq x) := by
  rcases x with ⟨x1, x2⟩; dsimp only [cMul, cConj, cOfReal, cNormSq]; exact Prod.ext (by ring) (by ring)

private theorem cNormSq_nonneg (x : Real × Real) : 0 ≤ cNormSq x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cNormSq]; nlinarith

private theorem cNormSq_eq_zero_iff (x : Real × Real) : cNormSq x = 0 ↔ x = cZero := by
  rcases x with ⟨x1, x2⟩; dsimp only [cNormSq, cZero]
  constructor
  · intro h; exact Prod.ext (by nlinarith) (by nlinarith)
  · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; subst h1; subst h2; ring

private theorem cNormSq_mul (x y : Real × Real) : cNormSq (cMul x y) = cNormSq x * cNormSq y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; dsimp only [cNormSq, cMul]; ring

private theorem cNormSq_smul (r : Real) (x : Real × Real) : cNormSq (cSmul r x) = r * r * cNormSq x := by
  rcases x with ⟨x1, x2⟩; dsimp only [cNormSq, cSmul]; ring

private theorem cMul_eq_zero_of_ne {a b : Real × Real} (ha : a ≠ cZero) (hab : cMul a b = cZero) :
    b = cZero := by
  have hna : cNormSq a ≠ 0 := fun h => ha ((cNormSq_eq_zero_iff a).mp h)
  have hnab : cNormSq a * cNormSq b = 0 := by
    rw [← cNormSq_mul, hab]; exact (cNormSq_eq_zero_iff cZero).mpr rfl
  rcases mul_eq_zero.mp hnab with h1 | h2
  · exact absurd h1 hna
  · exact (cNormSq_eq_zero_iff b).mp h2

private theorem cPow_conj_mul (u : Real × Real) (hu : cNormSq u = 1) (n : Nat) :
    cMul (cPow (cConj u) n) (cPow u n) = cOne := by
  induction n with
  | zero => exact cOne_mul cOne
  | succ n ih =>
    dsimp only [cPow]
    have hu1 : cMul (cConj u) u = cOne := by rw [cMul_conj_self, hu]; rfl
    calc
      cMul (cMul (cPow (cConj u) n) (cConj u)) (cMul (cPow u n) u)
          = cMul (cMul (cPow (cConj u) n) (cPow u n)) (cMul (cConj u) u) := by
            rw [cMul_assoc, ← cMul_assoc (cConj u), cMul_comm (cConj u) (cPow u n),
                cMul_assoc (cPow u n), ← cMul_assoc]
      _ = cMul cOne cOne := by rw [ih, hu1]
      _ = cOne := cOne_mul cOne

private theorem cPow_conj (u : Real × Real) (n : Nat) : cConj (cPow u n) = cPow (cConj u) n := by
  induction n with
  | zero => dsimp only [cPow, cConj, cOne]; exact Prod.ext rfl (by ring)
  | succ n ih => dsimp only [cPow]; rw [cConj_mul, ih]

private theorem cSum_congr {N : Nat} {f g : Nat → Real × Real}
    (h : ∀ n, n < N → f n = g n) : cSum N f = cSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [cSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem rSum_congr {N : Nat} {f g : Nat → Real}
    (h : ∀ n, n < N → f n = g n) : rSum N f = rSum N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [rSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem cSum_zero {N : Nat} {f : Nat → Real × Real}
    (h : ∀ n, n < N → f n = cZero) : cSum N f = cZero := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [cSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), cAdd_zero]

private theorem cSum_add (N : Nat) (f g : Nat → Real × Real) :
    cSum N (fun n => cAdd (f n) (g n)) = cAdd (cSum N f) (cSum N g) := by
  induction N with
  | zero => dsimp only [cSum]; rw [cAdd_zero]
  | succ n ih =>
    dsimp only [cSum]; rw [ih]
    rw [cAdd_assoc, ← cAdd_assoc (cSum n g), cAdd_comm (cSum n g) (f n), cAdd_assoc (f n), ← cAdd_assoc]

private theorem cSum_mul_left (c : Real × Real) (N : Nat) (f : Nat → Real × Real) :
    cMul c (cSum N f) = cSum N (fun n => cMul c (f n)) := by
  induction N with
  | zero => exact cMul_zero c
  | succ n ih => dsimp only [cSum]; rw [cMul_add, ih]

private theorem cSum_mul_right (c : Real × Real) (N : Nat) (f : Nat → Real × Real) :
    cMul (cSum N f) c = cSum N (fun n => cMul (f n) c) := by
  induction N with
  | zero => exact cZero_mul c
  | succ n ih => dsimp only [cSum]; rw [cAdd_mul, ih]

private theorem cSum_swap (M N : Nat) (f : Nat → Nat → Real × Real) :
    cSum M (fun i => cSum N (fun j => f i j)) = cSum N (fun j => cSum M (fun i => f i j)) := by
  induction M with
  | zero =>
    dsimp only [cSum]
    symm
    exact cSum_zero (fun _ _ => rfl)
  | succ m ih =>
    dsimp only [cSum]
    rw [ih, ← cSum_add]

private theorem cSum_single {N k : Nat} (hk : k < N) (f : Nat → Real × Real) :
    cSum N (fun n => if n = k then f n else cZero) = f k := by
  induction N with
  | zero => omega
  | succ m ih =>
    dsimp only [cSum]
    by_cases hkm : m = k
    · subst hkm
      have hz : cSum m (fun n => if n = m then f n else cZero) = cZero :=
        cSum_zero (fun n hn => by rw [if_neg (by omega)])
      rw [hz, if_pos rfl, cZero_add]
    · rw [if_neg hkm, cAdd_zero, ih (by omega)]

private theorem cSum_ofReal (N : Nat) (f : Nat → Real) :
    cSum N (fun n => cOfReal (f n)) = cOfReal (rSum N f) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp only [cSum, rSum]
    rw [ih]; dsimp only [cAdd, cOfReal]; exact Prod.ext rfl (by ring)

private theorem cSum_shift_left (N : Nat) (f : Nat → Real × Real) :
    cSum (N + 1) (fun n => if n = 0 then cZero else f (n - 1)) = cSum N f := by
  induction N with
  | zero => dsimp only [cSum]; rw [if_pos rfl, cZero_add]
  | succ n ih =>
    change cAdd (cSum (n + 1) (fun k => if k = 0 then cZero else f (k - 1)))
      (if n + 1 = 0 then cZero else f (n + 1 - 1)) = cAdd (cSum n f) (f n)
    rw [ih, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]

private theorem rSum_nonneg {N : Nat} {f : Nat → Real}
    (h : ∀ n, n < N → 0 ≤ f n) : 0 ≤ rSum N f := by
  induction N with
  | zero => exact le_refl 0
  | succ n ih =>
    dsimp only [rSum]
    linarith [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem rSum_le {N : Nat} {f g : Nat → Real}
    (h : ∀ n, n < N → f n ≤ g n) : rSum N f ≤ rSum N g := by
  induction N with
  | zero => exact le_refl 0
  | succ n ih =>
    dsimp only [rSum]
    linarith [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem rSum_eq_zero_iff {N : Nat} {f : Nat → Real}
    (hnn : ∀ n, n < N → 0 ≤ f n) : rSum N f = 0 ↔ ∀ n, n < N → f n = 0 := by
  induction N with
  | zero => exact ⟨fun _ n hn => absurd hn (Nat.not_lt_zero n), fun _ => rfl⟩
  | succ n ih =>
    dsimp only [rSum]
    have hnn' : ∀ k, k < n → 0 ≤ f k := fun k hk => hnn k (Nat.lt_succ_of_lt hk)
    have hsum_nn : 0 ≤ rSum n f := rSum_nonneg hnn'
    have hfn_nn : 0 ≤ f n := hnn n (Nat.lt_succ_self n)
    constructor
    · intro h0 k hk
      have h1 : rSum n f = 0 := by linarith
      have h2 : f n = 0 := by linarith
      by_cases hkn : k = n
      · subst hkn; exact h2
      · exact (ih hnn').mp h1 k (by omega)
    · intro hall
      rw [(ih hnn').mpr (fun k hk => hall k (Nat.lt_succ_of_lt hk)), hall n (Nat.lt_succ_self n), add_zero]

private theorem innerN_self (N : Nat) (ξ : Nat → Real × Real) :
    innerN N ξ ξ = cOfReal (normSqN N ξ) := by
  unfold innerN normSqN
  rw [← cSum_ofReal]
  exact cSum_congr (fun n _ => cMul_conj_self (ξ n))

private theorem innerN_ext_support {N M : Nat} (hNM : N ≤ M) {ξ η : Nat → Real × Real}
    (hξ : HasSupport N ξ) : innerN M ξ η = innerN N ξ η := by
  induction M with
  | zero =>
    have : N = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hNm : N ≤ m
    · dsimp only [innerN, cSum]
      rw [hξ m hNm]
      have h0 : cMul (cConj cZero) (η m) = cZero := by
        dsimp only [cConj, cZero, cMul]; exact Prod.ext (by ring) (by ring)
      rw [h0, cAdd_zero]
      exact ih hNm
    · have : N = m + 1 := by omega
      subst this; rfl

private theorem innerN_cauchy_schwarz (N : Nat) (ξ η : Nat → Real × Real) :
    cNormSq (innerN N ξ η) ≤ normSqN N ξ * normSqN N η := by
  induction N with
  | zero =>
    dsimp only [innerN, normSqN, cSum, rSum, cNormSq, cZero]; linarith
  | succ n ih =>
    dsimp only [innerN, normSqN, cSum, rSum]
    let S := innerN n ξ η
    let a := cMul (cConj (ξ n)) (η n)
    have hS : cSum n (fun k => cMul (cConj (ξ k)) (η k)) = S := rfl
    rw [hS]
    have hnn_ξ : 0 ≤ normSqN n ξ := rSum_nonneg (fun k _ => cNormSq_nonneg (ξ k))
    have hnn_η : 0 ≤ normSqN n η := rSum_nonneg (fun k _ => cNormSq_nonneg (η k))
    have hnn_ξn : 0 ≤ cNormSq (ξ n) := cNormSq_nonneg (ξ n)
    have hnn_ηn : 0 ≤ cNormSq (η n) := cNormSq_nonneg (η n)
    have ha_norm : cNormSq a = cNormSq (ξ n) * cNormSq (η n) := by
      dsimp only [a]; rw [cNormSq_mul]; dsimp only [cNormSq, cConj]; ring
    have hcross : (S.1 * a.1 + S.2 * a.2) ^ 2 ≤ cNormSq S * cNormSq a := by
      dsimp only [cNormSq]; nlinarith [sq_nonneg (S.1 * a.2 - S.2 * a.1)]
    have hcross2 : (S.1 * a.1 + S.2 * a.2) ^ 2 ≤ (normSqN n ξ * cNormSq (η n)) * (cNormSq (ξ n) * normSqN n η) := by
      have hmul : cNormSq S * cNormSq a ≤ (normSqN n ξ * normSqN n η) * (cNormSq (ξ n) * cNormSq (η n)) := by
        rw [ha_norm]
        exact mul_le_mul_of_nonneg_right ih (mul_nonneg hnn_ξn hnn_ηn)
      linarith
    have hamgm : 2 * (S.1 * a.1 + S.2 * a.2) ≤ normSqN n ξ * cNormSq (η n) + cNormSq (ξ n) * normSqN n η := by
      by_contra h
      have hpos_sum : 0 ≤ normSqN n ξ * cNormSq (η n) + cNormSq (ξ n) * normSqN n η :=
        add_nonneg (mul_nonneg hnn_ξ hnn_ηn) (mul_nonneg hnn_ξn hnn_η)
      nlinarith [sq_nonneg (normSqN n ξ * cNormSq (η n) - cNormSq (ξ n) * normSqN n η)]
    have hexp : cNormSq (cAdd S a) = cNormSq S + 2 * (S.1 * a.1 + S.2 * a.2) + cNormSq a := by
      dsimp only [cNormSq, cAdd]; ring
    change cNormSq (cAdd S a) ≤ (normSqN n ξ + cNormSq (ξ n)) * (normSqN n η + cNormSq (η n))
    rw [hexp, ha_norm]
    linarith [show (normSqN n ξ + cNormSq (ξ n)) * (normSqN n η + cNormSq (η n)) =
      normSqN n ξ * normSqN n η + (normSqN n ξ * cNormSq (η n) + cNormSq (ξ n) * normSqN n η) +
      cNormSq (ξ n) * cNormSq (η n) by ring]

private theorem isAdjointPair_comp {S Ss T Ts : (Nat → Real × Real) → (Nat → Real × Real)}
    (hS : IsAdjointPair S Ss) (hT : IsAdjointPair T Ts) :
    IsAdjointPair (opComp S T) (opComp Ts Ss) := by
  intro N ξ η hξ hη
  obtain ⟨M1, hNM1, hTξ, _, _⟩ := hT N ξ η hξ hη
  have hη1 : HasSupport M1 η := fun n hn => hη n (le_trans hNM1 hn)
  obtain ⟨M2, hM1M2, hSTξ, hSsη, hinnerS⟩ := hS M1 (T ξ) η hTξ hη1
  have hξ2 : HasSupport M2 ξ := fun n hn => hξ n (le_trans (le_trans hNM1 hM1M2) hn)
  obtain ⟨M3, hM2M3, _, hTsSsη, hinnerT⟩ := hT M2 ξ (Ss η) hξ2 hSsη
  refine ⟨M3, le_trans (le_trans hNM1 hM1M2) hM2M3, ?_, hTsSsη, ?_⟩
  · exact fun n hn => hSTξ n (le_trans hM2M3 hn)
  · dsimp only [opComp]
    rw [innerN_ext_support hM2M3 hSTξ, hinnerS, ← innerN_ext_support hM2M3 (fun n hn => hTξ n (le_trans hM1M2 hn)), hinnerT]

private theorem pow_strict_anti {q : Real} (hq0 : 0 < q) (hq1 : q < 1) {a b : Nat} (h : a < b) :
    q ^ b < q ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [pow_succ, pow_add]
  have hqa : 0 < q ^ a := pow_pos hq0 a
  have hqd : q ^ d ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
  have hqd1 : q ^ d * q < 1 := by nlinarith
  have hassoc : q ^ a * q ^ d * q = q ^ a * (q ^ d * q) := by ring
  nlinarith

private theorem pow_inj_of_unit {q : Real} (hq0 : 0 < q) (hq1 : q < 1) {a b : Nat} (h : q ^ a = q ^ b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (ne_of_gt (pow_strict_anti hq0 hq1 hlt))
  · exact heq
  · exact absurd h (ne_of_lt (pow_strict_anti hq0 hq1 hgt))

end ComplexHelpers

/-! ### Section 2: Part 1 — Quantum `SU_q(2)` Irreducible `*`-Representations -/

section Part1

private theorem part1_suq2_char (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (α γ : Real × Real) :
    IsSUq2Char q α γ ↔ γ = cZero ∧ cNormSq α = 1 := by
  constructor
  · rintro ⟨h1, h2, _, _, _⟩
    have h1r := congrArg Prod.fst h1
    have h2r := congrArg Prod.fst h2
    dsimp only [cAdd, cMul, cConj, cSmul, cOne] at h1r h2r
    have hq2 : 1 - q * q > 0 := by nlinarith
    have hg0 : cNormSq γ = 0 := by dsimp only [cNormSq]; nlinarith
    have hγ : γ = cZero := (cNormSq_eq_zero_iff γ).mp hg0
    have hα : cNormSq α = 1 := by dsimp only [cNormSq] at hg0 ⊢; linarith
    exact ⟨hγ, hα⟩
  · rintro ⟨rfl, hα⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [cAdd, cMul, cConj, cZero, cOne]
      dsimp only [cNormSq] at hα
      exact Prod.ext (by linarith) (by ring)
    · dsimp only [cAdd, cMul, cConj, cSmul, cZero, cOne]
      dsimp only [cNormSq] at hα
      exact Prod.ext (by linarith) (by ring)
    · dsimp only [cMul, cConj, cZero]; exact Prod.ext (by ring) (by ring)
    · dsimp only [cMul, cSmul, cZero]; exact Prod.ext (by ring) (by ring)
    · dsimp only [cMul, cConj, cSmul, cZero]; exact Prod.ext (by ring) (by ring)

private theorem part1_suq2_pi_rep (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (u : Real × Real) (hu : cNormSq u = 1) :
    IsSUq2Rep q (suq2Alpha q) (suq2AlphaStar q) (suq2Gamma q u) (suq2GammaStar q u) := by
  have hlin_α : IsLinearOp (suq2Alpha q) :=
    ⟨fun ξ η n => by dsimp only [suq2Alpha, cSmul, cAdd]; exact Prod.ext (by ring) (by ring),
     fun c ξ n => by dsimp only [suq2Alpha, cSmul, cMul]; exact Prod.ext (by ring) (by ring)⟩
  have hlin_αs : IsLinearOp (suq2AlphaStar q) := by
    refine ⟨fun ξ η n => ?_, fun c ξ n => ?_⟩
    · cases n with
      | zero => dsimp only [suq2AlphaStar, cAdd, cZero]; exact Prod.ext (by ring) (by ring)
      | succ n => dsimp only [suq2AlphaStar, cSmul, cAdd]; exact Prod.ext (by ring) (by ring)
    · cases n with
      | zero => dsimp only [suq2AlphaStar, cMul, cZero]; exact Prod.ext (by ring) (by ring)
      | succ n => dsimp only [suq2AlphaStar, cSmul, cMul]; exact Prod.ext (by ring) (by ring)
  have hlin_γ : IsLinearOp (suq2Gamma q u) :=
    ⟨fun ξ η n => by dsimp only [suq2Gamma, cSmul, cMul, cAdd]; exact Prod.ext (by ring) (by ring),
     fun c ξ n => by dsimp only [suq2Gamma, cSmul, cMul]; exact Prod.ext (by ring) (by ring)⟩
  have hlin_γs : IsLinearOp (suq2GammaStar q u) :=
    ⟨fun ξ η n => by dsimp only [suq2GammaStar, cSmul, cMul, cConj, cAdd]; exact Prod.ext (by ring) (by ring),
     fun c ξ n => by dsimp only [suq2GammaStar, cSmul, cMul, cConj]; exact Prod.ext (by ring) (by ring)⟩
  have hadj_α : IsAdjointPair (suq2Alpha q) (suq2AlphaStar q) := by
    intro N ξ η hξ hη
    refine ⟨N + 1, Nat.le_succ N, ?_, ?_, ?_⟩
    · intro n hn
      dsimp only [suq2Alpha]
      rw [hξ (n + 1) (by omega)]
      dsimp only [cSmul, cZero]; exact Prod.ext (by ring) (by ring)
    · intro n hn
      cases n with
      | zero => omega
      | succ n =>
        dsimp only [suq2AlphaStar]
        rw [hη n (by omega)]
        dsimp only [cSmul, cZero]; exact Prod.ext (by ring) (by ring)
    · dsimp only [innerN]
      have htop : cMul (cConj (suq2Alpha q ξ N)) (η N) = cZero := by
        dsimp only [suq2Alpha]; rw [hξ (N + 1) (by omega), hη N (le_refl N)]
        dsimp only [cSmul, cConj, cMul, cZero]; exact Prod.ext (by ring) (by ring)
      have hlhs : cSum (N + 1) (fun n => cMul (cConj (suq2Alpha q ξ n)) (η n)) =
          cSum N (fun n => cMul (cConj (suq2Alpha q ξ n)) (η n)) := by
        dsimp only [cSum]; rw [htop, cAdd_zero]
      rw [hlhs, ← cSum_shift_left N]
      apply cSum_congr
      intro n _
      cases n with
      | zero =>
        rw [if_pos rfl]
        dsimp only [suq2AlphaStar, cMul, cZero]; exact Prod.ext (by ring) (by ring)
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
        dsimp only [suq2Alpha, suq2AlphaStar, cSmul, cConj, cMul]
        exact Prod.ext (by ring) (by ring)
  have hadj_γ : IsAdjointPair (suq2Gamma q u) (suq2GammaStar q u) := by
    intro N ξ η hξ hη
    refine ⟨N, le_refl N, ?_, ?_, ?_⟩
    · intro n hn; dsimp only [suq2Gamma]; rw [hξ n hn]
      dsimp only [cSmul, cMul, cZero]; exact Prod.ext (by ring) (by ring)
    · intro n hn; dsimp only [suq2GammaStar]; rw [hη n hn]
      dsimp only [cSmul, cMul, cZero]; exact Prod.ext (by ring) (by ring)
    · dsimp only [innerN]
      apply cSum_congr; intro n _
      dsimp only [suq2Gamma, suq2GammaStar, cSmul, cConj, cMul]
      exact Prod.ext (by ring) (by ring)
  have hsqrt : ∀ n : Nat,
      Real.sqrt (1 - q ^ (2 * (n + 1))) * Real.sqrt (1 - q ^ (2 * (n + 1))) =
        1 - q ^ (2 * (n + 1)) := by
    intro n
    have hlt : q ^ (2 * (n + 1)) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
    exact Real.mul_self_sqrt (by linarith)
  have hpow2 : ∀ n : Nat, q ^ n * q ^ n = q ^ (2 * n) := by
    intro n; rw [← pow_add, two_mul]
  refine ⟨hlin_α, hlin_αs, hlin_γ, hlin_γs, hadj_α, hadj_γ, ?_, ?_, ?_, ?_, ?_⟩
  · -- α* α + γ* γ = 1
    intro ξ n
    dsimp only [opAdd, opComp, suq2Gamma, suq2GammaStar]
    cases n with
    | zero =>
      dsimp only [suq2AlphaStar, cSmul, cMul, cConj, cAdd, cZero]
      dsimp only [cNormSq] at hu
      refine Prod.ext ?_ ?_
      · dsimp only
        trans ((u.1 * u.1 + u.2 * u.2) * (ξ 0).1)
        · simp only [pow_zero]; ring
        · rw [hu, one_mul]
      · dsimp only
        trans ((u.1 * u.1 + u.2 * u.2) * (ξ 0).2)
        · simp only [pow_zero]; ring
        · rw [hu, one_mul]
    | succ m =>
      dsimp only [suq2Alpha, suq2AlphaStar, cSmul, cMul, cConj, cAdd]
      have hs := hsqrt m
      have hp := hpow2 (m + 1)
      dsimp only [cNormSq] at hu
      refine Prod.ext ?_ ?_
      · dsimp only
        trans ((Real.sqrt (1 - q ^ (2 * (m + 1))) * Real.sqrt (1 - q ^ (2 * (m + 1))) +
          (q ^ (m + 1) * q ^ (m + 1)) * (u.1 * u.1 + u.2 * u.2)) * (ξ (m + 1)).1)
        · ring
        · rw [hs, hp, hu]; ring
      · dsimp only
        trans ((Real.sqrt (1 - q ^ (2 * (m + 1))) * Real.sqrt (1 - q ^ (2 * (m + 1))) +
          (q ^ (m + 1) * q ^ (m + 1)) * (u.1 * u.1 + u.2 * u.2)) * (ξ (m + 1)).2)
        · ring
        · rw [hs, hp, hu]; ring
  · -- α α* + q^2 γ* γ = 1
    intro ξ n
    dsimp only [opAdd, opComp, opRSmul, suq2Alpha, suq2AlphaStar, suq2Gamma, suq2GammaStar,
      cSmul, cMul, cConj, cAdd]
    have hs := hsqrt n
    have hp : q * q * (q ^ n * q ^ n) = q ^ (2 * (n + 1)) := by
      have : 2 * (n + 1) = n + n + 2 := by omega
      rw [this, pow_add, pow_add, sq]; ring
    dsimp only [cNormSq] at hu
    refine Prod.ext ?_ ?_
    · dsimp only
      trans ((Real.sqrt (1 - q ^ (2 * (n + 1))) * Real.sqrt (1 - q ^ (2 * (n + 1))) +
        (q * q * (q ^ n * q ^ n)) * (u.1 * u.1 + u.2 * u.2)) * (ξ n).1)
      · ring
      · rw [hs, hp, hu]; ring
    · dsimp only
      trans ((Real.sqrt (1 - q ^ (2 * (n + 1))) * Real.sqrt (1 - q ^ (2 * (n + 1))) +
        (q * q * (q ^ n * q ^ n)) * (u.1 * u.1 + u.2 * u.2)) * (ξ n).2)
      · ring
      · rw [hs, hp, hu]; ring
  · -- γ* γ = γ γ*
    intro ξ n
    dsimp only [opComp, suq2Gamma, suq2GammaStar, cSmul, cMul, cConj]
    exact Prod.ext (by ring) (by ring)
  · -- α γ = q γ α
    intro ξ n
    dsimp only [opComp, opRSmul, suq2Alpha, suq2Gamma, cSmul, cMul]
    rw [pow_succ]; exact Prod.ext (by ring) (by ring)
  · -- α γ* = q γ* α
    intro ξ n
    dsimp only [opComp, opRSmul, suq2Alpha, suq2GammaStar, cSmul, cMul, cConj]
    rw [pow_succ]; exact Prod.ext (by ring) (by ring)

private theorem suq2Gamma_basis (q : Real) (u : Real × Real) (k : Nat) :
    suq2Gamma q u (basisE k) = fun m => cMul (cSmul (q ^ k) u) (basisE k m) := by
  funext m
  dsimp only [suq2Gamma, basisE]
  by_cases hmk : m = k
  · subst hmk; rw [if_pos rfl]; dsimp only [cSmul, cMul, cOne]; exact Prod.ext (by ring) (by ring)
  · rw [if_neg hmk]; dsimp only [cSmul, cMul, cZero]; exact Prod.ext (by ring) (by ring)

private theorem suq2AlphaStar_basis (q : Real) (k : Nat) :
    suq2AlphaStar q (basisE k) =
      fun m => cMul (cOfReal (Real.sqrt (1 - q ^ (2 * (k + 1))))) (basisE (k + 1) m) := by
  funext m
  cases m with
  | zero =>
    dsimp only [suq2AlphaStar, basisE]; rw [if_neg (Nat.succ_ne_zero k).symm]
    dsimp only [cMul, cOfReal, cZero]; exact Prod.ext (by ring) (by ring)
  | succ m =>
    dsimp only [suq2AlphaStar, basisE]
    by_cases hmk : m = k
    · subst hmk; rw [if_pos rfl, if_pos rfl]
      dsimp only [cSmul, cMul, cOfReal, cOne]; exact Prod.ext (by ring) (by ring)
    · rw [if_neg hmk, if_neg (by omega)]
      dsimp only [cSmul, cMul, cOfReal, cZero]; exact Prod.ext (by ring) (by ring)

private theorem part1_suq2_schur (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (u : Real × Real) (hu : cNormSq u = 1)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) (hlin : IsLinearOp T)
    (hαs : ∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n)
    (hγ : ∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q u) T ξ n) :
    ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  have hdiag : ∀ k n, n ≠ k → T (basisE k) n = cZero := by
    intro k n hnk
    have h1 := hγ (basisE k) n
    dsimp only [opComp] at h1
    rw [suq2Gamma_basis, hlin.2] at h1
    dsimp only [suq2Gamma] at h1
    have hdiff : cMul (cSub (cSmul (q ^ k) u) (cSmul (q ^ n) u)) (T (basisE k) n) = cZero := by
      have h1' : cMul (cSmul (q ^ k) u) (T (basisE k) n) = cMul (cSmul (q ^ n) u) (T (basisE k) n) := by
        rw [h1]; dsimp only [cSmul, cMul]; exact Prod.ext (by ring) (by ring)
      have h1a := congrArg Prod.fst h1'
      have h1b := congrArg Prod.snd h1'
      dsimp only [cMul, cSub, cSmul, cZero] at h1a h1b ⊢
      exact Prod.ext (by linarith) (by linarith)
    have hne : cSub (cSmul (q ^ k) u) (cSmul (q ^ n) u) ≠ cZero := by
      intro hz
      have hns : cNormSq (cSub (cSmul (q ^ k) u) (cSmul (q ^ n) u)) = 0 :=
        (cNormSq_eq_zero_iff _).mpr hz
      have hns_eq : cNormSq (cSub (cSmul (q ^ k) u) (cSmul (q ^ n) u)) =
          (q ^ k - q ^ n) * (q ^ k - q ^ n) * cNormSq u := by
        dsimp only [cNormSq, cSub, cSmul]; ring
      rw [hns_eq, hu, mul_one] at hns
      have hqeq : q ^ k = q ^ n := by nlinarith
      exact hnk (pow_inj_of_unit hq0 hq1 hqeq).symm
    exact cMul_eq_zero_of_ne hne hdiff
  have hconst : ∀ k, T (basisE k) k = T (basisE 0) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hαs (basisE k) (k + 1)
      dsimp only [opComp] at h1
      rw [suq2AlphaStar_basis, hlin.2] at h1
      dsimp only [suq2AlphaStar] at h1
      have hpos : 0 < Real.sqrt (1 - q ^ (2 * (k + 1))) :=
        Real.sqrt_pos.mpr (by linarith [pow_lt_one₀ (le_of_lt hq0) hq1 (show 2 * (k + 1) ≠ 0 by omega)])
      have ha := congrArg Prod.fst h1
      have hb := congrArg Prod.snd h1
      dsimp only [cMul, cOfReal, cSmul] at ha hb
      have heq : T (basisE (k + 1)) (k + 1) = T (basisE k) k :=
        Prod.ext (by nlinarith) (by nlinarith)
      rw [heq, ih]
  refine ⟨T (basisE 0) 0, fun k n => ?_⟩
  by_cases hnk : n = k
  · subst hnk; dsimp only [basisE]; rw [if_pos rfl, cMul_one, hconst n]
  · dsimp only [basisE]; rw [if_neg hnk, cMul_zero, hdiag k n hnk]

private theorem part1_suq2_inequiv (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (u v : Real × Real) (hu : cNormSq u = 1) (hv : cNormSq v = 1) (huv : u ≠ v)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) (hlin : IsLinearOp T)
    (hαs : ∀ ξ n, opComp T (suq2AlphaStar q) ξ n = opComp (suq2AlphaStar q) T ξ n)
    (hγ : ∀ ξ n, opComp T (suq2Gamma q u) ξ n = opComp (suq2Gamma q v) T ξ n) :
    ∀ k n, T (basisE k) n = cZero := by
  have hbase : ∀ n, T (basisE 0) n = cZero := by
    intro n
    have h1 := hγ (basisE 0) n
    dsimp only [opComp] at h1
    rw [suq2Gamma_basis, hlin.2] at h1
    dsimp only [suq2Gamma] at h1
    have hdiff : cMul (cSub (cSmul (q ^ 0) u) (cSmul (q ^ n) v)) (T (basisE 0) n) = cZero := by
      have h1' : cMul (cSmul (q ^ 0) u) (T (basisE 0) n) = cMul (cSmul (q ^ n) v) (T (basisE 0) n) := by
        rw [h1]; dsimp only [cSmul, cMul]; exact Prod.ext (by ring) (by ring)
      have h1a := congrArg Prod.fst h1'
      have h1b := congrArg Prod.snd h1'
      dsimp only [cMul, cSub, cSmul, cZero] at h1a h1b ⊢
      exact Prod.ext (by linarith) (by linarith)
    have hne : cSub (cSmul (q ^ 0) u) (cSmul (q ^ n) v) ≠ cZero := by
      intro hz
      have heq : cSmul (q ^ 0) u = cSmul (q ^ n) v := by
        have ha := congrArg Prod.fst hz
        have hb := congrArg Prod.snd hz
        dsimp only [cSub, cZero] at ha hb
        exact Prod.ext (by linarith) (by linarith)
      cases n with
      | zero =>
        dsimp only [pow_zero, cSmul] at heq
        have hu' : u = v := by
          have ha := congrArg Prod.fst heq
          have hb := congrArg Prod.snd heq
          exact Prod.ext (by linarith) (by linarith)
        exact huv hu'
      | succ m =>
        have hns := congrArg cNormSq heq
        rw [cNormSq_smul, cNormSq_smul, pow_zero, hu, hv] at hns
        have hlt : q ^ (m + 1) < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (Nat.succ_ne_zero m)
        have hpos : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
        nlinarith
    exact cMul_eq_zero_of_ne hne hdiff
  intro k
  induction k with
  | zero => exact hbase
  | succ k ih =>
    intro n
    have h1 := hαs (basisE k) n
    dsimp only [opComp] at h1
    rw [suq2AlphaStar_basis, hlin.2] at h1
    have hrhs : suq2AlphaStar q (T (basisE k)) n = cZero := by
      cases n with
      | zero => rfl
      | succ m =>
        dsimp only [suq2AlphaStar]; rw [ih m]
        dsimp only [cSmul, cZero]; exact Prod.ext (by ring) (by ring)
    rw [hrhs] at h1
    have hpos : 0 < Real.sqrt (1 - q ^ (2 * (k + 1))) :=
      Real.sqrt_pos.mpr (by linarith [pow_lt_one₀ (le_of_lt hq0) hq1 (show 2 * (k + 1) ≠ 0 by omega)])
    have ha := congrArg Prod.fst h1
    have hb := congrArg Prod.snd h1
    dsimp only [cMul, cOfReal, cZero] at ha hb ⊢
    exact Prod.ext (by nlinarith) (by nlinarith)

end Part1

/-! ### Section 3: Part 2 — Standard Podleś Sphere `S²_q` Embedding & Uniqueness -/

section Part2

private theorem opLinear_comp {S T : (Nat → Real × Real) → (Nat → Real × Real)}
    (hS : IsLinearOp S) (hT : IsLinearOp T) : IsLinearOp (opComp S T) := by
  refine ⟨fun ξ η n => ?_, fun c ξ n => ?_⟩
  · dsimp only [opComp]
    have h1 : T (fun k => cAdd (ξ k) (η k)) = fun k => cAdd (T ξ k) (T η k) := funext (hT.1 ξ η)
    rw [h1, hS.1]
  · dsimp only [opComp]
    have h1 : T (fun k => cMul c (ξ k)) = fun k => cMul c (T ξ k) := funext (hT.2 c ξ)
    rw [h1, hS.2]

private theorem opLinear_rsmul {T : (Nat → Real × Real) → (Nat → Real × Real)} (hT : IsLinearOp T)
    (r : Real) (ξ : Nat → Real × Real) (n : Nat) :
    T (fun k => cSmul r (ξ k)) n = cSmul r (T ξ n) := by
  have h1 : (fun k => cSmul r (ξ k)) = fun k => cMul (cOfReal r) (ξ k) := by
    funext k; dsimp only [cSmul, cMul, cOfReal]; exact Prod.ext (by ring) (by ring)
  rw [h1, hT.2]
  dsimp only [cSmul, cMul, cOfReal]; exact Prod.ext (by ring) (by ring)

private theorem opLinear_sub {T : (Nat → Real × Real) → (Nat → Real × Real)} (hT : IsLinearOp T)
    (ξ η : Nat → Real × Real) (n : Nat) :
    T (fun k => cSub (ξ k) (η k)) n = cSub (T ξ n) (T η n) := by
  have h1 : (fun k => cSub (ξ k) (η k)) = fun k => cAdd (ξ k) (cSmul (-1) (η k)) := by
    funext k; dsimp only [cSub, cAdd, cSmul]; exact Prod.ext (by ring) (by ring)
  rw [h1, hT.1, opLinear_rsmul hT]
  dsimp only [cSub, cAdd, cSmul]; exact Prod.ext (by ring) (by ring)

private theorem part2_podles_embed (q : Real)
    (α αs γ γs : (Nat → Real × Real) → (Nat → Real × Real))
    (hrep : IsSUq2Rep q α αs γ γs) :
    IsPodlesRep q (podlesA γ γs) (podlesB α γs) (podlesBs αs γ) := by
  rcases hrep with ⟨hlin_α, hlin_αs, hlin_γ, hlin_γs, hadj_α, hadj_γ, h1, h2, h3, h4, h5⟩
  have hadj_γs : IsAdjointPair γs γ := by
    intro N ξ η hξ hη
    obtain ⟨M, hNM, hγη, hγsξ, hinner⟩ := hadj_γ N η ξ hη hξ
    refine ⟨M, hNM, hγsξ, hγη, ?_⟩
    -- Conjugate both sides of innerN M (γ η) ξ = innerN M η (γs ξ)
    have hconj_inner : ∀ (K : Nat) (x y : Nat → Real × Real),
        innerN K x y = cConj (innerN K y x) := by
      intro K x y
      induction K with
      | zero => dsimp only [innerN, cSum, cConj, cZero]; exact Prod.ext rfl (by ring)
      | succ k ih =>
        dsimp only [innerN, cSum] at ih ⊢
        rw [ih]
        dsimp only [cAdd, cConj, cMul]; exact Prod.ext (by ring) (by ring)
    rw [hconj_inner M (γs ξ) η, ← hinner, ← hconj_inner]
  have hadj_αs : IsAdjointPair αs α := by
    intro N ξ η hξ hη
    obtain ⟨M, hNM, hαη, hαsξ, hinner⟩ := hadj_α N η ξ hη hξ
    refine ⟨M, hNM, hαsξ, hαη, ?_⟩
    have hconj_inner : ∀ (K : Nat) (x y : Nat → Real × Real),
        innerN K x y = cConj (innerN K y x) := by
      intro K x y
      induction K with
      | zero => dsimp only [innerN, cSum, cConj, cZero]; exact Prod.ext rfl (by ring)
      | succ k ih =>
        dsimp only [innerN, cSum] at ih ⊢
        rw [ih]
        dsimp only [cAdd, cConj, cMul]; exact Prod.ext (by ring) (by ring)
    rw [hconj_inner M (αs ξ) η, ← hinner, ← hconj_inner]
  have hlin_A := opLinear_comp hlin_γs hlin_γ
  have hlin_B := opLinear_comp hlin_α hlin_γs
  have hlin_Bs := opLinear_comp hlin_γ hlin_αs
  have hadj_A : IsAdjointPair (podlesA γ γs) (podlesA γ γs) := isAdjointPair_comp hadj_γs hadj_γ
  have hadj_B : IsAdjointPair (podlesB α γs) (podlesBs αs γ) := isAdjointPair_comp hadj_α hadj_γs
  refine ⟨hlin_A, hlin_B, hlin_Bs, hadj_A, hadj_B, ?_, ?_, ?_⟩
  · -- B A = q^2 A B, i.e., α γ* γ* γ = q^2 γ* γ α γ*
    intro ξ n
    dsimp only [opComp, opRSmul, podlesA, podlesB]
    have hcomm_γ : γs (γ ξ) = γ (γs ξ) := funext (h3 ξ)
    have step1 : α (γs (γs (γ ξ))) n = cSmul q (γs (α (γs (γ ξ))) n) := h5 (γs (γ ξ)) n
    rw [step1, hcomm_γ]
    have step2 : α (γ (γs ξ)) = fun k => cSmul q (γ (α (γs ξ)) k) := funext (h4 (γs ξ))
    rw [step2, opLinear_rsmul hlin_γs]
    dsimp only [cSmul]; exact Prod.ext (by ring) (by ring)
  · -- B* B = A - A^2, i.e., γ α* α γ* = γ* γ - γ* γ γ* γ
    intro ξ n
    dsimp only [opComp, podlesA, podlesB, podlesBs]
    have hαsα : αs (α (γs ξ)) = fun k => cSub (γs ξ k) (γs (γ (γs ξ)) k) := by
      funext k
      have hk := h1 (γs ξ) k
      dsimp only [opAdd, opComp] at hk
      have ha := congrArg Prod.fst hk
      have hb := congrArg Prod.snd hk
      dsimp only [cAdd, cSub] at ha hb ⊢
      exact Prod.ext (by linarith) (by linarith)
    rw [hαsα, opLinear_sub hlin_γ]
    have hc1 : γ (γs ξ) n = γs (γ ξ) n := (h3 ξ n).symm
    have hc2 : γ (γs (γ (γs ξ))) n = γs (γ (γs (γ ξ))) n := by
      have hinner : γ (γs ξ) = γs (γ ξ) := funext (fun k => (h3 ξ k).symm)
      have h3' : γs (γ (γ (γs ξ))) n = γ (γs (γ (γs ξ))) n := h3 (γ (γs ξ)) n
      rw [← h3', hinner]
    rw [hc1, hc2]
  · -- B B* = q^2 A - q^4 A^2, i.e., α γ* γ α* = q^2 γ* γ - q^4 (γ* γ)^2
    intro ξ n
    dsimp only [opComp, podlesA, podlesB, podlesBs]
    have hstep1 : α (γs (γ (αs ξ))) n = cSmul q (γs (α (γ (αs ξ))) n) := h5 (γ (αs ξ)) n
    have hstep2 : α (γ (αs ξ)) = fun k => cSmul q (γ (α (αs ξ)) k) := funext (h4 (αs ξ))
    rw [hstep1, hstep2, opLinear_rsmul hlin_γs]
    have hααs : α (αs ξ) = fun k => cSub (ξ k) (cSmul (q * q) (γs (γ ξ) k)) := by
      funext k
      have hk := h2 ξ k
      dsimp only [opAdd, opComp, opRSmul] at hk
      have ha := congrArg Prod.fst hk
      have hb := congrArg Prod.snd hk
      dsimp only [cAdd, cSub, cSmul] at ha hb ⊢
      exact Prod.ext (by linarith) (by linarith)
    rw [hααs]
    have hγsub : γ (fun k => cSub (ξ k) (cSmul (q * q) (γs (γ ξ) k))) =
        fun k => cSub (γ ξ k) (cSmul (q * q) (γ (γs (γ ξ)) k)) := by
      funext k
      rw [opLinear_sub hlin_γ, opLinear_rsmul hlin_γ]
    rw [hγsub, opLinear_sub hlin_γs, opLinear_rsmul hlin_γs]
    dsimp only [cSmul, cSub]
    exact Prod.ext (by ring) (by ring)

private theorem part2_podles_char (q : Real) (hq0 : 0 < q) (hq1 : q < 1) (A B : Real × Real) :
    IsPodlesChar q A B ↔ A = cZero ∧ B = cZero := by
  constructor
  · rintro ⟨hA_real, hBA, hBsB, hBBs⟩
    have hA2 : A.2 = 0 := by
      have h := congrArg Prod.snd hA_real
      dsimp only [cConj] at h; linarith
    have h1 := congrArg Prod.fst hBsB
    have h2 := congrArg Prod.fst hBBs
    dsimp only [cMul, cConj, cSub, cSmul] at h1 h2
    have hq2_pos : 0 < 1 - q * q := by nlinarith
    have hA_poly : (1 - q * q) * A.1 * (1 - (1 + q * q) * A.1) = 0 := by
      rw [hA2] at h1 h2; nlinarith
    have hA1 : A.1 = 0 := by
      by_contra hne
      have hnz : (1 - q * q) * A.1 ≠ 0 := mul_ne_zero (ne_of_gt hq2_pos) hne
      have hval : (1 + q * q) * A.1 = 1 := by
        rcases mul_eq_zero.mp hA_poly with h0 | h0
        · exact absurd h0 hnz
        · linarith
      -- Then B * A = q^2 A * B gives (1 - q^2) * A.1 * B = 0, so B = 0
      have hB1 : B.1 = 0 := by
        have h := congrArg Prod.fst hBA
        dsimp only [cMul, cSmul] at h; rw [hA2] at h
        have hm : ((1 - q * q) * A.1) * B.1 = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left hnz
      have hB2 : B.2 = 0 := by
        have h := congrArg Prod.snd hBA
        dsimp only [cMul, cSmul] at h; rw [hA2] at h
        have hm : ((1 - q * q) * A.1) * B.2 = 0 := by linarith
        exact (mul_eq_zero.mp hm).resolve_left hnz
      rw [hB1, hB2, hA2] at h1
      -- h1 says 0 = A.1 - A.1^2, so A.1 = 1, contradicting (1 + q^2) * A.1 = 1
      have hA1_eq : A.1 = 1 := by
        have hm : A.1 * (1 - A.1) = 0 := by linarith
        linarith [(mul_eq_zero.mp hm).resolve_left hne]
      rw [hA1_eq] at hval
      nlinarith
    have hA : A = cZero := Prod.ext hA1 hA2
    have hBnorm : cNormSq B = 0 := by
      dsimp only [cNormSq]; rw [hA1, hA2] at h1; linarith
    exact ⟨hA, (cNormSq_eq_zero_iff B).mp hBnorm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [cConj, cZero]; exact Prod.ext rfl (by ring)
    · dsimp only [cMul, cSmul, cZero]; exact Prod.ext (by ring) (by ring)
    · dsimp only [cMul, cConj, cSub, cZero]; exact Prod.ext (by ring) (by ring)
    · dsimp only [cMul, cConj, cSub, cSmul, cZero]; exact Prod.ext (by ring) (by ring)

private theorem part2_podles_unitary (q : Real) (u : Real × Real) (hu : cNormSq u = 1) :
    (∀ N ξ η, innerN N (diagUnitary u ξ) (diagUnitary u η) = innerN N ξ η) ∧
    (∀ ξ n, diagUnitary (cConj u) (diagUnitary u ξ) n = ξ n) ∧
    (∀ ξ n, opComp (diagUnitary (cConj u))
        (opComp (podlesA (suq2Gamma q u) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
      podlesPiA q ξ n) ∧
    (∀ ξ n, opComp (diagUnitary (cConj u))
        (opComp (podlesB (suq2Alpha q) (suq2GammaStar q u)) (diagUnitary u)) ξ n =
      podlesPiB q ξ n) ∧
    (∀ ξ n, opComp (diagUnitary (cConj u))
        (opComp (podlesBs (suq2AlphaStar q) (suq2Gamma q u)) (diagUnitary u)) ξ n =
      podlesPiBs q ξ n) := by
  have hu1 : cMul (cConj u) u = cOne := by rw [cMul_conj_self, hu]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N ξ η
    dsimp only [innerN]
    apply cSum_congr; intro n _
    dsimp only [diagUnitary]
    rw [cConj_mul, cPow_conj]
    calc
      cMul (cMul (cPow (cConj u) n) (cConj (ξ n))) (cMul (cPow u n) (η n))
          = cMul (cMul (cPow (cConj u) n) (cPow u n)) (cMul (cConj (ξ n)) (η n)) := by
            rw [cMul_assoc, ← cMul_assoc (cConj (ξ n)), cMul_comm (cConj (ξ n)) (cPow u n),
                cMul_assoc (cPow u n), ← cMul_assoc]
      _ = cMul cOne (cMul (cConj (ξ n)) (η n)) := by rw [cPow_conj_mul u hu n]
      _ = cMul (cConj (ξ n)) (η n) := cOne_mul _
  · intro ξ n
    dsimp only [diagUnitary]
    rw [← cMul_assoc, cPow_conj_mul u hu n, cOne_mul]
  · intro ξ n
    dsimp only [opComp, diagUnitary, podlesPiA, podlesA, suq2Gamma, suq2GammaStar]
    have hsmul_mul : ∀ (r : Real) (x y : Real × Real), cMul x (cSmul r y) = cSmul r (cMul x y) := by
      intro r x y; dsimp only [cMul, cSmul]; exact Prod.ext (by ring) (by ring)
    rw [hsmul_mul, hsmul_mul, hsmul_mul, hsmul_mul, hsmul_mul]
    rw [← cMul_assoc, ← cMul_assoc]
    have hcancel : cMul (cMul (cPow (cConj u) n) (cConj u)) (cMul u (cPow u n)) = cOne := by
      rw [cMul_assoc, ← cMul_assoc (cConj u) u, hu1, cOne_mul, cPow_conj_mul u hu n]
    rw [← cMul_assoc, cMul_assoc (cMul (cPow (cConj u) n) (cConj u)) u, hcancel, cOne_mul]
    dsimp only [cConj, cOne, cMul, cSmul]; exact Prod.ext (by ring) (by ring)
  · intro ξ n
    dsimp only [opComp, diagUnitary, podlesPiB, podlesB, suq2Alpha, suq2GammaStar]
    have hsmul_mul : ∀ (r : Real) (x y : Real × Real), cMul x (cSmul r y) = cSmul r (cMul x y) := by
      intro r x y; dsimp only [cMul, cSmul]; exact Prod.ext (by ring) (by ring)
    rw [hsmul_mul, hsmul_mul, hsmul_mul]
    rw [← cMul_assoc, ← cMul_assoc]
    have hcancel : cMul (cMul (cPow (cConj u) n) (cConj u)) (cPow u (n + 1)) = cOne := by
      change cMul (cPow (cConj u) (n + 1)) (cPow u (n + 1)) = cOne
      exact cPow_conj_mul u hu (n + 1)
    rw [hcancel, cOne_mul]
    dsimp only [cConj, cOne, cMul, cSmul]; exact Prod.ext (by ring) (by ring)
  · intro ξ n
    dsimp only [opComp, diagUnitary, podlesPiBs, podlesBs, suq2AlphaStar, suq2Gamma]
    cases n with
    | zero =>
      dsimp only [suq2AlphaStar, cSmul, cMul, cZero]; exact Prod.ext (by ring) (by ring)
    | succ m =>
      have hsmul_mul : ∀ (r : Real) (x y : Real × Real), cMul x (cSmul r y) = cSmul r (cMul x y) := by
        intro r x y; dsimp only [cMul, cSmul]; exact Prod.ext (by ring) (by ring)
      rw [hsmul_mul, hsmul_mul, hsmul_mul, hsmul_mul]
      rw [← cMul_assoc, ← cMul_assoc]
      have hcancel : cMul (cMul (cPow (cConj u) (m + 1)) u) (cPow u m) = cOne := by
        rw [cMul_assoc, cMul_comm u (cPow u m)]
        change cMul (cPow (cConj u) (m + 1)) (cPow u (m + 1)) = cOne
        exact cPow_conj_mul u hu (m + 1)
      rw [hcancel, cOne_mul]
      dsimp only [cOne, cMul, cSmul]; exact Prod.ext (by ring) (by ring)

private theorem podlesPiA_basis (q : Real) (k : Nat) :
    podlesPiA q (basisE k) = fun m => cMul (cOfReal (q ^ (2 * k))) (basisE k m) := by
  funext m
  dsimp only [podlesPiA, podlesA, opComp, suq2Gamma, suq2GammaStar, basisE]
  by_cases hmk : m = k
  · subst hmk; rw [if_pos rfl]
    have hp : q ^ m * q ^ m = q ^ (2 * m) := by rw [← pow_add, two_mul]
    dsimp only [cSmul, cMul, cConj, cOne, cOfReal]
    exact Prod.ext (by linarith) (by ring)
  · rw [if_neg hmk]; dsimp only [cSmul, cMul, cConj, cZero, cOfReal]; exact Prod.ext (by ring) (by ring)

private theorem podlesPiBs_basis (q : Real) (k : Nat) :
    podlesPiBs q (basisE k) =
      fun m => cMul (cOfReal (q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1))))) (basisE (k + 1) m) := by
  funext m
  cases m with
  | zero =>
    dsimp only [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar, basisE]
    rw [if_neg (Nat.succ_ne_zero k).symm]
    dsimp only [cSmul, cMul, cOne, cOfReal, cZero]; exact Prod.ext (by ring) (by ring)
  | succ m =>
    dsimp only [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar, basisE]
    by_cases hmk : m = k
    · subst hmk; rw [if_pos rfl, if_pos rfl]
      dsimp only [cSmul, cMul, cOne, cOfReal]; exact Prod.ext (by ring) (by ring)
    · rw [if_neg hmk, if_neg (by omega)]
      dsimp only [cSmul, cMul, cOne, cOfReal, cZero]; exact Prod.ext (by ring) (by ring)

private theorem part2_podles_schur (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (T : (Nat → Real × Real) → (Nat → Real × Real)) (hlin : IsLinearOp T)
    (hA : ∀ ξ n, opComp T (podlesPiA q) ξ n = opComp (podlesPiA q) T ξ n)
    (hBs : ∀ ξ n, opComp T (podlesPiBs q) ξ n = opComp (podlesPiBs q) T ξ n) :
    ∃ lam : Real × Real, ∀ k n, T (basisE k) n = cMul lam (basisE k n) := by
  have hdiag : ∀ k n, n ≠ k → T (basisE k) n = cZero := by
    intro k n hnk
    have h1 := hA (basisE k) n
    dsimp only [opComp] at h1
    rw [podlesPiA_basis, hlin.2] at h1
    dsimp only [podlesPiA, podlesA, opComp, suq2Gamma, suq2GammaStar] at h1
    have hp : q ^ n * q ^ n = q ^ (2 * n) := by rw [← pow_add, two_mul]
    have ha := congrArg Prod.fst h1
    have hb := congrArg Prod.snd h1
    dsimp only [cMul, cOfReal, cSmul, cConj, cOne] at ha hb
    have hne : q ^ (2 * k) - q ^ (2 * n) ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hnk (by have := pow_inj_of_unit hq0 hq1 heq; omega))
    simp only [one_mul, zero_mul, sub_zero, add_zero, neg_zero] at ha hb
    rw [← mul_assoc, hp] at ha hb
    have ha' : (q ^ (2 * k) - q ^ (2 * n)) * (T (basisE k) n).1 = 0 := by linarith
    have hb' : (q ^ (2 * k) - q ^ (2 * n)) * (T (basisE k) n).2 = 0 := by linarith
    exact Prod.ext ((mul_eq_zero.mp ha').resolve_left hne) ((mul_eq_zero.mp hb').resolve_left hne)
  have hconst : ∀ k, T (basisE k) k = T (basisE 0) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hBs (basisE k) (k + 1)
      dsimp only [opComp] at h1
      rw [podlesPiBs_basis, hlin.2] at h1
      dsimp only [podlesPiBs, podlesBs, opComp, suq2Gamma, suq2AlphaStar] at h1
      have hpos : 0 < q ^ (k + 1) * Real.sqrt (1 - q ^ (2 * (k + 1))) :=
        mul_pos (pow_pos hq0 (k + 1))
          (Real.sqrt_pos.mpr (by linarith [pow_lt_one₀ (le_of_lt hq0) hq1 (show 2 * (k + 1) ≠ 0 by omega)]))
      have ha := congrArg Prod.fst h1
      have hb := congrArg Prod.snd h1
      dsimp only [cMul, cOfReal, cSmul, cOne] at ha hb
      have heq : T (basisE (k + 1)) (k + 1) = T (basisE k) k :=
        Prod.ext (by nlinarith) (by nlinarith)
      rw [heq, ih]
  refine ⟨T (basisE 0) 0, fun k n => ?_⟩
  by_cases hnk : n = k
  · subst hnk; dsimp only [basisE]; rw [if_pos rfl, cMul_one, hconst n]
  · dsimp only [basisE]; rw [if_neg hnk, cMul_zero, hdiag k n hnk]

end Part2

/-! ### Section 4: Part 3 — Generator-Level Vector States, Moment Bounds & Projective Uniqueness -/

section Part3

private theorem podlesPiA_apply (q : Real) (ξ : Nat → Real × Real) (n : Nat) :
    podlesPiA q ξ n = cSmul (q ^ (2 * n)) (ξ n) := by
  dsimp only [podlesPiA, podlesA, opComp, suq2Gamma, suq2GammaStar, cSmul, cMul, cConj, cOne]
  have hp : q ^ n * q ^ n = q ^ (2 * n) := by rw [← pow_add, two_mul]
  refine Prod.ext ?_ ?_
  · dsimp only
    trans ((q ^ n * q ^ n) * (ξ n).1)
    · ring
    · rw [hp]
  · dsimp only
    trans ((q ^ n * q ^ n) * (ξ n).2)
    · ring
    · rw [hp]

private theorem podlesPiA_pow_apply (q : Real) (k : Nat) (ξ : Nat → Real × Real) (n : Nat) :
    opPow (podlesPiA q) k ξ n = cSmul ((q ^ (2 * n)) ^ k) (ξ n) := by
  induction k generalizing ξ with
  | zero =>
    dsimp only [opPow, opId, pow_zero, cSmul]; exact Prod.ext (by ring) (by ring)
  | succ k ih =>
    change opPow (podlesPiA q) k (podlesPiA q ξ) n = cSmul ((q ^ (2 * n)) ^ (k + 1)) (ξ n)
    rw [ih (podlesPiA q ξ), podlesPiA_apply, pow_succ]
    dsimp only [cSmul]; exact Prod.ext (by ring) (by ring)

private theorem part3_vecState_moments (q : Real) (hq0 : 0 < q) (hq1 : q < 1)
    (N : Nat) (v : Nat → Real × Real) (hsupp : HasSupport N v) (hnorm : normSqN N v = 1) :
    vecState N v opId = cOne ∧
    (∀ k : Nat, vecState N v (opPow (podlesPiA q) k) =
      cOfReal (rSum N (fun n => cNormSq (v n) * (q ^ (2 * n)) ^ k))) ∧
    (0 ≤ (vecState N v (podlesPiA q)).1 ∧ (vecState N v (podlesPiA q)).1 ≤ 1) ∧
    (∀ k : Nat, (vecState N v (opPow (podlesPiA q) (k + 1))).1 ≤
      (vecState N v (opPow (podlesPiA q) k)).1) ∧
    cNormSq (vecState N v (podlesPiB q)) ≤
      (vecState N v (podlesPiA q)).1 -
        (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1 := by
  have hone : vecState N v opId = cOne := by
    dsimp only [vecState, opId]; rw [innerN_self, hnorm]; rfl
  have hmom : ∀ k : Nat, vecState N v (opPow (podlesPiA q) k) =
      cOfReal (rSum N (fun n => cNormSq (v n) * (q ^ (2 * n)) ^ k)) := by
    intro k
    dsimp only [vecState, innerN]
    rw [← cSum_ofReal]
    apply cSum_congr; intro n _
    rw [podlesPiA_pow_apply]
    dsimp only [cMul, cConj, cSmul, cOfReal, cNormSq]
    exact Prod.ext (by ring) (by ring)
  have hA1 : vecState N v (podlesPiA q) =
      cOfReal (rSum N (fun n => cNormSq (v n) * q ^ (2 * n))) := by
    have h1 := hmom 1
    have heq : opPow (podlesPiA q) 1 = podlesPiA q := rfl
    rw [heq] at h1
    rw [h1]; congr 1
    exact rSum_congr (fun n _ => by rw [pow_one])
  have hA_bounds : 0 ≤ (vecState N v (podlesPiA q)).1 ∧ (vecState N v (podlesPiA q)).1 ≤ 1 := by
    rw [hA1]; dsimp only [cOfReal]
    refine ⟨rSum_nonneg (fun n _ => mul_nonneg (cNormSq_nonneg (v n)) (pow_nonneg (le_of_lt hq0) _)), ?_⟩
    rw [← hnorm]; dsimp only [normSqN]
    refine rSum_le (fun n _ => ?_)
    have hle : q ^ (2 * n) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
    nlinarith [cNormSq_nonneg (v n)]
  have hmono : ∀ k : Nat, (vecState N v (opPow (podlesPiA q) (k + 1))).1 ≤
      (vecState N v (opPow (podlesPiA q) k)).1 := by
    intro k
    rw [hmom (k + 1), hmom k]; dsimp only [cOfReal]
    refine rSum_le (fun n _ => ?_)
    rw [pow_succ]
    have hle : q ^ (2 * n) ≤ 1 := pow_le_one₀ (le_of_lt hq0) (le_of_lt hq1)
    have hnn : 0 ≤ cNormSq (v n) * (q ^ (2 * n)) ^ k :=
      mul_nonneg (cNormSq_nonneg (v n)) (pow_nonneg (pow_nonneg (le_of_lt hq0) _) _)
    nlinarith
  have hcs : cNormSq (vecState N v (podlesPiB q)) ≤
      (vecState N v (podlesPiA q)).1 -
        (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1 := by
    have h1 := innerN_cauchy_schwarz N v (podlesPiB q v)
    rw [hnorm, one_mul] at h1
    -- Show normSqN N (podlesPiB q v) = (vecState N v (podlesPiA q)).1 - (vecState N v (A^2)).1
    have hB_supp : HasSupport N (podlesPiB q v) := by
      intro n hn
      dsimp only [podlesPiB, podlesB, opComp, suq2Alpha, suq2GammaStar]
      rw [hsupp (n + 1) (by omega)]
      dsimp only [cSmul, cMul, cConj, cZero]; exact Prod.ext (by ring) (by ring)
    have hrep := part2_podles_embed q (suq2Alpha q) (suq2AlphaStar q) (suq2Gamma q cOne)
      (suq2GammaStar q cOne) (part1_suq2_pi_rep q hq0 hq1 cOne (by dsimp only [cNormSq, cOne]; ring))
    have hadj := hrep.2.2.2.2.1 N v (podlesPiB q v) hsupp hB_supp
    obtain ⟨M, hNM, _, _, hinner⟩ := hadj
    have hnormB : cOfReal (normSqN N (podlesPiB q v)) =
        innerN N v (opComp (podlesPiBs q) (podlesPiB q) v) := by
      have hinner' : innerN M (podlesPiB q v) (podlesPiB q v) =
          innerN M v (opComp (podlesPiBs q) (podlesPiB q) v) := hinner
      rw [← innerN_self, ← innerN_ext_support hNM hB_supp, hinner']
      exact innerN_ext_support hNM hsupp
    have hBsB_rel : ∀ n, opComp (podlesPiBs q) (podlesPiB q) v n =
        cSub (podlesPiA q v n) (opComp (podlesPiA q) (podlesPiA q) v n) := hrep.2.2.2.2.2.2.1 v
    have hinner_diff : innerN N v (opComp (podlesPiBs q) (podlesPiB q) v) =
        cSub (vecState N v (podlesPiA q)) (vecState N v (opComp (podlesPiA q) (podlesPiA q))) := by
      dsimp only [vecState, innerN]
      have hterm : ∀ n, n < N →
          cMul (cConj (v n)) (opComp (podlesPiBs q) (podlesPiB q) v n) =
          cSub (cMul (cConj (v n)) (podlesPiA q v n))
               (cMul (cConj (v n)) (opComp (podlesPiA q) (podlesPiA q) v n)) := by
        intro n _
        rw [hBsB_rel n]
        dsimp only [cMul, cSub]; exact Prod.ext (by ring) (by ring)
      rw [cSum_congr hterm]
      have hsub_sum : ∀ (K : Nat) (f g : Nat → Real × Real),
          cSum K (fun n => cSub (f n) (g n)) = cSub (cSum K f) (cSum K g) := by
        intro K f g
        induction K with
        | zero => dsimp only [cSum, cSub, cZero]; exact Prod.ext (by ring) (by ring)
        | succ k ih =>
          dsimp only [cSum]; rw [ih]
          dsimp only [cAdd, cSub]; exact Prod.ext (by ring) (by ring)
      exact hsub_sum N _ _
    have hnorm_eq : normSqN N (podlesPiB q v) =
        (vecState N v (podlesPiA q)).1 - (vecState N v (opComp (podlesPiA q) (podlesPiA q))).1 := by
      have hr := congrArg Prod.fst (hnormB.trans hinner_diff)
      dsimp only [cOfReal, cSub] at hr
      exact hr
    rw [← hnorm_eq]; exact h1
  exact ⟨hone, hmom, hA_bounds, hmono, hcs⟩

private theorem part3_proj_unique (N : Nat) (v w : Nat → Real × Real)
    (hv : HasSupport N v) (hw : HasSupport N w)
    (hnv : normSqN N v = 1) (hnw : normSqN N w = 1) :
    ((∀ a b, HasSupport N a → HasSupport N b →
        vecState N v (rankOneOp N a b) = vecState N w (rankOneOp N a b)) ↔
      (∃ ζ : Real × Real, cNormSq ζ = 1 ∧ ∀ n, w n = cMul ζ (v n))) := by
  have hrank : ∀ (u a b : Nat → Real × Real),
      vecState N u (rankOneOp N a b) = cMul (innerN N b u) (innerN N u a) := by
    intro u a b
    change cSum N (fun n => cMul (cConj (u n)) (cMul (innerN N b u) (a n))) =
      cMul (innerN N b u) (cSum N (fun n => cMul (cConj (u n)) (a n)))
    rw [cSum_mul_left]
    apply cSum_congr; intro n _
    rw [← cMul_assoc, cMul_comm (cConj (u n)) (innerN N b u), cMul_assoc]
  constructor
  · intro heq
    have hvv := heq v v hv hv
    rw [hrank, hrank, innerN_self, hnv] at hvv
    let ζ := innerN N v w
    have hconj_vw : innerN N w v = cConj ζ := by
      dsimp only [ζ]
      have hconj_inner : ∀ (K : Nat) (x y : Nat → Real × Real),
          innerN K y x = cConj (innerN K x y) := by
        intro K x y
        induction K with
        | zero => dsimp only [innerN, cSum, cConj, cZero]; exact Prod.ext rfl (by ring)
        | succ k ih =>
          dsimp only [innerN, cSum] at ih ⊢; rw [ih]
          dsimp only [cAdd, cConj, cMul]; exact Prod.ext (by ring) (by ring)
      exact hconj_inner N v w
    rw [hconj_vw] at hvv
    have hζ_norm : cNormSq ζ = 1 := by
      have hr := congrArg Prod.fst hvv
      dsimp only [cMul, cOfReal, cConj, cNormSq] at hr ⊢
      linarith
    -- Compute normSqN N (w - ζ • v) = 1 - 2*|ζ|² + |ζ|²*1 = 0
    have hdiff_zero : normSqN N (fun n => cSub (w n) (cMul ζ (v n))) = 0 := by
      have hexp : cOfReal (normSqN N (fun n => cSub (w n) (cMul ζ (v n)))) = cZero := by
        rw [← innerN_self]
        dsimp only [innerN]
        have hpt : ∀ n, n < N →
            cMul (cConj (cSub (w n) (cMul ζ (v n)))) (cSub (w n) (cMul ζ (v n))) =
            cAdd (cAdd (cMul (cConj (w n)) (w n))
                       (cMul (cOfReal (cNormSq ζ)) (cMul (cConj (v n)) (v n))))
                 (cAdd (cMul (cSmul (-1) ζ) (cMul (cConj (w n)) (v n)))
                       (cMul (cSmul (-1) (cConj ζ)) (cMul (cConj (v n)) (w n)))) := by
          intro n _
          dsimp only [cMul, cConj, cSub, cAdd, cOfReal, cNormSq, cSmul]
          exact Prod.ext (by ring) (by ring)
        rw [cSum_congr hpt, cSum_add, cSum_add, cSum_add,
            ← cSum_mul_left, ← cSum_mul_left, ← cSum_mul_left]
        change cAdd (cAdd (innerN N w w) (cMul (cOfReal (cNormSq ζ)) (innerN N v v)))
          (cAdd (cMul (cSmul (-1) ζ) (innerN N w v)) (cMul (cSmul (-1) (cConj ζ)) (innerN N v w))) = cZero
        rw [innerN_self, innerN_self, hnw, hnv, hconj_vw]
        dsimp only [ζ] at hζ_norm ⊢
        dsimp only [cAdd, cMul, cOfReal, cSmul, cConj, cZero, cNormSq] at hζ_norm ⊢
        exact Prod.ext (by nlinarith) (by ring)
      exact congrArg Prod.fst hexp
    have hlt : ∀ n, n < N → w n = cMul ζ (v n) := by
      intro n hn
      have h0 := (rSum_eq_zero_iff (fun k _ => cNormSq_nonneg _)).mp hdiff_zero n hn
      have hsub := (cNormSq_eq_zero_iff _).mp h0
      have ha := congrArg Prod.fst hsub
      have hb := congrArg Prod.snd hsub
      dsimp only [cSub, cZero] at ha hb
      exact Prod.ext (by linarith) (by linarith)
    refine ⟨ζ, hζ_norm, fun n => ?_⟩
    by_cases hn : n < N
    · exact hlt n hn
    · rw [hw n (by omega), hv n (by omega), cMul_zero]
  · rintro ⟨ζ, hζ, hwv⟩ a b _ _
    rw [hrank, hrank]
    have h1 : innerN N b w = cMul ζ (innerN N b v) := by
      dsimp only [innerN]; rw [cSum_mul_left]
      apply cSum_congr; intro n _
      rw [hwv n, ← cMul_assoc, cMul_comm (cConj (b n)) ζ, cMul_assoc]
    have h2 : innerN N w a = cMul (cConj ζ) (innerN N v a) := by
      dsimp only [innerN]; rw [cSum_mul_left]
      apply cSum_congr; intro n _
      rw [hwv n, cConj_mul, cMul_assoc]
    rw [h1, h2]
    have hζ1 : cMul ζ (cConj ζ) = cOne := by rw [cMul_comm, cMul_conj_self, hζ]; rfl
    calc
      cMul (innerN N b v) (innerN N v a)
          = cMul cOne (cMul (innerN N b v) (innerN N v a)) := (cOne_mul _).symm
      _ = cMul (cMul ζ (cConj ζ)) (cMul (innerN N b v) (innerN N v a)) := by rw [hζ1]
      _ = cMul (cMul ζ (innerN N b v)) (cMul (cConj ζ) (innerN N v a)) := by
            rw [cMul_assoc, ← cMul_assoc (cConj ζ), cMul_comm (cConj ζ) (innerN N b v),
                cMul_assoc (innerN N b v), ← cMul_assoc]

end Part3

/-! ### Section 5: Part 4 — Extremality (Pure State Theorem) for Characters & Vector States -/

section Part4

private theorem part4_char_extremal {R : Type} (rone : R) (radd rmul : R → R → R)
    (rsmul : Real × Real → R → R) (rstar : R → R)
    (hmul_one_left : ∀ x, rmul rone x = x)
    (hmul_one_right : ∀ x, rmul x rone = x)
    (hldist : ∀ x y z, rmul x (radd y z) = radd (rmul x y) (rmul x z))
    (hrdist : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z))
    (hsmul_mul_left : ∀ c x y, rmul (rsmul c x) y = rsmul c (rmul x y))
    (hsmul_mul_right : ∀ c x y, rmul x (rsmul c y) = rsmul c (rmul x y))
    (hstar_add : ∀ x y, rstar (radd x y) = radd (rstar x) (rstar y))
    (hstar_smul : ∀ c x, rstar (rsmul c x) = rsmul (cConj c) (rstar x))
    (hstar_one : rstar rone = rone)
    (χ φ₁ φ₂ : R → Real × Real) (lam : Real)
    (hχ : IsStarAlgChar radd rmul rsmul rstar rone χ)
    (hφ₁ : IsStarAlgState radd rmul rsmul rstar rone φ₁)
    (hφ₂ : IsStarAlgState radd rmul rsmul rstar rone φ₂)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ x, χ x = cAdd (cSmul lam (φ₁ x)) (cSmul (1 - lam) (φ₂ x))) :
    (∀ x, φ₁ x = χ x) ∧ (∀ x, φ₂ x = χ x) := by
  -- Helper: for any state φ, φ(y* y) = 0 → φ(y) = 0 (by Cauchy–Schwarz on (1 + t • y)* (1 + t • y))
  have hcs_null : ∀ (φ : R → Real × Real), IsStarAlgState radd rmul rsmul rstar rone φ →
      ∀ y, φ (rmul (rstar y) y) = cZero → φ y = cZero := by
    intro φ ⟨hadd, hsmul, hone, hpos⟩ y hy0
    -- First show φ(y*) = conj(φ(y)) via positivity of (1 + t • y)* (1 + t • y) for real and imaginary t!
    have hexp : ∀ t : Real × Real,
        φ (rmul (rstar (radd rone (rsmul t y))) (radd rone (rsmul t y))) =
          cAdd (cAdd cOne (cMul t (φ y))) (cMul (cConj t) (φ (rstar y))) := by
      intro t
      rw [hstar_add, hstar_one, hstar_smul, hrdist, hldist, hldist,
          hmul_one_left, hmul_one_left, hmul_one_right,
          hsmul_mul_left, hsmul_mul_right]
      rw [hadd, hadd, hadd, hone, hsmul, hsmul, hsmul, hsmul, hy0, cMul_zero, cMul_zero, cAdd_zero]
    -- Imaginary part of hexp t is 0 for all t:
    have him0 : ∀ t : Real × Real,
        (cAdd (cAdd cOne (cMul t (φ y))) (cMul (cConj t) (φ (rstar y)))).2 = 0 := by
      intro t; rw [← hexp t]; exact (hpos _).2
    have hre0 : ∀ t : Real × Real,
        0 ≤ (cAdd (cAdd cOne (cMul t (φ y))) (cMul (cConj t) (φ (rstar y)))).1 := by
      intro t; rw [← hexp t]; exact (hpos _).1
    have ht1 := him0 (1, 0)
    have hti := him0 (0, 1)
    dsimp only [cAdd, cMul, cConj, cOne] at ht1 hti
    -- ht1: (φ y).2 + (φ (rstar y)).2 = 0; hti: (φ y).1 - (φ (rstar y)).1 = 0
    -- So φ (rstar y) = cConj (φ y)!
    have hstar_eq : φ (rstar y) = cConj (φ y) := by
      dsimp only [cConj]; exact Prod.ext (by linarith) (by linarith)
    -- Now for any real s, let t = cSmul s (cConj (φ y)):
    -- (1 + t * φ y + conj(t) * conj(φ y)).1 = 1 + 2 * s * cNormSq (φ y) ≥ 0
    have hbound : ∀ s : Real, 0 ≤ 1 + 2 * s * cNormSq (φ y) := by
      intro s
      have h := hre0 (cSmul s (cConj (φ y)))
      rw [hstar_eq] at h
      dsimp only [cAdd, cMul, cConj, cSmul, cOne, cNormSq] at h ⊢
      linarith
    have hns0 : cNormSq (φ y) = 0 := by
      by_contra hne
      have hgt : 0 < cNormSq (φ y) := lt_of_le_of_ne (cNormSq_nonneg _) (Ne.symm hne)
      have hb := hbound (-1 / cNormSq (φ y))
      have hcancel : 2 * (-1 / cNormSq (φ y)) * cNormSq (φ y) = -2 := by
        field_simp [ne_of_gt hgt]
      linarith
    exact (cNormSq_eq_zero_iff (φ y)).mp hns0
  have h1_eq : ∀ x, φ₁ x = χ x := by
    intro x
    let c := χ x
    let negc : Real × Real := (-c.1, -c.2)
    let y := radd x (rsmul negc rone)
    have hχy : χ y = cZero := by
      dsimp only [y]; rw [hχ.1, hχ.2.1, hχ.2.2.1]
      dsimp only [c, negc, cAdd, cMul, cOne, cZero]; exact Prod.ext (by ring) (by ring)
    have hχyy : χ (rmul (rstar y) y) = cZero := by
      rw [hχ.2.2.2.1, hχ.2.2.2.2, hχy, cMul_zero]
    have hc := hconv (rmul (rstar y) y)
    rw [hχyy] at hc
    have hcr := congrArg Prod.fst hc
    dsimp only [cZero, cAdd, cSmul] at hcr
    have hp1 := (hφ₁.2.2.2 y).1
    have hp2 := (hφ₂.2.2.2 y).1
    have h1r : (φ₁ (rmul (rstar y) y)).1 = 0 := by nlinarith
    have h1z : φ₁ (rmul (rstar y) y) = cZero := Prod.ext h1r (hφ₁.2.2.2 y).2
    have hφ1y : φ₁ y = cZero := hcs_null φ₁ hφ₁ y h1z
    dsimp only [y] at hφ1y
    rw [hφ₁.1, hφ₁.2.1, hφ₁.2.2.1] at hφ1y
    have ha := congrArg Prod.fst hφ1y
    have hb := congrArg Prod.snd hφ1y
    dsimp only [c, negc, cAdd, cMul, cOne, cZero] at ha hb
    exact Prod.ext (by linarith) (by linarith)
  have h2_eq : ∀ x, φ₂ x = χ x := by
    intro x
    have hc := hconv x
    rw [h1_eq x] at hc
    have ha := congrArg Prod.fst hc
    have hb := congrArg Prod.snd hc
    dsimp only [cAdd, cSmul] at ha hb
    exact Prod.ext (by nlinarith) (by nlinarith)
  exact ⟨h1_eq, h2_eq⟩

private theorem matMul_assoc (N : Nat) (A B C : Nat → Nat → Real × Real) (i j : Nat) :
    matMul N (matMul N A B) C i j = matMul N A (matMul N B C) i j := by
  dsimp only [matMul]
  have h1 : cSum N (fun k => cMul (cSum N (fun l => cMul (A i l) (B l k))) (C k j)) =
      cSum N (fun k => cSum N (fun l => cMul (A i l) (cMul (B l k) (C k j)))) := by
    apply cSum_congr; intro k _
    rw [cSum_mul_right]
    exact cSum_congr (fun l _ => cMul_assoc _ _ _)
  rw [h1, cSum_swap]
  apply cSum_congr; intro l _
  rw [cSum_mul_left]

private theorem matMul_add_left (N : Nat) (A B C : Nat → Nat → Real × Real) (i j : Nat) :
    matMul N A (matAdd B C) i j = matAdd (matMul N A B) (matMul N A C) i j := by
  dsimp only [matMul, matAdd]
  rw [← cSum_add]
  exact cSum_congr (fun k _ => cMul_add _ _ _)

private theorem matMul_add_right (N : Nat) (A B C : Nat → Nat → Real × Real) (i j : Nat) :
    matMul N (matAdd A B) C i j = matAdd (matMul N A C) (matMul N B C) i j := by
  dsimp only [matMul, matAdd]
  rw [← cSum_add]
  exact cSum_congr (fun k _ => cAdd_mul _ _ _)

private theorem matMul_smul_left (N : Nat) (c : Real × Real) (A B : Nat → Nat → Real × Real) (i j : Nat) :
    matMul N (matSmul c A) B i j = matSmul c (matMul N A B) i j := by
  dsimp only [matMul, matSmul]
  rw [cSum_mul_left]
  exact cSum_congr (fun k _ => cMul_assoc _ _ _)

private theorem matMul_smul_right (N : Nat) (c : Real × Real) (A B : Nat → Nat → Real × Real) (i j : Nat) :
    matMul N A (matSmul c B) i j = matSmul c (matMul N A B) i j := by
  dsimp only [matMul, matSmul]
  rw [cSum_mul_left]
  exact cSum_congr (fun k _ => by rw [← cMul_assoc, cMul_comm (A i k) c, cMul_assoc])

private theorem matMul_id_left (N : Nat) (A : Nat → Nat → Real × Real) {i j : Nat} (hi : i < N) :
    matMul N matId A i j = A i j := by
  dsimp only [matMul, matId]
  have hc : cSum N (fun k => cMul (if i = k then cOne else cZero) (A k j)) =
      cSum N (fun k => if k = i then A k j else cZero) := by
    apply cSum_congr; intro k _
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, if_pos rfl, cOne_mul]
    · rw [if_neg (Ne.symm hki), if_neg hki, cZero_mul]
  rw [hc, cSum_single hi]

private theorem matMul_id_right (N : Nat) (A : Nat → Nat → Real × Real) {i j : Nat} (hj : j < N) :
    matMul N A matId i j = A i j := by
  dsimp only [matMul, matId]
  have hc : cSum N (fun k => cMul (A i k) (if k = j then cOne else cZero)) =
      cSum N (fun k => if k = j then A i k else cZero) := by
    apply cSum_congr; intro k _
    by_cases hkj : k = j
    · subst hkj; rw [if_pos rfl, if_pos rfl, cMul_one]
    · rw [if_neg hkj, if_neg hkj, cMul_zero]
  rw [hc, cSum_single hj]

private theorem matStar_mul (N : Nat) (A B : Nat → Nat → Real × Real) (i j : Nat) :
    matStar (matMul N A B) i j = matMul N (matStar B) (matStar A) i j := by
  dsimp only [matStar, matMul]
  have hconj_sum : ∀ (K : Nat) (f : Nat → Real × Real),
      cConj (cSum K f) = cSum K (fun k => cConj (f k)) := by
    intro K f
    induction K with
    | zero => dsimp only [cSum, cConj, cZero]; exact Prod.ext rfl (by ring)
    | succ k ih =>
      dsimp only [cSum] at ih ⊢; rw [← ih]
      dsimp only [cConj, cAdd]; exact Prod.ext (by ring) (by ring)
  rw [hconj_sum]
  exact cSum_congr (fun k _ => by rw [cConj_mul, cMul_comm])

private theorem matState_cs_left {N : Nat} {φ : (Nat → Nat → Real × Real) → Real × Real}
    (hφ : IsMatState N φ) {Z : Nat → Nat → Real × Real}
    (hZ : φ (matMul N (matStar Z) Z) = cZero) (A : Nat → Nat → Real × Real) :
    φ (matMul N A Z) = cZero := by
  rcases hφ with ⟨hext, hadd, hsmul, _, hpos⟩
  -- For any t : ℂ, expand (t • A* + Z)* (t • A* + Z) = |t|² A A* + conj(t) A Z + t Z* A* + Z* Z
  have hexp : ∀ t : Real × Real,
      φ (matMul N (matStar (matAdd (matSmul t (matStar A)) Z)) (matAdd (matSmul t (matStar A)) Z)) =
      cAdd (cAdd (cMul (cOfReal (cNormSq t)) (φ (matMul N A (matStar A))))
                 (cMul (cConj t) (φ (matMul N A Z))))
           (cMul t (φ (matMul N (matStar Z) (matStar A)))) := by
    intro t
    have hmat_eq : ∀ i j, i < N → j < N →
        matMul N (matStar (matAdd (matSmul t (matStar A)) Z)) (matAdd (matSmul t (matStar A)) Z) i j =
        matAdd (matAdd (matSmul (cOfReal (cNormSq t)) (matMul N A (matStar A)))
                       (matSmul (cConj t) (matMul N A Z)))
               (matAdd (matSmul t (matMul N (matStar Z) (matStar A)))
                       (matMul N (matStar Z) Z)) i j := by
      intro i j _ _
      have hst : matStar (matAdd (matSmul t (matStar A)) Z) =
          matAdd (matSmul (cConj t) A) (matStar Z) := by
        funext r s
        dsimp only [matStar, matAdd, matSmul, cConj, cAdd, cMul]; exact Prod.ext (by ring) (by ring)
      rw [hst, matMul_add_right]
      dsimp only [matAdd]
      rw [matMul_add_left, matMul_add_left]
      dsimp only [matAdd]
      rw [matMul_smul_left, matMul_smul_left, matMul_smul_right]
      dsimp only [matSmul]
      rw [matMul_smul_right]
      dsimp only [matSmul]
      rw [← cMul_assoc, cMul_conj_self]
    rw [hext _ _ hmat_eq, hadd, hadd, hadd, hsmul, hsmul, hsmul, hZ, cAdd_zero]
  have him0 : ∀ t : Real × Real,
      (cAdd (cAdd (cMul (cOfReal (cNormSq t)) (φ (matMul N A (matStar A))))
                  (cMul (cConj t) (φ (matMul N A Z))))
            (cMul t (φ (matMul N (matStar Z) (matStar A))))).2 = 0 := by
    intro t; rw [← hexp t]; exact (hpos _).2
  have hre0 : ∀ t : Real × Real,
      0 ≤ (cAdd (cAdd (cMul (cOfReal (cNormSq t)) (φ (matMul N A (matStar A))))
                      (cMul (cConj t) (φ (matMul N A Z))))
                (cMul t (φ (matMul N (matStar Z) (matStar A))))).1 := by
    intro t; rw [← hexp t]; exact (hpos _).1
  have hAA_pos : 0 ≤ (φ (matMul N A (matStar A))).1 ∧ (φ (matMul N A (matStar A))).2 = 0 := by
    have hst : matMul N (matStar (matStar A)) (matStar A) = matMul N A (matStar A) := by
      funext i j; dsimp only [matMul, matStar]; exact cSum_congr (fun k _ => by rw [cConj_conj])
    rw [← hst]; exact hpos (matStar A)
  have ht1 := him0 (1, 0)
  have hti := him0 (0, 1)
  dsimp only [cAdd, cMul, cConj, cOfReal, cNormSq] at ht1 hti
  rw [hAA_pos.2] at ht1 hti
  have hconj_eq : φ (matMul N (matStar Z) (matStar A)) = cConj (φ (matMul N A Z)) := by
    dsimp only [cConj]; exact Prod.ext (by linarith) (by linarith)
  have hbound : ∀ s : Real,
      0 ≤ s * s * cNormSq (φ (matMul N A Z)) * (φ (matMul N A (matStar A))).1 +
          2 * s * cNormSq (φ (matMul N A Z)) := by
    intro s
    have h := hre0 (cSmul s (φ (matMul N A Z)))
    rw [hconj_eq] at h
    dsimp only [cAdd, cMul, cConj, cSmul, cOfReal, cNormSq] at h ⊢
    nlinarith
  have hns0 : cNormSq (φ (matMul N A Z)) = 0 := by
    by_contra hne
    have hgt : 0 < cNormSq (φ (matMul N A Z)) := lt_of_le_of_ne (cNormSq_nonneg _) (Ne.symm hne)
    let M := (φ (matMul N A (matStar A))).1 + 1
    have hM : 0 < M := by linarith [hAA_pos.1]
    have hb := hbound (-1 / M)
    have hcalc : (-1 / M) * (-1 / M) * cNormSq (φ (matMul N A Z)) * (φ (matMul N A (matStar A))).1 +
        2 * (-1 / M) * cNormSq (φ (matMul N A Z)) =
        cNormSq (φ (matMul N A Z)) * ((φ (matMul N A (matStar A))).1 - 2 * M) / (M * M) := by
      field_simp [ne_of_gt hM]; ring
    rw [hcalc] at hb
    have hneg : cNormSq (φ (matMul N A Z)) * ((φ (matMul N A (matStar A))).1 - 2 * M) < 0 := by
      have : (φ (matMul N A (matStar A))).1 - 2 * M < 0 := by dsimp only [M]; linarith [hAA_pos.1]
      nlinarith
    have hdiv_neg : cNormSq (φ (matMul N A Z)) * ((φ (matMul N A (matStar A))).1 - 2 * M) / (M * M) < 0 :=
      div_neg_of_neg_of_pos hneg (mul_pos hM hM)
    linarith
  exact (cNormSq_eq_zero_iff _).mp hns0

private theorem matState_cs_right {N : Nat} {φ : (Nat → Nat → Real × Real) → Real × Real}
    (hφ : IsMatState N φ) {Z : Nat → Nat → Real × Real}
    (hZ : φ (matMul N (matStar Z) Z) = cZero) (A : Nat → Nat → Real × Real) :
    φ (matMul N (matStar Z) A) = cZero := by
  have h1 := matState_cs_left hφ hZ (matStar A)
  -- Show φ(B*) = conj(φ(B))? Wait: even simpler, repeat the exact 4-line symmetry from hexp!
  rcases hφ with ⟨hext, hadd, hsmul, _, hpos⟩
  have hconj_phi : ∀ B, φ (matStar B) = cConj (φ B) := by
    intro B
    have hpos1 : ∀ t : Real × Real,
        (φ (matMul N (matStar (matAdd matId (matSmul t B))) (matAdd matId (matSmul t B)))).2 = 0 :=
      fun t => (hpos _).2
    have hexp_b : ∀ t : Real × Real,
        φ (matMul N (matStar (matAdd matId (matSmul t B))) (matAdd matId (matSmul t B))) =
        cAdd (cAdd (φ matId) (cMul t (φ B)))
             (cAdd (cMul (cConj t) (φ (matStar B))) (cMul (cOfReal (cNormSq t)) (φ (matMul N (matStar B) B)))) := by
      intro t
      have hmeq : ∀ i j, i < N → j < N →
          matMul N (matStar (matAdd matId (matSmul t B))) (matAdd matId (matSmul t B)) i j =
          matAdd (matAdd matId (matSmul t B))
                 (matAdd (matSmul (cConj t) (matStar B)) (matSmul (cOfReal (cNormSq t)) (matMul N (matStar B) B))) i j := by
        intro i j hi hj
        have hst : matStar (matAdd matId (matSmul t B)) = matAdd matId (matSmul (cConj t) (matStar B)) := by
          funext r s
          dsimp only [matStar, matAdd, matSmul, matId]
          by_cases hrs : r = s
          · subst hrs; rw [if_pos rfl]
            dsimp only [cConj, cAdd, cMul, cOne]; exact Prod.ext (by ring) (by ring)
          · rw [if_neg hrs, if_neg (Ne.symm hrs)]
            dsimp only [cConj, cAdd, cMul, cZero]; exact Prod.ext (by ring) (by ring)
        rw [hst, matMul_add_right]
        dsimp only [matAdd]
        rw [matMul_add_left, matMul_add_left]
        dsimp only [matAdd]
        rw [matMul_id_left N matId hi, matMul_id_left N _ hi,
            matMul_smul_left, matMul_smul_right]
        dsimp only [matSmul]
        rw [matMul_id_right N _ hj, matMul_smul_left]
        dsimp only [matSmul]
        rw [← cMul_assoc, cMul_comm t (cConj t), cMul_conj_self]
      rw [hext _ _ hmeq, hadd, hadd, hadd, hsmul, hsmul, hsmul]
    have h1i := hpos1 (1, 0)
    have hii := hpos1 (0, 1)
    rw [hexp_b (1, 0)] at h1i
    rw [hexp_b (0, 1)] at hii
    have hId_im : (φ matId).2 = 0 := by
      have h := hpos matId
      have heq : φ (matMul N (matStar matId) matId) = φ matId := by
        apply hext; intro i j hi hj
        have hms : matStar matId = matId := by
          funext r s; dsimp only [matStar, matId]
          by_cases hrs : r = s
          · subst hrs; rw [if_pos rfl]; dsimp only [cConj, cOne]; exact Prod.ext rfl (by ring)
          · rw [if_neg hrs, if_neg (Ne.symm hrs)]; dsimp only [cConj, cZero]; exact Prod.ext rfl (by ring)
        rw [hms, matMul_id_left N matId hi]
      rw [← heq]; exact h.2
    have hBB_im : (φ (matMul N (matStar B) B)).2 = 0 := (hpos B).2
    dsimp only [cAdd, cMul, cConj, cOfReal, cNormSq] at h1i hii ⊢
    rw [hId_im, hBB_im] at h1i hii
    exact Prod.ext (by linarith) (by linarith)
  have hst_eq : φ (matMul N (matStar Z) A) = φ (matStar (matMul N (matStar A) Z)) := by
    apply hext; intro i j _ _
    rw [matStar_mul]; dsimp only [matMul, matStar]
    exact cSum_congr (fun k _ => by rw [cConj_conj])
  rw [hst_eq, hconj_phi, h1]
  dsimp only [cConj, cZero]; exact Prod.ext rfl (by ring)

private theorem part4_matVecState_extremal (N : Nat) (v : Nat → Real × Real)
    (hnorm : normSqN N v = 1) :
    IsMatState N (matVecState N v) ∧
    (∀ (φ₁ φ₂ : (Nat → Nat → Real × Real) → Real × Real) (lam : Real),
      IsMatState N φ₁ → IsMatState N φ₂ → 0 < lam → lam < 1 →
      (∀ X, matVecState N v X = cAdd (cSmul lam (φ₁ X)) (cSmul (1 - lam) (φ₂ X))) →
      (∀ X, φ₁ X = matVecState N v X) ∧ (∀ X, φ₂ X = matVecState N v X)) := by
  have hmatState : IsMatState N (matVecState N v) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y hXY
      dsimp only [matVecState]
      apply cSum_congr; intro i hi
      apply cSum_congr; intro j hj
      rw [hXY i j hi hj]
    · intro X Y
      dsimp only [matVecState, matAdd]
      rw [← cSum_add]
      apply cSum_congr; intro i _
      rw [← cSum_add]
      apply cSum_congr; intro j _
      rw [cAdd_mul, cMul_add]
    · intro c X
      dsimp only [matVecState, matSmul]
      rw [cSum_mul_left]
      apply cSum_congr; intro i _
      rw [cSum_mul_left]
      apply cSum_congr; intro j _
      dsimp only [cMul]; exact Prod.ext (by ring) (by ring)
    · dsimp only [matVecState, matId]
      have h1 : cSum N (fun i => cSum N (fun j => cMul (cConj (v i)) (cMul (if i = j then cOne else cZero) (v j)))) =
          cSum N (fun i => cMul (cConj (v i)) (v i)) := by
        apply cSum_congr; intro i hi
        have h2 : cSum N (fun j => cMul (cConj (v i)) (cMul (if i = j then cOne else cZero) (v j))) =
            cSum N (fun j => if j = i then cMul (cConj (v i)) (v j) else cZero) := by
          apply cSum_congr; intro j _
          by_cases hji : j = i
          · subst hji; rw [if_pos rfl, if_pos rfl, cOne_mul]
          · rw [if_neg (Ne.symm hji), if_neg hji, cZero_mul, cMul_zero]
        rw [h2, cSum_single hi]
      rw [h1]
      change innerN N v v = cOne
      rw [innerN_self, hnorm]; rfl
    · intro X
      -- matVecState N v (X* X) = ∑_k |∑_j X_{k,j} v_j|² = cOfReal (normSqN N (X v))
      let w : Nat → Real × Real := fun k => cSum N (fun j => cMul (X k j) (v j))
      have heq : matVecState N v (matMul N (matStar X) X) = cOfReal (normSqN N w) := by
        rw [← innerN_self]
        dsimp only [matVecState, matMul, matStar, innerN, w]
        have h1 : cSum N (fun i => cSum N (fun j => cMul (cConj (v i))
            (cMul (cSum N (fun k => cMul (cConj (X k i)) (X k j))) (v j)))) =
            cSum N (fun i => cSum N (fun k => cSum N (fun j =>
              cMul (cConj (cMul (X k i) (v i))) (cMul (X k j) (v j))))) := by
          apply cSum_congr; intro i _
          have h2 : cSum N (fun j => cMul (cConj (v i))
              (cMul (cSum N (fun k => cMul (cConj (X k i)) (X k j))) (v j))) =
              cSum N (fun j => cSum N (fun k =>
                cMul (cConj (cMul (X k i) (v i))) (cMul (X k j) (v j)))) := by
            apply cSum_congr; intro j _
            rw [cSum_mul_right, cSum_mul_left]
            apply cSum_congr; intro k _
            rw [cConj_mul]; dsimp only [cMul, cConj]; exact Prod.ext (by ring) (by ring)
          rw [h2, cSum_swap]
        rw [h1, cSum_swap]
        apply cSum_congr; intro k _
        have hconj_sum : ∀ (K : Nat) (f : Nat → Real × Real),
            cConj (cSum K f) = cSum K (fun i => cConj (f i)) := by
          intro K f
          induction K with
          | zero => dsimp only [cSum, cConj, cZero]; exact Prod.ext rfl (by ring)
          | succ m ih =>
            dsimp only [cSum] at ih ⊢; rw [← ih]
            dsimp only [cConj, cAdd]; exact Prod.ext (by ring) (by ring)
        rw [hconj_sum, cSum_mul_right]
        apply cSum_congr; intro i _
        rw [cSum_mul_left]
      rw [heq]; dsimp only [cOfReal]
      exact ⟨rSum_nonneg (fun k _ => cNormSq_nonneg (w k)), rfl⟩
  refine ⟨hmatState, ?_⟩
  intro φ₁ φ₂ lam hφ₁ hφ₂ hlam0 hlam1 hconv
  -- Rank-1 orthogonal projection P = |v⟩⟨v| and complement Q = I - P
  let P : Nat → Nat → Real × Real := fun i j => cMul (v i) (cConj (v j))
  let Q : Nat → Nat → Real × Real := matAdd matId (matSmul (-1, 0) P)
  have hP_star : matStar P = P := by
    funext i j; dsimp only [matStar, P]; rw [cConj_mul, cConj_conj, cMul_comm]
  have hP_idem : ∀ i j, matMul N P P i j = P i j := by
    intro i j
    dsimp only [matMul, P]
    have h1 : cSum N (fun k => cMul (cMul (v i) (cConj (v k))) (cMul (v k) (cConj (v j)))) =
        cMul (cMul (v i) (cConj (v j))) (cSum N (fun k => cMul (cConj (v k)) (v k))) := by
      rw [cSum_mul_left]
      apply cSum_congr; intro k _
      dsimp only [cMul, cConj]; exact Prod.ext (by ring) (by ring)
    rw [h1]
    change cMul (cMul (v i) (cConj (v j))) (innerN N v v) = cMul (v i) (cConj (v j))
    rw [innerN_self, hnorm]; dsimp only [cOfReal, cMul]; exact Prod.ext (by ring) (by ring)
  have hQ_star : matStar Q = Q := by
    funext i j; dsimp only [matStar, Q, matAdd, matSmul, matId]
    have hPij : cConj (P j i) = P i j := congrFun (congrFun hP_star i) j
    have hP1 : (P j i).1 = (P i j).1 := by
      have h := congrArg Prod.fst hPij; dsimp only [cConj] at h; exact h
    have hP2 : -(P j i).2 = (P i j).2 := by
      have h := congrArg Prod.snd hPij; dsimp only [cConj] at h; exact h
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]; dsimp only [cConj, cAdd, cMul, cOne]
      exact Prod.ext (by linarith) (by linarith)
    · rw [if_neg hij, if_neg (Ne.symm hij)]; dsimp only [cConj, cAdd, cMul, cZero]
      exact Prod.ext (by linarith) (by linarith)
  have hQ_idem : ∀ i j, i < N → j < N → matMul N (matStar Q) Q i j = Q i j := by
    intro i j hi hj
    rw [hQ_star]
    dsimp only [Q]
    rw [matMul_add_right]
    dsimp only [matAdd]
    rw [matMul_add_left, matMul_add_left]
    dsimp only [matAdd]
    rw [matMul_id_left N matId hi, matMul_id_left N _ hi,
        matMul_smul_left, matMul_smul_right]
    dsimp only [matSmul]
    rw [matMul_id_right N _ hj, matMul_smul_left]
    dsimp only [matSmul]
    rw [hP_idem]
    dsimp only [cAdd, cMul]
    exact Prod.ext (by ring) (by ring)
  have hωP : matVecState N v P = cOne := by
    dsimp only [matVecState, P]
    have h1 : cSum N (fun i => cSum N (fun j => cMul (cConj (v i)) (cMul (cMul (v i) (cConj (v j))) (v j)))) =
        cMul (innerN N v v) (innerN N v v) := by
      dsimp only [innerN]
      rw [cSum_mul_right]
      apply cSum_congr; intro i _
      rw [cSum_mul_left]
      apply cSum_congr; intro j _
      dsimp only [cMul, cConj]; exact Prod.ext (by ring) (by ring)
    rw [h1, innerN_self, hnorm]; dsimp only [cOfReal, cMul, cOne]; exact Prod.ext (by ring) (by ring)
  have hωQ : matVecState N v Q = cZero := by
    dsimp only [Q]; rw [hmatState.2.1, hmatState.2.2.1, hmatState.2.2.2.1, hωP]
    dsimp only [cAdd, cMul, cOne, cZero]; exact Prod.ext (by ring) (by ring)
  have hφ1Q : φ₁ (matMul N (matStar Q) Q) = cZero := by
    have hQeq1 : φ₁ (matMul N (matStar Q) Q) = φ₁ Q := hφ₁.1 _ _ hQ_idem
    have hQeq2 : φ₂ (matMul N (matStar Q) Q) = φ₂ Q := hφ₂.1 _ _ hQ_idem
    have hc := hconv Q
    rw [hωQ] at hc
    have hcr := congrArg Prod.fst hc
    dsimp only [cZero, cAdd, cSmul] at hcr
    have hp1 : 0 ≤ (φ₁ Q).1 := by rw [← hQeq1]; exact (hφ₁.2.2.2.2 Q).1
    have hp2 : 0 ≤ (φ₂ Q).1 := by rw [← hQeq2]; exact (hφ₂.2.2.2.2 Q).1
    have hr1 : (φ₁ Q).1 = 0 := by nlinarith
    have hi1 : (φ₁ Q).2 = 0 := by rw [← hQeq1]; exact (hφ₁.2.2.2.2 Q).2
    rw [hQeq1]; exact Prod.ext hr1 hi1
  have hφ1P : φ₁ P = cOne := by
    have hQ0 : φ₁ Q = cZero := by rw [← hφ₁.1 _ _ hQ_idem]; exact hφ1Q
    dsimp only [Q] at hQ0
    rw [hφ₁.2.1, hφ₁.2.2.1, hφ₁.2.2.2.1] at hQ0
    have ha := congrArg Prod.fst hQ0
    have hb := congrArg Prod.snd hQ0
    dsimp only [cAdd, cMul, cOne, cZero] at ha hb ⊢
    exact Prod.ext (by linarith) (by linarith)
  have h1_eq : ∀ X, φ₁ X = matVecState N v X := by
    intro X
    -- X = P X P + Q X P + X Q on i, j < N
    have hdecomp : ∀ i j, i < N → j < N →
        X i j = matAdd (matAdd (matSmul (matVecState N v X) P)
                               (matMul N (matStar Q) (matMul N X P)))
                       (matMul N X Q) i j := by
      intro i j hi hj
      -- First: P X P = matSmul (matVecState N v X) P
      have hPXP : matMul N (matMul N P X) P i j = matSmul (matVecState N v X) P i j := by
        dsimp only [matMul, matSmul, matVecState, P]
        rw [cSum_mul_right]
        have h1 : cSum N (fun k => cMul (cSum N (fun l => cMul (cMul (v i) (cConj (v l))) (X l k)))
            (cMul (v k) (cConj (v j)))) =
            cSum N (fun k => cSum N (fun l =>
              cMul (cMul (cConj (v l)) (cMul (X l k) (v k))) (cMul (v i) (cConj (v j))))) := by
          apply cSum_congr; intro k _
          rw [cSum_mul_right]
          apply cSum_congr; intro l _
          dsimp only [cMul, cConj]; exact Prod.ext (by ring) (by ring)
        rw [h1, cSum_swap]
        apply cSum_congr; intro l _
        rw [cSum_mul_right]
      have hPQ : ∀ r s, matAdd P Q r s = matId r s := by
        intro r s; dsimp only [Q, matAdd, matSmul, cAdd, cMul]; exact Prod.ext (by ring) (by ring)
      have hI1 : matMul N (matAdd P Q) X = fun r s => if r < N then X r s else matMul N matId X r s := by
        funext r s
        have h1 : matMul N (matAdd P Q) X r s = matMul N matId X r s := by
          dsimp only [matMul]; exact cSum_congr (fun k _ => by rw [hPQ])
        rw [h1]
        by_cases hr : r < N
        · rw [if_pos hr, matMul_id_left N X hr]
        · rw [if_neg hr]
      have hXP : matMul N (matMul N (matAdd P Q) X) P i j = matMul N X P i j := by
        change cSum N (fun k => cMul (matMul N (matAdd P Q) X i k) (P k j)) =
          cSum N (fun k => cMul (X i k) (P k j))
        apply cSum_congr; intro k _
        rw [hI1]; dsimp only; rw [if_pos hi]
      calc
        X i j = matMul N X matId i j := (matMul_id_right N X hj).symm
        _ = matMul N X (matAdd P Q) i j := by
              dsimp only [matMul]; exact cSum_congr (fun k _ => by rw [hPQ])
        _ = cAdd (matMul N X P i j) (matMul N X Q i j) := matMul_add_left N X P Q i j
        _ = cAdd (matMul N (matMul N (matAdd P Q) X) P i j) (matMul N X Q i j) := by rw [hXP]
        _ = cAdd (matMul N (matAdd (matMul N P X) (matMul N Q X)) P i j) (matMul N X Q i j) := by
              congr 1
              change cSum N (fun k => cMul (matMul N (matAdd P Q) X i k) (P k j)) =
                cSum N (fun k => cMul (matAdd (matMul N P X) (matMul N Q X) i k) (P k j))
              exact cSum_congr (fun k _ => by rw [matMul_add_right N P Q X])
        _ = cAdd (cAdd (matMul N (matMul N P X) P i j) (matMul N (matMul N Q X) P i j)) (matMul N X Q i j) := by
              rw [matMul_add_right N (matMul N P X) (matMul N Q X) P i j]; rfl
        _ = matAdd (matAdd (matSmul (matVecState N v X) P) (matMul N (matStar Q) (matMul N X P))) (matMul N X Q) i j := by
              dsimp only [matAdd]; rw [hPXP, hQ_star, matMul_assoc]
    rw [hφ₁.1 _ _ hdecomp, hφ₁.2.1, hφ₁.2.1, hφ₁.2.2.1,
        matState_cs_right hφ₁ hφ1Q (matMul N X P),
        matState_cs_left hφ₁ hφ1Q X, hφ1P, cMul_one, cAdd_zero, cAdd_zero]
  have h2_eq : ∀ X, φ₂ X = matVecState N v X := by
    intro X
    have hc := hconv X
    rw [h1_eq X] at hc
    have ha := congrArg Prod.fst hc
    have hb := congrArg Prod.snd hc
    dsimp only [cAdd, cSmul] at ha hb
    exact Prod.ext (by nlinarith) (by nlinarith)
  exact ⟨h1_eq, h2_eq⟩

end Part4

/-! ### Section 6: Part 5 — Exact Haar State Decomposition & Non-Extremality -/

section Part5

private theorem part5_haar_state (q : Real) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ k M : Nat,
      rSum M (fun n => (1 - q ^ 2) * q ^ (2 * n) *
        (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1) =
      haarMoment q k * (1 - q ^ (2 * (k + 1) * M))) ∧
    (∀ k : Nat,
      haarMoment q k =
        (1 - q ^ 2) * (vecState 1 (basisE 0) (opPow (podlesPiA q) k)).1 +
        q ^ 2 * (q ^ (2 * k) * haarMoment q k)) ∧
    (0 < 1 - q ^ 2 ∧ 1 - q ^ 2 < 1) ∧
    (vecState 1 (basisE 0) (podlesPiA q)).1 ≠ q ^ 2 * haarMoment q 1 := by
  have hbasis_mom : ∀ n k : Nat,
      (vecState (n + 1) (basisE n) (opPow (podlesPiA q) k)).1 = (q ^ (2 * n)) ^ k := by
    intro n k
    have hsupp : HasSupport (n + 1) (basisE n) := by
      intro m hm; dsimp only [basisE]; rw [if_neg (by omega)]
    have hnorm : normSqN (n + 1) (basisE n) = 1 := by
      have h1 := innerN_self (n + 1) (basisE n)
      have h2 : innerN (n + 1) (basisE n) (basisE n) = cOne := by
        dsimp only [innerN]
        have hc : cSum (n + 1) (fun m => cMul (cConj (basisE n m)) (basisE n m)) =
            cSum (n + 1) (fun m => if m = n then cOne else cZero) := by
          apply cSum_congr; intro m _
          dsimp only [basisE]
          by_cases hmn : m = n
          · subst hmn; rw [if_pos rfl]; dsimp only [cMul, cConj, cOne]; exact Prod.ext (by ring) (by ring)
          · rw [if_neg hmn]; dsimp only [cMul, cConj, cZero]; exact Prod.ext (by ring) (by ring)
        rw [hc, cSum_single (Nat.lt_succ_self n)]
      rw [h2] at h1
      exact (congrArg Prod.fst h1).symm
    have hm := (part3_vecState_moments q hq0 hq1 (n + 1) (basisE n) hsupp hnorm).2.1 k
    rw [hm]; dsimp only [cOfReal]
    have hsum : rSum (n + 1) (fun m => cNormSq (basisE n m) * (q ^ (2 * m)) ^ k) = (q ^ (2 * n)) ^ k := by
      dsimp only [rSum]
      have hz : rSum n (fun m => cNormSq (basisE n m) * (q ^ (2 * m)) ^ k) = 0 := by
        have h0 : ∀ m, m < n → cNormSq (basisE n m) * (q ^ (2 * m)) ^ k = 0 := by
          intro m hm; dsimp only [basisE]; rw [if_neg (by omega)]; dsimp only [cNormSq, cZero]; ring
        exact (rSum_eq_zero_iff (fun m hm => by rw [h0 m hm])).mpr h0
      rw [hz, zero_add]
      dsimp only [basisE]; rw [if_pos rfl]; dsimp only [cNormSq, cOne]; ring
    exact hsum
  have hdenom_ne : ∀ k : Nat, 1 - q ^ (2 * (k + 1)) ≠ 0 := by
    intro k; linarith [pow_lt_one₀ (le_of_lt hq0) hq1 (show 2 * (k + 1) ≠ 0 by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k M
    induction M with
    | zero => dsimp only [rSum]; simp only [mul_zero, pow_zero, sub_self]
    | succ m ih =>
      dsimp only [rSum]
      rw [ih, hbasis_mom m k]
      dsimp only [haarMoment]
      have hden := hdenom_ne k
      have hp1 : q ^ (2 * m) * (q ^ (2 * m)) ^ k = q ^ (2 * (k + 1) * m) := by
        rw [← pow_mul, ← pow_add]
        congr 1; ring
      have hp2 : q ^ (2 * (k + 1) * (m + 1)) = q ^ (2 * (k + 1) * m) * q ^ (2 * (k + 1)) := by
        rw [← pow_add, Nat.mul_succ]
      rw [mul_assoc (1 - q ^ 2), hp1, hp2]
      field_simp [hden]
      ring
  · intro k
    have h0 := hbasis_mom 0 k
    simp only [mul_zero, pow_zero, one_pow] at h0
    rw [h0]
    dsimp only [haarMoment]
    have hden := hdenom_ne k
    have hp : q ^ 2 * q ^ (2 * k) = q ^ (2 * (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    field_simp [hden]
    nlinarith
  · exact ⟨by nlinarith, by nlinarith⟩
  · have h0 := hbasis_mom 0 1
    have heq : opPow (podlesPiA q) 1 = podlesPiA q := rfl
    rw [heq] at h0
    simp only [mul_zero, pow_zero, pow_one] at h0
    rw [h0]
    dsimp only [haarMoment]
    have hden := hdenom_ne 1
    have hpos : 0 < 1 - q ^ 4 := by
      have : q ^ 4 < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (by omega)
      linarith
    intro heq1
    have hmul : 1 * (1 - q ^ (2 * (1 + 1))) = q ^ 2 * (1 - q ^ 2) := by
      have := congrArg (fun x => x * (1 - q ^ (2 * (1 + 1)))) heq1
      rw [mul_div_assoc', div_mul_cancel₀ _ hden] at this
      exact this
    have h4 : q ^ (2 * (1 + 1)) = q ^ 2 * q ^ 2 := by
      have : 2 * (1 + 1) = 2 + 2 := rfl
      rw [this, pow_add]
    rw [h4] at hmul
    nlinarith

end Part5

end OMA.P_mo_159949

theorem OMA.solution : type_of% @OMA.S_mo_159949.main :=
  ⟨fun q hq0 hq1 =>
    ⟨OMA.P_mo_159949.part1_suq2_char q hq0 hq1,
     OMA.P_mo_159949.part1_suq2_pi_rep q hq0 hq1,
     OMA.P_mo_159949.part1_suq2_schur q hq0 hq1,
     OMA.P_mo_159949.part1_suq2_inequiv q hq0 hq1⟩,
   fun q hq0 hq1 =>
    ⟨OMA.P_mo_159949.part2_podles_embed q,
     OMA.P_mo_159949.part2_podles_char q hq0 hq1,
     OMA.P_mo_159949.part2_podles_embed q (suq2Alpha q) (suq2AlphaStar q)
       (suq2Gamma q cOne) (suq2GammaStar q cOne)
       (OMA.P_mo_159949.part1_suq2_pi_rep q hq0 hq1 cOne (by dsimp only [cNormSq, cOne]; ring)),
     OMA.P_mo_159949.part2_podles_unitary q,
     OMA.P_mo_159949.part2_podles_schur q hq0 hq1⟩,
   OMA.P_mo_159949.part3_vecState_moments,
   OMA.P_mo_159949.part3_proj_unique,
   fun rone radd rmul rsmul rstar h1 h2 h3 h4 h5 h6 h7 h8 h9 χ φ₁ φ₂ lam =>
     OMA.P_mo_159949.part4_char_extremal rone radd rmul rsmul rstar h1 h2 h3 h4 h5 h6 h7 h8 h9 χ φ₁ φ₂ lam,
   OMA.P_mo_159949.part4_matVecState_extremal,
   OMA.P_mo_159949.part5_haar_state⟩
