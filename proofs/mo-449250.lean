import OMAStatements.S_mo_449250
import Mathlib

/-!
# Proof of MathOverflow 449250: Optimal Road-Number Laws in Number Master

1. **Integer rounding domination**: Replacing each real draw `x` by `denom n (roundLevel n x) ∈ {1, ..., 2^n}`
   preserves affordability against every integer wealth `m ∈ [1, 2^n)` and never decreases the
   value of any affordable choice, so pointwise `score two n v ≤ discreteScore two n (roundLevel n ∘ v)`
   and `0 ≤ discreteScore two n w ≤ 2^n`.
2. **Product Dirac reduction**: By `Measure.pi_eq` and `Fintype.prod_sum`, `Measure.pi` of
   `roadLaw n p` equals the discrete mixture `∑ w, (∏ i, p (w i)) • dirac (denom n ∘ w)`, giving
   `expectedScore two n (roadLaw n p) = objective two n p`. Conversely, pushing forward an
   arbitrary probability measure `P` via `roundLevel n` yields a simplex vector `q` with
   `expectedScore two n P ≤ objective two n q`.
3. **Simplex optimization and finite-grid approximation**: Compactness of the simplex and
   continuity of `objective two n` yield global optimizers `p*`. Rounding `q` to `countGrid` via
   greedy remainder increments keeps every coordinate within `1 / K`, so telescoping the
   `(2 * n)`-fold product gives error `≤ (2 * n) * 2^n * 2^n / K`.
-/

open MeasureTheory Finset Filter
open scoped Topology

namespace MO449250

private noncomputable def toRealLevel (n : ℕ) (x : ℝ) : ℝ :=
  (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n x) : ℝ)

private lemma toRealLevel_pos (n : ℕ) (x : ℝ) : 1 ≤ toRealLevel n x := by
  dsimp [toRealLevel, OMA.S_mo_449250.denom]
  norm_cast
  omega

private lemma denom_roundLevel_spec {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ n) (x : ℝ) :
    (toRealLevel n x ≤ (m : ℝ) ↔ x ≤ (m : ℝ)) ∧
      (x ≤ (m : ℝ) → x ≤ toRealLevel n x) := by
  dsimp [toRealLevel, OMA.S_mo_449250.denom, OMA.S_mo_449250.roundLevel]
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  constructor
  · constructor
    · intro hle
      have hnat : min (⌈x⌉₊ - 1) (2 ^ n - 1) + 1 ≤ m := by exact_mod_cast hle
      have hmin : min (⌈x⌉₊ - 1) (2 ^ n - 1) ≤ m - 1 := by omega
      have hlt : min (⌈x⌉₊ - 1) (2 ^ n - 1) < 2 ^ n - 1 ∨ 2 ^ n - 1 ≤ m - 1 := by omega
      have hc : ⌈x⌉₊ - 1 ≤ m - 1 := by
        rcases min_cases (⌈x⌉₊ - 1) (2 ^ n - 1) with ⟨h, _⟩ | ⟨h, _⟩
        · linarith
        · omega
      have hc' : ⌈x⌉₊ ≤ m := by omega
      exact Nat.ceil_le.mp hc'
    · intro hx
      have hc : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr hx
      have hmin : min (⌈x⌉₊ - 1) (2 ^ n - 1) + 1 ≤ m := by
        have h1 : ⌈x⌉₊ - 1 ≤ m - 1 := by omega
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (min_le_left _ _) (by omega))
      exact_mod_cast hmin
  · intro hx
    have hc : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr hx
    have h1 : ⌈x⌉₊ - 1 ≤ 2 ^ n - 1 := by omega
    rw [min_eq_left h1]
    by_cases hc0 : ⌈x⌉₊ = 0
    · have hx0 : x ≤ 0 := Nat.ceil_eq_zero.mp hc0
      rw [hc0]
      norm_num
      linarith
    · have hge : 1 ≤ ⌈x⌉₊ := Nat.pos_of_ne_zero hc0
      have heq : (⌈x⌉₊ - 1 + 1 : ℕ) = ⌈x⌉₊ := by omega
      rw [heq]
      exact Nat.le_ceil x

private lemma play_mono_round (n k m : ℕ) (hk : k ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ (n - k)) :
    ∀ (x : ℝ) (v : Fin k → ℝ × ℝ) (w : Fin k → ℕ × ℕ),
      x ≤ (m : ℝ) →
      (∀ i, (w i).1 = OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i).1)) →
      (∀ i, (w i).2 = OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i).2)) →
      OMA.S_mo_449250.play k x v ≤
        OMA.S_mo_449250.play k (m : ℝ) (fun i => (((w i).1 : ℝ), ((w i).2 : ℝ))) := by
  induction k generalizing m with
  | zero =>
    intro x v w hx _ _
    simpa [OMA.S_mo_449250.play] using hx
  | succ k ih =>
    intro x v w hx hw1 hw2
    have h2n : m < 2 ^ n := by
      calc m ≤ 2 ^ (n - (k + 1)) := hm2
        _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hnonneg : ∀ (k' m' : ℕ) (w' : Fin k' → ℕ × ℕ),
        0 ≤ OMA.S_mo_449250.play k' (m' : ℝ) (fun i => (((w' i).1 : ℝ), ((w' i).2 : ℝ))) := by
      intro k'
      induction k' with
      | zero => intro m' _; simp [OMA.S_mo_449250.play]
      | succ k' ih' =>
        intro m' w'
        dsimp [OMA.S_mo_449250.play, OMA.S_mo_449250.pick]
        split_ifs
        · simpa [Nat.cast_add, Nat.cast_max] using ih' (m' + max (w' 0).1 (w' 0).2) (fun i => w' i.succ)
        · simpa [Nat.cast_add] using ih' (m' + (w' 0).1) (fun i => w' i.succ)
        · simpa [Nat.cast_add] using ih' (m' + (w' 0).2) (fun i => w' i.succ)
        · exact le_rfl
    have hpick_nat : ∀ {a b : ℕ} {y : ℝ},
        OMA.S_mo_449250.pick (m : ℝ) (a : ℝ) (b : ℝ) = some y →
        ∃ d : ℕ, (d = a ∨ d = b) ∧ y = (d : ℝ) ∧ d ≤ m := by
      intro a b y hpk
      dsimp [OMA.S_mo_449250.pick] at hpk
      split_ifs at hpk with h1 h2 h3
      · simp only [Option.some.injEq] at hpk
        rcases le_total a b with hab | hba
        · refine ⟨b, Or.inr rfl, ?_, by exact_mod_cast h2⟩
          rw [← hpk, max_eq_right (by exact_mod_cast hab)]
        · refine ⟨a, Or.inl rfl, ?_, by exact_mod_cast h1⟩
          rw [← hpk, max_eq_left (by exact_mod_cast hba)]
      · simp only [Option.some.injEq] at hpk
        exact ⟨a, Or.inl rfl, hpk.symm, by exact_mod_cast h1⟩
      · simp only [Option.some.injEq] at hpk
        exact ⟨b, Or.inr rfl, hpk.symm, by exact_mod_cast h3⟩
    dsimp [OMA.S_mo_449250.play]
    cases hpk : OMA.S_mo_449250.pick x (v 0).1 (v 0).2 with
    | none => exact hnonneg (k + 1) m w
    | some c =>
      have hspec1 := denom_roundLevel_spec hm1 h2n (v 0).1
      have hspec2 := denom_roundLevel_spec hm1 h2n (v 0).2
      have hw01 : ((w 0).1 : ℝ) = toRealLevel n (v 0).1 := by simp [toRealLevel, hw1 0]
      have hw02 : ((w 0).2 : ℝ) = toRealLevel n (v 0).2 := by simp [toRealLevel, hw2 0]
      have hc_le : c ≤ m ∧
          ((c = (v 0).1 ∧ (v 0).1 ≤ x) ∨ (c = (v 0).2 ∧ (v 0).2 ≤ x)) := by
        dsimp [OMA.S_mo_449250.pick] at hpk
        split_ifs at hpk with ha hb hb'
        · simp only [Option.some.injEq] at hpk
          subst hpk
          rcases le_total (v 0).1 (v 0).2 with h | h
          · rw [max_eq_right h]; exact ⟨hb.trans hx, Or.inr ⟨rfl, hb⟩⟩
          · rw [max_eq_left h]; exact ⟨ha.trans hx, Or.inl ⟨rfl, ha⟩⟩
        · simp only [Option.some.injEq] at hpk
          subst hpk; exact ⟨ha.trans hx, Or.inl ⟨rfl, ha⟩⟩
        · simp only [Option.some.injEq] at hpk
          subst hpk; exact ⟨hb'.trans hx, Or.inr ⟨rfl, hb'⟩⟩
      have hpk_w : ∃ y, OMA.S_mo_449250.pick (m : ℝ) ((w 0).1 : ℝ) ((w 0).2 : ℝ) = some y ∧
          c ≤ y := by
        dsimp [OMA.S_mo_449250.pick]
        rcases hc_le.2 with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
        · have h1m : ((w 0).1 : ℝ) ≤ m := hw01 ▸ hspec1.1.mpr (h1.trans hx)
          have h1v : (v 0).1 ≤ ((w 0).1 : ℝ) := hw01 ▸ hspec1.2 (h1.trans hx)
          by_cases h2' : ((w 0).2 : ℝ) ≤ m <;> simp [h1m, h2', h1v]
        · have h2m : ((w 0).2 : ℝ) ≤ m := hw02 ▸ hspec2.1.mpr (h2.trans hx)
          have h2v : (v 0).2 ≤ ((w 0).2 : ℝ) := hw02 ▸ hspec2.2 (h2.trans hx)
          by_cases h1' : ((w 0).1 : ℝ) ≤ m <;> simp [h1', h2m, h2v]
      rcases hpk_w with ⟨y, hy, hcy⟩
      rw [hy]
      rcases hpick_nat hy with ⟨d, _, rfl, hdm⟩
      have hm'2 : m + d ≤ 2 ^ (n - k) := by
        have hpow : 2 * 2 ^ (n - (k + 1)) = 2 ^ (n - k) := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, pow_succ']
        omega
      have hstep := ih (m + d) (by omega) (by omega) hm'2 (x + c)
        (fun i => v i.succ) (fun i => w i.succ)
        (by push_cast; linarith) (fun i => hw1 i.succ) (fun i => hw2 i.succ)
      simpa [Nat.cast_add] using hstep

private lemma score_le_discreteScore_round (two : Bool) (n : ℕ) (v : Fin (2 * n) → ℝ) :
    OMA.S_mo_449250.score two n v ≤
      OMA.S_mo_449250.discreteScore two n (fun i => OMA.S_mo_449250.roundLevel n (v i)) := by
  dsimp [OMA.S_mo_449250.score, OMA.S_mo_449250.discreteScore]
  have h1 := play_mono_round n n 1 le_rfl le_rfl (by simp) 1
    (OMA.S_mo_449250.layers two n v)
    (fun i => (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.firstIndex i))),
      if two then OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.secondIndex i)))
      else OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.firstIndex i)))))
    (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ))
    (fun i => rfl)
    (fun i => by dsimp [OMA.S_mo_449250.layers]; split_ifs <;> rfl)
  have heq :
      OMA.S_mo_449250.layers two n
        (fun i => (OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v i)) : ℝ)) =
      fun i =>
        (((OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.firstIndex i))),
            if two then OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.secondIndex i)))
            else OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.firstIndex i)))).1 : ℝ),
         ((OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.firstIndex i))),
            if two then OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.secondIndex i)))
            else OMA.S_mo_449250.denom n (OMA.S_mo_449250.roundLevel n (v (OMA.S_mo_449250.firstIndex i)))).2 : ℝ)) := by
    funext i
    cases two <;> simp [OMA.S_mo_449250.layers]
  rw [heq]
  simpa using h1

private lemma play_nat_bounds (k m : ℕ) (w : Fin k → ℕ × ℕ) :
    0 ≤ OMA.S_mo_449250.play k (m : ℝ) (fun i => (((w i).1 : ℝ), ((w i).2 : ℝ))) ∧
      OMA.S_mo_449250.play k (m : ℝ) (fun i => (((w i).1 : ℝ), ((w i).2 : ℝ))) ≤
        ((m * 2 ^ k : ℕ) : ℝ) := by
  induction k generalizing m with
  | zero => simp [OMA.S_mo_449250.play]
  | succ k ih =>
    dsimp [OMA.S_mo_449250.play, OMA.S_mo_449250.pick]
    split_ifs with h1 h2 h3
    · have hle : max ((w 0).1 : ℝ) ((w 0).2 : ℝ) ≤ m := max_le h1 h2
      rcases le_total (w 0).1 (w 0).2 with hab | hba
      · rw [max_eq_right (by exact_mod_cast hab)]
        have ih' := ih (m + (w 0).2) (fun i => w i.succ)
        refine ⟨by simpa using ih'.1, ?_⟩
        have hbd : m + (w 0).2 ≤ 2 * m := by
          have : (w 0).2 ≤ m := by exact_mod_cast h2
          omega
        calc OMA.S_mo_449250.play k ((m : ℝ) + ((w 0).2 : ℝ)) _
            = OMA.S_mo_449250.play k ((m + (w 0).2 : ℕ) : ℝ) _ := by simp
          _ ≤ ((m + (w 0).2) * 2 ^ k : ℕ) := ih'.2
          _ ≤ (m * 2 ^ (k + 1) : ℕ) := by
              norm_cast
              calc (m + (w 0).2) * 2 ^ k ≤ (2 * m) * 2 ^ k := Nat.mul_le_mul_right _ hbd
                _ = m * 2 ^ (k + 1) := by ring
      · rw [max_eq_left (by exact_mod_cast hba)]
        have ih' := ih (m + (w 0).1) (fun i => w i.succ)
        refine ⟨by simpa using ih'.1, ?_⟩
        have hbd : m + (w 0).1 ≤ 2 * m := by
          have : (w 0).1 ≤ m := by exact_mod_cast h1
          omega
        calc OMA.S_mo_449250.play k ((m : ℝ) + ((w 0).1 : ℝ)) _
            = OMA.S_mo_449250.play k ((m + (w 0).1 : ℕ) : ℝ) _ := by simp
          _ ≤ ((m + (w 0).1) * 2 ^ k : ℕ) := ih'.2
          _ ≤ (m * 2 ^ (k + 1) : ℕ) := by
              norm_cast
              calc (m + (w 0).1) * 2 ^ k ≤ (2 * m) * 2 ^ k := Nat.mul_le_mul_right _ hbd
                _ = m * 2 ^ (k + 1) := by ring
    · have ih' := ih (m + (w 0).1) (fun i => w i.succ)
      refine ⟨by simpa using ih'.1, ?_⟩
      have hbd : m + (w 0).1 ≤ 2 * m := by
        have : (w 0).1 ≤ m := by exact_mod_cast h1
        omega
      calc OMA.S_mo_449250.play k ((m : ℝ) + ((w 0).1 : ℝ)) _
          = OMA.S_mo_449250.play k ((m + (w 0).1 : ℕ) : ℝ) _ := by simp
        _ ≤ ((m + (w 0).1) * 2 ^ k : ℕ) := ih'.2
        _ ≤ (m * 2 ^ (k + 1) : ℕ) := by
            norm_cast
            calc (m + (w 0).1) * 2 ^ k ≤ (2 * m) * 2 ^ k := Nat.mul_le_mul_right _ hbd
              _ = m * 2 ^ (k + 1) := by ring
    · have ih' := ih (m + (w 0).2) (fun i => w i.succ)
      refine ⟨by simpa using ih'.1, ?_⟩
      have hbd : m + (w 0).2 ≤ 2 * m := by
        have : (w 0).2 ≤ m := by exact_mod_cast h3
        omega
      calc OMA.S_mo_449250.play k ((m : ℝ) + ((w 0).2 : ℝ)) _
          = OMA.S_mo_449250.play k ((m + (w 0).2 : ℕ) : ℝ) _ := by simp
        _ ≤ ((m + (w 0).2) * 2 ^ k : ℕ) := ih'.2
        _ ≤ (m * 2 ^ (k + 1) : ℕ) := by
            norm_cast
            calc (m + (w 0).2) * 2 ^ k ≤ (2 * m) * 2 ^ k := Nat.mul_le_mul_right _ hbd
              _ = m * 2 ^ (k + 1) := by ring
    · exact ⟨le_rfl, by positivity⟩

private lemma discreteScore_bounds (two : Bool) (n : ℕ) (w : Fin (2 * n) → OMA.S_mo_449250.Level n) :
    0 ≤ OMA.S_mo_449250.discreteScore two n w ∧
      OMA.S_mo_449250.discreteScore two n w ≤ (2 : ℝ) ^ n := by
  dsimp [OMA.S_mo_449250.discreteScore, OMA.S_mo_449250.score]
  have h := play_nat_bounds n 1 (fun i =>
    (OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.firstIndex i)),
      if two then OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.secondIndex i))
      else OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.firstIndex i))))
  have heq : OMA.S_mo_449250.layers two n (fun i => (OMA.S_mo_449250.denom n (w i) : ℝ)) =
      fun i =>
        (((OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.firstIndex i)),
          if two then OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.secondIndex i))
          else OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.firstIndex i))).1 : ℝ),
         ((OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.firstIndex i)),
          if two then OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.secondIndex i))
          else OMA.S_mo_449250.denom n (w (OMA.S_mo_449250.firstIndex i))).2 : ℝ)) := by
    funext i
    cases two <;> simp [OMA.S_mo_449250.layers]
  rw [heq]
  simpa using h

private lemma roadLaw_isProbability {n : ℕ} {p : OMA.S_mo_449250.Level n → ℝ}
    (hp : OMA.S_mo_449250.simplex p) : IsProbabilityMeasure (OMA.S_mo_449250.roadLaw n p) := by
  refine ⟨?_⟩
  simp only [OMA.S_mo_449250.roadLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]

private lemma pi_roadLaw_eq_sum {n : ℕ} {p : OMA.S_mo_449250.Level n → ℝ}
    (hp : OMA.S_mo_449250.simplex p) :
    Measure.pi (fun _ : Fin (2 * n) => OMA.S_mo_449250.roadLaw n p) =
      ∑ w : Fin (2 * n) → OMA.S_mo_449250.Level n,
        ENNReal.ofReal (∏ i, p (w i)) •
          Measure.dirac (fun i => (OMA.S_mo_449250.denom n (w i) : ℝ)) := by
  have : IsProbabilityMeasure (OMA.S_mo_449250.roadLaw n p) := roadLaw_isProbability hp
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  have hterm : ∀ w : Fin (2 * n) → OMA.S_mo_449250.Level n,
      ENNReal.ofReal (∏ i, p (w i)) *
        Measure.dirac (fun i => (OMA.S_mo_449250.denom n (w i) : ℝ)) (Set.pi Set.univ s) =
      ∏ i : Fin (2 * n), ENNReal.ofReal (p (w i)) *
        Measure.dirac (OMA.S_mo_449250.denom n (w i) : ℝ) (s i) := by
    intro w
    have hdir : Measure.dirac (fun i => (OMA.S_mo_449250.denom n (w i) : ℝ)) (Set.pi Set.univ s) =
        ∏ i : Fin (2 * n), Measure.dirac (OMA.S_mo_449250.denom n (w i) : ℝ) (s i) := by
      classical
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i => hs i)]
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_univ_pi]
      by_cases hmem : ∀ i : Fin (2 * n), (OMA.S_mo_449250.denom n (w i) : ℝ) ∈ s i
      · rw [if_pos hmem]
        symm
        refine Finset.prod_eq_one fun i _ => ?_
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply]
      · rw [if_neg hmem]
        push Not at hmem
        rcases hmem with ⟨j, hj⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [Measure.dirac_apply' _ (hs j), Set.indicator_of_notMem hj]
    rw [hdir, ENNReal.ofReal_prod_of_nonneg (fun i _ => hp.1 (w i)), ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin (2 * n)) (a : OMA.S_mo_449250.Level n) =>
    ENNReal.ofReal (p a) * Measure.dirac (OMA.S_mo_449250.denom n a : ℝ) (s i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [OMA.S_mo_449250.roadLaw]

private lemma expectedScore_roadLaw {two : Bool} {n : ℕ} {p : OMA.S_mo_449250.Level n → ℝ}
    (hp : OMA.S_mo_449250.simplex p) :
    OMA.S_mo_449250.expectedScore two n (OMA.S_mo_449250.roadLaw n p) =
      OMA.S_mo_449250.objective two n p := by
  dsimp [OMA.S_mo_449250.expectedScore, OMA.S_mo_449250.objective, OMA.S_mo_449250.iidYield]
  rw [pi_roadLaw_eq_sum hp]
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hp.1 (w i)),
      smul_eq_mul, integral_dirac]
    rfl
  · intro w _
    have hint_w : Integrable (OMA.S_mo_449250.score two n)
        (Measure.dirac fun i => (OMA.S_mo_449250.denom n (w i) : ℝ)) :=
      integrable_dirac enorm_lt_top
    exact hint_w.smul_measure ENNReal.ofReal_ne_top

private lemma roundLevel_monotone (n : ℕ) : Monotone (OMA.S_mo_449250.roundLevel n) := by
  intro x y hxy
  change min (⌈x⌉₊ - 1) (2 ^ n - 1) ≤ min (⌈y⌉₊ - 1) (2 ^ n - 1)
  exact min_le_min (Nat.sub_le_sub_right (Nat.ceil_mono hxy) 1) le_rfl

private lemma roundLevel_measurable (n : ℕ) : Measurable (OMA.S_mo_449250.roundLevel n) :=
  (roundLevel_monotone n).measurable

private lemma score_measurable (two : Bool) (n : ℕ) :
    Measurable (OMA.S_mo_449250.score two n) := by
  have hplay : ∀ (k : ℕ),
      Measurable (fun p : ℝ × (Fin k → ℝ × ℝ) => OMA.S_mo_449250.play k p.1 p.2) := by
    intro k
    induction k with
    | zero => exact measurable_fst
    | succ k ih =>
      have heq : (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => OMA.S_mo_449250.play (k + 1) p.1 p.2) =
          fun p => if (p.2 0).1 ≤ p.1 then
            (if (p.2 0).2 ≤ p.1 then OMA.S_mo_449250.play k (p.1 + max (p.2 0).1 (p.2 0).2) (fun i => p.2 i.succ)
             else OMA.S_mo_449250.play k (p.1 + (p.2 0).1) (fun i => p.2 i.succ))
          else
            (if (p.2 0).2 ≤ p.1 then OMA.S_mo_449250.play k (p.1 + (p.2 0).2) (fun i => p.2 i.succ) else 0) := by
        funext p
        dsimp [OMA.S_mo_449250.play, OMA.S_mo_449250.pick]
        split_ifs <;> rfl
      rw [heq]
      have hx : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => p.1) := measurable_fst
      have ha : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => (p.2 0).1) :=
        measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)
      have hb : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => (p.2 0).2) :=
        measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd)
      have htail : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ × ℝ) => fun i : Fin k => p.2 i.succ) :=
        measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd
      refine Measurable.ite (measurableSet_le ha hx) ?_ ?_
      · refine Measurable.ite (measurableSet_le hb hx) ?_ ?_
        · exact ih.comp ((hx.add (ha.max hb)).prodMk htail)
        · exact ih.comp ((hx.add ha).prodMk htail)
      · refine Measurable.ite (measurableSet_le hb hx) ?_ measurable_const
        exact ih.comp ((hx.add hb).prodMk htail)
  have hlay : Measurable (OMA.S_mo_449250.layers two n) := by
    refine measurable_pi_lambda _ fun i => ?_
    refine (measurable_pi_apply _).prodMk ?_
    split_ifs <;> exact measurable_pi_apply _
  exact (hplay n).comp (measurable_const.prodMk hlay)

private lemma expectedScore_le_pushforward (two : Bool) (n : ℕ) (P : Measure ℝ)
    [IsProbabilityMeasure P] :
    ∃ q : OMA.S_mo_449250.Level n → ℝ,
      OMA.S_mo_449250.simplex q ∧
      OMA.S_mo_449250.expectedScore two n P ≤ OMA.S_mo_449250.objective two n q := by
  let r := OMA.S_mo_449250.roundLevel n
  have hr : Measurable r := roundLevel_measurable n
  let q : OMA.S_mo_449250.Level n → ℝ := fun a => P.real (r ⁻¹' {a})
  have hq_nn : ∀ a, 0 ≤ q a := fun _ => ENNReal.toReal_nonneg
  have hpart : ∑ a : OMA.S_mo_449250.Level n, P (r ⁻¹' {a}) = 1 := by
    have hdisj : Pairwise fun a b : OMA.S_mo_449250.Level n => Disjoint (r ⁻¹' {a}) (r ⁻¹' {b}) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      exact hab (hxa.symm.trans hxb)
    have hmeas : ∀ a : OMA.S_mo_449250.Level n, MeasurableSet (r ⁻¹' {a}) := fun a =>
      hr (measurableSet_singleton a)
    rw [← measure_biUnion_finset (fun a _ b _ hab => hdisj hab) (fun a _ => hmeas a)]
    have huniv : (⋃ a ∈ (Finset.univ : Finset (OMA.S_mo_449250.Level n)), r ⁻¹' {a}) = Set.univ := by
      ext x; simp
    rw [huniv, measure_univ]
  have hq_sum : ∑ a, q a = 1 := by
    simp only [q, Measure.real]
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top P _), hpart, ENNReal.toReal_one]
  have hq : OMA.S_mo_449250.simplex q := ⟨hq_nn, hq_sum⟩
  refine ⟨q, hq, ?_⟩
  let μ := Measure.pi (fun _ : Fin (2 * n) => P)
  let π : (Fin (2 * n) → ℝ) → (Fin (2 * n) → OMA.S_mo_449250.Level n) := fun v i => r (v i)
  have hπ : Measurable π := measurable_pi_lambda _ fun i => hr.comp (measurable_pi_apply i)
  have hmap_sing : ∀ w : Fin (2 * n) → OMA.S_mo_449250.Level n,
      (μ.map π) {w} = ENNReal.ofReal (∏ i, q (w i)) := by
    intro w
    rw [Measure.map_apply hπ (measurableSet_singleton w)]
    have hpre : π ⁻¹' {w} = Set.pi Set.univ (fun i => r ⁻¹' {w i}) := by
      ext v
      simp [π, funext_iff]
    rw [hpre, Measure.pi_pi]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hq_nn (w i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [q]
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have h_obj : ∫ v, OMA.S_mo_449250.discreteScore two n (π v) ∂μ =
      OMA.S_mo_449250.objective two n q := by
    rw [← integral_map hπ.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    rw [integral_fintype Integrable.of_finite]
    dsimp [OMA.S_mo_449250.objective, OMA.S_mo_449250.iidYield]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [Measure.real, hmap_sing w, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hq_nn (w i))]
  have hobj_nn : 0 ≤ OMA.S_mo_449250.objective two n q :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Finset.prod_nonneg fun i _ => hq_nn (w i))
      (discreteScore_bounds two n w).1
  dsimp [OMA.S_mo_449250.expectedScore]
  by_cases hint : Integrable (OMA.S_mo_449250.score two n) μ
  · have hdisc_m : Measurable (fun v => OMA.S_mo_449250.discreteScore two n (π v)) :=
      (measurable_of_finite (OMA.S_mo_449250.discreteScore two n)).comp hπ
    have hint_disc : Integrable (fun v => OMA.S_mo_449250.discreteScore two n (π v)) μ := by
      refine Integrable.of_bound hdisc_m.aestronglyMeasurable ((2 : ℝ) ^ n) ?_
      filter_upwards with v
      have hb := discreteScore_bounds two n (π v)
      rw [Real.norm_of_nonneg hb.1]
      exact hb.2
    rw [← h_obj]
    exact integral_mono hint hint_disc fun v => score_le_discreteScore_round two n v
  · rw [integral_undef hint]
    exact hobj_nn

private lemma simplex_compact (n : ℕ) :
    IsCompact {p : OMA.S_mo_449250.Level n → ℝ | OMA.S_mo_449250.simplex p} := by
  have hsub : {p : OMA.S_mo_449250.Level n → ℝ | OMA.S_mo_449250.simplex p} ⊆
      Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ = 1 := hp.2
  have hclosed : IsClosed {p : OMA.S_mo_449250.Level n → ℝ | OMA.S_mo_449250.simplex p} := by
    have h1 : IsClosed {p : OMA.S_mo_449250.Level n → ℝ | ∀ i, 0 ≤ p i} := by
      have heq : {p : OMA.S_mo_449250.Level n → ℝ | ∀ i, 0 ≤ p i} =
          ⋂ i : OMA.S_mo_449250.Level n, {p | 0 ≤ p i} := by
        ext p; simp
      rw [heq]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const
          (continuous_apply i : Continuous fun p : OMA.S_mo_449250.Level n → ℝ => p i)
    have h2 : IsClosed {p : OMA.S_mo_449250.Level n → ℝ | ∑ i, p i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma objective_continuous (two : Bool) (n : ℕ) :
    Continuous (OMA.S_mo_449250.objective two n) := by
  unfold OMA.S_mo_449250.objective OMA.S_mo_449250.iidYield
  refine continuous_finsetSum _ fun v _ => ?_
  exact (continuous_finsetProd _ fun i _ => continuous_apply (v i)).mul continuous_const

private lemma prod_sub_prod_abs_sum_le {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp1 : ∀ a, 0 ≤ p a) (hp2 : ∑ a, p a = 1)
    (hq1 : ∀ a, 0 ≤ q a) (hq2 : ∑ a, q a = 1) (m : ℕ) :
    ∑ v : Fin m → α, |∏ i, p (v i) - ∏ i, q (v i)| ≤ (m : ℝ) * ∑ a, |p a - q a| := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      { toFun := fun ⟨a, v⟩ => Fin.cons a v
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun ⟨a, v⟩ => by ext <;> simp
        right_inv := fun v => by ext i; refine Fin.cases (by simp) (fun j => by simp) i }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ a (v : Fin m → α),
        |∏ i : Fin (m + 1), p (e (a, v) i) - ∏ i : Fin (m + 1), q (e (a, v) i)| ≤
          |p a - q a| * (∏ i, p (v i)) + q a * |∏ i, p (v i) - ∏ i, q (v i)| := by
      intro a v
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hid : p a * (∏ i, p (v i)) - q a * (∏ i, q (v i)) =
          (p a - q a) * (∏ i, p (v i)) + q a * (∏ i, p (v i) - ∏ i, q (v i)) := by ring
      rw [hid]
      calc |(p a - q a) * (∏ i, p (v i)) + q a * (∏ i, p (v i) - ∏ i, q (v i))|
          ≤ |(p a - q a) * (∏ i, p (v i))| + |q a * (∏ i, p (v i) - ∏ i, q (v i))| := abs_add_le _ _
        _ = |p a - q a| * (∏ i, p (v i)) + q a * |∏ i, p (v i) - ∏ i, q (v i)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hp1 (v i)),
              abs_of_nonneg (hq1 a)]
    calc ∑ a : α, ∑ v : Fin m → α, |∏ i, p (e (a, v) i) - ∏ i, q (e (a, v) i)|
        ≤ ∑ a : α, ∑ v : Fin m → α,
            (|p a - q a| * (∏ i, p (v i)) + q a * |∏ i, p (v i) - ∏ i, q (v i)|) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun v _ => hterm a v
      _ = ∑ a : α, (|p a - q a| * (∑ v : Fin m → α, ∏ i, p (v i)) +
            q a * ∑ v : Fin m → α, |∏ i, p (v i) - ∏ i, q (v i)|) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ a : α, |p a - q a|) * (∑ v : Fin m → α, ∏ i, p (v i)) +
            (∑ a : α, q a) * ∑ v : Fin m → α, |∏ i, p (v i) - ∏ i, q (v i)| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = (∑ a : α, |p a - q a|) * 1 + 1 * ∑ v : Fin m → α, |∏ i, p (v i) - ∏ i, q (v i)| := by
          have hprod : ∑ v : Fin m → α, ∏ i, p (v i) = 1 := by
            rw [← Fintype.prod_sum (fun (_ : Fin m) a => p a)]
            simp [hp2]
          rw [hprod, hq2]
      _ ≤ (∑ a : α, |p a - q a|) * 1 + 1 * ((m : ℝ) * ∑ a : α, |p a - q a|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih zero_le_one)
      _ = ((m + 1 : ℕ) : ℝ) * ∑ a, |p a - q a| := by push_cast; ring

private lemma grid_approx_exists {n K : ℕ} (hK : 0 < K) {q : OMA.S_mo_449250.Level n → ℝ}
    (hq : OMA.S_mo_449250.simplex q) :
    ∃ d : OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K,
      ∀ a, |q a - OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val) a| ≤ 1 / (K : ℝ) := by
  classical
  let base : OMA.S_mo_449250.Level n → ℕ := fun a => ⌊(K : ℝ) * q a⌋₊
  have hbase_le : ∀ a, (base a : ℝ) ≤ (K : ℝ) * q a := fun a =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hq.1 a))
  have hlt_succ : ∀ a, (K : ℝ) * q a < (base a : ℝ) + 1 := fun a => by
    simpa [base] using Nat.lt_succ_floor ((K : ℝ) * q a)
  have hsum_le : ∑ a, base a ≤ K := by
    have h1 : (∑ a, (base a : ℝ)) ≤ (K : ℝ) := by
      calc (∑ a, (base a : ℝ)) ≤ ∑ a, (K : ℝ) * q a := Finset.sum_le_sum fun a _ => hbase_le a
        _ = (K : ℝ) * ∑ a, q a := (Finset.mul_sum _ _ _).symm
        _ = (K : ℝ) := by rw [hq.2, mul_one]
    exact_mod_cast h1
  let rem : ℕ := K - ∑ a, base a
  let S_pos : Finset (OMA.S_mo_449250.Level n) := Finset.univ.filter fun a => (base a : ℝ) < (K : ℝ) * q a
  have hrem_card : rem ≤ S_pos.card := by
    by_cases hr0 : rem = 0
    · simp [hr0]
    · have hdiff_le : ∀ a, (K : ℝ) * q a - (base a : ℝ) ≤ if a ∈ S_pos then 1 else 0 := by
        intro a
        by_cases ha : a ∈ S_pos
        · simp only [ha, if_true]
          linarith [hlt_succ a]
        · simp only [ha, if_false]
          simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
          linarith
      have hreal : (rem : ℝ) < (S_pos.card : ℝ) := by
        have hrem_eq : (rem : ℝ) = ∑ a, ((K : ℝ) * q a - (base a : ℝ)) := by
          have : ∑ a, (K : ℝ) * q a = (K : ℝ) := by rw [← Finset.mul_sum, hq.2, mul_one]
          rw [Finset.sum_sub_distrib, this]
          dsimp [rem]
          rw [Nat.cast_sub hsum_le, Nat.cast_sum]
        by_cases hS0 : S_pos = ∅
        · have hzero : ∀ a, (K : ℝ) * q a - (base a : ℝ) ≤ 0 := fun a => by
            simpa [hS0] using hdiff_le a
          have hrem0 : (rem : ℝ) ≤ 0 := by
            rw [hrem_eq]
            exact Finset.sum_nonpos fun a _ => hzero a
          have : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
          linarith
        · rcases Finset.nonempty_iff_ne_empty.mpr hS0 with ⟨a₀, ha₀⟩
          have hstrict : (K : ℝ) * q a₀ - (base a₀ : ℝ) < 1 := by linarith [hlt_succ a₀]
          have hsum_lt : ∑ a, ((K : ℝ) * q a - (base a : ℝ)) <
              ∑ a, (if a ∈ S_pos then (1 : ℝ) else 0) :=
            Finset.sum_lt_sum (fun a _ => hdiff_le a) ⟨a₀, Finset.mem_univ a₀, by simpa [ha₀] using hstrict⟩
          simpa [← hrem_eq, S_pos] using hsum_lt
      have : rem < S_pos.card := by exact_mod_cast hreal
      exact this.le
  rcases Finset.exists_subset_card_eq hrem_card with ⟨T, hTS, hTcard⟩
  let d_nat : OMA.S_mo_449250.Level n → ℕ := fun a => if a ∈ T then base a + 1 else base a
  have hd_sum : ∑ a, d_nat a = K := by
    have hsplit : ∑ a, d_nat a = (∑ a, base a) + ∑ a, (if a ∈ T then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [d_nat]; split_ifs <;> omega
    have hsum1 : ∑ a, (if a ∈ T then (1 : ℕ) else 0) = T.card := by simp
    rw [hsplit, hsum1, hTcard]
    omega
  have hd_lt : ∀ a, d_nat a < K + 1 := fun a => by
    have : d_nat a ≤ ∑ b, d_nat b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  refine ⟨⟨fun a => ⟨d_nat a, hd_lt a⟩, hd_sum⟩, fun a => ?_⟩
  dsimp [OMA.S_mo_449250.gridLaw]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnum : |(K : ℝ) * q a - (d_nat a : ℝ)| ≤ 1 := by
    by_cases ha : a ∈ T
    · have haS : a ∈ S_pos := hTS ha
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and] at haS
      simp only [d_nat, ha, if_true, Nat.cast_add, Nat.cast_one]
      rw [abs_le]
      exact ⟨by linarith, by linarith [hlt_succ a]⟩
    · simp only [d_nat, ha, if_false]
      rw [abs_le]
      exact ⟨by linarith [hbase_le a], by linarith [hlt_succ a]⟩
  calc |q a - (d_nat a : ℝ) / (K : ℝ)|
      = |(K : ℝ) * q a - (d_nat a : ℝ)| / |(K : ℝ)| := by
          rw [← abs_div]
          congr 1
          field_simp [hK_pos.ne']
    _ = |(K : ℝ) * q a - (d_nat a : ℝ)| / (K : ℝ) := by rw [abs_of_pos hK_pos]
    _ ≤ 1 / (K : ℝ) := div_le_div_of_nonneg_right hnum hK_pos.le

private lemma grid_bound (two : Bool) (n K : ℕ) (hK : 0 < K) :
    ∃ c : OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K,
      (∀ d : OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K,
        OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)) ≤
        OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (c.val i).val))) ∧
      ∀ P : Measure ℝ, IsProbabilityMeasure P →
        OMA.S_mo_449250.expectedScore two n P ≤
          OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (c.val i).val)) +
            (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by
  classical
  have : Finite (OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K) := Fintype.ofFinite _
  have hgrid_ne : (Finset.univ : Finset (OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K)).Nonempty := by
    let z0 : OMA.S_mo_449250.Level n := ⟨0, by positivity⟩
    have hsum_z0 : ∑ i : OMA.S_mo_449250.Level n,
        (if i = z0 then (⟨K, by omega⟩ : Fin (K + 1)) else ⟨0, by omega⟩).val = K := by
      have hfn : ∀ i : OMA.S_mo_449250.Level n,
          (if i = z0 then (⟨K, by omega⟩ : Fin (K + 1)) else ⟨0, by omega⟩).val =
            if i = z0 then K else 0 := by
        intro i; split_ifs <;> rfl
      simp_rw [hfn]
      simp
    refine ⟨⟨fun a => if a = z0 then ⟨K, by omega⟩ else ⟨0, by omega⟩, hsum_z0⟩, Finset.mem_univ _⟩
  obtain ⟨c, _, hc_max⟩ := Finset.univ.exists_max_image
    (fun d : OMA.S_mo_449250.countGrid (OMA.S_mo_449250.Level n) K =>
      OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)))
    hgrid_ne
  refine ⟨c, fun d => hc_max d (Finset.mem_univ d), fun P _ => ?_⟩
  obtain ⟨q, hq, hPq⟩ := expectedScore_le_pushforward two n P
  obtain ⟨d, hd_bd⟩ := grid_approx_exists hK hq
  let qd := OMA.S_mo_449250.gridLaw K (fun i => (d.val i).val)
  have hqd_nn : ∀ a, 0 ≤ qd a := fun a => by
    dsimp [qd, OMA.S_mo_449250.gridLaw]; positivity
  have hqd_sum : ∑ a, qd a = 1 := by
    dsimp [qd, OMA.S_mo_449250.gridLaw]
    rw [← Finset.sum_div]
    have hsumK : ∑ i : OMA.S_mo_449250.Level n, ((d.val i).val : ℝ) = K := by exact_mod_cast d.2
    rw [hsumK, div_self (Nat.cast_ne_zero.mpr hK.ne')]
  have hsum_l1 : ∑ a : OMA.S_mo_449250.Level n, |q a - qd a| ≤ (2 : ℝ) ^ n / (K : ℝ) := by
    calc ∑ a : OMA.S_mo_449250.Level n, |q a - qd a|
        ≤ ∑ _a : OMA.S_mo_449250.Level n, 1 / (K : ℝ) := Finset.sum_le_sum fun a _ => hd_bd a
      _ = (2 : ℝ) ^ n / (K : ℝ) := by
          simp [Fintype.card_fin, div_eq_mul_inv]
  have hsum_abs_le :
      (∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n, |∏ i, q (v i) - ∏ i, qd (v i)|) * (2 : ℝ) ^ n ≤
        (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by
    have h1 := prod_sub_prod_abs_sum_le hq.1 hq.2 hqd_nn hqd_sum (2 * n)
    have h2 : ((2 * n : ℕ) : ℝ) * ∑ a, |q a - qd a| ≤
        ((2 * n : ℕ) : ℝ) * ((2 : ℝ) ^ n / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_l1 (by positivity)
    have h3 : (∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n,
          |∏ i, q (v i) - ∏ i, qd (v i)|) * (2 : ℝ) ^ n ≤
        (((2 * n : ℕ) : ℝ) * ((2 : ℝ) ^ n / (K : ℝ))) * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    calc (∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n,
            |∏ i, q (v i) - ∏ i, qd (v i)|) * (2 : ℝ) ^ n
        ≤ (((2 * n : ℕ) : ℝ) * ((2 : ℝ) ^ n / (K : ℝ))) * (2 : ℝ) ^ n := h3
      _ = (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by push_cast; ring
  have h_obj_diff : OMA.S_mo_449250.objective two n q - OMA.S_mo_449250.objective two n qd ≤
      (2 * (n : ℝ)) * (2 : ℝ) ^ n * (2 : ℝ) ^ n / (K : ℝ) := by
    unfold OMA.S_mo_449250.objective OMA.S_mo_449250.iidYield
    rw [← Finset.sum_sub_distrib]
    have h_rewrite : ∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n,
          ((∏ i, q (v i)) * OMA.S_mo_449250.discreteScore two n v -
            (∏ i, qd (v i)) * OMA.S_mo_449250.discreteScore two n v) =
        ∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n,
          (∏ i, q (v i) - ∏ i, qd (v i)) * OMA.S_mo_449250.discreteScore two n v := by
      refine Finset.sum_congr rfl fun v _ => by ring
    have h_term : ∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n,
          (∏ i, q (v i) - ∏ i, qd (v i)) * OMA.S_mo_449250.discreteScore two n v ≤
        ∑ v : Fin (2 * n) → OMA.S_mo_449250.Level n,
          |∏ i, q (v i) - ∏ i, qd (v i)| * (2 : ℝ) ^ n := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hds := discreteScore_bounds two n v
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) hds.1).trans
        (mul_le_mul_of_nonneg_left hds.2 (abs_nonneg _))
    rw [h_rewrite]
    refine h_term.trans ?_
    rw [← Finset.sum_mul]
    exact hsum_abs_le
  have hc_ge : OMA.S_mo_449250.objective two n qd ≤
      OMA.S_mo_449250.objective two n (OMA.S_mo_449250.gridLaw K (fun i => (c.val i).val)) :=
    hc_max d (Finset.mem_univ d)
  linarith

end MO449250

theorem OMA.solution : type_of% @OMA.S_mo_449250.main := by
  classical
  intro two n
  have hsimplex_ne : ({p : OMA.S_mo_449250.Level n → ℝ | OMA.S_mo_449250.simplex p}).Nonempty := by
    let z0 : OMA.S_mo_449250.Level n := ⟨0, by positivity⟩
    refine ⟨fun a => if a = z0 then 1 else 0, fun a => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp
  obtain ⟨p_opt, hp_opt_mem, hp_opt_max⟩ :=
    (MO449250.simplex_compact n).exists_isMaxOn hsimplex_ne
      (MO449250.objective_continuous two n).continuousOn
  have hp_opt : OMA.S_mo_449250.simplex p_opt := hp_opt_mem
  have himpl : ∀ p : OMA.S_mo_449250.Level n → ℝ, OMA.S_mo_449250.simplex p →
      ((∀ q, OMA.S_mo_449250.simplex q →
          OMA.S_mo_449250.objective two n q ≤ OMA.S_mo_449250.objective two n p) ↔
        (∀ P : Measure ℝ, IsProbabilityMeasure P →
          OMA.S_mo_449250.expectedScore two n P ≤
            OMA.S_mo_449250.expectedScore two n (OMA.S_mo_449250.roadLaw n p))) := by
    intro p hp
    constructor
    · intro hmax P hP
      obtain ⟨q, hq, hPq⟩ := MO449250.expectedScore_le_pushforward two n P
      rw [MO449250.expectedScore_roadLaw hp]
      exact hPq.trans (hmax q hq)
    · intro hPmax q hq
      have h1 := hPmax (OMA.S_mo_449250.roadLaw n q) (MO449250.roadLaw_isProbability hq)
      rwa [MO449250.expectedScore_roadLaw hq, MO449250.expectedScore_roadLaw hp] at h1
  refine ⟨⟨p_opt, hp_opt, MO449250.roadLaw_isProbability hp_opt,
      MO449250.expectedScore_roadLaw hp_opt,
      (himpl p_opt hp_opt).mp fun q hq => hp_opt_max hq⟩, himpl,
    fun K hK => MO449250.grid_bound two n K hK⟩
