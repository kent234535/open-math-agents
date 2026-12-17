import OMAStatements.S_mo_150542
import Mathlib.Tactic.Ring

/-!
# Proof of `OMA.S_mo_150542.main`

We prove all seven conjuncts of `OMA.S_mo_150542.main` with zero `Classical.choice`:
- Polynomial syzygies (`icoT^2 - icoH^3 = 1728 * icoF^5`, `octH^3 - octT^2 = 108 * octF^4`,
  and the Legendre `λ`-syzygy) are established over any commutative ring via `ring`.
- Rational `j`-invariant identities and modular involution symmetries (`r ↦ -r⁻¹`, `r ↦ r⁻¹`,
  `λ ↦ 1 - λ`, `λ ↦ λ⁻¹`) are proved constructively over any field using exact weight-cancellation
  identities (`(r^12)^5 = (r^20)^3`, `(r^6)^4 = (r^8)^3`, `(λ^2)^3 = λ^6`).
-/

namespace OMA.S_mo_150542.Proof

open OMA.S_mo_150542

private lemma k_mul_ne_zero {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro hab
  have h1 : b = 0 := by
    calc
      b = 1 * b := (one_mul b).symm
      _ = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha]
      _ = a⁻¹ * (a * b) := mul_assoc a⁻¹ a b
      _ = a⁻¹ * 0 := by rw [hab]
      _ = 0 := mul_zero a⁻¹
  exact hb h1

private lemma k_pow_ne_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    ∀ n : ℕ, a ^ n ≠ 0
  | 0 => by
    rw [pow_zero]
    intro h1
    have h0 : a = 0 := by
      calc
        a = a * 1 := (mul_one a).symm
        _ = a * 0 := by rw [h1]
        _ = 0 := mul_zero a
    exact ha h0
  | n + 1 => by
    rw [pow_succ]
    exact k_mul_ne_zero (k_pow_ne_zero ha n) ha

private lemma k_inv_ne_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 : (1 : K) = 0 := by
    calc
      (1 : K) = a * a⁻¹ := (mul_inv_cancel₀ ha).symm
      _ = a * 0 := by rw [h]
      _ = 0 := mul_zero a
  have h0 : a = 0 := by
    calc
      a = a * 1 := (mul_one a).symm
      _ = a * 0 := by rw [h1]
      _ = 0 := mul_zero a
  exact ha h0

private lemma k_mul_inv_pow {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    ∀ n : ℕ, r ^ n * (r⁻¹) ^ n = 1
  | 0 => by rw [pow_zero, pow_zero, mul_one]
  | n + 1 => by
    calc
      r ^ (n + 1) * (r⁻¹) ^ (n + 1) = (r ^ n * (r⁻¹) ^ n) * (r * r⁻¹) := by ring
      _ = 1 * 1 := by rw [k_mul_inv_pow hr n, mul_inv_cancel₀ hr]
      _ = 1 := mul_one 1

private lemma k_pow_mul_inv_pow {K : Type*} [Field K] {r : K} (hr : r ≠ 0)
    (a b : ℕ) : r ^ (a + b) * (r⁻¹) ^ b = r ^ a := by
  calc
    r ^ (a + b) * (r⁻¹) ^ b = r ^ a * (r ^ b * (r⁻¹) ^ b) := by rw [pow_add, mul_assoc]
    _ = r ^ a := by rw [k_mul_inv_pow hr b, mul_one]

private lemma k_div_eq_of_mul_eq {K : Type*} [Field K] {a b c : K}
    (hb : b ≠ 0) (h : c * b = a) : a / b = c := by
  rw [div_eq_mul_inv, ← h, mul_assoc, mul_inv_cancel₀ hb, mul_one]

private lemma k_div_eq_div {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by
  apply k_div_eq_of_mul_eq hb
  calc
    c / d * b = (c * b) * d⁻¹ := by rw [div_eq_mul_inv]; ring
    _ = (a * d) * d⁻¹ := by rw [h]
    _ = a * (d * d⁻¹) := mul_assoc a d d⁻¹
    _ = a := by rw [mul_inv_cancel₀ hd, mul_one]

private lemma k_sub_div {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (h : a * b - c = d) : a - c / b = d / b := by
  symm
  apply k_div_eq_of_mul_eq hb
  calc
    (a - c / b) * b = a * b - (c * b⁻¹) * b := by rw [div_eq_mul_inv]; ring
    _ = a * b - c * (b⁻¹ * b) := by rw [mul_assoc]
    _ = a * b - c := by rw [inv_mul_cancel₀ hb, mul_one]
    _ = d := h

private lemma k_div_sub {K : Type*} [Field K] {a b c d : K}
    (hb : b ≠ 0) (h : a - c * b = d) : a / b - c = d / b := by
  symm
  apply k_div_eq_of_mul_eq hb
  calc
    (a / b - c) * b = (a * b⁻¹) * b - c * b := by rw [div_eq_mul_inv]; ring
    _ = a * (b⁻¹ * b) - c * b := by rw [mul_assoc]
    _ = a - c * b := by rw [inv_mul_cancel₀ hb, mul_one]
    _ = d := h

private lemma k_neg_inv_inv {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    (-r⁻¹)⁻¹ = -r := by
  have hneg_inv : -r⁻¹ ≠ 0 := by
    intro h
    have h1 : r⁻¹ = 0 := by
      calc
        r⁻¹ = -(-r⁻¹) := (neg_neg r⁻¹).symm
        _ = -0 := by rw [h]
        _ = 0 := neg_zero
    exact k_inv_ne_zero hr h1
  have hmul : (-r) * (-r⁻¹) = 1 := by
    calc
      (-r) * (-r⁻¹) = r * r⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hr
  calc
    (-r⁻¹)⁻¹ = 1 * (-r⁻¹)⁻¹ := (one_mul _).symm
    _ = ((-r) * (-r⁻¹)) * (-r⁻¹)⁻¹ := by rw [hmul]
    _ = (-r) * ((-r⁻¹) * (-r⁻¹)⁻¹) := mul_assoc _ _ _
    _ = -r := by rw [mul_inv_cancel₀ hneg_inv, mul_one]

private lemma ico_syzygy {R : Type*} [CommRing R] (r : R) :
    icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5 := by
  unfold icoT icoH icoF
  ring

private lemma ico_j_sub {K : Type*} [Field K] {r : K} (hf : icoF r ≠ 0) :
    1728 - icoJ r = icoT r ^ 2 / icoF r ^ 5 := by
  unfold icoJ
  apply k_sub_div (k_pow_ne_zero hf 5)
  have hsyz := ico_syzygy r
  calc
    1728 * icoF r ^ 5 - -(icoH r) ^ 3 = (icoT r ^ 2 - icoH r ^ 3) + icoH r ^ 3 := by
      rw [hsyz]; ring
    _ = icoT r ^ 2 := by ring

private lemma icoF_fricke {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    r ^ 12 * icoF (-r⁻¹) = icoF r := by
  have h1 : r ^ 12 * (r⁻¹) ^ 11 = r := by
    simpa [pow_one] using k_pow_mul_inv_pow hr 1 11
  have h6 : r ^ 12 * (r⁻¹) ^ 6 = r ^ 6 := k_pow_mul_inv_pow hr 6 6
  have h11 : r ^ 12 * (r⁻¹) ^ 1 = r ^ 11 := k_pow_mul_inv_pow hr 11 1
  unfold icoF
  calc
    r ^ 12 * (-r⁻¹ * ((-r⁻¹) ^ 10 + 11 * (-r⁻¹) ^ 5 - 1)) =
        -(r ^ 12 * (r⁻¹) ^ 11) + 11 * (r ^ 12 * (r⁻¹) ^ 6) + r ^ 12 * (r⁻¹) ^ 1 := by ring
    _ = -r + 11 * r ^ 6 + r ^ 11 := by rw [h1, h6, h11]
    _ = r * (r ^ 10 + 11 * r ^ 5 - 1) := by ring

private lemma icoH_fricke {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    r ^ 20 * icoH (-r⁻¹) = icoH r := by
  have h0 : r ^ 20 * (r⁻¹) ^ 20 = 1 := k_mul_inv_pow hr 20
  have h5 : r ^ 20 * (r⁻¹) ^ 15 = r ^ 5 := k_pow_mul_inv_pow hr 5 15
  have h10 : r ^ 20 * (r⁻¹) ^ 10 = r ^ 10 := k_pow_mul_inv_pow hr 10 10
  have h15 : r ^ 20 * (r⁻¹) ^ 5 = r ^ 15 := k_pow_mul_inv_pow hr 15 5
  unfold icoH
  calc
    r ^ 20 * ((-r⁻¹) ^ 20 - 228 * (-r⁻¹) ^ 15 + 494 * (-r⁻¹) ^ 10 + 228 * (-r⁻¹) ^ 5 + 1) =
        r ^ 20 * (r⁻¹) ^ 20 + 228 * (r ^ 20 * (r⁻¹) ^ 15) + 494 * (r ^ 20 * (r⁻¹) ^ 10) -
          228 * (r ^ 20 * (r⁻¹) ^ 5) + r ^ 20 := by ring
    _ = 1 + 228 * r ^ 5 + 494 * r ^ 10 - 228 * r ^ 15 + r ^ 20 := by rw [h0, h5, h10, h15]
    _ = r ^ 20 - 228 * r ^ 15 + 494 * r ^ 10 + 228 * r ^ 5 + 1 := by ring

private lemma ico_fricke_part {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    (-r⁻¹)⁻¹ - (-r⁻¹) = r⁻¹ - r ∧
    (icoF r ≠ 0 → icoF (-r⁻¹) ≠ 0 ∧ icoJ (-r⁻¹) = icoJ r) := by
  constructor
  · rw [k_neg_inv_inv hr]
    ring
  · intro hf
    have hF : r ^ 12 * icoF (-r⁻¹) = icoF r := icoF_fricke hr
    have hH : r ^ 20 * icoH (-r⁻¹) = icoH r := icoH_fricke hr
    have hf' : icoF (-r⁻¹) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF
      exact hf hF.symm
    refine ⟨hf', ?_⟩
    unfold icoJ
    apply k_div_eq_div (k_pow_ne_zero hf' 5) (k_pow_ne_zero hf 5)
    calc
      -(icoH (-r⁻¹)) ^ 3 * icoF r ^ 5 = -(icoH (-r⁻¹)) ^ 3 * (r ^ 12 * icoF (-r⁻¹)) ^ 5 := by
        rw [hF]
      _ = -(r ^ 20 * icoH (-r⁻¹)) ^ 3 * icoF (-r⁻¹) ^ 5 := by ring
      _ = -(icoH r) ^ 3 * icoF (-r⁻¹) ^ 5 := by rw [hH]

private lemma oct_syzygy {R : Type*} [CommRing R] (r : R) :
    octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4 := by
  unfold octH octT octF
  ring

private lemma octF_inv {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    r ^ 6 * octF r⁻¹ = -octF r := by
  have h1 : r ^ 6 * (r⁻¹) ^ 5 = r := by
    simpa [pow_one] using k_pow_mul_inv_pow hr 1 5
  have h5 : r ^ 6 * (r⁻¹) ^ 1 = r ^ 5 := k_pow_mul_inv_pow hr 5 1
  unfold octF
  calc
    r ^ 6 * (r⁻¹ * ((r⁻¹) ^ 4 - 1)) = r ^ 6 * (r⁻¹) ^ 5 - r ^ 6 * (r⁻¹) ^ 1 := by ring
    _ = r - r ^ 5 := by rw [h1, h5]
    _ = -(r * (r ^ 4 - 1)) := by ring

private lemma octH_inv {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    r ^ 8 * octH r⁻¹ = octH r := by
  have h0 : r ^ 8 * (r⁻¹) ^ 8 = 1 := k_mul_inv_pow hr 8
  have h4 : r ^ 8 * (r⁻¹) ^ 4 = r ^ 4 := k_pow_mul_inv_pow hr 4 4
  unfold octH
  calc
    r ^ 8 * ((r⁻¹) ^ 8 + 14 * (r⁻¹) ^ 4 + 1) =
        r ^ 8 * (r⁻¹) ^ 8 + 14 * (r ^ 8 * (r⁻¹) ^ 4) + r ^ 8 := by ring
    _ = 1 + 14 * r ^ 4 + r ^ 8 := by rw [h0, h4]
    _ = r ^ 8 + 14 * r ^ 4 + 1 := by ring

private lemma oct_j_part {K : Type*} [Field K] {r : K} (hf : octF r ≠ 0) :
    octJ r - 1728 = 16 * octT r ^ 2 / octF r ^ 4 ∧
    (r ≠ 0 → octF r⁻¹ ≠ 0 ∧ octJ r⁻¹ = octJ r) := by
  constructor
  · unfold octJ
    apply k_div_sub (k_pow_ne_zero hf 4)
    have hsyz := oct_syzygy r
    calc
      16 * octH r ^ 3 - 1728 * octF r ^ 4 =
          16 * octH r ^ 3 - 16 * (108 * octF r ^ 4) := by ring
      _ = 16 * octH r ^ 3 - 16 * (octH r ^ 3 - octT r ^ 2) := by rw [hsyz]
      _ = 16 * octT r ^ 2 := by ring
  · intro hr
    have hF : r ^ 6 * octF r⁻¹ = -octF r := octF_inv hr
    have hH : r ^ 8 * octH r⁻¹ = octH r := octH_inv hr
    have hf' : octF r⁻¹ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF
      have h1 : octF r = 0 := by
        calc
          octF r = -(-octF r) := (neg_neg _).symm
          _ = -0 := by rw [← hF]
          _ = 0 := neg_zero
      exact hf h1
    refine ⟨hf', ?_⟩
    unfold octJ
    apply k_div_eq_div (k_pow_ne_zero hf' 4) (k_pow_ne_zero hf 4)
    calc
      16 * octH r⁻¹ ^ 3 * octF r ^ 4 = 16 * octH r⁻¹ ^ 3 * (-octF r) ^ 4 := by ring
      _ = 16 * octH r⁻¹ ^ 3 * (r ^ 6 * octF r⁻¹) ^ 4 := by rw [hF]
      _ = 16 * (r ^ 8 * octH r⁻¹) ^ 3 * octF r⁻¹ ^ 4 := by ring
      _ = 16 * octH r ^ 3 * octF r⁻¹ ^ 4 := by rw [hH]

private lemma lam_syzygy {R : Type*} [CommRing R] (lam : R) :
    256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) =
      64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 := by
  ring

private lemma lam_j_part {K : Type*} [Field K] {lam : K} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    lamJ lam - 1728 =
      64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 / (lam ^ 2 * (lam - 1) ^ 2) ∧
    lamJ (1 - lam) = lamJ lam ∧
    lamJ lam⁻¹ = lamJ lam := by
  have hsub : lam - 1 ≠ 0 := by
    intro h
    have heq : lam = 1 := by
      calc
        lam = (lam - 1) + 1 := by ring
        _ = 0 + 1 := by rw [h]
        _ = 1 := zero_add 1
    exact h1 heq
  have hden : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
    k_mul_ne_zero (k_pow_ne_zero h0 2) (k_pow_ne_zero hsub 2)
  refine ⟨?_, ?_, ?_⟩
  · unfold lamJ
    exact k_div_sub hden (lam_syzygy lam)
  · unfold lamJ
    have hnum : ((1 - lam) ^ 2 - (1 - lam) + 1) = lam ^ 2 - lam + 1 := by ring
    have hd : (1 - lam) ^ 2 * (1 - lam - 1) ^ 2 = lam ^ 2 * (lam - 1) ^ 2 := by ring
    rw [hnum, hd]
  · unfold lamJ
    have hinv0 : lam⁻¹ ≠ 0 := k_inv_ne_zero h0
    have hinv1 : lam⁻¹ - 1 ≠ 0 := by
      intro h
      have hmul : lam * (lam⁻¹ - 1) = 0 := by rw [h, mul_zero]
      have h2 : 1 - lam = 0 := by
        calc
          1 - lam = lam * lam⁻¹ - lam := by rw [mul_inv_cancel₀ h0]
          _ = lam * (lam⁻¹ - 1) := by ring
          _ = 0 := hmul
      have heq : lam = 1 := by
        calc
          lam = 1 - (1 - lam) := by ring
          _ = 1 - 0 := by rw [h2]
          _ = 1 := by ring
      exact h1 heq
    have hden' : (lam⁻¹) ^ 2 * (lam⁻¹ - 1) ^ 2 ≠ 0 :=
      k_mul_ne_zero (k_pow_ne_zero hinv0 2) (k_pow_ne_zero hinv1 2)
    have hnum_scale : lam ^ 2 * ((lam⁻¹) ^ 2 - lam⁻¹ + 1) = lam ^ 2 - lam + 1 := by
      have ha : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := k_mul_inv_pow h0 2
      have hb : lam ^ 2 * (lam⁻¹) ^ 1 = lam := by
        simpa [pow_one] using k_pow_mul_inv_pow h0 1 1
      calc
        lam ^ 2 * ((lam⁻¹) ^ 2 - lam⁻¹ + 1) =
            lam ^ 2 * (lam⁻¹) ^ 2 - lam ^ 2 * (lam⁻¹) ^ 1 + lam ^ 2 := by ring
        _ = 1 - lam + lam ^ 2 := by rw [ha, hb]
        _ = lam ^ 2 - lam + 1 := by ring
    have hden_scale : lam ^ 6 * ((lam⁻¹) ^ 2 * (lam⁻¹ - 1) ^ 2) = lam ^ 2 * (lam - 1) ^ 2 := by
      have h2 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := k_mul_inv_pow h0 2
      have h3 : lam ^ 3 * (lam⁻¹) ^ 3 = 1 := k_mul_inv_pow h0 3
      have h4 : lam ^ 4 * (lam⁻¹) ^ 4 = 1 := k_mul_inv_pow h0 4
      calc
        lam ^ 6 * ((lam⁻¹) ^ 2 * (lam⁻¹ - 1) ^ 2) =
            lam ^ 2 * (lam ^ 4 * (lam⁻¹) ^ 4) - 2 * lam ^ 3 * (lam ^ 3 * (lam⁻¹) ^ 3) +
              lam ^ 4 * (lam ^ 2 * (lam⁻¹) ^ 2) := by ring
        _ = lam ^ 2 * 1 - 2 * lam ^ 3 * 1 + lam ^ 4 * 1 := by rw [h4, h3, h2]
        _ = lam ^ 2 * (lam - 1) ^ 2 := by ring
    apply k_div_eq_div hden' hden
    calc
      256 * ((lam⁻¹) ^ 2 - lam⁻¹ + 1) ^ 3 * (lam ^ 2 * (lam - 1) ^ 2) =
          256 * ((lam⁻¹) ^ 2 - lam⁻¹ + 1) ^ 3 * (lam ^ 6 * ((lam⁻¹) ^ 2 * (lam⁻¹ - 1) ^ 2)) := by
        rw [hden_scale]
      _ = 256 * (lam ^ 2 * ((lam⁻¹) ^ 2 - lam⁻¹ + 1)) ^ 3 * ((lam⁻¹) ^ 2 * (lam⁻¹ - 1) ^ 2) := by
        ring
      _ = 256 * (lam ^ 2 - lam + 1) ^ 3 * ((lam⁻¹) ^ 2 * (lam⁻¹ - 1) ^ 2) := by rw [hnum_scale]

end OMA.S_mo_150542.Proof

theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r
    exact OMA.S_mo_150542.Proof.ico_syzygy r
  · intro K _ r hf
    exact OMA.S_mo_150542.Proof.ico_j_sub hf
  · intro K _ r hr
    exact OMA.S_mo_150542.Proof.ico_fricke_part hr
  · intro R _ r
    exact OMA.S_mo_150542.Proof.oct_syzygy r
  · intro K _ r hf
    exact OMA.S_mo_150542.Proof.oct_j_part hf
  · intro R _ lam
    exact OMA.S_mo_150542.Proof.lam_syzygy lam
  · intro K _ lam h0 h1
    exact OMA.S_mo_150542.Proof.lam_j_part h0 h1
