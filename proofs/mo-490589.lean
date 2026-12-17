import OMAStatements.S_mo_490589
import Mathlib.Algebra.Polynomial.Roots

/-!
# Proof for `mo-490589`: Ringel--Hall Realization of $\mathcal{O}_v^+(SL_2)$ and $\mathcal{O}_v(B^+)$
-/

namespace OMA.P_mo_490589

open OMA.S_mo_490589

/-! ## Section 1: $q$-Integers, $q$-Factorials, $q$-Binomials, and Part 1 -/

private lemma qInt_mul_sub_one {K : Type*} [Field K] (q : K) (n : ℕ) :
    (q - 1) * qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    rw [qInt, Finset.sum_range_succ, ← qInt, mul_add, ih]
    ring

private lemma qInt_add {K : Type*} [Field K] (q : K) (a b : ℕ) :
    qInt q (a + b) = qInt q a + q ^ a * qInt q b := by
  induction b with
  | zero => simp [qInt]
  | succ b ih =>
    rw [← Nat.add_assoc, qInt, Finset.sum_range_succ, ← qInt, ih]
    have hsucc : qInt q (b + 1) = qInt q b + q ^ b := Finset.sum_range_succ (fun i => q ^ i) b
    rw [hsucc]
    ring

private lemma qInt_ne_zero {K : Type*} [Field K] {v : K}
    (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    qInt (v ^ 2) n ≠ 0 := by
  intro h0
  have h1 : (v ^ 2) ^ n - 1 = 0 := by
    rw [← qInt_mul_sub_one, h0, mul_zero]
  have h2 : v ^ (2 * n) = 1 := by
    rw [pow_mul]
    exact sub_eq_zero.mp h1
  exact hv (2 * n) (by omega) h2

private lemma qFact_ne_zero {K : Type*} [Field K] {v : K}
    (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) (n : ℕ) :
    qFact (v ^ 2) n ≠ 0 := by
  induction n with
  | zero => simp [qFact]
  | succ n ih =>
    rw [qFact]
    exact mul_ne_zero ih (qInt_ne_zero hv (by omega))

private lemma qBinom_eq_zero_of_lt {K : Type*} [Field K] (q : K) :
    ∀ n k : ℕ, n < k → qBinom q n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [qBinom, qBinom_eq_zero_of_lt q n (k + 1) (by omega),
      qBinom_eq_zero_of_lt q n k (by omega)]
    ring

private lemma qBinom_self {K : Type*} [Field K] (q : K) :
    ∀ n : ℕ, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom, qBinom_eq_zero_of_lt q n (n + 1) (by omega), qBinom_self q n]
    ring

private lemma qBinom_zero {K : Type*} [Field K] (q : K) :
    ∀ n : ℕ, qBinom q n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

private lemma qBinom_mul_qFact {K : Type*} [Field K] (q : K) :
    ∀ n k : ℕ, k ≤ n → qBinom q n k * qFact q k * qFact q (n - k) = qFact q n
  | 0, 0, _ => by simp [qBinom, qFact]
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [qBinom, qFact]
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    · subst hkn
      simp [qBinom_self, qFact]
    · have hklt : k < n := by omega
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub' : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, qBinom]
      have ih1 := qBinom_mul_qFact q n (k + 1) (by omega)
      have ih2 := qBinom_mul_qFact q n k (by omega)
      calc
        (q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k) * qFact q (k + 1) * qFact q (n - k)
          = q ^ (k + 1) * (qBinom q n (k + 1) * qFact q (k + 1) * qFact q (n - (k + 1))) *
              qInt q (n - k) +
            (qBinom q n k * qFact q k * qFact q (n - k)) * qInt q (k + 1) := by
              conv_lhs =>
                rw [add_mul, add_mul]
              congr 1
              · have hfk : qFact q (n - k) = qFact q (n - (k + 1)) * qInt q (n - k) := by
                  conv_lhs => rw [hsub']
                  rw [qFact, ← hsub']
                rw [hfk]
                ring
              · rw [qFact]
                ring
        _ = q ^ (k + 1) * qFact q n * qInt q (n - k) + qFact q n * qInt q (k + 1) := by
              rw [ih1, ih2]
        _ = qFact q n * (qInt q (k + 1) + q ^ (k + 1) * qInt q (n - k)) := by ring
        _ = qFact q n * qInt q ((k + 1) + (n - k)) := by rw [← qInt_add]
        _ = qFact q n * qInt q (n + 1) := by
              have : (k + 1) + (n - k) = n + 1 := by omega
              rw [this]
        _ = qFact q (n + 1) := rfl

private lemma hallMul_single_single {K : Type*} [Field K] (q : K) (a b : ℕ) (ca cb : K) :
    hallMul q (Finsupp.single a ca) (Finsupp.single b cb) =
      Finsupp.single (a + b) (qBinom q (a + b) a * ca * cb) := by
  unfold hallMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    simp
  · simp

private lemma hallMul_zero_left {K : Type*} [Field K] (q : K) (g : ℕ →₀ K) :
    hallMul q 0 g = 0 := by
  simp [hallMul]

private lemma hallMul_zero_right {K : Type*} [Field K] (q : K) (f : ℕ →₀ K) :
    hallMul q f 0 = 0 := by
  simp [hallMul]

private lemma hallMul_add_left {K : Type*} [Field K] (q : K) (f₁ f₂ g : ℕ →₀ K) :
    hallMul q (f₁ + f₂) g = hallMul q f₁ g + hallMul q f₂ g := by
  unfold hallMul
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [← Finsupp.single_add]
    congr 1; ring

private lemma hallMul_add_right {K : Type*} [Field K] (q : K) (f g₁ g₂ : ℕ →₀ K) :
    hallMul q f (g₁ + g₂) = hallMul q f g₁ + hallMul q f g₂ := by
  unfold hallMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_add_index']
  · intro b; simp
  · intro b c₁ c₂
    rw [← Finsupp.single_add]
    congr 1; ring

private lemma part1_ringel {K : Type} [Field K] (v : K)
    (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    (∀ n k : ℕ, k ≤ n → qBinom (v ^ 2) n k * qFact (v ^ 2) k * qFact (v ^ 2) (n - k) = qFact (v ^ 2) n) ∧
    (∀ f g h : ℕ →₀ K, hallMul (v ^ 2) (hallMul (v ^ 2) f g) h = hallMul (v ^ 2) f (hallMul (v ^ 2) g h)) ∧
    (∀ f : ℕ →₀ K, hallMul (v ^ 2) (Finsupp.single 0 1) f = f ∧ hallMul (v ^ 2) f (Finsupp.single 0 1) = f) ∧
    (∃ Φ : (ℕ →₀ K) ≃ (ℕ →₀ K),
      (∀ n : ℕ, Φ (Finsupp.single n 1) = Finsupp.single n (qFact (v ^ 2) n)) ∧
      (∀ f g : ℕ →₀ K, Φ (f + g) = Φ f + Φ g) ∧
      (∀ (c : K) (f : ℕ →₀ K), Φ (c • f) = c • Φ f) ∧
      (∀ a b : ℕ, Φ (Finsupp.single (a + b) 1) =
        hallMul (v ^ 2) (Φ (Finsupp.single a 1)) (Φ (Finsupp.single b 1)))) := by
  refine ⟨qBinom_mul_qFact (v ^ 2), ?_, ?_, ?_⟩
  · intro f g h
    induction f using Finsupp.induction_linear with
    | zero => simp [hallMul_zero_left]
    | add f₁ f₂ ih₁ ih₂ => simp [hallMul_add_left, ih₁, ih₂]
    | single a ca =>
      induction g using Finsupp.induction_linear with
      | zero => simp [hallMul_zero_left, hallMul_zero_right]
      | add g₁ g₂ ih₁ ih₂ => simp [hallMul_add_left, hallMul_add_right, ih₁, ih₂]
      | single b cb =>
        induction h using Finsupp.induction_linear with
        | zero => simp [hallMul_zero_right]
        | add h₁ h₂ ih₁ ih₂ => simp [hallMul_add_right, ih₁, ih₂]
        | single c cc =>
          rw [hallMul_single_single, hallMul_single_single, hallMul_single_single, hallMul_single_single]
          have hadd : a + b + c = a + (b + c) := Nat.add_assoc a b c
          rw [hadd]
          congr 1
          have hqb : qBinom (v ^ 2) (a + (b + c)) (a + b) * qBinom (v ^ 2) (a + b) a =
              qBinom (v ^ 2) (a + (b + c)) a * qBinom (v ^ 2) (b + c) b := by
            have hne : qFact (v ^ 2) a * qFact (v ^ 2) b * qFact (v ^ 2) c ≠ 0 :=
              mul_ne_zero (mul_ne_zero (qFact_ne_zero hv a) (qFact_ne_zero hv b)) (qFact_ne_zero hv c)
            apply mul_right_cancel₀ hne
            have h1 := qBinom_mul_qFact (v ^ 2) (a + b) a (by omega)
            have h2 := qBinom_mul_qFact (v ^ 2) (a + (b + c)) (a + b) (by omega)
            have h3 := qBinom_mul_qFact (v ^ 2) (b + c) b (by omega)
            have h4 := qBinom_mul_qFact (v ^ 2) (a + (b + c)) a (by omega)
            have hs1 : a + b - a = b := by omega
            have hs2 : a + (b + c) - (a + b) = c := by omega
            have hs3 : b + c - b = c := by omega
            have hs4 : a + (b + c) - a = b + c := by omega
            rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3; rw [hs4] at h4
            calc
              qBinom (v ^ 2) (a + (b + c)) (a + b) * qBinom (v ^ 2) (a + b) a *
                  (qFact (v ^ 2) a * qFact (v ^ 2) b * qFact (v ^ 2) c)
                = qBinom (v ^ 2) (a + (b + c)) (a + b) *
                    (qBinom (v ^ 2) (a + b) a * qFact (v ^ 2) a * qFact (v ^ 2) b) * qFact (v ^ 2) c := by ring
              _ = qBinom (v ^ 2) (a + (b + c)) (a + b) * qFact (v ^ 2) (a + b) * qFact (v ^ 2) c := by rw [h1]
              _ = qFact (v ^ 2) (a + (b + c)) := h2
              _ = qBinom (v ^ 2) (a + (b + c)) a * qFact (v ^ 2) a * qFact (v ^ 2) (b + c) := h4.symm
              _ = qBinom (v ^ 2) (a + (b + c)) a * qFact (v ^ 2) a *
                    (qBinom (v ^ 2) (b + c) b * qFact (v ^ 2) b * qFact (v ^ 2) c) := by rw [h3]
              _ = qBinom (v ^ 2) (a + (b + c)) a * qBinom (v ^ 2) (b + c) b *
                    (qFact (v ^ 2) a * qFact (v ^ 2) b * qFact (v ^ 2) c) := by ring
          calc
            qBinom (v ^ 2) (a + (b + c)) (a + b) * (qBinom (v ^ 2) (a + b) a * ca * cb) * cc
              = (qBinom (v ^ 2) (a + (b + c)) (a + b) * qBinom (v ^ 2) (a + b) a) * (ca * cb * cc) := by ring
            _ = (qBinom (v ^ 2) (a + (b + c)) a * qBinom (v ^ 2) (b + c) b) * (ca * cb * cc) := by rw [hqb]
            _ = qBinom (v ^ 2) (a + (b + c)) a * ca * (qBinom (v ^ 2) (b + c) b * cb * cc) := by ring
  · intro f
    constructor
    · induction f using Finsupp.induction_linear with
      | zero => exact hallMul_zero_right _ _
      | add f₁ f₂ ih₁ ih₂ => rw [hallMul_add_right, ih₁, ih₂]
      | single a ca =>
        rw [hallMul_single_single, zero_add, qBinom_zero]
        simp
    · induction f using Finsupp.induction_linear with
      | zero => exact hallMul_zero_left _ _
      | add f₁ f₂ ih₁ ih₂ => rw [hallMul_add_left, ih₁, ih₂]
      | single a ca =>
        rw [hallMul_single_single, add_zero, qBinom_self]
        simp
  · let toF : (ℕ →₀ K) → (ℕ →₀ K) :=
      fun f => f.sum fun n c => Finsupp.single n (c * qFact (v ^ 2) n)
    let invF : (ℕ →₀ K) → (ℕ →₀ K) :=
      fun g => g.sum fun n c => Finsupp.single n (c * (qFact (v ^ 2) n)⁻¹)
    have hto_add : ∀ f g, toF (f + g) = toF f + toF g := by
      intro f g
      dsimp only [toF]
      rw [Finsupp.sum_add_index']
      · intro n; simp
      · intro n c₁ c₂; rw [← Finsupp.single_add]; congr 1; ring
    have hinv_add : ∀ f g, invF (f + g) = invF f + invF g := by
      intro f g
      dsimp only [invF]
      rw [Finsupp.sum_add_index']
      · intro n; simp
      · intro n c₁ c₂; rw [← Finsupp.single_add]; congr 1; ring
    have hto_single : ∀ n c, toF (Finsupp.single n c) = Finsupp.single n (c * qFact (v ^ 2) n) := by
      intro n c; dsimp only [toF]; rw [Finsupp.sum_single_index]; simp
    have hinv_single : ∀ n c, invF (Finsupp.single n c) = Finsupp.single n (c * (qFact (v ^ 2) n)⁻¹) := by
      intro n c; dsimp only [invF]; rw [Finsupp.sum_single_index]; simp
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun f => by
        induction f using Finsupp.induction_linear with
        | zero => simp [toF, invF]
        | add f₁ f₂ ih₁ ih₂ => rw [hto_add, hinv_add, ih₁, ih₂]
        | single n c =>
          rw [hto_single, hinv_single, mul_assoc, mul_inv_cancel₀ (qFact_ne_zero hv n), mul_one]
      right_inv := fun g => by
        induction g using Finsupp.induction_linear with
        | zero => simp [toF, invF]
        | add g₁ g₂ ih₁ ih₂ => rw [hinv_add, hto_add, ih₁, ih₂]
        | single n c =>
          rw [hinv_single, hto_single, mul_assoc, inv_mul_cancel₀ (qFact_ne_zero hv n), mul_one] },
      ?_, hto_add, ?_, ?_⟩
    · intro n
      change toF (Finsupp.single n 1) = Finsupp.single n (qFact (v ^ 2) n)
      rw [hto_single, one_mul]
    · intro c f
      change toF (c • f) = c • toF f
      induction f using Finsupp.induction_linear with
      | zero => simp [toF]
      | add f₁ f₂ ih₁ ih₂ => rw [smul_add, hto_add, ih₁, ih₂, hto_add, smul_add]
      | single n a =>
        rw [Finsupp.smul_single, hto_single, hto_single, Finsupp.smul_single]
        congr 1; ring
    · intro a b
      change toF (Finsupp.single (a + b) 1) =
        hallMul (v ^ 2) (toF (Finsupp.single a 1)) (toF (Finsupp.single b 1))
      rw [hto_single, hto_single, hto_single, one_mul, one_mul, one_mul, hallMul_single_single]
      have h := qBinom_mul_qFact (v ^ 2) (a + b) a (by omega)
      have hs : a + b - a = b := by omega
      rw [hs] at h
      rw [h]

/-! ## Section 2: Part 2 — Quantum Borel Algebras $U_v(\mathfrak{b}^+)$, $\mathcal{O}_v(B^+)$ & Comultiplication -/

private lemma ubMul_single_single {K : Type*} [Field K] (v : K)
    (p₁ p₂ : ℤ × ℕ) (c₁ c₂ : K) :
    ubMul v (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
      Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2) (v ^ (-(2 * p₂.1 * (p₁.2 : ℤ))) * c₁ * c₂) := by
  unfold ubMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]; simp
  · simp

private lemma ubMul_zero_left {K : Type*} [Field K] (v : K) (y : ℤ × ℕ →₀ K) :
    ubMul v 0 y = 0 := by simp [ubMul]

private lemma ubMul_zero_right {K : Type*} [Field K] (v : K) (x : ℤ × ℕ →₀ K) :
    ubMul v x 0 = 0 := by simp [ubMul]

private lemma ubMul_add_left {K : Type*} [Field K] (v : K) (x₁ x₂ y : ℤ × ℕ →₀ K) :
    ubMul v (x₁ + x₂) y = ubMul v x₁ y + ubMul v x₂ y := by
  unfold ubMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

private lemma ubMul_add_right {K : Type*} [Field K] (v : K) (x y₁ y₂ : ℤ × ℕ →₀ K) :
    ubMul v x (y₁ + y₂) = ubMul v x y₁ + ubMul v x y₂ := by
  unfold ubMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂; rw [← Finsupp.single_add]; congr 1; ring

private lemma obMul_single_single {K : Type*} [Field K] (v : K)
    (p₁ p₂ : ℤ × ℕ) (c₁ c₂ : K) :
    obMul v (Finsupp.single p₁ c₁) (Finsupp.single p₂ c₂) =
      Finsupp.single (p₁.1 + p₂.1, p₁.2 + p₂.2) (v ^ (-((p₁.2 : ℤ) * p₂.1)) * c₁ * c₂) := by
  unfold obMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]; simp
  · simp

private lemma obMul_zero_left {K : Type*} [Field K] (v : K) (g : ℤ × ℕ →₀ K) :
    obMul v 0 g = 0 := by simp [obMul]

private lemma obMul_zero_right {K : Type*} [Field K] (v : K) (f : ℤ × ℕ →₀ K) :
    obMul v f 0 = 0 := by simp [obMul]

private lemma obMul_add_left {K : Type*} [Field K] (v : K) (f₁ f₂ g : ℤ × ℕ →₀ K) :
    obMul v (f₁ + f₂) g = obMul v f₁ g + obMul v f₂ g := by
  unfold obMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

private lemma obMul_add_right {K : Type*} [Field K] (v : K) (f g₁ g₂ : ℤ × ℕ →₀ K) :
    obMul v f (g₁ + g₂) = obMul v f g₁ + obMul v f g₂ := by
  unfold obMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂; rw [← Finsupp.single_add]; congr 1; ring

private lemma obTensorMul_single_single {K : Type*} [Field K] (v : K)
    (p q : (ℤ × ℕ) × (ℤ × ℕ)) (c₁ c₂ : K) :
    obTensorMul v (Finsupp.single p c₁) (Finsupp.single q c₂) =
      Finsupp.single ((p.1.1 + q.1.1, p.1.2 + q.1.2), (p.2.1 + q.2.1, p.2.2 + q.2.2))
        (v ^ (-((p.1.2 : ℤ) * q.1.1) - ((p.2.2 : ℤ) * q.2.1)) * c₁ * c₂) := by
  unfold obTensorMul
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]; simp
  · simp

private lemma obTensorMul_zero_left {K : Type*} [Field K] (v : K)
    (G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) : obTensorMul v 0 G = 0 := by simp [obTensorMul]

private lemma obTensorMul_zero_right {K : Type*} [Field K] (v : K)
    (F : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) : obTensorMul v F 0 = 0 := by simp [obTensorMul]

private lemma obTensorMul_add_left {K : Type*} [Field K] (v : K)
    (F₁ F₂ G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) :
    obTensorMul v (F₁ + F₂) G = obTensorMul v F₁ G + obTensorMul v F₂ G := by
  unfold obTensorMul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

private lemma obTensorMul_add_right {K : Type*} [Field K] (v : K)
    (F G₁ G₂ : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) :
    obTensorMul v F (G₁ + G₂) = obTensorMul v F G₁ + obTensorMul v F G₂ := by
  unfold obTensorMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂; rw [← Finsupp.single_add]; congr 1; ring

private lemma obTensorMul_sum_left {K : Type*} [Field K] {ι : Type*} (v : K)
    (s : Finset ι) (F : ι → (ℤ × ℕ) × (ℤ × ℕ) →₀ K) (G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) :
    obTensorMul v (∑ i ∈ s, F i) G = ∑ i ∈ s, obTensorMul v (F i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [obTensorMul_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, obTensorMul_add_left, ih]

private lemma obTensorMul_assoc {K : Type*} [Field K] (v : K) (hv0 : v ≠ 0)
    (F G H : (ℤ × ℕ) × (ℤ × ℕ) →₀ K) :
    obTensorMul v (obTensorMul v F G) H = obTensorMul v F (obTensorMul v G H) := by
  induction F using Finsupp.induction_linear with
  | zero => simp [obTensorMul_zero_left]
  | add F₁ F₂ ih₁ ih₂ => simp [obTensorMul_add_left, ih₁, ih₂]
  | single p c₁ =>
    induction G using Finsupp.induction_linear with
    | zero => simp [obTensorMul_zero_left, obTensorMul_zero_right]
    | add G₁ G₂ ih₁ ih₂ => simp [obTensorMul_add_left, obTensorMul_add_right, ih₁, ih₂]
    | single q c₂ =>
      induction H using Finsupp.induction_linear with
      | zero => simp [obTensorMul_zero_right]
      | add H₁ H₂ ih₁ ih₂ => simp [obTensorMul_add_right, ih₁, ih₂]
      | single r c₃ =>
        rw [obTensorMul_single_single, obTensorMul_single_single,
          obTensorMul_single_single, obTensorMul_single_single]
        have hidx : ((p.1.1 + q.1.1 + r.1.1, p.1.2 + q.1.2 + r.1.2),
              (p.2.1 + q.2.1 + r.2.1, p.2.2 + q.2.2 + r.2.2)) =
            ((p.1.1 + (q.1.1 + r.1.1), p.1.2 + (q.1.2 + r.1.2)),
              (p.2.1 + (q.2.1 + r.2.1), p.2.2 + (q.2.2 + r.2.2))) := by
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (dsimp only; omega)
        rw [hidx]
        congr 1
        have h1 : v ^ (-(((p.1.2 + q.1.2 : ℕ) : ℤ) * r.1.1) - (((p.2.2 + q.2.2 : ℕ) : ℤ) * r.2.1)) *
            (v ^ (-((p.1.2 : ℤ) * q.1.1) - ((p.2.2 : ℤ) * q.2.1)) * c₁ * c₂) * c₃ =
            (v ^ (-(((p.1.2 + q.1.2 : ℕ) : ℤ) * r.1.1) - (((p.2.2 + q.2.2 : ℕ) : ℤ) * r.2.1)) *
              v ^ (-((p.1.2 : ℤ) * q.1.1) - ((p.2.2 : ℤ) * q.2.1))) * (c₁ * c₂ * c₃) := by ring
        have h2 : v ^ (-((p.1.2 : ℤ) * (q.1.1 + r.1.1)) - ((p.2.2 : ℤ) * (q.2.1 + r.2.1))) * c₁ *
            (v ^ (-((q.1.2 : ℤ) * r.1.1) - ((q.2.2 : ℤ) * r.2.1)) * c₂ * c₃) =
            (v ^ (-((p.1.2 : ℤ) * (q.1.1 + r.1.1)) - ((p.2.2 : ℤ) * (q.2.1 + r.2.1))) *
              v ^ (-((q.1.2 : ℤ) * r.1.1) - ((q.2.2 : ℤ) * r.2.1))) * (c₁ * c₂ * c₃) := by ring
        rw [h1, h2, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
        congr 2
        push_cast
        ring

private lemma obComul_zero {K : Type*} [Field K] (v : K) : obComul v 0 = 0 := by
  simp [obComul]

private lemma obComul_add {K : Type*} [Field K] (v : K) (f g : ℤ × ℕ →₀ K) :
    obComul v (f + g) = obComul v f + obComul v g := by
  unfold obComul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

private lemma obComul_single {K : Type*} [Field K] (v : K) (p : ℤ × ℕ) (c : K) :
    obComul v (Finsupp.single p c) =
      ∑ k ∈ Finset.range (p.2 + 1),
        Finsupp.single ((p.1 + (k : ℤ), p.2 - k), (p.1 - ((p.2 - k : ℕ) : ℤ), k))
          (qBinom (v ^ 2) p.2 k * v ^ (-((k : ℤ) * ((p.2 - k : ℕ) : ℤ))) * c) := by
  unfold obComul
  rw [Finsupp.sum_single_index]
  simp

private lemma obComul_smul_single {K : Type*} [Field K] (v : K) (p : ℤ × ℕ) (c : K) :
    obComul v (Finsupp.single p c) = c • obComul v (Finsupp.single p 1) := by
  rw [obComul_single, obComul_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_single]
  congr 1; ring

private lemma obComul_mul_a {K : Type*} [Field K] (v : K) (hv0 : v ≠ 0)
    (s₁ s₂ : ℤ) (n₁ : ℕ) :
    obComul v (obMul v (Finsupp.single (s₁, n₁) 1) (Finsupp.single (s₂, 0) 1)) =
      obTensorMul v (obComul v (Finsupp.single (s₁, n₁) 1))
        (obComul v (Finsupp.single (s₂, 0) 1)) := by
  rw [obMul_single_single, add_zero, mul_one, mul_one, obComul_single, obComul_single, obComul_single]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, Nat.cast_zero, add_zero, sub_zero,
    qBinom_zero, mul_zero, neg_zero, zpow_zero, one_mul]
  rw [obTensorMul_sum_left]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [obTensorMul_single_single]
  have hidx : ((s₁ + s₂ + (k : ℤ), n₁ - k), (s₁ + s₂ - ((n₁ - k : ℕ) : ℤ), k)) =
      ((s₁ + (k : ℤ) + s₂, n₁ - k + 0), (s₁ - ((n₁ - k : ℕ) : ℤ) + s₂, k + 0)) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (dsimp only; omega)
  rw [hidx]
  congr 1
  have hpow : v ^ (-((k : ℤ) * ((n₁ - k : ℕ) : ℤ))) * v ^ (-((n₁ : ℤ) * s₂)) =
      v ^ (-(((n₁ - k : ℕ) : ℤ) * s₂) - ((k : ℤ) * s₂)) * v ^ (-((k : ℤ) * ((n₁ - k : ℕ) : ℤ))) := by
    rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
    congr 1
    have hcast : ((n₁ - k : ℕ) : ℤ) = (n₁ : ℤ) - (k : ℤ) := Nat.cast_sub hk'
    rw [hcast]; ring
  calc
    qBinom (v ^ 2) n₁ k * v ^ (-((k : ℤ) * ((n₁ - k : ℕ) : ℤ))) * v ^ (-((n₁ : ℤ) * s₂))
      = qBinom (v ^ 2) n₁ k * (v ^ (-((k : ℤ) * ((n₁ - k : ℕ) : ℤ))) * v ^ (-((n₁ : ℤ) * s₂))) := by ring
    _ = qBinom (v ^ 2) n₁ k * (v ^ (-(((n₁ - k : ℕ) : ℤ) * s₂) - ((k : ℤ) * s₂)) *
          v ^ (-((k : ℤ) * ((n₁ - k : ℕ) : ℤ)))) := by rw [hpow]
    _ = v ^ (-(((n₁ - k : ℕ) : ℤ) * s₂) - ((k : ℤ) * s₂)) *
          (qBinom (v ^ 2) n₁ k * v ^ (-((k : ℤ) * ((n₁ - k : ℕ) : ℤ))) * 1) * 1 := by ring

private lemma obComul_mul_b {K : Type*} [Field K] (v : K) (hv0 : v ≠ 0)
    (s : ℤ) (n : ℕ) :
    obComul v (obMul v (Finsupp.single (s, n) 1) (Finsupp.single (0, 1) 1)) =
      obTensorMul v (obComul v (Finsupp.single (s, n) 1))
        (obComul v (Finsupp.single (0, 1) 1)) := by
  rw [obMul_single_single, add_zero, mul_zero, neg_zero, zpow_zero, one_mul, one_mul]
  rw [obComul_single, obComul_single, obComul_single]
  have hΔb : (∑ k ∈ Finset.range 2,
      Finsupp.single ((0 + (k : ℤ), 1 - k), (0 - ((1 - k : ℕ) : ℤ), k))
        (qBinom (v ^ 2) 1 k * v ^ (-((k : ℤ) * ((1 - k : ℕ) : ℤ))) * 1)) =
      Finsupp.single ((0, 1), (-1, 0)) 1 + Finsupp.single ((1, 0), (0, 1)) 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [qBinom]
  rw [hΔb, obTensorMul_add_right, obTensorMul_sum_left, obTensorMul_sum_left]
  -- Expand LHS using range (n + 2)
  have hLHS : ∑ k ∈ Finset.range (n + 1 + 1),
      Finsupp.single ((s + (k : ℤ), n + 1 - k), (s - ((n + 1 - k : ℕ) : ℤ), k))
        (qBinom (v ^ 2) (n + 1) k * v ^ (-((k : ℤ) * ((n + 1 - k : ℕ) : ℤ))) * 1) =
      Finsupp.single ((s, n + 1), (s - ((n + 1 : ℕ) : ℤ), 0)) 1 +
      (∑ k ∈ Finset.range n,
        Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1))
          ((v ^ 2) ^ (k + 1) * qBinom (v ^ 2) n (k + 1) *
            v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))))) +
      (∑ k ∈ Finset.range n,
        Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1))
          (qBinom (v ^ 2) n k * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))))) +
      Finsupp.single ((s + ((n + 1 : ℕ) : ℤ), 0), (s, n + 1)) 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, qBinom_zero, zero_mul, neg_zero, zpow_zero,
      one_mul, Nat.sub_self, sub_zero, qBinom_self, mul_zero]
    have hmid : ∑ k ∈ Finset.range n,
        Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n + 1 - (k + 1)), (s - ((n + 1 - (k + 1) : ℕ) : ℤ), k + 1))
          (qBinom (v ^ 2) (n + 1) (k + 1) * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n + 1 - (k + 1) : ℕ) : ℤ))) * 1) =
        (∑ k ∈ Finset.range n,
          Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1))
            ((v ^ 2) ^ (k + 1) * qBinom (v ^ 2) n (k + 1) *
              v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))))) +
        (∑ k ∈ Finset.range n,
          Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1))
            (qBinom (v ^ 2) n k * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, qBinom, mul_one, add_mul, Finsupp.single_add]
    rw [hmid]
    abel
  -- Expand RHS1 (tensor with (0,1) ⊗ (-1,0))
  have hR1 : ∑ k ∈ Finset.range (n + 1),
      obTensorMul v
        (Finsupp.single ((s + (k : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k))
          (qBinom (v ^ 2) n k * v ^ (-((k : ℤ) * ((n - k : ℕ) : ℤ))) * 1))
        (Finsupp.single ((0, 1), (-1, 0)) 1) =
      Finsupp.single ((s, n + 1), (s - ((n + 1 : ℕ) : ℤ), 0)) 1 +
      ∑ k ∈ Finset.range n,
        Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1))
          ((v ^ 2) ^ (k + 1) * qBinom (v ^ 2) n (k + 1) *
            v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ)))) := by
    rw [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · rw [obTensorMul_single_single]
      have hidx : ((s + (0 : ℕ) + 0, n - 0 + 1), (s - ((n - 0 : ℕ) : ℤ) + -1, 0 + 0)) =
          ((s, n + 1), (s - ((n + 1 : ℕ) : ℤ), 0)) := by
        ext <;> push_cast <;> omega
      rw [hidx]
      simp [qBinom_zero]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n := Finset.mem_range.mp hk
      rw [obTensorMul_single_single]
      have hidx : ((s + ((k + 1 : ℕ) : ℤ) + 0, n - (k + 1) + 1),
            (s - ((n - (k + 1) : ℕ) : ℤ) + -1, k + 1 + 0)) =
          ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1)) := by
        have h1 : n - (k + 1) + 1 = n - k := by omega
        have h2 : ((n - (k + 1) : ℕ) : ℤ) + 1 = ((n - k : ℕ) : ℤ) := by omega
        exact Prod.ext (Prod.ext (by dsimp only; omega) h1) (Prod.ext (by dsimp only; omega) rfl)
      rw [hidx]
      congr 1
      have hpow : v ^ (-(((n - (k + 1) : ℕ) : ℤ) * 0) - (((k + 1 : ℕ) : ℤ) * -1)) *
            v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - (k + 1) : ℕ) : ℤ))) =
          (v ^ 2) ^ (k + 1) * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) := by
        rw [← pow_mul, ← zpow_natCast v (2 * (k + 1)), ← zpow_add₀ hv0, ← zpow_add₀ hv0]
        congr 1
        have h2 : ((n - (k + 1) : ℕ) : ℤ) + 1 = ((n - k : ℕ) : ℤ) := by omega
        rw [← h2]
        push_cast
        ring
      calc
        v ^ (-(((n - (k + 1) : ℕ) : ℤ) * 0) - (((k + 1 : ℕ) : ℤ) * -1)) *
            (qBinom (v ^ 2) n (k + 1) * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - (k + 1) : ℕ) : ℤ))) * 1) * 1
          = qBinom (v ^ 2) n (k + 1) *
              (v ^ (-(((n - (k + 1) : ℕ) : ℤ) * 0) - (((k + 1 : ℕ) : ℤ) * -1)) *
                v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - (k + 1) : ℕ) : ℤ)))) := by ring
        _ = qBinom (v ^ 2) n (k + 1) *
              ((v ^ 2) ^ (k + 1) * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ)))) := by rw [hpow]
        _ = (v ^ 2) ^ (k + 1) * qBinom (v ^ 2) n (k + 1) *
              v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) := by ring
  -- Expand RHS2 (tensor with (1,0) ⊗ (0,1))
  have hR2 : ∑ k ∈ Finset.range (n + 1),
      obTensorMul v
        (Finsupp.single ((s + (k : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k))
          (qBinom (v ^ 2) n k * v ^ (-((k : ℤ) * ((n - k : ℕ) : ℤ))) * 1))
        (Finsupp.single ((1, 0), (0, 1)) 1) =
      (∑ k ∈ Finset.range n,
        Finsupp.single ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1))
          (qBinom (v ^ 2) n k * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))))) +
      Finsupp.single ((s + ((n + 1 : ℕ) : ℤ), 0), (s, n + 1)) 1 := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [obTensorMul_single_single]
      have hidx : ((s + (k : ℤ) + 1, n - k + 0), (s - ((n - k : ℕ) : ℤ) + 0, k + 1)) =
          ((s + ((k + 1 : ℕ) : ℤ), n - k), (s - ((n - k : ℕ) : ℤ), k + 1)) := by
        ext <;> push_cast <;> omega
      rw [hidx]
      congr 1
      have hpow : v ^ (-(((n - k : ℕ) : ℤ) * 1) - ((k : ℤ) * 0)) *
            v ^ (-((k : ℤ) * ((n - k : ℕ) : ℤ))) =
          v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) := by
        rw [← zpow_add₀ hv0]
        congr 1
        push_cast
        ring
      calc
        v ^ (-(((n - k : ℕ) : ℤ) * 1) - ((k : ℤ) * 0)) *
            (qBinom (v ^ 2) n k * v ^ (-((k : ℤ) * ((n - k : ℕ) : ℤ))) * 1) * 1
          = qBinom (v ^ 2) n k *
              (v ^ (-(((n - k : ℕ) : ℤ) * 1) - ((k : ℤ) * 0)) *
                v ^ (-((k : ℤ) * ((n - k : ℕ) : ℤ)))) := by ring
        _ = qBinom (v ^ 2) n k * v ^ (-(((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ))) := by rw [hpow]
    · rw [obTensorMul_single_single]
      have hidx : ((s + (n : ℤ) + 1, n - n + 0), (s - ((n - n : ℕ) : ℤ) + 0, n + 1)) =
          ((s + ((n + 1 : ℕ) : ℤ), 0), (s, n + 1)) := by
        ext <;> push_cast <;> omega
      rw [hidx]
      simp [qBinom_self]
  rw [hLHS, hR1, hR2]
  abel

private lemma obMul_assoc {K : Type*} [Field K] (v : K) (hv0 : v ≠ 0)
    (f g h : ℤ × ℕ →₀ K) :
    obMul v (obMul v f g) h = obMul v f (obMul v g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [obMul_zero_left]
  | add f₁ f₂ ih₁ ih₂ => simp [obMul_add_left, ih₁, ih₂]
  | single p₁ c₁ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [obMul_zero_left, obMul_zero_right]
    | add g₁ g₂ ih₁ ih₂ => simp [obMul_add_left, obMul_add_right, ih₁, ih₂]
    | single p₂ c₂ =>
      induction h using Finsupp.induction_linear with
      | zero => simp [obMul_zero_right]
      | add h₁ h₂ ih₁ ih₂ => simp [obMul_add_right, ih₁, ih₂]
      | single p₃ c₃ =>
        rw [obMul_single_single, obMul_single_single, obMul_single_single, obMul_single_single]
        have hidx : (p₁.1 + p₂.1 + p₃.1, p₁.2 + p₂.2 + p₃.2) =
            (p₁.1 + (p₂.1 + p₃.1), p₁.2 + (p₂.2 + p₃.2)) := by ext <;> omega
        rw [hidx]
        congr 1
        have h1 : v ^ (-(((p₁.2 + p₂.2 : ℕ) : ℤ) * p₃.1)) *
            (v ^ (-((p₁.2 : ℤ) * p₂.1)) * c₁ * c₂) * c₃ =
            (v ^ (-(((p₁.2 + p₂.2 : ℕ) : ℤ) * p₃.1)) * v ^ (-((p₁.2 : ℤ) * p₂.1))) * (c₁ * c₂ * c₃) := by ring
        have h2 : v ^ (-((p₁.2 : ℤ) * (p₂.1 + p₃.1))) * c₁ *
            (v ^ (-((p₂.2 : ℤ) * p₃.1)) * c₂ * c₃) =
            (v ^ (-((p₁.2 : ℤ) * (p₂.1 + p₃.1))) * v ^ (-((p₂.2 : ℤ) * p₃.1))) * (c₁ * c₂ * c₃) := by ring
        rw [h1, h2, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
        congr 2; push_cast; ring

private lemma obComul_mul_single {K : Type*} [Field K] (v : K) (hv0 : v ≠ 0)
    (s₁ s₂ : ℤ) (n₁ n₂ : ℕ) :
    obComul v (obMul v (Finsupp.single (s₁, n₁) 1) (Finsupp.single (s₂, n₂) 1)) =
      obTensorMul v (obComul v (Finsupp.single (s₁, n₁) 1))
        (obComul v (Finsupp.single (s₂, n₂) 1)) := by
  induction n₂ with
  | zero => exact obComul_mul_a v hv0 s₁ s₂ n₁
  | succ n₂ ih =>
    have hfac : Finsupp.single (s₂, n₂ + 1) (1 : K) =
        obMul v (Finsupp.single (s₂, n₂) 1) (Finsupp.single (0, 1) 1) := by
      rw [obMul_single_single]; simp
    have hmul_c : obComul v (Finsupp.single (s₂, n₂ + 1) 1) =
        obTensorMul v (obComul v (Finsupp.single (s₂, n₂) 1))
          (obComul v (Finsupp.single (0, 1) 1)) := by
      rw [hfac, obComul_mul_b v hv0 s₂ n₂]
    have hstep : obMul v (Finsupp.single (s₁, n₁) 1) (Finsupp.single (s₂, n₂) 1) =
        Finsupp.single (s₁ + s₂, n₁ + n₂) (v ^ (-((n₁ : ℤ) * s₂))) := by
      rw [obMul_single_single]; simp
    have hsc : ∀ (c : K) (p : ℤ × ℕ),
        obComul v (obMul v (Finsupp.single p c) (Finsupp.single (0, 1) 1)) =
          obTensorMul v (obComul v (Finsupp.single p c)) (obComul v (Finsupp.single (0, 1) 1)) := by
      intro c ⟨s, n⟩
      have h1 : obMul v (Finsupp.single (s, n) c) (Finsupp.single (0, 1) 1) =
          Finsupp.single (s, n + 1) c := by rw [obMul_single_single]; simp
      have h2 : obMul v (Finsupp.single (s, n) 1) (Finsupp.single (0, 1) 1) =
          Finsupp.single (s, n + 1) 1 := by rw [obMul_single_single]; simp
      rw [h1, obComul_smul_single v (s, n + 1) c, ← h2, obComul_mul_b v hv0 s n,
        obComul_smul_single v (s, n) c]
      -- pull scalar out of obTensorMul on left
      have hsmul : ∀ (F G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K),
          c • obTensorMul v F G = obTensorMul v (c • F) G := by
        intro F G
        induction F using Finsupp.induction_linear with
        | zero => simp [obTensorMul_zero_left]
        | add F₁ F₂ ih₁ ih₂ => simp [smul_add, obTensorMul_add_left, ih₁, ih₂]
        | single p a =>
          induction G using Finsupp.induction_linear with
          | zero => simp [obTensorMul_zero_right]
          | add G₁ G₂ ih₁ ih₂ => simp [smul_add, obTensorMul_add_right, ih₁, ih₂]
          | single q b =>
            rw [Finsupp.smul_single, obTensorMul_single_single, obTensorMul_single_single,
              Finsupp.smul_single]
            congr 1; ring
      exact hsmul _ _
    rw [hfac, ← obMul_assoc v hv0, hstep, hsc, ← hstep, ih, obTensorMul_assoc v hv0, ← hmul_c]
    rw [← hfac]

private lemma part2_quantum_borel {K : Type} [Field K] (v : K) (hv0 : v ≠ 0) :
    (∀ x y z : ℤ × ℕ →₀ K, ubMul v (ubMul v x y) z = ubMul v x (ubMul v y z)) ∧
    (∀ x : ℤ × ℕ →₀ K, ubMul v (Finsupp.single (0, 0) 1) x = x ∧ ubMul v x (Finsupp.single (0, 0) 1) = x) ∧
    (ubMul v (Finsupp.single (1, 0) 1) (Finsupp.single (0, 1) 1) =
      (v ^ 2) • ubMul v (Finsupp.single (0, 1) 1) (Finsupp.single (1, 0) 1)) ∧
    (∀ f g h : ℤ × ℕ →₀ K, obMul v (obMul v f g) h = obMul v f (obMul v g h)) ∧
    (∀ f : ℤ × ℕ →₀ K, obMul v (Finsupp.single (0, 0) 1) f = f ∧ obMul v f (Finsupp.single (0, 0) 1) = f) ∧
    (obMul v (Finsupp.single (1, 0) 1) (Finsupp.single (0, 1) 1) =
      v • obMul v (Finsupp.single (0, 1) 1) (Finsupp.single (1, 0) 1)) ∧
    (∀ f g : ℤ × ℕ →₀ K, obComul v (obMul v f g) = obTensorMul v (obComul v f) (obComul v g)) := by
  refine ⟨?_, ?_, ?_, obMul_assoc v hv0, ?_, ?_, ?_⟩
  · intro x y z
    induction x using Finsupp.induction_linear with
    | zero => simp [ubMul_zero_left]
    | add x₁ x₂ ih₁ ih₂ => simp [ubMul_add_left, ih₁, ih₂]
    | single p₁ c₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp [ubMul_zero_left, ubMul_zero_right]
      | add y₁ y₂ ih₁ ih₂ => simp [ubMul_add_left, ubMul_add_right, ih₁, ih₂]
      | single p₂ c₂ =>
        induction z using Finsupp.induction_linear with
        | zero => simp [ubMul_zero_right]
        | add z₁ z₂ ih₁ ih₂ => simp [ubMul_add_right, ih₁, ih₂]
        | single p₃ c₃ =>
          rw [ubMul_single_single, ubMul_single_single, ubMul_single_single, ubMul_single_single]
          have hidx : (p₁.1 + p₂.1 + p₃.1, p₁.2 + p₂.2 + p₃.2) =
              (p₁.1 + (p₂.1 + p₃.1), p₁.2 + (p₂.2 + p₃.2)) := by ext <;> omega
          rw [hidx]
          congr 1
          have h1 : v ^ (-(2 * p₃.1 * ((p₁.2 + p₂.2 : ℕ) : ℤ))) *
              (v ^ (-(2 * p₂.1 * (p₁.2 : ℤ))) * c₁ * c₂) * c₃ =
              (v ^ (-(2 * p₃.1 * ((p₁.2 + p₂.2 : ℕ) : ℤ))) * v ^ (-(2 * p₂.1 * (p₁.2 : ℤ)))) *
                (c₁ * c₂ * c₃) := by ring
          have h2 : v ^ (-(2 * (p₂.1 + p₃.1) * (p₁.2 : ℤ))) * c₁ *
              (v ^ (-(2 * p₃.1 * (p₂.2 : ℤ))) * c₂ * c₃) =
              (v ^ (-(2 * (p₂.1 + p₃.1) * (p₁.2 : ℤ))) * v ^ (-(2 * p₃.1 * (p₂.2 : ℤ)))) *
                (c₁ * c₂ * c₃) := by ring
          rw [h1, h2, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
          congr 2; push_cast; ring
  · intro x
    constructor
    · induction x using Finsupp.induction_linear with
      | zero => exact ubMul_zero_right _ _
      | add x₁ x₂ ih₁ ih₂ => rw [ubMul_add_right, ih₁, ih₂]
      | single p c => rw [ubMul_single_single]; simp
    · induction x using Finsupp.induction_linear with
      | zero => exact ubMul_zero_left _ _
      | add x₁ x₂ ih₁ ih₂ => rw [ubMul_add_left, ih₁, ih₂]
      | single p c => rw [ubMul_single_single]; simp
  · rw [ubMul_single_single, ubMul_single_single, Finsupp.smul_single]
    simp only [add_zero, zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, neg_zero,
      zpow_zero, smul_eq_mul]
    congr 1
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero 2 hv0)]
  · intro f
    constructor
    · induction f using Finsupp.induction_linear with
      | zero => exact obMul_zero_right _ _
      | add f₁ f₂ ih₁ ih₂ => rw [obMul_add_right, ih₁, ih₂]
      | single p c => rw [obMul_single_single]; simp
    · induction f using Finsupp.induction_linear with
      | zero => exact obMul_zero_left _ _
      | add f₁ f₂ ih₁ ih₂ => rw [obMul_add_left, ih₁, ih₂]
      | single p c => rw [obMul_single_single]; simp
  · rw [obMul_single_single, obMul_single_single, Finsupp.smul_single]
    simp only [add_zero, zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, neg_zero,
      zpow_zero, smul_eq_mul, zpow_neg_one, mul_inv_cancel₀ hv0]
  · intro f g
    induction f using Finsupp.induction_linear with
    | zero => simp [obMul_zero_left, obComul_zero, obTensorMul_zero_left]
    | add f₁ f₂ ih₁ ih₂ => simp [obMul_add_left, obComul_add, obTensorMul_add_left, ih₁, ih₂]
    | single p₁ c₁ =>
      induction g using Finsupp.induction_linear with
      | zero => simp [obMul_zero_right, obComul_zero, obTensorMul_zero_right]
      | add g₁ g₂ ih₁ ih₂ => simp [obMul_add_right, obComul_add, obTensorMul_add_right, ih₁, ih₂]
      | single p₂ c₂ =>
        rcases p₁ with ⟨s₁, n₁⟩
        rcases p₂ with ⟨s₂, n₂⟩
        have h1 : obMul v (Finsupp.single (s₁, n₁) c₁) (Finsupp.single (s₂, n₂) c₂) =
            (c₁ * c₂) • obMul v (Finsupp.single (s₁, n₁) 1) (Finsupp.single (s₂, n₂) 1) := by
          rw [obMul_single_single, obMul_single_single, Finsupp.smul_single]
          congr 1; ring
        have h2 : obComul v ((c₁ * c₂) • obMul v (Finsupp.single (s₁, n₁) 1) (Finsupp.single (s₂, n₂) 1)) =
            (c₁ * c₂) • obComul v (obMul v (Finsupp.single (s₁, n₁) 1) (Finsupp.single (s₂, n₂) 1)) := by
          rw [obMul_single_single, Finsupp.smul_single]
          dsimp only [smul_eq_mul]
          rw [obComul_smul_single v (s₁ + s₂, n₁ + n₂) (c₁ * c₂ * (v ^ (-((n₁ : ℤ) * s₂)) * 1 * 1)),
            obComul_smul_single v (s₁ + s₂, n₁ + n₂) (v ^ (-((n₁ : ℤ) * s₂)) * 1 * 1), smul_smul]
        rw [h1, h2, obComul_mul_single v hv0 s₁ s₂ n₁ n₂,
          obComul_smul_single v (s₁, n₁) c₁, obComul_smul_single v (s₂, n₂) c₂]
        have hsmul : ∀ (F G : (ℤ × ℕ) × (ℤ × ℕ) →₀ K),
            (c₁ * c₂) • obTensorMul v F G = obTensorMul v (c₁ • F) (c₂ • G) := by
          intro F G
          induction F using Finsupp.induction_linear with
          | zero => simp [obTensorMul_zero_left]
          | add F₁ F₂ ih₁ ih₂ => simp [smul_add, obTensorMul_add_left, ih₁, ih₂]
          | single p a =>
            induction G using Finsupp.induction_linear with
            | zero => simp [obTensorMul_zero_right]
            | add G₁ G₂ ih₁ ih₂ => simp [smul_add, obTensorMul_add_right, ih₁, ih₂]
            | single q b =>
              rw [Finsupp.smul_single, Finsupp.smul_single, obTensorMul_single_single,
                obTensorMul_single_single, Finsupp.smul_single]
              congr 1; ring
        exact hsmul _ _

/-! ## Section 3: Part 3 — Exact Hopf Duality between $U_v(\mathfrak{b}^+)$ and $\mathcal{O}_v(B^+)$ -/

private lemma hopfPair_single_single {K : Type*} [Field K] (v : K)
    (p q : ℤ × ℕ) (cx cf : K) :
    hopfPair v (Finsupp.single p cx) (Finsupp.single q cf) =
      if p.2 = q.2 then
        cx * cf *
          v ^ (p.1 * q.1 + p.1 * (q.2 : ℤ) + q.1 * (q.2 : ℤ) - ((q.2 * (q.2 - 1) / 2 : ℕ) : ℤ)) *
          qFact (v ^ 2) q.2
      else 0 := by
  unfold hopfPair
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]; simp
  · simp

private lemma hopfPair_zero_left {K : Type*} [Field K] (v : K) (f : ℤ × ℕ →₀ K) :
    hopfPair v 0 f = 0 := by simp [hopfPair]

private lemma hopfPair_zero_right {K : Type*} [Field K] (v : K) (x : ℤ × ℕ →₀ K) :
    hopfPair v x 0 = 0 := by simp [hopfPair]

private lemma hopfPair_add_left {K : Type*} [Field K] (v : K) (x₁ x₂ f : ℤ × ℕ →₀ K) :
    hopfPair v (x₁ + x₂) f = hopfPair v x₁ f + hopfPair v x₂ f := by
  unfold hopfPair
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    split_ifs <;> ring

private lemma hopfPair_add_right {K : Type*} [Field K] (v : K) (x f₁ f₂ : ℤ × ℕ →₀ K) :
    hopfPair v x (f₁ + f₂) = hopfPair v x f₁ + hopfPair v x f₂ := by
  unfold hopfPair
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q c₁ c₂; split_ifs <;> ring

private lemma ubComul_zero {K : Type*} [Field K] (v : K) : ubComul v 0 = 0 := by
  simp [ubComul]

private lemma ubComul_add {K : Type*} [Field K] (v : K) (x₁ x₂ : ℤ × ℕ →₀ K) :
    ubComul v (x₁ + x₂) = ubComul v x₁ + ubComul v x₂ := by
  unfold ubComul
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p c₁ c₂
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finsupp.single_add]; congr 1; ring

private lemma ubComul_single {K : Type*} [Field K] (v : K) (p : ℤ × ℕ) (c : K) :
    ubComul v (Finsupp.single p c) =
      ∑ j ∈ Finset.range (p.2 + 1),
        Finsupp.single ((p.1 + (j : ℤ), p.2 - j), (p.1, j))
          (qBinom (v ^ 2) p.2 j * v ^ (-(2 * (j : ℤ) * ((p.2 - j : ℕ) : ℤ))) * c) := by
  unfold ubComul
  rw [Finsupp.sum_single_index]
  simp

private lemma finsupp_sum_finset_sum {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {ι : Type*} (s : Finset ι) (f : ι → α →₀ M) (g : α → M → N)
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a m₁ m₂, g a (m₁ + m₂) = g a m₁ + g a m₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hgadd, ih, Finset.sum_insert ha]

private lemma tri_add (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h2 : 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) := by
    have : Even ((a + b) * (a + b - 1)) := Nat.even_mul_pred_self (a + b)
    rcases this with ⟨k, hk⟩
    omega
  have ha : 2 * (a * (a - 1) / 2) = a * (a - 1) := by
    have : Even (a * (a - 1)) := Nat.even_mul_pred_self a
    rcases this with ⟨k, hk⟩
    omega
  have hb : 2 * (b * (b - 1) / 2) = b * (b - 1) := by
    have : Even (b * (b - 1)) := Nat.even_mul_pred_self b
    rcases this with ⟨k, hk⟩
    omega
  have hmul : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        have hsub : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
        rw [hsub, Nat.add_sub_cancel, Nat.add_sub_cancel]
        ring
  omega

private lemma part3_hopf_duality {K : Type} [Field K] (v : K) (hv0 : v ≠ 0) :
    (∀ x f g : ℤ × ℕ →₀ K,
      hopfPair v x (obMul v f g) =
        (ubComul v x).sum fun p c =>
          c * hopfPair v (Finsupp.single p.1 1) f * hopfPair v (Finsupp.single p.2 1) g) ∧
    (∀ x y f : ℤ × ℕ →₀ K,
      hopfPair v (ubMul v x y) f =
        (obComul v f).sum fun p c =>
          c * hopfPair v x (Finsupp.single p.1 1) * hopfPair v y (Finsupp.single p.2 1)) ∧
    (∀ m n : ℕ,
      hopfPair v (Finsupp.single (0, m) 1) (Finsupp.single (0, n) 1) =
        if m = n then v ^ (-((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x f g
    induction x using Finsupp.induction_linear with
    | zero => simp [hopfPair_zero_left, ubComul_zero]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [hopfPair_add_left, ubComul_add, Finsupp.sum_add_index', ih₁, ih₂]
      · intro p; simp
      · intro p c₁ c₂; ring
    | single p cx =>
      induction f using Finsupp.induction_linear with
      | zero => simp [obMul_zero_left, hopfPair_zero_right]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [obMul_add_left, hopfPair_add_right, ih₁, ih₂, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun q _ => ?_
        rw [hopfPair_add_right]; ring
      | single q₁ c₁ =>
        induction g using Finsupp.induction_linear with
        | zero => simp [obMul_zero_right, hopfPair_zero_right]
        | add g₁ g₂ ih₁ ih₂ =>
          rw [obMul_add_right, hopfPair_add_right, ih₁, ih₂, ← Finsupp.sum_add]
          refine Finsupp.sum_congr fun q _ => ?_
          rw [hopfPair_add_right]; ring
        | single q₂ c₂ =>
          rcases p with ⟨r, m⟩
          rcases q₁ with ⟨s₁, n₁⟩
          rcases q₂ with ⟨s₂, n₂⟩
          rw [obMul_single_single, hopfPair_single_single, ubComul_single]
          rw [finsupp_sum_finset_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)]
          have hss : ∀ (p : (ℤ × ℕ) × (ℤ × ℕ)) (c : K),
              (Finsupp.single p c).sum (fun p c =>
                c * hopfPair v (Finsupp.single p.1 1) (Finsupp.single (s₁, n₁) c₁) *
                  hopfPair v (Finsupp.single p.2 1) (Finsupp.single (s₂, n₂) c₂)) =
              c * hopfPair v (Finsupp.single p.1 1) (Finsupp.single (s₁, n₁) c₁) *
                hopfPair v (Finsupp.single p.2 1) (Finsupp.single (s₂, n₂) c₂) :=
            fun p c => Finsupp.sum_single_index (by ring)
          simp_rw [hss]
          by_cases hm : m = n₁ + n₂
          · subst hm
            rw [if_pos rfl]
            rw [Finset.sum_eq_single n₂]
            · simp only [Nat.add_sub_cancel, hopfPair_single_single, ite_true, one_mul]
              have hqb := qBinom_mul_qFact (v ^ 2) (n₁ + n₂) n₂ (by omega)
              have hs : n₁ + n₂ - n₂ = n₁ := by omega
              rw [hs] at hqb
              have htri : (((n₁ + n₂) * (n₁ + n₂ - 1) / 2 : ℕ) : ℤ) =
                  ((n₁ * (n₁ - 1) / 2 : ℕ) : ℤ) + ((n₂ * (n₂ - 1) / 2 : ℕ) : ℤ) +
                  (n₁ : ℤ) * (n₂ : ℤ) := by
                rw [tri_add n₁ n₂]; push_cast; ring
              have hpow : v ^ (-((n₁ : ℤ) * s₂)) *
                    v ^ (r * (s₁ + s₂) + r * ((n₁ + n₂ : ℕ) : ℤ) + (s₁ + s₂) * ((n₁ + n₂ : ℕ) : ℤ) -
                      (((n₁ + n₂) * (n₁ + n₂ - 1) / 2 : ℕ) : ℤ)) =
                  v ^ (-(2 * (n₂ : ℤ) * (n₁ : ℤ))) *
                    v ^ ((r + (n₂ : ℤ)) * s₁ + (r + (n₂ : ℤ)) * (n₁ : ℤ) + s₁ * (n₁ : ℤ) -
                      ((n₁ * (n₁ - 1) / 2 : ℕ) : ℤ)) *
                    v ^ (r * s₂ + r * (n₂ : ℤ) + s₂ * (n₂ : ℤ) - ((n₂ * (n₂ - 1) / 2 : ℕ) : ℤ)) := by
                rw [← zpow_add₀ hv0, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
                congr 1
                rw [htri]; push_cast; ring
              calc
                cx * (v ^ (-((n₁ : ℤ) * s₂)) * c₁ * c₂) *
                    v ^ (r * (s₁ + s₂) + r * ((n₁ + n₂ : ℕ) : ℤ) + (s₁ + s₂) * ((n₁ + n₂ : ℕ) : ℤ) -
                      (((n₁ + n₂) * (n₁ + n₂ - 1) / 2 : ℕ) : ℤ)) *
                    qFact (v ^ 2) (n₁ + n₂)
                  = cx * c₁ * c₂ *
                      (v ^ (-((n₁ : ℤ) * s₂)) *
                        v ^ (r * (s₁ + s₂) + r * ((n₁ + n₂ : ℕ) : ℤ) + (s₁ + s₂) * ((n₁ + n₂ : ℕ) : ℤ) -
                          (((n₁ + n₂) * (n₁ + n₂ - 1) / 2 : ℕ) : ℤ))) *
                      (qBinom (v ^ 2) (n₁ + n₂) n₂ * qFact (v ^ 2) n₂ * qFact (v ^ 2) n₁) := by
                        rw [hqb]; ring
                _ = cx * c₁ * c₂ *
                      (v ^ (-(2 * (n₂ : ℤ) * (n₁ : ℤ))) *
                        v ^ ((r + (n₂ : ℤ)) * s₁ + (r + (n₂ : ℤ)) * (n₁ : ℤ) + s₁ * (n₁ : ℤ) -
                          ((n₁ * (n₁ - 1) / 2 : ℕ) : ℤ)) *
                        v ^ (r * s₂ + r * (n₂ : ℤ) + s₂ * (n₂ : ℤ) - ((n₂ * (n₂ - 1) / 2 : ℕ) : ℤ))) *
                      (qBinom (v ^ 2) (n₁ + n₂) n₂ * qFact (v ^ 2) n₂ * qFact (v ^ 2) n₁) := by rw [hpow]
                _ = qBinom (v ^ 2) (n₁ + n₂) n₂ * v ^ (-(2 * (n₂ : ℤ) * (n₁ : ℤ))) * cx *
                      (c₁ * v ^ ((r + (n₂ : ℤ)) * s₁ + (r + (n₂ : ℤ)) * (n₁ : ℤ) + s₁ * (n₁ : ℤ) -
                        ((n₁ * (n₁ - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n₁) *
                      (c₂ * v ^ (r * s₂ + r * (n₂ : ℤ) + s₂ * (n₂ : ℤ) - ((n₂ * (n₂ - 1) / 2 : ℕ) : ℤ)) *
                        qFact (v ^ 2) n₂) := by ring
            · intro j _ hj
              rw [hopfPair_single_single, hopfPair_single_single, if_neg hj]
              ring
            · intro hnot
              exfalso; exact hnot (Finset.mem_range.mpr (by omega))
          · rw [if_neg hm]
            symm
            refine Finset.sum_eq_zero fun j hj => ?_
            have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [hopfPair_single_single, hopfPair_single_single]
            by_cases h1 : m - j = n₁
            · have h2 : j ≠ n₂ := by omega
              rw [if_neg h2]; ring
            · rw [if_neg h1]; ring
  · intro x y f
    induction x using Finsupp.induction_linear with
    | zero => simp [ubMul_zero_left, hopfPair_zero_left]
    | add x₁ x₂ ih₁ ih₂ =>
      rw [ubMul_add_left, hopfPair_add_left, ih₁, ih₂, ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun q _ => ?_
      rw [hopfPair_add_left]; ring
    | single p₁ c₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp [ubMul_zero_right, hopfPair_zero_left]
      | add y₁ y₂ ih₁ ih₂ =>
        rw [ubMul_add_right, hopfPair_add_left, ih₁, ih₂, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun q _ => ?_
        rw [hopfPair_add_left]; ring
      | single p₂ c₂ =>
        induction f using Finsupp.induction_linear with
        | zero => simp [hopfPair_zero_right, obComul_zero]
        | add f₁ f₂ ih₁ ih₂ =>
          rw [hopfPair_add_right, obComul_add, Finsupp.sum_add_index', ih₁, ih₂]
          · intro p; simp
          · intro p a₁ a₂; ring
        | single q cf =>
          rcases p₁ with ⟨r₁, m₁⟩
          rcases p₂ with ⟨r₂, m₂⟩
          rcases q with ⟨s, n⟩
          rw [ubMul_single_single, hopfPair_single_single, obComul_single]
          rw [finsupp_sum_finset_sum _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)]
          have hss : ∀ (p : (ℤ × ℕ) × (ℤ × ℕ)) (c : K),
              (Finsupp.single p c).sum (fun p c =>
                c * hopfPair v (Finsupp.single (r₁, m₁) c₁) (Finsupp.single p.1 1) *
                  hopfPair v (Finsupp.single (r₂, m₂) c₂) (Finsupp.single p.2 1)) =
              c * hopfPair v (Finsupp.single (r₁, m₁) c₁) (Finsupp.single p.1 1) *
                hopfPair v (Finsupp.single (r₂, m₂) c₂) (Finsupp.single p.2 1) :=
            fun p c => Finsupp.sum_single_index (by ring)
          simp_rw [hss]
          by_cases hn : m₁ + m₂ = n
          · subst hn
            rw [if_pos rfl]
            rw [Finset.sum_eq_single m₂]
            · simp only [Nat.add_sub_cancel, hopfPair_single_single, ite_true, mul_one]
              have hqb := qBinom_mul_qFact (v ^ 2) (m₁ + m₂) m₂ (by omega)
              have hs : m₁ + m₂ - m₂ = m₁ := by omega
              rw [hs] at hqb
              have htri : (((m₁ + m₂) * (m₁ + m₂ - 1) / 2 : ℕ) : ℤ) =
                  ((m₁ * (m₁ - 1) / 2 : ℕ) : ℤ) + ((m₂ * (m₂ - 1) / 2 : ℕ) : ℤ) +
                  (m₁ : ℤ) * (m₂ : ℤ) := by
                rw [tri_add m₁ m₂]; push_cast; ring
              have hpow : v ^ (-(2 * r₂ * (m₁ : ℤ))) *
                    v ^ ((r₁ + r₂) * s + (r₁ + r₂) * ((m₁ + m₂ : ℕ) : ℤ) + s * ((m₁ + m₂ : ℕ) : ℤ) -
                      (((m₁ + m₂) * (m₁ + m₂ - 1) / 2 : ℕ) : ℤ)) =
                  v ^ (-((m₂ : ℤ) * (m₁ : ℤ))) *
                    v ^ (r₁ * (s + (m₂ : ℤ)) + r₁ * (m₁ : ℤ) + (s + (m₂ : ℤ)) * (m₁ : ℤ) -
                      ((m₁ * (m₁ - 1) / 2 : ℕ) : ℤ)) *
                    v ^ (r₂ * (s - (m₁ : ℤ)) + r₂ * (m₂ : ℤ) + (s - (m₁ : ℤ)) * (m₂ : ℤ) -
                      ((m₂ * (m₂ - 1) / 2 : ℕ) : ℤ)) := by
                rw [← zpow_add₀ hv0, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
                congr 1
                rw [htri]; push_cast; ring
              calc
                v ^ (-(2 * r₂ * (m₁ : ℤ))) * c₁ * c₂ * cf *
                    v ^ ((r₁ + r₂) * s + (r₁ + r₂) * ((m₁ + m₂ : ℕ) : ℤ) + s * ((m₁ + m₂ : ℕ) : ℤ) -
                      (((m₁ + m₂) * (m₁ + m₂ - 1) / 2 : ℕ) : ℤ)) *
                    qFact (v ^ 2) (m₁ + m₂)
                  = c₁ * c₂ * cf *
                      (v ^ (-(2 * r₂ * (m₁ : ℤ))) *
                        v ^ ((r₁ + r₂) * s + (r₁ + r₂) * ((m₁ + m₂ : ℕ) : ℤ) + s * ((m₁ + m₂ : ℕ) : ℤ) -
                          (((m₁ + m₂) * (m₁ + m₂ - 1) / 2 : ℕ) : ℤ))) *
                      (qBinom (v ^ 2) (m₁ + m₂) m₂ * qFact (v ^ 2) m₂ * qFact (v ^ 2) m₁) := by
                        rw [hqb]; ring
                _ = c₁ * c₂ * cf *
                      (v ^ (-((m₂ : ℤ) * (m₁ : ℤ))) *
                        v ^ (r₁ * (s + (m₂ : ℤ)) + r₁ * (m₁ : ℤ) + (s + (m₂ : ℤ)) * (m₁ : ℤ) -
                          ((m₁ * (m₁ - 1) / 2 : ℕ) : ℤ)) *
                        v ^ (r₂ * (s - (m₁ : ℤ)) + r₂ * (m₂ : ℤ) + (s - (m₁ : ℤ)) * (m₂ : ℤ) -
                          ((m₂ * (m₂ - 1) / 2 : ℕ) : ℤ))) *
                      (qBinom (v ^ 2) (m₁ + m₂) m₂ * qFact (v ^ 2) m₂ * qFact (v ^ 2) m₁) := by rw [hpow]
                _ = qBinom (v ^ 2) (m₁ + m₂) m₂ * v ^ (-((m₂ : ℤ) * (m₁ : ℤ))) * cf *
                      (c₁ * v ^ (r₁ * (s + (m₂ : ℤ)) + r₁ * (m₁ : ℤ) + (s + (m₂ : ℤ)) * (m₁ : ℤ) -
                        ((m₁ * (m₁ - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) m₁) *
                      (c₂ * v ^ (r₂ * (s - (m₁ : ℤ)) + r₂ * (m₂ : ℤ) + (s - (m₁ : ℤ)) * (m₂ : ℤ) -
                        ((m₂ * (m₂ - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) m₂) := by ring
            · intro k _ hk
              rw [hopfPair_single_single, hopfPair_single_single, if_neg (Ne.symm hk)]
              ring
            · intro hnot
              exfalso; exact hnot (Finset.mem_range.mpr (by omega))
          · rw [if_neg hn]
            symm
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [hopfPair_single_single, hopfPair_single_single]
            by_cases h1 : m₁ = n - k
            · have h2 : m₂ ≠ k := by omega
              rw [if_neg h2]; ring
            · rw [if_neg h1]; ring
  · intro m n
    rw [hopfPair_single_single]
    simp

/-! ## Section 4: Part 4 — Double Nondegeneracy of the Hopf Pairing -/

private lemma laurent_eval_eq_zero_imp_zero {K : Type*} [Field K] (v : K)
    (hv0 : v ≠ 0) (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1)
    (c : ℤ →₀ K) (h : ∀ s : ℕ, c.sum (fun r a => a * (v ^ s) ^ r) = 0) :
    c = 0 := by
  classical
  by_contra hc
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
  let m : ℤ := c.support.min' hne
  have hm_mem : m ∈ c.support := Finset.min'_mem c.support hne
  have hm_le : ∀ r ∈ c.support, m ≤ r := fun r hr => Finset.min'_le c.support r hr
  let P : Polynomial K := c.sum fun r a => Polynomial.C a * Polynomial.X ^ (r - m).toNat
  have hP0 : P ≠ 0 := by
    intro hP
    have hcoeff : P.coeff 0 = 0 := by rw [hP]; simp
    have hPcoeff : P.coeff 0 = c m := by
      dsimp only [P, Finsupp.sum]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · simp
      · intro r hr hrm
        have hpos : 0 < (r - m).toNat := by
          have := hm_le r hr
          omega
        simp [Polynomial.coeff_X_pow]
        omega
      · intro hnot; exact absurd hm_mem hnot
    rw [hPcoeff] at hcoeff
    exact (Finsupp.mem_support_iff.mp hm_mem) hcoeff
  have hroot : ∀ s : ℕ, Polynomial.eval (v ^ s) P = 0 := by
    intro s
    dsimp only [P, Finsupp.sum]
    rw [Polynomial.eval_finsetSum]
    have hvs0 : v ^ s ≠ 0 := pow_ne_zero s hv0
    have hsum : ∑ r ∈ c.support, Polynomial.eval (v ^ s) (Polynomial.C (c r) * Polynomial.X ^ (r - m).toNat) =
        (v ^ s) ^ (-m) * c.sum (fun r a => a * (v ^ s) ^ r) := by
      dsimp only [Finsupp.sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hcast : ((r - m).toNat : ℤ) = r - m := Int.toNat_of_nonneg (sub_nonneg.mpr (hm_le r hr))
      rw [← zpow_natCast (v ^ s) (r - m).toNat, hcast]
      have hsub : r - m = (-m) + r := by ring
      rw [hsub, zpow_add₀ hvs0]
      ring
    rw [hsum, h s, mul_zero]
  have hinj : Function.Injective (fun s : ℕ => v ^ s) := by
    intro s₁ s₂ heq
    dsimp only at heq
    by_contra hne_s
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · have h1 : v ^ (s₂ - s₁) = 1 := by
        have hmul : v ^ s₁ * v ^ (s₂ - s₁) = v ^ s₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, heq]
        exact mul_left_cancel₀ (pow_ne_zero s₁ hv0) hmul
      exact hv (s₂ - s₁) (by omega) h1
    · have h1 : v ^ (s₁ - s₂) = 1 := by
        have hmul : v ^ s₂ * v ^ (s₁ - s₂) = v ^ s₂ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, heq.symm]
        exact mul_left_cancel₀ (pow_ne_zero s₂ hv0) hmul
      exact hv (s₁ - s₂) (by omega) h1
  let S : Finset K := (Finset.range (P.roots.card + 1)).image (fun s : ℕ => v ^ s)
  have hScard : S.card = P.roots.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hSsub : S ⊆ P.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    exact hroot s
  have hle : S.card ≤ P.roots.card :=
    (Finset.card_le_card hSsub).trans (Multiset.toFinset_card_le P.roots)
  omega

private lemma part4_nondegeneracy {K : Type} [Field K] (v : K) (hv0 : v ≠ 0)
    (hv : ∀ k : ℕ, 1 ≤ k → v ^ k ≠ 1) :
    (∀ x : ℤ × ℕ →₀ K, (∀ f : ℤ × ℕ →₀ K, hopfPair v x f = 0) → x = 0) ∧
    (∀ f : ℤ × ℕ →₀ K, (∀ x : ℤ × ℕ →₀ K, hopfPair v x f = 0) → f = 0) := by
  constructor
  · intro x hx
    by_contra hx0
    have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx0
    rcases hne with ⟨⟨r₀, n⟩, hr₀⟩
    let c : ℤ →₀ K :=
      x.sum fun p a => if p.2 = n then Finsupp.single p.1 (a * v ^ (p.1 * (n : ℤ))) else 0
    have hc_eval : ∀ s : ℕ, c.sum (fun r a => a * (v ^ s) ^ r) = 0 := by
      intro s
      have hpair : hopfPair v x (Finsupp.single (s, n) 1) =
          v ^ ((s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n *
            c.sum (fun r a => a * (v ^ s) ^ r) := by
        have hcsum : c.sum (fun r a => a * (v ^ s) ^ r) =
            x.sum (fun p a => if p.2 = n then a * v ^ (p.1 * (n : ℤ)) * (v ^ s) ^ p.1 else 0) := by
          dsimp only [c]
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by ring)]
          refine Finsupp.sum_congr fun p _ => ?_
          split_ifs
          · rw [Finsupp.sum_single_index]; simp
          · simp
        rw [hcsum]
        unfold hopfPair
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finsupp.sum_single_index (by simp)]
        split_ifs
        · have hpow : v ^ (p.1 * (s : ℤ) + p.1 * (n : ℤ) + (s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) =
              v ^ ((s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) *
                v ^ (p.1 * (n : ℤ)) * (v ^ s) ^ p.1 := by
            rw [← zpow_natCast v s, ← zpow_mul v (s : ℤ) p.1, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
            congr 1; ring
          rw [hpow]; ring
        · ring
      have h0 := hx (Finsupp.single (s, n) 1)
      rw [hpair] at h0
      have hnz : v ^ ((s : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ hv0) (qFact_ne_zero hv n)
      exact (mul_eq_zero.mp h0).resolve_left hnz
    have hc0 : c = 0 := laurent_eval_eq_zero_imp_zero v hv0 hv c hc_eval
    have hcr₀ : c r₀ = x (r₀, n) * v ^ (r₀ * (n : ℤ)) := by
      dsimp only [c, Finsupp.sum]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (r₀, n)]
      · simp
      · intro p _ hp
        split_ifs with h2
        · have h1 : p.1 ≠ r₀ := by
            intro heq
            apply hp
            exact Prod.ext heq h2
          simp [h1]
        · simp
      · intro hnot; exact absurd hr₀ hnot
    rw [hc0, Finsupp.zero_apply] at hcr₀
    have hnz : x (r₀, n) * v ^ (r₀ * (n : ℤ)) ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.mp hr₀) (zpow_ne_zero _ hv0)
    exact hnz hcr₀.symm
  · intro f hf
    by_contra hf0
    have hne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf0
    rcases hne with ⟨⟨s₀, n⟩, hs₀⟩
    let c : ℤ →₀ K :=
      f.sum fun q a => if q.2 = n then Finsupp.single q.1 (a * v ^ (q.1 * (n : ℤ))) else 0
    have hc_eval : ∀ r : ℕ, c.sum (fun s a => a * (v ^ r) ^ s) = 0 := by
      intro r
      have hpair : hopfPair v (Finsupp.single (r, n) 1) f =
          v ^ ((r : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n *
            c.sum (fun s a => a * (v ^ r) ^ s) := by
        have hcsum : c.sum (fun s a => a * (v ^ r) ^ s) =
            f.sum (fun q a => if q.2 = n then a * v ^ (q.1 * (n : ℤ)) * (v ^ r) ^ q.1 else 0) := by
          dsimp only [c]
          rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by ring)]
          refine Finsupp.sum_congr fun q _ => ?_
          split_ifs
          · rw [Finsupp.sum_single_index]; simp
          · simp
        rw [hcsum]
        unfold hopfPair
        rw [Finsupp.sum_single_index (by simp)]
        dsimp only [Finsupp.sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : q.2 = n
        · rw [if_pos hq.symm, if_pos hq, hq]
          have hpow : v ^ ((r : ℤ) * q.1 + (r : ℤ) * (n : ℤ) + q.1 * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) =
              v ^ ((r : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) *
                v ^ (q.1 * (n : ℤ)) * (v ^ r) ^ q.1 := by
            rw [← zpow_natCast v r, ← zpow_mul v (r : ℤ) q.1, ← zpow_add₀ hv0, ← zpow_add₀ hv0]
            congr 1; ring
          rw [hpow]; ring
        · rw [if_neg (Ne.symm hq), if_neg hq]; ring
      have h0 := hf (Finsupp.single (r, n) 1)
      rw [hpair] at h0
      have hnz : v ^ ((r : ℤ) * (n : ℤ) - ((n * (n - 1) / 2 : ℕ) : ℤ)) * qFact (v ^ 2) n ≠ 0 :=
        mul_ne_zero (zpow_ne_zero _ hv0) (qFact_ne_zero hv n)
      exact (mul_eq_zero.mp h0).resolve_left hnz
    have hc0 : c = 0 := laurent_eval_eq_zero_imp_zero v hv0 hv c hc_eval
    have hcs₀ : c s₀ = f (s₀, n) * v ^ (s₀ * (n : ℤ)) := by
      dsimp only [c, Finsupp.sum]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (s₀, n)]
      · simp
      · intro q _ hq
        split_ifs with h2
        · have h1 : q.1 ≠ s₀ := by
            intro heq
            apply hq
            exact Prod.ext heq h2
          simp [h1]
        · simp
      · intro hnot; exact absurd hs₀ hnot
    rw [hc0, Finsupp.zero_apply] at hcs₀
    have hnz : f (s₀, n) * v ^ (s₀ * (n : ℤ)) ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.mp hs₀) (zpow_ne_zero _ hv0)
    exact hnz hcs₀.symm

end OMA.P_mo_490589

theorem OMA.solution : type_of% @OMA.S_mo_490589.main :=
  fun {_ _} v hv0 hv =>
    ⟨OMA.P_mo_490589.part1_ringel v hv,
     OMA.P_mo_490589.part2_quantum_borel v hv0,
     OMA.P_mo_490589.part3_hopf_duality v hv0,
     OMA.P_mo_490589.part4_nondegeneracy v hv0 hv⟩
