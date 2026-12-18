import OMAStatements.S_mo_280794
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_280794

/-!
# Proof of mo-280794: Riemann's Characterization of the Gauss Hypergeometric Equation

Constructive, zero-`Classical.choice` proof of all five parts of `OMA.S_mo_280794.main`:
1. Wronskian ODE satisfaction, uniqueness, and `GL₂(K)` monodromy invariance.
2. Indicial-polynomial matching at `{0, 1, ∞}` yielding Fuchs' relation and the unique
   Riemann–Papperitz coefficients.
3. Exact Papperitz gauge reduction of Riemann's P-equation to Gauss's hypergeometric ODE.
4. Frobenius power series uniqueness of `₂F₁(a, b; c; z)`, Pochhammer closed form,
   and second Frobenius branch under `α₀ ↔ β₀`.
5. Möbius `z ↦ 1 - z` involution symmetry.
-/

private lemma part1_wronskian {K : Type*} [Field K]
    (y1 y1' y1'' y2 y2' y2'' : K) (hW : wronskian y1 y1' y2 y2' ≠ 0) :
    (y1'' + wronskianP y1 y1' y1'' y2 y2' y2'' * y1' +
        wronskianQ y1 y1' y1'' y2 y2' y2'' * y1 = 0) ∧
    (y2'' + wronskianP y1 y1' y1'' y2 y2' y2'' * y2' +
        wronskianQ y1 y1' y1'' y2 y2' y2'' * y2 = 0) ∧
    (∀ p q : K, y1'' + p * y1' + q * y1 = 0 → y2'' + p * y2' + q * y2 = 0 →
      p = wronskianP y1 y1' y1'' y2 y2' y2'' ∧ q = wronskianQ y1 y1' y1'' y2 y2' y2'') ∧
    (∀ A B C D : K, A * D - B * C ≠ 0 →
      wronskian (A * y1 + B * y2) (A * y1' + B * y2')
        (C * y1 + D * y2) (C * y1' + D * y2') =
        (A * D - B * C) * wronskian y1 y1' y2 y2' ∧
      wronskianP (A * y1 + B * y2) (A * y1' + B * y2') (A * y1'' + B * y2'')
        (C * y1 + D * y2) (C * y1' + D * y2') (C * y1'' + D * y2'') =
        wronskianP y1 y1' y1'' y2 y2' y2'' ∧
      wronskianQ (A * y1 + B * y2) (A * y1' + B * y2') (A * y1'' + B * y2'')
        (C * y1 + D * y2) (C * y1' + D * y2') (C * y1'' + D * y2'') =
        wronskianQ y1 y1' y1'' y2 y2' y2'') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold wronskianP wronskianQ
    field_simp [hW]
    unfold wronskian
    ring
  · unfold wronskianP wronskianQ
    field_simp [hW]
    unfold wronskian
    ring
  · intro p q h1 h2
    have hP : p * wronskian y1 y1' y2 y2' = -(y1 * y2'' - y1'' * y2) := by
      have hid : p * wronskian y1 y1' y2 y2' + (y1 * y2'' - y1'' * y2) =
          y1 * (y2'' + p * y2' + q * y2) - y2 * (y1'' + p * y1' + q * y1) := by
        unfold wronskian
        ring
      rw [h1, h2] at hid
      have hid0 : p * wronskian y1 y1' y2 y2' + (y1 * y2'' - y1'' * y2) = 0 := by
        simpa using hid
      exact eq_neg_of_add_eq_zero_left hid0
    have hQ : q * wronskian y1 y1' y2 y2' = y1' * y2'' - y1'' * y2' := by
      have hid : q * wronskian y1 y1' y2 y2' - (y1' * y2'' - y1'' * y2') =
          y2' * (y1'' + p * y1' + q * y1) - y1' * (y2'' + p * y2' + q * y2) := by
        unfold wronskian
        ring
      rw [h1, h2] at hid
      have hid0 : q * wronskian y1 y1' y2 y2' - (y1' * y2'' - y1'' * y2') = 0 := by
        simpa using hid
      exact sub_eq_zero.1 hid0
    constructor
    · unfold wronskianP
      exact (eq_div_iff hW).2 hP
    · unfold wronskianQ
      exact (eq_div_iff hW).2 hQ
  · intro A B C D hdet
    have hWdet : wronskian (A * y1 + B * y2) (A * y1' + B * y2')
        (C * y1 + D * y2) (C * y1' + D * y2') =
        (A * D - B * C) * wronskian y1 y1' y2 y2' := by
      unfold wronskian
      ring
    refine ⟨hWdet, ?_, ?_⟩
    · unfold wronskianP
      rw [hWdet]
      have hnum : (A * y1 + B * y2) * (C * y1'' + D * y2'') -
          (A * y1'' + B * y2'') * (C * y1 + D * y2) =
          (A * D - B * C) * (y1 * y2'' - y1'' * y2) := by ring
      rw [hnum]
      field_simp [hdet, hW]
    · unfold wronskianQ
      rw [hWdet]
      have hnum : (A * y1' + B * y2') * (C * y1'' + D * y2'') -
          (A * y1'' + B * y2'') * (C * y1' + D * y2') =
          (A * D - B * C) * (y1' * y2'' - y1'' * y2') := by ring
      rw [hnum]
      field_simp [hdet, hW]

private lemma indicial_match {K : Type*} [CommRing K] (A B α β : K)
    (h : ∀ ρ : K, indicialPoly A B ρ = (ρ - α) * (ρ - β)) :
    A = 1 - α - β ∧ B = α * β := by
  have h0 := h 0
  have h1 := h 1
  unfold indicialPoly at h0 h1
  have hB : B = α * β := by
    calc B = 0 * (0 - 1) + A * 0 + B := by ring
      _ = (0 - α) * (0 - β) := h0
      _ = α * β := by ring
  have hA : A = 1 - α - β := by
    calc A = (1 * (1 - 1) + A * 1 + B) - B := by ring
      _ = (1 - α) * (1 - β) - α * β := by rw [h1, hB]
      _ = 1 - α - β := by ring
  exact ⟨hA, hB⟩

private lemma part2_fuchs_riemann {K : Type*} [Field K] [CharZero K]
    (α0 β0 α1 β1 αi βi A0 A1 B0 B1 C : K)
    (h0 : ∀ ρ : K, indicialPoly A0 B0 ρ = (ρ - α0) * (ρ - β0))
    (h1 : ∀ ρ : K, indicialPoly A1 B1 ρ = (ρ - α1) * (ρ - β1))
    (hi : ∀ ρ : K, indicialPoly (2 - A0 - A1) (B0 + B1 + C) ρ = (ρ - αi) * (ρ - βi)) :
    α0 + β0 + α1 + β1 + αi + βi = 1 ∧
    A0 = 1 - α0 - β0 ∧ A1 = 1 - α1 - β1 ∧
    B0 = α0 * β0 ∧ B1 = α1 * β1 ∧
    C = αi * βi - α0 * β0 - α1 * β1 := by
  rcases indicial_match A0 B0 α0 β0 h0 with ⟨hA0, hB0⟩
  rcases indicial_match A1 B1 α1 β1 h1 with ⟨hA1, hB1⟩
  rcases indicial_match (2 - A0 - A1) (B0 + B1 + C) αi βi hi with ⟨hAi, hBi⟩
  have hfuchs : α0 + β0 + α1 + β1 + αi + βi = 1 := by
    rw [hA0, hA1] at hAi
    calc α0 + β0 + α1 + β1 + αi + βi
        = (2 - (1 - α0 - β0) - (1 - α1 - β1)) + αi + βi := by ring
      _ = (1 - αi - βi) + αi + βi := by rw [hAi]
      _ = 1 := by ring
  have hC : C = αi * βi - α0 * β0 - α1 * β1 := by
    calc C = (B0 + B1 + C) - B0 - B1 := by ring
      _ = αi * βi - α0 * β0 - α1 * β1 := by rw [hBi, hB0, hB1]
  exact ⟨hfuchs, hA0, hA1, hB0, hB1, hC⟩

private lemma part3_papperitz_to_gauss {K : Type*} [Field K]
    (α0 β0 α1 β1 αi βi z u u' u'' : K)
    (hfuchs : α0 + β0 + α1 + β1 + αi + βi = 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    let a := α0 + α1 + αi
    let b := α0 + α1 + βi
    let c := 1 + α0 - β0
    let ℓ := gaugeLogDeriv α0 α1 z
    let ℓ' := gaugeLogDeriv' α0 α1 z
    z * (1 - z) *
      ((u'' + 2 * ℓ * u' + (ℓ' + ℓ ^ 2) * u) +
        riemannP α0 β0 α1 β1 z * (u' + ℓ * u) +
        riemannQ α0 β0 α1 β1 αi βi z * u) =
      z * (1 - z) * u'' + (c - (a + b + 1) * z) * u' - a * b * u := by
  dsimp only
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have hαi : αi = 1 - α0 - β0 - α1 - β1 - βi := by
    calc αi = (α0 + β0 + α1 + β1 + αi + βi) - α0 - β0 - α1 - β1 - βi := by ring
      _ = 1 - α0 - β0 - α1 - β1 - βi := by rw [hfuchs]
  unfold riemannP riemannQ gaugeLogDeriv gaugeLogDeriv'
  rw [hαi]
  field_simp [hz0, hzm1]
  ring

private lemma part4_frobenius_2F1 {K : Type*} [Field K] [CharZero K] (a b c : K)
    (hc : ∀ n : ℕ, c + (n : K) ≠ 0) :
    (∀ n : ℕ, gaussOpCoeff a b c (hypCoeff a b c) n = 0) ∧
    (∀ n : ℕ, hypCoeff a b c n * pochhammer c n * ((Nat.factorial n : ℕ) : K) =
      pochhammer a n * pochhammer b n) ∧
    (∀ v : ℕ → K, (∀ n : ℕ, gaussOpCoeff a b c v n = 0) →
      ∀ n : ℕ, v n = v 0 * hypCoeff a b c n) ∧
    (∀ α0 β0 α1 _ αi βi : K,
      a = α0 + α1 + αi → b = α0 + α1 + βi → c = 1 + α0 - β0 →
      β0 + α1 + αi = a + 1 - c ∧
      β0 + α1 + βi = b + 1 - c ∧
      1 + β0 - α0 = 2 - c) := by
  have hstep : ∀ n : ℕ, gaussOpCoeff a b c (hypCoeff a b c) n = 0 := by
    intro n
    dsimp only [gaussOpCoeff]
    rw [show hypCoeff a b c (n + 1) =
        hypCoeff a b c n * ((a + (n : K)) * (b + (n : K))) /
          ((c + (n : K)) * ((n + 1 : ℕ) : K)) from rfl]
    have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hcn : c + (n : K) ≠ 0 := hc n
    field_simp [hcn, hn1]
    ring
  have hpoch : ∀ n : ℕ,
      hypCoeff a b c n * pochhammer c n * ((Nat.factorial n : ℕ) : K) =
        pochhammer a n * pochhammer b n := by
    intro n
    induction n with
    | zero =>
      simp [hypCoeff, pochhammer]
    | succ n ih =>
      simp only [hypCoeff, pochhammer, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      have hcn : c + (n : K) ≠ 0 := hc n
      calc (hypCoeff a b c n * ((a + (n : K)) * (b + (n : K))) /
              ((c + (n : K)) * ((n + 1 : ℕ) : K))) *
            (pochhammer c n * (c + (n : K))) * (((n + 1 : ℕ) : K) * ((Nat.factorial n : ℕ) : K))
          = (hypCoeff a b c n * pochhammer c n * ((Nat.factorial n : ℕ) : K)) *
              ((a + (n : K)) * (b + (n : K))) := by
            field_simp [hcn, hn1]
        _ = (pochhammer a n * pochhammer b n) * ((a + (n : K)) * (b + (n : K))) := by rw [ih]
        _ = pochhammer a n * (a + (n : K)) * (pochhammer b n * (b + (n : K))) := by ring
  have huniq : ∀ v : ℕ → K, (∀ n : ℕ, gaussOpCoeff a b c v n = 0) →
      ∀ n : ℕ, v n = v 0 * hypCoeff a b c n := by
    intro v hv n
    induction n with
    | zero =>
      simp [hypCoeff]
    | succ n ih =>
      have hvn := hv n
      unfold gaussOpCoeff at hvn
      have heq : ((n + 1 : ℕ) : K) * ((n : K) + c) * v (n + 1) =
          ((n : K) + a) * ((n : K) + b) * v n := sub_eq_zero.1 hvn
      have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      have hcn : c + (n : K) ≠ 0 := hc n
      have hnc : (n : K) + c ≠ 0 := by rw [add_comm]; exact hcn
      have hden : ((n + 1 : ℕ) : K) * ((n : K) + c) ≠ 0 := mul_ne_zero hn1 hnc
      have hmul : v (n + 1) * (((n + 1 : ℕ) : K) * ((n : K) + c)) =
          ((n : K) + a) * ((n : K) + b) * v n := by
        rw [mul_comm]; exact heq
      have hdiv : v (n + 1) = (((n : K) + a) * ((n : K) + b) * v n) /
          (((n + 1 : ℕ) : K) * ((n : K) + c)) := (eq_div_iff hden).2 hmul
      rw [hdiv, ih]
      rw [show hypCoeff a b c (n + 1) =
          hypCoeff a b c n * ((a + (n : K)) * (b + (n : K))) /
            ((c + (n : K)) * ((n + 1 : ℕ) : K)) from rfl]
      field_simp [hcn, hnc, hn1]
      ring
  have hbranch : ∀ α0 β0 α1 _ αi βi : K,
      a = α0 + α1 + αi → b = α0 + α1 + βi → c = 1 + α0 - β0 →
      β0 + α1 + αi = a + 1 - c ∧
      β0 + α1 + βi = b + 1 - c ∧
      1 + β0 - α0 = 2 - c := by
    intro α0 β0 α1 _ αi βi ha hb hc'
    subst ha hb hc'
    refine ⟨by ring, by ring, by ring⟩
  exact ⟨hstep, hpoch, huniq, hbranch⟩

private lemma part5_mobius_symmetry {K : Type*} [Field K]
    (α0 β0 α1 β1 αi βi z : K) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    -riemannP α0 β0 α1 β1 (1 - z) = riemannP α1 β1 α0 β0 z ∧
    riemannQ α0 β0 α1 β1 αi βi (1 - z) = riemannQ α1 β1 α0 β0 αi βi z := by
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have h1mz : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have h1mz1 : 1 - z - 1 ≠ 0 := by
    have heq : 1 - z - 1 = -z := by ring
    rw [heq]
    exact neg_ne_zero.2 hz0
  unfold riemannP riemannQ
  constructor
  · field_simp [hz0, hzm1, h1mz, h1mz1]
    ring
  · field_simp [hz0, hzm1, h1mz, h1mz1]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_280794.main :=
  ⟨@part1_wronskian, @part2_fuchs_riemann, @part3_papperitz_to_gauss,
    @part4_frobenius_2F1, @part5_mobius_symmetry⟩
