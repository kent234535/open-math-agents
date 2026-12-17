import OMAStatements.S_mo_504078

namespace OMA.P_mo_504078

open OMA.S_mo_504078

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem fact_cast_ne_zero (n : Nat) : (fact n : ℚ) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (fact_pos n))

private theorem sumFin_zero {A : Type} [CommRing A] :
    ∀ n : Nat, sumFin n (fun _ => (0 : A)) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero n]

private theorem sumFin_congr {A : Type} [CommRing A] :
    ∀ (n : Nat) (f g : Nat → A), (∀ i, i < n → f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [sumFin_congr n f g (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumFin_add {A : Type} [CommRing A] :
    ∀ (n : Nat) (f g : Nat → A),
      sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add n f g]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumFin n g), add_assoc]

private theorem sumFin_smul {A : Type} [CommRing A] [Algebra ℚ A] (c : ℚ) :
    ∀ (n : Nat) (f : Nat → A),
      sumFin n (fun i => c • f i) = c • sumFin n f
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    simp only [sumFin, sumFin_smul c n f, smul_add]

private theorem sumFin_mul_left {A : Type} [CommRing A] (a : A) :
    ∀ (n : Nat) (f : Nat → A),
      a * sumFin n f = sumFin n (fun i => a * f i)
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    simp only [sumFin, mul_add, sumFin_mul_left a n f]

private theorem sumFin_mul_right {A : Type} [CommRing A] (b : A) :
    ∀ (n : Nat) (f : Nat → A),
      sumFin n f * b = sumFin n (fun i => f i * b)
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    simp only [sumFin, add_mul, sumFin_mul_right b n f]

private theorem sumFin_swap {A : Type} [CommRing A] :
    ∀ (m n : Nat) (f : Nat → Nat → A),
      sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by simp [sumFin, sumFin_zero]
  | m + 1, n, f => by
    simp only [sumFin, sumFin_swap m n f, sumFin_add]

private theorem sumFin_extend {A : Type} [CommRing A] (f : Nat → A) :
    ∀ {m n : Nat}, m ≤ n → (∀ i, m ≤ i → i < n → f i = 0) → sumFin n f = sumFin m f
  | m, n, hmn, hzero => by
    induction n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm
      rfl
    | succ n ih =>
      by_cases h : m = n + 1
      · subst h
        rfl
      · have hle : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hmn h)
        simp only [sumFin]
        rw [hzero n hle (Nat.lt_succ_self n), add_zero]
        exact ih hle (fun i hi1 hi2 => hzero i hi1 (Nat.lt_succ_of_lt hi2))

private theorem sumFin_shift_filter {A : Type} [CommRing A] (i : Nat) (g : Nat → A) :
    ∀ k : Nat,
      sumFin (i + k) (fun r => if i ≤ r then g (r - i) else 0) =
      sumFin k (fun j => g j)
  | 0 => by
    simp only [Nat.add_zero, sumFin]
    rw [sumFin_congr i _ (fun _ => 0) (fun r hr => if_neg (Nat.not_le.mpr hr))]
    exact sumFin_zero i
  | k + 1 => by
    rw [← Nat.add_assoc]
    simp only [sumFin]
    rw [sumFin_shift_filter i g k]
    have hle : i ≤ i + k := Nat.le_add_right i k
    rw [if_pos hle, Nat.add_sub_cancel_left]

private def polyMul {A : Type} [CommRing A] (a b : Nat → A) (m n : Nat) (r : Nat) : A :=
  sumFin (m + 1) (fun i => if i ≤ r ∧ r - i ≤ n then a i * b (r - i) else 0)

private theorem evalPoly_mul {A : Type} [CommRing A] [Algebra ℚ A]
    (a b : Nat → A) (m n : Nat) (q : ℚ) :
    evalPoly (polyMul a b m n) (m + n) q = evalPoly a m q * evalPoly b n q := by
  unfold evalPoly polyMul
  have h1 :
      sumFin (m + n + 1)
        (fun r => (q ^ r) • sumFin (m + 1)
          (fun i => if i ≤ r ∧ r - i ≤ n then a i * b (r - i) else 0)) =
      sumFin (m + 1)
        (fun i => sumFin (m + n + 1)
          (fun r => if i ≤ r ∧ r - i ≤ n then (q ^ r) • (a i * b (r - i)) else 0)) := by
    rw [← sumFin_swap]
    apply sumFin_congr
    intro r _
    rw [← sumFin_smul]
    apply sumFin_congr
    intro i _
    by_cases h : i ≤ r ∧ r - i ≤ n
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, smul_zero]
  rw [h1]
  rw [sumFin_mul_right]
  apply sumFin_congr
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp hi
  rw [sumFin_mul_left]
  have hle : i + (n + 1) ≤ m + n + 1 := by omega
  have hext :
      sumFin (m + n + 1)
        (fun r => if i ≤ r ∧ r - i ≤ n then (q ^ r) • (a i * b (r - i)) else 0) =
      sumFin (i + (n + 1))
        (fun r => if i ≤ r ∧ r - i ≤ n then (q ^ r) • (a i * b (r - i)) else 0) := by
    apply sumFin_extend _ hle
    intro r hr _
    have hnot : ¬ (i ≤ r ∧ r - i ≤ n) := by omega
    rw [if_neg hnot]
  rw [hext]
  have hdrop :
      sumFin (i + (n + 1))
        (fun r => if i ≤ r ∧ r - i ≤ n then (q ^ r) • (a i * b (r - i)) else 0) =
      sumFin (i + (n + 1))
        (fun r => if i ≤ r then (q ^ (i + (r - i))) • (a i * b (r - i)) else 0) := by
    apply sumFin_congr
    intro r hr
    by_cases hir : i ≤ r
    · have hrsub : r - i ≤ n := by omega
      rw [if_pos ⟨hir, hrsub⟩, if_pos hir, Nat.add_sub_of_le hir]
    · have hnot : ¬ (i ≤ r ∧ r - i ≤ n) := fun h => hir h.1
      rw [if_neg hnot, if_neg hir]
  rw [hdrop, sumFin_shift_filter i (fun j => (q ^ (i + j)) • (a i * b j)) (n + 1)]
  apply sumFin_congr
  intro j _
  rw [pow_add, mul_smul, smul_mul_assoc, mul_smul_comm]

private theorem polyMul_top {A : Type} [CommRing A] (a b : Nat → A) (m n : Nat) :
    polyMul a b m n (m + n) = a m * b n := by
  unfold polyMul
  simp only [sumFin]
  have hzero :
      sumFin m (fun i => if i ≤ m + n ∧ m + n - i ≤ n then a i * b (m + n - i) else 0) = 0 := by
    rw [sumFin_congr m _ (fun _ => 0)]
    · exact sumFin_zero m
    · intro i hi
      have hnot : ¬ (i ≤ m + n ∧ m + n - i ≤ n) := by omega
      rw [if_neg hnot]
  rw [hzero, zero_add]
  have hcond : m ≤ m + n ∧ m + n - m ≤ n := by omega
  rw [if_pos hcond, Nat.add_sub_cancel_left]

private def polyTrunc {A : Type} [CommRing A] (a : Nat → A) (deg : Nat) (r : Nat) : A :=
  if r ≤ deg then a r else 0

private theorem evalPoly_pad {A : Type} [CommRing A] [Algebra ℚ A]
    (a : Nat → A) {m n : Nat} (hmn : m ≤ n) (q : ℚ) :
    evalPoly (polyTrunc a m) n q = evalPoly a m q := by
  unfold evalPoly polyTrunc
  rw [sumFin_extend _ (Nat.add_le_add_right hmn 1)]
  · apply sumFin_congr
    intro r hr
    rw [if_pos (Nat.lt_succ_iff.mp hr)]
  · intro r hr _
    have hnot : ¬ r ≤ m := by omega
    rw [if_neg hnot, smul_zero]

private def powerSumCoeffs {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) (j r : Nat) : A :=
  ((fact j : ℚ) / (fact r : ℚ)) • D.alpha j r

private theorem powerSum_eq_evalPoly {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) (j : Nat) (q : ℚ) :
    powerSum D j q = evalPoly (powerSumCoeffs D j) (D.relDim + j) q := by
  unfold powerSum chernChar evalPoly powerSumCoeffs
  rw [← sumFin_smul]
  apply sumFin_congr
  intro r _
  rw [smul_smul, smul_smul]
  congr 1
  rw [mul_div_assoc', mul_div_assoc', mul_comm]

private theorem chernClass_poly_and_lead {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) :
    ∀ k : Nat,
      ∃ coeffs : Nat → A,
        (∀ q : ℚ, chernClass D k q = evalPoly coeffs (k * (D.relDim + 1)) q) ∧
        (0 < D.relDim →
          coeffs (k * (D.relDim + 1)) =
            ((1 : ℚ) / (fact k : ℚ)) •
              (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro q
        simp [chernClass, evalPoly, sumFin]
      · intro _
        simp [fact]
    | succ k =>
      have hprev : ∀ i : Nat, i ≤ k →
          ∃ c : Nat → A,
            (∀ q : ℚ, chernClass D (k - i) q = evalPoly c ((k - i) * (D.relDim + 1)) q) ∧
            (0 < D.relDim →
              c ((k - i) * (D.relDim + 1)) =
                ((1 : ℚ) / (fact (k - i) : ℚ)) •
                  (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ (k - i)) := by
        intro i _
        exact ih (k - i) (Nat.lt_succ_of_le (Nat.sub_le k i))
      have hchoice :
          ∃ f : Nat → Nat → A,
            ∀ i : Nat, i ≤ k →
              (∀ q : ℚ, chernClass D (k - i) q = evalPoly (f i) ((k - i) * (D.relDim + 1)) q) ∧
              (0 < D.relDim →
                f i ((k - i) * (D.relDim + 1)) =
                  ((1 : ℚ) / (fact (k - i) : ℚ)) •
                    (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ (k - i)) := by
        have hstep : ∀ m : Nat, m ≤ k + 1 →
            ∃ f : Nat → Nat → A,
              ∀ i : Nat, i < m →
                (∀ q : ℚ, chernClass D (k - i) q = evalPoly (f i) ((k - i) * (D.relDim + 1)) q) ∧
                (0 < D.relDim →
                  f i ((k - i) * (D.relDim + 1)) =
                    ((1 : ℚ) / (fact (k - i) : ℚ)) •
                      (((1 : ℚ) / (fact (D.relDim + 1) : ℚ)) • D.alpha 1 (D.relDim + 1)) ^ (k - i)) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact ⟨fun _ _ => 0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
          | succ m ihm =>
            intro hm
            rcases ihm (Nat.le_of_succ_le hm) with ⟨f, hf⟩
            rcases hprev m (Nat.lt_succ_iff.mp hm) with ⟨cm, hcm⟩
            refine ⟨fun i => if i = m then cm else f i, ?_⟩
            intro i hi
            by_cases him : i = m
            · subst him
              simpa using hcm
            · have hilt : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him
              simpa [him] using hf i hilt
        rcases hstep (k + 1) (Nat.le_refl _) with ⟨f, hf⟩
        exact ⟨f, fun i hi => hf i (Nat.lt_succ_of_le hi)⟩
      rcases hchoice with ⟨f, hf⟩
      let termCoeffs : Nat → Nat → A := fun i r =>
        ((-1 : ℚ) ^ i) •
          polyTrunc
            (polyMul (f i) (powerSumCoeffs D (i + 1))
              ((k - i) * (D.relDim + 1)) (D.relDim + (i + 1)))
            ((k - i) * (D.relDim + 1) + (D.relDim + (i + 1)))
            r
      let coeffs : Nat → A := fun r =>
        ((1 : ℚ) / ((k + 1 : Nat) : ℚ)) • sumFin (k + 1) (fun i => termCoeffs i r)
      refine ⟨coeffs, ?_, ?_⟩
      · intro q
        rw [chernClass]
        unfold evalPoly
        have hswap :
            sumFin ((k + 1) * (D.relDim + 1) + 1) (fun r => (q ^ r) • coeffs r) =
            ((1 : ℚ) / ((k + 1 : Nat) : ℚ)) •
              sumFin (k + 1) (fun i =>
                sumFin ((k + 1) * (D.relDim + 1) + 1) (fun r => (q ^ r) • termCoeffs i r)) := by
          calc
            sumFin ((k + 1) * (D.relDim + 1) + 1) (fun r => (q ^ r) • coeffs r)
                = sumFin ((k + 1) * (D.relDim + 1) + 1)
                    (fun r => ((1 : ℚ) / ((k + 1 : Nat) : ℚ)) •
                      sumFin (k + 1) (fun i => (q ^ r) • termCoeffs i r)) := by
                  apply sumFin_congr
                  intro r _
                  dsimp only [coeffs]
                  rw [smul_comm, ← sumFin_smul]
            _ = ((1 : ℚ) / ((k + 1 : Nat) : ℚ)) •
                  sumFin ((k + 1) * (D.relDim + 1) + 1)
                    (fun r => sumFin (k + 1) (fun i => (q ^ r) • termCoeffs i r)) := by
                  rw [sumFin_smul]
            _ = ((1 : ℚ) / ((k + 1 : Nat) : ℚ)) •
                  sumFin (k + 1) (fun i =>
                    sumFin ((k + 1) * (D.relDim + 1) + 1) (fun r => (q ^ r) • termCoeffs i r)) := by
                  rw [sumFin_swap]
        rw [hswap]
        congr 1
        apply sumFin_congr
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp hi
        have hdeg : (k - i) * (D.relDim + 1) + (D.relDim + (i + 1)) ≤ (k + 1) * (D.relDim + 1) := by
          have h1 : (k - i) * (D.relDim + 1) + i * (D.relDim + 1) = k * (D.relDim + 1) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hik]
          have h2 : i ≤ i * (D.relDim + 1) := Nat.le_mul_of_pos_right i (Nat.succ_pos D.relDim)
          have h3 : (k + 1) * (D.relDim + 1) = k * (D.relDim + 1) + (D.relDim + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hterm :
            sumFin ((k + 1) * (D.relDim + 1) + 1) (fun r => (q ^ r) • termCoeffs i r) =
            ((-1 : ℚ) ^ i) •
              evalPoly
                (polyTrunc
                  (polyMul (f i) (powerSumCoeffs D (i + 1))
                    ((k - i) * (D.relDim + 1)) (D.relDim + (i + 1)))
                  ((k - i) * (D.relDim + 1) + (D.relDim + (i + 1))))
                ((k + 1) * (D.relDim + 1)) q := by
          unfold evalPoly
          rw [← sumFin_smul]
          apply sumFin_congr
          intro r _
          dsimp only [termCoeffs]
          rw [smul_comm]
        rw [hterm, evalPoly_pad _ hdeg, evalPoly_mul, (hf i hik).1 q, powerSum_eq_evalPoly]
      · intro hd
        simp only [coeffs]
        have hsum :
            sumFin (k + 1) (fun i => termCoeffs i ((k + 1) * (D.relDim + 1))) =
            termCoeffs 0 ((k + 1) * (D.relDim + 1)) := by
          rw [sumFin_extend _ (Nat.succ_le_succ (Nat.zero_le k))]
          · simp [sumFin]
          · intro i hi1 hi2
            have hik : i ≤ k := Nat.lt_succ_iff.mp hi2
            have hlt :
                (k - i) * (D.relDim + 1) + (D.relDim + (i + 1)) < (k + 1) * (D.relDim + 1) := by
              have h1 : (k - i) * (D.relDim + 1) + i * (D.relDim + 1) = k * (D.relDim + 1) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hik]
              have h2 : i * D.relDim ≥ 1 := Nat.mul_pos hi1 hd
              have h3 : i * (D.relDim + 1) = i * D.relDim + i := by
                rw [Nat.mul_add, Nat.mul_one]
              have h4 : (k + 1) * (D.relDim + 1) = k * (D.relDim + 1) + (D.relDim + 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            simp only [termCoeffs, polyTrunc]
            rw [if_neg (Nat.not_le.mpr hlt), smul_zero]
        rw [hsum]
        have heq0 :
            (k - 0) * (D.relDim + 1) + (D.relDim + (0 + 1)) = (k + 1) * (D.relDim + 1) := by
          rw [Nat.sub_zero, Nat.add_mul, Nat.one_mul]
        simp only [termCoeffs, polyTrunc]
        rw [if_pos (Nat.le_of_eq heq0.symm)]
        rw [← heq0, polyMul_top, pow_zero, one_smul]
        rw [(hf 0 (Nat.zero_le k)).2 hd, Nat.sub_zero]
        unfold powerSumCoeffs
        have hfact1 : (fact 1 : ℚ) = 1 := by simp [fact]
        rw [hfact1]
        rw [smul_mul_assoc, smul_smul, ← pow_succ]
        congr 1
        simp only [fact, Nat.cast_mul]
        rw [one_div_mul_one_div]

private theorem chernClass_two_formula {A : Type} [CommRing A] [Algebra ℚ A]
    (D : GRRDatum A) (q : ℚ) :
    chernClass D 2 q =
      ((1 : ℚ) / 2) • (chernChar D 1 q * chernChar D 1 q) - chernChar D 2 q := by
  have hc0 : chernClass D 0 q = 1 := by rw [chernClass]
  have hc1 : chernClass D 1 q = chernChar D 1 q := by
    simp [chernClass, sumFin, powerSum, fact]
  have hp1 : powerSum D 1 q = chernChar D 1 q := by
    simp [powerSum, fact]
  have hp2 : powerSum D 2 q = (2 : ℚ) • chernChar D 2 q := by
    simp [powerSum, fact]
  have h2 :
      chernClass D 2 q =
      ((1 : ℚ) / 2) •
        (chernClass D 1 q * powerSum D 1 q + (-1 : ℚ) • (chernClass D 0 q * powerSum D 2 q)) := by
    simp [chernClass, sumFin]
  rw [h2, hc1, hc0, hp1, hp2, one_mul, smul_add, smul_smul, smul_smul]
  have hcoef : ((1 : ℚ) / 2) * (-1 : ℚ) * (2 : ℚ) = -1 := by
    rw [mul_neg_one, neg_mul, one_div_mul_cancel (by simp)]
  rw [hcoef, neg_one_smul, sub_eq_add_neg]

private theorem degree_bound_sharp :
    ∀ d k : Nat, 0 < d → 0 < k →
      ∃ D : GRRDatum ℚ, D.relDim = d ∧
        ∃ coeffs : Nat → ℚ,
          (∀ q : ℚ, chernClass D k q = evalPoly coeffs (k * (d + 1)) q) ∧
          coeffs (k * (d + 1)) ≠ 0 := by
  intro d k hd _
  let D : GRRDatum ℚ := ⟨d, fun _ _ => 1⟩
  rcases chernClass_poly_and_lead D k with ⟨coeffs, heval, hlead⟩
  refine ⟨D, rfl, coeffs, heval, ?_⟩
  rw [hlead hd]
  simp only [D, smul_eq_mul, mul_one]
  apply mul_ne_zero
  · exact one_div_ne_zero (fact_cast_ne_zero k)
  · exact pow_ne_zero k (one_div_ne_zero (fact_cast_ne_zero (d + 1)))

end OMA.P_mo_504078

theorem OMA.solution : type_of% @OMA.S_mo_504078.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ D k
    exact OMA.P_mo_504078.chernClass_poly_and_lead D k
  · intro A _ _ D q
    exact OMA.P_mo_504078.chernClass_two_formula D q
  · exact OMA.P_mo_504078.degree_bound_sharp
