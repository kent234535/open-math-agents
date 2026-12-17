import OMAStatements.S_mo_265689

/-!
# Proof of mo-265689: Endomorphism of a Jacobian

Constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of
all four parts of `OMA.S_mo_265689.main`:
1. Exact torsion-annihilation criterion on `M_n(ℤ)` using basis vectors and
   constructive integer division `F i j / m`.
2. Coprime prime-power decomposition via `Nat.gcd_mul_lcm` and `Nat.lcm_dvd`.
3. Frobenius-Verschiebung identity and quadratic integrality cancellation.
4. Explicit isogenous pair `Π₁, Π₂` over `𝔽_5` separating `ℤ[i]` from `ℤ[2i]`.
-/

namespace OMA.S_mo_265689

-- ============================================================================
-- 1. Exact Torsion-Annihilation Criterion on M_n(ℤ)
-- ============================================================================

private theorem dvd_sumFin (m : Int) :
    ∀ (n : Nat) (f : Fin n → Int), (∀ j, m ∣ f j) → m ∣ sumFin n f := by
  intro n
  induction n with
  | zero =>
      intro _ _
      exact Int.dvd_zero m
  | succ n ih =>
      intro f hf
      dsimp only [sumFin]
      exact Int.dvd_add (ih (fun j => f j.castSucc) (fun j => hf j.castSucc)) (hf (Fin.last n))

private theorem sumFin_basis :
    ∀ (n : Nat) (row : Fin n → Int) (j : Fin n),
      sumFin n (fun k => row k * (if k = j then (1 : Int) else 0)) = row j := by
  intro n
  induction n with
  | zero =>
      intro _ j
      exact Fin.elim0 j
  | succ n ih =>
      intro row j
      dsimp only [sumFin]
      cases hlast : decide (j = Fin.last n) with
      | true =>
          have hj : j = Fin.last n := of_decide_eq_true hlast
          subst hj
          have hzero : ∀ k : Fin n,
              row k.castSucc * (if k.castSucc = Fin.last n then (1 : Int) else 0) = 0 := by
            intro k
            have hne : k.castSucc ≠ Fin.last n := by
              intro heq
              have hv : k.val = n := congrArg Fin.val heq
              have hlt := k.isLt
              omega
            rw [if_neg hne, Int.mul_zero]
          have hsum0 :
              sumFin n (fun k => row k.castSucc * (if k.castSucc = Fin.last n then (1 : Int) else 0)) = 0 := by
            clear ih
            let g : Fin n → Int := fun k => row k.castSucc * (if k.castSucc = Fin.last n then (1 : Int) else 0)
            have hg : ∀ k, g k = 0 := hzero
            have aux : ∀ (m : Nat) (h : Fin m → Int), (∀ k, h k = 0) → sumFin m h = 0 := by
              intro m
              induction m with
              | zero => intro _ _; rfl
              | succ m ihm =>
                  intro h hh
                  dsimp only [sumFin]
                  rw [ihm (fun k => h k.castSucc) (fun k => hh k.castSucc), hh (Fin.last m)]
                  rfl
            exact aux n g hg
          rw [hsum0, if_pos rfl, Int.mul_one, Int.zero_add]
      | false =>
          have hne_last : j ≠ Fin.last n := of_decide_eq_false hlast
          have hj_lt : j.val < n := by
            have := j.isLt
            have hv : j.val ≠ n := by
              intro h
              apply hne_last
              exact Fin.ext h
            omega
          let j' : Fin n := ⟨j.val, hj_lt⟩
          have hj_eq : j'.castSucc = j := Fin.ext rfl
          rw [← hj_eq]
          have hne_symm : Fin.last n ≠ j'.castSucc := by
            intro heq
            have hv : n = j'.val := congrArg Fin.val heq
            have hlt := j'.isLt
            omega
          rw [if_neg hne_symm, Int.mul_zero, Int.add_zero]
          have hcongr :
              (fun k : Fin n => row k.castSucc * (if k.castSucc = j'.castSucc then (1 : Int) else 0)) =
              (fun k : Fin n => row k.castSucc * (if k = j' then (1 : Int) else 0)) := by
            funext k
            have hiff : k.castSucc = j'.castSucc ↔ k = j' := by
              constructor
              · intro h
                have hv : k.val = j'.val := congrArg (Fin.val : Fin (n + 1) → Nat) h
                exact Fin.ext hv
              · intro h
                rw [h]
            cases hdec : decide (k = j') with
            | true =>
                have hk : k = j' := of_decide_eq_true hdec
                rw [if_pos (hiff.2 hk), if_pos hk]
            | false =>
                have hk : k ≠ j' := of_decide_eq_false hdec
                have hk' : k.castSucc ≠ j'.castSucc := fun h => hk (hiff.1 h)
                rw [if_neg hk', if_neg hk]
          rw [hcongr]
          exact ih (fun k => row k.castSucc) j'

private theorem part1_torsion_criterion :
    ∀ (n m : Nat) (F : Fin n → Fin n → Int), m ≥ 1 →
      ((∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
       (∀ (v : Fin n → Int) (i : Fin n), (m : Int) ∣ matVec F v i)) ∧
      ((∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
       (∀ i j : Fin n, (m : Int) ∣ F i j)) := by
  intro n m F _
  have hentry :
      (∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
      (∀ i j : Fin n, (m : Int) ∣ F i j) := by
    constructor
    · rintro ⟨Ψ, rfl⟩ i j
      exact ⟨Ψ i j, rfl⟩
    · intro hdvd
      refine ⟨fun i j => F i j / (m : Int), ?_⟩
      funext i j
      exact Int.mul_ediv_cancel' (hdvd i j)
  refine ⟨?_, hentry⟩
  constructor
  · intro h v i
    have hdvd := hentry.1 h
    apply dvd_sumFin
    intro j
    exact Int.dvd_mul_of_dvd_left (hdvd i j)
  · intro htor
    apply hentry.2
    intro i j
    have h := htor (fun k => if k = j then (1 : Int) else 0) i
    dsimp only [matVec] at h
    rwa [sumFin_basis n (F i) j] at h

-- ============================================================================
-- 2. Coprime Prime-Power Decomposition
-- ============================================================================

private theorem int_mul_dvd_of_coprime (m1 m2 : Nat) (hcop : Nat.gcd m1 m2 = 1) (x : Int)
    (h1 : (m1 : Int) ∣ x) (h2 : (m2 : Int) ∣ x) : ((m1 * m2 : Nat) : Int) ∣ x := by
  have hn1 : m1 ∣ x.natAbs := Int.ofNat_dvd_left.mp h1
  have hn2 : m2 ∣ x.natAbs := Int.ofNat_dvd_left.mp h2
  have hlcm : Nat.lcm m1 m2 ∣ x.natAbs := Nat.lcm_dvd hn1 hn2
  have hprod : m1 * m2 = Nat.lcm m1 m2 := by
    have h := Nat.gcd_mul_lcm m1 m2
    rw [hcop, Nat.one_mul] at h
    exact h.symm
  rw [← hprod] at hlcm
  exact Int.ofNat_dvd_left.mpr hlcm

private theorem part2_coprime_decomp :
    ∀ (n m1 m2 : Nat) (F : Fin n → Fin n → Int),
      m1 ≥ 1 → m2 ≥ 1 → Nat.gcd m1 m2 = 1 →
      ((∃ Ψ, matScale ((m1 * m2 : Nat) : Int) Ψ = F) ↔
       (∃ Ψ1, matScale (m1 : Int) Ψ1 = F) ∧
       (∃ Ψ2, matScale (m2 : Int) Ψ2 = F)) := by
  intro n m1 m2 F hm1 hm2 hcop
  have hm12 : m1 * m2 ≥ 1 := Nat.mul_pos hm1 hm2
  rw [(part1_torsion_criterion n (m1 * m2) F hm12).2,
      (part1_torsion_criterion n m1 F hm1).2,
      (part1_torsion_criterion n m2 F hm2).2]
  constructor
  · intro h
    constructor
    · intro i j
      have hmul : ((m1 * m2 : Nat) : Int) = (m1 : Int) * (m2 : Int) := Int.natCast_mul m1 m2
      exact Int.dvd_trans ⟨(m2 : Int), hmul⟩ (h i j)
    · intro i j
      have hmul : ((m1 * m2 : Nat) : Int) = (m2 : Int) * (m1 : Int) := by
        rw [Int.natCast_mul, Int.mul_comm]
      exact Int.dvd_trans ⟨(m1 : Int), hmul⟩ (h i j)
  · rintro ⟨h1, h2⟩ i j
    exact int_mul_dvd_of_coprime m1 m2 hcop (F i j) (h1 i j) (h2 i j)

-- ============================================================================
-- 3. Frobenius-Verschiebung Order & Quadratic Integrality
-- ============================================================================

private theorem int_cancel_sq (m x : Int) (hm : m ≥ 1) (h : m * m * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · rcases Int.mul_eq_zero.mp h1 with h0 | h0 <;> omega
  · exact h2

private theorem part3_frob_verschiebung :
    ∀ (P : Mat2) (t q : Int),
      Mat2.add (Mat2.sub (Mat2.mul P P) (Mat2.smul t P)) (Mat2.smul q Mat2.one) = Mat2.zero →
      let V := Mat2.sub (Mat2.smul t Mat2.one) P
      Mat2.mul P V = Mat2.smul q Mat2.one ∧
      Mat2.mul V P = Mat2.smul q Mat2.one ∧
      (∀ (a m t' q' : Int) (Ψ : Mat2), m ≥ 1 →
        t - 2 * a = m * t' →
        a * a - t * a + q = m * m * q' →
        Mat2.smul m Ψ = Mat2.sub P (Mat2.smul a Mat2.one) →
        Mat2.add (Mat2.sub (Mat2.mul Ψ Ψ) (Mat2.smul t' Ψ)) (Mat2.smul q' Mat2.one) = Mat2.zero) := by
  rintro ⟨p11, p12, p21, p22⟩ t q hchar
  simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, Mat2.mk.injEq] at hchar
  rcases hchar with ⟨hc11, hc12, hc21, hc22⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_sub, Int.mul_one, Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.mul_comm p11 t]; omega
    · rw [Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.mul_sub, Int.mul_one, Int.mul_comm p12 t]; omega
    · rw [Int.mul_sub, Int.mul_one, Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.mul_comm p21 t]; omega
    · rw [Int.mul_zero, Int.zero_sub, Int.mul_neg, Int.mul_sub, Int.mul_one, Int.mul_comm p22 t]; omega
  · simp only [Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.sub_mul, Int.mul_one, Int.mul_zero, Int.zero_sub, Int.neg_mul]; omega
    · rw [Int.sub_mul, Int.mul_one, Int.mul_zero, Int.zero_sub, Int.neg_mul]; omega
    · rw [Int.mul_zero, Int.zero_sub, Int.neg_mul, Int.sub_mul, Int.mul_one]; omega
    · rw [Int.mul_zero, Int.zero_sub, Int.neg_mul, Int.sub_mul, Int.mul_one]; omega
  · rintro a m t' q' ⟨y11, y12, y21, y22⟩ hm ht' hq' hdiv
    simp only [Mat2.smul, Mat2.sub, Mat2.one, Mat2.mk.injEq] at hdiv
    rcases hdiv with ⟨hd11, hd12, hd21, hd22⟩
    have hp11 : p11 = m * y11 + a := by omega
    have hp12 : p12 = m * y12 := by omega
    have hp21 : p21 = m * y21 := by omega
    have hp22 : p22 = m * y22 + a := by omega
    have ht : t = m * t' + 2 * a := by omega
    have hq : q = m * m * q' + t * a - a * a := by omega
    simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, Mat2.mk.injEq]
    refine ⟨int_cancel_sq m _ hm ?_, int_cancel_sq m _ hm ?_,
            int_cancel_sq m _ hm ?_, int_cancel_sq m _ hm ?_⟩
    · rw [hp11, hp12, hp21, hq, ht] at hc11
      have hexp :
          (m * y11 + a) * (m * y11 + a) + m * y12 * (m * y21) -
          (m * t' + 2 * a) * (m * y11 + a) +
          (m * m * q' + (m * t' + 2 * a) * a - a * a) * 1 =
          m * m * (y11 * y11 + y12 * y21 - t' * y11 + q' * 1) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one]
        have h1 : m * y11 * (m * y11) = m * m * (y11 * y11) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y11 m, Int.mul_comm y11 m, ← Int.mul_assoc, Int.mul_assoc]
        have h2 : m * y12 * (m * y21) = m * m * (y12 * y21) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y12 m, Int.mul_comm y12 m, ← Int.mul_assoc, Int.mul_assoc]
        have h3 : m * t' * (m * y11) = m * m * (t' * y11) := by
          rw [← Int.mul_assoc, Int.mul_assoc m t' m, Int.mul_comm t' m, ← Int.mul_assoc, Int.mul_assoc]
        have h4 : m * y11 * a = a * (m * y11) := Int.mul_comm _ _
        have h5 : 2 * a * (m * y11) = a * (m * y11) + a * (m * y11) := by
          rw [Int.mul_assoc]; omega
        omega
      rw [← hexp]
      exact hc11
    · rw [hp11, hp12, hp22, ht] at hc12
      have hexp :
          (m * y11 + a) * (m * y12) + m * y12 * (m * y22 + a) -
          (m * t' + 2 * a) * (m * y12) + q * 0 =
          m * m * (y11 * y12 + y12 * y22 - t' * y12 + q' * 0) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_zero]
        have h1 : m * y11 * (m * y12) = m * m * (y11 * y12) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y11 m, Int.mul_comm y11 m, ← Int.mul_assoc, Int.mul_assoc]
        have h2 : m * y12 * (m * y22) = m * m * (y12 * y22) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y12 m, Int.mul_comm y12 m, ← Int.mul_assoc, Int.mul_assoc]
        have h3 : m * t' * (m * y12) = m * m * (t' * y12) := by
          rw [← Int.mul_assoc, Int.mul_assoc m t' m, Int.mul_comm t' m, ← Int.mul_assoc, Int.mul_assoc]
        have h4 : m * y12 * a = a * (m * y12) := Int.mul_comm _ _
        have h5 : 2 * a * (m * y12) = a * (m * y12) + a * (m * y12) := by
          rw [Int.mul_assoc]; omega
        omega
      rw [← hexp]
      exact hc12
    · rw [hp11, hp21, hp22, ht] at hc21
      have hexp :
          m * y21 * (m * y11 + a) + (m * y22 + a) * (m * y21) -
          (m * t' + 2 * a) * (m * y21) + q * 0 =
          m * m * (y21 * y11 + y22 * y21 - t' * y21 + q' * 0) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_zero]
        have h1 : m * y21 * (m * y11) = m * m * (y21 * y11) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y21 m, Int.mul_comm y21 m, ← Int.mul_assoc, Int.mul_assoc]
        have h2 : m * y22 * (m * y21) = m * m * (y22 * y21) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y22 m, Int.mul_comm y22 m, ← Int.mul_assoc, Int.mul_assoc]
        have h3 : m * t' * (m * y21) = m * m * (t' * y21) := by
          rw [← Int.mul_assoc, Int.mul_assoc m t' m, Int.mul_comm t' m, ← Int.mul_assoc, Int.mul_assoc]
        have h4 : m * y21 * a = a * (m * y21) := Int.mul_comm _ _
        have h5 : 2 * a * (m * y21) = a * (m * y21) + a * (m * y21) := by
          rw [Int.mul_assoc]; omega
        omega
      rw [← hexp]
      exact hc21
    · rw [hp12, hp21, hp22, hq, ht] at hc22
      have hexp :
          m * y21 * (m * y12) + (m * y22 + a) * (m * y22 + a) -
          (m * t' + 2 * a) * (m * y22 + a) +
          (m * m * q' + (m * t' + 2 * a) * a - a * a) * 1 =
          m * m * (y21 * y12 + y22 * y22 - t' * y22 + q' * 1) := by
        simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_one]
        have h1 : m * y21 * (m * y12) = m * m * (y21 * y12) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y21 m, Int.mul_comm y21 m, ← Int.mul_assoc, Int.mul_assoc]
        have h2 : m * y22 * (m * y22) = m * m * (y22 * y22) := by
          rw [← Int.mul_assoc, Int.mul_assoc m y22 m, Int.mul_comm y22 m, ← Int.mul_assoc, Int.mul_assoc]
        have h3 : m * t' * (m * y22) = m * m * (t' * y22) := by
          rw [← Int.mul_assoc, Int.mul_assoc m t' m, Int.mul_comm t' m, ← Int.mul_assoc, Int.mul_assoc]
        have h4 : m * y22 * a = a * (m * y22) := Int.mul_comm _ _
        have h5 : 2 * a * (m * y22) = a * (m * y22) + a * (m * y22) := by
          rw [Int.mul_assoc]; omega
        omega
      rw [← hexp]
      exact hc22

-- ============================================================================
-- 4. Explicit Isogenous Pair over 𝔽_5 (q = 5, t = 2, h(X) = (X - 1)/2)
-- ============================================================================

private theorem part4_f5_isogenous_pair :
    Mat2.add (Mat2.sub (Mat2.mul frobE1 frobE1) (Mat2.smul 2 frobE1)) (Mat2.smul 5 Mat2.one) = Mat2.zero ∧
    Mat2.add (Mat2.sub (Mat2.mul frobE2 frobE2) (Mat2.smul 2 frobE2)) (Mat2.smul 5 Mat2.one) = Mat2.zero ∧
    (∃ Ψ : Mat2, Mat2.smul 2 Ψ = Mat2.sub frobE1 Mat2.one ∧
      Mat2.mul Ψ Ψ = Mat2.smul (-1) Mat2.one) ∧
    (¬ ∃ Ψ : Mat2, Mat2.smul 2 Ψ = Mat2.sub frobE2 Mat2.one) := by
  refine ⟨rfl, rfl, ⟨⟨0, -1, 1, 0⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨y11, _, _, _⟩, h⟩
  simp only [Mat2.smul, Mat2.sub, frobE2, Mat2.one, Mat2.mk.injEq] at h
  omega

end OMA.S_mo_265689

theorem OMA.solution : type_of% @OMA.S_mo_265689.main := by
  exact ⟨OMA.S_mo_265689.part1_torsion_criterion,
         OMA.S_mo_265689.part2_coprime_decomp,
         OMA.S_mo_265689.part3_frob_verschiebung,
         OMA.S_mo_265689.part4_f5_isogenous_pair⟩
