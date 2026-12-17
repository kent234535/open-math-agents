import OMAStatements.S_mo_464184

namespace OMA.P_mo_464184

open OMA.S_mo_464184

private theorem int_sq (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

private theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      simp only [sumFin]
      rw [sumFin_congr (fun i => h i.castSucc), h (Fin.last _)]

private theorem sumFin_zero : ∀ {n : Nat},
    sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
      simp only [sumFin, sumFin_zero, Int.add_zero]

private theorem sumFin_const : ∀ (n : Nat) (c : Int),
    sumFin (fun _ : Fin n => c) = (n : Int) * c
  | 0, c => by simp [sumFin]
  | n + 1, c => by
      simp only [sumFin, sumFin_const n c, Int.natCast_add, Int.natCast_one]
      rw [Int.add_mul, Int.one_mul]

private theorem sumFin_ite_bool : ∀ {n : Nat} (hit : Fin n → Bool),
    sumFin (fun i => if hit i then (1 : Int) else 0) = (countHit hit : Int)
  | 0, _ => rfl
  | _ + 1, hit => by
      simp only [sumFin, countHit, Int.natCast_add]
      rw [sumFin_ite_bool (fun i => hit i.castSucc)]
      cases hit (Fin.last _) <;> simp

private theorem sumFin_ite_add : ∀ {n : Nat} (f : Fin n → Int) (hit : Fin n → Bool) (c : Int),
    sumFin (fun i => if hit i then f i + c else f i) = sumFin f + (countHit hit : Int) * c
  | 0, _, _, _ => by simp [sumFin, countHit]
  | _ + 1, f, hit, c => by
      simp only [sumFin, countHit, Int.natCast_add]
      rw [sumFin_ite_add (fun i => f i.castSucc) (fun i => hit i.castSucc) c]
      cases hit (Fin.last _)
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.add_zero]
        omega
      · simp only [↓reduceIte, Int.natCast_one]
        rw [Int.add_mul, Int.one_mul]
        omega

private theorem sumStrictPairs_congr : ∀ {n : Nat} {M N : Fin n → Fin n → Int},
    (∀ i j, i.val < j.val → M i j = N i j) → sumStrictPairs M = sumStrictPairs N
  | 0, _, _, _ => rfl
  | n + 1, M, N, h => by
      simp only [sumStrictPairs]
      have h1 : sumStrictPairs (fun i j : Fin n => M i.castSucc j.castSucc) =
          sumStrictPairs (fun i j : Fin n => N i.castSucc j.castSucc) :=
        sumStrictPairs_congr (fun i j hij => h i.castSucc j.castSucc hij)
      have h2 : sumFin (fun i : Fin n => M i.castSucc (Fin.last n)) =
          sumFin (fun i : Fin n => N i.castSucc (Fin.last n)) :=
        sumFin_congr (fun i => h i.castSucc (Fin.last n) i.isLt)
      rw [h1, h2]

private theorem sumStrictPairs_zero : ∀ {n : Nat},
    sumStrictPairs (fun _ _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
      simp only [sumStrictPairs, sumStrictPairs_zero, sumFin_zero, Int.add_zero]

private theorem sumStrictPairs_ones : ∀ (n : Nat),
    2 * sumStrictPairs (fun i j : Fin n => if i = j then (0 : Int) else 1) =
      (n : Int) * ((n : Int) - 1)
  | 0 => by simp [sumStrictPairs]
  | n + 1 => by
      simp only [sumStrictPairs]
      have hsub : sumStrictPairs (fun i j : Fin n =>
          if i.castSucc = j.castSucc then (0 : Int) else 1) =
          sumStrictPairs (fun i j : Fin n => if i = j then (0 : Int) else 1) := by
        apply sumStrictPairs_congr
        intro i j hij
        have hne1 : i.castSucc ≠ j.castSucc :=
          fun h => Nat.ne_of_lt hij (congrArg (fun x : Fin (n + 1) => x.val) h)
        have hne2 : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
        simp [hne1, hne2]
      have hlast : sumFin (fun i : Fin n =>
          if i.castSucc = Fin.last n then (0 : Int) else 1) = (n : Int) := by
        have hc : sumFin (fun i : Fin n =>
            if i.castSucc = Fin.last n then (0 : Int) else 1) =
            sumFin (fun _ : Fin n => (1 : Int)) := by
          apply sumFin_congr
          intro i
          have hne : i.castSucc ≠ Fin.last n :=
            fun h => Nat.ne_of_lt i.isLt (congrArg (fun x : Fin (n + 1) => x.val) h)
          simp [hne]
        rw [hc, sumFin_const n 1, Int.mul_one]
      rw [Int.mul_add, hsub, sumStrictPairs_ones n, hlast]
      simp only [Int.natCast_add, Int.natCast_one]
      have hmul : ((n : Int) + 1) * ((n : Int) + 1 - 1) = (n : Int) * ((n : Int) - 1) + 2 * (n : Int) := by
        have h1 : (n : Int) + 1 - 1 = (n : Int) := by omega
        rw [h1, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
        omega
      omega

private theorem sumStrictPairs_hit_sub : ∀ {n : Nat} (M : Fin n → Fin n → Int) (hit : Fin n → Bool),
    2 * sumStrictPairs (fun i j => if hit i && hit j then M i j - 1 else M i j) =
      2 * sumStrictPairs M - (countHit hit : Int) * ((countHit hit : Int) - 1)
  | 0, _, _ => by simp [sumStrictPairs, countHit]
  | n + 1, M, hit => by
      simp only [sumStrictPairs, countHit, Int.natCast_add]
      rw [Int.mul_add, Int.mul_add]
      have ih := sumStrictPairs_hit_sub (fun i j : Fin n => M i.castSucc j.castSucc)
        (fun i : Fin n => hit i.castSucc)
      cases hlast : hit (Fin.last n)
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.add_zero]
        omega
      · simp only [Bool.and_true, ↓reduceIte, Int.natCast_one]
        have hcol : sumFin (fun i : Fin n =>
            if hit i.castSucc then M i.castSucc (Fin.last n) - 1 else M i.castSucc (Fin.last n)) =
            sumFin (fun i : Fin n => M i.castSucc (Fin.last n)) +
              (countHit (fun i : Fin n => hit i.castSucc) : Int) * (-1) := by
          have hc := sumFin_ite_add (fun i : Fin n => M i.castSucc (Fin.last n))
            (fun i : Fin n => hit i.castSucc) (-1)
          have hcongr : sumFin (fun i : Fin n =>
              if hit i.castSucc then M i.castSucc (Fin.last n) - 1 else M i.castSucc (Fin.last n)) =
              sumFin (fun i : Fin n =>
                if hit i.castSucc then M i.castSucc (Fin.last n) + (-1) else M i.castSucc (Fin.last n)) := by
            apply sumFin_congr
            intro i
            cases hit i.castSucc <;> simp [Int.sub_eq_add_neg]
          rw [hcongr, hc]
        let c : Int := (countHit (fun i : Fin n => hit i.castSucc) : Int)
        have hmul : (c + 1) * (c + 1 - 1) = c * (c - 1) + 2 * c := by
          have h1 : c + 1 - 1 = c := by omega
          rw [h1, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
          omega
        change (2 * sumStrictPairs fun i j : Fin n =>
            if (hit i.castSucc && hit j.castSucc) = true then M i.castSucc j.castSucc - 1 else M i.castSucc j.castSucc) +
            2 * sumFin (fun i : Fin n =>
              if hit i.castSucc = true then M i.castSucc (Fin.last n) - 1 else M i.castSucc (Fin.last n)) =
            (2 * sumStrictPairs fun i j : Fin n => M i.castSucc j.castSucc) +
            2 * sumFin (fun i : Fin n => M i.castSucc (Fin.last n)) - (c + 1) * (c + 1 - 1)
        rw [hcol, hmul]
        change (2 * sumStrictPairs fun i j : Fin n =>
            if (hit i.castSucc && hit j.castSucc) = true then M i.castSucc j.castSucc - 1 else M i.castSucc j.castSucc) =
            (2 * sumStrictPairs fun i j : Fin n => M i.castSucc j.castSucc) - c * (c - 1) at ih
        omega

private theorem elliptic_cusp_criterion (P : SncLogSurface)
    (h : isEllipticCuspCompactification P) :
    logC2 P = P.c2 ∧
    logC1Sq P = P.kSq - sumFin P.selfInt ∧
    (logBMYDeficit P = 0 ↔ 3 * P.c2 = P.kSq - sumFin P.selfInt) := by
  rcases h with ⟨hEll, hDisj⟩
  have hEulZero : sumFin (compEuler2gMinus2 P) = 0 := by
    rw [sumFin_congr hEll, sumFin_zero]
  have hPairZero : sumStrictPairs P.pairInt = 0 := by
    rw [sumStrictPairs_congr (fun i j _ => hDisj i j), sumStrictPairs_zero]
  have hC2 : logC2 P = P.c2 := by
    unfold logC2
    rw [hEulZero, hPairZero]
    omega
  have hKDotAdd : sumFin P.kDot + sumFin P.selfInt = 0 := by
    rw [← sumFin_add]
    exact hEulZero
  have hC1 : logC1Sq P = P.kSq - sumFin P.selfInt := by
    unfold logC1Sq kDotD dSq
    rw [hPairZero]
    omega
  refine ⟨hC2, hC1, ?_⟩
  unfold logBMYDeficit
  rw [hC2, hC1]
  omega

private theorem blowUpLog_formulas (P : SncLogSurface) (hit : Fin P.numComp → Bool)
    (hpair : ∀ i j, i ≠ j → hit i = true → hit j = true → 1 ≤ P.pairInt i j) :
    logC1Sq (blowUpLog P hit hpair) = logC1Sq P - ((countHit hit : Int) - 2) ^ 2 ∧
    2 * logC2 (blowUpLog P hit hpair) =
      2 * logC2 P - ((countHit hit : Int) - 1) * ((countHit hit : Int) - 2) ∧
    (countHit hit ≤ 2 →
      logBMYDeficit P ≤ logBMYDeficit (blowUpLog P hit hpair) ∧
      (logBMYDeficit (blowUpLog P hit hpair) = logBMYDeficit P ↔ countHit hit = 2)) := by
  let r : Int := (countHit hit : Int)
  have hkDot : kDotD (blowUpLog P hit hpair) = kDotD P + r - 1 := by
    unfold kDotD blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [sumFin_ite_add P.kDot hit 1, Int.mul_one]
    omega
  have hSelf : sumFin (blowUpLog P hit hpair).selfInt = sumFin P.selfInt - r - 1 := by
    unfold blowUpLog
    simp only [sumFin, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hcongr : sumFin (fun i => if hit i then P.selfInt i - 1 else P.selfInt i) =
        sumFin (fun i => if hit i then P.selfInt i + (-1) else P.selfInt i) := by
      apply sumFin_congr
      intro i
      cases hit i <;> simp [Int.sub_eq_add_neg]
    rw [hcongr, sumFin_ite_add P.selfInt hit (-1)]
    omega
  have hEul : sumFin (compEuler2gMinus2 (blowUpLog P hit hpair)) =
      sumFin (compEuler2gMinus2 P) - 2 := by
    have h1 : sumFin (compEuler2gMinus2 (blowUpLog P hit hpair)) =
        sumFin (blowUpLog P hit hpair).kDot + sumFin (blowUpLog P hit hpair).selfInt :=
      sumFin_add _ _
    have h2 : sumFin (compEuler2gMinus2 P) = sumFin P.kDot + sumFin P.selfInt :=
      sumFin_add _ _
    unfold kDotD at hkDot
    omega
  have hPairs : 2 * sumStrictPairs (blowUpLog P hit hpair).pairInt =
      2 * sumStrictPairs P.pairInt - r * (r - 1) + 2 * r := by
    unfold blowUpLog
    simp only [sumStrictPairs]
    have hsub : sumStrictPairs (fun i j : Fin P.numComp =>
        blowUpLogPairInt P hit i.castSucc j.castSucc) =
        sumStrictPairs (fun i j : Fin P.numComp =>
          if hit i && hit j then P.pairInt i j - 1 else P.pairInt i j) := by
      apply sumStrictPairs_congr
      intro i j hij
      unfold blowUpLogPairInt
      have hne : i.castSucc ≠ j.castSucc :=
        fun h => Nat.ne_of_lt hij (congrArg (fun x : Fin (P.numComp + 1) => x.val) h)
      simp only [hne, ↓reduceIte, Fin.lastCases_castSucc]
    have hcol : sumFin (fun i : Fin P.numComp =>
        blowUpLogPairInt P hit i.castSucc (Fin.last P.numComp)) = r := by
      have hcongr : sumFin (fun i : Fin P.numComp =>
          blowUpLogPairInt P hit i.castSucc (Fin.last P.numComp)) =
          sumFin (fun i : Fin P.numComp => if hit i then (1 : Int) else 0) := by
        apply sumFin_congr
        intro i
        unfold blowUpLogPairInt
        have hne : i.castSucc ≠ Fin.last P.numComp :=
          fun h => Nat.ne_of_lt i.isLt (congrArg (fun x : Fin (P.numComp + 1) => x.val) h)
        simp only [hne, ↓reduceIte, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hcongr, sumFin_ite_bool hit]
    rw [Int.mul_add, hsub, sumStrictPairs_hit_sub P.pairInt hit, hcol]
  have hC1 : logC1Sq (blowUpLog P hit hpair) = logC1Sq P - (r - 2) ^ 2 := by
    unfold logC1Sq dSq
    have hkSq : (blowUpLog P hit hpair).kSq = P.kSq - 1 := rfl
    have hsq : (r - 2) ^ 2 = r * (r - 1) - 3 * r + 4 := by
      rw [int_sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one]
      omega
    rw [hkSq, hkDot, hSelf, hPairs, hsq]
    omega
  have hC2 : 2 * logC2 (blowUpLog P hit hpair) = 2 * logC2 P - (r - 1) * (r - 2) := by
    unfold logC2
    have hc2 : (blowUpLog P hit hpair).c2 = P.c2 + 1 := rfl
    have hprod : (r - 1) * (r - 2) = r * (r - 1) - 2 * r + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [hc2, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hEul, hPairs, hprod]
    omega
  refine ⟨hC1, hC2, ?_⟩
  intro hle
  unfold logBMYDeficit
  have hcases : countHit hit = 0 ∨ countHit hit = 1 ∨ countHit hit = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hr : r = 0 := by simp [r, h0]
    rw [hr] at hC1 hC2
    have hC1' : logC1Sq (blowUpLog P hit hpair) = logC1Sq P - 4 := by
      simpa using hC1
    have hC2' : logC2 (blowUpLog P hit hpair) = logC2 P - 1 := by
      omega
    omega
  · have hr : r = 1 := by simp [r, h1]
    rw [hr] at hC1 hC2
    have hC1' : logC1Sq (blowUpLog P hit hpair) = logC1Sq P - 1 := by
      simpa using hC1
    have hC2' : logC2 (blowUpLog P hit hpair) = logC2 P := by
      omega
    omega
  · have hr : r = 2 := by simp [r, h2]
    rw [hr] at hC1 hC2
    have hC1' : logC1Sq (blowUpLog P hit hpair) = logC1Sq P := by
      simpa using hC1
    have hC2' : logC2 (blowUpLog P hit hpair) = logC2 P := by
      omega
    omega

private theorem p2Lines_classification (d : Nat) :
    logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 ∧
    2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) ∧
    2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) ∧
    (3 ≤ d → 0 ≤ logBMYDeficit (p2Lines d) ∧ (logBMYDeficit (p2Lines d) = 0 ↔ d = 3)) := by
  have hkDot : kDotD (p2Lines d) = -3 * (d : Int) := by
    unfold kDotD p2Lines
    rw [sumFin_const d (-3), Int.mul_comm]
  have hSelf : sumFin (p2Lines d).selfInt = (d : Int) := by
    unfold p2Lines
    rw [sumFin_const d 1, Int.mul_one]
  have hPairs : 2 * sumStrictPairs (p2Lines d).pairInt = (d : Int) * ((d : Int) - 1) :=
    sumStrictPairs_ones d
  have hEul : sumFin (compEuler2gMinus2 (p2Lines d)) = -2 * (d : Int) := by
    have h1 : sumFin (compEuler2gMinus2 (p2Lines d)) =
        sumFin (p2Lines d).kDot + sumFin (p2Lines d).selfInt :=
      sumFin_add _ _
    unfold kDotD at hkDot
    omega
  have hC1 : logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 := by
    unfold logC1Sq dSq
    have hkSq : (p2Lines d).kSq = 9 := rfl
    rw [hkSq, hkDot, hSelf, hPairs]
    rw [int_sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one]
    omega
  have hC2 : 2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) := by
    unfold logC2
    have hc2 : (p2Lines d).c2 = 3 := rfl
    rw [hc2, Int.mul_add, Int.mul_add, hEul, hPairs]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
    omega
  have hDef : 2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) := by
    unfold logBMYDeficit
    have h1 : 2 * (3 * logC2 (p2Lines d) - logC1Sq (p2Lines d)) =
        3 * (2 * logC2 (p2Lines d)) - 2 * logC1Sq (p2Lines d) := by omega
    rw [h1, hC2, hC1]
    rw [int_sq, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    omega
  refine ⟨hC1, hC2, hDef, ?_⟩
  intro hd
  have hprod : 0 ≤ (d : Int) * ((d : Int) - 3) :=
    Int.mul_nonneg (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  constructor
  · intro hzero
    have hmul0 : (d : Int) * ((d : Int) - 3) = 0 := by omega
    rcases Int.mul_eq_zero.mp hmul0 with hdz | hd3 <;> omega
  · intro hd3
    subst hd3
    omega

private theorem hirzebruchHolzapfel_spec :
    isEllipticCuspCompactification hirzebruchHolzapfel ∧
    logC1Sq hirzebruchHolzapfel = 3 ∧
    logC2 hirzebruchHolzapfel = 1 ∧
    logBMYDeficit hirzebruchHolzapfel = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem hirzebruchHolzapfelCover_spec (m : Nat) (hm : 1 ≤ m) :
    isEllipticCuspCompactification (hirzebruchHolzapfelCover m) ∧
    logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) ∧
    logC2 (hirzebruchHolzapfelCover m) = (m : Int) ∧
    0 < logC1Sq (hirzebruchHolzapfelCover m) ∧
    logBMYDeficit (hirzebruchHolzapfelCover m) = 0 := by
  have hEll : isEllipticCuspCompactification (hirzebruchHolzapfelCover m) := by
    refine ⟨?_, ?_⟩
    · intro i; rfl
    · intro i j; rfl
  have hCrit := elliptic_cusp_criterion (hirzebruchHolzapfelCover m) hEll
  have hSelf : sumFin (hirzebruchHolzapfelCover m).selfInt = -4 * (m : Int) := by
    unfold hirzebruchHolzapfelCover
    rw [sumFin_const (4 * m) (-1)]
    simp only [Int.natCast_mul]
    omega
  have hC1 : logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) := by
    have h1 := hCrit.2.1
    have hkSq : (hirzebruchHolzapfelCover m).kSq = -(m : Int) := rfl
    rw [hkSq, hSelf] at h1
    omega
  have hC2 : logC2 (hirzebruchHolzapfelCover m) = (m : Int) := hCrit.1
  have hDef : logBMYDeficit (hirzebruchHolzapfelCover m) = 0 := by
    unfold logBMYDeficit
    rw [hC1, hC2]
    omega
  exact ⟨hEll, hC1, hC2, by omega, hDef⟩

private theorem hirzebruchA3_spec :
    logC1Sq hirzebruchA3 = 5 ∧
    logC2 hirzebruchA3 = 2 ∧
    logBMYDeficit hirzebruchA3 = 1 := by
  refine ⟨by decide, by decide, by decide⟩

end OMA.P_mo_464184

theorem OMA.solution : type_of% @OMA.S_mo_464184.main :=
  ⟨OMA.P_mo_464184.elliptic_cusp_criterion,
   OMA.P_mo_464184.blowUpLog_formulas,
   OMA.P_mo_464184.p2Lines_classification,
   ⟨OMA.P_mo_464184.hirzebruchHolzapfel_spec.1,
    OMA.P_mo_464184.hirzebruchHolzapfel_spec.2.1,
    OMA.P_mo_464184.hirzebruchHolzapfel_spec.2.2.1,
    OMA.P_mo_464184.hirzebruchHolzapfel_spec.2.2.2,
    OMA.P_mo_464184.hirzebruchHolzapfelCover_spec⟩,
   OMA.P_mo_464184.hirzebruchA3_spec⟩
