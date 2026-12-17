import OMAStatements.S_mo_173626

open OMA.S_mo_173626

private lemma mul_max_left_nat (c a b : Nat) : c * max a b = max (c * a) (c * b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left c h)]
  · have h' : b ≤ a := by omega
    rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left c h')]

private lemma weierstrass_scaling (A B u : Int) :
    weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
    naiveHeight (u ^ 4 * A) (u ^ 6 * B) = u.natAbs ^ 12 * naiveHeight A B := by
  constructor
  · dsimp [weierstrassDisc]
    ring
  · dsimp [naiveHeight]
    rw [mul_max_left_nat]
    have hA : 4 * (u ^ 4 * A).natAbs ^ 3 = u.natAbs ^ 12 * (4 * A.natAbs ^ 3) := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      ring
    have hB : 27 * (u ^ 6 * B).natAbs ^ 2 = u.natAbs ^ 12 * (27 * B.natAbs ^ 2) := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      ring
    rw [hA, hB]

private def findFactor (A B : Int) : Nat → Option Nat
  | 0 => none
  | 1 => none
  | k + 2 =>
    let u := k + 2
    if A % ((u : Int) ^ 4) == 0 && B % ((u : Int) ^ 6) == 0 then
      some u
    else
      findFactor A B (k + 1)

private lemma dvd_of_mod_eq_zero {d x : Int} (h : x % d = 0) : d ∣ x :=
  Int.dvd_of_emod_eq_zero h

private lemma findFactor_some {A B : Int} : ∀ {k u : Nat},
    findFactor A B k = some u →
    2 ≤ u ∧ ((u : Int) ^ 4 ∣ A) ∧ ((u : Int) ^ 6 ∣ B)
  | 0, _, h => by simp [findFactor] at h
  | 1, _, h => by simp [findFactor] at h
  | k + 2, u, h => by
    dsimp [findFactor] at h
    split at h
    · rename_i hc
      have hu : u = k + 2 := (Option.some.inj h).symm
      subst hu
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨by omega, dvd_of_mod_eq_zero hc.1, dvd_of_mod_eq_zero hc.2⟩
    · exact findFactor_some h

private lemma findFactor_none {A B : Int} : ∀ {k : Nat},
    findFactor A B k = none →
    ∀ u : Nat, 2 ≤ u → u ≤ k → ¬(((u : Int) ^ 4 ∣ A) ∧ ((u : Int) ^ 6 ∣ B))
  | 0, _, u, hu, hle => by omega
  | 1, _, u, hu, hle => by omega
  | k + 2, h, u, hu, hle => by
    dsimp [findFactor] at h
    split at h
    · simp at h
    · rename_i hc
      by_cases heq : u = k + 2
      · subst heq
        intro hdvd
        have h1 : A % (((k + 2 : Nat) : Int) ^ 4) = 0 := Int.emod_eq_zero_of_dvd hdvd.1
        have h2 : B % (((k + 2 : Nat) : Int) ^ 6) = 0 := Int.emod_eq_zero_of_dvd hdvd.2
        apply hc
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨h1, h2⟩
      · exact findFactor_none h u hu (by omega)

private lemma nat_le_pow4 (u : Nat) : u ≤ u ^ 4 := by
  cases u with
  | zero => simp
  | succ m =>
    have h1 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (by omega)
    calc m + 1 = (m + 1) * 1 := by ring
      _ ≤ (m + 1) * (m + 1) ^ 3 := Nat.mul_le_mul_left (m + 1) h1
      _ = (m + 1) ^ 4 := by ring

private lemma nat_le_pow6 (u : Nat) : u ≤ u ^ 6 := by
  cases u with
  | zero => simp
  | succ m =>
    have h1 : 1 ≤ (m + 1) ^ 5 := Nat.one_le_pow 5 (m + 1) (by omega)
    calc m + 1 = (m + 1) * 1 := by ring
      _ ≤ (m + 1) * (m + 1) ^ 5 := Nat.mul_le_mul_left (m + 1) h1
      _ = (m + 1) ^ 6 := by ring

private lemma factor_le_sum {A B : Int} {u : Nat} (hdisc : weierstrassDisc A B ≠ 0)
    (h4 : (u : Int) ^ 4 ∣ A) (h6 : (u : Int) ^ 6 ∣ B) :
    u ≤ A.natAbs + B.natAbs := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := by
      intro hB0
      apply hdisc
      simp [weierstrassDisc, hA, hB0]
    rcases h6 with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro hq0'
      apply hB
      simp [hq, hq0']
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
    have hBn : B.natAbs = u ^ 6 * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hu6 : u ≤ u ^ 6 := nat_le_pow6 u
    have hle : u ^ 6 ≤ u ^ 6 * q.natAbs := by
      calc u ^ 6 = u ^ 6 * 1 := by ring
        _ ≤ u ^ 6 * q.natAbs := Nat.mul_le_mul_left (u ^ 6) hq1
    omega
  · rcases h4 with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      intro hq0'
      apply hA
      simp [hq, hq0']
    have hq1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq0
    have hAn : A.natAbs = u ^ 4 * q.natAbs := by
      rw [hq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hu4 : u ≤ u ^ 4 := nat_le_pow4 u
    have hle : u ^ 4 ≤ u ^ 4 * q.natAbs := by
      calc u ^ 4 = u ^ 4 * 1 := by ring
        _ ≤ u ^ 4 * q.natAbs := Nat.mul_le_mul_left (u ^ 4) hq1
    omega

private lemma minimal_reduction_aux : ∀ n : Nat, ∀ A B : Int,
    A.natAbs + B.natAbs ≤ n →
    weierstrassDisc A B ≠ 0 →
    ∃ u : Nat, ∃ A0 B0 : Int,
      1 ≤ u ∧
      A = (u : Int) ^ 4 * A0 ∧
      B = (u : Int) ^ 6 * B0 ∧
      weierstrassDisc A0 B0 ≠ 0 ∧
      IsMinimalShort A0 B0 ∧
      naiveHeight A0 B0 ≤ naiveHeight A B
  | 0, A, B, hle, hdisc => by
    have hA : A = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hB : B = 0 := Int.natAbs_eq_zero.mp (by omega)
    exfalso
    apply hdisc
    simp [weierstrassDisc, hA, hB]
  | n + 1, A, B, hle, hdisc => by
    cases hfind : findFactor A B (A.natAbs + B.natAbs) with
    | none =>
      refine ⟨1, A, B, by omega, by simp, by simp, hdisc, ?_, le_rfl⟩
      intro u hu hdvd
      have hule : u ≤ A.natAbs + B.natAbs := factor_le_sum hdisc hdvd.1 hdvd.2
      exact findFactor_none hfind u hu hule hdvd
    | some u =>
      have ⟨hu2, h4, h6⟩ := findFactor_some hfind
      rcases h4 with ⟨A', hA'⟩
      rcases h6 with ⟨B', hB'⟩
      have hsc := weierstrass_scaling A' B' (u : Int)
      have hdisc' : weierstrassDisc A' B' ≠ 0 := by
        intro h0
        apply hdisc
        rw [hA', hB', hsc.1, h0, mul_zero]
      have hA_abs : A.natAbs = u ^ 4 * A'.natAbs := by
        rw [hA', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hB_abs : B.natAbs = u ^ 6 * B'.natAbs := by
        rw [hB', Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hu4 : 2 ≤ u ^ 4 := by
        have h2 : 2 ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hu2 4
        omega
      have hu6 : 2 ≤ u ^ 6 := by
        have h2 : 2 ^ 6 ≤ u ^ 6 := Nat.pow_le_pow_left hu2 6
        omega
      have hpos : 0 < A'.natAbs + B'.natAbs := by
        by_contra h0
        have hA0 : A' = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hB0 : B' = 0 := Int.natAbs_eq_zero.mp (by omega)
        apply hdisc'
        simp [weierstrassDisc, hA0, hB0]
      have hlt : A'.natAbs + B'.natAbs < A.natAbs + B.natAbs := by
        have h1 : 2 * A'.natAbs ≤ u ^ 4 * A'.natAbs := Nat.mul_le_mul_right A'.natAbs hu4
        have h2 : 2 * B'.natAbs ≤ u ^ 6 * B'.natAbs := Nat.mul_le_mul_right B'.natAbs hu6
        omega
      have ⟨v, A0, B0, hv1, hA0, hB0, hdisc0, hmin0, hh0⟩ :=
        minimal_reduction_aux n A' B' (by omega) hdisc'
      have huv1 : 1 ≤ u * v := by
        have hu1 : 1 ≤ u := by omega
        exact Nat.mul_le_mul hu1 hv1
      refine ⟨u * v, A0, B0, huv1, ?_, ?_, hdisc0, hmin0, ?_⟩
      · rw [hA', hA0]
        push_cast
        ring
      · rw [hB', hB0]
        push_cast
        ring
      · have hh1 : naiveHeight A' B' ≤ naiveHeight A B := by
          rw [hA', hB', hsc.2, Int.natAbs_natCast]
          have hu12 : 1 ≤ u ^ 12 := Nat.one_le_pow 12 u (by omega)
          calc naiveHeight A' B' = 1 * naiveHeight A' B' := by ring
            _ ≤ u ^ 12 * naiveHeight A' B' := Nat.mul_le_mul_right (naiveHeight A' B') hu12
        exact le_trans hh0 hh1

private lemma singular_locus (t : Int) :
    weierstrassDisc (-3 * t ^ 2) (2 * t ^ 3) = 0 ∧
    naiveHeight (-3 * t ^ 2) (2 * t ^ 3) = 108 * t.natAbs ^ 6 := by
  constructor
  · dsimp [weierstrassDisc]
    ring
  · dsimp [naiveHeight]
    have h1 : 4 * (-3 * t ^ 2).natAbs ^ 3 = 108 * t.natAbs ^ 6 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      change 4 * (3 * t.natAbs ^ 2) ^ 3 = 108 * t.natAbs ^ 6
      ring
    have h2 : 27 * (2 * t ^ 3).natAbs ^ 2 = 108 * t.natAbs ^ 6 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      change 27 * (2 * t.natAbs ^ 3) ^ 2 = 108 * t.natAbs ^ 6
      ring
    rw [h1, h2, Nat.max_self]

private lemma markov_tail (p : Nat) (hp : 2 ≤ p) (k : Nat) :
    ∀ S : List (Nat × Nat), p ^ k * countGe k S ≤ selmerMoment p S
  | [] => by simp [countGe, selmerMoment]
  | (ra, _) :: rest => by
    have ih := markov_tail p hp k rest
    dsimp [countGe, selmerMoment]
    by_cases hk : k ≤ ra
    · simp only [hk, ↓reduceIte]
      have hpow : p ^ k ≤ p ^ ra := Nat.pow_le_pow_right (by omega) hk
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add hpow ih
    · simp only [hk, ↓reduceIte, Nat.zero_add]
      exact le_trans ih (Nat.le_add_left _ _)

private lemma low_rank_uncond (p : Nat) (hp : 2 ≤ p) :
    ∀ S : List (Nat × Nat), (p ^ 2 - 1) * countGe 2 S + S.length ≤ selmerMoment p S
  | [] => by simp [countGe, selmerMoment]
  | (ra, _) :: rest => by
    have ih := low_rank_uncond p hp rest
    dsimp [countGe, selmerMoment]
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
    by_cases hk : 2 ≤ ra
    · simp only [hk, ↓reduceIte]
      have hpow : p ^ 2 ≤ p ^ ra := Nat.pow_le_pow_right (by omega) hk
      have hstep : (p ^ 2 - 1) * (1 + countGe 2 rest) + (rest.length + 1) =
          p ^ 2 + ((p ^ 2 - 1) * countGe 2 rest + rest.length) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hstep]
      exact Nat.add_le_add hpow ih
    · simp only [hk, ↓reduceIte, Nat.zero_add]
      have h1 : 1 ≤ p ^ ra := Nat.one_le_pow ra p (by omega)
      omega

private lemma selmer_parity_eq_bound (p r : Nat) (hp : 2 ≤ p) (hr : 2 ≤ r) :
    ∀ S : List (Nat × Nat),
      countParity 0 S + p * countParity 1 S + (p ^ r - p ^ (r % 2)) * countEq r S ≤
      selmerMoment p S
  | [] => by simp [countParity, countEq, selmerMoment]
  | (ra, ran) :: rest => by
    have ih := selmer_parity_eq_bound p r hp hr rest
    dsimp [countParity, countEq, selmerMoment]
    have hrmod_le : r % 2 ≤ r := by omega
    have hpow_mod : p ^ (r % 2) ≤ p ^ r := Nat.pow_le_pow_right (by omega) hrmod_le
    by_cases heq : ra = r ∧ ran = r
    · rcases heq with ⟨hra, hran⟩
      rw [hra, hran]
      by_cases hpar : r % 2 = 0
      · simp only [hpar, Nat.pow_zero] at ih hpow_mod
        simp only [and_self, hpar, ↓reduceIte, Nat.zero_ne_one, Nat.zero_add, Nat.pow_zero]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · have hpar1 : r % 2 = 1 := by omega
        simp only [hpar1, Nat.pow_one] at ih hpow_mod
        simp only [and_self, hpar1, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add, Nat.pow_one]
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        omega
    · simp only [heq, ↓reduceIte, Nat.zero_add]
      by_cases hpar : ra % 2 = 0
      · simp only [hpar, ↓reduceIte, Nat.zero_ne_one, Nat.zero_add]
        have h1 : 1 ≤ p ^ ra := Nat.one_le_pow ra p (by omega)
        omega
      · have hpar1 : ra % 2 = 1 := by omega
        have hra1 : 1 ≤ ra := by omega
        simp only [hpar1, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add]
        have hp1 : p ≤ p ^ ra := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < p) hra1
        rw [Nat.mul_add, Nat.mul_one]
        omega

private lemma sq_ge_add_two (p : Nat) (hp : 2 ≤ p) : p + 2 ≤ p ^ 2 := by
  have h1 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
  have hsq : p ^ 2 = p * p := by ring
  omega

private lemma selmer_parity_ge2_bound (p : Nat) (hp : 2 ≤ p) :
    ∀ S : List (Nat × Nat),
      countParity 0 S + p * countParity 1 S + (p ^ 2 - 1) * countGe 2 S ≤
      selmerMoment p S
  | [] => by simp [countParity, countGe, selmerMoment]
  | (ra, _) :: rest => by
    have ih := selmer_parity_ge2_bound p hp rest
    dsimp [countParity, countGe, selmerMoment]
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
    by_cases hk : 2 ≤ ra
    · simp only [hk, ↓reduceIte]
      by_cases hpar : ra % 2 = 0
      · simp only [hpar, ↓reduceIte, Nat.zero_ne_one, Nat.zero_add]
        have hpow : p ^ 2 ≤ p ^ ra := Nat.pow_le_pow_right (by omega) hk
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · have hpar1 : ra % 2 = 1 := by omega
        have hra3 : 3 ≤ ra := by omega
        simp only [hpar1, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add]
        have hpow3 : p ^ 3 ≤ p ^ ra := Nat.pow_le_pow_right (by omega) hra3
        have hp3_ge : p + (p ^ 2 - 1) ≤ p ^ 3 := by
          have h2 : p + 1 ≤ p ^ 2 := by
            have := sq_ge_add_two p hp; omega
          have h1 : p ^ 2 + p ≤ p ^ 3 := by
            calc p ^ 2 + p = p * (p + 1) := by ring
              _ ≤ p * p ^ 2 := Nat.mul_le_mul_left p h2
              _ = p ^ 3 := by ring
          omega
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
        omega
    · simp only [hk, ↓reduceIte, Nat.zero_add]
      by_cases hpar : ra % 2 = 0
      · simp only [hpar, ↓reduceIte, Nat.zero_ne_one, Nat.zero_add]
        have h1 : 1 ≤ p ^ ra := Nat.one_le_pow ra p (by omega)
        omega
      · have hpar1 : ra % 2 = 1 := by omega
        have hra1 : 1 ≤ ra := by omega
        simp only [hpar1, ↓reduceIte, Nat.one_ne_zero, Nat.zero_add]
        have hp1 : p ≤ p ^ ra := by
          simpa using Nat.pow_le_pow_right (by omega : 0 < p) hra1
        rw [Nat.mul_add, Nat.mul_one]
        omega

private lemma countEq_append (r : Nat) : ∀ S1 S2 : List (Nat × Nat),
    countEq r (S1 ++ S2) = countEq r S1 + countEq r S2
  | [], _ => by simp [countEq]
  | (ra, ran) :: rest, S2 => by
    simp only [List.cons_append, countEq, countEq_append r rest S2, Nat.add_assoc]

private lemma countParity_append (b : Nat) : ∀ S1 S2 : List (Nat × Nat),
    countParity b (S1 ++ S2) = countParity b S1 + countParity b S2
  | [], _ => by simp [countParity]
  | (ra, ran) :: rest, S2 => by
    simp only [List.cons_append, countParity, countParity_append b rest S2, Nat.add_assoc]

private lemma selmerMoment_append (p : Nat) : ∀ S1 S2 : List (Nat × Nat),
    selmerMoment p (S1 ++ S2) = selmerMoment p S1 + selmerMoment p S2
  | [], _ => by simp [selmerMoment]
  | (ra, ran) :: rest, S2 => by
    simp only [List.cons_append, selmerMoment, selmerMoment_append p rest S2, Nat.add_assoc]

private lemma countEq_replicate (r a : Nat) : ∀ n : Nat,
    countEq r (List.replicate n (a, a)) = if a = r then n else 0
  | 0 => by simp [countEq]
  | n + 1 => by
    simp only [List.replicate_succ, countEq, countEq_replicate r a n, and_self]
    by_cases h : a = r <;> simp [h, Nat.add_comm]

private lemma countParity_replicate (b a : Nat) : ∀ n : Nat,
    countParity b (List.replicate n (a, a)) = if a % 2 = b then n else 0
  | 0 => by simp [countParity]
  | n + 1 => by
    simp only [List.replicate_succ, countParity, countParity_replicate b a n]
    by_cases h : a % 2 = b <;> simp [h, Nat.add_comm]

private lemma selmerMoment_replicate (p a : Nat) : ∀ n : Nat,
    selmerMoment p (List.replicate n (a, a)) = n * p ^ a
  | 0 => by simp [selmerMoment]
  | n + 1 => by
    simp only [List.replicate_succ, selmerMoment, selmerMoment_replicate p a n]
    ring

private def mkSample (r c_r c_same c_opp : Nat) : List (Nat × Nat) :=
  List.replicate c_r (r, r) ++
  List.replicate c_same (r % 2, r % 2) ++
  List.replicate c_opp (1 - r % 2, 1 - r % 2)

private lemma mkSample_props (r c_r c_same c_opp : Nat) (hr : 2 ≤ r) (p : Nat) :
    (mkSample r c_r c_same c_opp).length = c_r + c_same + c_opp ∧
    countEq r (mkSample r c_r c_same c_opp) = c_r ∧
    countParity 0 (mkSample r c_r c_same c_opp) = (if r % 2 = 0 then c_r + c_same else c_opp) ∧
    countParity 1 (mkSample r c_r c_same c_opp) = (if r % 2 = 0 then c_opp else c_r + c_same) ∧
    selmerMoment p (mkSample r c_r c_same c_opp) =
      c_r * p ^ r + c_same * p ^ (r % 2) + c_opp * p ^ (1 - r % 2) := by
  dsimp [mkSample]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [List.length_append, List.length_replicate, Nat.add_assoc]
  · rw [countEq_append, countEq_append, countEq_replicate, countEq_replicate, countEq_replicate]
    have h1 : r % 2 ≠ r := by omega
    have h2 : 1 - r % 2 ≠ r := by omega
    simp [h1, h2]
  · rw [countParity_append, countParity_append, countParity_replicate, countParity_replicate,
      countParity_replicate]
    by_cases hpar : r % 2 = 0
    · simp [hpar]
    · have hpar1 : r % 2 = 1 := by omega
      simp [hpar1]
  · rw [countParity_append, countParity_append, countParity_replicate, countParity_replicate,
      countParity_replicate]
    by_cases hpar : r % 2 = 0
    · simp [hpar]
    · have hpar1 : r % 2 = 1 := by omega
      simp [hpar1]
  · rw [selmerMoment_append, selmerMoment_append, selmerMoment_replicate, selmerMoment_replicate,
      selmerMoment_replicate]

private lemma diff_ge_succ (p r : Nat) (hp : 2 ≤ p) (hr : 2 ≤ r) :
    p + 1 ≤ p ^ r - p ^ (r % 2) := by
  by_cases hpar : r % 2 = 0
  · rw [hpar, Nat.pow_zero]
    have hpow : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
    have h2 : p + 2 ≤ p ^ 2 := sq_ge_add_two p hp
    omega
  · have hpar1 : r % 2 = 1 := by omega
    have hr3 : 3 ≤ r := by omega
    rw [hpar1, Nat.pow_one]
    have hpow : p ^ 3 ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr3
    have hsq : 4 ≤ p ^ 2 := by
      have := sq_ge_add_two p hp; omega
    have h3 : 4 * p ≤ p ^ 3 := by
      calc 4 * p = p * 4 := by ring
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_left p hsq
        _ = p ^ 3 := by ring
    omega

private lemma mem_pow_le_sum (r : Nat) : ∀ P : List Nat, ∀ p ∈ P,
    p ^ r ≤ (P.map (fun q => q ^ r)).sum
  | [], _, hp => by simp at hp
  | q :: rest, p, hp => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact le_trans (mem_pow_le_sum r rest p hmem) (Nat.le_add_left _ _)

private lemma lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hstep : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

theorem OMA.solution : type_of% @OMA.S_mo_173626.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact weierstrass_scaling
  · intro A B hdisc
    exact minimal_reduction_aux (A.natAbs + B.natAbs) A B le_rfl hdisc
  · exact singular_locus
  · intro p hp S
    exact ⟨fun k => markov_tail p hp k S, low_rank_uncond p hp S⟩
  · intro p r hp hr S hpar0 hpar1 hsel
    have hb1 := selmer_parity_eq_bound p r hp hr S
    have hb2 := selmer_parity_ge2_bound p hp S
    constructor
    · have hmul : 2 * (countParity 0 S + p * countParity 1 S + (p ^ r - p ^ (r % 2)) * countEq r S) ≤
          2 * selmerMoment p S := Nat.mul_le_mul_left 2 hb1
      have h2sel : 2 * selmerMoment p S ≤ 2 * ((p + 1) * S.length) := Nat.mul_le_mul_left 2 hsel
      have hlin : 2 * (countParity 0 S + p * countParity 1 S) = (p + 1) * S.length := by
        calc 2 * (countParity 0 S + p * countParity 1 S)
            = 2 * countParity 0 S + p * (2 * countParity 1 S) := by ring
          _ = S.length + p * S.length := by rw [hpar0, hpar1]
          _ = (p + 1) * S.length := by ring
      have hdecomp : 2 * (countParity 0 S + p * countParity 1 S + (p ^ r - p ^ (r % 2)) * countEq r S) =
          (p + 1) * S.length + 2 * (p ^ r - p ^ (r % 2)) * countEq r S := by
        rw [Nat.mul_add, hlin, Nat.mul_assoc]
      omega
    · have hmul : 2 * (countParity 0 S + p * countParity 1 S + (p ^ 2 - 1) * countGe 2 S) ≤
          2 * selmerMoment p S := Nat.mul_le_mul_left 2 hb2
      have h2sel : 2 * selmerMoment p S ≤ 2 * ((p + 1) * S.length) := Nat.mul_le_mul_left 2 hsel
      have hlin : 2 * (countParity 0 S + p * countParity 1 S) = (p + 1) * S.length := by
        calc 2 * (countParity 0 S + p * countParity 1 S)
            = 2 * countParity 0 S + p * (2 * countParity 1 S) := by ring
          _ = S.length + p * S.length := by rw [hpar0, hpar1]
          _ = (p + 1) * S.length := by ring
      have hdecomp : 2 * (countParity 0 S + p * countParity 1 S + (p ^ 2 - 1) * countGe 2 S) =
          (p + 1) * S.length + 2 * (p ^ 2 - 1) * countGe 2 S := by
        rw [Nat.mul_add, hlin, Nat.mul_assoc]
      omega
  · intro p r hp hr
    set M := p ^ r - p ^ (r % 2)
    have hM : p + 1 ≤ M := diff_ge_succ p r hp hr
    have hpow_le : p ^ (r % 2) ≤ p ^ r := Nat.pow_le_pow_right (by omega) (by omega : r % 2 ≤ r)
    refine ⟨mkSample r (p + 1) (M - (p + 1)) M, ?_⟩
    have ⟨hlen, heq, hp0, hp1, hsel⟩ := mkSample_props r (p + 1) (M - (p + 1)) M hr p
    have hsumM : p + 1 + (M - (p + 1)) = M := by omega
    have hlen2 : (mkSample r (p + 1) (M - (p + 1)) M).length = 2 * M := by omega
    have hp0' : countParity 0 (mkSample r (p + 1) (M - (p + 1)) M) = M := by
      rw [hp0]; rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar <;> simp [hpar, hsumM]
    have hp1' : countParity 1 (mkSample r (p + 1) (M - (p + 1)) M) = M := by
      rw [hp1]; rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar <;> simp [hpar, hsumM]
    have hpow_sum : p ^ (r % 2) + p ^ (1 - r % 2) = p + 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
      · simp [hpar, Nat.add_comm]
      · simp [hpar]
    have hsel_eq : selmerMoment p (mkSample r (p + 1) (M - (p + 1)) M) = (p + 1) * (2 * M) := by
      rw [hsel]
      have hpr : p ^ r = M + p ^ (r % 2) := by omega
      calc (p + 1) * p ^ r + (M - (p + 1)) * p ^ (r % 2) + M * p ^ (1 - r % 2)
          = (p + 1) * (M + p ^ (r % 2)) + (M - (p + 1)) * p ^ (r % 2) + M * p ^ (1 - r % 2) := by
            rw [hpr]
        _ = (p + 1) * M + ((p + 1) + (M - (p + 1))) * p ^ (r % 2) + M * p ^ (1 - r % 2) := by
            ring
        _ = (p + 1) * M + M * p ^ (r % 2) + M * p ^ (1 - r % 2) := by
            rw [hsumM]
        _ = (p + 1) * M + M * (p ^ (r % 2) + p ^ (1 - r % 2)) := by
            ring
        _ = (p + 1) * M + M * (p + 1) := by
            rw [hpow_sum]
        _ = (p + 1) * (2 * M) := by ring
    refine ⟨by omega, by omega, by omega, ?_, by omega, ?_⟩
    · rw [hsel_eq, hlen2]
    · rw [heq, hlen2]; ring
  · intro r hr P hP
    set M := 1 + (P.map (fun q => q ^ r)).sum
    have hM1 : 1 ≤ M := by omega
    refine ⟨mkSample r 1 (M - 1) M, ?_⟩
    have ⟨hlen, heq, hp0, hp1, _⟩ := mkSample_props r 1 (M - 1) M hr 2
    have hlen2 : (mkSample r 1 (M - 1) M).length = 2 * M := by omega
    have hsum1 : 1 + (M - 1) = M := by omega
    have hp0' : countParity 0 (mkSample r 1 (M - 1) M) = M := by
      rw [hp0]; rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar <;> simp [hpar, hsum1]
    have hp1' : countParity 1 (mkSample r 1 (M - 1) M) = M := by
      rw [hp1]; rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar <;> simp [hpar, hsum1]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro p hpMem
    have hp2 : 2 ≤ p := hP p hpMem
    have hpr_le : p ^ r ≤ M := le_trans (mem_pow_le_sum r P p hpMem) (by omega)
    have hsel_p := (mkSample_props r 1 (M - 1) M hr p).2.2.2.2
    have hpow_le : p ^ (r % 2) ≤ p ^ r := Nat.pow_le_pow_right (by omega) (by omega : r % 2 ≤ r)
    have hpow_sum : p ^ (r % 2) + p ^ (1 - r % 2) = p + 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with hpar | hpar
      · simp [hpar, Nat.add_comm]
      · simp [hpar]
    rw [hsel_p, hlen2]
    set d := p ^ r - p ^ (r % 2)
    have hdecomp : 1 * p ^ r + (M - 1) * p ^ (r % 2) + M * p ^ (1 - r % 2) =
        d + M * (p + 1) := by
      have h1 : 1 + (M - 1) = M := by omega
      have hpr : p ^ r = d + p ^ (r % 2) := by omega
      calc 1 * p ^ r + (M - 1) * p ^ (r % 2) + M * p ^ (1 - r % 2)
          = d + (1 + (M - 1)) * p ^ (r % 2) + M * p ^ (1 - r % 2) := by
            rw [hpr]; ring
        _ = d + M * p ^ (r % 2) + M * p ^ (1 - r % 2) := by
            rw [h1]
        _ = d + M * (p ^ (r % 2) + p ^ (1 - r % 2)) := by
            ring
        _ = d + M * (p + 1) := by
            rw [hpow_sum]
    rw [hdecomp]
    have hdiff : d ≤ (p + 1) * M := by
      calc d ≤ p ^ r := Nat.sub_le _ _
        _ ≤ M := hpr_le
        _ = 1 * M := by ring
        _ ≤ (p + 1) * M := Nat.mul_le_mul_right M (by omega)
    have hrhs : (p + 1) * (2 * M) = (p + 1) * M + M * (p + 1) := by ring
    omega
  · intro p D hp hD
    refine ⟨D * (p + 1) + 1, ?_⟩
    intro S hlen hsel
    have hmark := markov_tail p hp (D * (p + 1) + 1) S
    have hpow2 : D * (p + 1) + 1 < 2 ^ (D * (p + 1) + 1) := lt_two_pow (D * (p + 1) + 1)
    have hpowp : 2 ^ (D * (p + 1) + 1) ≤ p ^ (D * (p + 1) + 1) :=
      Nat.pow_le_pow_left hp (D * (p + 1) + 1)
    have hstrict : D * (p + 1) < p ^ (D * (p + 1) + 1) := by omega
    rcases Nat.eq_zero_or_pos (countGe (D * (p + 1) + 1) S) with hc | hcpos
    · simp [hc, hlen]
    ·
      have h1 : D * (p + 1) * countGe (D * (p + 1) + 1) S <
          p ^ (D * (p + 1) + 1) * countGe (D * (p + 1) + 1) S :=
        Nat.mul_lt_mul_of_pos_right hstrict hcpos
      have h2 : (p + 1) * (D * countGe (D * (p + 1) + 1) S) < (p + 1) * S.length := by
        have hcomm : (p + 1) * (D * countGe (D * (p + 1) + 1) S) =
            D * (p + 1) * countGe (D * (p + 1) + 1) S := by ring
        omega
      rcases Nat.lt_or_ge (D * countGe (D * (p + 1) + 1) S) S.length with hlt | hge
      · exact hlt
      · exfalso
        have hle := Nat.mul_le_mul_left (p + 1) hge
        omega
