import OMAStatements.S_mo_327547

open OMA.S_mo_327547

private lemma weierstrass_locus (A B : Int) :
    1728 * weierDelta A B = weierC4 A ^ 3 - weierC6 B ^ 2 ∧
    ((weierC4 A = 0 ∧ weierC6 B = 0) ↔ (A = 0 ∧ B = 0)) ∧
    ((weierC4 A = 0 ∧ weierDelta A B = 0) ↔ (A = 0 ∧ B = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [weierDelta, weierC4, weierC6]
    ring
  · constructor
    · intro ⟨h4, h6⟩
      dsimp [weierC4, weierC6] at h4 h6
      exact ⟨(Int.mul_eq_zero.mp h4).resolve_left (by decide),
             (Int.mul_eq_zero.mp h6).resolve_left (by decide)⟩
    · intro ⟨hA, hB⟩
      subst hA
      subst hB
      exact ⟨rfl, rfl⟩
  · constructor
    · intro ⟨h4, hD⟩
      dsimp [weierC4, weierDelta] at h4 hD
      have hA : A = 0 := (Int.mul_eq_zero.mp h4).resolve_left (by decide)
      subst hA
      have hD' : (-16 : Int) * (27 * (B * B)) = 0 := by
        have heq : -16 * (4 * (0 : Int) ^ 3 + 27 * B ^ 2) = (-16 : Int) * (27 * (B * B)) := by ring
        rw [← heq]
        exact hD
      have h27 : (27 : Int) * (B * B) = 0 := (Int.mul_eq_zero.mp hD').resolve_left (by decide)
      have hB2 : B * B = 0 := (Int.mul_eq_zero.mp h27).resolve_left (by decide)
      exact ⟨rfl, (Int.mul_eq_zero.mp hB2).elim id id⟩
    · intro ⟨hA, hB⟩
      subst hA
      subst hB
      exact ⟨rfl, rfl⟩

private lemma formal_group_series (m : Nat) (x : Int) :
    gaSeries m x = (m : Int) * x ∧ 1 + gmSeries m x = (1 + x) ^ m := by
  induction m with
  | zero =>
    constructor
    · dsimp [gaSeries]; ring
    · dsimp [gmSeries]; ring
  | succ n ih =>
    rcases ih with ⟨iha, ihm⟩
    constructor
    · dsimp [gaSeries]
      rw [iha]
      ring
    · dsimp [gmSeries]
      calc
        1 + (gmSeries n x + x + gmSeries n x * x) = (1 + gmSeries n x) * (1 + x) := by ring
        _ = (1 + x) ^ n * (1 + x) := by rw [ihm]
        _ = (1 + x) ^ (n + 1) := by ring

private lemma binom_eq_zero_of_lt : ∀ (n k : Nat), n < k → binom n k = 0
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k + 1, h => by
    dsimp [binom]
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    rw [binom_eq_zero_of_lt n k h1, binom_eq_zero_of_lt n (k + 1) h2]

private lemma binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    dsimp [binom]
    rw [binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

private lemma not_dvd_one_of_two_le (p : Nat) (hp : 2 ≤ p) : ¬ ((p : Int) ∣ 1) := by
  intro ⟨q, hq⟩
  have habs : (1 : Int).natAbs = ((p : Int) * q).natAbs := congrArg Int.natAbs hq
  rw [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have h1 : 1 = p * q.natAbs := habs
  cases hq0 : q.natAbs with
  | zero =>
    rw [hq0, Nat.mul_zero] at h1
    exact Nat.noConfusion h1
  | succ r =>
    have hge : 2 ≤ p * (r + 1) := by
      calc
        2 ≤ p := hp
        _ = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * (r + 1) := Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le r))
    rw [← hq0, ← h1] at hge
    exact Nat.not_succ_le_self 1 hge

private lemma height_contrast (p : Nat) (hp : 2 ≤ p) :
    HasFiniteHeightAt p (gmPSeriesCoeff p) ∧
    ¬ HasFiniteHeightAt p (gaPSeriesCoeff p) := by
  constructor
  · refine ⟨1, Nat.le_refl 1, ?_⟩
    have hp_ne : p ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
    dsimp [gmPSeriesCoeff]
    rw [Nat.pow_one, if_neg hp_ne, binom_self p]
    exact not_dvd_one_of_two_le p hp
  · intro ⟨k, _, hndvd⟩
    dsimp [gaPSeriesCoeff] at hndvd
    split at hndvd
    · exact hndvd ⟨1, (Int.mul_one (p : Int)).symm⟩
    · exact hndvd ⟨0, (Int.mul_zero (p : Int)).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_327547.main :=
  ⟨weierstrass_locus, formal_group_series, height_contrast⟩
