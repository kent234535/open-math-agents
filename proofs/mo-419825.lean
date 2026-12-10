import OMAStatements.S_mo_419825

open OMA.S_mo_419825

namespace OMA.P_mo_419825

-- ============================================================================
-- Section 0: Basic Arithmetic, altSign, binom, and Range-Sum Helpers
-- ============================================================================

private theorem altSign_succ (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases hk : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos hk, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg hk, if_pos h1]
    rfl

private theorem altSign_add (a b : Nat) : altSign (a + b) = altSign a * altSign b := by
  induction b with
  | zero => simp only [Nat.add_zero, altSign, Nat.zero_mod, ↓reduceIte, Int.mul_one]
  | succ k ih =>
      rw [Nat.add_succ, altSign_succ, altSign_succ, ih, Int.mul_neg]

private theorem altSign_mul_self (k : Nat) : altSign k * altSign k = 1 := by
  unfold altSign
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]; rfl
  · rw [if_neg hk]; rfl

private theorem altSign_ne_zero (k : Nat) : altSign k ≠ 0 := by
  unfold altSign
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]; omega
  · rw [if_neg hk]; omega

private theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      unfold binom
      rw [binom_eq_zero_of_lt (by omega : n < k), binom_eq_zero_of_lt (by omega : n < k + 1)]

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      unfold binom
      rw [binom_self n, binom_eq_zero_of_lt (Nat.lt_succ_self n)]

private theorem binom_pos_of_le : ∀ {n k : Nat}, k ≤ n → 0 < binom n k
  | _, 0, _ => by unfold binom; omega
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
      unfold binom
      have h1 : 0 < binom n k := binom_pos_of_le (by omega)
      omega

private theorem binom_symm : ∀ (n k : Nat), k ≤ n → binom n (n - k) = binom n k
  | 0, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | n + 1, 0, _ => by
      simp only [Nat.sub_zero, binom_self]; rfl
  | n + 1, k + 1, hk => by
      by_cases heq : k + 1 = n + 1
      · rw [heq, Nat.sub_self, binom_self]; rfl
      · have hkn : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        unfold binom
        have h1 : binom n (n - (k + 1)) = binom n (k + 1) := binom_symm n (k + 1) hkn
        have h2 : n - (k + 1) + 1 = n - k := by omega
        rw [h2, binom_symm n k (by omega), h1, Nat.add_comm]

private theorem foldl_add_const (l : List Nat) (F : Nat → Int) (acc : Int) :
    l.foldl (fun a j => a + F j) acc = acc + l.foldl (fun a j => a + F j) 0 := by
  induction l generalizing acc with
  | nil => simp only [List.foldl_nil, Int.add_zero]
  | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (acc + F x), ih (F x), Int.add_assoc]

private theorem foldl_range_congr (m : Nat) (F G : Nat → Int)
    (h : ∀ j < m, F j = G j) :
    (List.range m).foldl (fun acc j => acc + F j) 0 =
    (List.range m).foldl (fun acc j => acc + G j) 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private theorem foldl_range_zero_fn (m : Nat) (F : Nat → Int) (h : ∀ j < m, F j = 0) :
    (List.range m).foldl (fun acc j => acc + F j) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k), Int.add_zero]

private theorem foldl_range_add (m : Nat) (F G : Nat → Int) :
    (List.range m).foldl (fun acc j => acc + (F j + G j)) 0 =
    (List.range m).foldl (fun acc j => acc + F j) 0 +
    (List.range m).foldl (fun acc j => acc + G j) 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      omega

private theorem foldl_range_sub (m : Nat) (F G : Nat → Int) :
    (List.range m).foldl (fun acc j => acc + (F j - G j)) 0 =
    (List.range m).foldl (fun acc j => acc + F j) 0 -
    (List.range m).foldl (fun acc j => acc + G j) 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      omega

private theorem foldl_range_mul_left (m : Nat) (c : Int) (F : Nat → Int) :
    (List.range m).foldl (fun acc j => acc + c * F j) 0 =
    c * (List.range m).foldl (fun acc j => acc + F j) 0 := by
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil, Int.mul_zero]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Int.mul_add]

private theorem foldl_range_mul_right (m : Nat) (c : Int) (F : Nat → Int) :
    (List.range m).foldl (fun acc j => acc + F j * c) 0 =
    (List.range m).foldl (fun acc j => acc + F j) 0 * c := by
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil, Int.zero_mul]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Int.add_mul]

private theorem foldl_range_peel_zero (m : Nat) (F : Nat → Int) :
    (List.range (m + 1)).foldl (fun acc j => acc + F j) 0 =
    F 0 + (List.range m).foldl (fun acc j => acc + F (j + 1)) 0 := by
  rw [List.range_succ_eq_map, List.foldl_cons, Int.zero_add, List.foldl_map]
  exact foldl_add_const (List.range m) (fun j => F (j + 1)) (F 0)

-- ============================================================================
-- Section 1: Part 1 — Concrete Incidence Geometry of Bl_{P^d}(P^n)
-- ============================================================================

private theorem part1_incidence (R : Type) [CommRing R] (n d : Nat) (_hd : d + 2 ≤ n) :
    (∀ (x : Fin (n + 1) → R) (y : Fin (n - d) → R),
      InLinearCenter n d x → InLinearBlowup n d x y) ∧
    (∀ (x : Fin (n + 1) → R),
      InLinearCenter n d x →
      (∀ (r : Fin (n + 1)), r.1 ≤ d → x r = 0) →
      ∀ r : Fin (n + 1), x r = 0) ∧
    (∀ (x : Fin (n + 1) → R) (y : Fin (n - d) → R) (j0 : Fin (n - d))
       (hj0 : d + 1 + j0.1 < n + 1),
      InLinearBlowup n d x y →
      x ⟨d + 1 + j0.1, hj0⟩ = 1 →
      ∀ (k : Fin (n - d)) (hk : d + 1 + k.1 < n + 1),
        y k = y j0 * x ⟨d + 1 + k.1, hk⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hZ j k hj hk
    rw [hZ j hj, hZ k hk, zero_mul, zero_mul]
  · intro x hZ hH r
    by_cases hr : r.1 ≤ d
    · exact hH r hr
    · have hlt : r.1 - (d + 1) < n - d := by omega
      have hlt2 : d + 1 + (r.1 - (d + 1)) < n + 1 := by omega
      have hreq : r = ⟨d + 1 + (r.1 - (d + 1)), hlt2⟩ := Fin.ext (by dsimp only; omega)
      rw [hreq]
      exact hZ ⟨r.1 - (d + 1), hlt⟩ hlt2
  · intro x y j0 hj0 hbl hx1 k hk
    have h := hbl j0 k hj0 hk
    rw [hx1, one_mul, mul_comm] at h
    exact h

-- ============================================================================
-- Section 2: Part 2 — Exact Chow-Ring Intersection Numbers on Bl_{P^d}(P^n)
-- ============================================================================

private theorem alt_binom_sum_succ (c : Nat) (G : Nat → Int) :
    (List.range (c + 2)).foldl (fun acc j => acc + altSign j * (binom (c + 1) j : Int) * G j) 0 =
    (List.range (c + 1)).foldl (fun acc j => acc + altSign j * (binom c j : Int) * (G j - G (j + 1))) 0 := by
  rw [foldl_range_peel_zero (c + 1)]
  have h0 : altSign 0 * (binom (c + 1) 0 : Int) * G 0 = G 0 := by
    change 1 * (1 : Int) * G 0 = G 0
    rw [Int.one_mul, Int.one_mul]
  rw [h0]
  have hsplit :
      (List.range (c + 1)).foldl
        (fun acc j => acc + altSign (j + 1) * (binom (c + 1) (j + 1) : Int) * G (j + 1)) 0 =
      (List.range (c + 1)).foldl
        (fun acc j => acc + (-(altSign j * (binom c j : Int) * G (j + 1)) +
          altSign (j + 1) * (binom c (j + 1) : Int) * G (j + 1))) 0 := by
    apply foldl_range_congr
    intro j _
    change altSign (j + 1) * ((binom c j + binom c (j + 1) : Nat) : Int) * G (j + 1) = _
    rw [Int.natCast_add, Int.mul_add, Int.add_mul, altSign_succ j]
    have hneg : (-altSign j) * (binom c j : Int) * G (j + 1) =
        -(altSign j * (binom c j : Int) * G (j + 1)) := by
      rw [Int.neg_mul, Int.neg_mul]
    rw [hneg]
  rw [hsplit, foldl_range_add]
  have htail :
      G 0 + (List.range (c + 1)).foldl
        (fun acc j => acc + altSign (j + 1) * (binom c (j + 1) : Int) * G (j + 1)) 0 =
      (List.range (c + 1)).foldl
        (fun acc j => acc + altSign j * (binom c j : Int) * G j) 0 := by
    conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hzero : binom c (c + 1) = 0 := binom_eq_zero_of_lt (Nat.lt_succ_self c)
    rw [hzero]
    simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul, Int.add_zero]
    conv_rhs => rw [foldl_range_peel_zero c]
    have h0' : altSign 0 * (binom c 0 : Int) * G 0 = G 0 := by
      unfold altSign binom
      simp only [Nat.zero_mod, ↓reduceIte, Int.ofNat_one, Int.one_mul]
    rw [h0']
  have hsub :
      (List.range (c + 1)).foldl
        (fun acc j => acc + altSign j * (binom c j : Int) * (G j - G (j + 1))) 0 =
      (List.range (c + 1)).foldl
        (fun acc j => acc + altSign j * (binom c j : Int) * G j) 0 -
      (List.range (c + 1)).foldl
        (fun acc j => acc + altSign j * (binom c j : Int) * G (j + 1)) 0 := by
    rw [← foldl_range_sub]
    apply foldl_range_congr
    intro j _
    exact Int.mul_sub _ _ _
  have hneg_sum :
      (List.range (c + 1)).foldl
        (fun acc j => acc + -(altSign j * (binom c j : Int) * G (j + 1))) 0 =
      -((List.range (c + 1)).foldl
        (fun acc j => acc + altSign j * (binom c j : Int) * G (j + 1)) 0) := by
    have h := foldl_range_mul_left (c + 1) (-1) (fun j => altSign j * (binom c j : Int) * G (j + 1))
    have hcongr :
        (List.range (c + 1)).foldl
          (fun acc j => acc + (-1) * (altSign j * (binom c j : Int) * G (j + 1))) 0 =
        (List.range (c + 1)).foldl
          (fun acc j => acc + -(altSign j * (binom c j : Int) * G (j + 1))) 0 := by
      apply foldl_range_congr
      intro j _
      rw [Int.neg_mul, Int.one_mul]
    rw [← hcongr, h, Int.neg_mul, Int.one_mul]
  rw [hsub, hneg_sum]
  omega

private theorem finite_diff_binom :
    ∀ (c : Nat), 1 ≤ c → ∀ (m k : Nat), k < c →
      (List.range (c + 1)).foldl
        (fun acc j => acc + altSign j * (binom c j : Int) * (binom (m + j) k : Int)) 0 = 0
  | 0, hc, _, _, _ => by omega
  | 1, _, m, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      change 0 + altSign 0 * (binom 1 0 : Int) * (binom (m + 0) 0 : Int) +
             altSign 1 * (binom 1 1 : Int) * (binom (m + 1) 0 : Int) = 0
      unfold binom altSign
      rfl
  | c + 2, _, m, k, hk => by
      rw [alt_binom_sum_succ (c + 1) (fun j => (binom (m + j) k : Int))]
      cases k with
      | zero =>
          apply foldl_range_zero_fn
          intro j _
          simp only [binom, Int.ofNat_one, Int.sub_self, Int.mul_zero]
      | succ k' =>
          have hcongr :
              (List.range (c + 2)).foldl
                (fun acc j => acc + altSign j * (binom (c + 1) j : Int) *
                  ((binom (m + j) (k' + 1) : Int) - (binom (m + (j + 1)) (k' + 1) : Int))) 0 =
              (List.range (c + 2)).foldl
                (fun acc j => acc + (-1) * (altSign j * (binom (c + 1) j : Int) *
                  (binom (m + j) k' : Int))) 0 := by
            apply foldl_range_congr
            intro j _
            have hstep : m + (j + 1) = (m + j) + 1 := by omega
            rw [hstep]
            change altSign j * (binom (c + 1) j : Int) *
              ((binom (m + j) (k' + 1) : Int) - ((binom (m + j) k' + binom (m + j) (k' + 1) : Nat) : Int)) = _
            rw [Int.natCast_add]
            have hdiff : (binom (m + j) (k' + 1) : Int) - ((binom (m + j) k' : Int) + (binom (m + j) (k' + 1) : Int)) =
                -(binom (m + j) k' : Int) := by omega
            rw [hdiff, Int.mul_neg, Int.neg_mul, Int.one_mul]
          rw [hcongr, foldl_range_mul_left, finite_diff_binom (c + 1) (by omega) m k' (by omega), Int.mul_zero]

private theorem part2_satisfies (n d : Nat) (_hn : 2 ≤ n) (hd : d + 2 ≤ n) :
    SatisfiesBlowupChowRelations n d (blowupIntNum n d) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi1 hic
    unfold blowupIntNum
    have hi0 : i ≠ 0 := by omega
    rw [if_neg hi0, if_pos hic]
  · intro m _hm
    cases m with
    | zero =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpeel : n - d = (n - d - 1) + 1 := by omega
        rw [hpeel, foldl_range_peel_zero]
        have h0 : altSign 0 * (binom (n - d) 0 : Int) * blowupIntNum n d (0 + 0) = 1 := by
          unfold altSign binom blowupIntNum; rfl
        have hmid :
            (List.range (n - d - 1)).foldl
              (fun acc j => acc + altSign (j + 1) * (binom (n - d) (j + 1) : Int) * blowupIntNum n d (0 + (j + 1))) 0 = 0 := by
          apply foldl_range_zero_fn
          intro j hj
          have hnz : 0 + (j + 1) ≠ 0 := by omega
          have hlt : 0 + (j + 1) < n - d := by omega
          unfold blowupIntNum
          rw [if_neg hnz, if_pos hlt, Int.mul_zero]
        have hlast :
            altSign (n - d) * (binom (n - d) (n - d) : Int) * blowupIntNum n d (0 + (n - d)) = -1 := by
          rw [binom_self, Nat.zero_add]
          unfold blowupIntNum
          have hnz : n - d ≠ 0 := by omega
          have hnl : ¬ (n - d < n - d) := Nat.lt_irrefl _
          rw [if_neg hnz, if_neg hnl, binom_self]
          have hsign : altSign (n - d) * (1 : Int) * (altSign (n - d - 1) * (1 : Int)) = -1 := by
            rw [Int.mul_one, Int.mul_one]
            conv_lhs => arg 1; rw [hpeel]
            rw [altSign_succ, Int.neg_mul, altSign_mul_self]
          exact hsign
        rw [← hpeel, h0, hmid, hlast]
        omega
    | succ m' =>
        have hcongr :
            (List.range (n - d + 1)).foldl
              (fun acc j => acc + altSign j * (binom (n - d) j : Int) * blowupIntNum n d (m' + 1 + j)) 0 =
            (List.range (n - d + 1)).foldl
              (fun acc j => acc + altSign (n - d - 1) *
                (altSign j * (binom (n - d) j : Int) * (binom (m' + j) (n - d - 1) : Int))) 0 := by
          apply foldl_range_congr
          intro j _
          unfold blowupIntNum
          have hnz : m' + 1 + j ≠ 0 := by omega
          rw [if_neg hnz]
          by_cases hlt : m' + 1 + j < n - d
          · rw [if_pos hlt, Int.mul_zero]
            have hbz : binom (m' + j) (n - d - 1) = 0 := binom_eq_zero_of_lt (by omega)
            rw [hbz]
            simp only [Int.ofNat_zero, Int.mul_zero]
          · rw [if_neg hlt]
            have hsub : m' + 1 + j - 1 = m' + j := by omega
            rw [hsub]
            have hcomm :
                altSign j * (binom (n - d) j : Int) * (altSign (n - d - 1) * (binom (m' + j) (n - d - 1) : Int)) =
                altSign (n - d - 1) * (altSign j * (binom (n - d) j : Int) * (binom (m' + j) (n - d - 1) : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (altSign j * (binom (n - d) j : Int)) (altSign (n - d - 1)), Int.mul_assoc]
            exact hcomm
        rw [hcongr, foldl_range_mul_left,
            finite_diff_binom (n - d) (by omega) m' (n - d - 1) (by omega), Int.mul_zero]

private theorem part2_unique (n d : Nat) (hn : 2 ≤ n) (hd : d + 2 ≤ n)
    (deg : Nat → Int) (hdeg : SatisfiesBlowupChowRelations n d deg) :
    ∀ i : Nat, i ≤ n → deg i = blowupIntNum n d i := by
  have hsat := part2_satisfies n d hn hd
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      by_cases hi0 : i = 0
      · subst hi0
        exact hdeg.1.trans hsat.1.symm
      · by_cases hic : i < n - d
        · exact (hdeg.2.1 i (by omega) hic).trans (hsat.2.1 i (by omega) hic).symm
        · let m := i - (n - d)
          have hm : m ≤ d := by omega
          have hrel1 := hdeg.2.2 m hm
          have hrel2 := hsat.2.2 m hm
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrel1 hrel2
          have hprefix :
              (List.range (n - d)).foldl
                (fun acc j => acc + altSign j * (binom (n - d) j : Int) * deg (m + j)) 0 =
              (List.range (n - d)).foldl
                (fun acc j => acc + altSign j * (binom (n - d) j : Int) * blowupIntNum n d (m + j)) 0 := by
            apply foldl_range_congr
            intro j hj
            have hlt : m + j < i := by omega
            have hle : m + j ≤ n := by omega
            rw [ih (m + j) hlt hle]
          rw [hprefix] at hrel1
          have hmi : m + (n - d) = i := by omega
          rw [hmi, binom_self, Int.ofNat_one, Int.mul_one] at hrel1 hrel2
          have hlast_eq : altSign (n - d) * deg i = altSign (n - d) * blowupIntNum n d i := by omega
          have hmul := congrArg (fun z => altSign (n - d) * z) hlast_eq
          rw [← Int.mul_assoc, ← Int.mul_assoc, altSign_mul_self, Int.one_mul, Int.one_mul] at hmul
          exact hmul

-- ============================================================================
-- Section 3: Part 3 — Complete Resolution of MO 419825
-- ============================================================================

private theorem part3_point_blowup (n : Nat) (hn : 2 ≤ n) :
    (∀ i : Nat, 1 ≤ i → i ≤ n - 1 → blowupIntNum n 0 i = 0) ∧
    blowupIntNum n 0 n = altSign (n - 1) := by
  constructor
  · intro i hi1 hi2
    unfold blowupIntNum
    have hnz : i ≠ 0 := by omega
    have hlt : i < n - 0 := by omega
    rw [if_neg hnz, if_pos hlt]
  · unfold blowupIntNum
    have hnz : n ≠ 0 := by omega
    have hnl : ¬ (n < n - 0) := by omega
    rw [if_neg hnz, if_neg hnl, Nat.sub_zero, binom_self, Int.ofNat_one, Int.mul_one]

private theorem part3_pos_dim_center (n d : Nat) (hn : 2 ≤ n) (_hd1 : 1 ≤ d) (hd2 : d + 2 ≤ n) :
    (∀ i : Nat, 1 ≤ i → i < n - d → blowupIntNum n d i = 0) ∧
    (∀ i : Nat, n - d ≤ i → i ≤ n - 1 → blowupIntNum n d i ≠ 0) ∧
    blowupIntNum n d (n - d) = altSign (n - d - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hic
    unfold blowupIntNum
    have hnz : i ≠ 0 := by omega
    rw [if_neg hnz, if_pos hic]
  · intro i hic _hi2
    unfold blowupIntNum
    have hnz : i ≠ 0 := by omega
    have hnl : ¬ (i < n - d) := by omega
    rw [if_neg hnz, if_neg hnl]
    have hbp : 0 < binom (i - 1) (n - d - 1) := binom_pos_of_le (by omega)
    have hs : altSign (n - d - 1) ≠ 0 := altSign_ne_zero _
    intro hzero
    rcases Int.mul_eq_zero.mp hzero with h1 | h2
    · exact hs h1
    · omega
  · unfold blowupIntNum
    have hnz : n - d ≠ 0 := by omega
    have hnl : ¬ (n - d < n - d) := Nat.lt_irrefl _
    rw [if_neg hnz, if_neg hnl, binom_self, Int.ofNat_one, Int.mul_one]

private theorem part3_minimal_counterexample :
    blowupIntNum 3 1 0 = 1 ∧
    blowupIntNum 3 1 1 = 0 ∧
    blowupIntNum 3 1 2 = -1 ∧
    blowupIntNum 3 1 3 = -2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 4: Part 4 — Fulton Segre-Class Formula & (1+h)^c * (1+h)^(-c) = 1
-- ============================================================================

private theorem part4_fulton_general (c : Nat) (sigma : Nat → Int) (_hc : 2 ≤ c) :
    (∀ i : Nat, 1 ≤ i → i < c → fultonBlowupInt c sigma i = 0) ∧
    (sigma 0 ≠ 0 → fultonBlowupInt c sigma c ≠ 0) := by
  constructor
  · intro i _ hic
    unfold fultonBlowupInt
    rw [if_pos hic]
  · intro hsig0
    unfold fultonBlowupInt
    rw [if_neg (Nat.lt_irrefl c), Nat.sub_self]
    intro hzero
    rcases Int.mul_eq_zero.mp hzero with h1 | h2
    · exact altSign_ne_zero (c - 1) h1
    · exact hsig0 h2

private theorem part4_fulton_agrees (n d i : Nat) (_hn : 2 ≤ n) (hd : d + 2 ≤ n)
    (hi1 : 1 ≤ i) (_hi2 : i ≤ n) :
    fultonBlowupInt (n - d) (linearNormalSegre (n - d)) i = blowupIntNum n d i := by
  unfold fultonBlowupInt blowupIntNum
  have hnz : i ≠ 0 := by omega
  rw [if_neg hnz]
  by_cases hic : i < n - d
  · rw [if_pos hic, if_pos hic]
  · rw [if_neg hic, if_neg hic]
    unfold linearNormalSegre
    rw [← Int.mul_assoc, ← altSign_add]
    have hpar : altSign (i - 1 + (i - (n - d))) = altSign (n - d - 1) := by
      unfold altSign
      have hmod : (i - 1 + (i - (n - d))) % 2 = (n - d - 1) % 2 := by omega
      rw [hmod]
    have hidx : n - d + (i - (n - d)) - 1 = i - 1 := by omega
    have hbin : binom (i - 1) (i - (n - d)) = binom (i - 1) (n - d - 1) := by
      have hsub : i - 1 - (i - (n - d)) = n - d - 1 := by omega
      have hsym := binom_symm (i - 1) (i - (n - d)) (by omega)
      rw [hsub] at hsym
      exact hsym.symm
    rw [hpar, hidx, hbin]

/-- Cauchy convolution of formal power series coefficients Nat -> Int. -/
private def conv (f g : Nat → Int) (m : Nat) : Int :=
  (List.range (m + 1)).foldl (fun acc j => acc + f j * g (m - j)) 0

private def delta0 : Nat → Int
  | 0 => 1
  | _ + 1 => 0

private def onePlusH : Nat → Int
  | 0 => 1
  | 1 => 1
  | _ + 2 => 0

private def invOnePlusH (k : Nat) : Int := altSign k

private theorem conv_delta_left (f : Nat → Int) (m : Nat) : conv delta0 f m = f m := by
  unfold conv
  rw [foldl_range_peel_zero]
  have h0 : delta0 0 * f (m - 0) = f m := by
    change 1 * f m = f m
    exact Int.one_mul _
  have hrest :
      (List.range m).foldl (fun acc j => acc + delta0 (j + 1) * f (m - (j + 1))) 0 = 0 := by
    apply foldl_range_zero_fn
    intro j _
    change 0 * f (m - (j + 1)) = 0
    exact Int.zero_mul _
  rw [h0, hrest, Int.add_zero]

private theorem conv_comm_aux (f g : Nat → Int) :
    ∀ (m k : Nat), k ≤ m →
      (List.range (k + 1)).foldl (fun acc j => acc + f j * g (m - j)) 0 =
      (List.range (k + 1)).foldl (fun acc j => acc + g (m - k + j) * f (k - j)) 0 := by
  intro m k
  induction k with
  | zero =>
      intro _
      change 0 + f 0 * g (m - 0) = 0 + g (m - 0 + 0) * f 0
      rw [Nat.sub_zero, Nat.add_zero, Int.mul_comm]
  | succ k' ih =>
      intro hk
      conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega)]
      conv_rhs => rw [foldl_range_peel_zero]
      have h0 : g (m - (k' + 1) + 0) * f (k' + 1 - 0) = f (k' + 1) * g (m - (k' + 1)) := by
        rw [Nat.add_zero, Nat.sub_zero, Int.mul_comm]
      have hrest :
          (List.range (k' + 1)).foldl (fun acc j => acc + g (m - (k' + 1) + (j + 1)) * f (k' + 1 - (j + 1))) 0 =
          (List.range (k' + 1)).foldl (fun acc j => acc + g (m - k' + j) * f (k' - j)) 0 := by
        apply foldl_range_congr
        intro j _
        have h1 : m - (k' + 1) + (j + 1) = m - k' + j := by omega
        have h2 : k' + 1 - (j + 1) = k' - j := by omega
        rw [h1, h2]
      rw [h0, hrest, Int.add_comm]

private theorem conv_comm (f g : Nat → Int) (m : Nat) : conv f g m = conv g f m := by
  unfold conv
  rw [conv_comm_aux f g m m (Nat.le_refl m)]
  apply foldl_range_congr
  intro j _
  rw [Nat.sub_self, Nat.zero_add]

private theorem conv_comm_fn (f g : Nat → Int) : conv f g = conv g f :=
  funext (conv_comm f g)

private theorem foldl_tri_swap (F : Nat → Nat → Int) :
    ∀ m : Nat,
      (List.range (m + 1)).foldl
        (fun acc a => acc + (List.range (m - a + 1)).foldl (fun acc2 b => acc2 + F a b) 0) 0 =
      (List.range (m + 1)).foldl
        (fun acc b => acc + (List.range (m - b + 1)).foldl (fun acc2 a => acc2 + F a b) 0) 0
  | 0 => rfl
  | m + 1 => by
      have hlhs :
          (List.range (m + 2)).foldl
            (fun acc a => acc + (List.range (m + 1 - a + 1)).foldl (fun acc2 b => acc2 + F a b) 0) 0 =
          (List.range (m + 1)).foldl
            (fun acc a => acc + (List.range (m - a + 1)).foldl (fun acc2 b => acc2 + F a b) 0) 0 +
          (List.range (m + 2)).foldl (fun acc a => acc + F a (m + 1 - a)) 0 := by
        conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        conv_rhs => arg 2; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlast : (List.range (m + 1 - (m + 1) + 1)).foldl (fun acc2 b => acc2 + F (m + 1) b) 0 =
            F (m + 1) 0 := by
          rw [Nat.sub_self]
          change 0 + F (m + 1) 0 = F (m + 1) 0
          exact Int.zero_add _
        have hstep :
            (List.range (m + 1)).foldl
              (fun acc a => acc + (List.range (m + 1 - a + 1)).foldl (fun acc2 b => acc2 + F a b) 0) 0 =
            (List.range (m + 1)).foldl
              (fun acc a => acc + (List.range (m - a + 1)).foldl (fun acc2 b => acc2 + F a b) 0) 0 +
            (List.range (m + 1)).foldl (fun acc a => acc + F a (m + 1 - a)) 0 := by
          rw [← foldl_range_add]
          apply foldl_range_congr
          intro a ha
          have hsub : m + 1 - a = (m - a) + 1 := by omega
          rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep, hlast, Nat.sub_self]
        omega
      have hrhs :
          (List.range (m + 2)).foldl
            (fun acc b => acc + (List.range (m + 1 - b + 1)).foldl (fun acc2 a => acc2 + F a b) 0) 0 =
          (List.range (m + 1)).foldl
            (fun acc b => acc + (List.range (m - b + 1)).foldl (fun acc2 a => acc2 + F a b) 0) 0 +
          (List.range (m + 2)).foldl (fun acc b => acc + F (m + 1 - b) b) 0 := by
        conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        conv_rhs => arg 2; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlast : (List.range (m + 1 - (m + 1) + 1)).foldl (fun acc2 a => acc2 + F a (m + 1)) 0 =
            F 0 (m + 1) := by
          rw [Nat.sub_self]
          change 0 + F 0 (m + 1) = F 0 (m + 1)
          exact Int.zero_add _
        have hstep :
            (List.range (m + 1)).foldl
              (fun acc b => acc + (List.range (m + 1 - b + 1)).foldl (fun acc2 a => acc2 + F a b) 0) 0 =
            (List.range (m + 1)).foldl
              (fun acc b => acc + (List.range (m - b + 1)).foldl (fun acc2 a => acc2 + F a b) 0) 0 +
            (List.range (m + 1)).foldl (fun acc b => acc + F (m + 1 - b) b) 0 := by
          rw [← foldl_range_add]
          apply foldl_range_congr
          intro b hb
          have hsub : m + 1 - b = (m - b) + 1 := by omega
          rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep, hlast, Nat.sub_self]
        omega
      have hdiag :
          (List.range (m + 2)).foldl (fun acc a => acc + F a (m + 1 - a)) 0 =
          (List.range (m + 2)).foldl (fun acc b => acc + F (m + 1 - b) b) 0 := by
        have hrev : ∀ k : Nat, k ≤ m + 1 →
            (List.range (k + 1)).foldl (fun acc a => acc + F a (m + 1 - a)) 0 =
            (List.range (k + 1)).foldl (fun acc b => acc + F (k - b) (m + 1 - k + b)) 0 := by
          intro k
          induction k with
          | zero =>
              intro _
              change 0 + F 0 (m + 1 - 0) = 0 + F 0 (m + 1 - 0 + 0)
              rw [Nat.sub_zero, Nat.add_zero]
          | succ k' ihk =>
              intro hk
              conv_lhs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              rw [ihk (by omega)]
              conv_rhs => rw [foldl_range_peel_zero]
              have h0 : F (k' + 1 - 0) (m + 1 - (k' + 1) + 0) = F (k' + 1) (m + 1 - (k' + 1)) := by
                simp only [Nat.sub_zero, Nat.add_zero]
              have hrest :
                  (List.range (k' + 1)).foldl (fun acc b => acc + F (k' + 1 - (b + 1)) (m + 1 - (k' + 1) + (b + 1))) 0 =
                  (List.range (k' + 1)).foldl (fun acc b => acc + F (k' - b) (m + 1 - k' + b)) 0 := by
                apply foldl_range_congr
                intro b _
                have h1 : k' + 1 - (b + 1) = k' - b := by omega
                have h2 : m + 1 - (k' + 1) + (b + 1) = m + 1 - k' + b := by omega
                rw [h1, h2]
              rw [h0, hrest, Int.add_comm]
        rw [hrev (m + 1) (Nat.le_refl _)]
        apply foldl_range_congr
        intro b _
        rw [Nat.sub_self, Nat.zero_add]
      rw [hlhs, hrhs, foldl_tri_swap F m, hdiag]

private theorem conv_assoc (f g h : Nat → Int) (m : Nat) :
    conv (conv f g) h m = conv f (conv g h) m := by
  have h1 : conv (conv f g) h m =
      (List.range (m + 1)).foldl
        (fun acc c => acc + (List.range (m - c + 1)).foldl
          (fun acc2 a => acc2 + f a * g (m - c - a) * h c) 0) 0 := by
    rw [conv_comm (conv f g) h m]
    change (List.range (m + 1)).foldl (fun acc c => acc + h c * conv f g (m - c)) 0 = _
    apply foldl_range_congr
    intro c _
    rw [Int.mul_comm]
    unfold conv
    rw [← foldl_range_mul_right]
  have h2 : conv f (conv g h) m =
      (List.range (m + 1)).foldl
        (fun acc a => acc + (List.range (m - a + 1)).foldl
          (fun acc2 c => acc2 + f a * g (m - c - a) * h c) 0) 0 := by
    change (List.range (m + 1)).foldl (fun acc a => acc + f a * conv g h (m - a)) 0 = _
    apply foldl_range_congr
    intro a _
    rw [conv_comm g h (m - a)]
    unfold conv
    rw [← foldl_range_mul_left]
    apply foldl_range_congr
    intro c _
    have hsub : m - a - c = m - c - a := by omega
    rw [hsub, Int.mul_comm (h c) (g (m - c - a)), Int.mul_assoc]
  rw [h1, h2, foldl_tri_swap (fun a c => f a * g (m - c - a) * h c) m]

private theorem conv_assoc_fn (f g h : Nat → Int) : conv (conv f g) h = conv f (conv g h) :=
  funext (conv_assoc f g h)

private theorem conv_onePlusH_inv (m : Nat) : conv onePlusH invOnePlusH m = delta0 m := by
  cases m with
  | zero => rfl
  | succ m' =>
      unfold conv
      rw [foldl_range_peel_zero]
      cases m' with
      | zero => rfl
      | succ m'' =>
          rw [foldl_range_peel_zero]
          have h0 : onePlusH 0 * invOnePlusH (m'' + 2 - 0) = altSign (m'' + 2) := by
            change 1 * altSign (m'' + 2) = altSign (m'' + 2)
            exact Int.one_mul _
          have h1 : onePlusH 1 * invOnePlusH (m'' + 2 - 1) = altSign (m'' + 1) := by
            change 1 * altSign (m'' + 1) = altSign (m'' + 1)
            exact Int.one_mul _
          have hrest :
              (List.range (m'' + 1)).foldl
                (fun acc j => acc + onePlusH (j + 2) * invOnePlusH (m'' + 2 - (j + 2))) 0 = 0 := by
            apply foldl_range_zero_fn
            intro j _
            change 0 * invOnePlusH (m'' + 2 - (j + 2)) = 0
            exact Int.zero_mul _
          rw [h0, h1, hrest, Int.add_zero, altSign_succ]
          change -altSign (m'' + 1) + altSign (m'' + 1) = 0
          omega

private theorem conv_binom_onePlusH (c m : Nat) :
    conv (fun j => (binom c j : Int)) onePlusH m = (binom (c + 1) m : Int) := by
  rw [conv_comm]
  cases m with
  | zero =>
      change 0 + (1 : Int) * (binom c 0 : Int) = (binom (c + 1) 0 : Int)
      unfold binom; rfl
  | succ m' =>
      unfold conv
      rw [foldl_range_peel_zero]
      cases m' with
      | zero =>
          change 1 * (binom c 1 : Int) + (0 + 1 * (binom c 0 : Int)) =
            ((binom c 0 + binom c 1 : Nat) : Int)
          rw [Int.natCast_add]
          omega
      | succ m'' =>
          rw [foldl_range_peel_zero]
          have h0 : onePlusH 0 * (binom c (m'' + 2 - 0) : Int) = (binom c (m'' + 2) : Int) := by
            change 1 * (binom c (m'' + 2) : Int) = _
            exact Int.one_mul _
          have h1 : onePlusH 1 * (binom c (m'' + 2 - 1) : Int) = (binom c (m'' + 1) : Int) := by
            change 1 * (binom c (m'' + 1) : Int) = _
            exact Int.one_mul _
          have hrest :
              (List.range (m'' + 1)).foldl
                (fun acc j => acc + onePlusH (j + 2) * (binom c (m'' + 2 - (j + 2)) : Int)) 0 = 0 := by
            apply foldl_range_zero_fn
            intro j _
            change 0 * (binom c (m'' + 2 - (j + 2)) : Int) = 0
            exact Int.zero_mul _
          rw [h0, h1, hrest, Int.add_zero]
          change (binom c (m'' + 2) : Int) + (binom c (m'' + 1) : Int) =
            ((binom c (m'' + 1) + binom c (m'' + 2) : Nat) : Int)
          rw [Int.natCast_add]
          omega

private theorem hockey_stick (c : Nat) (hc : 1 ≤ c) :
    ∀ m : Nat,
      (List.range (m + 1)).foldl (fun acc j => acc + (binom (c + j - 1) j : Int)) 0 =
      (binom (c + m) m : Int)
  | 0 => by
      change 0 + (binom (c + 0 - 1) 0 : Int) = (binom (c + 0) 0 : Int)
      unfold binom
      rw [Int.zero_add]
  | m + 1 => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hockey_stick c hc m]
      have h1 : c + (m + 1) - 1 = c + m := by omega
      rw [h1]
      change (binom (c + m) m : Int) + (binom (c + m) (m + 1) : Int) =
        ((binom (c + m) m + binom (c + m) (m + 1) : Nat) : Int)
      rw [Int.natCast_add]

private theorem conv_segre_invOnePlusH (c : Nat) (hc : 1 ≤ c) (m : Nat) :
    conv (linearNormalSegre c) invOnePlusH m = linearNormalSegre (c + 1) m := by
  unfold conv linearNormalSegre invOnePlusH
  have hcongr :
      (List.range (m + 1)).foldl
        (fun acc j => acc + altSign j * (binom (c + j - 1) j : Int) * altSign (m - j)) 0 =
      (List.range (m + 1)).foldl
        (fun acc j => acc + altSign m * (binom (c + j - 1) j : Int)) 0 := by
    apply foldl_range_congr
    intro j hj
    have hjle : j ≤ m := by omega
    have hsign : altSign j * (binom (c + j - 1) j : Int) * altSign (m - j) =
        altSign m * (binom (c + j - 1) j : Int) := by
      rw [Int.mul_comm (altSign j) (binom (c + j - 1) j : Int), Int.mul_assoc,
          ← altSign_add, Nat.add_sub_of_le hjle, Int.mul_comm]
    exact hsign
  rw [hcongr, foldl_range_mul_left, hockey_stick c hc m]
  have hsub : c + 1 + m - 1 = c + m := by omega
  rw [hsub]

private theorem part4_segre_chern_inv :
    ∀ (c : Nat), 1 ≤ c → ∀ m : Nat,
      conv (fun j => (binom c j : Int)) (linearNormalSegre c) m = delta0 m
  | 0, hc, _ => by omega
  | 1, _, m => by
      have h1 : (fun j => (binom 1 j : Int)) = onePlusH := by
        funext j
        cases j with
        | zero => rfl
        | succ j' =>
            cases j' with
            | zero => rfl
            | succ _ => rfl
      have h2 : linearNormalSegre 1 = invOnePlusH := by
        funext j
        unfold linearNormalSegre invOnePlusH
        have hsub : 1 + j - 1 = j := by omega
        rw [hsub, binom_self, Int.ofNat_one, Int.mul_one]
      rw [h1, h2]
      exact conv_onePlusH_inv m
  | c + 2, _, m => by
      have h1 : (fun j => (binom (c + 2) j : Int)) = conv (fun j => (binom (c + 1) j : Int)) onePlusH := by
        funext j
        exact (conv_binom_onePlusH (c + 1) j).symm
      have h2 : linearNormalSegre (c + 2) = conv (linearNormalSegre (c + 1)) invOnePlusH := by
        funext j
        exact (conv_segre_invOnePlusH (c + 1) (by omega) j).symm
      rw [h1, h2]
      rw [conv_assoc_fn, ← conv_assoc_fn onePlusH (linearNormalSegre (c + 1)) invOnePlusH,
          conv_comm_fn onePlusH (linearNormalSegre (c + 1)),
          conv_assoc_fn (linearNormalSegre (c + 1)) onePlusH invOnePlusH,
          ← conv_assoc_fn (fun j => (binom (c + 1) j : Int)) (linearNormalSegre (c + 1))]
      have hih : conv (fun j => (binom (c + 1) j : Int)) (linearNormalSegre (c + 1)) = delta0 := by
        funext k
        exact part4_segre_chern_inv (c + 1) (by omega) k
      have hbase : conv onePlusH invOnePlusH = delta0 := by
        funext k
        exact conv_onePlusH_inv k
      rw [hih, hbase, conv_delta_left]

end OMA.P_mo_419825

open OMA.P_mo_419825 in
theorem OMA.solution : type_of% @OMA.S_mo_419825.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ n d hd; exact part1_incidence R n d hd
  · intro n d hn hd; exact ⟨part2_satisfies n d hn hd, part2_unique n d hn hd⟩
  · intro n hn; exact part3_point_blowup n hn
  · intro n d hn hd1 hd2; exact part3_pos_dim_center n d hn hd1 hd2
  · exact part3_minimal_counterexample
  · intro c sigma hc; exact part4_fulton_general c sigma hc
  · intro n d i hn hd hi1 hi2; exact part4_fulton_agrees n d i hn hd hi1 hi2
  · intro c m hc hm
    have h := part4_segre_chern_inv c hc m
    cases m with
    | zero => omega
    | succ m' => exact h
