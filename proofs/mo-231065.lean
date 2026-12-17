import OMAStatements.S_mo_231065

open OMA.S_mo_231065

private lemma plucker2_add_right {K I : Type*} [Field K] (u v1 v2 : I → K) (i j : I) :
    plucker2 u (fun r => v1 r + v2 r) i j = plucker2 u v1 i j + plucker2 u v2 i j := by
  unfold plucker2
  rw [mul_add, mul_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  ac_rfl

private lemma plucker2_add_left {K I : Type*} [Field K] (u1 u2 v : I → K) (i j : I) :
    plucker2 (fun r => u1 r + u2 r) v i j = plucker2 u1 v i j + plucker2 u2 v i j := by
  unfold plucker2
  rw [add_mul, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  ac_rfl

private lemma plucker2_smul_left {K I : Type*} [Field K] (c : K) (u v : I → K) (i j : I) :
    plucker2 (fun r => c * u r) v i j = c * plucker2 u v i j := by
  unfold plucker2
  rw [mul_sub, mul_assoc, mul_assoc]

private lemma plucker2_smul_right {K I : Type*} [Field K] (c : K) (u v : I → K) (i j : I) :
    plucker2 u (fun r => c * v r) i j = c * plucker2 u v i j := by
  unfold plucker2
  dsimp only
  rw [mul_sub, mul_left_comm (u i), mul_left_comm (u j)]

private lemma plucker2_self {K I : Type*} [Field K] (u : I → K) (i j : I) :
    plucker2 u u i j = 0 := by
  unfold plucker2
  rw [mul_comm (u j) (u i), sub_self]

private lemma plucker2_swap {K I : Type*} [Field K] (u v : I → K) (i j : I) :
    plucker2 v u i j = -plucker2 u v i j := by
  unfold plucker2
  rw [neg_sub, mul_comm (v i) (u j), mul_comm (v j) (u i)]

private lemma plucker3_eq_expand {K I : Type*} [Field K] (u v w : I → K) (i j k : I) :
    plucker3 u v w i j k =
      u i * plucker2 v w j k - u j * plucker2 v w i k + u k * plucker2 v w i j :=
  rfl

private lemma plucker3_add_1 {K I : Type*} [Field K] (u1 u2 v w : I → K) (i j k : I) :
    plucker3 (fun r => u1 r + u2 r) v w i j k =
      plucker3 u1 v w i j k + plucker3 u2 v w i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand, plucker3_eq_expand]
  rw [add_mul, add_mul, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  ac_rfl

private lemma plucker3_add_2 {K I : Type*} [Field K] (u v1 v2 w : I → K) (i j k : I) :
    plucker3 u (fun r => v1 r + v2 r) w i j k =
      plucker3 u v1 w i j k + plucker3 u v2 w i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand, plucker3_eq_expand]
  rw [plucker2_add_left, plucker2_add_left, plucker2_add_left]
  rw [mul_add, mul_add, mul_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  ac_rfl

private lemma plucker3_add_3 {K I : Type*} [Field K] (u v w1 w2 : I → K) (i j k : I) :
    plucker3 u v (fun r => w1 r + w2 r) i j k =
      plucker3 u v w1 i j k + plucker3 u v w2 i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand, plucker3_eq_expand]
  rw [plucker2_add_right, plucker2_add_right, plucker2_add_right]
  rw [mul_add, mul_add, mul_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  ac_rfl

private lemma plucker3_smul_1 {K I : Type*} [Field K] (c : K) (u v w : I → K) (i j k : I) :
    plucker3 (fun r => c * u r) v w i j k = c * plucker3 u v w i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand, mul_add, mul_sub, mul_assoc, mul_assoc, mul_assoc]

private lemma plucker3_smul_2 {K I : Type*} [Field K] (c : K) (u v w : I → K) (i j k : I) :
    plucker3 u (fun r => c * v r) w i j k = c * plucker3 u v w i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand]
  rw [plucker2_smul_left, plucker2_smul_left, plucker2_smul_left]
  rw [mul_add, mul_sub, mul_left_comm (u i), mul_left_comm (u j), mul_left_comm (u k)]

private lemma plucker3_smul_3 {K I : Type*} [Field K] (c : K) (u v w : I → K) (i j k : I) :
    plucker3 u v (fun r => c * w r) i j k = c * plucker3 u v w i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand]
  rw [plucker2_smul_right, plucker2_smul_right, plucker2_smul_right]
  rw [mul_add, mul_sub, mul_left_comm (u i), mul_left_comm (u j), mul_left_comm (u k)]

private lemma plucker3_sub_3 {K I : Type*} [Field K] (u v w1 w2 : I → K) (i j k : I) :
    plucker3 u v (fun r => w1 r - w2 r) i j k =
      plucker3 u v w1 i j k - plucker3 u v w2 i j k := by
  have hfun : (fun r => w1 r - w2 r) = (fun r => w1 r + (-1) * w2 r) := by
    funext r
    rw [sub_eq_add_neg, neg_one_mul]
  rw [hfun, plucker3_add_3, plucker3_smul_3, neg_one_mul, ← sub_eq_add_neg]

private lemma plucker3_self_23 {K I : Type*} [Field K] (u v : I → K) (i j k : I) :
    plucker3 u v v i j k = 0 := by
  rw [plucker3_eq_expand, plucker2_self, plucker2_self, plucker2_self]
  rw [mul_zero, mul_zero, mul_zero, sub_self, add_zero]

private lemma plucker3_swap_23 {K I : Type*} [Field K] (u v w : I → K) (i j k : I) :
    plucker3 u w v i j k = -plucker3 u v w i j k := by
  rw [plucker3_eq_expand, plucker3_eq_expand]
  rw [plucker2_swap v w j k, plucker2_swap v w i k, plucker2_swap v w i j]
  simp only [mul_neg, sub_eq_add_neg, neg_add, neg_neg]

private lemma plucker3_swap_12 {K I : Type*} [Field K] (u v w : I → K) (i j k : I) :
    plucker3 v u w i j k = -plucker3 u v w i j k := by
  unfold plucker3
  rw [mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have t1 : v i * (u j * w k) = u j * (v i * w k) := by ac_rfl
  have t2 : v i * (u k * w j) = u k * (v i * w j) := by ac_rfl
  have t3 : v j * (u i * w k) = u i * (v j * w k) := by ac_rfl
  have t4 : v j * (u k * w i) = u k * (v j * w i) := by ac_rfl
  have t5 : v k * (u i * w j) = u i * (v k * w j) := by ac_rfl
  have t6 : v k * (u j * w i) = u j * (v k * w i) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6]
  ac_rfl

private lemma plucker3_self_12 {K I : Type*} [Field K] (u w : I → K) (i j k : I) :
    plucker3 u u w i j k = 0 := by
  unfold plucker3
  rw [mul_sub, mul_sub, mul_sub]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h1 : u j * (u i * w k) = u i * (u j * w k) := by ac_rfl
  have h2 : u k * (u i * w j) = u i * (u k * w j) := by ac_rfl
  have h3 : u k * (u j * w i) = u j * (u k * w i) := by ac_rfl
  rw [h1, h2, h3]
  have s1 : u i * (u j * w k) + -(u i * (u j * w k)) = 0 := add_neg_cancel _
  have s2 : u i * (u k * w j) + -(u i * (u k * w j)) = 0 := add_neg_cancel _
  have s3 : u j * (u k * w i) + -(u j * (u k * w i)) = 0 := add_neg_cancel _
  calc
    u i * (u j * w k) + -(u i * (u k * w j)) +
        (-(u i * (u j * w k)) + u j * (u k * w i)) +
        (u i * (u k * w j) + -(u j * (u k * w i)))
      = (u i * (u j * w k) + -(u i * (u j * w k))) +
        (u i * (u k * w j) + -(u i * (u k * w j))) +
        (u j * (u k * w i) + -(u j * (u k * w i))) := by ac_rfl
    _ = 0 := by rw [s1, s2, s3, add_zero, add_zero]

private lemma plucker3_self_13 {K I : Type*} [Field K] (u v : I → K) (i j k : I) :
    plucker3 u v u i j k = 0 := by
  rw [plucker3_swap_23, plucker3_self_12, neg_zero]

private lemma plucker3_cyclic {K I : Type*} [Field K] (u v w : I → K) (i j k : I) :
    plucker3 v w u i j k = plucker3 u v w i j k := by
  rw [plucker3_swap_23, plucker3_swap_12, neg_neg]

private lemma plucker3_swap_13 {K I : Type*} [Field K] (u v w : I → K) (i j k : I) :
    plucker3 w v u i j k = -plucker3 u v w i j k := by
  rw [plucker3_swap_12, plucker3_cyclic]

private lemma plucker3_cofactor_eq {K I : Type*} [Field K] (u v w : I → K) (i0 j0 k : I) :
    plucker2 v w i0 j0 * u k + (-plucker2 u w i0 j0) * v k + plucker2 u v i0 j0 * w k =
      plucker3 u v w k i0 j0 := by
  unfold plucker2 plucker3
  rw [sub_mul, neg_sub, sub_mul, sub_mul, mul_sub, mul_sub, mul_sub]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  have h1 : v i0 * w j0 * u k = u k * (v i0 * w j0) := by ac_rfl
  have h2 : v j0 * w i0 * u k = u k * (v j0 * w i0) := by ac_rfl
  have h3 : u j0 * w i0 * v k = u j0 * (v k * w i0) := by ac_rfl
  have h4 : u i0 * w j0 * v k = u i0 * (v k * w j0) := by ac_rfl
  have h5 : u i0 * v j0 * w k = u i0 * (v j0 * w k) := by ac_rfl
  have h6 : u j0 * v i0 * w k = u j0 * (v i0 * w k) := by ac_rfl
  rw [h1, h2, h3, h4, h5, h6]
  ac_rfl

private lemma linDep2_iff {K I : Type*} [Field K] (u v : I → K) :
    LinDep2 u v ↔ ∀ i j : I, plucker2 u v i j = 0 := by
  constructor
  · rintro ⟨a, b, hab, hrel⟩ i j
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 => hab (Prod.ext ha hb0)
      have hv : ∀ r, v r = 0 := by
        intro r
        have hr := hrel r
        rw [ha, zero_mul, zero_add] at hr
        exact (mul_eq_zero.mp hr).resolve_left hb
      unfold plucker2
      rw [hv i, hv j, mul_zero, mul_zero, sub_self]
    · have hmul : a * plucker2 u v i j = 0 := by
        rw [← plucker2_smul_left]
        have hfun : (fun r => a * u r) = (fun r => (-b) * v r) := by
          funext r
          have hr := eq_neg_of_add_eq_zero_left (hrel r)
          rw [hr, neg_mul]
        rw [hfun, plucker2_smul_left, plucker2_self, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left ha
  · intro hzero
    by_cases hu : ∀ i : I, u i = 0
    · refine ⟨1, 0, by intro h; exact one_ne_zero (congrArg Prod.fst h), fun i => ?_⟩
      rw [hu i, mul_zero, zero_mul, add_zero]
    · have hex : ∃ i0 : I, u i0 ≠ 0 := by
        by_contra hnone
        apply hu
        intro i
        by_contra hne
        exact hnone ⟨i, hne⟩
      rcases hex with ⟨i0, hi0⟩
      refine ⟨-v i0, u i0, by intro h; exact hi0 (congrArg Prod.snd h), fun j => ?_⟩
      have hij := hzero i0 j
      unfold plucker2 at hij
      calc (-v i0) * u j + u i0 * v j
          = u i0 * v j - u j * v i0 := by
              rw [neg_mul, mul_comm (v i0) (u j), add_comm, ← sub_eq_add_neg]
        _ = 0 := hij

private lemma linDep3_iff {K I : Type*} [Field K] (u v w : I → K) :
    LinDep3 u v w ↔ ∀ i j k : I, plucker3 u v w i j k = 0 := by
  constructor
  · rintro ⟨a, b, c, habc, hrel⟩ i j k
    by_cases ha : a ≠ 0
    · have hmul : a * plucker3 u v w i j k = 0 := by
        rw [← plucker3_smul_1]
        have hfun : (fun r => a * u r) = (fun r => (-b) * v r + (-c) * w r) := by
          funext r
          have hr := hrel r
          rw [add_assoc] at hr
          have hr' := eq_neg_of_add_eq_zero_left hr
          rw [hr', neg_add, neg_mul, neg_mul]
        rw [hfun, plucker3_add_1, plucker3_smul_1, plucker3_smul_1,
          plucker3_self_12, plucker3_self_13, mul_zero, mul_zero, add_zero]
      exact (mul_eq_zero.mp hmul).resolve_left ha
    · have ha0 : a = 0 := by_contra ha
      by_cases hb : b ≠ 0
      · have hmul : b * plucker3 u v w i j k = 0 := by
          rw [← plucker3_smul_2]
          have hfun : (fun r => b * v r) = (fun r => (-c) * w r) := by
            funext r
            have hr := hrel r
            rw [ha0, zero_mul, zero_add] at hr
            rw [eq_neg_of_add_eq_zero_left hr, neg_mul]
          rw [hfun, plucker3_smul_2, plucker3_self_23, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left hb
      · have hb0 : b = 0 := by_contra hb
        have hc : c ≠ 0 := by
          intro hc0
          exact habc (Prod.ext ha0 (Prod.ext hb0 hc0))
        have hw : ∀ r, w r = 0 := by
          intro r
          have hr := hrel r
          rw [ha0, hb0, zero_mul, zero_mul, add_zero, zero_add] at hr
          exact (mul_eq_zero.mp hr).resolve_left hc
        unfold plucker3
        rw [hw i, hw j, hw k]
        simp only [mul_zero, sub_self, add_zero]
  · intro hzero
    by_cases h2 : ∀ i j : I, plucker2 u v i j = 0
    · rcases (linDep2_iff u v).mpr h2 with ⟨a, b, hab, hrel⟩
      refine ⟨a, b, 0, ?_, fun i => ?_⟩
      · intro h0
        apply hab
        exact Prod.ext (congrArg (fun p : K × K × K => p.1) h0)
          (congrArg (fun p : K × K × K => p.2.1) h0)
      · rw [zero_mul, add_zero]
        exact hrel i
    · have hex : ∃ i0 j0 : I, plucker2 u v i0 j0 ≠ 0 := by
        by_contra hnone
        apply h2
        intro i j
        by_contra hne
        exact hnone ⟨i, j, hne⟩
      rcases hex with ⟨i0, j0, hij⟩
      refine ⟨plucker2 v w i0 j0, -plucker2 u w i0 j0, plucker2 u v i0 j0, ?_, fun k => ?_⟩
      · intro h0
        exact hij (congrArg (fun p : K × K × K => p.2.2) h0)
      · rw [plucker3_cofactor_eq, hzero k i0 j0]

private lemma strict_collinear_obstruction {K I : Type*} [Field K] (u v : I → K)
    (hind : ¬ LinDep2 u v) :
    ¬ LinDep2 u (fun i => u i + v i) ∧
    ¬ LinDep2 v (fun i => u i + v i) ∧
    (∀ i j k : I, plucker3 u v (fun r => u r + v r) i j k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b, hab, hrel⟩
    apply hind
    refine ⟨a + b, b, ?_, fun i => ?_⟩
    · intro h0
      have hb0 : b = 0 := congrArg Prod.snd h0
      have hab0 : a + b = 0 := congrArg Prod.fst h0
      rw [hb0, add_zero] at hab0
      exact hab (Prod.ext hab0 hb0)
    · have hi := hrel i
      rw [mul_add, ← add_assoc, ← add_mul] at hi
      exact hi
  · rintro ⟨a, b, hab, hrel⟩
    apply hind
    refine ⟨b, a + b, ?_, fun i => ?_⟩
    · intro h0
      have hb0 : b = 0 := congrArg Prod.fst h0
      have hab0 : a + b = 0 := congrArg Prod.snd h0
      rw [hb0, add_zero] at hab0
      exact hab (Prod.ext hab0 hb0)
    · have hi := hrel i
      rw [mul_add] at hi
      calc b * u i + (a + b) * v i
          = a * v i + (b * u i + b * v i) := by rw [add_mul]; ac_rfl
        _ = 0 := hi
  · intro i j k
    rw [plucker3_add_3, plucker3_self_13, plucker3_self_23, add_zero]

private lemma pairwise_diagonal_resolution {K I : Type*} [Field K]
    (u0 w v3 : I → K) (t : K) (i j k : I) :
    plucker3 u0 (fun r => u0 r + t * w r) v3 i j k = t * plucker3 u0 w v3 i j k := by
  rw [plucker3_add_2, plucker3_self_12, zero_add, plucker3_smul_2]

private lemma small_diagonal_expansion {K I : Type*} [Field K]
    (p0 w1 w2 q1 q2 : I → K) (ε : K) (i j k : I) :
    plucker3 p0
      (fun r => p0 r + ε * w1 r + ε * ε * q1 r)
      (fun r => p0 r + ε * w2 r + ε * ε * q2 r) i j k =
      (ε * ε) * plucker3 p0 w1 w2 i j k +
      (ε * ε * ε) * (plucker3 p0 w1 q2 i j k + plucker3 p0 q1 w2 i j k) +
      (ε * ε * ε * ε) * plucker3 p0 q1 q2 i j k := by
  rw [plucker3_add_2, plucker3_add_2, plucker3_self_12, zero_add]
  rw [plucker3_add_3, plucker3_add_3, plucker3_self_13, zero_add]
  rw [plucker3_add_3, plucker3_add_3, plucker3_self_13, zero_add]
  rw [plucker3_smul_2, plucker3_smul_3, plucker3_smul_2, plucker3_smul_3]
  rw [plucker3_smul_2, plucker3_smul_3, plucker3_smul_2, plucker3_smul_3]
  rw [mul_add]
  simp only [← mul_assoc]
  ac_rfl

private lemma small_diagonal_collinear {K I : Type*} [Field K]
    (p0 w1 q1 q2 : I → K) (ε lam : K) (i j k : I) :
    plucker3 p0
      (fun r => p0 r + ε * w1 r + ε * ε * q1 r)
      (fun r => p0 r + ε * (lam * w1 r) + ε * ε * q2 r) i j k =
      (ε * ε * ε) * plucker3 p0 w1 (fun r => q2 r - lam * q1 r) i j k +
      (ε * ε * ε * ε) * plucker3 p0 q1 q2 i j k := by
  rw [small_diagonal_expansion p0 w1 (fun r => lam * w1 r) q1 q2 ε i j k]
  rw [plucker3_smul_3 lam p0 w1 w1, plucker3_self_23, mul_zero, mul_zero, zero_add]
  rw [plucker3_sub_3, plucker3_smul_3 lam p0 w1 q1]
  rw [plucker3_smul_3 lam p0 q1 w1, plucker3_swap_23 p0 w1 q1, mul_neg, ← sub_eq_add_neg]

private lemma vandermonde3_scalar {K : Type*} [Field K] (t1 t2 t3 : K) :
    t2 * (t3 * t3) + -(t2 * t2 * t3) +
      (-(t1 * (t3 * t3)) + t1 * t1 * t3) +
      (t1 * (t2 * t2) + -(t1 * t1 * t2)) =
    (t2 - t1) * (t3 - t1) * (t3 - t2) := by
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, neg_add, neg_neg]
  have h1 : t2 * t3 * t3 = t2 * (t3 * t3) := by ac_rfl
  have h2 : t2 * t3 * t2 = t2 * t2 * t3 := by ac_rfl
  have h3 : t1 * t3 * t3 = t1 * (t3 * t3) := by ac_rfl
  have h5 : t2 * t1 * t2 = t1 * (t2 * t2) := by ac_rfl
  have h7 : t2 * t1 * t3 = t1 * t3 * t2 := by ac_rfl
  rw [h1, h2, h3, h5, h7]
  have hcancel : -(t1 * t3 * t2) + t1 * t3 * t2 = 0 := neg_add_cancel _
  calc
    t2 * (t3 * t3) + -(t2 * t2 * t3) +
        (-(t1 * (t3 * t3)) + t1 * t1 * t3) +
        (t1 * (t2 * t2) + -(t1 * t1 * t2))
      = t2 * (t3 * t3) + -(t2 * t2 * t3) +
        (-(t1 * (t3 * t3)) + t1 * t1 * t3) +
        (t1 * (t2 * t2) + -(t1 * t1 * t2)) +
        (-(t1 * t3 * t2) + t1 * t3 * t2) := by rw [hcancel, add_zero]
    _ = t2 * (t3 * t3) + -(t1 * (t3 * t3)) + (-(t1 * t3 * t2) + t1 * t1 * t3) +
        (-(t2 * t2 * t3) + t1 * t3 * t2 + (t1 * (t2 * t2) + -(t1 * t1 * t2))) := by ac_rfl

private lemma plucker3_jet_expand {K I : Type*} [Field K]
    (p0 w q : I → K) (t1 t2 t3 : K) (i j k : I) :
    plucker3
      (fun r => p0 r + t1 * w r + t1 * t1 * q r)
      (fun r => p0 r + t2 * w r + t2 * t2 * q r)
      (fun r => p0 r + t3 * w r + t3 * t3 * q r) i j k =
    (t2 - t1) * (t3 - t1) * (t3 - t2) * plucker3 p0 w q i j k := by
  have h3 : ∀ (a b : I → K),
      plucker3 a b (fun r => p0 r + t3 * w r + t3 * t3 * q r) i j k =
      plucker3 a b p0 i j k + t3 * plucker3 a b w i j k +
        (t3 * t3) * plucker3 a b q i j k := by
    intro a b
    rw [plucker3_add_3, plucker3_add_3, plucker3_smul_3, plucker3_smul_3]
  have h23 : ∀ (a : I → K),
      plucker3 a
        (fun r => p0 r + t2 * w r + t2 * t2 * q r)
        (fun r => p0 r + t3 * w r + t3 * t3 * q r) i j k =
      (plucker3 a p0 p0 i j k + t3 * plucker3 a p0 w i j k + (t3 * t3) * plucker3 a p0 q i j k) +
      t2 * (plucker3 a w p0 i j k + t3 * plucker3 a w w i j k + (t3 * t3) * plucker3 a w q i j k) +
      (t2 * t2) * (plucker3 a q p0 i j k + t3 * plucker3 a q w i j k + (t3 * t3) * plucker3 a q q i j k) := by
    intro a
    rw [plucker3_add_2, plucker3_add_2, plucker3_smul_2, plucker3_smul_2, h3, h3, h3]
  rw [plucker3_add_1, plucker3_add_1, plucker3_smul_1, plucker3_smul_1, h23, h23, h23]
  simp only [plucker3_self_12, plucker3_self_13, plucker3_self_23,
    mul_zero, zero_add, add_zero]
  rw [plucker3_swap_23 p0 w q, plucker3_swap_12 p0 w q,
    plucker3_cyclic p0 w q, plucker3_swap_13 p0 w q]
  rw [plucker3_cyclic w q p0, plucker3_cyclic p0 w q]
  rw [← vandermonde3_scalar t1 t2 t3]
  simp only [add_mul, mul_add, mul_neg, neg_mul, ← mul_assoc]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I _ u v w
    exact ⟨linDep2_iff u v, linDep3_iff u v w, strict_collinear_obstruction u v⟩
  · intro K I _ u0 w v3 t i j k
    exact pairwise_diagonal_resolution u0 w v3 t i j k
  · intro K I _ p0 w1 w2 q1 q2 ε lam i j k
    exact ⟨small_diagonal_expansion p0 w1 w2 q1 q2 ε i j k,
      small_diagonal_collinear p0 w1 q1 q2 ε lam i j k⟩
  · intro K I _ p0 w q t1 t2 t3 i j k
    exact plucker3_jet_expand p0 w q t1 t2 t3 i j k
