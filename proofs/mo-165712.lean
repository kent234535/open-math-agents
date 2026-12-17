import OMAStatements.S_mo_165712

namespace OMA.S_mo_165712.Proof

private theorem add_zero (R : F2Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem mul_one (R : F2Ring) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem mul_zero (R : F2Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

private theorem sumRange_zero_of_all (R : F2Ring) (m : Nat) (f : Nat → R.Carrier)
    (h : ∀ i, i < m → f i = R.zero) : sumRange R m f = R.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), R.zero_add]

private theorem sumRange_congr (R : F2Ring) (m : Nat) (f g : Nat → R.Carrier)
    (h : ∀ i, i < m → f i = g i) : sumRange R m f = sumRange R m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumRange_split (R : F2Ring) (a b : Nat) (f : Nat → R.Carrier) :
    sumRange R (a + b) f = R.add (sumRange R a f) (sumRange R b (fun i => f (a + i))) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumRange, add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [sumRange]
    rw [ih, R.add_assoc]

private theorem sumRange_succ_front (R : F2Ring) (m : Nat) (f : Nat → R.Carrier) :
    sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun i => f (i + 1))) := by
  induction m with
  | zero =>
    simp only [sumRange, R.zero_add, add_zero]
  | succ m ih =>
    change R.add (sumRange R (m + 1) f) (f (m + 1)) =
      R.add (f 0) (R.add (sumRange R m (fun i => f (i + 1))) (f (m + 1)))
    rw [ih, R.add_assoc]

private theorem sumRange_rev (R : F2Ring) (m : Nat) (f : Nat → R.Carrier) :
    sumRange R m (fun i => f (m - 1 - i)) = sumRange R m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ_front]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have hcongr :
        sumRange R m (fun i => f (m + 1 - 1 - (i + 1))) =
        sumRange R m (fun i => f (m - 1 - i)) := by
      apply sumRange_congr
      intro i _
      have hi : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
      rw [hi]
    rw [hcongr, ih, R.add_comm]
    rfl

private theorem whitneySum_trivialLine (R : F2Ring) (v : Nat → R.Carrier) (k : Nat) :
    whitneySum R v (trivialLineSW R) k = v k := by
  unfold whitneySum
  simp only [sumRange]
  have hzero : sumRange R k (fun i => R.mul (v i) (trivialLineSW R (k - i))) = R.zero := by
    apply sumRange_zero_of_all
    intro i hi
    have hsub : k - i = (k - i - 1) + 1 := by omega
    rw [hsub]
    simp only [trivialLineSW]
    exact mul_zero R (v i)
  rw [hzero, R.zero_add]
  have hkk : k - k = 0 := by omega
  rw [hkk]
  simp only [trivialLineSW]
  exact mul_one R (v k)

private theorem mappingTorus_total_eq_vert (R : F2Ring) (n : Nat)
    (M : OrientedMappingTorusSW R n) (k : Nat) : M.total k = M.vert k := by
  rw [M.bundle_split k, whitneySum_trivialLine]

private theorem mappingTorus_top_vanish (R : F2Ring) (n : Nat)
    (M : OrientedMappingTorusSW R n) (k : Nat) (hk : n ≤ k) : M.total k = R.zero := by
  rw [mappingTorus_total_eq_vert, M.vert_rank k hk]

private theorem whitneySum_sq_odd (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero := by
  unfold whitneySum
  have hlen : 2 * r + 1 + 1 = (r + 1) + (r + 1) := by omega
  rw [hlen, sumRange_split]
  have hmatch :
      sumRange R (r + 1) (fun i => R.mul (w (r + 1 + i)) (w (2 * r + 1 - (r + 1 + i)))) =
      sumRange R (r + 1) (fun i => R.mul (w (r + 1 - 1 - i)) (w (2 * r + 1 - (r + 1 - 1 - i)))) := by
    apply sumRange_congr
    intro i hi
    have h1 : 2 * r + 1 - (r + 1 + i) = r + 1 - 1 - i := by omega
    have h2 : r + 1 + i = 2 * r + 1 - (r + 1 - 1 - i) := by omega
    rw [h1, h2, R.mul_comm]
  rw [hmatch, sumRange_rev R (r + 1) (fun i => R.mul (w i) (w (2 * r + 1 - i))), R.add_self]

private theorem whitneySum_sq_even (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  unfold whitneySum
  have hlen : 2 * r + 1 = (r + 1) + r := by omega
  rw [hlen, sumRange_split]
  have hmatch :
      sumRange R r (fun i => R.mul (w (r + 1 + i)) (w (2 * r - (r + 1 + i)))) =
      sumRange R r (fun i => R.mul (w (r - 1 - i)) (w (2 * r - (r - 1 - i)))) := by
    apply sumRange_congr
    intro i hi
    have h1 : 2 * r - (r + 1 + i) = r - 1 - i := by omega
    have h2 : r + 1 + i = 2 * r - (r - 1 - i) := by omega
    rw [h1, h2, R.mul_comm]
  rw [hmatch, sumRange_rev R r (fun i => R.mul (w i) (w (2 * r - i)))]
  simp only [sumRange]
  have hrr : 2 * r - r = r := by omega
  rw [hrr, R.add_comm (sumRange R r _) (R.mul (w r) (w r)), R.add_assoc, R.add_self, add_zero]

private theorem pontryagin_mappingTorus (R : F2Ring) (n : Nat)
    (M : OrientedMappingTorusSW R n) (k : Nat) :
    pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) ∧
    (n ≤ 2 * k → pontryaginMod2 R M.total k = R.zero) := by
  have hsq : pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) := by
    unfold pontryaginMod2
    have h4 : 4 * k = 2 * (2 * k) := by omega
    rw [h4]
    exact whitneySum_sq_even R M.total (2 * k)
  refine ⟨hsq, ?_⟩
  intro hk
  rw [hsq, mappingTorus_top_vanish R n M (2 * k) hk, R.zero_mul]

end OMA.S_mo_165712.Proof

theorem OMA.solution : type_of% @OMA.S_mo_165712.main :=
  ⟨OMA.S_mo_165712.Proof.mappingTorus_total_eq_vert,
   OMA.S_mo_165712.Proof.mappingTorus_top_vanish,
   fun R w r =>
     ⟨OMA.S_mo_165712.Proof.whitneySum_sq_odd R w r,
      OMA.S_mo_165712.Proof.whitneySum_sq_even R w r⟩,
   OMA.S_mo_165712.Proof.pontryagin_mappingTorus⟩
