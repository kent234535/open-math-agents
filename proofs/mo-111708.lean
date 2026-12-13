import OMAStatements.S_mo_111708

namespace OMA.P_mo_111708

open OMA.S_mo_111708

private lemma eq_of_sub_eq_zero_ring {R : Type} [CommRing R] {a b : R} (h : a - b = 0) :
    a = b :=
  sub_eq_zero.mp h

private lemma neg_add_eq_zero_iff {R : Type} [CommRing R] {a b : R} (h : -a + b = 0) :
    a = b := by
  have h1 : b - a = 0 := by rw [sub_eq_add_neg, add_comm]; exact h
  exact (sub_eq_zero.mp h1).symm

private lemma e7_grad_kernel {R : Type} [CommRing R] (x : Fin 7 → R)
    (hg : ∀ i, gradE7 x i = 0) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5 ∧
      x 5 + x 5 = 0 ∧ qE7 x = x 5 * x 5 := by
  have h0 : 2 * x 0 - x 1 = 0 := hg ⟨0, by decide⟩
  have h1 : -x 0 + 2 * x 1 - x 2 = 0 := hg ⟨1, by decide⟩
  have h2 : -x 1 + 2 * x 2 - x 3 - x 6 = 0 := hg ⟨2, by decide⟩
  have h3 : -x 2 + 2 * x 3 - x 4 = 0 := hg ⟨3, by decide⟩
  have h4 : -x 3 + 2 * x 4 - x 5 = 0 := hg ⟨4, by decide⟩
  have h5 : -x 4 + 2 * x 5 = 0 := hg ⟨5, by decide⟩
  have h6 : -x 2 + 2 * x 6 = 0 := hg ⟨6, by decide⟩
  have hx1 : x 1 = x 0 + x 0 := by
    have := (eq_of_sub_eq_zero_ring h0).symm
    rwa [two_mul] at this
  have hx2_0 : x 2 = x 0 + x 0 + x 0 := by
    have h1' : -x 0 + 2 * x 1 = x 2 := eq_of_sub_eq_zero_ring h1
    rw [← h1', hx1, two_mul, ← add_assoc, ← add_assoc, ← add_assoc (-x 0) (x 0) (x 0),
      neg_add_cancel, zero_add]
  have hx2_6 : x 2 = x 6 + x 6 := by
    have := neg_add_eq_zero_iff h6
    rwa [two_mul] at this
  have hx4 : x 4 = x 5 + x 5 := by
    have := neg_add_eq_zero_iff h5
    rwa [two_mul] at this
  have hx3 : x 3 = x 5 + x 5 + x 5 := by
    have h4' : -x 3 + 2 * x 4 = x 5 := eq_of_sub_eq_zero_ring h4
    have h4'' : 2 * x 4 = x 3 + x 5 := by
      have := congrArg (fun t => x 3 + t) h4'
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx4, two_mul] at h4''
    have h4''' : (x 5 + x 5 + x 5) + x 5 = x 3 + x 5 := by
      simpa only [add_assoc] using h4''
    exact (add_right_cancel h4''').symm
  have hx2_5 : x 2 = x 5 + x 5 + x 5 + x 5 := by
    have h3' : -x 2 + 2 * x 3 = x 4 := eq_of_sub_eq_zero_ring h3
    have h3'' : 2 * x 3 = x 2 + x 4 := by
      have := congrArg (fun t => x 2 + t) h3'
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx3, hx4, two_mul] at h3''
    have h3''' : (x 5 + x 5 + x 5 + x 5) + (x 5 + x 5) = x 2 + (x 5 + x 5) := by
      simpa only [add_assoc] using h3''
    exact (add_right_cancel h3''').symm
  have hx6_rel : x 6 + (x 5 + x 5 + x 5) = x 0 + x 0 + x 0 + x 0 := by
    have h2a : -x 1 + 2 * x 2 - x 3 = x 6 := eq_of_sub_eq_zero_ring h2
    have h2b : -x 1 + 2 * x 2 = x 6 + x 3 := by
      rw [← h2a, sub_add_cancel]
    have h2c : 2 * x 2 = x 1 + (x 6 + x 3) := by
      have := congrArg (fun t => x 1 + t) h2b
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx1, hx2_0, hx3, two_mul] at h2c
    have h2d : (x 0 + x 0) + (x 0 + x 0 + x 0 + x 0) =
        (x 0 + x 0) + (x 6 + (x 5 + x 5 + x 5)) := by
      simpa only [add_assoc] using h2c
    exact (add_left_cancel h2d).symm
  have h50_65 : x 0 + x 0 + x 0 + x 0 + x 0 = x 5 + x 5 + x 5 + x 5 + x 5 + x 5 := by
    have hd : (x 6 + (x 5 + x 5 + x 5)) + (x 6 + (x 5 + x 5 + x 5)) =
        (x 0 + x 0 + x 0 + x 0) + (x 0 + x 0 + x 0 + x 0) :=
      congrArg (fun t => t + t) hx6_rel
    have hlhs : (x 6 + (x 5 + x 5 + x 5)) + (x 6 + (x 5 + x 5 + x 5)) =
        (x 6 + x 6) + (x 5 + x 5 + x 5 + x 5 + x 5 + x 5) := by
      ac_rfl
    rw [hlhs, ← hx2_6, hx2_0] at hd
    have hd' : (x 0 + x 0 + x 0) + (x 5 + x 5 + x 5 + x 5 + x 5 + x 5) =
        (x 0 + x 0 + x 0) + (x 0 + x 0 + x 0 + x 0 + x 0) := by
      simpa only [add_assoc] using hd
    exact (add_left_cancel hd').symm
  have h30_45 : x 0 + x 0 + x 0 = x 5 + x 5 + x 5 + x 5 := hx2_0.symm.trans hx2_5
  have hx0_25 : x 0 = x 5 + x 5 := by
    have h60_85 : (x 0 + x 0 + x 0) + (x 0 + x 0 + x 0) =
        (x 5 + x 5 + x 5 + x 5) + (x 5 + x 5 + x 5 + x 5) :=
      congrArg (fun t => t + t) h30_45
    have h60 : (x 0 + x 0 + x 0 + x 0 + x 0) + x 0 =
        (x 5 + x 5 + x 5 + x 5 + x 5 + x 5) + (x 5 + x 5) := by
      simpa only [add_assoc] using h60_85
    rw [h50_65] at h60
    exact add_left_cancel h60
  have h2x5 : x 5 + x 5 = 0 := by
    have h1' : (x 5 + x 5) + (x 5 + x 5) + (x 5 + x 5) = x 5 + x 5 + x 5 + x 5 := by
      simpa only [hx0_25] using h30_45
    have h2' : (x 5 + x 5 + x 5 + x 5) + (x 5 + x 5) = (x 5 + x 5 + x 5 + x 5) + 0 := by
      rw [add_zero]
      simpa only [add_assoc] using h1'
    exact add_left_cancel h2'
  have rx0 : x 0 = 0 := hx0_25.trans h2x5
  have rx1 : x 1 = 0 := by rw [hx1, rx0, add_zero]
  have rx2 : x 2 = 0 := by rw [hx2_0, rx0, add_zero, add_zero]
  have rx4 : x 4 = 0 := hx4.trans h2x5
  have rx3 : x 3 = x 5 := by rw [hx3, h2x5, zero_add]
  have rx6 : x 6 = x 5 := by
    have hx6a : x 6 + x 5 = 0 := by
      rw [rx0, add_zero, add_zero, add_zero, h2x5, zero_add] at hx6_rel
      exact hx6_rel
    have hsum : x 6 + x 5 = x 5 + x 5 := hx6a.trans h2x5.symm
    exact add_right_cancel hsum
  have rq : qE7 x = x 5 * x 5 := by
    unfold qE7
    rw [rx0, rx1, rx2, rx4, rx3, rx6]
    simp only [zero_mul, mul_zero, zero_add, add_zero, sub_zero]
    rw [← add_mul, h2x5, zero_mul, zero_add]
  exact ⟨rx0, rx1, rx2, rx4, rx3, rx6, h2x5, rq⟩

private lemma e7_smooth_domain {R : Type} [CommRing R] [NoZeroDivisors R] (x : Fin 7 → R)
    (hq : qE7 x = 0) (hg : ∀ i, gradE7 x i = 0) : ∀ i, x i = 0 := by
  obtain ⟨rx0, rx1, rx2, rx4, rx3, rx6, _, rq⟩ := e7_grad_kernel x hg
  have hsq : x 5 * x 5 = 0 := rq.symm.trans hq
  have rx5 : x 5 = 0 := (mul_eq_zero.mp hsq).elim id id
  intro i
  match i with
  | ⟨0, _⟩ => exact rx0
  | ⟨1, _⟩ => exact rx1
  | ⟨2, _⟩ => exact rx2
  | ⟨3, _⟩ => exact rx3.trans rx5
  | ⟨4, _⟩ => exact rx4
  | ⟨5, _⟩ => exact rx5
  | ⟨6, _⟩ => exact rx6.trans rx5

private lemma e8_smooth_commring {R : Type} [CommRing R] (x : Fin 8 → R)
    (hg : ∀ i, gradE8 x i = 0) : ∀ i, x i = 0 := by
  have h0 : 2 * x 0 - x 1 = 0 := hg ⟨0, by decide⟩
  have h1 : -x 0 + 2 * x 1 - x 2 = 0 := hg ⟨1, by decide⟩
  have h2 : -x 1 + 2 * x 2 - x 3 - x 7 = 0 := hg ⟨2, by decide⟩
  have h3 : -x 2 + 2 * x 3 - x 4 = 0 := hg ⟨3, by decide⟩
  have h4 : -x 3 + 2 * x 4 - x 5 = 0 := hg ⟨4, by decide⟩
  have h5 : -x 4 + 2 * x 5 - x 6 = 0 := hg ⟨5, by decide⟩
  have h6 : -x 5 + 2 * x 6 = 0 := hg ⟨6, by decide⟩
  have h7 : -x 2 + 2 * x 7 = 0 := hg ⟨7, by decide⟩
  have hx1 : x 1 = x 0 + x 0 := by
    have := (eq_of_sub_eq_zero_ring h0).symm
    rwa [two_mul] at this
  have hx2_0 : x 2 = x 0 + x 0 + x 0 := by
    have h1' : -x 0 + 2 * x 1 = x 2 := eq_of_sub_eq_zero_ring h1
    rw [← h1', hx1, two_mul, ← add_assoc, ← add_assoc, ← add_assoc (-x 0) (x 0) (x 0),
      neg_add_cancel, zero_add]
  have hx2_7 : x 2 = x 7 + x 7 := by
    have := neg_add_eq_zero_iff h7
    rwa [two_mul] at this
  have hx5 : x 5 = x 6 + x 6 := by
    have := neg_add_eq_zero_iff h6
    rwa [two_mul] at this
  have hx4 : x 4 = x 6 + x 6 + x 6 := by
    have h5' : -x 4 + 2 * x 5 = x 6 := eq_of_sub_eq_zero_ring h5
    have h5'' : 2 * x 5 = x 4 + x 6 := by
      have := congrArg (fun t => x 4 + t) h5'
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx5, two_mul] at h5''
    have h5''' : (x 6 + x 6 + x 6) + x 6 = x 4 + x 6 := by
      simpa only [add_assoc] using h5''
    exact (add_right_cancel h5''').symm
  have hx3 : x 3 = x 6 + x 6 + x 6 + x 6 := by
    have h4' : -x 3 + 2 * x 4 = x 5 := eq_of_sub_eq_zero_ring h4
    have h4'' : 2 * x 4 = x 3 + x 5 := by
      have := congrArg (fun t => x 3 + t) h4'
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx4, hx5, two_mul] at h4''
    have h4''' : (x 6 + x 6 + x 6 + x 6) + (x 6 + x 6) = x 3 + (x 6 + x 6) := by
      simpa only [add_assoc] using h4''
    exact (add_right_cancel h4''').symm
  have hx2_6 : x 2 = x 6 + x 6 + x 6 + x 6 + x 6 := by
    have h3' : -x 2 + 2 * x 3 = x 4 := eq_of_sub_eq_zero_ring h3
    have h3'' : 2 * x 3 = x 2 + x 4 := by
      have := congrArg (fun t => x 2 + t) h3'
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx3, hx4, two_mul] at h3''
    have h3''' : (x 6 + x 6 + x 6 + x 6 + x 6) + (x 6 + x 6 + x 6) = x 2 + (x 6 + x 6 + x 6) := by
      simpa only [add_assoc] using h3''
    exact (add_right_cancel h3''').symm
  have hx7_rel : x 7 + (x 6 + x 6 + x 6 + x 6) = x 0 + x 0 + x 0 + x 0 := by
    have h2a : -x 1 + 2 * x 2 - x 3 = x 7 := eq_of_sub_eq_zero_ring h2
    have h2b : -x 1 + 2 * x 2 = x 7 + x 3 := by rw [← h2a, sub_add_cancel]
    have h2c : 2 * x 2 = x 1 + (x 7 + x 3) := by
      have := congrArg (fun t => x 1 + t) h2b
      rw [← add_assoc, add_neg_cancel, zero_add] at this
      exact this
    rw [hx1, hx2_0, hx3, two_mul] at h2c
    have h2d : (x 0 + x 0) + (x 0 + x 0 + x 0 + x 0) =
        (x 0 + x 0) + (x 7 + (x 6 + x 6 + x 6 + x 6)) := by
      simpa only [add_assoc] using h2c
    exact (add_left_cancel h2d).symm
  have h50_86 : x 0 + x 0 + x 0 + x 0 + x 0 =
      x 6 + x 6 + x 6 + x 6 + x 6 + x 6 + x 6 + x 6 := by
    have hd : (x 7 + (x 6 + x 6 + x 6 + x 6)) + (x 7 + (x 6 + x 6 + x 6 + x 6)) =
        (x 0 + x 0 + x 0 + x 0) + (x 0 + x 0 + x 0 + x 0) :=
      congrArg (fun t => t + t) hx7_rel
    have hlhs : (x 7 + (x 6 + x 6 + x 6 + x 6)) + (x 7 + (x 6 + x 6 + x 6 + x 6)) =
        (x 7 + x 7) + (x 6 + x 6 + x 6 + x 6 + x 6 + x 6 + x 6 + x 6) := by
      ac_rfl
    rw [hlhs, ← hx2_7, hx2_0] at hd
    have hd' : (x 0 + x 0 + x 0) + (x 6 + x 6 + x 6 + x 6 + x 6 + x 6 + x 6 + x 6) =
        (x 0 + x 0 + x 0) + (x 0 + x 0 + x 0 + x 0 + x 0) := by
      simpa only [add_assoc] using hd
    exact (add_left_cancel hd').symm
  have h30_56 : x 0 + x 0 + x 0 = x 6 + x 6 + x 6 + x 6 + x 6 := hx2_0.symm.trans hx2_6
  have h20_36 : x 0 + x 0 = x 6 + x 6 + x 6 := by
    have h : (x 0 + x 0 + x 0) + (x 0 + x 0) =
        (x 6 + x 6 + x 6 + x 6 + x 6) + (x 6 + x 6 + x 6) := by
      simpa only [add_assoc] using h50_86
    rw [h30_56] at h
    exact add_left_cancel h
  have hx0_26 : x 0 = x 6 + x 6 := by
    have h : (x 0 + x 0) + x 0 = (x 6 + x 6 + x 6) + (x 6 + x 6) := by
      simpa only [add_assoc] using h30_56
    rw [h20_36] at h
    exact add_left_cancel h
  have rx6 : x 6 = 0 := by
    have h : (x 6 + x 6) + (x 6 + x 6) + (x 6 + x 6) = x 6 + x 6 + x 6 + x 6 + x 6 := by
      simpa only [hx0_26] using h30_56
    have h' : (x 6 + x 6 + x 6 + x 6 + x 6) + x 6 = (x 6 + x 6 + x 6 + x 6 + x 6) + 0 := by
      rw [add_zero]
      simpa only [add_assoc] using h
    exact add_left_cancel h'
  have rx0 : x 0 = 0 := by rw [hx0_26, rx6, add_zero]
  have rx1 : x 1 = 0 := by rw [hx1, rx0, add_zero]
  have rx2 : x 2 = 0 := by rw [hx2_0, rx0, add_zero, add_zero]
  have rx3 : x 3 = 0 := by rw [hx3, rx6, add_zero, add_zero, add_zero]
  have rx4 : x 4 = 0 := by rw [hx4, rx6, add_zero, add_zero]
  have rx5 : x 5 = 0 := by rw [hx5, rx6, add_zero]
  have rx7 : x 7 = 0 := by
    rw [rx0, rx6, add_zero, add_zero, add_zero, add_zero] at hx7_rel
    exact hx7_rel
  intro i
  match i with
  | ⟨0, _⟩ => exact rx0
  | ⟨1, _⟩ => exact rx1
  | ⟨2, _⟩ => exact rx2
  | ⟨3, _⟩ => exact rx3
  | ⟨4, _⟩ => exact rx4
  | ⟨5, _⟩ => exact rx5
  | ⟨6, _⟩ => exact rx6
  | ⟨7, _⟩ => exact rx7

private lemma int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at hmul

private lemma int_add_eq_zero_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have := Int.add_le_add_left hb a
    rw [Int.add_zero, h] at this
    exact this
  have haeq : a = 0 := Int.le_antisymm ha0 ha
  rw [haeq, Int.zero_add] at h
  exact ⟨haeq, h⟩

private lemma int_pos_mul_sq_nonneg (c a : Int) (hc : 0 ≤ c) : 0 ≤ c * (a * a) :=
  Int.mul_nonneg hc (int_sq_nonneg a)

private lemma int_sq_eq_zero_of_pos_mul {c a : Int} (hc : c ≠ 0) (h : c * (a * a) = 0) :
    a = 0 := by
  have hsq : a * a = 0 := (Int.mul_eq_zero.mp h).elim (fun h' => absurd h' hc) id
  exact (Int.mul_eq_zero.mp hsq).elim id id

private lemma int_mul_eq_zero_left {c a : Int} (hc : c ≠ 0) (h : c * a = 0) : a = 0 :=
  (Int.mul_eq_zero.mp h).elim (fun h' => absurd h' hc) id

private lemma sq_lin_sub (p q u v : Int) :
    (p * u - q * v) * (p * u - q * v) =
      (p * p) * (u * u) - (2 * p * q) * (u * v) + (q * q) * (v * v) := by
  have h1 : (p * u) * (p * u) = (p * p) * (u * u) := by
    rw [Int.mul_assoc, Int.mul_left_comm u p u, ← Int.mul_assoc]
  have h2 : (p * u) * (q * v) = (p * q) * (u * v) := by
    rw [Int.mul_assoc, Int.mul_left_comm u q v, ← Int.mul_assoc]
  have h3 : (q * v) * (p * u) = (p * q) * (u * v) := by
    rw [Int.mul_comm, h2]
  have h4 : (q * v) * (q * v) = (q * q) * (v * v) := by
    rw [Int.mul_assoc, Int.mul_left_comm v q v, ← Int.mul_assoc]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h1, h2, h3, h4]
  have h5 : (2 * p * q) * (u * v) = 2 * ((p * q) * (u * v)) := by
    simp only [Int.mul_assoc]
  rw [h5]
  omega

private lemma sq_sub_one (p u v : Int) :
    (p * u - v) * (p * u - v) = (p * p) * (u * u) - (2 * p) * (u * v) + v * v := by
  have h := sq_lin_sub p 1 u v
  simp only [Int.one_mul, Int.mul_one] at h
  exact h

private lemma e7_sos_identity (x : Fin 7 → Int) :
    24 * qE7 x =
      6 * ((2 * x 6 - x 2) * (2 * x 6 - x 2)) +
      6 * ((2 * x 0 - x 1) * (2 * x 0 - x 1)) +
      2 * ((3 * x 1 - 2 * x 2) * (3 * x 1 - 2 * x 2)) +
      6 * ((2 * x 5 - x 4) * (2 * x 5 - x 4)) +
      2 * ((3 * x 4 - 2 * x 3) * (3 * x 4 - 2 * x 3)) +
      ((4 * x 3 - 3 * x 2) * (4 * x 3 - 3 * x 2)) +
      (x 2 * x 2) := by
  unfold qE7
  rw [sq_sub_one 2 (x 6) (x 2), sq_sub_one 2 (x 0) (x 1), sq_lin_sub 3 2 (x 1) (x 2),
      sq_sub_one 2 (x 5) (x 4), sq_lin_sub 3 2 (x 4) (x 3), sq_lin_sub 4 3 (x 3) (x 2),
      Int.mul_comm (x 6) (x 2), Int.mul_comm (x 5) (x 4), Int.mul_comm (x 4) (x 3),
      Int.mul_comm (x 3) (x 2)]
  omega

private lemma e7_pointless_int (x : Fin 7 → Int) (hq : qE7 x = 0) : ∀ i, x i = 0 := by
  have hsum := e7_sos_identity x
  rw [hq, Int.mul_zero] at hsum
  have hsum0 := hsum.symm
  have n0 := int_pos_mul_sq_nonneg 6 (2 * x 6 - x 2) (by decide)
  have n1 := int_pos_mul_sq_nonneg 6 (2 * x 0 - x 1) (by decide)
  have n2 := int_pos_mul_sq_nonneg 2 (3 * x 1 - 2 * x 2) (by decide)
  have n3 := int_pos_mul_sq_nonneg 6 (2 * x 5 - x 4) (by decide)
  have n4 := int_pos_mul_sq_nonneg 2 (3 * x 4 - 2 * x 3) (by decide)
  have n5 := int_sq_nonneg (4 * x 3 - 3 * x 2)
  have n6 := int_sq_nonneg (x 2)
  have ⟨s5, z6⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4) n5) n6 hsum0
  have ⟨s4, z5⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4) n5 s5
  have ⟨s3, z4⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4 s4
  have ⟨s2, z3⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3 s3
  have ⟨s1, z2⟩ := int_add_eq_zero_of_nonneg (Int.add_nonneg n0 n1) n2 s2
  have ⟨z0, z1⟩ := int_add_eq_zero_of_nonneg n0 n1 s1
  have rx2 : x 2 = 0 := (Int.mul_eq_zero.mp z6).elim id id
  have e5 : 4 * x 3 - 3 * x 2 = 0 := (Int.mul_eq_zero.mp z5).elim id id
  have rx3 : x 3 = 0 := by
    rw [rx2, Int.mul_zero, Int.sub_zero] at e5
    exact int_mul_eq_zero_left (by decide) e5
  have e4 : 3 * x 4 - 2 * x 3 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z4
  have rx4 : x 4 = 0 := by
    rw [rx3, Int.mul_zero, Int.sub_zero] at e4
    exact int_mul_eq_zero_left (by decide) e4
  have e3 : 2 * x 5 - x 4 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z3
  have rx5 : x 5 = 0 := by
    rw [rx4, Int.sub_zero] at e3
    exact int_mul_eq_zero_left (by decide) e3
  have e2 : 3 * x 1 - 2 * x 2 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z2
  have rx1 : x 1 = 0 := by
    rw [rx2, Int.mul_zero, Int.sub_zero] at e2
    exact int_mul_eq_zero_left (by decide) e2
  have e1 : 2 * x 0 - x 1 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z1
  have rx0 : x 0 = 0 := by
    rw [rx1, Int.sub_zero] at e1
    exact int_mul_eq_zero_left (by decide) e1
  have e0 : 2 * x 6 - x 2 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z0
  have rx6 : x 6 = 0 := by
    rw [rx2, Int.sub_zero] at e0
    exact int_mul_eq_zero_left (by decide) e0
  intro i
  match i with
  | ⟨0, _⟩ => exact rx0
  | ⟨1, _⟩ => exact rx1
  | ⟨2, _⟩ => exact rx2
  | ⟨3, _⟩ => exact rx3
  | ⟨4, _⟩ => exact rx4
  | ⟨5, _⟩ => exact rx5
  | ⟨6, _⟩ => exact rx6

private lemma e8_sos_identity (x : Fin 8 → Int) :
    120 * qE8 x =
      30 * ((2 * x 7 - x 2) * (2 * x 7 - x 2)) +
      30 * ((2 * x 0 - x 1) * (2 * x 0 - x 1)) +
      10 * ((3 * x 1 - 2 * x 2) * (3 * x 1 - 2 * x 2)) +
      30 * ((2 * x 6 - x 5) * (2 * x 6 - x 5)) +
      10 * ((3 * x 5 - 2 * x 4) * (3 * x 5 - 2 * x 4)) +
      5 * ((4 * x 4 - 3 * x 3) * (4 * x 4 - 3 * x 3)) +
      3 * ((5 * x 3 - 4 * x 2) * (5 * x 3 - 4 * x 2)) +
      2 * (x 2 * x 2) := by
  unfold qE8
  rw [sq_sub_one 2 (x 7) (x 2), sq_sub_one 2 (x 0) (x 1), sq_lin_sub 3 2 (x 1) (x 2),
      sq_sub_one 2 (x 6) (x 5), sq_lin_sub 3 2 (x 5) (x 4), sq_lin_sub 4 3 (x 4) (x 3),
      sq_lin_sub 5 4 (x 3) (x 2), Int.mul_comm (x 7) (x 2), Int.mul_comm (x 6) (x 5),
      Int.mul_comm (x 5) (x 4), Int.mul_comm (x 4) (x 3), Int.mul_comm (x 3) (x 2)]
  omega

private lemma e8_pointless_int (x : Fin 8 → Int) (hq : qE8 x = 0) : ∀ i, x i = 0 := by
  have hsum := e8_sos_identity x
  rw [hq, Int.mul_zero] at hsum
  have hsum0 := hsum.symm
  have n0 := int_pos_mul_sq_nonneg 30 (2 * x 7 - x 2) (by decide)
  have n1 := int_pos_mul_sq_nonneg 30 (2 * x 0 - x 1) (by decide)
  have n2 := int_pos_mul_sq_nonneg 10 (3 * x 1 - 2 * x 2) (by decide)
  have n3 := int_pos_mul_sq_nonneg 30 (2 * x 6 - x 5) (by decide)
  have n4 := int_pos_mul_sq_nonneg 10 (3 * x 5 - 2 * x 4) (by decide)
  have n5 := int_pos_mul_sq_nonneg 5 (4 * x 4 - 3 * x 3) (by decide)
  have n6 := int_pos_mul_sq_nonneg 3 (5 * x 3 - 4 * x 2) (by decide)
  have n7 := int_pos_mul_sq_nonneg 2 (x 2) (by decide)
  have ⟨s6, z7⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4) n5) n6) n7 hsum0
  have ⟨s5, z6⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4) n5) n6 s6
  have ⟨s4, z5⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4) n5 s5
  have ⟨s3, z4⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3) n4 s4
  have ⟨s2, z3⟩ := int_add_eq_zero_of_nonneg
    (Int.add_nonneg (Int.add_nonneg n0 n1) n2) n3 s3
  have ⟨s1, z2⟩ := int_add_eq_zero_of_nonneg (Int.add_nonneg n0 n1) n2 s2
  have ⟨z0, z1⟩ := int_add_eq_zero_of_nonneg n0 n1 s1
  have rx2 : x 2 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z7
  have e6 : 5 * x 3 - 4 * x 2 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z6
  have rx3 : x 3 = 0 := by
    rw [rx2, Int.mul_zero, Int.sub_zero] at e6
    exact int_mul_eq_zero_left (by decide) e6
  have e5 : 4 * x 4 - 3 * x 3 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z5
  have rx4 : x 4 = 0 := by
    rw [rx3, Int.mul_zero, Int.sub_zero] at e5
    exact int_mul_eq_zero_left (by decide) e5
  have e4 : 3 * x 5 - 2 * x 4 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z4
  have rx5 : x 5 = 0 := by
    rw [rx4, Int.mul_zero, Int.sub_zero] at e4
    exact int_mul_eq_zero_left (by decide) e4
  have e3 : 2 * x 6 - x 5 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z3
  have rx6 : x 6 = 0 := by
    rw [rx5, Int.sub_zero] at e3
    exact int_mul_eq_zero_left (by decide) e3
  have e2 : 3 * x 1 - 2 * x 2 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z2
  have rx1 : x 1 = 0 := by
    rw [rx2, Int.mul_zero, Int.sub_zero] at e2
    exact int_mul_eq_zero_left (by decide) e2
  have e1 : 2 * x 0 - x 1 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z1
  have rx0 : x 0 = 0 := by
    rw [rx1, Int.sub_zero] at e1
    exact int_mul_eq_zero_left (by decide) e1
  have e0 : 2 * x 7 - x 2 = 0 := int_sq_eq_zero_of_pos_mul (by decide) z0
  have rx7 : x 7 = 0 := by
    rw [rx2, Int.sub_zero] at e0
    exact int_mul_eq_zero_left (by decide) e0
  intro i
  match i with
  | ⟨0, _⟩ => exact rx0
  | ⟨1, _⟩ => exact rx1
  | ⟨2, _⟩ => exact rx2
  | ⟨3, _⟩ => exact rx3
  | ⟨4, _⟩ => exact rx4
  | ⟨5, _⟩ => exact rx5
  | ⟨6, _⟩ => exact rx6
  | ⟨7, _⟩ => exact rx7

private lemma e7_nonempty_char2 {R : Type} [CommRing R] (h2 : (2 : R) = 0) :
    ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
  let x : Fin 7 → R := fun i => if i.val = 0 then 1 else if i.val = 2 then 1 else 0
  refine ⟨x, rfl, ?_⟩
  unfold qE7
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = 1 := rfl
  have hx3 : x 3 = 0 := rfl
  have hx4 : x 4 = 0 := rfl
  have hx5 : x 5 = 0 := rfl
  have hx6 : x 6 = 0 := rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6]
  simp only [mul_one, mul_zero, add_zero, sub_zero]
  rw [← two_mul, mul_one]
  exact h2

private lemma e7_nonempty_sq_neg_one {R : Type} [CommRing R] (i : R) (hi : i * i + 1 = 0) :
    ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0 := by
  let x : Fin 7 → R := fun j => if j.val = 0 then 1 else if j.val = 2 then i else 0
  refine ⟨x, rfl, ?_⟩
  unfold qE7
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = i := rfl
  have hx3 : x 3 = 0 := rfl
  have hx4 : x 4 = 0 := rfl
  have hx5 : x 5 = 0 := rfl
  have hx6 : x 6 = 0 := rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6]
  simp only [mul_one, zero_mul, mul_zero, add_zero, sub_zero]
  rw [add_comm]
  exact hi

private lemma e8_nonempty_char2 {R : Type} [CommRing R] (h2 : (2 : R) = 0) :
    ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
  let x : Fin 8 → R := fun i => if i.val = 0 then 1 else if i.val = 2 then 1 else 0
  refine ⟨x, rfl, ?_⟩
  unfold qE8
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = 1 := rfl
  have hx3 : x 3 = 0 := rfl
  have hx4 : x 4 = 0 := rfl
  have hx5 : x 5 = 0 := rfl
  have hx6 : x 6 = 0 := rfl
  have hx7 : x 7 = 0 := rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  simp only [mul_one, mul_zero, add_zero, sub_zero]
  rw [← two_mul, mul_one]
  exact h2

private lemma e8_nonempty_sq_neg_one {R : Type} [CommRing R] (i : R) (hi : i * i + 1 = 0) :
    ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0 := by
  let x : Fin 8 → R := fun j => if j.val = 0 then 1 else if j.val = 2 then i else 0
  refine ⟨x, rfl, ?_⟩
  unfold qE8
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  have hx2 : x 2 = i := rfl
  have hx3 : x 3 = 0 := rfl
  have hx4 : x 4 = 0 := rfl
  have hx5 : x 5 = 0 := rfl
  have hx6 : x 6 = 0 := rfl
  have hx7 : x 7 = 0 := rfl
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7]
  simp only [mul_one, zero_mul, mul_zero, add_zero, sub_zero]
  rw [add_comm]
  exact hi

private lemma two_mul_sq (t : Int) : (2 * t) * (2 * t) = 4 * (t * t) := by
  rw [Int.mul_assoc, Int.mul_left_comm t 2 t, ← Int.mul_assoc]; rfl

private lemma two_mul_add_one_sq (t : Int) :
    (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_sq]
  omega

private lemma bin_quadric_obstruction (a b c : Int)
    (hd : 4 * a * c - b * b = 1 ∨ 4 * a * c - b * b = -1) :
    4 * a * c - b * b = -1 ∧ ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ qBin a b c x y = 0 := by
  have hne1 : 4 * a * c - b * b ≠ 1 := by
    intro h1
    rcases Int.emod_two_eq_zero_or_one b with h0 | ho
    · have hk : b = 2 * (b / 2) := by omega
      rw [hk, two_mul_sq, Int.mul_assoc 4 a c] at h1
      omega
    · have hk : b = 2 * (b / 2) + 1 := by omega
      rw [hk, two_mul_add_one_sq, Int.mul_assoc 4 a c] at h1
      omega
  have hm1 : 4 * a * c - b * b = -1 := hd.elim (fun h => absurd h hne1) id
  refine ⟨hm1, ?_⟩
  if ha : a = 0 then
    refine ⟨1, 0, Or.inl (by decide), ?_⟩
    unfold qBin
    rw [ha]
    simp
  else
    let k : Int := (b - 1) / 2
    have hb_odd : b % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one b with h0 | h1
      · exfalso
        have hk : b = 2 * (b / 2) := by omega
        rw [hk, two_mul_sq, Int.mul_assoc 4 a c] at hm1
        omega
      · exact h1
    have hb_eq : b = 2 * k + 1 := by
      dsimp only [k]
      omega
    have hac : a * c = k * k + k := by
      rw [hb_eq, two_mul_add_one_sq, Int.mul_assoc 4 a c] at hm1
      omega
    refine ⟨k, -a, Or.inr (by omega), ?_⟩
    unfold qBin
    rw [hb_eq]
    have h1 : a * k * k = a * (k * k) := Int.mul_assoc a k k
    have h2 : (2 * k + 1) * k * (-a) = -(a * (2 * (k * k) + k)) := by
      rw [Int.mul_neg, Int.mul_comm ((2 * k + 1) * k) a, Int.add_mul, Int.one_mul, Int.mul_assoc]
    have h3 : c * (-a) * (-a) = a * (a * c) := by
      rw [Int.mul_assoc, Int.neg_mul_neg, Int.mul_comm c (a * a), Int.mul_assoc, Int.mul_comm a c]
    rw [h1, h2, h3, hac]
    have h4 : a * (k * k) + -(a * (2 * (k * k) + k)) + a * (k * k + k) =
        a * (k * k - (2 * (k * k) + k) + (k * k + k)) := by
      rw [Int.mul_add a (k * k - (2 * (k * k) + k)) (k * k + k), Int.mul_sub, Int.sub_eq_add_neg]
    rw [h4]
    have h5 : k * k - (2 * (k * k) + k) + (k * k + k) = 0 := by omega
    rw [h5, Int.mul_zero]

private lemma main_proof :
    ((∀ (R : Type) [CommRing R] [NoZeroDivisors R] (x : Fin 7 → R),
        qE7 x = 0 → (∀ i, gradE7 x i = 0) → ∀ i, x i = 0) ∧
     (∀ (R : Type) [CommRing R], (2 : R) = 0 → ∀ (x : Fin 7 → R),
        ((∀ i, gradE7 x i = 0) ↔
          x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 3 = x 5 ∧ x 6 = x 5) ∧
        ((∀ i, gradE7 x i = 0) → qE7 x = x 5 * x 5)) ∧
     (∀ x : Fin 7 → Int, qE7 x = 0 → ∀ i, x i = 0) ∧
     ((∀ (R : Type) [CommRing R], (2 : R) = 0 → ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0) ∧
      (∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 → ∃ x : Fin 7 → R, x 0 = 1 ∧ qE7 x = 0)) ∧
     (∀ k : Nat,
        (¬ ∃ (x : Fin 7 → Int) (y : Fin (k + 1) → Int),
            qE7 x = 0 ∧ (∃ i, x i ≠ 0) ∧ (∃ j, y j ≠ 0)) ∧
        (∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 →
            ∃ (x : Fin 7 → R) (y : Fin (k + 1) → R), x 0 = 1 ∧ y 0 = 1 ∧ qE7 x = 0))) ∧
    ((∀ (R : Type) [CommRing R] (x : Fin 8 → R),
        (∀ i, gradE8 x i = 0) → ∀ i, x i = 0) ∧
     (∀ x : Fin 8 → Int, qE8 x = 0 → ∀ i, x i = 0) ∧
     ((∀ (R : Type) [CommRing R], (2 : R) = 0 → ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0) ∧
      (∀ (R : Type) [CommRing R] (i : R), i * i + 1 = 0 → ∃ x : Fin 8 → R, x 0 = 1 ∧ qE8 x = 0))) ∧
    (∀ a b c : Int, (4 * a * c - b * b = 1 ∨ 4 * a * c - b * b = -1) →
        4 * a * c - b * b = -1 ∧ ∃ x y : Int, (x ≠ 0 ∨ y ≠ 0) ∧ qBin a b c x y = 0) := by
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_, ⟨?_, ?_⟩⟩, ?_⟩
  · intro R _ _ x hq hg
    exact e7_smooth_domain x hq hg
  · intro R _ h2 x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hg
      obtain ⟨rx0, rx1, rx2, rx4, rx3, rx6, _, _⟩ := e7_grad_kernel x hg
      exact ⟨rx0, rx1, rx2, rx4, rx3, rx6⟩
    · rintro ⟨rx0, rx1, rx2, rx4, rx3, rx6⟩ i
      have h2t : 2 * x 5 = 0 := by rw [h2, zero_mul]
      have hneg_add : -x 5 - x 5 = 0 := by
        rw [sub_eq_add_neg, ← neg_add, ← two_mul, h2t, neg_zero]
      match i with
      | ⟨0, _⟩ =>
        show 2 * x 0 - x 1 = 0
        rw [rx0, rx1, mul_zero, sub_zero]
      | ⟨1, _⟩ =>
        show -x 0 + 2 * x 1 - x 2 = 0
        rw [rx0, rx1, rx2, neg_zero, mul_zero, add_zero, sub_zero]
      | ⟨2, _⟩ =>
        show -x 1 + 2 * x 2 - x 3 - x 6 = 0
        rw [rx1, rx2, rx3, rx6, neg_zero, mul_zero, add_zero, zero_sub]
        exact hneg_add
      | ⟨3, _⟩ =>
        show -x 2 + 2 * x 3 - x 4 = 0
        rw [rx2, rx3, rx4, neg_zero, zero_add, sub_zero]
        exact h2t
      | ⟨4, _⟩ =>
        show -x 3 + 2 * x 4 - x 5 = 0
        rw [rx3, rx4, mul_zero, add_zero]
        exact hneg_add
      | ⟨5, _⟩ =>
        show -x 4 + 2 * x 5 = 0
        rw [rx4, neg_zero, zero_add]
        exact h2t
      | ⟨6, _⟩ =>
        show -x 2 + 2 * x 6 = 0
        rw [rx2, rx6, neg_zero, zero_add]
        exact h2t
    · intro hg
      obtain ⟨_, _, _, _, _, _, _, rq⟩ := e7_grad_kernel x hg
      exact rq
  · exact e7_pointless_int
  · intro R _ h2
    exact e7_nonempty_char2 h2
  · intro R _ i hi
    exact e7_nonempty_sq_neg_one i hi
  · intro k
    refine ⟨?_, ?_⟩
    · rintro ⟨x, _, hq, ⟨i, hi⟩, _⟩
      exact hi (e7_pointless_int x hq i)
    · intro R _ i hi
      obtain ⟨x, hx0, hqx⟩ := e7_nonempty_sq_neg_one i hi
      refine ⟨x, fun _ => 1, hx0, rfl, hqx⟩
  · intro R _ x hg
    exact e8_smooth_commring x hg
  · exact e8_pointless_int
  · intro R _ h2
    exact e8_nonempty_char2 h2
  · intro R _ i hi
    exact e8_nonempty_sq_neg_one i hi
  · exact bin_quadric_obstruction

end OMA.P_mo_111708

theorem OMA.solution : type_of% @OMA.S_mo_111708.main :=
  OMA.P_mo_111708.main_proof
