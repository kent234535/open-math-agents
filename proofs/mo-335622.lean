import OMAStatements.S_mo_335622

namespace OMA.S_mo_335622.Proof

open OMA.S_mo_335622 Finset

private lemma convex_titsForm {n : ℕ} (a r : Fin n → Fin n → ℕ)
    (J : Finset (Fin n)) (d : Fin n → ℤ)
    (hd : ∀ i : Fin n, i ∉ J → d i = 0) :
    titsForm (restrictArrows a J) (restrictArrows r J) d = titsForm a r d := by
  unfold titsForm restrictArrows
  have hterm : ∀ f : Fin n → Fin n → ℕ,
      (∑ i : Fin n, ∑ j : Fin n,
        ((if i ∈ J ∧ j ∈ J then f i j else 0 : ℕ) : ℤ) * d i * d j) =
      (∑ i : Fin n, ∑ j : Fin n, (f i j : ℤ) * d i * d j) := by
    intro f
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
    · simp [hi, hj]
    · simp [hi, hj, hd j hj]
    · simp [hi, hj, hd i hi]
    · simp [hi, hj, hd i hi]
  rw [hterm a, hterm r]

private lemma kronecker_not_weakly_positive {n : ℕ} (a r : Fin n → Fin n → ℕ)
    (i j : Fin n) (hij : i ≠ j)
    (hii : a i i = 0) (hjj : a j j = 0) (hji : a j i = 0)
    (haij : 2 ≤ a i j)
    (hrii : r i i = 0) (hrjj : r j j = 0) (hrij : r i j = 0) (hrji : r j i = 0) :
    ¬ IsWeaklyPositive a r := by
  intro hwp
  let d : Fin n → ℕ := fun x => if x = i ∨ x = j then 1 else 0
  have hd_pos : ∃ x : Fin n, 0 < d x := ⟨i, by simp [d]⟩
  have hpos := hwp d hd_pos
  let dZ : Fin n → ℤ := fun x => (d x : ℤ)
  have hdZ : ∀ x : Fin n, dZ x = if x = i ∨ x = j then 1 else 0 := fun x => by
    dsimp [dZ, d]
    split_ifs <;> simp
  have h1 : (∑ x : Fin n, dZ x ^ 2) = 2 := by
    have hsplit : ∀ x : Fin n, dZ x ^ 2 = (if x = i then 1 else 0) + (if x = j then 1 else 0) := by
      intro x
      rw [hdZ x]
      by_cases hxi : x = i <;> by_cases hxj : x = j
      · exact absurd (hxi.symm.trans hxj) hij
      · subst hxi; simp [hij]
      · subst hxj; simp [hij.symm]
      · simp [hxi, hxj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hpair : ∀ f : Fin n → Fin n → ℕ,
      (∑ x : Fin n, ∑ y : Fin n, (f x y : ℤ) * dZ x * dZ y) =
      (f i i : ℤ) + (f i j : ℤ) + (f j i : ℤ) + (f j j : ℤ) := by
    intro f
    have hx : ∀ x : Fin n,
        (∑ y : Fin n, (f x y : ℤ) * dZ x * dZ y) =
        ((f x i : ℤ) + (f x j : ℤ)) * dZ x := by
      intro x
      have hy : ∀ y : Fin n,
          (f x y : ℤ) * dZ x * dZ y =
          (if y = i then (f x i : ℤ) * dZ x else 0) +
          (if y = j then (f x j : ℤ) * dZ x else 0) := by
        intro y
        rw [hdZ y]
        by_cases hyi : y = i <;> by_cases hyj : y = j
        · exact absurd (hyi.symm.trans hyj) hij
        · subst hyi; simp [hij]
        · subst hyj; simp [hij.symm]
        · simp [hyi, hyj]
      simp_rw [hy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    simp_rw [hx]
    have hx2 : ∀ x : Fin n,
        ((f x i : ℤ) + (f x j : ℤ)) * dZ x =
        (if x = i then (f i i : ℤ) + (f i j : ℤ) else 0) +
        (if x = j then (f j i : ℤ) + (f j j : ℤ) else 0) := by
      intro x
      rw [hdZ x]
      by_cases hxi : x = i <;> by_cases hxj : x = j
      · exact absurd (hxi.symm.trans hxj) hij
      · subst hxi; simp [hij]
      · subst hxj; simp [hij.symm]
      · simp [hxi, hxj]
    simp_rw [hx2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have ha_sum := hpair a
  have hr_sum := hpair r
  change 0 < (∑ x : Fin n, dZ x ^ 2) -
    (∑ x : Fin n, ∑ y : Fin n, (a x y : ℤ) * dZ x * dZ y) +
    (∑ x : Fin n, ∑ y : Fin n, (r x y : ℤ) * dZ x * dZ y) at hpos
  rw [h1, ha_sum, hr_sum, hii, hjj, hji, hrii, hrjj, hrij, hrji] at hpos
  omega

private lemma ex5_deriv_inner (k : Type) [Field k] (c01 c02 c41 c42 c13 c23 : k)
    (h : IsEx5Deriv k c01 c02 c41 c42 c13 c23) :
    IsEx5Inner k c01 c02 c41 c42 c13 c23 := by
  rcases h with ⟨h1, h2⟩
  refine ⟨0, c01, c02, c13 + c01, c01 - c41, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · have h3 : c42 = c02 - (c01 - c41) := by
      calc c42 = c23 + c42 - c23 := by ring
        _ = c13 + c41 - c23 := by rw [← h2]
        _ = (c23 + c02 - c01) + c41 - c23 := by
          have h1' : c13 = c23 + c02 - c01 := by
            calc c13 = c13 + c01 - c01 := by ring
              _ = c23 + c02 - c01 := by rw [h1]
          rw [h1']
        _ = c02 - (c01 - c41) := by ring
    exact h3
  · ring
  · calc c23 = c23 + c02 - c02 := by ring
      _ = (c13 + c01) - c02 := by rw [← h1]

private lemma ex5_sub_convex : IsConvex ex5Arrows ({0, 1, 2, 4} : Finset (Fin 5)) := by
  intro i _hi k hk j _hij hjk
  have h3_sink : ∀ y : Fin 5, ¬ HasEdge ex5Arrows 3 y := by
    intro y hy
    unfold HasEdge ex5Arrows at hy
    fin_cases y <;> revert hy <;> decide
  have h3_reach : ∀ y : Fin 5, Reachable ex5Arrows 3 y → y = 3 := by
    intro y hy
    rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, h3c, _⟩
    · rfl
    · exact absurd h3c (h3_sink c)
  by_cases hj3 : j = 3
  · subst hj3
    have hk3 : k = 3 := h3_reach k hjk
    subst hk3
    revert hk
    decide
  · fin_cases j
    · decide
    · decide
    · decide
    · exact absurd rfl hj3
    · decide

private lemma ex5_sub_not_inner (k : Type) [Field k] :
    ¬ IsEx5SubInner k (1 : k) 0 0 0 := by
  rintro ⟨z0, z1, z2, z4, h01, h02, h41, h42⟩
  have h10 : (1 : k) = 0 := by
    calc (1 : k) = z1 - z0 := h01
      _ = (z1 - z4) - (z2 - z4) + (z2 - z0) := by ring
      _ = 0 - 0 + 0 := by rw [← h41, ← h42, ← h02]
      _ = 0 := by ring
  exact one_ne_zero h10

private lemma ex5_not_weakly_positive : ¬ IsWeaklyPositive ex5Arrows ex5Rels := by
  intro hwp
  let d : Fin 5 → ℕ := fun x => if x = 3 then 0 else 1
  have hd_pos : ∃ i : Fin 5, 0 < d i := ⟨0, by simp [d]⟩
  have hpos := hwp d hd_pos
  have hzero : titsForm ex5Arrows ex5Rels (fun i => (d i : ℤ)) = 0 := by
    unfold titsForm ex5Arrows ex5Rels
    decide
  omega

private lemma sq4_triangular : IsTriangular sq4Arrows := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

private lemma sq4_deriv_inner (k : Type) [Field k] (c01 c02 c13 c23 : k)
    (h : IsSq4Deriv k c01 c02 c13 c23) :
    IsSq4Inner k c01 c02 c13 c23 := by
  refine ⟨0, c01, c02, c13 + c01, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · calc c23 = c23 + c02 - c02 := by ring
      _ = (c13 + c01) - c02 := by rw [← h]

private lemma sq4_titsForm_eval (d : Fin 4 → ℤ) :
    2 * titsForm sq4Arrows sq4Rels d =
    (d 0 - d 1) ^ 2 + (d 0 - d 2) ^ 2 + (d 1 - d 3) ^ 2 + (d 2 - d 3) ^ 2 + 2 * d 0 * d 3 := by
  unfold titsForm sq4Arrows sq4Rels
  simp [Fin.sum_univ_four]
  ring

private lemma sq_nonneg_int (x : ℤ) : 0 ≤ x ^ 2 := by
  rcases le_total 0 x with h | h
  · have : x ^ 2 = x * x := by ring
    rw [this]
    exact Int.mul_nonneg h h
  · have : x ^ 2 = (-x) * (-x) := by ring
    rw [this]
    exact Int.mul_nonneg (by omega) (by omega)

private lemma sq_le_two_int (x : ℤ) (hx : x ^ 2 ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra h
    have hfac : 0 ≤ (-x - 2) * (-x + 2) := Int.mul_nonneg (by omega) (by omega)
    have hring : x ^ 2 - 4 = (-x - 2) * (-x + 2) := by ring
    omega
  · by_contra h
    have hfac : 0 ≤ (x - 2) * (x + 2) := Int.mul_nonneg (by omega) (by omega)
    have hring : x ^ 2 - 4 = (x - 2) * (x + 2) := by ring
    omega

private lemma sq4_weakly_positive : IsWeaklyPositive sq4Arrows sq4Rels := by
  intro d ⟨i, hi⟩
  let dZ : Fin 4 → ℤ := fun x => (d x : ℤ)
  have h2 := sq4_titsForm_eval dZ
  rw [mul_assoc 2 (dZ 0) (dZ 3)] at h2
  have h0_nn : 0 ≤ dZ 0 := Int.natCast_nonneg (d 0)
  have h3_nn : 0 ≤ dZ 3 := Int.natCast_nonneg (d 3)
  have hprod_nn : 0 ≤ dZ 0 * dZ 3 := Int.mul_nonneg h0_nn h3_nn
  have hs1 : 0 ≤ (dZ 0 - dZ 1) ^ 2 := sq_nonneg_int _
  have hs2 : 0 ≤ (dZ 0 - dZ 2) ^ 2 := sq_nonneg_int _
  have hs3 : 0 ≤ (dZ 1 - dZ 3) ^ 2 := sq_nonneg_int _
  have hs4 : 0 ≤ (dZ 2 - dZ 3) ^ 2 := sq_nonneg_int _
  by_contra hle
  have hle0 : 2 * titsForm sq4Arrows sq4Rels dZ ≤ 0 := by
    change ¬ (0 < titsForm sq4Arrows sq4Rels dZ) at hle
    omega
  have hz1 : (dZ 0 - dZ 1) ^ 2 = 0 := by omega
  have hz2 : (dZ 0 - dZ 2) ^ 2 = 0 := by omega
  have hz3 : (dZ 1 - dZ 3) ^ 2 = 0 := by omega
  have hprod0 : dZ 0 * dZ 3 = 0 := by omega
  have h01 : dZ 0 = dZ 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz1)
  have h02 : dZ 0 = dZ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz2)
  have h13 : dZ 1 = dZ 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz3)
  have hmul : dZ 0 * dZ 0 = 0 := by rwa [← h13, ← h01] at hprod0
  have h00 : dZ 0 = 0 := mul_self_eq_zero.mp hmul
  have hd0 : d 0 = 0 := Int.ofNat.inj h00
  have hd1 : d 1 = 0 := Int.ofNat.inj (h01.symm.trans h00)
  have hd2 : d 2 = 0 := Int.ofNat.inj (h02.symm.trans h00)
  have hd3 : d 3 = 0 := Int.ofNat.inj (h13.symm.trans (h01.symm.trans h00))
  fin_cases i <;> simp_all

private lemma sq4_pos_root_le_one (d : Fin 4 → ℕ)
    (hroot : IsPositiveRoot sq4Arrows sq4Rels d) :
    d 0 ≤ 1 ∧ d 1 ≤ 1 ∧ d 2 ≤ 1 ∧ d 3 ≤ 1 := by
  let dZ : Fin 4 → ℤ := fun x => (d x : ℤ)
  have h2 : 2 * titsForm sq4Arrows sq4Rels dZ = 2 := by
    have hr := hroot.2
    change titsForm sq4Arrows sq4Rels dZ = 1 at hr
    omega
  rw [sq4_titsForm_eval dZ, mul_assoc 2 (dZ 0) (dZ 3)] at h2
  have h0_nn : 0 ≤ dZ 0 := Int.natCast_nonneg (d 0)
  have h3_nn : 0 ≤ dZ 3 := Int.natCast_nonneg (d 3)
  have hprod_nn : 0 ≤ dZ 0 * dZ 3 := Int.mul_nonneg h0_nn h3_nn
  have hs1 : 0 ≤ (dZ 0 - dZ 1) ^ 2 := sq_nonneg_int _
  have hs2 : 0 ≤ (dZ 0 - dZ 2) ^ 2 := sq_nonneg_int _
  have hs3 : 0 ≤ (dZ 1 - dZ 3) ^ 2 := sq_nonneg_int _
  have hs4 : 0 ≤ (dZ 2 - dZ 3) ^ 2 := sq_nonneg_int _
  have hb01 := sq_le_two_int (dZ 0 - dZ 1) (by omega)
  have hb02 := sq_le_two_int (dZ 0 - dZ 2) (by omega)
  have hb13 := sq_le_two_int (dZ 1 - dZ 3) (by omega)
  have hb23 := sq_le_two_int (dZ 2 - dZ 3) (by omega)
  have hmul : dZ 0 * dZ 3 ≤ 1 := by omega
  have hz0 : dZ 0 ≤ 1 := by
    by_contra h
    have hg : 2 ≤ dZ 0 := by omega
    by_cases h3 : dZ 3 = 0
    · have h1v : dZ 1 = 1 := by omega
      have h2v : dZ 2 = 1 := by omega
      have h0v : dZ 0 = 2 := by omega
      rw [h0v, h1v, h2v, h3] at h2
      omega
    · have h3_pos : 1 ≤ dZ 3 := by omega
      have hfac : 0 ≤ (dZ 0 - 2) * dZ 3 := Int.mul_nonneg (by omega) (by omega)
      have hring : dZ 0 * dZ 3 = (dZ 0 - 2) * dZ 3 + 2 * dZ 3 := by ring
      omega
  have hz3 : dZ 3 ≤ 1 := by
    by_contra h
    have hg : 2 ≤ dZ 3 := by omega
    by_cases h0 : dZ 0 = 0
    · have h1v : dZ 1 = 1 := by omega
      have h2v : dZ 2 = 1 := by omega
      have h3v : dZ 3 = 2 := by omega
      rw [h0, h1v, h2v, h3v] at h2
      omega
    · have h0_pos : 1 ≤ dZ 0 := by omega
      have hfac : 0 ≤ dZ 0 * (dZ 3 - 2) := Int.mul_nonneg (by omega) (by omega)
      have hring : dZ 0 * dZ 3 = dZ 0 * (dZ 3 - 2) + 2 * dZ 0 := by ring
      omega
  have hz1 : dZ 1 ≤ 1 := by
    by_contra h
    have hg : 2 ≤ dZ 1 := by omega
    have h0v : dZ 0 = 1 := by omega
    have h3v : dZ 3 = 1 := by omega
    have h1v : dZ 1 = 2 := by omega
    rw [h0v, h1v, h3v] at h2
    have hsA := sq_nonneg_int (1 - dZ 2)
    have hsB := sq_nonneg_int (dZ 2 - 1)
    omega
  have hz2 : dZ 2 ≤ 1 := by
    by_contra h
    have hg : 2 ≤ dZ 2 := by omega
    have h0v : dZ 0 = 1 := by omega
    have h3v : dZ 3 = 1 := by omega
    have h2v : dZ 2 = 2 := by omega
    rw [h0v, h2v, h3v] at h2
    have hsA := sq_nonneg_int (1 - dZ 1)
    have hsB := sq_nonneg_int (dZ 1 - 1)
    omega
  exact ⟨Int.ofNat_le.mp hz0, Int.ofNat_le.mp hz1, Int.ofNat_le.mp hz2, Int.ofNat_le.mp hz3⟩

private def treePotential (k : Type) [Field k] {n : ℕ}
    (p : Fin (n + 1) → Fin (n + 1)) (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i)
    (c : Fin (n + 1) → k) : ℕ → k
  | 0 => 0
  | m + 1 =>
    if hm : m + 1 < n + 1 then
      c ⟨m + 1, hm⟩ + treePotential k p hp c (p ⟨m + 1, hm⟩).1
    else 0
termination_by m => m
decreasing_by
  exact hp ⟨m + 1, hm⟩ (Fin.ne_of_val_ne (Nat.succ_ne_zero m))

private lemma tree_hh1_zero (k : Type) [Field k] {n : ℕ}
    (p : Fin (n + 1) → Fin (n + 1)) (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i)
    (c : Fin (n + 1) → k) :
    IsTreeInner k p c := by
  refine ⟨fun i => treePotential k p hp c i.1, fun i hi => ?_⟩
  rcases i with ⟨m, hm⟩
  cases m with
  | zero => exact absurd (Fin.ext rfl) hi
  | succ m' =>
    have hspec : treePotential k p hp c (m' + 1) =
        c ⟨m' + 1, hm⟩ + treePotential k p hp c (p ⟨m' + 1, hm⟩).1 := by
      rw [treePotential]
      simp [hm]
    dsimp only
    rw [hspec]
    ring

end OMA.S_mo_335622.Proof

theorem OMA.solution : type_of% @OMA.S_mo_335622.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a r J d hd => OMA.S_mo_335622.Proof.convex_titsForm a r J d hd
  · exact fun a r i j hij hii hjj hji haij hrii hrjj hrij hrji =>
      OMA.S_mo_335622.Proof.kronecker_not_weakly_positive a r i j hij hii hjj hji haij hrii hrjj hrij hrji
  · exact OMA.S_mo_335622.Proof.ex5_deriv_inner
  · exact ⟨OMA.S_mo_335622.Proof.ex5_sub_convex,
      OMA.S_mo_335622.Proof.ex5_sub_not_inner,
      OMA.S_mo_335622.Proof.ex5_not_weakly_positive⟩
  · exact ⟨OMA.S_mo_335622.Proof.sq4_triangular,
      OMA.S_mo_335622.Proof.sq4_deriv_inner,
      OMA.S_mo_335622.Proof.sq4_weakly_positive,
      OMA.S_mo_335622.Proof.sq4_pos_root_le_one⟩
  · exact fun k _ n p hp c => OMA.S_mo_335622.Proof.tree_hh1_zero k p hp c
