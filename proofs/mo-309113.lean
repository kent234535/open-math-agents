import OMAStatements.S_mo_309113

open OMA.S_mo_309113

private lemma cw_vs_strat :
    WeakSkeletonCond cwNotStratified ∧ ¬ FrontierCond cwNotStratified := by
  refine ⟨?_, ?_⟩
  · intro i x hcl
    rcases i with ⟨iv, hiv⟩
    rcases x with ⟨xv, hxv⟩
    match iv, xv with
    | 0, 0 => left; rfl
    | 0, 1 => left; rfl
    | 0, 2 =>
      dsimp [cwNotStratified] at hcl
      exact absurd hcl (by decide)
    | 1, 0 =>
      right
      dsimp [cwNotStratified]
      decide
    | 1, 1 =>
      dsimp [cwNotStratified] at hcl
      rcases hcl with h | h <;> exact absurd h (by decide)
    | 1, 2 => left; rfl
  · intro hfront
    have hmem : ∃ x : Fin 3,
        cwNotStratified.piece x = ⟨0, by decide⟩ ∧
        cwNotStratified.inClosure ⟨1, by decide⟩ x :=
      ⟨⟨0, by decide⟩, rfl, Or.inr rfl⟩
    have h1 := hfront ⟨1, by decide⟩ ⟨0, by decide⟩ hmem ⟨1, by decide⟩ rfl
    dsimp [cwNotStratified] at h1
    rcases h1 with h | h <;> exact absurd h (by decide)

private lemma perv_bound_aux (p : Nat → Nat) (hp : IsPerversity p) :
    ∀ m : Nat, p (m + 2) ≤ m := by
  intro m
  induction m with
  | zero =>
    rw [Nat.zero_add, hp.1]
    exact Nat.le_refl 0
  | succ m ih =>
    have hstep := (hp.2 (m + 2) (Nat.le_add_left 2 m)).2
    have heq : m + 1 + 2 = (m + 2) + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 1 2, ← Nat.add_assoc]
    rw [heq]
    exact Nat.le_trans hstep (Nat.add_le_add_right ih 1)

private lemma perv_bound (p : Nat → Nat) (hp : IsPerversity p) (k : Nat) (hk : 2 ≤ k) :
    p k ≤ k - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  exact perv_bound_aux p hp m

private lemma dual_is_perv (p : Nat → Nat) (hp : IsPerversity p) :
    IsPerversity (dualPerv p) := by
  refine ⟨?_, ?_⟩
  · dsimp [dualPerv]
    rw [hp.1]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hbm : p (m + 2) ≤ m := perv_bound_aux p hp m
    have hstep := hp.2 (m + 2) (Nat.le_add_left 2 m)
    have hsub1 : (m + 2) - 2 = m := Nat.add_sub_cancel m 2
    have hsub2 : (m + 2 + 1) - 2 = m + 1 := by
      rw [Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc, Nat.add_sub_cancel]
    dsimp [dualPerv]
    rw [hsub1, hsub2]
    refine ⟨?_, ?_⟩
    · apply Nat.le_sub_of_add_le
      have h1 : m - p (m + 2) + p (m + 2 + 1) ≤ m - p (m + 2) + (p (m + 2) + 1) :=
        Nat.add_le_add_left hstep.2 _
      rw [← Nat.add_assoc, Nat.sub_add_cancel hbm] at h1
      exact h1
    · rw [← Nat.sub_add_comm hbm]
      exact Nat.sub_le_sub_left hstep.1 (m + 1)

private lemma dual_invol (p : Nat → Nat) (hp : IsPerversity p) (k : Nat) (hk : 2 ≤ k) :
    dualPerv (dualPerv p) k = p k := by
  dsimp [dualPerv]
  exact Nat.sub_sub_self (perv_bound p hp k hk)

private lemma dual_sum (p : Nat → Nat) (hp : IsPerversity p) (k : Nat) (hk : 2 ≤ k) :
    p k + dualPerv p k = k - 2 := by
  dsimp [dualPerv]
  rw [Nat.add_comm]
  exact Nat.sub_add_cancel (perv_bound p hp k hk)

private lemma nat_sub_half (m : Nat) : m - m / 2 = (m + 1) / 2 := by
  generalize hq : m / 2 = q
  have hdiv : 2 * q + m % 2 = m := by
    rw [← hq]
    exact Nat.div_add_mod m 2
  have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
  match hmod : m % 2 with
  | 0 =>
    rw [hmod, Nat.add_zero] at hdiv
    rw [← hdiv]
    have hsub : 2 * q - q = q := by
      rw [Nat.two_mul, Nat.add_sub_cancel]
    have hadd : (2 * q + 1) / 2 = q := by
      rw [Nat.mul_add_div (by decide : 0 < 2)]
      rfl
    rw [hsub, hadd]
  | 1 =>
    rw [hmod] at hdiv
    rw [← hdiv]
    have hsub : 2 * q + 1 - q = q + 1 := by
      rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm q 1,
        ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_comm]
    have hadd : (2 * q + 1 + 1) / 2 = q + 1 := by
      rw [Nat.add_assoc, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hsub, hadd]
  | r + 2 =>
    rw [hmod] at hlt
    exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 r))

private lemma canonical_pervs :
    IsPerversity zeroPerv ∧
    IsPerversity topPerv ∧
    IsPerversity lowerMidPerv ∧
    IsPerversity upperMidPerv ∧
    (∀ k : Nat, 2 ≤ k → dualPerv zeroPerv k = topPerv k) ∧
    (∀ k : Nat, 2 ≤ k → dualPerv lowerMidPerv k = upperMidPerv k) := by
  have hzero : IsPerversity zeroPerv := by
    refine ⟨rfl, fun _ _ => ⟨Nat.le_refl 0, Nat.le_succ 0⟩⟩
  have htop : IsPerversity topPerv := by
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp [topPerv]
    rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc, Nat.add_sub_cancel]
    exact ⟨Nat.le_succ m, Nat.le_refl (m + 1)⟩
  have hlow : IsPerversity lowerMidPerv := by
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp [lowerMidPerv]
    rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.add_comm 2 1, ← Nat.add_assoc, Nat.add_sub_cancel]
    refine ⟨Nat.div_le_div_right (Nat.le_succ m), ?_⟩
    have hle : (m + 1) / 2 ≤ (m + 2) / 2 := Nat.div_le_div_right (Nat.le_succ (m + 1))
    rw [Nat.add_div_right m (by decide : 0 < 2)] at hle
    exact hle
  have hdualLow : ∀ k : Nat, 2 ≤ k → dualPerv lowerMidPerv k = upperMidPerv k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    dsimp [dualPerv, lowerMidPerv, upperMidPerv]
    rw [Nat.add_sub_cancel]
    exact nat_sub_half m
  have hupp : IsPerversity upperMidPerv := by
    have hd := dual_is_perv lowerMidPerv hlow
    refine ⟨rfl, fun k hk => ?_⟩
    have h1 := hdualLow k hk
    have h2 := hdualLow (k + 1) (Nat.le_trans hk (Nat.le_succ k))
    rw [← h1, ← h2]
    exact hd.2 k hk
  refine ⟨hzero, htop, hlow, hupp, ?_, hdualLow⟩
  intro k _
  exact Nat.sub_zero (k - 2)

private lemma ih_suspension_poincare
    (n : Nat) (p : Nat → Nat) (b : Nat → Nat)
    (hn : 2 ≤ n) (hp : IsPerversity p)
    (hb : ∀ j : Nat, j ≤ n - 1 → b j = b (n - 1 - j))
    (i : Nat) (hi : i ≤ n) :
    ihSuspBetti n p b i = ihSuspBetti n (dualPerv p) b (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hbm : p (m + 2) ≤ m := perv_bound_aux p hp m
  have hsub2 : m + 2 - 2 = m := Nat.add_sub_cancel m 2
  have hsub1 : m + 2 - 1 = m + 1 := rfl
  let cp : Nat := m + 1 - p (m + 2)
  let cq : Nat := m + 1 - dualPerv p (m + 2)
  have hcq_eq : cq = p (m + 2) + 1 := by
    dsimp [cq, dualPerv]
    rw [hsub2, Nat.sub_add_comm (Nat.sub_le m (p (m + 2))), Nat.sub_sub_self hbm]
  have hsum : cp + cq = m + 2 := by
    dsimp [cp]
    rw [hcq_eq, ← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_trans hbm (Nat.le_succ m))]
  have hcp_le : cp ≤ m + 1 := Nat.sub_le (m + 1) (p (m + 2))
  dsimp [ihSuspBetti]
  change (if i < cp then b i else if i = cp then 0 else b (i - 1)) =
    (if m + 2 - i < cq then b (m + 2 - i)
     else if m + 2 - i = cq then 0 else b (m + 2 - i - 1))
  rcases Nat.lt_trichotomy i cp with hlt | heq | hgt
  · have hni_gt : cq < m + 2 - i := by
      apply Nat.lt_sub_of_add_lt
      rw [← hsum, Nat.add_comm]
      exact Nat.add_lt_add_right hlt cq
    have hnot1 : ¬ m + 2 - i < cq := Nat.not_lt_of_ge (Nat.le_of_lt hni_gt)
    have hnot2 : m + 2 - i ≠ cq := Nat.ne_of_gt hni_gt
    rw [if_pos hlt, if_neg hnot1, if_neg hnot2]
    have hi_le : i ≤ m + 1 := Nat.le_trans (Nat.le_of_lt hlt) hcp_le
    have hpd := hb i hi_le
    rw [hsub1] at hpd
    have hsub_eq : m + 2 - i - 1 = m + 1 - i := by
      rw [Nat.sub_right_comm, hsub1]
    rw [hsub_eq]
    exact hpd
  · subst heq
    have hni_eq : m + 2 - cp = cq := by
      rw [← hsum, Nat.add_comm, Nat.add_sub_cancel]
    rw [if_neg (Nat.lt_irrefl cp), if_pos rfl, hni_eq, if_neg (Nat.lt_irrefl cq), if_pos rfl]
  · have hnot_lt : ¬ i < cp := Nat.not_lt_of_ge (Nat.le_of_lt hgt)
    have hne : i ≠ cp := Nat.ne_of_gt hgt
    have hni_lt : m + 2 - i < cq := by
      have h1 : m + 2 - i + i = cp + cq := by
        rw [Nat.sub_add_cancel hi, hsum]
      have h2 : m + 2 - i + i < cq + i := by
        rw [h1, Nat.add_comm cp cq]
        exact Nat.add_lt_add_left hgt cq
      exact Nat.lt_of_add_lt_add_right h2
    rw [if_neg hnot_lt, if_neg hne, if_pos hni_lt]
    have h1_le_i : 1 ≤ i := Nat.lt_of_le_of_lt (Nat.zero_le cp) hgt
    have hi1_le : i - 1 ≤ m + 1 := by
      have := Nat.sub_le_sub_right hi 1
      rw [hsub1] at this
      exact this
    have hpd := hb (i - 1) hi1_le
    rw [hsub1] at hpd
    have hsub_eq : m + 1 - (i - 1) = m + 2 - i := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1_le_i
      rw [Nat.add_sub_cancel]
      exact (Nat.add_sub_add_right (m + 1) 1 j).symm
    rw [hsub_eq] at hpd
    exact hpd

private lemma torus_contrast :
    ordSuspBetti torusBetti 1 ≠ ordSuspBetti torusBetti 2 ∧
    ∀ i : Nat, i ≤ 3 →
      ihSuspBetti 3 lowerMidPerv torusBetti i =
        ihSuspBetti 3 upperMidPerv torusBetti (3 - i) := by
  refine ⟨by decide, ?_⟩
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => exact absurd hi (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.le_add_left 3 k)))

theorem OMA.solution : type_of% @OMA.S_mo_309113.main :=
  ⟨cw_vs_strat,
   fun p hp => ⟨perv_bound p hp, dual_is_perv p hp, dual_invol p hp, dual_sum p hp⟩,
   canonical_pervs,
   ih_suspension_poincare,
   torus_contrast⟩
