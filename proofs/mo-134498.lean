import OMAStatements.S_mo_134498

namespace P_mo_134498

open MeasureTheory Filter

/-- Auxiliary sequence `M`: `M 0 = 1`, `M (k + 1) = M k + 2 ^ ((k + 1) ^ 2)`. -/
private def M : ℕ → ℕ
  | 0 => 1
  | k + 1 => M k + 2 ^ ((k + 1) ^ 2)

/-- `Q k = (M k)!`. -/
private def Q (k : ℕ) : ℕ := Nat.factorial (M k)

private lemma M_pos (k : ℕ) : 1 ≤ M k := by
  induction k with
  | zero => simp [M]
  | succ k ih =>
    simp only [M]
    exact Nat.le_add_right_of_le ih

private lemma M_ge_succ (k : ℕ) : k + 1 ≤ M k := by
  induction k with
  | zero => simp [M]
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ ((k + 1) ^ 2) := Nat.one_le_pow _ _ (by decide)
    simp only [M]
    omega

private lemma M_succ_ge (k : ℕ) : M k + 2 ≤ M (k + 1) := by
  have h1 : 1 ≤ (k + 1) ^ 2 := Nat.succ_le_succ (Nat.zero_le _)
  have hpow : 2 ≤ 2 ^ ((k + 1) ^ 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((k + 1) ^ 2) := Nat.pow_le_pow_right (by decide) h1
  simp only [M]
  omega

private lemma Q_pos (k : ℕ) : 0 < Q k := Nat.factorial_pos _

private lemma Q_strictMono : StrictMono Q := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have hM : M k < M (k + 1) := by
    have := M_succ_ge k
    omega
  have hpos : 0 < M k := M_pos k
  exact Nat.factorial_lt (by omega) |>.mpr hM

private lemma Q_ge_succ (k : ℕ) : k + 1 ≤ Q k := by
  calc k + 1 ≤ M k := M_ge_succ k
    _ ≤ Nat.factorial (M k) := Nat.self_le_factorial _

private lemma pow_le_M_succ (k : ℕ) : 2 ^ ((k + 1) ^ 2) ≤ M (k + 1) := by
  simp [M]

private lemma Q_succ_div_mem (k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2 ^ ((k + 1) ^ 2)) :
    Q k < Q (k + 1) / d ∧ Q (k + 1) / d ≤ Q (k + 1) ∧ (Q (k + 1) / d) ∣ Q (k + 1) := by
  have hd_le_M : d ≤ M (k + 1) := le_trans hd2 (pow_le_M_succ k)
  have hdvd : d ∣ Q (k + 1) := Nat.dvd_factorial hd1 hd_le_M
  have hmul : Q (k + 1) / d * d = Q (k + 1) := Nat.div_mul_cancel hdvd
  have hdiv_dvd : (Q (k + 1) / d) ∣ Q (k + 1) := ⟨d, hmul.symm⟩
  have hdiv_le : Q (k + 1) / d ≤ Q (k + 1) := Nat.div_le_self _ _
  have hM_sub : M k + 1 ≤ M (k + 1) - 1 := by
    have := M_succ_ge k
    omega
  have hfact_lt : Q k < Nat.factorial (M (k + 1) - 1) := by
    have h1 : Q k < Nat.factorial (M k + 1) :=
      (Nat.factorial_lt (by have := M_pos k; omega)).mpr (by omega)
    exact lt_of_lt_of_le h1 (Nat.factorial_le hM_sub)
  have hQ_eq : Q (k + 1) = M (k + 1) * Nat.factorial (M (k + 1) - 1) := by
    have hpos : 0 < M (k + 1) := by omega
    rw [Q, ← Nat.mul_factorial_pred hpos.ne']
  have hmul_lt : d * Q k < Q (k + 1) := by
    rw [hQ_eq]
    have hd_pos : 0 < d := by omega
    calc d * Q k < d * Nat.factorial (M (k + 1) - 1) := Nat.mul_lt_mul_of_pos_left hfact_lt hd_pos
      _ ≤ M (k + 1) * Nat.factorial (M (k + 1) - 1) := Nat.mul_le_mul_right _ hd_le_M
  have hlt : Q k < Q (k + 1) / d := by
    by_contra h
    have hle : Q (k + 1) / d ≤ Q k := Nat.le_of_not_lt h
    have h1 : Q (k + 1) / d * d ≤ Q k * d := Nat.mul_le_mul_right d hle
    rw [hmul, Nat.mul_comm (Q k) d] at h1
    omega
  exact ⟨hlt, hdiv_le, hdiv_dvd⟩

private noncomputable def phi (q : ℕ) : ℝ :=
  ∑ k ∈ Finset.range q,
    if Q k < q ∧ q ≤ Q (k + 1) ∧ q ∣ Q (k + 1) then
      1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))
    else 0

private lemma phi_nonneg (q : ℕ) : 0 ≤ phi q := by
  refine Finset.sum_nonneg ?_
  intro k _
  split_ifs <;> positivity

private lemma phi_eq_of_mem {k q : ℕ} (hq1 : Q k < q) (hq2 : q ≤ Q (k + 1)) (hdvd : q ∣ Q (k + 1)) :
    phi q = 1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)) := by
  have hk_mem : k ∈ Finset.range q := by
    rw [Finset.mem_range]
    have := Q_ge_succ k
    omega
  rw [phi, Finset.sum_eq_single k]
  · simp [hq1, hq2, hdvd]
  · intro j _ hjk
    have hj_not : ¬ (Q j < q ∧ q ≤ Q (j + 1) ∧ q ∣ Q (j + 1)) := by
      rintro ⟨hj1, hj2, _⟩
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have hle : Q (j + 1) ≤ Q k := Q_strictMono.monotone (Nat.succ_le_of_lt hlt)
        omega
      · exact hjk rfl
      · have hle : Q (k + 1) ≤ Q j := Q_strictMono.monotone (Nat.succ_le_of_lt hgt)
        omega
    simp [hj_not]
  · intro hk_nmem
    exact absurd hk_mem hk_nmem

private lemma phi_eq_zero_of_all_not {q : ℕ}
    (h : ∀ k, ¬ (Q k < q ∧ q ≤ Q (k + 1) ∧ q ∣ Q (k + 1))) : phi q = 0 := by
  refine Finset.sum_eq_zero ?_
  intro k _
  simp [h k]

private lemma phi_pos_iff {q : ℕ} :
    0 < phi q ↔ ∃ k, Q k < q ∧ q ≤ Q (k + 1) ∧ q ∣ Q (k + 1) := by
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    rw [phi_eq_zero_of_all_not (fun k hk => hno k hk.1 hk.2.1 hk.2.2)] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨k, h1, h2, h3⟩
    rw [phi_eq_of_mem h1 h2 h3]
    have hQ : (0 : ℝ) < (Q (k + 1) : ℝ) := by exact_mod_cast Q_pos (k + 1)
    positivity

private lemma harmonic_two_pow (r : ℕ) :
    (r : ℝ) / 2 ≤ ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have hpow_le : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ r)
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (r + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ r) ∪ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ r)) (Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1
      rw [Finset.mem_Ioc] at hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hioc : (1 : ℝ) / 2 ≤ ∑ d ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / (d : ℝ) := by
      have hsub_eq : 2 ^ (r + 1) - 2 ^ r = 2 ^ r := by
        have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
        omega
      have hcard : (Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ)).card = 2 ^ r := by
        rw [Nat.card_Ioc, hsub_eq]
      have hterm : ∀ d ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
          (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by
        intro d hd
        rw [Finset.mem_Ioc] at hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        exact one_div_le_one_div_of_le hd_pos (by exact_mod_cast hd.2)
      have hconst : (1 : ℝ) / 2 =
          ((2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
        push_cast
        have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
        field_simp [hne]
        ring
      have hsum_const : ∑ _d ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
          (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) =
          ((2 ^ r : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
      calc (1 : ℝ) / 2
          = ∑ _d ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ),
              (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) := by rw [hconst, hsum_const]
        _ ≤ ∑ d ∈ Finset.Ioc (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℝ) / (d : ℝ) :=
            Finset.sum_le_sum hterm
    push_cast
    linarith

end P_mo_134498

open MeasureTheory Filter P_mo_134498 in
theorem OMA.solution : type_of% @OMA.S_mo_134498.main := by
  refine ⟨phi, phi_nonneg, ?_, ?_, ?_⟩
  · -- Not antitone on Set.Ici 1
    intro hanti
    have hQ2_ge : 10 ≤ Q 2 := by
      have hM2 : 19 ≤ M 2 := by decide
      calc 10 ≤ 19 := by decide
        _ ≤ Nat.factorial 19 := Nat.self_le_factorial 19
        _ ≤ Q 2 := Nat.factorial_le hM2
    have hQ1_lt : Q 1 < Q 2 - 1 := by
      have hQ1 : Q 1 = 6 := by decide
      omega
    have h1_le : (1 : ℕ) ≤ Q 2 - 1 := by omega
    have hle : Q 2 - 1 ≤ Q 2 := by omega
    have hmono := hanti h1_le (by omega : 1 ≤ Q 2) hle
    have hphi_zero : phi (Q 2 - 1) = 0 := by
      apply phi_eq_zero_of_all_not
      rintro k ⟨hk1, hk2, hk3⟩
      have hk_eq : k = 1 := by
        rcases lt_trichotomy k 1 with hlt | rfl | hgt
        · have : Q (k + 1) ≤ Q 1 := Q_strictMono.monotone (by omega)
          omega
        · rfl
        · have : Q 2 ≤ Q k := Q_strictMono.monotone (by omega)
          omega
      subst hk_eq
      have hdvd1 : (Q 2 - 1) ∣ 1 := by
        have hk3' : (Q 2 - 1) ∣ Q 2 := hk3
        have hsub := Nat.dvd_sub hk3' (dvd_refl (Q 2 - 1))
        have : Q 2 - (Q 2 - 1) = 1 := by omega
        rwa [this] at hsub
      have := Nat.le_of_dvd (by decide) hdvd1
      omega
    have hphi_pos : 0 < phi (Q 2) := by
      rw [phi_eq_of_mem (Q_strictMono (by decide : 1 < 2)) le_rfl dvd_rfl]
      have hQ2 : (0 : ℝ) < (Q 2 : ℝ) := by exact_mod_cast Q_pos 2
      positivity
    dsimp only at hmono
    rw [hphi_zero, mul_zero] at hmono
    have hmul_pos : 0 < ((Q 2 : ℕ) : ℝ) * phi (Q 2) := by
      have hQ2_pos : (0 : ℝ) < (Q 2 : ℝ) := by exact_mod_cast Q_pos 2
      exact mul_pos hQ2_pos hphi_pos
    linarith
  · -- Not summable
    intro hsum
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (∑' q : ℕ, (q : ℝ) * phi q))
    have hsum_le : ∑ q ∈ Finset.range (Q K + 1), (q : ℝ) * phi q ≤
        ∑' q : ℕ, (q : ℝ) * phi q := by
      refine hsum.sum_le_tsum (Finset.range (Q K + 1)) ?_
      intro q _
      exact mul_nonneg (Nat.cast_nonneg _) (phi_nonneg q)
    have hblock : ∀ k ∈ Finset.range K,
        (1 : ℝ) / 2 ≤ ∑ q ∈ Finset.Ioc (Q k) (Q (k + 1)), (q : ℝ) * phi q := by
      intro k _
      let r := (k + 1) ^ 2
      let f : ℕ → ℕ := fun d => Q (k + 1) / d
      have hinj : ∀ d1 ∈ Finset.Icc (1 : ℕ) (2 ^ r), ∀ d2 ∈ Finset.Icc (1 : ℕ) (2 ^ r),
          f d1 = f d2 → d1 = d2 := by
        intro d1 hd1 d2 hd2 heq
        rw [Finset.mem_Icc] at hd1 hd2
        have hdvd1 : d1 ∣ Q (k + 1) := Nat.dvd_factorial hd1.1 (le_trans hd1.2 (pow_le_M_succ k))
        have hdvd2 : d2 ∣ Q (k + 1) := Nat.dvd_factorial hd2.1 (le_trans hd2.2 (pow_le_M_succ k))
        have h1 : f d1 * d1 = Q (k + 1) := Nat.div_mul_cancel hdvd1
        have h2 : f d2 * d2 = Q (k + 1) := Nat.div_mul_cancel hdvd2
        rw [heq] at h1
        have hpos2 : 0 < f d2 :=
          lt_of_le_of_lt (Nat.zero_le _) (Q_succ_div_mem k d2 hd2.1 hd2.2).1
        exact Nat.eq_of_mul_eq_mul_left hpos2 (h1.trans h2.symm)
      have hmaps : ∀ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), f d ∈ Finset.Ioc (Q k) (Q (k + 1)) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hm := Q_succ_div_mem k d hd.1 hd.2
        rw [Finset.mem_Ioc]
        exact ⟨hm.1, hm.2.1⟩
      have himg_le : ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (f d : ℝ) * phi (f d) ≤
          ∑ q ∈ Finset.Ioc (Q k) (Q (k + 1)), (q : ℝ) * phi q := by
        rw [← Finset.sum_image (f := fun q : ℕ => (q : ℝ) * phi q) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
          exact hmaps d hd
        · intro q _ _
          exact mul_nonneg (Nat.cast_nonneg _) (phi_nonneg q)
      have heval : ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (f d : ℝ) * phi (f d) =
          (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro d hd
        rw [Finset.mem_Icc] at hd
        have hm := Q_succ_div_mem k d hd.1 hd.2
        rw [phi_eq_of_mem hm.1 hm.2.1 hm.2.2]
        have hdvd : d ∣ Q (k + 1) := Nat.dvd_factorial hd.1 (le_trans hd.2 (pow_le_M_succ k))
        have hmul : (f d : ℝ) * (d : ℝ) = (Q (k + 1) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hQ_ne : (Q (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (Q_pos (k + 1)).ne'
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        have hk_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hQ_ne, hd_ne, hk_ne]
        linarith [hmul]
      have hharm := harmonic_two_pow r
      have hr_eq : (r : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 2 := by
        simp [r]
      have hlow : (1 : ℝ) / 2 ≤
          (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) := by
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
        calc (1 : ℝ) / 2
            = (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := by
              field_simp [hpos.ne']
          _ = (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * ((r : ℝ) / 2) := by rw [hr_eq]
          _ ≤ (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) * ∑ d ∈ Finset.Icc (1 : ℕ) (2 ^ r), (1 : ℝ) / (d : ℝ) := by
              exact mul_le_mul_of_nonneg_left hharm (by positivity)
      linarith [himg_le, heval, hlow]
    have hbiUnion_sub : (Finset.range K).biUnion (fun k => Finset.Ioc (Q k) (Q (k + 1))) ⊆
        Finset.range (Q K + 1) := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨k, hk, hqk⟩
      rw [Finset.mem_range] at hk ⊢
      rw [Finset.mem_Ioc] at hqk
      have hle : Q (k + 1) ≤ Q K := Q_strictMono.monotone (by omega)
      omega
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range K) (fun k => Finset.Ioc (Q k) (Q (k + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro q hqi hqj
      rw [Finset.mem_Ioc] at hqi hqj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : Q (i + 1) ≤ Q j := Q_strictMono.monotone (by omega)
        omega
      · have : Q (j + 1) ≤ Q i := Q_strictMono.monotone (by omega)
        omega
    have hbig : (K : ℝ) / 2 ≤ ∑ q ∈ Finset.range (Q K + 1), (q : ℝ) * phi q := by
      calc (K : ℝ) / 2
          = ∑ _k ∈ Finset.range K, (1 : ℝ) / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
            ring
        _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Finset.Ioc (Q k) (Q (k + 1)), (q : ℝ) * phi q :=
            Finset.sum_le_sum hblock
        _ = ∑ q ∈ (Finset.range K).biUnion (fun k => Finset.Ioc (Q k) (Q (k + 1))),
              (q : ℝ) * phi q := (Finset.sum_biUnion hdisj).symm
        _ ≤ ∑ q ∈ Finset.range (Q K + 1), (q : ℝ) * phi q := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub ?_
            intro q _ _
            exact mul_nonneg (Nat.cast_nonneg _) (phi_nonneg q)
    linarith
  · -- Lebesgue measure zero
    have hunion : OMA.S_mo_134498.approxSet phi =
        ⋃ N : ℕ, OMA.S_mo_134498.approxSet phi ∩ Set.Icc (-(N : ℝ)) (N : ℝ) := by
      ext θ
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro hθ
        obtain ⟨N, hN⟩ := exists_nat_ge |θ|
        exact ⟨N, hθ, neg_le_of_abs_le hN, le_of_abs_le hN⟩
      · rintro ⟨N, hθ, _⟩
        exact hθ
    rw [hunion]
    refine measure_iUnion_null ?_
    intro N
    let E : ℕ → Set ℝ := fun k =>
      ⋃ p ∈ Finset.Icc (-(((N : ℤ) * (Q (k + 1) : ℤ)) + 1)) (((N : ℤ) * (Q (k + 1) : ℤ)) + 1),
        Metric.ball ((p : ℝ) / (Q (k + 1) : ℝ)) (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)))
    have hsub : OMA.S_mo_134498.approxSet phi ∩ Set.Icc (-(N : ℝ)) (N : ℝ) ⊆
        Filter.limsup E Filter.atTop := by
      intro θ ⟨hinf, hθ_lo, hθ_hi⟩
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
      intro K
      let bound : Finset (ℤ × ℕ) :=
        (Finset.Icc (-(((N : ℤ) + 1) * (Q K : ℤ) + 1)) (((N : ℤ) + 1) * (Q K : ℤ) + 1)) ×ˢ
          Finset.Icc (1 : ℕ) (Q K)
      have hnot_sub : ¬ ({pq : ℤ × ℕ | 0 < pq.2 ∧ |θ - (pq.1 : ℝ) / (pq.2 : ℝ)| < phi pq.2} ⊆
          ↑bound) := by
        intro hsub_b
        exact hinf (bound.finite_toSet.subset hsub_b)
      rw [Set.not_subset] at hnot_sub
      rcases hnot_sub with ⟨⟨p, q⟩, ⟨hq_pos, hdist⟩, hpq_nmem⟩
      have hphi_pos : 0 < phi q := lt_of_le_of_lt (abs_nonneg _) hdist
      obtain ⟨k, hk1, hk2, hdvd⟩ := phi_pos_iff.mp hphi_pos
      have hphi_eq := phi_eq_of_mem hk1 hk2 hdvd
      have hq_gt_QK : Q K < q := by
        by_contra hq_le
        have hq_le' : q ≤ Q K := Nat.le_of_not_lt hq_le
        apply hpq_nmem
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, hq_pos, hq_le'⟩
        · have hphi_le : phi q ≤ 1 := by
            rw [hphi_eq]
            have h1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)) := by
              have ha : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
              have hb : (1 : ℝ) ≤ (Q (k + 1) : ℝ) := by exact_mod_cast Q_pos (k + 1)
              nlinarith
            exact div_le_one_of_le₀ h1 (by positivity)
          have hpq_abs : |(p : ℝ) / (q : ℝ)| ≤ (N : ℝ) + 1 := by
            have hθ_abs : |θ| ≤ (N : ℝ) := abs_le.mpr ⟨hθ_lo, hθ_hi⟩
            have h1 : |(p : ℝ) / (q : ℝ)| ≤ |θ| + |θ - (p : ℝ) / (q : ℝ)| := by
              calc |(p : ℝ) / (q : ℝ)| = |θ - (θ - (p : ℝ) / (q : ℝ))| := by ring_nf
                _ ≤ |θ| + |θ - (p : ℝ) / (q : ℝ)| := abs_sub _ _
            linarith
          have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
          have hp_abs : |(p : ℝ)| ≤ ((N : ℝ) + 1) * (q : ℝ) := by
            rwa [abs_div, Nat.abs_cast, div_le_iff₀ hq_real] at hpq_abs
          have hq_real_le : (q : ℝ) ≤ (Q K : ℝ) := by exact_mod_cast hq_le'
          have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
          have hp_lo : (-(((N : ℤ) + 1) * (Q K : ℤ) + 1) : ℝ) ≤ (p : ℝ) := by
            push_cast
            linarith [neg_le_of_abs_le hp_abs, mul_le_mul_of_nonneg_left hq_real_le hN0]
          exact_mod_cast hp_lo
        · have hphi_le : phi q ≤ 1 := by
            rw [hphi_eq]
            have h1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)) := by
              have ha : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
              have hb : (1 : ℝ) ≤ (Q (k + 1) : ℝ) := by exact_mod_cast Q_pos (k + 1)
              nlinarith
            exact div_le_one_of_le₀ h1 (by positivity)
          have hpq_abs : |(p : ℝ) / (q : ℝ)| ≤ (N : ℝ) + 1 := by
            have hθ_abs : |θ| ≤ (N : ℝ) := abs_le.mpr ⟨hθ_lo, hθ_hi⟩
            have h1 : |(p : ℝ) / (q : ℝ)| ≤ |θ| + |θ - (p : ℝ) / (q : ℝ)| := by
              calc |(p : ℝ) / (q : ℝ)| = |θ - (θ - (p : ℝ) / (q : ℝ))| := by ring_nf
                _ ≤ |θ| + |θ - (p : ℝ) / (q : ℝ)| := abs_sub _ _
            linarith
          have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
          have hp_abs : |(p : ℝ)| ≤ ((N : ℝ) + 1) * (q : ℝ) := by
            rwa [abs_div, Nat.abs_cast, div_le_iff₀ hq_real] at hpq_abs
          have hq_real_le : (q : ℝ) ≤ (Q K : ℝ) := by exact_mod_cast hq_le'
          have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
          have hp_hi : (p : ℝ) ≤ ((((N : ℤ) + 1) * (Q K : ℤ) + 1 : ℤ) : ℝ) := by
            push_cast
            linarith [le_of_abs_le hp_abs, mul_le_mul_of_nonneg_left hq_real_le hN0]
          exact_mod_cast hp_hi
      have hk_ge_K : K ≤ k := by
        by_contra hlt
        have hle_k : k + 1 ≤ K := Nat.le_of_not_lt (by omega)
        have hle : Q (k + 1) ≤ Q K := Q_strictMono.monotone hle_k
        omega
      refine ⟨k, hk_ge_K, ?_⟩
      rcases hdvd with ⟨m, hm⟩
      let p' : ℤ := p * (m : ℤ)
      have hm_pos : 0 < m := by
        by_contra hm0
        have : m = 0 := by omega
        rw [this, mul_zero] at hm
        have := Q_pos (k + 1)
        omega
      have hfrac : (p : ℝ) / (q : ℝ) = (p' : ℝ) / (Q (k + 1) : ℝ) := by
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        have hQ_real : (Q (k + 1) : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
        push_cast [p']
        rw [hQ_real]
        field_simp [hq_ne, hm_ne]
      rw [hfrac, hphi_eq] at hdist
      have hp'_bound : |p'| ≤ (N : ℤ) * (Q (k + 1) : ℤ) + 1 := by
        have hθ_abs : |θ| ≤ (N : ℝ) := abs_le.mpr ⟨hθ_lo, hθ_hi⟩
        have hQ_pos_real : (0 : ℝ) < (Q (k + 1) : ℝ) := by exact_mod_cast Q_pos (k + 1)
        have h1 : |(p' : ℝ) / (Q (k + 1) : ℝ)| ≤
            |θ| + |θ - (p' : ℝ) / (Q (k + 1) : ℝ)| := by
          calc |(p' : ℝ) / (Q (k + 1) : ℝ)|
              = |θ - (θ - (p' : ℝ) / (Q (k + 1) : ℝ))| := by ring_nf
            _ ≤ |θ| + |θ - (p' : ℝ) / (Q (k + 1) : ℝ)| := abs_sub _ _
        have hr_le : 1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)) ≤ 1 / (Q (k + 1) : ℝ) := by
          have ha : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
            nlinarith
          exact one_div_le_one_div_of_le hQ_pos_real (by nlinarith)
        have h2 : |(p' : ℝ)| / (Q (k + 1) : ℝ) < (N : ℝ) + 1 / (Q (k + 1) : ℝ) := by
          calc |(p' : ℝ)| / (Q (k + 1) : ℝ) = |(p' : ℝ) / (Q (k + 1) : ℝ)| := by
                rw [abs_div, Nat.abs_cast]
            _ < (N : ℝ) + 1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)) := by linarith
            _ ≤ (N : ℝ) + 1 / (Q (k + 1) : ℝ) := by linarith
        have h3 : |(p' : ℝ)| < (N : ℝ) * (Q (k + 1) : ℝ) + 1 := by
          have := (mul_lt_mul_of_pos_right h2 hQ_pos_real)
          field_simp [hQ_pos_real.ne'] at this
          linarith
        have h4 : (|p'| : ℝ) < ((N : ℤ) * (Q (k + 1) : ℤ) + 1 : ℝ) := by
          push_cast
          exact_mod_cast h3
        exact_mod_cast h4.le
      simp only [E, Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, Finset.mem_Icc]
      refine ⟨p', ⟨?_, ?_⟩, hdist⟩
      · exact neg_le_of_abs_le hp'_bound
      · exact le_of_abs_le hp'_bound
    refine measure_mono_null hsub ?_
    refine measure_limsup_atTop_eq_zero ?_
    have hvol_le : ∀ k : ℕ,
        volume (E k) ≤ ENNReal.ofReal ((4 * (N : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      intro k
      let Sfin := Finset.Icc (-(((N : ℤ) * (Q (k + 1) : ℤ)) + 1)) (((N : ℤ) * (Q (k + 1) : ℤ)) + 1)
      have h1 : volume (E k) ≤ ∑ p ∈ Sfin,
          volume (Metric.ball ((p : ℝ) / (Q (k + 1) : ℝ))
            (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)))) :=
        measure_biUnion_finset_le Sfin _
      have hcard : Sfin.card ≤ 2 * (N * Q (k + 1) + 1) + 1 := by
        simp only [Sfin, Int.card_Icc]
        omega
      have h2 : ∑ p ∈ Sfin,
          volume (Metric.ball ((p : ℝ) / (Q (k + 1) : ℝ))
            (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)))) =
          (Sfin.card : ENNReal) *
            ENNReal.ofReal (2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)))) := by
        simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]
      refine h1.trans (h2.le.trans ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard_r : (Sfin.card : ℝ) ≤ 2 * (N : ℝ) * (Q (k + 1) : ℝ) + 3 := by
        have : (Sfin.card : ℝ) ≤ (2 * (N * Q (k + 1) + 1) + 1 : ℕ) := by exact_mod_cast hcard
        push_cast at this
        linarith
      have hQ_ge1 : (1 : ℝ) ≤ (Q (k + 1) : ℝ) := by exact_mod_cast Q_pos (k + 1)
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hQ_pos_r : (0 : ℝ) < (Q (k + 1) : ℝ) := by exact_mod_cast Q_pos (k + 1)
      calc (Sfin.card : ℝ) * (2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))))
          ≤ (2 * (N : ℝ) * (Q (k + 1) : ℝ) + 3) *
              (2 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))) := by
            have hnonneg : 0 ≤ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))) := by positivity
            calc (Sfin.card : ℝ) * (2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))))
                ≤ (2 * (N : ℝ) * (Q (k + 1) : ℝ) + 3) *
                    (2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)))) :=
                  mul_le_mul_of_nonneg_right hcard_r hnonneg
              _ = (2 * (N : ℝ) * (Q (k + 1) : ℝ) + 3) *
                    (2 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))) := by ring
        _ ≤ (2 * (N : ℝ) * (Q (k + 1) : ℝ) + 3 * (Q (k + 1) : ℝ)) *
              (2 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ))) := by
            have hnonneg : 0 ≤ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 * (Q (k + 1) : ℝ)) := by positivity
            refine mul_le_mul_of_nonneg_right ?_ hnonneg
            linarith
        _ = (4 * (N : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
            field_simp [hQ_pos_r.ne', hk_pos.ne']
            ring
    have hsum_top : (∑' k : ℕ, ENNReal.ofReal ((4 * (N : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2)) ≠ ⊤ := by
      have hsumm : Summable (fun k : ℕ => (4 * (N : ℝ) + 6) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        have hbase : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
          Real.summable_one_div_nat_pow.mpr (by decide)
        have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          simpa using (summable_nat_add_iff 1).mpr hbase
        simpa [div_eq_mul_inv] using hshift.mul_left (4 * (N : ℝ) + 6)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_top (ENNReal.tsum_le_tsum hvol_le)
