import OMAStatements.S_mo_265041

/-!
# Proof of MathOverflow 265041 (Smolyak cubature always has a negative weight)

Since `μ` is an atomless probability measure (`μ s = 0` for every finite set `s`), the finitely
supported rule `Q 0` cannot integrate `p(X) = ∏ c ∈ (Q 0).support, (X - c)^2` exactly: the
quadrature sum is `0`, while `∫ p dμ > 0`. By exactness for arbitrarily high degree, there exists
a least index `m ≥ 1` with `Q m ≠ Q 0`. Then `delta Q j = 0` for all `1 ≤ j < m`, and
`delta Q m = Q m - Q 0`. Since `Q m` and `Q 0` both have total weight `1` (`Exact μ (Q i) 0`),
there exists `a : ℝ` with `Q m a < Q 0 a`.
* If `Q 0 a < 0`, then `grid Q 1 0 (fun _ => a) = Q 0 a < 0`.
* If `Q 0 a = 0`, then `grid Q 1 m (fun _ => a) = Q m a < 0`.
* If `0 < Q 0 a`, induction on `n` shows
  `grid Q (n + 1) m (fun _ => a) = (Q 0 a) ^ n * (Q 0 a + (n + 1) * (Q m a - Q 0 a))`,
  which becomes strictly negative for sufficiently large `n`.
-/

namespace OMA.P_mo_265041

open OMA.S_mo_265041

private lemma sum_delta (Q : ℕ → ℝ →₀ ℝ) (l : ℕ) (a : ℝ) :
    ∑ i ∈ Finset.range (l + 1), delta Q i a = Q l a := by
  induction l with
  | zero => simp [delta]
  | succ l ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [delta]
    ring

private lemma grid_const_lt (Q : ℕ → ℝ →₀ ℝ) (m : ℕ) (a : ℝ)
    (hdelta0 : ∀ j : ℕ, 1 ≤ j → j < m → delta Q j a = 0) :
    ∀ n l : ℕ, l < m → grid Q n l (fun _ => a) = (Q 0 a) ^ n := by
  intro n
  induction n with
  | zero =>
    intro l _
    simp [grid]
  | succ n ih =>
    intro l hl
    simp only [grid]
    rw [Finset.sum_eq_single 0]
    · simp only [delta, Nat.sub_zero]
      rw [ih l hl, pow_succ']
    · intro i hi hne
      rw [Finset.mem_range] at hi
      have h1 : 1 ≤ i := Nat.pos_of_ne_zero hne
      have h2 : i < m := by omega
      rw [hdelta0 i h1 h2, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_range.mpr (Nat.succ_pos l)

private lemma grid_const_eq (Q : ℕ → ℝ →₀ ℝ) (m : ℕ) (hm : 0 < m) (a : ℝ)
    (hdelta0 : ∀ j : ℕ, 1 ≤ j → j < m → delta Q j a = 0)
    (hdeltam : delta Q m a = Q m a - Q 0 a) :
    ∀ n : ℕ, grid Q (n + 1) m (fun _ => a) =
      (Q 0 a) ^ n * (Q 0 a + ((n : ℝ) + 1) * (Q m a - Q 0 a)) := by
  intro n
  induction n with
  | zero =>
    simp only [grid, mul_one, pow_zero, one_mul, Nat.cast_zero, zero_add]
    rw [sum_delta]
    ring
  | succ n ih =>
    change ∑ i ∈ Finset.range (m + 1), delta Q i a * grid Q (n + 1) (m - i) (fun _ => a) = _
    have hsplit :
        ∑ i ∈ Finset.range (m + 1), delta Q i a * grid Q (n + 1) (m - i) (fun _ => a) =
          delta Q 0 a * grid Q (n + 1) (m - 0) (fun _ => a) +
            delta Q m a * grid Q (n + 1) (m - m) (fun _ => a) := by
      rw [Finset.sum_range_succ]
      have hpre :
          ∑ i ∈ Finset.range m, delta Q i a * grid Q (n + 1) (m - i) (fun _ => a) =
            delta Q 0 a * grid Q (n + 1) (m - 0) (fun _ => a) := by
        rw [Finset.sum_eq_single 0]
        · intro i hi hne
          rw [Finset.mem_range] at hi
          rw [hdelta0 i (Nat.pos_of_ne_zero hne) hi, zero_mul]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr hm)
      rw [hpre]
    rw [hsplit, Nat.sub_zero, Nat.sub_self, ih,
      grid_const_lt Q m a hdelta0 (n + 1) 0 hm, hdeltam]
    simp only [delta, Nat.cast_add, Nat.cast_one]
    ring

end OMA.P_mo_265041

theorem OMA.solution : type_of% @OMA.S_mo_265041.main := by
  intro μ hprob Q hμ_zero hint hexact0 hexact_all
  classical
  have hne_exists : ∃ i : ℕ, Q i ≠ Q 0 := by
    let s : Finset ℝ := (Q 0).support
    let p : Polynomial ℝ := ∏ c ∈ s, (Polynomial.X - Polynomial.C c) ^ 2
    have hp_eval : ∀ x : ℝ, p.eval x = ∏ c ∈ s, (x - c) ^ 2 := by
      intro x
      simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have hp_nonneg : ∀ x : ℝ, 0 ≤ p.eval x := by
      intro x
      rw [hp_eval]
      exact Finset.prod_nonneg (fun c _ => sq_nonneg _)
    have hp_zero_on_s : ∀ x ∈ s, p.eval x = 0 := by
      intro x hx
      rw [hp_eval]
      exact Finset.prod_eq_zero hx (by simp)
    have hQ0_sum : (Q 0).sum (fun x w => w * p.eval x) = 0 := by
      rw [Finsupp.sum]
      exact Finset.sum_eq_zero (fun x hx => by rw [hp_zero_on_s x hx, mul_zero])
    have hint_pos : 0 < ∫ x, p.eval x ∂μ := by
      have hint_nonneg : 0 ≤ ∫ x, p.eval x ∂μ := MeasureTheory.integral_nonneg hp_nonneg
      have hint_ne : ∫ x, p.eval x ∂μ ≠ 0 := by
        intro h0
        have hzero_ae : (fun x => p.eval x) =ᵐ[μ] 0 :=
          (MeasureTheory.integral_eq_zero_iff_of_nonneg hp_nonneg (hint p)).mp h0
        have hnot_mem_ae : ∀ᵐ x ∂μ, x ∉ (s : Set ℝ) := by
          rw [MeasureTheory.ae_iff]
          simpa using hμ_zero s
        have hpos_ae : ∀ᵐ x ∂μ, 0 < p.eval x := by
          filter_upwards [hnot_mem_ae] with x hx
          rw [hp_eval]
          apply Finset.prod_pos
          intro c hc
          have hne : x - c ≠ 0 := sub_ne_zero.mpr (fun hxc => hx (hxc ▸ hc))
          exact sq_pos_of_ne_zero hne
        have hfalse_ae : ∀ᵐ x ∂μ, False := by
          filter_upwards [hzero_ae, hpos_ae] with x hx0 hxp
          have hx0' : p.eval x = 0 := hx0
          linarith
        have huniv0 : μ Set.univ = 0 := by
          rw [MeasureTheory.ae_iff] at hfalse_ae
          simp at hfalse_ae
        rw [MeasureTheory.measure_univ] at huniv0
        exact one_ne_zero huniv0
      exact lt_of_le_of_ne hint_nonneg (Ne.symm hint_ne)
    obtain ⟨i, hi⟩ := hexact_all p.natDegree
    refine ⟨i, ?_⟩
    intro heq
    have hQi := hi p le_rfl
    rw [heq, hQ0_sum] at hQi
    linarith
  let m : ℕ := Nat.find hne_exists
  have hm_ne : Q m ≠ Q 0 := Nat.find_spec hne_exists
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_ne
    exact hm_ne rfl
  have hm_min : ∀ j : ℕ, j < m → Q j = Q 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hne_exists hj hne
  have hsum_one : ∀ i : ℕ, (Q i).sum (fun _ w => w) = 1 := by
    intro i
    have h := hexact0 i 1 (by simp)
    simp only [Polynomial.eval_one, mul_one, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul] at h
    exact h
  have hex_lt : ∃ a : ℝ, Q m a < Q 0 a := by
    by_contra hall
    push Not at hall
    let U : Finset ℝ := (Q m).support ∪ (Q 0).support
    have hsum_m : ∑ x ∈ U, Q m x = (Q m).sum (fun _ w => w) := by
      rw [Finsupp.sum]
      symm
      exact Finset.sum_subset Finset.subset_union_left (fun x _ hx => Finsupp.notMem_support_iff.mp hx)
    have hsum_0 : ∑ x ∈ U, Q 0 x = (Q 0).sum (fun _ w => w) := by
      rw [Finsupp.sum]
      symm
      exact Finset.sum_subset Finset.subset_union_right (fun x _ hx => Finsupp.notMem_support_iff.mp hx)
    have hsum_eq : ∑ x ∈ U, Q 0 x = ∑ x ∈ U, Q m x := by
      rw [hsum_0, hsum_m, hsum_one 0, hsum_one m]
    have hpoint : ∀ x ∈ U, Q 0 x = Q m x :=
      (Finset.sum_eq_sum_iff_of_le (fun x _ => hall x)).mp hsum_eq
    apply hm_ne
    ext x
    by_cases hx : x ∈ U
    · exact (hpoint x hx).symm
    · have hxm : x ∉ (Q m).support := fun h => hx (Finset.mem_union_left _ h)
      have hx0 : x ∉ (Q 0).support := fun h => hx (Finset.mem_union_right _ h)
      rw [Finsupp.notMem_support_iff.mp hxm, Finsupp.notMem_support_iff.mp hx0]
  obtain ⟨a, ha_lt⟩ := hex_lt
  rcases lt_trichotomy (Q 0 a) 0 with hneg | hzero | hpos
  · refine ⟨1, 0, fun _ => a, ?_⟩
    simp only [OMA.S_mo_265041.grid, mul_one]
    rw [OMA.P_mo_265041.sum_delta]
    exact hneg
  · refine ⟨1, m, fun _ => a, ?_⟩
    simp only [OMA.S_mo_265041.grid, mul_one]
    rw [OMA.P_mo_265041.sum_delta]
    linarith
  · have hdelta0 : ∀ j : ℕ, 1 ≤ j → j < m → OMA.S_mo_265041.delta Q j a = 0 := by
      intro j hj1 hjm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [OMA.S_mo_265041.delta]
      rw [hm_min (k + 1) hjm, hm_min k (by omega), sub_self]
    have hdeltam : OMA.S_mo_265041.delta Q m a = Q m a - Q 0 a := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      rw [hk]
      simp only [OMA.S_mo_265041.delta]
      rw [hm_min k (by omega)]
    have hdiff_pos : 0 < Q 0 a - Q m a := sub_pos.mpr ha_lt
    obtain ⟨n, hn⟩ := exists_nat_gt (Q 0 a / (Q 0 a - Q m a))
    refine ⟨n + 1, m, fun _ => a, ?_⟩
    rw [OMA.P_mo_265041.grid_const_eq Q m hm_pos a hdelta0 hdeltam n]
    have hpow_pos : 0 < (Q 0 a) ^ n := pow_pos hpos n
    have hmul : Q 0 a < (n : ℝ) * (Q 0 a - Q m a) := (div_lt_iff₀ hdiff_pos).mp hn
    have hfac_neg : Q 0 a + ((n : ℝ) + 1) * (Q m a - Q 0 a) < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg hpow_pos hfac_neg
