import OMAStatements.S_mo_365715

private theorem iter_contraction {X : Type} {d : X → X → ℝ} {T : X → X} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) :
    ∀ (k : ℕ) (x y : X), d (T^[k] x) (T^[k] y) ≤ lam ^ k * d x y
  | 0, x, y => by simp
  | k + 1, x, y => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc d (T (T^[k] x)) (T (T^[k] y))
        ≤ lam * d (T^[k] x) (T^[k] y) := hT _ _
      _ ≤ lam * (lam ^ k * d x y) := mul_le_mul_of_nonneg_left (iter_contraction hlam0 hT k x y) hlam0

private theorem iter_fix {X : Type} {T : X → X} {x : X} (hx : T x = x) :
    ∀ k : ℕ, T^[k] x = x
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_fix hx k, hx]

private theorem bmetric_zero_of_forall_lt {a : ℝ} (ha : 0 ≤ a) (hlt : ∀ ε > 0, a < ε) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  exact lt_irrefl a (hlt a hpos)

private theorem bmetric_picard_prefix_bound {X : Type} {d : X → X → ℝ} {s : ℝ}
    (hs : 1 ≤ s) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    {T : X → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hslam : s * lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) (x₀ : X) :
    ∀ k : ℕ, d x₀ (T^[k] x₀) ≤ (s / (1 - s * lam)) * d x₀ (T x₀)
  | 0 => by
    simp only [Function.iterate_zero, id_eq, hd_self]
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hden_pos : 0 < 1 - s * lam := sub_pos.mpr hslam
    exact mul_nonneg (div_nonneg (le_of_lt hs_pos) (le_of_lt hden_pos)) (hd_nonneg _ _)
  | k + 1 => by
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hden_pos : 0 < 1 - s * lam := sub_pos.mpr hslam
    have hih := bmetric_picard_prefix_bound hs hd_nonneg hd_self hd_tri hlam0 hslam hT x₀ k
    have hstep : d (T x₀) (T^[k + 1] x₀) ≤ lam * ((s / (1 - s * lam)) * d x₀ (T x₀)) := by
      rw [Function.iterate_succ_apply']
      exact le_trans (hT x₀ (T^[k] x₀)) (mul_le_mul_of_nonneg_left hih hlam0)
    have htri : d x₀ (T^[k + 1] x₀) ≤ s * (d x₀ (T x₀) + d (T x₀) (T^[k + 1] x₀)) :=
      hd_tri x₀ (T x₀) (T^[k + 1] x₀)
    have halg :
        s * (d x₀ (T x₀) + lam * ((s / (1 - s * lam)) * d x₀ (T x₀))) =
        (s / (1 - s * lam)) * d x₀ (T x₀) := by
      have hne : 1 - s * lam ≠ 0 := ne_of_gt hden_pos
      have h1 : 1 + lam * (s / (1 - s * lam)) = 1 / (1 - s * lam) := by
        rw [mul_div_assoc', mul_comm lam s, one_add_div hne, sub_add_cancel]
      calc s * (d x₀ (T x₀) + lam * ((s / (1 - s * lam)) * d x₀ (T x₀)))
          = s * ((1 + lam * (s / (1 - s * lam))) * d x₀ (T x₀)) := by
              rw [add_mul, one_mul, mul_assoc]
        _ = s * ((1 / (1 - s * lam)) * d x₀ (T x₀)) := by rw [h1]
        _ = (s * (1 / (1 - s * lam))) * d x₀ (T x₀) := (mul_assoc _ _ _).symm
        _ = (s / (1 - s * lam)) * d x₀ (T x₀) := by rw [mul_one_div]
    calc d x₀ (T^[k + 1] x₀)
        ≤ s * (d x₀ (T x₀) + d (T x₀) (T^[k + 1] x₀)) := htri
      _ ≤ s * (d x₀ (T x₀) + lam * ((s / (1 - s * lam)) * d x₀ (T x₀))) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hstep) (le_of_lt hs_pos)
      _ = (s / (1 - s * lam)) * d x₀ (T x₀) := halg

private theorem bmetric_picard_cauchy_bound {X : Type} {d : X → X → ℝ} {s : ℝ}
    (hs : 1 ≤ s) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_self : ∀ x, d x x = 0)
    (hd_tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    {T : X → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hslam : s * lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y)
    (x₀ : X) {m n : ℕ} (hmn : m ≤ n) :
    d (T^[m] x₀) (T^[n] x₀) ≤ (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀) := by
  have hadd : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [hadd, Function.iterate_add_apply]
  have h1 := iter_contraction hlam0 hT m x₀ (T^[n - m] x₀)
  have h2 := bmetric_picard_prefix_bound hs hd_nonneg hd_self hd_tri hlam0 hslam hT x₀ (n - m)
  have hpow_nonneg : 0 ≤ lam ^ m := pow_nonneg hlam0 m
  calc d (T^[m] x₀) (T^[m] (T^[n - m] x₀))
      ≤ lam ^ m * d x₀ (T^[n - m] x₀) := h1
    _ ≤ lam ^ m * ((s / (1 - s * lam)) * d x₀ (T x₀)) := mul_le_mul_of_nonneg_left h2 hpow_nonneg
    _ = (s * lam ^ m / (1 - s * lam)) * d x₀ (T x₀) := by
        rw [← mul_assoc, mul_div_assoc', mul_comm (lam ^ m) s]

private theorem bmetric_fix_unique {X : Type} {d : X → X → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_eq0 : ∀ x y, d x y = 0 ↔ x = y)
    {T : X → X} {lam : ℝ} (hlam1 : lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y)
    {x y : X} (hx : T x = x) (hy : T y = y) : y = x := by
  have hle : d y x ≤ lam * d y x := by
    calc d y x = d (T y) (T x) := by rw [hy, hx]
      _ ≤ lam * d y x := hT y x
  have hmul : (1 - lam) * d y x ≤ 0 := by
    rw [sub_mul, one_mul]
    exact sub_nonpos.mpr hle
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hnonpos : d y x ≤ 0 := nonpos_of_mul_nonpos_right hmul h1lam
  have hzero : d y x = 0 := le_antisymm hnonpos (hd_nonneg y x)
  exact (hd_eq0 y x).mp hzero

private theorem bakhtin_small {X : Type} {d : X → X → ℝ} {s : ℝ}
    (hs : 1 ≤ s) (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_eq0 : ∀ x y, d x y = 0 ↔ x = y)
    (hd_symm : ∀ x y, d x y = d y x) (hd_tri : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (hcomp : ∀ u : ℕ → X,
      (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε) →
      ∃ x : X, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < ε)
    {T : X → X} {lam : ℝ} (hlam0 : 0 ≤ lam) (hslam : s * lam < 1)
    (hT : ∀ x y, d (T x) (T y) ≤ lam * d x y) (x₀ : X) :
    ∃ xstar : X, T xstar = xstar ∧ (∀ y : X, T y = y → y = xstar) := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hden_pos : 0 < 1 - s * lam := sub_pos.mpr hslam
  have hlam1 : lam < 1 := by
    have h1 : lam ≤ s * lam := by
      simpa using mul_le_mul_of_nonneg_right hs hlam0
    exact lt_of_le_of_lt h1 hslam
  have hd_self : ∀ x, d x x = 0 := fun x => (hd_eq0 x x).mpr rfl
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (T^[m] x₀) (T^[n] x₀) < ε := by
    intro ε hε
    set C : ℝ := (s / (1 - s * lam)) * d x₀ (T x₀) + 1
    have hC0 : 0 ≤ (s / (1 - s * lam)) * d x₀ (T x₀) :=
      mul_nonneg (div_nonneg (le_of_lt hs_pos) (le_of_lt hden_pos)) (hd_nonneg _ _)
    have hC_pos : 0 < C := by linarith
    rcases exists_pow_lt_of_lt_one (div_pos hε hC_pos) hlam1 with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → d (T^[a] x₀) (T^[b] x₀) < ε := by
      intro a b hNa hab
      have hcb := bmetric_picard_cauchy_bound hs hd_nonneg hd_self hd_tri hlam0 hslam hT x₀ hab
      have hpow_le : lam ^ a ≤ lam ^ N := pow_le_pow_of_le_one hlam0 (le_of_lt hlam1) hNa
      have hmul_lt : lam ^ N * C < ε := by
        calc lam ^ N * C < (ε / C) * C := mul_lt_mul_of_pos_right hN hC_pos
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hC_pos)
      have h1 : (s * lam ^ a / (1 - s * lam)) * d x₀ (T x₀) =
          lam ^ a * ((s / (1 - s * lam)) * d x₀ (T x₀)) := by
        rw [← mul_assoc, mul_div_assoc', mul_comm s (lam ^ a)]
      calc d (T^[a] x₀) (T^[b] x₀)
          ≤ lam ^ a * ((s / (1 - s * lam)) * d x₀ (T x₀)) := h1 ▸ hcb
        _ ≤ lam ^ N * ((s / (1 - s * lam)) * d x₀ (T x₀)) :=
            mul_le_mul_of_nonneg_right hpow_le hC0
        _ ≤ lam ^ N * C :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hlam0 N)
        _ < ε := hmul_lt
    rcases le_total m n with hmn | hnm
    · exact hbound m n hm hmn
    · rw [hd_symm]
      exact hbound n m hn hnm
  rcases hcomp (fun n => T^[n] x₀) hcauchy with ⟨xstar, hxstar⟩
  have hfix : T xstar = xstar := by
    apply (hd_eq0 (T xstar) xstar).mp
    apply bmetric_zero_of_forall_lt (hd_nonneg _ _)
    intro ε hε
    have h2s : 0 < 2 * s := mul_pos zero_lt_two hs_pos
    rcases hxstar (ε / (2 * s)) (div_pos hε h2s) with ⟨N, hN⟩
    have hN1 : d (T^[N] x₀) xstar < ε / (2 * s) := hN N (le_refl N)
    have hN2 : d (T^[N + 1] x₀) xstar < ε / (2 * s) := hN (N + 1) (Nat.le_succ N)
    have htri := hd_tri (T xstar) (T^[N + 1] x₀) xstar
    have hstep : d (T xstar) (T^[N + 1] x₀) < ε / (2 * s) := by
      rw [Function.iterate_succ_apply']
      calc d (T xstar) (T (T^[N] x₀))
          ≤ lam * d xstar (T^[N] x₀) := hT _ _
        _ = lam * d (T^[N] x₀) xstar := by rw [hd_symm]
        _ ≤ 1 * d (T^[N] x₀) xstar :=
            mul_le_mul_of_nonneg_right (le_of_lt hlam1) (hd_nonneg _ _)
        _ = d (T^[N] x₀) xstar := one_mul _
        _ < ε / (2 * s) := hN1
    have hsum : d (T xstar) (T^[N + 1] x₀) + d (T^[N + 1] x₀) xstar < ε / s := by
      have hhalf : ε / (2 * s) + ε / (2 * s) = ε / s := by
        rw [← add_div, ← two_mul, mul_div_mul_left ε s (ne_of_gt zero_lt_two)]
      linarith
    calc d (T xstar) xstar
        ≤ s * (d (T xstar) (T^[N + 1] x₀) + d (T^[N + 1] x₀) xstar) := htri
      _ < s * (ε / s) := mul_lt_mul_of_pos_left hsum hs_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hs_pos)
  exact ⟨xstar, hfix, fun y hy => bmetric_fix_unique hd_nonneg hd_eq0 hlam1 hT hfix hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_365715.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Full Bakhtin Contraction Principle in Complete b-Metric Spaces (0 ≤ λ < 1)
    intro X d s hs hd_nonneg hd_eq0 hd_symm hd_tri hcomp T lam hlam0 hlam1 hT x₀
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    rcases exists_pow_lt_of_lt_one (inv_pos.mpr hs_pos) hlam1 with ⟨k0, hk0⟩
    let k : ℕ := k0 + 1
    have hlamk0 : 0 ≤ lam ^ k := pow_nonneg hlam0 k
    have hslamk : s * lam ^ k < 1 := by
      have hpow_le : lam ^ k ≤ lam ^ k0 :=
        pow_le_pow_of_le_one hlam0 (le_of_lt hlam1) (Nat.le_succ k0)
      have hlt : lam ^ k < s⁻¹ := lt_of_le_of_lt hpow_le hk0
      calc s * lam ^ k < s * s⁻¹ := mul_lt_mul_of_pos_left hlt hs_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hs_pos)
    have hTk : ∀ x y, d (T^[k] x) (T^[k] y) ≤ lam ^ k * d x y := iter_contraction hlam0 hT k
    rcases bakhtin_small hs hd_nonneg hd_eq0 hd_symm hd_tri hcomp hlamk0 hslamk hTk x₀ with
      ⟨xstar, hfixk, huniqk⟩
    have hfix : T xstar = xstar := by
      apply huniqk (T xstar)
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfixk]
    have huniq : ∀ y : X, T y = y → y = xstar :=
      fun y hy => bmetric_fix_unique hd_nonneg hd_eq0 hlam1 hT hfix hy
    refine ⟨xstar, hfix, huniq, fun ε hε => ?_⟩
    set D : ℝ := d x₀ xstar + 1
    have hD_pos : 0 < D := by linarith [hd_nonneg x₀ xstar]
    rcases exists_pow_lt_of_lt_one (div_pos hε hD_pos) hlam1 with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hpow_le : lam ^ n ≤ lam ^ N := pow_le_pow_of_le_one hlam0 (le_of_lt hlam1) hn
    have hmul_lt : lam ^ N * D < ε := by
      calc lam ^ N * D < (ε / D) * D := mul_lt_mul_of_pos_right hN hD_pos
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hD_pos)
    calc d (T^[n] x₀) xstar
        = d (T^[n] x₀) (T^[n] xstar) := by rw [iter_fix hfix n]
      _ ≤ lam ^ n * d x₀ xstar := iter_contraction hlam0 hT n x₀ xstar
      _ ≤ lam ^ N * d x₀ xstar := mul_le_mul_of_nonneg_right hpow_le (hd_nonneg _ _)
      _ ≤ lam ^ N * D := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hlam0 N)
      _ < ε := hmul_lt
  · -- Part 2: Quantitative a priori Picard bounds in Bakhtin's regime s * λ < 1
    intro X d s hs hd_nonneg hd_self hd_tri T lam hlam0 hslam hT
    refine ⟨fun x₀ m n hmn =>
      bmetric_picard_cauchy_bound hs hd_nonneg hd_self hd_tri hlam0 hslam hT x₀ hmn, ?_⟩
    intro x₀ xstar hfix m
    calc d (T^[m] x₀) xstar
        = d (T^[m] x₀) (T^[m] xstar) := by rw [iter_fix hfix m]
      _ ≤ lam ^ m * d x₀ xstar := iter_contraction hlam0 hT m x₀ xstar
  · -- Part 3: Canonical non-metric b-metric space (ℝ, (x - y)²) with sharp constant s = 2
    intro d₂
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      exact sq_nonneg (x - y)
    · intro x y
      dsimp only [d₂]
      rw [sq_eq_zero_iff, sub_eq_zero]
    · intro x y
      dsimp only [d₂]
      rw [← neg_sub y x, neg_sq]
    · intro x y z
      dsimp only [d₂]
      have hsq : 0 ≤ ((x - y) - (y - z)) ^ 2 := sq_nonneg _
      have hident : 2 * ((x - y) ^ 2 + (y - z) ^ 2) - (x - z) ^ 2 =
          ((x - y) - (y - z)) ^ 2 := by
        have hxz : x - z = (x - y) + (y - z) := by rw [sub_add_sub_cancel]
        rw [hxz, add_sq, sub_sq]
        linarith
      linarith
    · intro s hs
      dsimp only [d₂]
      norm_num
      linarith
  · -- Part 4: Uniqueness of limits in b-metric spaces & sharpness of λ < 1
    refine ⟨?_, ?_, ?_⟩
    · intro X d s hs hd_nonneg hd_eq0 hd_symm hd_tri u x y hux huy
      apply (hd_eq0 x y).mp
      apply bmetric_zero_of_forall_lt (hd_nonneg x y)
      intro ε hε
      have h2s : 0 < 2 * s := mul_pos zero_lt_two hs
      rcases hux (ε / (2 * s)) (div_pos hε h2s) with ⟨Nx, hNx⟩
      rcases huy (ε / (2 * s)) (div_pos hε h2s) with ⟨Ny, hNy⟩
      let n : ℕ := max Nx Ny
      have hx : d x (u n) < ε / (2 * s) := by
        rw [hd_symm]
        exact hNx n (le_max_left Nx Ny)
      have hy : d (u n) y < ε / (2 * s) := hNy n (le_max_right Nx Ny)
      have hsum : d x (u n) + d (u n) y < ε / s := by
        have hhalf : ε / (2 * s) + ε / (2 * s) = ε / s := by
          rw [← add_div, ← two_mul, mul_div_mul_left ε s (ne_of_gt zero_lt_two)]
        linarith
      calc d x y ≤ s * (d x (u n) + d (u n) y) := hd_tri x (u n) y
        _ < s * (ε / s) := mul_lt_mul_of_pos_left hsum hs
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hs)
    · intro x y
      rw [add_sub_add_right_eq_sub]
    · intro x h
      linarith
