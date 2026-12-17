import OMAStatements.S_mo_424905

open OMA.S_mo_424905

private lemma val_sum_lt {Ω Γ₀ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) {ι : Type*} (s : Finset ι) (g : ι → Ω) (b : Γ₀)
    (hb : 0 < b) (h : ∀ i ∈ s, v (g i) < b) :
    v (∑ i ∈ s, g i) < b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, map_zero] using hb
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have ha_lt : v (g a) < b := h a (Finset.mem_insert_self a t)
    have ht_lt : v (∑ i ∈ t, g i) < b :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt ha_lt ht_lt)

private lemma pow_lt_one_of_lt_one {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : a < 1) : ∀ {n : ℕ}, 1 ≤ n → a ^ n < 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa only [zero_add, pow_one] using ha
    | succ m =>
      have hk : a ^ (m + 1) < 1 := ih (Nat.succ_le_succ (Nat.zero_le m))
      rw [pow_succ]
      calc a ^ (m + 1) * a ≤ 1 * a := mul_le_mul_of_nonneg_right (le_of_lt hk) zero_le
        _ = a := one_mul a
        _ < 1 := ha

private lemma pow_le_one_of_le_one {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : a ≤ 1) : ∀ n : ℕ, a ^ n ≤ 1 := by
  intro n
  induction n with
  | zero => simp only [pow_zero, le_refl]
  | succ k ih =>
    rw [pow_succ]
    calc a ^ k * a ≤ 1 * a := mul_le_mul_of_nonneg_right ih zero_le
      _ = a := one_mul a
      _ ≤ 1 := ha

private lemma one_le_pow_of_one_le {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n := by
  intro n
  induction n with
  | zero => simp only [pow_zero, le_refl]
  | succ k ih =>
    rw [pow_succ]
    calc (1 : Γ₀) = 1 * 1 := (one_mul 1).symm
      _ ≤ a ^ k * a := mul_le_mul' ih ha

private lemma pow_le_pow_of_one_le {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : 1 ≤ a) {j q : ℕ} (hjq : j ≤ q) : a ^ j ≤ a ^ q := by
  have hsub : q = j + (q - j) := (Nat.add_sub_of_le hjq).symm
  rw [hsub, pow_add]
  have h1 : 1 ≤ a ^ (q - j) := one_le_pow_of_one_le ha (q - j)
  calc a ^ j = a ^ j * 1 := (mul_one _).symm
    _ ≤ a ^ j * a ^ (q - j) := mul_le_mul_of_nonneg_left h1 zero_le

private lemma lubinTate_eval_lt_one {Ω Γ₀ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Polynomial Ω)
    (hπ1 : v π < 1) (hf : IsLubinTatePoly v π q f) (lam : Ω) (hlam : v lam < 1) :
    v (f.eval lam) < 1 := by
  rcases hf with ⟨hq, hmonic, hdeg, hc0, hc1, hcj⟩
  rw [Polynomial.eval_eq_sum_range, hdeg]
  apply val_sum_lt v (Finset.range (q + 1)) (fun j => f.coeff j * lam ^ j) 1 zero_lt_one
  intro j hj
  have hjle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [hc0, zero_mul, map_zero, zero_lt_one]
  · by_cases hj1 : j = 1
    · subst hj1
      rw [hc1, pow_one, map_mul]
      calc v π * v lam ≤ v π * 1 := mul_le_mul_of_nonneg_left (le_of_lt hlam) zero_le
        _ = v π := mul_one _
        _ < 1 := hπ1
    · by_cases hjq : j = q
      · have hlead : f.coeff j = 1 := by
          rw [hjq, ← hdeg]
          exact hmonic.leadingCoeff
        rw [hlead, one_mul, map_pow]
        exact pow_lt_one_of_lt_one hlam (by omega)
      · have hj2 : 2 ≤ j := by omega
        have hjlt : j < q := by omega
        rcases hcj j hj2 hjlt with ⟨a, ha, hfa⟩
        rw [hfa, map_mul, map_mul, map_pow]
        have hlamj : v lam ^ j ≤ 1 := pow_le_one_of_le_one (le_of_lt hlam) j
        calc v π * v a * v lam ^ j
            ≤ v π * 1 * 1 := by
              apply mul_le_mul'
              · exact mul_le_mul_of_nonneg_left ha zero_le
              · exact hlamj
          _ = v π := by rw [mul_one, mul_one]
          _ < 1 := hπ1

private lemma lubinTate_eval_ge_one {Ω Γ₀ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Polynomial Ω)
    (hπ1 : v π < 1) (hf : IsLubinTatePoly v π q f) (lam : Ω) (hlam : 1 ≤ v lam) :
    1 ≤ v (f.eval lam) := by
  rcases hf with ⟨hq, hmonic, hdeg, hc0, hc1, hcj⟩
  have hlead : f.coeff q = 1 := by
    rw [← hdeg]
    exact hmonic.leadingCoeff
  have hsplit :
      f.eval lam = (∑ j ∈ Finset.range q, f.coeff j * lam ^ j) + lam ^ q := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead, one_mul]
  let S : Ω := ∑ j ∈ Finset.range q, f.coeff j * lam ^ j
  have hlamq_ge : 1 ≤ v (lam ^ q) := by
    rw [map_pow]
    exact one_le_pow_of_one_le hlam q
  have hlamq_pos : 0 < v (lam ^ q) := lt_of_lt_of_le zero_lt_one hlamq_ge
  have hS_lt : v S < v (lam ^ q) := by
    apply val_sum_lt v (Finset.range q) (fun j => f.coeff j * lam ^ j) (v (lam ^ q)) hlamq_pos
    intro j hj
    have hjlt : j < q := Finset.mem_range.mp hj
    have hlam_pow_le : v lam ^ j ≤ v lam ^ q := pow_le_pow_of_one_le hlam (le_of_lt hjlt)
    have hmul_lt : v π * v lam ^ q < v lam ^ q := by
      have h := mul_lt_mul_of_pos_right hπ1 (lt_of_lt_of_le zero_lt_one (one_le_pow_of_one_le hlam q))
      simpa only [one_mul] using h
    by_cases hj0 : j = 0
    · subst hj0
      simpa only [hc0, zero_mul, map_zero] using hlamq_pos
    · by_cases hj1 : j = 1
      · subst hj1
        rw [hc1, pow_one, map_mul, map_pow]
        have h1le : v lam ≤ v lam ^ q := by simpa only [pow_one] using hlam_pow_le
        calc v π * v lam ≤ v π * v lam ^ q :=
              mul_le_mul_of_nonneg_left h1le zero_le
          _ < v lam ^ q := hmul_lt
      · have hj2 : 2 ≤ j := by omega
        rcases hcj j hj2 hjlt with ⟨a, ha, hfa⟩
        rw [hfa, map_mul, map_mul, map_pow, map_pow]
        calc v π * v a * v lam ^ j
            ≤ v π * 1 * v lam ^ q := by
              apply mul_le_mul'
              · exact mul_le_mul_of_nonneg_left ha zero_le
              · exact hlam_pow_le
          _ = v π * v lam ^ q := by rw [mul_one]
          _ < v lam ^ q := hmul_lt
  have hle : v (lam ^ q) ≤ v (f.eval lam) := by
    have hsub : lam ^ q = f.eval lam + (-S) := by
      rw [hsplit]
      ring
    have htri : v (lam ^ q) ≤ max (v (f.eval lam)) (v S) := by
      calc v (lam ^ q) = v (f.eval lam + (-S)) := congrArg v hsub
        _ ≤ max (v (f.eval lam)) (v (-S)) := v.map_add _ _
        _ = max (v (f.eval lam)) (v S) := by rw [Valuation.map_neg]
    rcases le_max_iff.mp htri with h1 | h2
    · exact h1
    · exact absurd (lt_of_le_of_lt h2 hS_lt) (lt_irrefl _)
  exact le_trans hlamq_ge hle

private lemma coeff_one_comp_of_coeff_zero {Ω : Type} [Field Ω]
    (f g : Polynomial Ω) (hg0 : g.coeff 0 = 0) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have hcoeff1 : ∀ p : Polynomial Ω, p.coeff 1 = (Polynomial.derivative p).eval 0 := by
    intro p
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one]
  have hg_ev0 : g.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hg0]
  rw [hcoeff1 (f.comp g), Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
      hg_ev0, ← hcoeff1 g, ← hcoeff1 f, mul_comm]

private lemma polyIter_props {Ω Γ₀ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Polynomial Ω)
    (hπ1 : v π < 1) (hf : IsLubinTatePoly v π q f) :
    ∀ m : ℕ,
      (polyIter f m).Monic ∧
      (polyIter f m).natDegree = q ^ m ∧
      (polyIter f m).coeff 0 = 0 ∧
      (polyIter f m).coeff 1 = π ^ m ∧
      (∀ lam : Ω, v lam < 1 →
        v ((polyIter f m).eval lam) < 1 ∧
        (polyIter f m).eval lam = (fun x => f.eval x)^[m] lam) ∧
      (∀ lam : Ω, 1 ≤ v lam → 1 ≤ v ((polyIter f m).eval lam)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨Polynomial.monic_X, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [polyIter, Polynomial.natDegree_X, pow_zero]
    · simp only [polyIter, Polynomial.coeff_X_zero]
    · simp only [polyIter, Polynomial.coeff_X_one, pow_zero]
    · intro lam hlam
      exact ⟨by simpa only [polyIter, Polynomial.eval_X] using hlam,
        by simp only [polyIter, Polynomial.eval_X, Function.iterate_zero, id_eq]⟩
    · intro lam hlam
      simpa only [polyIter, Polynomial.eval_X] using hlam
  | succ k ih =>
    rcases ih with ⟨hmon_k, hdeg_k, hc0_k, hc1_k, hlt_k, hge_k⟩
    have hf_mon : f.Monic := hf.2.1
    have hf_deg : f.natDegree = q := hf.2.2.1
    have hf_c0 : f.coeff 0 = 0 := hf.2.2.2.1
    have hf_c1 : f.coeff 1 = π := hf.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hf_mon.comp hmon_k (by rw [hdeg_k]; exact pow_ne_zero k (by have := hf.1; omega))
    · simp only [polyIter, Polynomial.natDegree_comp, hf_deg, hdeg_k, pow_succ']
    · change (f.comp (polyIter f k)).coeff 0 = 0
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          ← Polynomial.coeff_zero_eq_eval_zero, hc0_k,
          ← Polynomial.coeff_zero_eq_eval_zero, hf_c0]
    · simp only [polyIter]
      rw [coeff_one_comp_of_coeff_zero f (polyIter f k) hc0_k, hf_c1, hc1_k, pow_succ']
    · intro lam hlam
      rcases hlt_k lam hlam with ⟨hv_k, hev_k⟩
      simp only [polyIter, Polynomial.eval_comp, Function.iterate_succ_apply']
      exact ⟨lubinTate_eval_lt_one v π q f hπ1 hf _ hv_k, congrArg f.eval hev_k⟩
    · intro lam hlam
      simp only [polyIter, Polynomial.eval_comp]
      exact lubinTate_eval_ge_one v π q f hπ1 hf _ (hge_k lam hlam)

theorem OMA.solution : type_of% @OMA.S_mo_424905.main := by
  intro Ω Γ₀ _ _ _ v π q f hπ0 hπ1 hf
  have hpi_ne : π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ0
    exact lt_irrefl 0 hπ0
  have hdiv : ∀ x : Ω, 0 < v x → v x < 1 → ∀ n : ℕ, 2 ≤ n →
      ∃ y : Ω, y ^ n = x ∧ v x < v y ∧ v y < 1 := by
    intro x hx0 hx1 n hn
    let p : Polynomial Ω := Polynomial.X ^ n - Polynomial.C x
    have hp_deg : p.degree ≠ 0 := by
      have hnat : p.natDegree = n := by
        simpa only [p] using Polynomial.natDegree_X_pow_sub_C (n := n) (r := x)
      intro h0
      have : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    rcases IsAlgClosed.exists_root p hp_deg with ⟨y, hy⟩
    have hyn : y ^ n = x := by
      have hy' : y ^ n - x = 0 := by
        simpa only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C] using hy
      exact sub_eq_zero.mp hy'
    have hvyn : v y ^ n = v x := by
      rw [← map_pow, hyn]
    have hvy1 : v y < 1 := by
      by_contra hge
      have h1le : 1 ≤ v y := not_lt.mp hge
      have h1pow : 1 ≤ v y ^ n := one_le_pow_of_one_le h1le n
      rw [hvyn] at h1pow
      exact not_lt_of_ge h1pow hx1
    have hvy0 : 0 < v y := by
      by_contra hle
      have h0 : v y = 0 := le_antisymm (not_lt.mp hle) zero_le
      have h0pow : v y ^ n = 0 := by rw [h0, zero_pow (by omega)]
      rw [hvyn] at h0pow
      exact ne_of_gt hx0 h0pow
    have hlt_sub : v y ^ (n - 1) < 1 := pow_lt_one_of_lt_one hvy1 (by omega)
    have hvx_lt_vy : v x < v y := by
      rw [← hvyn]
      have hsplit : n = 1 + (n - 1) := by omega
      rw [hsplit, pow_add, pow_one]
      have h := mul_lt_mul_of_pos_left hlt_sub hvy0
      simpa only [mul_one] using h
    exact ⟨y, hyn, hvx_lt_vy, hvy1⟩
  have hiter := polyIter_props v π q f hπ1 hf
  refine ⟨⟨?_, hdiv, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hnu
      rcases lt_or_eq_of_le x.2 with hlt | heq
      · exact hlt
      · exfalso
        apply hnu
        have hxne : x.1 ≠ 0 := by
          intro h0
          rw [h0, map_zero] at heq
          exact zero_ne_one heq
        have hinv_mem : v (x.1⁻¹) ≤ 1 := by
          rw [map_inv₀, heq, inv_one]
        let y : v.integer := ⟨x.1⁻¹, hinv_mem⟩
        refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
        ext
        exact mul_inv_cancel₀ hxne
    · intro hlt hu
      rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
      have h1 : (1 : Γ₀) = v x.1 * v y.1 := by
        have hmul : x.1 * y.1 = 1 := congrArg Subtype.val hy
        calc (1 : Γ₀) = v 1 := (map_one v).symm
          _ = v (x.1 * y.1) := congrArg v hmul.symm
          _ = v x.1 * v y.1 := map_mul v x.1 y.1
      have hle : v x.1 * v y.1 ≤ v x.1 := by
        calc v x.1 * v y.1 ≤ v x.1 * 1 := mul_le_mul_of_nonneg_left y.2 zero_le
          _ = v x.1 := mul_one _
      rw [← h1] at hle
      exact not_lt_of_ge hle hlt
  · rintro ⟨ϖ, hϖ1, hgen⟩
    by_cases hϖ0 : ϖ.1 = 0
    · rcases hgen ⟨π, le_of_lt hπ1⟩ hπ1 with ⟨u, hu⟩
      have hpi0 : π = 0 := by
        have := congrArg Subtype.val hu
        simpa only [Subring.coe_mul, hϖ0, zero_mul] using this
      exact hpi_ne hpi0
    · have hϖ_pos : 0 < v ϖ.1 :=
        lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff v).mpr hϖ0))
      rcases hdiv ϖ.1 hϖ_pos hϖ1 2 (le_refl 2) with ⟨y, _, hlt_vy, hvy1⟩
      rcases hgen ⟨y, le_of_lt hvy1⟩ hvy1 with ⟨u, hu⟩
      have hy_eq : y = ϖ.1 * u.1 := congrArg Subtype.val hu
      have hvy_le : v y ≤ v ϖ.1 := by
        rw [hy_eq, map_mul]
        calc v ϖ.1 * v u.1 ≤ v ϖ.1 * 1 := mul_le_mul_of_nonneg_left u.2 zero_le
          _ = v ϖ.1 := mul_one _
      exact not_lt_of_ge hvy_le hlt_vy
  · intro K _ i a x n hxn
    rw [← map_pow, hxn, Valuation.comap_apply]
  · intro m _
    rcases hiter m with ⟨hmon, hdeg, hc0, hc1, hlt, _⟩
    exact ⟨hmon, hdeg, hc0, hc1, hlt⟩
  · intro endo hπ_endo hmul_endo m hm lam _
    have heval : ∀ k : ℕ, 1 ≤ k → ∀ x : Ω,
        (polyIter f k).eval x = endo (⟨π, le_of_lt hπ1⟩ ^ k) x := by
      intro k hk
      induction k with
      | zero => omega
      | succ r ih =>
        intro x
        cases r with
        | zero =>
          change (f.comp Polynomial.X).eval x = endo (⟨π, le_of_lt hπ1⟩ ^ (0 + 1)) x
          rw [Polynomial.comp_X, zero_add, pow_one, hπ_endo]
        | succ s =>
          have hs : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
          change (f.comp (polyIter f (s + 1))).eval x = endo (⟨π, le_of_lt hπ1⟩ ^ (s + 1 + 1)) x
          rw [Polynomial.eval_comp, pow_succ', hmul_endo, hπ_endo, ih hs x]
    refine ⟨heval m hm lam, ?_⟩
    intro hC
    have hdeg_m : (polyIter f m).natDegree = q ^ m := (hiter m).2.1
    have hdeg_C : (Polynomial.C (endo (⟨π, le_of_lt hπ1⟩ ^ m) lam)).natDegree = 0 :=
      Polynomial.natDegree_C _
    have hqpow : 2 ≤ q ^ m := by
      calc 2 ≤ q := hf.1
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ m := Nat.pow_le_pow_right (by have := hf.1; omega) hm
    rw [hC] at hdeg_m
    rw [hdeg_C] at hdeg_m
    omega
  · intro m _ lam hroot
    by_contra hge
    have h1 : 1 ≤ v ((polyIter f m).eval lam) := (hiter m).2.2.2.2.2 lam (not_lt.mp hge)
    rw [hroot, map_zero] at h1
    exact not_lt_of_ge h1 zero_lt_one
  · let g : Polynomial Ω := f.divX
    have hXg : Polynomial.X * g = f := by
      have h := Polynomial.X_mul_divX_add f
      rw [hf.2.2.2.1, map_zero, add_zero] at h
      exact h
    have hg_natdeg : g.natDegree = q - 1 := by
      have hdeg_f : f.natDegree = q := hf.2.2.1
      have hq : 2 ≤ q := hf.1
      have hg_ne : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hXg
        rw [← hXg, Polynomial.natDegree_zero] at hdeg_f
        omega
      have hmul_deg : (Polynomial.X * g).natDegree = Polynomial.X.natDegree + g.natDegree :=
        Polynomial.natDegree_mul Polynomial.X_ne_zero hg_ne
      rw [hXg, hdeg_f, Polynomial.natDegree_X] at hmul_deg
      omega
    have hg_deg : g.degree ≠ 0 := by
      intro h0
      have : g.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      have hq : 2 ≤ q := hf.1
      omega
    rcases IsAlgClosed.exists_root g hg_deg with ⟨lam, hlam_root⟩
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hg0 : g.eval 0 = π := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]
        change f.divX.coeff 0 = π
        rw [Polynomial.coeff_divX, hf.2.2.2.2.1]
      rw [Polynomial.IsRoot.def, h0, hg0] at hlam_root
      exact hpi_ne hlam_root
    have hf_root : f.eval lam = 0 := by
      rw [← hXg, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.IsRoot.def.mp hlam_root,
          mul_zero]
    have hlam_lt : v lam < 1 := by
      by_contra hge
      have h1 : 1 ≤ v (f.eval lam) := lubinTate_eval_ge_one v π q f hπ1 hf lam (not_lt.mp hge)
      rw [hf_root, map_zero] at h1
      exact not_lt_of_ge h1 zero_lt_one
    have hiter_zero : ∀ m : ℕ, 1 ≤ m → (fun x => f.eval x)^[m] lam = 0 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa only [zero_add, Function.iterate_one] using hf_root
        | succ r =>
          rw [Function.iterate_succ_apply', ih (Nat.succ_le_succ (Nat.zero_le r)),
              ← Polynomial.coeff_zero_eq_eval_zero, hf.2.2.2.1]
    refine ⟨lam, hlam_ne, hlam_lt, ?_⟩
    intro m hm
    rw [((hiter m).2.2.2.2.1 lam hlam_lt).2]
    exact hiter_zero m hm
