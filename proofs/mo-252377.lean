import OMAStatements.S_mo_252377
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_252377

/-! ### Part 1: Elementary divisibility & local-global dual lattice theorem -/

private lemma odd_ne_zero {m : ℤ} (hm : Odd m) : m ≠ 0 := by
  rcases hm with ⟨r, rfl⟩
  intro h
  have h1 : (2 * r + 1) % 2 = 0 % 2 := congrArg (· % 2) h
  norm_num [Int.add_emod, Int.mul_emod_right] at h1

private lemma two_dvd_left_of_odd {z m : ℤ} (hm : Odd m) (h : (2 : ℤ) ∣ z * m) : (2 : ℤ) ∣ z := by
  rcases Int.even_or_odd z with ⟨r, rfl⟩ | hz
  · exact ⟨r, by ring⟩
  · exfalso
    have hodd : Odd (z * m) := hz.mul hm
    rcases h with ⟨k, hk⟩
    rcases hodd with ⟨r, hr⟩
    have h1 : (2 * k) % 2 = (2 * r + 1) % 2 := congrArg (· % 2) (hk.symm.trans hr)
    norm_num [Int.add_emod, Int.mul_emod_right] at h1

private lemma two_pow_dvd_left_of_odd {k : ℕ} {z m : ℤ} (hm : Odd m)
    (h : (2 : ℤ) ^ k ∣ z * m) : (2 : ℤ) ^ k ∣ z := by
  induction k generalizing z with
  | zero => simp
  | succ n ih =>
    have h2 : (2 : ℤ) ∣ z * m := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 _) h
    rcases two_dvd_left_of_odd hm h2 with ⟨z', rfl⟩
    have h' : (2 : ℤ) ^ n ∣ z' * m := by
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : (2 : ℤ) * (z' * m) = 2 * ((2 : ℤ) ^ n * t) := by
        calc (2 : ℤ) * (z' * m) = 2 * z' * m := by ring
          _ = (2 : ℤ) ^ (n + 1) * t := ht
          _ = 2 * ((2 : ℤ) ^ n * t) := by rw [pow_succ']; ring
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hmul
    rcases ih h' with ⟨q, hq⟩
    exact ⟨q, by rw [pow_succ', hq]; ring⟩

private lemma rat_int_of_inv2_and_loc2 {q : ℚ}
    (h1 : ∃ (z : ℤ) (k : ℕ), q = (z : ℚ) / (2 : ℚ) ^ k)
    (h2 : ∃ (z : ℤ) (m : ℤ), Odd m ∧ q = (z : ℚ) / (m : ℚ)) :
    ∃ z : ℤ, q = (z : ℚ) := by
  rcases h1 with ⟨z₁, k, hq1⟩
  rcases h2 with ⟨z₂, m, hm, hq2⟩
  have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (odd_ne_zero hm)
  have h2k0 : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have heq : (z₁ : ℚ) / (2 : ℚ) ^ k = (z₂ : ℚ) / (m : ℚ) := hq1.symm.trans hq2
  have hmul : (z₁ : ℚ) * (m : ℚ) = (z₂ : ℚ) * (2 : ℚ) ^ k :=
    (div_eq_div_iff h2k0 hm0).mp heq
  have hcross_q : ((z₁ * m : ℤ) : ℚ) = ((z₂ * (2 : ℤ) ^ k : ℤ) : ℚ) := by
    push_cast
    exact hmul
  have hcross : z₁ * m = z₂ * (2 : ℤ) ^ k := Int.cast_injective hcross_q
  have hdvd : (2 : ℤ) ^ k ∣ z₁ * m := ⟨z₂, by linarith⟩
  rcases two_pow_dvd_left_of_odd hm hdvd with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [hq1, hz]
  push_cast
  rw [mul_div_cancel_left₀ (z : ℚ) h2k0]

private lemma dualLattice_eq_inter {d : ℕ} (C : Set (Fin d → ℚ)) :
    dualLattice C = dualLatticeInv2 C ∩ dualLatticeLoc2 C := by
  ext f
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro c hc
      rcases hf c hc with ⟨z, hz⟩
      exact ⟨z, 0, by simp [hz]⟩
    · intro c hc
      rcases hf c hc with ⟨z, hz⟩
      exact ⟨z, 1, odd_one, by simp [hz]⟩
  · rintro ⟨hf1, hf2⟩ c hc
    exact rat_int_of_inv2_and_loc2 (hf1 c hc) (hf2 c hc)

private lemma dualLattice_antitone {d : ℕ} {C₁ C₂ : Set (Fin d → ℚ)} (h : C₁ ⊆ C₂) :
    dualLattice C₂ ⊆ dualLattice C₁ :=
  fun _ hf c hc => hf c (h hc)

/-! ### Part 2: Dimension 4 smooth and PL lattices -/

private lemma smoothLattice4_eq_plLattice4 : smoothLattice4 = plLattice4 := by
  ext v
  simp only [smoothLattice4, plLattice4, Set.mem_ofPred_eq, hirzebruchL1]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by linarith⟩

private lemma dualLattice_plLattice4 :
    dualLattice plLattice4 = {f | ∃ z : ℤ, f 0 = (z : ℚ) / 3} := by
  rw [← smoothLattice4_eq_plLattice4]
  ext f
  simp only [dualLattice, smoothLattice4, Set.mem_ofPred_eq, Fin.sum_univ_one]
  constructor
  · intro hf
    have hmem : ∃ n : ℤ, (fun _ : Fin 1 => (3 : ℚ)) 0 = (3 * n : ℚ) := ⟨1, by norm_num⟩
    rcases hf (fun _ => 3) hmem with ⟨z, hz⟩
    exact ⟨z, by linarith⟩
  · rintro ⟨z, hz⟩ c ⟨n, hn⟩
    refine ⟨z * n, ?_⟩
    rw [hz, hn]
    push_cast
    ring

/-! ### Part 3: Dimension 8 smooth and PL/topological Pontryagin-number lattices -/

private lemma fin2_ext {u v : Fin 2 → ℚ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

private lemma mem_span_triple {a b c v : Fin 2 → ℚ} :
    v ∈ (Submodule.span ℤ ({a, b, c} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) ↔
      ∃ x y z : ℤ, x • a + y • b + z • c = v := by
  simp only [SetLike.mem_coe, Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, w₁, ⟨y, w₂, ⟨z, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, y, z, add_assoc _ _ _⟩
  · rintro ⟨x, y, z, rfl⟩
    exact ⟨x, y • b + z • c, ⟨y, z • c, ⟨z, rfl⟩, rfl⟩, add_assoc _ _ _⟩

private lemma mem_smoothLattice8_iff (v : Fin 2 → ℚ) :
    v ∈ smoothLattice8 ↔
      (∃ a : ℤ, v 0 = (a : ℚ)) ∧ (∃ b : ℤ, v 1 = (b : ℚ)) ∧
        (∃ s : ℤ, hirzebruchL2 (v 0) (v 1) = (s : ℚ)) := by
  simp only [smoothLattice8, SetLike.mem_coe, Submodule.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    refine ⟨⟨18 * x + 25 * y, ?_⟩, ⟨9 * x + 10 * y, ?_⟩, ⟨x + y, ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec,
        Matrix.cons_val_zero]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      ring
    · simp only [hirzebruchL2, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      ring
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨s, hs⟩⟩
    refine ⟨10 * s - b, b - 9 * s, fin2_ext ?_ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec,
        Matrix.cons_val_zero]
      rw [ha, hb] at hs
      unfold hirzebruchL2 at hs
      push_cast
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hb]
      push_cast
      ring

private lemma mem_plLattice8_iff (v : Fin 2 → ℚ) :
    v ∈ plLattice8 ↔
      (∃ a : ℤ, v 0 = (a : ℚ)) ∧ (∃ s : ℤ, hirzebruchL2 (v 0) (v 1) = (s : ℚ)) := by
  rw [plLattice8, mem_span_triple]
  constructor
  · rintro ⟨x, y, z, rfl⟩
    refine ⟨⟨18 * x + 25 * y, ?_⟩, ⟨x + y + 8 * z, ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec, milnorPL8Vec,
        Matrix.cons_val_zero]
      push_cast
      ring
    · simp only [hirzebruchL2, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec,
        milnorPL8Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      ring
  · rintro ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
    refine ⟨57 * a - 25 * s, -41 * a + 18 * s, s - 2 * a, fin2_ext ?_ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec, milnorPL8Vec,
        Matrix.cons_val_zero]
      rw [ha]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, cp2SqVec, cp4Vec, milnorPL8Vec,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [ha] at hs
      unfold hirzebruchL2 at hs
      push_cast
      linarith

private lemma dualLattice_smoothLattice8 :
    dualLattice smoothLattice8 =
      (Submodule.span ℤ ({p1SqDual, p2Dual, l2Dual} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) := by
  ext f
  rw [mem_span_triple]
  simp only [dualLattice, Set.mem_ofPred_eq, Fin.sum_univ_two]
  constructor
  · intro hf
    have h113 : (![1, 13] : Fin 2 → ℚ) ∈ smoothLattice8 := by
      rw [mem_smoothLattice8_iff]
      exact ⟨⟨1, by norm_num⟩, ⟨13, by norm_num⟩, ⟨2, by norm_num [hirzebruchL2]⟩⟩
    have h045 : (![0, 45] : Fin 2 → ℚ) ∈ smoothLattice8 := by
      rw [mem_smoothLattice8_iff]
      exact ⟨⟨0, by norm_num⟩, ⟨45, by norm_num⟩, ⟨7, by norm_num [hirzebruchL2]⟩⟩
    rcases hf ![1, 13] h113 with ⟨m, hm⟩
    rcases hf ![0, 45] h045 with ⟨n, hn⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm hn
    refine ⟨m, -2 * n, 13 * n, fin2_ext ?_ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, p1SqDual, p2Dual, l2Dual,
        Matrix.cons_val_zero]
      push_cast
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, p1SqDual, p2Dual, l2Dual,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      linarith
  · rintro ⟨a, b, c, rfl⟩ v hv
    rw [mem_smoothLattice8_iff] at hv
    rcases hv with ⟨⟨va, hva⟩, ⟨vb, hvb⟩, ⟨vs, hvs⟩⟩
    refine ⟨a * va + b * vb + c * vs, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, p1SqDual, p2Dual, l2Dual,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    unfold hirzebruchL2 at hvs
    rw [hva, hvb] at hvs ⊢
    push_cast
    rw [← hvs]
    ring

private lemma dualLattice_plLattice8 :
    dualLattice plLattice8 =
      (Submodule.span ℤ ({p1SqDual, l2Dual} : Set (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) := by
  ext f
  simp only [dualLattice, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_pair,
    Fin.sum_univ_two]
  constructor
  · intro hf
    have h113 : (![1, 13] : Fin 2 → ℚ) ∈ plLattice8 := by
      rw [mem_plLattice8_iff]
      exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num [hirzebruchL2]⟩⟩
    have h0457 : (![0, 45 / 7] : Fin 2 → ℚ) ∈ plLattice8 := by
      rw [mem_plLattice8_iff]
      exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num [hirzebruchL2]⟩⟩
    rcases hf ![1, 13] h113 with ⟨m, hm⟩
    rcases hf ![0, 45 / 7] h0457 with ⟨k, hk⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm hk
    refine ⟨m - 2 * k, k, fin2_ext ?_ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, p1SqDual, l2Dual,
        Matrix.cons_val_zero]
      push_cast
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, p1SqDual, l2Dual,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      linarith
  · rintro ⟨a, c, rfl⟩ v hv
    rw [mem_plLattice8_iff] at hv
    rcases hv with ⟨⟨va, hva⟩, ⟨vs, hvs⟩⟩
    refine ⟨a * va + c * vs, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, p1SqDual, l2Dual,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    unfold hirzebruchL2 at hvs
    rw [hva] at hvs ⊢
    push_cast
    rw [← hvs]
    ring

/-! ### Part 4: Index 7 separation and 2-local vs. odd-prime behavior -/

private lemma seven_dvd_of_seven_dvd_360_mul {u : ℤ} (h : (7 : ℤ) ∣ 360 * u) : (7 : ℤ) ∣ u := by
  rcases h with ⟨t, ht⟩
  refine ⟨5 * t - 257 * u, ?_⟩
  linarith

private lemma seven_dvd_of_seven_dvd_two_mul {u : ℤ} (h : (7 : ℤ) ∣ 2 * u) : (7 : ℤ) ∣ u := by
  rcases h with ⟨t, ht⟩
  refine ⟨4 * t - u, ?_⟩
  linarith

private lemma not_seven_dvd_two_pow (k : ℕ) : ¬ ((7 : ℤ) ∣ (2 : ℤ) ^ k) := by
  induction k with
  | zero =>
    rintro ⟨t, ht⟩
    have h1 : (1 : ℤ) % 7 = (7 * t) % 7 := congrArg (· % 7) ht
    norm_num [Int.mul_emod_right] at h1
  | succ n ih =>
    intro h
    rw [pow_succ'] at h
    exact ih (seven_dvd_of_seven_dvd_two_mul h)

private lemma p2Dual_not_mem_dualLatticeInv2_plLattice8 :
    p2Dual ∉ dualLatticeInv2 plLattice8 := by
  intro h
  have hmilnor : milnorPL8Vec ∈ plLattice8 := by
    rw [mem_plLattice8_iff]
    exact ⟨⟨0, by norm_num [milnorPL8Vec]⟩, ⟨8, by norm_num [milnorPL8Vec, hirzebruchL2]⟩⟩
  rcases h milnorPL8Vec hmilnor with ⟨z, k, hz⟩
  simp only [Fin.sum_univ_two, p2Dual, milnorPL8Vec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add] at hz
  have h2k0 : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have h70 : (7 : ℚ) ≠ 0 := by norm_num
  have hmul : (360 : ℚ) * (2 : ℚ) ^ k = (z : ℚ) * 7 :=
    (div_eq_div_iff h70 h2k0).mp hz
  have hcross_q : ((360 * (2 : ℤ) ^ k : ℤ) : ℚ) = ((7 * z : ℤ) : ℚ) := by
    push_cast
    linarith
  have hcross : 360 * (2 : ℤ) ^ k = 7 * z := Int.cast_injective hcross_q
  have hdvd : (7 : ℤ) ∣ (2 : ℤ) ^ k := seven_dvd_of_seven_dvd_360_mul ⟨z, hcross⟩
  exact not_seven_dvd_two_pow k hdvd

private lemma p2Dual_mem_dualLattice_smoothLattice8 :
    p2Dual ∈ dualLattice smoothLattice8 := by
  rw [dualLattice_smoothLattice8]
  exact Submodule.subset_span (by simp)

private lemma p2Dual_not_mem_dualLattice_plLattice8 :
    p2Dual ∉ dualLattice plLattice8 := by
  intro h
  rw [dualLattice_eq_inter] at h
  exact p2Dual_not_mem_dualLatticeInv2_plLattice8 h.1

private lemma smul_p2Dual_mem_dualLattice_plLattice8_iff (k : ℕ) :
    ((k : ℚ) • p2Dual) ∈ dualLattice plLattice8 ↔ 7 ∣ k := by
  constructor
  · intro hk
    have hmilnor : milnorPL8Vec ∈ plLattice8 := by
      rw [mem_plLattice8_iff]
      exact ⟨⟨0, by norm_num [milnorPL8Vec]⟩, ⟨8, by norm_num [milnorPL8Vec, hirzebruchL2]⟩⟩
    rcases hk milnorPL8Vec hmilnor with ⟨z, hz⟩
    simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, p2Dual, milnorPL8Vec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    have hcross_q : ((360 * (k : ℤ) : ℤ) : ℚ) = ((7 * z : ℤ) : ℚ) := by
      push_cast
      linarith
    have hcross : 360 * (k : ℤ) = 7 * z := Int.cast_injective hcross_q
    have hdvd : (7 : ℤ) ∣ (k : ℤ) := seven_dvd_of_seven_dvd_360_mul ⟨z, hcross⟩
    exact Int.ofNat_dvd.mp hdvd
  · rintro ⟨q, rfl⟩
    rw [dualLattice_plLattice8]
    simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    refine ⟨(q : ℤ), 45 * (q : ℤ), fin2_ext ?_ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, p1SqDual, p2Dual,
        l2Dual, Matrix.cons_val_zero]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, p1SqDual, p2Dual,
        l2Dual, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      ring

private lemma dualLattice_smooth_index_seven (f : Fin 2 → ℚ)
    (hf : f ∈ dualLattice smoothLattice8) :
    ∃! r : Fin 7, (f - (r.1 : ℚ) • p2Dual) ∈ dualLattice plLattice8 := by
  rw [dualLattice_smoothLattice8, mem_span_triple] at hf
  rcases hf with ⟨a, b, c, rfl⟩
  let q : ℤ := b / 7
  let rInt : ℤ := b % 7
  have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg b (by norm_num)
  have hr_lt : rInt < 7 := Int.emod_lt_of_pos b (by norm_num)
  let rNat : ℕ := rInt.toNat
  have hr_cast : (rNat : ℤ) = rInt := Int.toNat_of_nonneg hr_nonneg
  have hr_lt_nat : rNat < 7 := by
    have : (rNat : ℤ) < (7 : ℕ) := by rw [hr_cast]; exact hr_lt
    exact Int.ofNat_lt.mp this
  have hbase : (a • p1SqDual + b • p2Dual + c • l2Dual - (rNat : ℚ) • p2Dual) ∈
      dualLattice plLattice8 := by
    rw [dualLattice_plLattice8]
    simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    have hdiv : 7 * q + rInt = b := by linarith [Int.emod_add_mul_ediv b 7]
    refine ⟨a + q, c + 45 * q, fin2_ext ?_ ?_⟩
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
        p1SqDual, p2Dual, l2Dual, Matrix.cons_val_zero]
      push_cast
      ring
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul,
        p1SqDual, p2Dual, l2Dual, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hdiv_q : (7 : ℚ) * (q : ℚ) + (rNat : ℚ) = (b : ℚ) := by
        have : ((7 * q + (rNat : ℤ) : ℤ) : ℚ) = (b : ℚ) := by
          rw [hr_cast, hdiv]
        push_cast at this
        exact this
      push_cast
      linarith
  refine ⟨⟨rNat, hr_lt_nat⟩, hbase, ?_⟩
  intro r' hr'
  have hmilnor : milnorPL8Vec ∈ plLattice8 := by
    rw [mem_plLattice8_iff]
    exact ⟨⟨0, by norm_num [milnorPL8Vec]⟩, ⟨8, by norm_num [milnorPL8Vec, hirzebruchL2]⟩⟩
  rcases hr' milnorPL8Vec hmilnor with ⟨z1, hz1⟩
  rcases hbase milnorPL8Vec hmilnor with ⟨z2, hz2⟩
  simp only [Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
    smul_eq_mul, p1SqDual, p2Dual, l2Dual, milnorPL8Vec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz1 hz2
  have hdiff_q : ((360 * ((r'.1 : ℤ) - (rNat : ℤ)) : ℤ) : ℚ) = ((7 * (z2 - z1) : ℤ) : ℚ) := by
    push_cast
    linarith
  have hdiff : 360 * ((r'.1 : ℤ) - (rNat : ℤ)) = 7 * (z2 - z1) := Int.cast_injective hdiff_q
  have hdvd : (7 : ℤ) ∣ ((r'.1 : ℤ) - (rNat : ℤ)) :=
    seven_dvd_of_seven_dvd_360_mul ⟨z2 - z1, hdiff⟩
  rcases hdvd with ⟨t, ht⟩
  have hr'_lt : (r'.1 : ℤ) < 7 := Int.ofNat_lt.mpr r'.2
  have hrNat_lt : (rNat : ℤ) < 7 := Int.ofNat_lt.mpr hr_lt_nat
  have ht0 : t = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith
    · linarith
  have heq_z : (r'.1 : ℤ) = (rNat : ℤ) := by linarith
  exact Fin.ext (Int.ofNat.inj heq_z)

private lemma dualLatticeLoc2_pl_eq_smooth8 :
    dualLatticeLoc2 plLattice8 = dualLatticeLoc2 smoothLattice8 := by
  ext f
  constructor
  · intro hf c hc
    have hsub : smoothLattice8 ⊆ plLattice8 := by
      intro v hv
      rw [mem_smoothLattice8_iff] at hv
      rw [mem_plLattice8_iff]
      exact ⟨hv.1, hv.2.2⟩
    exact hf c (hsub hc)
  · intro hf c hc
    have h7c : ((7 : ℚ) • c) ∈ smoothLattice8 := by
      rw [mem_plLattice8_iff] at hc
      rcases hc with ⟨⟨a, ha⟩, ⟨s, hs⟩⟩
      rw [mem_smoothLattice8_iff]
      unfold hirzebruchL2 at hs ⊢
      refine ⟨⟨7 * a, ?_⟩, ⟨45 * s + a, ?_⟩, ⟨7 * s, ?_⟩⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ha]
        push_cast
        ring
      · simp only [Pi.smul_apply, smul_eq_mul]
        push_cast
        linarith
      · simp only [Pi.smul_apply, smul_eq_mul]
        push_cast
        linarith
    rcases hf ((7 : ℚ) • c) h7c with ⟨z, m, hm, hzm⟩
    have h7odd : Odd (7 : ℤ) := ⟨3, by norm_num⟩
    refine ⟨z, 7 * m, h7odd.mul hm, ?_⟩
    simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hzm ⊢
    push_cast
    calc
      f 0 * c 0 + f 1 * c 1 = (f 0 * (7 * c 0) + f 1 * (7 * c 1)) / 7 := by ring
      _ = ((z : ℚ) / (m : ℚ)) / 7 := by rw [hzm]
      _ = (z : ℚ) / (7 * (m : ℚ)) := by rw [div_div, mul_comm (m : ℚ) 7]

end OMA.S_mo_252377

open OMA.S_mo_252377 in
theorem OMA.solution : type_of% @OMA.S_mo_252377.main := by
  refine ⟨fun _ C => dualLattice_eq_inter C,
    fun _ _ _ h => dualLattice_antitone h,
    fun p1 q1 => by unfold hirzebruchL1; ring,
    fun p1 p2 q1 q2 => by unfold hirzebruchL1 hirzebruchL2; ring,
    fun p1 p2 p3 q1 q2 q3 => by unfold hirzebruchL1 hirzebruchL2 hirzebruchL3; ring,
    ⟨by norm_num [hirzebruchL1], by norm_num [hirzebruchL2], by norm_num [hirzebruchL3]⟩,
    ⟨smoothLattice4_eq_plLattice4, dualLattice_plLattice4⟩,
    mem_smoothLattice8_iff,
    mem_plLattice8_iff,
    dualLattice_smoothLattice8,
    dualLattice_plLattice8,
    ⟨p2Dual_mem_dualLattice_smoothLattice8, p2Dual_not_mem_dualLattice_plLattice8⟩,
    smul_p2Dual_mem_dualLattice_plLattice8_iff,
    dualLattice_smooth_index_seven,
    ⟨dualLatticeLoc2_pl_eq_smooth8,
      (by
        have h := p2Dual_mem_dualLattice_smoothLattice8
        rw [dualLattice_eq_inter] at h
        exact h.1),
      p2Dual_not_mem_dualLatticeInv2_plLattice8⟩⟩
