import OMAStatements.S_mo_491347

open OMA.S_mo_491347

private lemma tempered_imp_schwartzPairingConverges
    {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ)
    (htemp : IsTemperedCoeff H c) :
    SchwartzPairingConverges H c := by
  rcases htemp with ⟨Cc, D, hCc, hc⟩
  rcases H.xi_sq_summable with ⟨d₀, hsum⟩
  intro f hf
  rcases hf (D + d₀) with ⟨Cf, hCf, hf_bound⟩
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) (hsum.mul_left (Cf * Cc))
  have h1s : 0 < 1 + H.sigma x := by linarith [H.sigma_nonneg x]
  have hvol_nn : 0 ≤ H.vol x := (H.vol_pos x).le
  have hnorm : ‖(H.vol x : ℂ) * f x * c x‖ = H.vol x * ‖f x‖ * ‖c x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvol_nn]
  rw [hnorm]
  have hprod :
      H.vol x * ‖f x‖ * ‖c x‖ ≤
        H.vol x * (Cf * H.xi x / (1 + H.sigma x) ^ (D + d₀)) *
          (Cc * H.xi x * (1 + H.sigma x) ^ D) := by
    have h1 : H.vol x * ‖f x‖ ≤ H.vol x * (Cf * H.xi x / (1 + H.sigma x) ^ (D + d₀)) :=
      mul_le_mul_of_nonneg_left (hf_bound x) hvol_nn
    have h2 : 0 ≤ H.vol x * (Cf * H.xi x / (1 + H.sigma x) ^ (D + d₀)) :=
      mul_nonneg hvol_nn (div_nonneg (mul_nonneg hCf (H.xi_pos x).le) (pow_pos h1s _).le)
    exact mul_le_mul h1 (hc x) (norm_nonneg _) h2
  have heq :
      H.vol x * (Cf * H.xi x / (1 + H.sigma x) ^ (D + d₀)) *
          (Cc * H.xi x * (1 + H.sigma x) ^ D) =
        Cf * Cc * (H.vol x * (H.xi x) ^ 2 / (1 + H.sigma x) ^ d₀) := by
    have hpD : (1 + H.sigma x) ^ D ≠ 0 := (pow_pos h1s D).ne'
    have hpd₀ : (1 + H.sigma x) ^ d₀ ≠ 0 := (pow_pos h1s d₀).ne'
    rw [pow_add]
    field_simp [hpD, hpd₀]
  linarith

private lemma schwartzPairingConverges_imp_tempered
    {X : Type*} (H : HarishChandraSpace X) (c : X → ℂ)
    (hconv : SchwartzPairingConverges H c) :
    IsTemperedCoeff H c := by
  classical
  by_contra hnt
  rcases H.vol_xi_sq_lower with ⟨c₀, d₁, hc₀, hlow⟩
  have hex : ∀ n : ℕ, ∃ x : X,
      ((2 : ℝ) ^ n / c₀) * H.xi x * (1 + H.sigma x) ^ (n + d₁) < ‖c x‖ := by
    intro n
    by_contra hno
    push Not at hno
    exact hnt ⟨(2 : ℝ) ^ n / c₀, n + d₁,
      div_nonneg (pow_nonneg (by norm_num) n) hc₀.le, hno⟩
  let seq : ℕ → X := fun n => Classical.choose (hex n)
  have hseq : ∀ n : ℕ,
      ((2 : ℝ) ^ n / c₀) * H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁) < ‖c (seq n)‖ :=
    fun n => Classical.choose_spec (hex n)
  let term : X → ℕ → ℝ := fun x n =>
    if seq n = x then H.xi x / ((2 : ℝ) ^ n * (1 + H.sigma x) ^ n) else 0
  have hterm_nn : ∀ x n, 0 ≤ term x n := by
    intro x n
    dsimp only [term]
    split_ifs
    · exact div_nonneg (H.xi_pos x).le
        (mul_nonneg (pow_nonneg (by norm_num) n) (pow_nonneg (by linarith [H.sigma_nonneg x]) n))
    · exact le_rfl
  have hterm_le : ∀ x n, term x n ≤ H.xi x * (1 / 2 : ℝ) ^ n := by
    intro x n
    dsimp only [term]
    split_ifs
    · have h1s : 1 ≤ 1 + H.sigma x := by linarith [H.sigma_nonneg x]
      have hpow : (1 : ℝ) ≤ (1 + H.sigma x) ^ n := one_le_pow₀ h1s
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      have hden : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (1 + H.sigma x) ^ n :=
        le_mul_of_one_le_right h2n.le hpow
      calc H.xi x / ((2 : ℝ) ^ n * (1 + H.sigma x) ^ n)
          ≤ H.xi x / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_left (H.xi_pos x).le h2n hden
        _ = H.xi x * (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
    · exact mul_nonneg (H.xi_pos x).le (pow_nonneg (by norm_num) n)
  have hterm_sum : ∀ x, Summable (term x) := fun x =>
    Summable.of_nonneg_of_le (hterm_nn x) (hterm_le x)
      (summable_geometric_two.mul_left (H.xi x))
  let amp : X → ℝ := fun x => ∑' n : ℕ, term x n
  have hamp_nn : ∀ x, 0 ≤ amp x := fun x => tsum_nonneg (hterm_nn x)
  have hamp_ge : ∀ n : ℕ,
      H.xi (seq n) / ((2 : ℝ) ^ n * (1 + H.sigma (seq n)) ^ n) ≤ amp (seq n) := by
    intro n
    have hle := (hterm_sum (seq n)).le_tsum n (fun k _ => hterm_nn (seq n) k)
    simpa only [term, ↓reduceIte] using hle
  let phase : X → ℂ := fun x => if c x = 0 then 0 else (‖c x‖ : ℂ) / c x
  have hphase_norm : ∀ x, ‖phase x‖ ≤ 1 := by
    intro x
    dsimp only [phase]
    split_ifs with hx
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hx)]
  have hphase_mul : ∀ x, phase x * c x = (‖c x‖ : ℂ) := by
    intro x
    dsimp only [phase]
    split_ifs with hx
    · simp [hx]
    · exact div_mul_cancel₀ _ hx
  let f : X → ℂ := fun x => (amp x : ℂ) * phase x
  have hf : IsHCSchwartz H f := by
    intro d
    let M : ℝ := 1 + ∑ k ∈ Finset.range d, (1 + H.sigma (seq k)) ^ d
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range d, (1 + H.sigma (seq k)) ^ d :=
      Finset.sum_nonneg (fun k _ => pow_nonneg (by linarith [H.sigma_nonneg (seq k)]) d)
    have hM_ge1 : 1 ≤ M := by linarith
    refine ⟨2 * M, by linarith, fun x => ?_⟩
    have h1s : 0 < 1 + H.sigma x := by linarith [H.sigma_nonneg x]
    have hfx_le : ‖f x‖ ≤ amp x := by
      calc ‖f x‖ = ‖(amp x : ℂ)‖ * ‖phase x‖ := norm_mul _ _
        _ = amp x * ‖phase x‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (hamp_nn x)]
        _ ≤ amp x * 1 := mul_le_mul_of_nonneg_left (hphase_norm x) (hamp_nn x)
        _ = amp x := mul_one _
    refine hfx_le.trans ((le_div_iff₀ (pow_pos h1s d)).mpr ?_)
    have hmul_tsum :
        amp x * (1 + H.sigma x) ^ d = ∑' n : ℕ, term x n * (1 + H.sigma x) ^ d := by
      dsimp only [amp]
      exact tsum_mul_right.symm
    rw [hmul_tsum]
    have hterm_bound : ∀ n : ℕ,
        term x n * (1 + H.sigma x) ^ d ≤ (M * H.xi x) * (1 / 2 : ℝ) ^ n := by
      intro n
      dsimp only [term]
      split_ifs with hsn
      · have hratio : (1 + H.sigma x) ^ d / (1 + H.sigma x) ^ n ≤ M := by
          by_cases hnd : n < d
          · have hpow_ge1 : (1 : ℝ) ≤ (1 + H.sigma x) ^ n :=
              one_le_pow₀ (by linarith [H.sigma_nonneg x])
            have h1 : (1 + H.sigma x) ^ d / (1 + H.sigma x) ^ n ≤ (1 + H.sigma x) ^ d :=
              div_le_self (pow_nonneg h1s.le d) hpow_ge1
            have h2 : (1 + H.sigma x) ^ d ≤ ∑ k ∈ Finset.range d, (1 + H.sigma (seq k)) ^ d := by
              rw [← hsn]
              exact Finset.single_le_sum
                (f := fun k => (1 + H.sigma (seq k)) ^ d)
                (fun k _ => pow_nonneg (by linarith [H.sigma_nonneg (seq k)]) d)
                (Finset.mem_range.mpr hnd)
            linarith
          · have hdn : d ≤ n := Nat.le_of_not_lt hnd
            have hle : (1 + H.sigma x) ^ d ≤ (1 + H.sigma x) ^ n :=
              pow_le_pow_right₀ (by linarith [H.sigma_nonneg x]) hdn
            have h1 : (1 + H.sigma x) ^ d / (1 + H.sigma x) ^ n ≤ 1 :=
              (div_le_one (pow_pos h1s n)).mpr hle
            linarith
        have hrew :
            H.xi x / ((2 : ℝ) ^ n * (1 + H.sigma x) ^ n) * (1 + H.sigma x) ^ d =
              ((1 + H.sigma x) ^ d / (1 + H.sigma x) ^ n) * H.xi x * (1 / 2 : ℝ) ^ n := by
          have h2n : (2 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
          have hsn_ne : (1 + H.sigma x) ^ n ≠ 0 := (pow_pos h1s n).ne'
          rw [one_div, inv_pow]
          field_simp [h2n, hsn_ne]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hratio (H.xi_pos x).le)
          (pow_nonneg (by norm_num) n)
      · rw [zero_mul]
        exact mul_nonneg (mul_nonneg (by linarith) (H.xi_pos x).le)
          (pow_nonneg (by norm_num) n)
    have hsum_lhs : Summable (fun n : ℕ => term x n * (1 + H.sigma x) ^ d) :=
      (hterm_sum x).mul_right _
    have hsum_rhs : Summable (fun n : ℕ => (M * H.xi x) * (1 / 2 : ℝ) ^ n) :=
      summable_geometric_two.mul_left _
    calc ∑' n : ℕ, term x n * (1 + H.sigma x) ^ d
        ≤ ∑' n : ℕ, (M * H.xi x) * (1 / 2 : ℝ) ^ n :=
          hsum_lhs.tsum_le_tsum hterm_bound hsum_rhs
      _ = (M * H.xi x) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
      _ = (M * H.xi x) * 2 := by rw [tsum_geometric_two]
      _ = 2 * M * H.xi x := by ring
  have hsum := hconv f hf
  let u : X → ℂ := fun x => (H.vol x : ℂ) * f x * c x
  have hu_norm : ∀ x, ‖u x‖ = H.vol x * amp x * ‖c x‖ := by
    intro x
    have hu_eq : u x = ((H.vol x * amp x * ‖c x‖ : ℝ) : ℂ) := by
      dsimp only [u, f]
      calc (H.vol x : ℂ) * ((amp x : ℂ) * phase x) * c x
          = (H.vol x : ℂ) * (amp x : ℂ) * (phase x * c x) := by ring
        _ = (H.vol x : ℂ) * (amp x : ℂ) * (‖c x‖ : ℂ) := by rw [hphase_mul x]
        _ = ((H.vol x * amp x * ‖c x‖ : ℝ) : ℂ) := by push_cast; ring
    rw [hu_eq, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (H.vol_pos x).le (hamp_nn x)) (norm_nonneg _))]
  have hge1 : ∀ n : ℕ, 1 ≤ ‖u (seq n)‖ := by
    intro n
    rw [hu_norm (seq n)]
    have h1s : 0 < 1 + H.sigma (seq n) := by linarith [H.sigma_nonneg (seq n)]
    have hlow_n : 1 ≤ H.vol (seq n) * (H.xi (seq n)) ^ 2 * (1 + H.sigma (seq n)) ^ d₁ / c₀ := by
      have hl := hlow (seq n)
      have h1 : c₀ ≤ H.vol (seq n) * (H.xi (seq n)) ^ 2 * (1 + H.sigma (seq n)) ^ d₁ :=
        (div_le_iff₀ (pow_pos h1s d₁)).mp hl
      exact (one_le_div hc₀).mpr h1
    have hid :
        H.vol (seq n) * (H.xi (seq n)) ^ 2 * (1 + H.sigma (seq n)) ^ d₁ / c₀ =
          H.vol (seq n) * (H.xi (seq n) / ((2 : ℝ) ^ n * (1 + H.sigma (seq n)) ^ n)) *
            (((2 : ℝ) ^ n / c₀) * H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁)) := by
      have h2n : (2 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) n).ne'
      have hsn_ne : (1 + H.sigma (seq n)) ^ n ≠ 0 := (pow_pos h1s n).ne'
      rw [pow_add]
      field_simp [hc₀.ne', h2n, hsn_ne]
    have hprod_le :
        H.vol (seq n) * (H.xi (seq n) / ((2 : ℝ) ^ n * (1 + H.sigma (seq n)) ^ n)) *
            (((2 : ℝ) ^ n / c₀) * H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁)) ≤
          H.vol (seq n) * amp (seq n) * ‖c (seq n)‖ := by
      have h1 : H.vol (seq n) * (H.xi (seq n) / ((2 : ℝ) ^ n * (1 + H.sigma (seq n)) ^ n)) ≤
          H.vol (seq n) * amp (seq n) :=
        mul_le_mul_of_nonneg_left (hamp_ge n) (H.vol_pos (seq n)).le
      have h2 : 0 ≤ ((2 : ℝ) ^ n / c₀) * H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁) :=
        mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (by norm_num) n) hc₀.le)
          (H.xi_pos (seq n)).le) (pow_nonneg h1s.le _)
      exact mul_le_mul h1 (hseq n).le h2 (mul_nonneg (H.vol_pos (seq n)).le (hamp_nn (seq n)))
    linarith
  have hev : ∀ᶠ x in Filter.cofinite, ‖u x‖ < 1 := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [hsum.tendsto_cofinite_zero hball] with x hx
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx
    exact hx
  have hfin : {x : X | ¬ ‖u x‖ < 1}.Finite := Filter.eventually_cofinite.mp hev
  have hrange_fin : (Set.range seq).Finite :=
    hfin.subset (by rintro _ ⟨n, rfl⟩; exact not_lt.mpr (hge1 n))
  let B : ℝ := ∑ x ∈ hrange_fin.toFinset, ‖c x‖ / (H.xi x * (1 + H.sigma x) ^ d₁)
  have hbound : ∀ n : ℕ, (2 : ℝ) ^ n < B * c₀ := by
    intro n
    have h1s : 0 < 1 + H.sigma (seq n) := by linarith [H.sigma_nonneg (seq n)]
    have hden_pos : 0 < H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁) :=
      mul_pos (H.xi_pos (seq n)) (pow_pos h1s _)
    have hden1_pos : 0 < H.xi (seq n) * (1 + H.sigma (seq n)) ^ d₁ :=
      mul_pos (H.xi_pos (seq n)) (pow_pos h1s _)
    have h1 : (2 : ℝ) ^ n / c₀ < ‖c (seq n)‖ / (H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁)) := by
      rw [lt_div_iff₀ hden_pos]
      have hs := hseq n
      linarith
    have h2 : ‖c (seq n)‖ / (H.xi (seq n) * (1 + H.sigma (seq n)) ^ (n + d₁)) ≤
        ‖c (seq n)‖ / (H.xi (seq n) * (1 + H.sigma (seq n)) ^ d₁) := by
      apply div_le_div_of_nonneg_left (norm_nonneg _) hden1_pos
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [H.sigma_nonneg (seq n)]) (Nat.le_add_left d₁ n))
        (H.xi_pos (seq n)).le
    have h3 : ‖c (seq n)‖ / (H.xi (seq n) * (1 + H.sigma (seq n)) ^ d₁) ≤ B :=
      Finset.single_le_sum
        (f := fun x => ‖c x‖ / (H.xi x * (1 + H.sigma x) ^ d₁))
        (fun x _ => div_nonneg (norm_nonneg _)
          (mul_nonneg (H.xi_pos x).le (pow_nonneg (by linarith [H.sigma_nonneg x]) d₁)))
        (hrange_fin.mem_toFinset.mpr ⟨n, rfl⟩)
    exact (div_lt_iff₀ hc₀).mp (lt_of_lt_of_le h1 (h2.trans h3))
  rcases exists_nat_gt (B * c₀) with ⟨n, hn⟩
  have h2n : (n : ℝ) < (2 : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  linarith [hbound n]

private def pAdicTorusSpace : HarishChandraSpace ℤ where
  vol := fun _ => 1
  sigma := fun n => |(n : ℝ)|
  xi := fun _ => 1
  vol_pos := fun _ => one_pos
  sigma_nonneg := fun _ => abs_nonneg _
  xi_pos := fun _ => one_pos
  xi_sq_summable := by
    refine ⟨2, ?_⟩
    have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      refine h1.congr (fun n => ?_)
      push_cast
      ring
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine hnat.congr (fun n => ?_)
      simp [abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) n))]
    · refine hnat.congr (fun n => ?_)
      simp [abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) n))]
  vol_xi_sq_lower := ⟨1, 0, one_pos, fun _ => by simp⟩

private lemma pow_le_poly_imp_le_one {r : ℝ} {C : ℝ} {D : ℕ}
    (h : ∀ k : ℕ, r ^ k ≤ C * (1 + (k : ℝ)) ^ D) : r ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set ε : ℝ := r - 1
  have hε : 0 < ε := sub_pos.mpr hgt
  have hC : 0 ≤ C := by
    have h0 := h 0
    simp only [pow_zero, Nat.cast_zero, add_zero, one_pow, mul_one] at h0
    linarith
  have hlin : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * ε ^ (D + 1) ≤ C * ((D : ℝ) + 2) ^ D := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbern : 1 + (m : ℝ) * ε ≤ r ^ m := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ ε by linarith) m
      have hrε : 1 + ε = r := by dsimp only [ε]; ring
      rwa [hrε] at hb
    have hlhs : ((m : ℝ) * ε) ^ (D + 1) ≤ r ^ ((D + 1) * m) := by
      calc ((m : ℝ) * ε) ^ (D + 1)
          ≤ (1 + (m : ℝ) * ε) ^ (D + 1) :=
            pow_le_pow_left₀ (mul_nonneg hm_pos.le hε.le) (by linarith) (D + 1)
        _ ≤ (r ^ m) ^ (D + 1) :=
            pow_le_pow_left₀ (by nlinarith) hbern (D + 1)
        _ = r ^ (m * (D + 1)) := (pow_mul r m (D + 1)).symm
        _ = r ^ ((D + 1) * m) := by rw [Nat.mul_comm]
    have hkm := h ((D + 1) * m)
    have hrhs : C * (1 + (((D + 1) * m : ℕ) : ℝ)) ^ D ≤
        (m : ℝ) ^ D * (C * ((D : ℝ) + 2) ^ D) := by
      have harg : 1 + (((D + 1) * m : ℕ) : ℝ) ≤ ((D : ℝ) + 2) * (m : ℝ) := by
        push_cast
        nlinarith
      calc C * (1 + (((D + 1) * m : ℕ) : ℝ)) ^ D
          ≤ C * (((D : ℝ) + 2) * (m : ℝ)) ^ D :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) harg D) hC
        _ = (m : ℝ) ^ D * (C * ((D : ℝ) + 2) ^ D) := by
            rw [mul_pow]
            ring
    have hcomb : (m : ℝ) ^ D * ((m : ℝ) * ε ^ (D + 1)) ≤
        (m : ℝ) ^ D * (C * ((D : ℝ) + 2) ^ D) := by
      have hpow_eq : ((m : ℝ) * ε) ^ (D + 1) = (m : ℝ) ^ D * ((m : ℝ) * ε ^ (D + 1)) := by
        rw [mul_pow, pow_succ]
        ring
      linarith [hlhs.trans (hkm.trans hrhs)]
    exact le_of_mul_le_mul_left hcomb (pow_pos hm_pos D)
  rcases exists_nat_gt (C * ((D : ℝ) + 2) ^ D / ε ^ (D + 1)) with ⟨m, hm⟩
  have hstep := hlin (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  have hεp : 0 < ε ^ (D + 1) := pow_pos hε (D + 1)
  have hgt2 : C * ((D : ℝ) + 2) ^ D < ((m + 1 : ℕ) : ℝ) * ε ^ (D + 1) := by
    have h1 : C * ((D : ℝ) + 2) ^ D < (m : ℝ) * ε ^ (D + 1) :=
      (div_lt_iff₀ hεp).mp hm
    have h2 : (m : ℝ) * ε ^ (D + 1) < ((m + 1 : ℕ) : ℝ) * ε ^ (D + 1) := by
      push_cast
      nlinarith
    linarith
  linarith

private lemma torus_character_tempered_iff (z : ℂ) (hz : z ≠ 0) :
    IsTemperedCoeff pAdicTorusSpace (fun n : ℤ => z ^ n) ↔ ‖z‖ = 1 := by
  constructor
  · rintro ⟨C, D, _, hC⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpos : ∀ k : ℕ, ‖z‖ ^ k ≤ C * (1 + (k : ℝ)) ^ D := by
      intro k
      have hk := hC (k : ℤ)
      simpa [pAdicTorusSpace, norm_zpow, abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) k))] using hk
    have hneg : ∀ k : ℕ, ‖z‖⁻¹ ^ k ≤ C * (1 + (k : ℝ)) ^ D := by
      intro k
      have hk := hC (-(k : ℤ))
      simpa [pAdicTorusSpace, norm_zpow, zpow_neg, inv_pow,
        abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) k))] using hk
    have hle1 : ‖z‖ ≤ 1 := pow_le_poly_imp_le_one hpos
    have hinv_le1 : ‖z‖⁻¹ ≤ 1 := pow_le_poly_imp_le_one hneg
    have hge1 : 1 ≤ ‖z‖ := by
      calc (1 : ℝ) = ‖z‖ * ‖z‖⁻¹ := (mul_inv_cancel₀ hzn.ne').symm
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hinv_le1 hzn.le
        _ = ‖z‖ := mul_one _
    linarith
  · intro h1
    refine ⟨1, 0, zero_le_one, fun n => ?_⟩
    simp [pAdicTorusSpace, norm_zpow, h1]

theorem OMA.solution : type_of% @OMA.S_mo_491347.main := by
  refine ⟨fun {X} H c =>
    ⟨schwartzPairingConverges_imp_tempered H c,
      tempered_imp_schwartzPairingConverges H c⟩,
    fun z hz => ?_⟩
  have h1 :=
    (⟨schwartzPairingConverges_imp_tempered pAdicTorusSpace (fun n : ℤ => z ^ n),
      tempered_imp_schwartzPairingConverges pAdicTorusSpace (fun n : ℤ => z ^ n)⟩ :
      SchwartzPairingConverges pAdicTorusSpace (fun n : ℤ => z ^ n) ↔
        IsTemperedCoeff pAdicTorusSpace (fun n : ℤ => z ^ n))
  have h2 := torus_character_tempered_iff z hz
  have h3 :
      (∀ f : ℤ → ℂ,
          (∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖f n‖ ≤ C / (1 + |(n : ℝ)|) ^ d) →
          Summable (fun n : ℤ => f n * z ^ n)) ↔
        SchwartzPairingConverges pAdicTorusSpace (fun n : ℤ => z ^ n) := by
    simp only [SchwartzPairingConverges, IsHCSchwartz, pAdicTorusSpace, mul_one,
      Complex.ofReal_one, one_mul]
  exact h3.trans (h1.trans h2)

