import OMAStatements.S_mo_268507

open OMA.S_mo_268507
open MeasureTheory Set

private theorem smooth (v : V) : ContDiff ℝ ⊤ v.1 := v.2.1

private theorem periodic (v : V) : Function.Periodic v.1 1 := v.2.2.1

private theorem shift_mean {f : ℝ → ℝ} (hf : Function.Periodic f 1) (a : ℝ) :
    mean (fun x => f (x + a)) = mean f := by
  unfold mean
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
  simpa only [zero_add] using hf.intervalIntegral_add_eq a 0

private noncomputable def pairRight (v : V) : V →ₗ[ℝ] ℝ where
  toFun := pairing v
  map_add' w z := by
    change (∫ x in (0 : ℝ)..1, v.1 x * (w.1 x + z.1 x)) =
      (∫ x in (0 : ℝ)..1, v.1 x * w.1 x) + ∫ x in (0 : ℝ)..1, v.1 x * z.1 x
    simp_rw [mul_add]
    exact intervalIntegral.integral_add
      (((smooth v).continuous.mul (smooth w).continuous).intervalIntegrable 0 1)
      (((smooth v).continuous.mul (smooth z).continuous).intervalIntegrable 0 1)
  map_smul' r w := by
    change (∫ x in (0 : ℝ)..1, v.1 x * (r * w.1 x)) =
      r * ∫ x in (0 : ℝ)..1, v.1 x * w.1 x
    simp_rw [mul_left_comm (v.1 _) r]
    apply intervalIntegral.integral_const_mul

private theorem pair_symm (v w : V) : pairing v w = pairing w v := by
  unfold pairing
  simp_rw [mul_comm]

private theorem pair_sub_left (v w z : V) :
    pairing (v - w) z = pairing v z - pairing w z := by
  rw [pair_symm (v - w), pair_symm v, pair_symm w]
  exact map_sub (pairRight z) v w

private theorem pair_shift (a : ℝ) (v w : V) :
    pairing (shift a v) w = pairing v (shift (-a) w) := by
  let F : ℝ → ℝ := fun x => v.1 (x + a) * w.1 x
  have hF : Function.Periodic F 1 := by
    intro x
    dsimp [F]
    rw [show x + 1 + a = x + a + 1 by ring, periodic v (x + a), periodic w x]
  calc
    pairing (shift a v) w = mean F := rfl
    _ = mean (fun x => F (x + -a)) := (shift_mean hF (-a)).symm
    _ = pairing v (shift (-a) w) := by
      change mean (fun x => v.1 (x + -a + a) * w.1 (x + -a)) =
        mean (fun x => v.1 x * w.1 (x + -a))
      simp

private theorem pair_diff (a : ℝ) (v w : V) :
    pairing (L a v) w = pairing v (L (-a) w) := by
  change pairing (shift a v - v) w = pairing v (shift (-a) w - w)
  rw [pair_sub_left, pair_shift]
  exact (map_sub (pairRight v) (shift (-a) w) w).symm

private theorem a_adjoint {n : ℕ} (α : Fin n → ℝ) (v : V) (w : Fin n → V) :
    (∑ i, pairing (A α v i) (w i)) = pairing v (Astar α w) := by
  simp only [A, Astar, pair_diff]
  exact (map_sum (pairRight v) (fun i => L (-α i) (w i)) Finset.univ).symm

private theorem b_adjoint {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V)
    (z : Fin n → Fin n → V) (hz : Alternating z) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, pairing (B α w i j) (z i j)) =
      ∑ j, pairing (w j) (Bstar α z j) := by
  let p (i j : Fin n) := pairing (w j) (L (-α i) (z i j))
  have hn (i j : Fin n) : pairing (w i) (L (-α j) (z i j)) = -p j i := by
    unfold p
    rw [hz j i, map_neg]
    exact map_neg (pairRight (w i)) _
  have hh (j : Fin n) : pairing (w j) (Bstar α z j) = ∑ i, p i j :=
    map_sum (pairRight (w j)) (fun i => L (-α i) (z i j)) Finset.univ
  simp_rw [B, pair_sub_left, pair_diff, hn, sub_neg_eq_add, hh]
  change (1 / 2 : ℝ) * (∑ i, ∑ j, (p i j + p j i)) = ∑ j, ∑ i, p i j
  simp only [Finset.sum_add_distrib]
  have hs : (∑ i, ∑ j, p i j) = ∑ j, ∑ i, p i j := Finset.sum_comm
  rw [hs]
  ring

private theorem l_comm (a b : ℝ) (v : V) : L a (L b v) = L b (L a v) := by
  apply Subtype.ext
  funext x
  change v.1 (x + a + b) - v.1 (x + a) - (v.1 (x + b) - v.1 x) =
    v.1 (x + b + a) - v.1 (x + b) - (v.1 (x + a) - v.1 x)
  rw [show x + a + b = x + b + a by ring]
  abel

private theorem m_comm {n : ℕ} (α : Fin n → ℝ) (a : ℝ) (v : V) :
    M α (L a v) = L a (M α v) := by
  simp only [M, Astar, A, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [l_comm (α j) a, l_comm (-α j) a]

private theorem m_sub {n : ℕ} (α : Fin n → ℝ) (v w : V) :
    M α (v - w) = M α v - M α w := by
  simp only [M, Astar, A, map_sub, Finset.sum_sub_distrib]

private theorem b_a {n : ℕ} (α : Fin n → ℝ) (v : V) : B α (A α v) = 0 := by
  funext i j
  change L (α i) (L (α j) v) - L (α j) (L (α i) v) = 0
  rw [l_comm (α i) (α j), sub_self]

private theorem linear_residual {n : ℕ} (α : Fin n → ℝ) (g w : Fin n → V)
    (hw : ∀ i, M α (w i) = g i) (i : Fin n) :
    g i - A α (Astar α w) i = Bstar α (B α w) i := by
  rw [← hw i]
  simp only [M, Astar, A, Bstar, B, map_sum, map_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [l_comm (α i) (-α j)]

private theorem exact_at_vector {n : ℕ} (α : Fin n → ℝ)
    (h : Function.Bijective (M α)) (g : Fin n → V) :
    (∃ v : V, A α v = g) ↔ B α g = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact b_a α v
  · intro hg
    choose w hw using fun i => h.2 (g i)
    have hBw (i j : Fin n) : B α w i j = 0 := by
      apply h.1
      have hz : M α 0 = 0 := by simp [M, Astar, A]
      change M α (L (α i) (w j) - L (α j) (w i)) = M α 0
      rw [m_sub, m_comm, m_comm, hw, hw, hz]
      exact congrFun (congrFun hg i) j
    refine ⟨Astar α w, funext fun i => ?_⟩
    have he := linear_residual α g w hw i
    simp only [Bstar, hBw, map_zero, Finset.sum_const_zero] at he
    exact (sub_eq_zero.mp he).symm

private theorem b_closed {n : ℕ} (α : Fin n → ℝ) (w : Fin n → V)
    (i j k : Fin n) :
    L (α i) (B α w j k) - L (α j) (B α w i k) + L (α k) (B α w i j) = 0 := by
  simp only [B, map_sub]
  rw [l_comm (α i) (α j), l_comm (α i) (α k), l_comm (α j) (α k)]
  abel

private theorem b_range {n : ℕ} (α : Fin n → ℝ)
    (hM : Function.Bijective (M α)) (z : Fin n → Fin n → V) :
    (∃ w : Fin n → V, B α w = z) ↔ Closed α z := by
  constructor
  · rintro ⟨w, rfl⟩
    exact b_closed α w
  · intro hz
    choose t ht using fun i j => hM.2 (z i j)
    have hsum (v w : V) : M α (v + w) = M α v + M α w := by
      simp only [M, Astar, A, map_add, Finset.sum_add_distrib]
    have hzero : M α 0 = 0 := by simp [M, Astar, A]
    have ht_closed (i j k : Fin n) :
        L (α i) (t j k) - L (α j) (t i k) + L (α k) (t i j) = 0 := by
      apply hM.1
      rw [hsum, m_sub, m_comm, m_comm, m_comm, ht, ht, ht, hzero]
      exact hz i j k
    refine ⟨Bstar α t, funext fun i => funext fun j => ?_⟩
    calc
      B α (Bstar α t) i j =
          ∑ k, L (-α k) (L (α i) (t k j) - L (α j) (t k i)) := by
        simp only [B, Bstar, map_sum, map_sub, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [l_comm (α i) (-α k), l_comm (α j) (-α k)]
      _ = M α (t i j) := by
        unfold M Astar A
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        have he := ht_closed k i j
        calc
          L (α i) (t k j) - L (α j) (t k i) =
              L (α k) (t i j) - (L (α k) (t i j) - L (α i) (t k j) +
                L (α j) (t k i)) := by abel
          _ = L (α k) (t i j) := by rw [he, sub_zero]
      _ = z i j := ht i j

private noncomputable def cosine : V := ⟨fun x => Real.cos ((2 * Real.pi) * x), by
  refine ⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), fun x => ?_, ?_⟩
  · change Real.cos ((2 * Real.pi) * (x + 1)) = Real.cos ((2 * Real.pi) * x)
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  · have hc : (2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    unfold mean
    rw [intervalIntegral.integral_comp_mul_left Real.cos hc, mul_zero, mul_one,
      integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self, smul_zero]⟩

private theorem cosine_ne_zero : cosine ≠ 0 := by
  intro h
  have h₀ := congrArg (fun v : V => v.1 0) h
  norm_num [cosine] at h₀

private theorem two_other_indices {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h₀₁ : i₀ ≠ i₁ := by
    intro h
    have he := congrArg Fin.val h
    simp [i₀, i₁] at he
  have h₀₂ : i₀ ≠ i₂ := by
    intro h
    have he := congrArg Fin.val h
    simp [i₀, i₂] at he
  have h₁₂ : i₁ ≠ i₂ := by
    intro h
    have he := congrArg Fin.val h
    simp [i₁, i₂] at he
  by_cases h₀ : i = i₀
  · exact ⟨i₁, i₂, h₀.trans_ne h₀₁, h₀.trans_ne h₀₂, h₁₂⟩
  by_cases h₁ : i = i₁
  · exact ⟨i₀, i₂, h₀, h₁.trans_ne h₁₂, h₀₂⟩
  exact ⟨i₀, i₁, h₀, h₁, h₀₁⟩

private theorem b_not_onto {n : ℕ} (α : Fin n → ℝ) (hn : 3 ≤ n)
    (hM : Function.Injective (M α)) :
    ∃ z : Fin n → Fin n → V, Alternating z ∧ ∀ w : Fin n → V, B α w ≠ z := by
  classical
  have hi : ∃ i : Fin n, L (α i) cosine ≠ 0 := by
    by_contra! h
    apply cosine_ne_zero
    apply hM
    simp [M, Astar, A, h]
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, k, hij, hik, hjk⟩ := two_other_indices hn i
  let z (r s : Fin n) : V :=
    if r = j ∧ s = k then cosine else if r = k ∧ s = j then -cosine else 0
  have hz : Alternating z := by
    intro r s
    dsimp [z]
    split_ifs with h₁ h₂ h₃ h₄ <;> simp_all [and_comm, eq_comm]
  refine ⟨z, hz, ?_⟩
  intro w hw
  have he := b_closed α w i j k
  rw [hw] at he
  simp [z, hij, hik, hjk] at he
  exact hi he

private theorem b_onto_iff {n : ℕ} (α : Fin n → ℝ)
    (hM : Function.Bijective (M α)) :
    (∀ z : Fin n → Fin n → V, Alternating z → ∃ w : Fin n → V, B α w = z) ↔
      n ≤ 2 := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨z, hz, hno⟩ := b_not_onto α hn hM.1
    obtain ⟨w, hw⟩ := h z hz
    exact hno w hw
  · intro hn z hz
    have hzdiag (i : Fin n) : z i i = 0 := by
      have hi := congrArg (fun v : V => v.1) (hz i i)
      apply Subtype.ext
      funext x
      have he := congrFun hi x
      change (z i i).1 x = -(z i i).1 x at he
      change (z i i).1 x = 0
      linarith
    apply (b_range α hM z).mpr
    intro i j k
    by_cases hij : i = j
    · subst j
      simp [hzdiag]
    by_cases hik : i = k
    · subst k
      rw [hz j i]
      simp [hzdiag]
    have hjk : j = k := by
      rw [Fin.ext_iff] at hij hik ⊢
      omega
    subst k
    simp [hzdiag]

private theorem displacement_zero (f : CircleDeg1Lift) (a : ℝ)
    (hc : Continuous f) (hr : f.translationNumber = a) :
    ∃ x, displacement f a x = 0 := by
  let d := displacement f a
  have hd : Continuous d := (hc.sub continuous_id).sub continuous_const
  have nonempty : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn nonempty hd.continuousOn
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn nonempty hd.continuousOn
  have hfrac (x : ℝ) : d (Int.fract x) = d x := by
    unfold d displacement
    rw [f.map_fract_sub_fract_eq]
  have hmem (x : ℝ) : Int.fract x ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hl : a + d m ≤ f.translationNumber := by
    apply f.le_translationNumber_of_add_le
    intro x
    have hx : d m ≤ d x := hfrac x ▸ hmin (hmem x)
    dsimp [d, displacement] at hx ⊢
    linarith
  have hu : f.translationNumber ≤ a + d M := by
    apply f.translationNumber_le_of_le_add
    intro x
    have hx : d x ≤ d M := hfrac x ▸ hmax (hmem x)
    dsimp [d, displacement] at hx ⊢
    linarith
  have h₀ : d m ≤ 0 := by linarith
  have h₁ : 0 ≤ d M := by linarith
  by_cases h : m ≤ M
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc h hd.continuousOn ⟨h₀, h₁⟩
    exact ⟨x, hx⟩
  · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (le_of_not_ge h)
      hd.continuousOn ⟨h₀, h₁⟩
    exact ⟨x, hx⟩

private theorem conjugation_estimate (u : CircleDeg1Liftˣ) (f : CircleDeg1Lift) (a : ℝ)
    (hroot : ∃ x, displacement (conjugated u f) a x = 0) (c e t : ℝ)
    (he : ∀ x, |displacement f a x - (correction u (x + a) - correction u x) - c| ≤ e)
    (ht : ∀ x, |displacement f a (u x) - displacement f a x| ≤ t)
    (hq : ∀ x y, |correction u x - correction u y| ≤ (1 / 4 : ℝ) * |x - y|) :
    ∀ x, |displacement (conjugated u f) a x| ≤ 4 * (e + t) := by
  let ψ := conjugated u f
  let g := displacement f a
  let d := displacement ψ a
  let q := correction u
  have heq : (u : CircleDeg1Lift) * ψ = f * (u : CircleDeg1Lift) := by
    simp [ψ, conjugated, ← mul_assoc]
  have hstep (x : ℝ) :
      d x = (g x - (q (x + a) - q x)) + (g (u x) - g x) -
        (q (ψ x) - q (x + a)) := by
    have hh := congrArg (fun h : CircleDeg1Lift => h x) heq
    simp only [CircleDeg1Lift.mul_apply] at hh
    dsimp [d, g, q, displacement, correction]
    linarith
  have herr (x : ℝ) : |d x - c| ≤ e + t + (1 / 4 : ℝ) * |d x| := by
    have hqx := hq (ψ x) (x + a)
    have hd : ψ x - (x + a) = d x := by
      unfold d displacement
      ring
    rw [hd] at hqx
    calc
      |d x - c| = |((g x - (q (x + a) - q x) - c) + (g (u x) - g x)) -
          (q (ψ x) - q (x + a))| := by rw [hstep]; ring_nf
      _ ≤ |g x - (q (x + a) - q x) - c| + |g (u x) - g x| +
          |q (ψ x) - q (x + a)| := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ e + t + (1 / 4 : ℝ) * |d x| := by linarith [he x, ht x]
  obtain ⟨x₀, hx₀⟩ := hroot
  have hc : |c| ≤ e + t := by simpa [d, ψ, hx₀] using herr x₀
  intro x
  have habs : |d x| ≤ |d x - c| + |c| := by
    simpa only [sub_add_cancel] using (abs_add_le (d x - c) c)
  linarith [herr x, habs, hc, abs_nonneg (d x)]

theorem OMA.solution : type_of% @OMA.S_mo_268507.main := by
  refine ⟨fun _ => a_adjoint, fun _ => b_adjoint, ?_, ?_⟩
  · intro n α h
    refine ⟨fun _ _ hab => h.1 (congrArg (Astar α) hab), exact_at_vector α h,
      linear_residual α, ?_, b_range α h, b_onto_iff α h⟩
    intro w i j
    simp only [B, neg_sub]
  · intro u f a hc hr
    have hρ : (conjugated u f).translationNumber = a :=
      (CircleDeg1Lift.translationNumber_conj_eq' u f).trans hr
    have hunit (v : CircleDeg1Liftˣ) : Continuous (v : CircleDeg1Lift) :=
      (CircleDeg1Lift.continuous_iff_surjective _).2
        (CircleDeg1Lift.isUnit_iff_bijective.mp v.isUnit).2
    have hψ : Continuous (conjugated u f) := by
      simpa only [conjugated, CircleDeg1Lift.coe_mul] using
        ((hunit u⁻¹).comp hc).comp (hunit u)
    obtain ⟨x₀, hx₀⟩ := displacement_zero (conjugated u f) a hψ hρ
    refine ⟨⟨x₀, hx₀⟩, ?_, conjugation_estimate u f a ⟨x₀, hx₀⟩⟩
    intro c e he x
    have hce : |c| ≤ e := by simpa [hx₀] using he x₀
    calc
      |displacement (conjugated u f) a x| =
          |(displacement (conjugated u f) a x - c) + c| := by rw [sub_add_cancel]
      _ ≤ |displacement (conjugated u f) a x - c| + |c| := abs_add_le _ _
      _ ≤ 2 * e := by linarith [he x]
