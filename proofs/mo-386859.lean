import OMAStatements.S_mo_386859

open OMA.S_mo_386859

/-! ## Section 1: Elementary complex arithmetic -/

private theorem cpx_ext {z w : Cpx} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

private theorem cpx_add_comm (z w : Cpx) : Cpx.add z w = Cpx.add w z := by
  apply cpx_ext <;> simp [Cpx.add, add_comm]

private theorem cpx_add_assoc (a b c : Cpx) :
    Cpx.add (Cpx.add a b) c = Cpx.add a (Cpx.add b c) := by
  apply cpx_ext <;> simp [Cpx.add, add_assoc]

private theorem cpx_zero_add (z : Cpx) : Cpx.add Cpx.zero z = z := by
  apply cpx_ext <;> simp [Cpx.add, Cpx.zero]

private theorem cpx_neg_add (z : Cpx) : Cpx.add (Cpx.neg z) z = Cpx.zero := by
  apply cpx_ext <;> simp [Cpx.add, Cpx.neg, Cpx.zero]

private theorem cpx_mul_zero (z : Cpx) : Cpx.mul z Cpx.zero = Cpx.zero := by
  apply cpx_ext <;> simp [Cpx.mul, Cpx.zero]

private theorem cpx_zero_mul (z : Cpx) : Cpx.mul Cpx.zero z = Cpx.zero := by
  apply cpx_ext <;> simp [Cpx.mul, Cpx.zero]

private theorem cpx_one_mul (z : Cpx) : Cpx.mul Cpx.one z = z := by
  apply cpx_ext <;> simp [Cpx.mul, Cpx.one]

private theorem cpx_mul_assoc (a b c : Cpx) :
    Cpx.mul (Cpx.mul a b) c = Cpx.mul a (Cpx.mul b c) := by
  apply cpx_ext <;> simp only [Cpx.mul] <;> ring

private theorem cpx_mul_add (a b c : Cpx) :
    Cpx.mul a (Cpx.add b c) = Cpx.add (Cpx.mul a b) (Cpx.mul a c) := by
  apply cpx_ext <;> simp only [Cpx.mul, Cpx.add] <;> ring

private theorem cpx_add_mul (a b c : Cpx) :
    Cpx.mul (Cpx.add a b) c = Cpx.add (Cpx.mul a c) (Cpx.mul b c) := by
  apply cpx_ext <;> simp only [Cpx.mul, Cpx.add] <;> ring

private theorem cpx_conj_add (z w : Cpx) :
    Cpx.conj (Cpx.add z w) = Cpx.add (Cpx.conj z) (Cpx.conj w) := by
  apply cpx_ext
  · rfl
  · simp only [Cpx.conj, Cpx.add]; ring

private theorem cpx_conj_mul (z w : Cpx) :
    Cpx.conj (Cpx.mul z w) = Cpx.mul (Cpx.conj z) (Cpx.conj w) := by
  apply cpx_ext <;> simp only [Cpx.conj, Cpx.mul] <;> ring

private theorem cpx_conj_zero : Cpx.conj Cpx.zero = Cpx.zero := by
  apply cpx_ext <;> simp [Cpx.conj, Cpx.zero]

private theorem cpx_conj_half : Cpx.conj Cpx.half = Cpx.half := by
  apply cpx_ext <;> simp [Cpx.conj, Cpx.half]

private theorem cpx_half_add_half : Cpx.add Cpx.half Cpx.half = Cpx.one := by
  apply cpx_ext
  · simp only [Cpx.add, Cpx.half, Cpx.one]; norm_num
  · simp [Cpx.add, Cpx.half, Cpx.one]

private theorem cpx_mul_neg_one_left (z : Cpx) :
    Cpx.mul (Cpx.neg Cpx.one) z = Cpx.neg z := by
  apply cpx_ext <;> simp [Cpx.mul, Cpx.neg, Cpx.one]

private theorem cpx_conj_neg (z : Cpx) : Cpx.conj (Cpx.neg z) = Cpx.neg (Cpx.conj z) := by
  apply cpx_ext <;> simp [Cpx.conj, Cpx.neg]

private theorem cpx_add_neg_eq_zero (z : Cpx) : Cpx.add z (Cpx.neg z) = Cpx.zero := by
  rw [cpx_add_comm, cpx_neg_add]

/-! ## Section 2: Complex Hilbert space geometry and completeness -/

private theorem h_add_zero (H : ComplexHilbert) (x : H.Carrier) : H.add x H.zero = x := by
  rw [H.add_comm, H.zero_add]

private theorem h_add_neg_cancel (H : ComplexHilbert) (x : H.Carrier) :
    H.add x (H.neg x) = H.zero := by
  rw [H.add_comm, H.neg_add_cancel]

private theorem h_add_left_cancel (H : ComplexHilbert) {a b c : H.Carrier}
    (h : H.add a b = H.add a c) : b = c := by
  have h1 : H.add (H.neg a) (H.add a b) = H.add (H.neg a) (H.add a c) := by rw [h]
  rw [← H.add_assoc, ← H.add_assoc, H.neg_add_cancel, H.zero_add, H.zero_add] at h1
  exact h1

private theorem h_neg_unique (H : ComplexHilbert) {x y : H.Carrier}
    (h : H.add x y = H.zero) : y = H.neg x := by
  apply h_add_left_cancel H (a := x)
  rw [h, h_add_neg_cancel]

private theorem h_neg_neg (H : ComplexHilbert) (x : H.Carrier) : H.neg (H.neg x) = x := by
  symm
  exact h_neg_unique H (H.neg_add_cancel x)

private theorem h_neg_add (H : ComplexHilbert) (x y : H.Carrier) :
    H.neg (H.add x y) = H.add (H.neg x) (H.neg y) := by
  symm
  apply h_neg_unique H
  calc
    H.add (H.add x y) (H.add (H.neg x) (H.neg y))
      = H.add (H.add x (H.neg x)) (H.add y (H.neg y)) := by
          rw [H.add_assoc, ← H.add_assoc y, H.add_comm y (H.neg x),
              H.add_assoc (H.neg x), ← H.add_assoc]
    _ = H.zero := by rw [h_add_neg_cancel, h_add_neg_cancel, H.zero_add]

private theorem h_zero_smul (H : ComplexHilbert) (x : H.Carrier) :
    H.smul Cpx.zero x = H.zero := by
  have h1 : H.add (H.smul Cpx.zero x) (H.smul Cpx.zero x) =
      H.add (H.smul Cpx.zero x) H.zero := by
    rw [← H.add_smul, cpx_zero_add, h_add_zero]
  exact h_add_left_cancel H h1

private theorem h_smul_zero (H : ComplexHilbert) (a : Cpx) : H.smul a H.zero = H.zero := by
  have h1 : H.add (H.smul a H.zero) (H.smul a H.zero) = H.add (H.smul a H.zero) H.zero := by
    rw [← H.smul_add, H.zero_add, h_add_zero]
  exact h_add_left_cancel H h1

private theorem h_neg_smul (H : ComplexHilbert) (a : Cpx) (x : H.Carrier) :
    H.smul (Cpx.neg a) x = H.neg (H.smul a x) := by
  apply h_neg_unique H
  rw [← H.add_smul, cpx_add_neg_eq_zero, h_zero_smul]

private theorem h_smul_neg (H : ComplexHilbert) (a : Cpx) (x : H.Carrier) :
    H.smul a (H.neg x) = H.neg (H.smul a x) := by
  apply h_neg_unique H
  rw [← H.smul_add, h_add_neg_cancel, h_smul_zero]

private theorem h_neg_one_smul (H : ComplexHilbert) (x : H.Carrier) :
    H.smul (Cpx.neg Cpx.one) x = H.neg x := by
  rw [h_neg_smul, H.one_smul]

private theorem h_sub_self (H : ComplexHilbert) (x : H.Carrier) : H.sub x x = H.zero :=
  h_add_neg_cancel H x

private theorem h_sub_eq_zero_iff (H : ComplexHilbert) (x y : H.Carrier) :
    H.sub x y = H.zero ↔ x = y := by
  constructor
  · intro h
    have h1 : H.add (H.sub x y) y = H.add H.zero y := by rw [h]
    simp only [ComplexHilbert.sub] at h1
    rw [H.add_assoc, H.neg_add_cancel, h_add_zero, H.zero_add] at h1
    exact h1
  · intro h; subst h; exact h_sub_self H x

private theorem h_neg_sub (H : ComplexHilbert) (x y : H.Carrier) :
    H.neg (H.sub x y) = H.sub y x := by
  simp only [ComplexHilbert.sub, h_neg_add, h_neg_neg, H.add_comm]

private theorem h_sub_add_cancel (H : ComplexHilbert) (x y : H.Carrier) :
    H.add y (H.sub x y) = x := by
  simp only [ComplexHilbert.sub]
  rw [H.add_comm x (H.neg y), ← H.add_assoc, h_add_neg_cancel, H.zero_add]

private theorem h_smul_sub (H : ComplexHilbert) (a : Cpx) (x y : H.Carrier) :
    H.smul a (H.sub x y) = H.sub (H.smul a x) (H.smul a y) := by
  simp only [ComplexHilbert.sub, H.smul_add, h_smul_neg]

private theorem h_inner_add_right (H : ComplexHilbert) (x y z : H.Carrier) :
    H.inner x (H.add y z) = Cpx.add (H.inner x y) (H.inner x z) := by
  rw [H.inner_conj_symm (H.add y z) x, H.inner_add_left, cpx_conj_add,
      ← H.inner_conj_symm, ← H.inner_conj_symm]

private theorem h_inner_smul_right (H : ComplexHilbert) (a : Cpx) (x y : H.Carrier) :
    H.inner x (H.smul a y) = Cpx.mul (Cpx.conj a) (H.inner x y) := by
  rw [H.inner_conj_symm (H.smul a y) x, H.inner_smul_left, cpx_conj_mul,
      ← H.inner_conj_symm]

private theorem h_inner_zero_left (H : ComplexHilbert) (x : H.Carrier) :
    H.inner H.zero x = Cpx.zero := by
  rw [← h_zero_smul H H.zero, H.inner_smul_left, cpx_zero_mul]

private theorem h_inner_zero_right (H : ComplexHilbert) (x : H.Carrier) :
    H.inner x H.zero = Cpx.zero := by
  rw [H.inner_conj_symm, h_inner_zero_left, cpx_conj_zero]

private theorem h_inner_neg_left (H : ComplexHilbert) (x y : H.Carrier) :
    H.inner (H.neg x) y = Cpx.neg (H.inner x y) := by
  rw [← h_neg_one_smul H x, H.inner_smul_left, cpx_mul_neg_one_left]

private theorem h_inner_neg_right (H : ComplexHilbert) (x y : H.Carrier) :
    H.inner x (H.neg y) = Cpx.neg (H.inner x y) := by
  rw [H.inner_conj_symm (H.neg y) x, h_inner_neg_left, cpx_conj_neg, ← H.inner_conj_symm]

private theorem h_inner_sub_left (H : ComplexHilbert) (x y z : H.Carrier) :
    H.inner (H.sub x y) z = Cpx.add (H.inner x z) (Cpx.neg (H.inner y z)) := by
  simp only [ComplexHilbert.sub, H.inner_add_left, h_inner_neg_left]

private theorem h_normSq_nonneg (H : ComplexHilbert) (x : H.Carrier) : 0 ≤ H.normSq x :=
  H.inner_self_re_nonneg x

private theorem h_normSq_zero (H : ComplexHilbert) : H.normSq H.zero = 0 := by
  simp only [ComplexHilbert.normSq, h_inner_zero_left, Cpx.zero]

private theorem h_normSq_eq_zero_iff (H : ComplexHilbert) (x : H.Carrier) :
    H.normSq x = 0 ↔ x = H.zero :=
  H.inner_self_eq_zero_iff x

private theorem h_normSq_neg (H : ComplexHilbert) (x : H.Carrier) :
    H.normSq (H.neg x) = H.normSq x := by
  simp only [ComplexHilbert.normSq, h_inner_neg_left, h_inner_neg_right, Cpx.neg, neg_neg]

private theorem h_normSq_sub_comm (H : ComplexHilbert) (x y : H.Carrier) :
    H.normSq (H.sub x y) = H.normSq (H.sub y x) := by
  rw [← h_neg_sub H x y, h_normSq_neg]

private theorem h_normSq_smul (H : ComplexHilbert) (a : Cpx) (x : H.Carrier) :
    H.normSq (H.smul a x) = (a.re * a.re + a.im * a.im) * H.normSq x := by
  simp only [ComplexHilbert.normSq, H.inner_smul_left, h_inner_smul_right,
             Cpx.mul, Cpx.conj, H.inner_self_im_zero]
  ring

private theorem h_normSq_add (H : ComplexHilbert) (x y : H.Carrier) :
    H.normSq (H.add x y) = H.normSq x + 2 * (H.inner x y).re + H.normSq y := by
  have hsym : (H.inner y x).re = (H.inner x y).re := by
    rw [H.inner_conj_symm]; rfl
  simp only [ComplexHilbert.normSq, H.inner_add_left, h_inner_add_right, Cpx.add]
  rw [hsym]
  ring

private theorem h_normSq_sub (H : ComplexHilbert) (x y : H.Carrier) :
    H.normSq (H.sub x y) = H.normSq x - 2 * (H.inner x y).re + H.normSq y := by
  simp only [ComplexHilbert.sub]
  rw [h_normSq_add, h_normSq_neg, h_inner_neg_right]
  simp only [Cpx.neg]
  ring

private theorem h_parallelogram (H : ComplexHilbert) (x y : H.Carrier) :
    H.normSq (H.add x y) + H.normSq (H.sub x y) = 2 * H.normSq x + 2 * H.normSq y := by
  rw [h_normSq_add, h_normSq_sub]
  ring

private theorem h_normSq_add_le_two (H : ComplexHilbert) (x y : H.Carrier) :
    H.normSq (H.add x y) ≤ 2 * H.normSq x + 2 * H.normSq y := by
  have h1 := h_parallelogram H x y
  have h2 := h_normSq_nonneg H (H.sub x y)
  linarith

private theorem h_normSq_sub_le_two (H : ComplexHilbert) (x y z : H.Carrier) :
    H.normSq (H.sub x z) ≤ 2 * H.normSq (H.sub x y) + 2 * H.normSq (H.sub y z) := by
  have hdecomp : H.sub x z = H.add (H.sub x y) (H.sub y z) := by
    simp only [ComplexHilbert.sub]
    rw [H.add_assoc, ← H.add_assoc (H.neg y), H.neg_add_cancel, H.zero_add]
  rw [hdecomp]
  exact h_normSq_add_le_two H (H.sub x y) (H.sub y z)

private theorem h_cauchy_schwarz (H : ComplexHilbert) (x y : H.Carrier) :
    (H.inner x y).re * (H.inner x y).re + (H.inner x y).im * (H.inner x y).im ≤
      H.normSq x * H.normSq y := by
  by_cases hy : y = H.zero
  · subst hy
    rw [h_inner_zero_right, h_normSq_zero]
    simp [Cpx.zero]
  · have hypos : 0 < H.normSq y := by
      have hge := h_normSq_nonneg H y
      have hne : H.normSq y ≠ 0 := by
        intro h0
        exact hy ((h_normSq_eq_zero_iff H y).mp h0)
      exact lt_of_le_of_ne hge (Ne.symm hne)
    let c : Cpx := ⟨H.normSq y, 0⟩
    let d : Cpx := H.inner x y
    let v : H.Carrier := H.sub (H.smul c x) (H.smul d y)
    have hv : 0 ≤ H.normSq v := h_normSq_nonneg H v
    have hexp : H.normSq v =
        H.normSq y * (H.normSq x * H.normSq y -
          ((H.inner x y).re * (H.inner x y).re + (H.inner x y).im * (H.inner x y).im)) := by
      dsimp only [v]
      rw [h_normSq_sub, h_normSq_smul, h_normSq_smul, H.inner_smul_left, h_inner_smul_right]
      simp only [c, d, Cpx.mul, Cpx.conj]
      ring
    rw [hexp] at hv
    have hnonneg : 0 ≤ H.normSq x * H.normSq y -
        ((H.inner x y).re * (H.inner x y).re + (H.inner x y).im * (H.inner x y).im) :=
      nonneg_of_mul_nonneg_right hv hypos
    linarith

private theorem h_convergesTo_unique (H : ComplexHilbert) {u : Nat → H.Carrier}
    {x y : H.Carrier} (hx : ConvergesTo H u x) (hy : ConvergesTo H u y) : x = y := by
  have hle : H.normSq (H.sub x y) ≤ 0 := by
    by_contra hlt
    push Not at hlt
    have heps : 0 < H.normSq (H.sub x y) / 4 := by linarith
    obtain ⟨N₁, hN₁⟩ := hx (H.normSq (H.sub x y) / 4) heps
    obtain ⟨N₂, hN₂⟩ := hy (H.normSq (H.sub x y) / 4) heps
    let n := max N₁ N₂
    have h1 : H.normSq (H.sub x (u n)) < H.normSq (H.sub x y) / 4 := by
      rw [h_normSq_sub_comm]
      exact hN₁ n (Nat.le_max_left N₁ N₂)
    have h2 : H.normSq (H.sub (u n) y) < H.normSq (H.sub x y) / 4 :=
      hN₂ n (Nat.le_max_right N₁ N₂)
    have htri := h_normSq_sub_le_two H x (u n) y
    linarith
  have h0 : H.normSq (H.sub x y) = 0 := le_antisymm hle (h_normSq_nonneg H _)
  exact (h_sub_eq_zero_iff H x y).mp ((h_normSq_eq_zero_iff H _).mp h0)

private theorem h_convergesTo_cauchy (H : ComplexHilbert) {u : Nat → H.Carrier} {x : H.Carrier}
    (hx : ConvergesTo H u x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      H.normSq (H.sub (u m) (u n)) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / 4) (by linarith)
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := hN m hm
  have h2 : H.normSq (H.sub x (u n)) < ε / 4 := by
    rw [h_normSq_sub_comm]; exact hN n hn
  have htri := h_normSq_sub_le_two H (u m) x (u n)
  linarith

private theorem h_isClosed_orthComplement (H : ComplexHilbert) (S : H.Carrier → Prop) :
    IsClosed H (OrthComplement H S) := by
  intro u x hu hconv s hs
  have hzero : (H.inner x s).re * (H.inner x s).re + (H.inner x s).im * (H.inner x s).im ≤ 0 := by
    by_contra hpos
    push Not at hpos
    by_cases hs0 : H.normSq s = 0
    · have hs' : s = H.zero := (h_normSq_eq_zero_iff H s).mp hs0
      subst hs'
      rw [h_inner_zero_right] at hpos
      simp [Cpx.zero] at hpos
    · have hspos : 0 < H.normSq s := lt_of_le_of_ne (h_normSq_nonneg H s) (Ne.symm hs0)
      let δ := ((H.inner x s).re * (H.inner x s).re + (H.inner x s).im * (H.inner x s).im) /
        (2 * H.normSq s)
      have hδ : 0 < δ := div_pos hpos (by linarith)
      obtain ⟨N, hN⟩ := hconv δ hδ
      have hsub : H.inner (H.sub (u N) x) s = Cpx.neg (H.inner x s) := by
        rw [h_inner_sub_left, hu N s hs, cpx_zero_add]
      have hcs := h_cauchy_schwarz H (H.sub (u N) x) s
      rw [hsub] at hcs
      simp only [Cpx.neg, neg_mul, mul_neg, neg_neg] at hcs
      have hlt : H.normSq (H.sub (u N) x) * H.normSq s < δ * H.normSq s :=
        mul_lt_mul_of_pos_right (hN N (le_refl N)) hspos
      have hδmul : δ * H.normSq s =
          ((H.inner x s).re * (H.inner x s).re + (H.inner x s).im * (H.inner x s).im) / 2 := by
        dsimp only [δ]
        field_simp [ne_of_gt hspos]
      linarith
  have hre0 : (H.inner x s).re = 0 := by
    have h1 : 0 ≤ (H.inner x s).re * (H.inner x s).re := mul_self_nonneg _
    have h2 : 0 ≤ (H.inner x s).im * (H.inner x s).im := mul_self_nonneg _
    exact mul_self_eq_zero.mp (by linarith)
  have him0 : (H.inner x s).im = 0 := by
    have h1 : 0 ≤ (H.inner x s).re * (H.inner x s).re := mul_self_nonneg _
    have h2 : 0 ≤ (H.inner x s).im * (H.inner x s).im := mul_self_nonneg _
    exact mul_self_eq_zero.mp (by linarith)
  exact cpx_ext hre0 him0

private theorem h_polarization_re (H : ComplexHilbert) (x y : H.Carrier) :
    2 * (H.inner x y).re = H.normSq (H.add x y) - H.normSq x - H.normSq y := by
  rw [h_normSq_add]; ring

private theorem h_polarization_im (H : ComplexHilbert) (x y : H.Carrier) :
    2 * (H.inner x y).im =
      H.normSq (H.add x (H.smul ⟨0, 1⟩ y)) - H.normSq x - H.normSq y := by
  have hsmul : H.normSq (H.smul ⟨0, 1⟩ y) = H.normSq y := by
    rw [h_normSq_smul]; ring
  rw [h_normSq_add, hsmul, h_inner_smul_right]
  simp only [Cpx.mul, Cpx.conj]
  ring

private theorem h_hilbert_orth_decomp (H : ComplexHilbert) (K : H.Carrier → Prop)
    (hK0 : K H.zero)
    (hKadd : ∀ a b, K a → K b → K (H.add a b))
    (hKsmul : ∀ c a, K a → K (H.smul c a))
    (hKclosed : IsClosed H K)
    (v : H.Carrier) :
    ∃ w c : H.Carrier, K w ∧ OrthComplement H K c ∧ v = H.add w c := by
  let D : Set ℝ := { r : ℝ | ∃ w : H.Carrier, K w ∧ r = H.normSq (H.sub v w) }
  have hDne : D.Nonempty := ⟨H.normSq (H.sub v H.zero), H.zero, hK0, rfl⟩
  have hDbdd : BddBelow D := by
    refine ⟨0, ?_⟩
    rintro r ⟨w, _, rfl⟩
    exact h_normSq_nonneg H _
  obtain ⟨d, hd⟩ := Real.exists_isGLB hDne hDbdd
  have hstep : ∀ n : Nat, ∃ w : H.Carrier, K w ∧
      H.normSq (H.sub v w) < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnotlb : ¬ (d + 1 / ((n : ℝ) + 1) ∈ lowerBounds D) := by
      intro hlb
      have hle := hd.2 hlb
      linarith
    simp only [lowerBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotlb
    obtain ⟨r, ⟨w, hw, rfl⟩, hlt⟩ := hnotlb
    exact ⟨w, hw, hlt⟩
  choose u huK huDist using hstep
  have hCauchy : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      (H.inner (H.add (u m) (H.neg (u n))) (H.add (u m) (H.neg (u n)))).re < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hN_le_m : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hN_le_n : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1m : 1 / ((m : ℝ) + 1) < ε / 4 := by
      rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
      have h4 : 4 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith
      nlinarith
    have h1n : 1 / ((n : ℝ) + 1) < ε / 4 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
      have h4 : 4 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith
      nlinarith
    let x := H.sub v (u m)
    let y := H.sub v (u n)
    have hmidK : K (H.smul Cpx.half (H.add (u m) (u n))) :=
      hKsmul Cpx.half _ (hKadd _ _ (huK m) (huK n))
    have hadd_eq : H.add x y = H.smul ⟨2, 0⟩ (H.sub v (H.smul Cpx.half (H.add (u m) (u n)))) := by
      have htwo : Cpx.add Cpx.one Cpx.one = ⟨2, 0⟩ := by
        apply cpx_ext <;> simp only [Cpx.add, Cpx.one] <;> norm_num
      have htwo_half : Cpx.mul ⟨2, 0⟩ Cpx.half = Cpx.one := by
        apply cpx_ext <;> simp only [Cpx.mul, Cpx.half, Cpx.one] <;> norm_num
      rw [h_smul_sub, ← H.mul_smul, htwo_half, H.one_smul, ← htwo, H.add_smul, H.one_smul]
      simp only [x, y, ComplexHilbert.sub, h_neg_add]
      rw [H.add_assoc, ← H.add_assoc (H.neg (u m)) v, H.add_comm (H.neg (u m)) v,
          H.add_assoc v (H.neg (u m)), ← H.add_assoc]
    have hsub_eq : H.sub x y = H.sub (u n) (u m) := by
      simp only [x, y, ComplexHilbert.sub, h_neg_add, h_neg_neg]
      calc
        H.add (H.add v (H.neg (u m))) (H.add (H.neg v) (u n))
          = H.add (H.add v (H.neg v)) (H.add (H.neg (u m)) (u n)) := by
              rw [H.add_assoc, ← H.add_assoc (H.neg (u m)), H.add_comm (H.neg (u m)) (H.neg v),
                  H.add_assoc (H.neg v), ← H.add_assoc]
        _ = H.add (u n) (H.neg (u m)) := by
              rw [h_add_neg_cancel, H.zero_add, H.add_comm]
    have hmid_ge : d ≤ H.normSq (H.sub v (H.smul Cpx.half (H.add (u m) (u n)))) :=
      hd.1 ⟨H.smul Cpx.half (H.add (u m) (u n)), hmidK, rfl⟩
    have hnorm_add : H.normSq (H.add x y) =
        4 * H.normSq (H.sub v (H.smul Cpx.half (H.add (u m) (u n)))) := by
      rw [hadd_eq, h_normSq_smul]; ring
    have hpar := h_parallelogram H x y
    rw [hnorm_add, hsub_eq, h_normSq_sub_comm H (u n) (u m)] at hpar
    have hum := huDist m
    have hun := huDist n
    change H.normSq (H.sub (u m) (u n)) < ε
    linarith
  obtain ⟨w, hwConv⟩ := H.complete u hCauchy
  have hwK : K w := hKclosed u w huK hwConv
  have hwMin : ∀ k : H.Carrier, K k → H.normSq (H.sub v w) ≤ H.normSq (H.sub v k) := by
    have hle_d : H.normSq (H.sub v w) ≤ d := by
      by_contra hgt
      push Not at hgt
      let gap := H.normSq (H.sub v w) - d
      have hbound : ∀ δ > 0, H.normSq (H.sub v w) ≤ d + δ := by
        intro δ hδ
        let M := d + 1
        have hM : 0 < M := by
          have hd0 : 0 ≤ d := hd.2 (by rintro r ⟨w', _, rfl⟩; exact h_normSq_nonneg H _)
          linarith
        let η := min (δ / 3) ((δ / 6) * (δ / 6) / M)
        have hη : 0 < η := lt_min (by linarith) (div_pos (mul_pos (by linarith) (by linarith)) hM)
        obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / min (δ / 3) 1)
        obtain ⟨K₂, hK₂⟩ := hwConv η hη
        let m := max K₁ K₂
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hminpos : 0 < min (δ / 3) 1 := lt_min (by linarith) (by norm_num)
        have h1m : 1 / ((m : ℝ) + 1) < min (δ / 3) 1 := by
          rw [div_lt_iff₀ hm_pos]
          have hK1m : (K₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_max_left K₁ K₂)
          have h1 : 1 < min (δ / 3) 1 * (K₁ : ℝ) := by
            have := (div_lt_iff₀ hminpos).mp hK₁
            linarith
          nlinarith
        have hum_lt : H.normSq (H.sub v (u m)) < d + min (δ / 3) 1 := by
          have := huDist m; linarith
        have hum_le_M : H.normSq (H.sub v (u m)) ≤ M := by
          have := min_le_right (δ / 3) 1; linarith
        have huw_lt : H.normSq (H.sub (u m) w) < η := hK₂ m (Nat.le_max_right K₁ K₂)
        have hdec : H.sub v w = H.add (H.sub v (u m)) (H.sub (u m) w) := by
          simp only [ComplexHilbert.sub]
          rw [H.add_assoc, ← H.add_assoc (H.neg (u m)), H.neg_add_cancel, H.zero_add]
        have hexp : H.normSq (H.sub v w) =
            H.normSq (H.sub v (u m)) +
            2 * (H.inner (H.sub v (u m)) (H.sub (u m) w)).re +
            H.normSq (H.sub (u m) w) := by
          rw [hdec, h_normSq_add]
        have hcs' := h_cauchy_schwarz H (H.sub v (u m)) (H.sub (u m) w)
        have him2' : 0 ≤ (H.inner (H.sub v (u m)) (H.sub (u m) w)).im *
            (H.inner (H.sub v (u m)) (H.sub (u m) w)).im := mul_self_nonneg _
        have hre2 : (H.inner (H.sub v (u m)) (H.sub (u m) w)).re *
            (H.inner (H.sub v (u m)) (H.sub (u m) w)).re ≤ (δ / 6) * (δ / 6) := by
          have hη2 : η ≤ (δ / 6) * (δ / 6) / M := min_le_right _ _
          have hprod : H.normSq (H.sub v (u m)) * H.normSq (H.sub (u m) w) ≤ M * η := by
            have h1 := h_normSq_nonneg H (H.sub v (u m))
            have h2 := h_normSq_nonneg H (H.sub (u m) w)
            nlinarith
          have hMη : M * η ≤ (δ / 6) * (δ / 6) := by
            have := mul_le_mul_of_nonneg_left hη2 (le_of_lt hM)
            rwa [mul_div_cancel₀ _ (ne_of_gt hM)] at this
          linarith
        have hre_le : (H.inner (H.sub v (u m)) (H.sub (u m) w)).re ≤ δ / 6 := by
          by_contra hcontra
          push Not at hcontra
          have : (δ / 6) * (δ / 6) <
              (H.inner (H.sub v (u m)) (H.sub (u m) w)).re *
              (H.inner (H.sub v (u m)) (H.sub (u m) w)).re := by
            nlinarith
          linarith
        have hη1 : η ≤ δ / 3 := min_le_left _ _
        have hmin1 : min (δ / 3) 1 ≤ δ / 3 := min_le_left _ _
        linarith
      have hbad := hbound (gap / 2) (by linarith)
      linarith
    intro k hk
    have hdle : d ≤ H.normSq (H.sub v k) := hd.1 ⟨k, hk, rfl⟩
    linarith
  refine ⟨w, H.sub v w, hwK, ?_, (h_sub_add_cancel H v w).symm⟩
  intro k hk
  let z := H.inner (H.sub v w) k
  have hz_sq : z.re * z.re + z.im * z.im = 0 := by
    by_contra hne
    have hge : 0 ≤ z.re * z.re + z.im * z.im :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hpos : 0 < z.re * z.re + z.im * z.im := lt_of_le_of_ne hge (Ne.symm hne)
    let s : ℝ := 1 / (H.normSq k + 1)
    have hspos : 0 < s := by
      have hk0 := h_normSq_nonneg H k
      positivity
    let t : Cpx := ⟨s * z.re, s * z.im⟩
    have hwk : K (H.add w (H.smul t k)) := hKadd w _ hwK (hKsmul t k hk)
    have hmin := hwMin (H.add w (H.smul t k)) hwk
    have hsub_eq : H.sub v (H.add w (H.smul t k)) = H.sub (H.sub v w) (H.smul t k) := by
      simp only [ComplexHilbert.sub, h_neg_add, H.add_assoc]
    rw [hsub_eq] at hmin
    rw [h_normSq_sub H (H.sub v w) (H.smul t k), h_normSq_smul, h_inner_smul_right] at hmin
    have hre_inner : (Cpx.mul (Cpx.conj t) z).re = s * (z.re * z.re + z.im * z.im) := by
      simp only [t, Cpx.mul, Cpx.conj]; ring
    have ht_norm : t.re * t.re + t.im * t.im = s * s * (z.re * z.re + z.im * z.im) := by
      simp only [t]; ring
    change H.normSq (H.sub v w) ≤
      H.normSq (H.sub v w) - 2 * (Cpx.mul (Cpx.conj t) z).re +
        (t.re * t.re + t.im * t.im) * H.normSq k at hmin
    rw [hre_inner, ht_norm] at hmin
    have hs_mul : s * H.normSq k < 1 := by
      dsimp only [s]
      have hk1 : 0 < H.normSq k + 1 := by linarith [h_normSq_nonneg H k]
      rw [div_mul_eq_mul_div, one_mul, div_lt_one hk1]
      linarith
    have hstrict : s * s * (z.re * z.re + z.im * z.im) * H.normSq k <
        2 * (s * (z.re * z.re + z.im * z.im)) := by
      have hprod_pos : 0 < s * (z.re * z.re + z.im * z.im) := mul_pos hspos hpos
      have : s * H.normSq k < 2 := by linarith
      nlinarith
    linarith
  have hre0 : z.re = 0 := by
    have h1 : 0 ≤ z.re * z.re := mul_self_nonneg _
    have h2 : 0 ≤ z.im * z.im := mul_self_nonneg _
    exact mul_self_eq_zero.mp (by linarith)
  have him0 : z.im = 0 := by
    have h1 : 0 ≤ z.re * z.re := mul_self_nonneg _
    have h2 : 0 ≤ z.im * z.im := mul_self_nonneg _
    exact mul_self_eq_zero.mp (by linarith)
  exact cpx_ext hre0 him0

/-! ## Section 3: Direct integral symmetrization projection (Part 1) -/

private theorem j_involution {G : Type} (S : DirectIntegralSystem G) (h : S.Ltilde.Carrier) :
    S.J (S.J h) = h := by
  apply S.eval_inj
  intro y
  rw [S.eval_J, S.eval_J, S.negI_negI, S.M_involution]

private theorem inL_iff_j_fix {G : Type} (S : DirectIntegralSystem G) (a : S.Ltilde.Carrier) :
    InL S a ↔ S.J a = a := by
  constructor
  · intro ha
    apply S.eval_inj
    intro y
    rw [S.eval_J, ha (S.negI y), S.negI_negI]
  · intro hfix y
    have h1 := congrArg (fun x => S.eval x (S.negI y)) hfix
    rw [S.eval_J, S.negI_negI] at h1
    exact h1

private theorem j_self_adjoint {G : Type} (S : DirectIntegralSystem G)
    (h₁ h₂ : S.Ltilde.Carrier) :
    S.Ltilde.inner (S.J h₁) h₂ = S.Ltilde.inner h₁ (S.J h₂) := by
  calc
    S.Ltilde.inner (S.J h₁) h₂
      = S.Ltilde.inner (S.J (S.J h₁)) (S.J h₂) := (S.J_inner (S.J h₁) h₂).symm
    _ = S.Ltilde.inner h₁ (S.J h₂) := by rw [j_involution]

private theorem j_neg {G : Type} (S : DirectIntegralSystem G) (h : S.Ltilde.Carrier) :
    S.J (S.Ltilde.neg h) = S.Ltilde.neg (S.J h) := by
  rw [← h_neg_one_smul S.Ltilde h, S.J_smul, h_neg_one_smul]

private theorem j_sub {G : Type} (S : DirectIntegralSystem G) (h₁ h₂ : S.Ltilde.Carrier) :
    S.J (S.Ltilde.sub h₁ h₂) = S.Ltilde.sub (S.J h₁) (S.J h₂) := by
  simp only [ComplexHilbert.sub, S.J_add, j_neg]

private theorem symmetrize_inL {G : Type} (S : DirectIntegralSystem G) (h : S.Ltilde.Carrier) :
    InL S (symmetrize S h) := by
  rw [inL_iff_j_fix]
  simp only [symmetrize]
  rw [S.J_smul, S.J_add, j_involution, S.Ltilde.add_comm]

private theorem symmetrize_fix {G : Type} (S : DirectIntegralSystem G) (a : S.Ltilde.Carrier)
    (ha : InL S a) : symmetrize S a = a := by
  have hfix : S.J a = a := (inL_iff_j_fix S a).mp ha
  simp only [symmetrize, hfix]
  rw [S.Ltilde.smul_add, ← S.Ltilde.add_smul, cpx_half_add_half, S.Ltilde.one_smul]

private theorem symmetrize_idemp {G : Type} (S : DirectIntegralSystem G) (h : S.Ltilde.Carrier) :
    symmetrize S (symmetrize S h) = symmetrize S h :=
  symmetrize_fix S (symmetrize S h) (symmetrize_inL S h)

private theorem symmetrize_self_adjoint {G : Type} (S : DirectIntegralSystem G)
    (h₁ h₂ : S.Ltilde.Carrier) :
    S.Ltilde.inner (symmetrize S h₁) h₂ = S.Ltilde.inner h₁ (symmetrize S h₂) := by
  simp only [symmetrize]
  rw [S.Ltilde.inner_smul_left, S.Ltilde.inner_add_left,
      h_inner_smul_right, h_inner_add_right, cpx_conj_half, j_self_adjoint]

private theorem symmetrize_contractive {G : Type} (S : DirectIntegralSystem G)
    (h : S.Ltilde.Carrier) :
    S.Ltilde.normSq (symmetrize S h) ≤ S.Ltilde.normSq h := by
  simp only [symmetrize]
  rw [h_normSq_smul]
  have hhalf : Cpx.half.re * Cpx.half.re + Cpx.half.im * Cpx.half.im = 1 / 4 := by
    simp only [Cpx.half]; ring
  rw [hhalf]
  have htri := h_normSq_add_le_two S.Ltilde h (S.J h)
  have hj : S.Ltilde.normSq (S.J h) = S.Ltilde.normSq h := by
    simp only [ComplexHilbert.normSq, S.J_inner]
  rw [hj] at htri
  linarith

private theorem symmetrize_equivariant {G : Type} (S : DirectIntegralSystem G)
    (g : G) (h : S.Ltilde.Carrier) :
    symmetrize S (S.rep.act g h) = S.rep.act g (symmetrize S h) := by
  simp only [symmetrize]
  rw [S.rep.act_smul, S.rep.act_add, S.J_equivariant]

private theorem symmetrize_sub {G : Type} (S : DirectIntegralSystem G)
    (h₁ h₂ : S.Ltilde.Carrier) :
    symmetrize S (S.Ltilde.sub h₁ h₂) = S.Ltilde.sub (symmetrize S h₁) (symmetrize S h₂) := by
  simp only [symmetrize, ComplexHilbert.sub, S.J_add, j_neg, S.Ltilde.smul_add, h_smul_neg,
             h_neg_add]
  rw [S.Ltilde.add_assoc, ← S.Ltilde.add_assoc (S.Ltilde.neg (S.Ltilde.smul Cpx.half h₂)),
      S.Ltilde.add_comm (S.Ltilde.neg (S.Ltilde.smul Cpx.half h₂)),
      S.Ltilde.add_assoc (S.Ltilde.smul Cpx.half (S.J h₁)), ← S.Ltilde.add_assoc]

private theorem isClosed_inL {G : Type} (S : DirectIntegralSystem G) :
    IsClosed S.Ltilde (InL S) := by
  intro u x hu hconv
  rw [inL_iff_j_fix]
  have hconvJ : ConvergesTo S.Ltilde u (S.J x) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hfix : S.J (u n) = u n := (inL_iff_j_fix S (u n)).mp (hu n)
    have hnorm : S.Ltilde.normSq (S.Ltilde.sub (u n) (S.J x)) =
        S.Ltilde.normSq (S.Ltilde.sub (u n) x) := by
      calc
        S.Ltilde.normSq (S.Ltilde.sub (u n) (S.J x))
          = S.Ltilde.normSq (S.Ltilde.sub (S.J (u n)) (S.J x)) := by rw [hfix]
        _ = S.Ltilde.normSq (S.J (S.Ltilde.sub (u n) x)) := by rw [j_sub]
        _ = S.Ltilde.normSq (S.Ltilde.sub (u n) x) := by
            simp only [ComplexHilbert.normSq, S.J_inner]
    rw [hnorm]
    exact hN n hn
  exact (h_convergesTo_unique S.Ltilde hconv hconvJ).symm

/-! ## Section 4: Density of `im(Phi)` in `InL` (Part 2) -/

private theorem rangePhi_dense_inL {G : Type} (S : GelbartJacquetSetup G)
    (a : S.Ltilde.Carrier) (ha : InL S.toDirectIntegralSystem a) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : S.Vperp.Carrier, S.Ltilde.normSq (S.Ltilde.sub a (S.Phi F)) < ε := by
  obtain ⟨h, hh, hdist⟩ := S.mellin_dense a ε hε
  obtain ⟨F, hF⟩ := S.pseudo_eisenstein_formula h hh
  refine ⟨F, ?_⟩
  rw [hF, ← symmetrize_fix S.toDirectIntegralSystem a ha, ← symmetrize_sub]
  exact lt_of_le_of_lt (symmetrize_contractive S.toDirectIntegralSystem (S.Ltilde.sub a h)) hdist

private theorem rangePhi_orth_trivial {G : Type} (S : GelbartJacquetSetup G)
    (a : S.Ltilde.Carrier) (ha : InL S.toDirectIntegralSystem a)
    (horth : OrthComplement S.Ltilde (InRangePhi S) a) :
    a = S.Ltilde.zero := by
  have hle : S.Ltilde.normSq a ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨F, hF⟩ := rangePhi_dense_inL S a ha (S.Ltilde.normSq a) hpos
    have hinner : S.Ltilde.inner a (S.Phi F) = Cpx.zero := horth (S.Phi F) ⟨F, rfl⟩
    rw [h_normSq_sub, hinner] at hF
    simp only [Cpx.zero] at hF
    have hnn := h_normSq_nonneg S.Ltilde (S.Phi F)
    linarith
  exact (h_normSq_eq_zero_iff S.Ltilde a).mp (le_antisymm hle (h_normSq_nonneg S.Ltilde a))

/-! ## Section 5: Closedness, surjectivity, and unitary G-isomorphism (Part 3) -/

private theorem phi_zero {G : Type} (S : GelbartJacquetSetup G) :
    S.Phi S.Vperp.zero = S.Ltilde.zero := by
  rw [← h_zero_smul S.Vperp S.Vperp.zero, S.Phi_smul, h_zero_smul]

private theorem phi_neg {G : Type} (S : GelbartJacquetSetup G) (v : S.Vperp.Carrier) :
    S.Phi (S.Vperp.neg v) = S.Ltilde.neg (S.Phi v) := by
  rw [← h_neg_one_smul S.Vperp v, S.Phi_smul, h_neg_one_smul]

private theorem phi_sub {G : Type} (S : GelbartJacquetSetup G) (u v : S.Vperp.Carrier) :
    S.Phi (S.Vperp.sub u v) = S.Ltilde.sub (S.Phi u) (S.Phi v) := by
  simp only [ComplexHilbert.sub, S.Phi_add, phi_neg]

private theorem vsp_closed {G : Type} (S : GelbartJacquetSetup G) :
    IsClosed S.Vperp (Vsp S) := by
  intro u x hu hconv
  obtain ⟨C, hC0, hC⟩ := S.Phi_bounded
  have hle : S.Ltilde.normSq (S.Phi x) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := hconv (S.Ltilde.normSq (S.Phi x) / (C + 1)) (div_pos hpos hC1)
    have hsub : S.Phi (S.Vperp.sub (u N) x) = S.Ltilde.neg (S.Phi x) := by
      rw [phi_sub, hu N]
      simp only [ComplexHilbert.sub, S.Ltilde.zero_add]
    have h1 := hC (S.Vperp.sub (u N) x)
    rw [hsub, h_normSq_neg] at h1
    have h2 : C * S.Vperp.normSq (S.Vperp.sub (u N) x) ≤
        (C + 1) * S.Vperp.normSq (S.Vperp.sub (u N) x) := by
      nlinarith [h_normSq_nonneg S.Vperp (S.Vperp.sub (u N) x)]
    have h3 : (C + 1) * S.Vperp.normSq (S.Vperp.sub (u N) x) < S.Ltilde.normSq (S.Phi x) := by
      have := mul_lt_mul_of_pos_left (hN N (le_refl N)) hC1
      rwa [mul_div_cancel₀ _ (ne_of_gt hC1)] at this
    linarith
  exact (h_normSq_eq_zero_iff S.Ltilde _).mp (le_antisymm hle (h_normSq_nonneg S.Ltilde _))

private theorem vperp_decomp {G : Type} (S : GelbartJacquetSetup G) (v : S.Vperp.Carrier) :
    ∃ w c : S.Vperp.Carrier, Vsp S w ∧ Vcont S c ∧ v = S.Vperp.add w c := by
  apply h_hilbert_orth_decomp S.Vperp (Vsp S)
  · exact phi_zero S
  · intro a b ha hb
    simp only [Vsp] at ha hb ⊢
    rw [S.Phi_add, ha, hb, S.Ltilde.zero_add]
  · intro c a ha
    simp only [Vsp] at ha ⊢
    rw [S.Phi_smul, ha, h_smul_zero]
  · exact vsp_closed S

private theorem vcont_add {G : Type} (S : GelbartJacquetSetup G) {u v : S.Vperp.Carrier}
    (hu : Vcont S u) (hv : Vcont S v) : Vcont S (S.Vperp.add u v) := by
  intro w hw
  rw [S.Vperp.inner_add_left, hu w hw, hv w hw, cpx_zero_add]

private theorem vcont_smul {G : Type} (S : GelbartJacquetSetup G) (c : Cpx) {v : S.Vperp.Carrier}
    (hv : Vcont S v) : Vcont S (S.Vperp.smul c v) := by
  intro w hw
  rw [S.Vperp.inner_smul_left, hv w hw, cpx_mul_zero]

private theorem vcont_sub {G : Type} (S : GelbartJacquetSetup G) {u v : S.Vperp.Carrier}
    (hu : Vcont S u) (hv : Vcont S v) : Vcont S (S.Vperp.sub u v) := by
  simp only [ComplexHilbert.sub]
  rw [← h_neg_one_smul S.Vperp v]
  exact vcont_add S hu (vcont_smul S (Cpx.neg Cpx.one) hv)

private theorem phi_convergesTo {G : Type} (S : GelbartJacquetSetup G)
    {u : Nat → S.Vperp.Carrier} {x : S.Vperp.Carrier} (hconv : ConvergesTo S.Vperp u x) :
    ConvergesTo S.Ltilde (fun n => S.Phi (u n)) (S.Phi x) := by
  obtain ⟨C, hC0, hC⟩ := S.Phi_bounded
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := hconv (ε / (C + 1)) (div_pos hε hC1)
  refine ⟨N, fun n hn => ?_⟩
  rw [← phi_sub]
  have h1 := hC (S.Vperp.sub (u n) x)
  have h2 : C * S.Vperp.normSq (S.Vperp.sub (u n) x) ≤
      (C + 1) * S.Vperp.normSq (S.Vperp.sub (u n) x) := by
    nlinarith [h_normSq_nonneg S.Vperp (S.Vperp.sub (u n) x)]
  have h3 : (C + 1) * S.Vperp.normSq (S.Vperp.sub (u n) x) < ε := by
    have := mul_lt_mul_of_pos_left (hN n hn) hC1
    rwa [mul_div_cancel₀ _ (ne_of_gt hC1)] at this
  linarith

private theorem limit_in_vcont_image {G : Type} (S : GelbartJacquetSetup G)
    (u : Nat → S.Vperp.Carrier) (a : S.Ltilde.Carrier)
    (hconv : ConvergesTo S.Ltilde (fun n => S.Phi (u n)) a) :
    ∃ c : S.Vperp.Carrier, Vcont S c ∧ S.Phi c = a := by
  have hdecomp : ∀ n, ∃ c : S.Vperp.Carrier, Vcont S c ∧ S.Phi c = S.Phi (u n) := by
    intro n
    obtain ⟨w, c, hw, hc, heq⟩ := vperp_decomp S (u n)
    refine ⟨c, hc, ?_⟩
    rw [heq, S.Phi_add, hw, S.Ltilde.zero_add]
  choose c hcV hcPhi using hdecomp
  have hconvC : ConvergesTo S.Ltilde (fun n => S.Phi (c n)) a := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hcPhi n]
    exact hN n hn
  have hCauchyPhi := h_convergesTo_cauchy S.Ltilde hconvC
  have hCauchyC : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      (S.Vperp.inner (S.Vperp.add (c m) (S.Vperp.neg (c n)))
        (S.Vperp.add (c m) (S.Vperp.neg (c n)))).re < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchyPhi ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    change S.Vperp.normSq (S.Vperp.sub (c m) (c n)) < ε
    rw [← S.Phi_isometry_on_Vcont (S.Vperp.sub (c m) (c n)) (vcont_sub S (hcV m) (hcV n)),
        phi_sub]
    exact hN m n hm hn
  obtain ⟨cLim, hcLimConv⟩ := S.Vperp.complete c hCauchyC
  have hcLimV : Vcont S cLim := h_isClosed_orthComplement S.Vperp (Vsp S) c cLim hcV hcLimConv
  have hPhiConv : ConvergesTo S.Ltilde (fun n => S.Phi (c n)) (S.Phi cLim) :=
    phi_convergesTo S hcLimConv
  exact ⟨cLim, hcLimV, h_convergesTo_unique S.Ltilde hPhiConv hconvC⟩

private theorem inRangePhi_closed {G : Type} (S : GelbartJacquetSetup G) :
    IsClosed S.Ltilde (InRangePhi S) := by
  intro u a hu hconv
  choose v hv using hu
  have hconvV : ConvergesTo S.Ltilde (fun n => S.Phi (v n)) a := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hv n]
    exact hN n hn
  obtain ⟨c, _, hcPhi⟩ := limit_in_vcont_image S v a hconvV
  exact ⟨c, hcPhi⟩

private theorem phi_surj_vcont {G : Type} (S : GelbartJacquetSetup G)
    (a : S.Ltilde.Carrier) (ha : InL S.toDirectIntegralSystem a) :
    ∃ v : S.Vperp.Carrier, Vcont S v ∧ S.Phi v = a := by
  have hseq : ∀ n : Nat, ∃ F : S.Vperp.Carrier,
      S.Ltilde.normSq (S.Ltilde.sub a (S.Phi F)) < 1 / ((n : ℝ) + 1) :=
    fun n => rangePhi_dense_inL S a ha (1 / ((n : ℝ) + 1)) (by positivity)
  choose F hF using hseq
  have hconv : ConvergesTo S.Ltilde (fun n => S.Phi (F n)) a := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [h_normSq_sub_comm]
    have hlt := hF n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1n : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1 : 1 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith
      nlinarith
    linarith
  exact limit_in_vcont_image S F a hconv

private theorem phi_inj_vcont {G : Type} (S : GelbartJacquetSetup G)
    {v₁ v₂ : S.Vperp.Carrier} (hv₁ : Vcont S v₁) (hv₂ : Vcont S v₂)
    (heq : S.Phi v₁ = S.Phi v₂) : v₁ = v₂ := by
  have hsub0 : S.Phi (S.Vperp.sub v₁ v₂) = S.Ltilde.zero := by
    rw [phi_sub, heq, h_sub_self]
  have hnorm : S.Vperp.normSq (S.Vperp.sub v₁ v₂) = 0 := by
    rw [← S.Phi_isometry_on_Vcont (S.Vperp.sub v₁ v₂) (vcont_sub S hv₁ hv₂),
        hsub0, h_normSq_zero]
  exact (h_sub_eq_zero_iff S.Vperp v₁ v₂).mp ((h_normSq_eq_zero_iff S.Vperp _).mp hnorm)

private theorem phi_inner_vcont {G : Type} (S : GelbartJacquetSetup G)
    {v₁ v₂ : S.Vperp.Carrier} (hv₁ : Vcont S v₁) (hv₂ : Vcont S v₂) :
    S.Ltilde.inner (S.Phi v₁) (S.Phi v₂) = S.Vperp.inner v₁ v₂ := by
  apply cpx_ext
  · have h1 := h_polarization_re S.Ltilde (S.Phi v₁) (S.Phi v₂)
    have h2 := h_polarization_re S.Vperp v₁ v₂
    rw [← S.Phi_add,
        S.Phi_isometry_on_Vcont _ (vcont_add S hv₁ hv₂),
        S.Phi_isometry_on_Vcont _ hv₁,
        S.Phi_isometry_on_Vcont _ hv₂] at h1
    linarith
  · have h1 := h_polarization_im S.Ltilde (S.Phi v₁) (S.Phi v₂)
    have h2 := h_polarization_im S.Vperp v₁ v₂
    rw [← S.Phi_smul, ← S.Phi_add,
        S.Phi_isometry_on_Vcont _ (vcont_add S hv₁ (vcont_smul S ⟨0, 1⟩ hv₂)),
        S.Phi_isometry_on_Vcont _ hv₁,
        S.Phi_isometry_on_Vcont _ hv₂] at h1
    linarith

private theorem vcont_rep_invariant {G : Type} (S : GelbartJacquetSetup G)
    (g : G) {v : S.Vperp.Carrier} (hv : Vcont S v) :
    Vcont S (S.repV.act g v) := by
  intro w hw
  obtain ⟨w', hw'⟩ := S.repV.act_surj g w
  have hw'sp : Vsp S w' := by
    have h0 : S.rep.act g (S.Phi w') = S.Ltilde.zero := by
      rw [← S.Phi_equivariant, hw', hw]
    have hnorm : S.Ltilde.normSq (S.Phi w') = 0 := by
      calc
        S.Ltilde.normSq (S.Phi w')
          = S.Ltilde.normSq (S.rep.act g (S.Phi w')) := by
              simp only [ComplexHilbert.normSq, S.rep.act_inner]
        _ = 0 := by rw [h0, h_normSq_zero]
    exact (h_normSq_eq_zero_iff S.Ltilde _).mp hnorm
  rw [← hw', S.repV.act_inner, hv w' hw'sp]

/-! ## Section 6: Concrete non-degenerate instantiation (Part 4) -/

private theorem real_cauchy_complete (u : Nat → ℝ)
    (hC : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      (u m - u n) * (u m - u n) < ε) :
    ∃ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      (u n - x) * (u n - x) < ε := by
  obtain ⟨N₀, hN₀⟩ := hC 1 (by norm_num)
  have hbd : ∀ n : Nat, N₀ ≤ n → u N₀ - 1 < u n ∧ u n < u N₀ + 1 := by
    intro n hn
    have hsq := hN₀ n N₀ hn (le_refl N₀)
    constructor <;> nlinarith
  let E : Set ℝ := { y : ℝ | ∃ N : Nat, ∀ n : Nat, N ≤ n → y ≤ u n }
  have hEne : E.Nonempty := ⟨u N₀ - 1, N₀, fun n hn => le_of_lt (hbd n hn).1⟩
  have hEbdd : BddAbove E := by
    refine ⟨u N₀ + 1, ?_⟩
    rintro y ⟨N, hN⟩
    have h1 := hN (max N N₀) (Nat.le_max_left N N₀)
    have h2 := (hbd (max N N₀) (Nat.le_max_right N N₀)).2
    linarith
  obtain ⟨x, hx⟩ := Real.exists_isLUB hEne hEbdd
  refine ⟨x, fun ε hε => ?_⟩
  let δ := min (1 / 2 : ℝ) (ε / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨N, hN⟩ := hC (δ * δ) (mul_pos hδpos hδpos)
  refine ⟨N, fun n hn => ?_⟩
  have hdiff : ∀ m : Nat, N ≤ m → u N - δ < u m ∧ u m < u N + δ := by
    intro m hm
    have hsq := hN m N hm (le_refl N)
    constructor <;> nlinarith
  have hlo : u N - δ ≤ x := hx.1 ⟨N, fun m hm => le_of_lt (hdiff m hm).1⟩
  have hhi : x ≤ u N + δ := by
    apply hx.2
    rintro y ⟨M, hM⟩
    have h1 := hM (max M N) (Nat.le_max_left M N)
    have h2 := (hdiff (max M N) (Nat.le_max_right M N)).2
    linarith
  have hn_bd := hdiff n hn
  have h4 : 4 * (δ * δ) < ε := by nlinarith
  nlinarith

private noncomputable def weightedCpx2Hilbert (w₁ w₂ : ℝ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ComplexHilbert where
  Carrier := Cpx × Cpx
  zero := (Cpx.zero, Cpx.zero)
  add p q := (Cpx.add p.1 q.1, Cpx.add p.2 q.2)
  neg p := (Cpx.neg p.1, Cpx.neg p.2)
  smul c p := (Cpx.mul c p.1, Cpx.mul c p.2)
  inner p q :=
    Cpx.add (Cpx.mul ⟨w₁, 0⟩ (Cpx.mul p.1 (Cpx.conj q.1)))
            (Cpx.mul ⟨w₂, 0⟩ (Cpx.mul p.2 (Cpx.conj q.2)))
  add_assoc p q r := Prod.ext (cpx_add_assoc _ _ _) (cpx_add_assoc _ _ _)
  add_comm p q := Prod.ext (cpx_add_comm _ _) (cpx_add_comm _ _)
  zero_add p := Prod.ext (cpx_zero_add _) (cpx_zero_add _)
  neg_add_cancel p := Prod.ext (cpx_neg_add _) (cpx_neg_add _)
  one_smul p := Prod.ext (cpx_one_mul _) (cpx_one_mul _)
  mul_smul a b p := Prod.ext (cpx_mul_assoc _ _ _) (cpx_mul_assoc _ _ _)
  smul_add a p q := Prod.ext (cpx_mul_add _ _ _) (cpx_mul_add _ _ _)
  add_smul a b p := Prod.ext (cpx_add_mul _ _ _) (cpx_add_mul _ _ _)
  inner_add_left p q r := by
    apply cpx_ext <;> simp only [Cpx.add, Cpx.mul, Cpx.conj] <;> ring
  inner_smul_left a p q := by
    apply cpx_ext <;> simp only [Cpx.add, Cpx.mul, Cpx.conj] <;> ring
  inner_conj_symm p q := by
    apply cpx_ext <;> simp only [Cpx.add, Cpx.mul, Cpx.conj] <;> ring
  inner_self_re_nonneg p := by
    simp only [Cpx.add, Cpx.mul, Cpx.conj]
    have h1 : 0 ≤ p.1.re * p.1.re := mul_self_nonneg _
    have h2 : 0 ≤ p.1.im * p.1.im := mul_self_nonneg _
    have h3 : 0 ≤ p.2.re * p.2.re := mul_self_nonneg _
    have h4 : 0 ≤ p.2.im * p.2.im := mul_self_nonneg _
    nlinarith
  inner_self_im_zero p := by
    simp only [Cpx.add, Cpx.mul, Cpx.conj]; ring
  inner_self_eq_zero_iff p := by
    constructor
    · intro h
      simp only [Cpx.add, Cpx.mul, Cpx.conj] at h
      have h1 : 0 ≤ p.1.re * p.1.re := mul_self_nonneg _
      have h2 : 0 ≤ p.1.im * p.1.im := mul_self_nonneg _
      have h3 : 0 ≤ p.2.re * p.2.re := mul_self_nonneg _
      have h4 : 0 ≤ p.2.im * p.2.im := mul_self_nonneg _
      have hr1 : p.1.re = 0 := mul_self_eq_zero.mp (by nlinarith)
      have hi1 : p.1.im = 0 := mul_self_eq_zero.mp (by nlinarith)
      have hr2 : p.2.re = 0 := mul_self_eq_zero.mp (by nlinarith)
      have hi2 : p.2.im = 0 := mul_self_eq_zero.mp (by nlinarith)
      exact Prod.ext (cpx_ext hr1 hi1) (cpx_ext hr2 hi2)
    · intro h; subst h
      simp only [Cpx.add, Cpx.mul, Cpx.conj, Cpx.zero]; ring
  complete u hC := by
    have hnorm : ∀ p : Cpx × Cpx,
        (Cpx.add (Cpx.mul ⟨w₁, 0⟩ (Cpx.mul p.1 (Cpx.conj p.1)))
          (Cpx.mul ⟨w₂, 0⟩ (Cpx.mul p.2 (Cpx.conj p.2)))).re =
        w₁ * (p.1.re * p.1.re + p.1.im * p.1.im) +
        w₂ * (p.2.re * p.2.re + p.2.im * p.2.im) := by
      intro p; simp only [Cpx.add, Cpx.mul, Cpx.conj]; ring
    have hc1r : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        ((u m).1.re - (u n).1.re) * ((u m).1.re - (u n).1.re) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hC (w₁ * ε) (mul_pos hw₁ hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have hmn := hN m n hm hn
      rw [hnorm] at hmn
      simp only [Cpx.add, Cpx.neg] at hmn
      have h2 : 0 ≤ ((u m).1.im + -(u n).1.im) * ((u m).1.im + -(u n).1.im) := mul_self_nonneg _
      have h3 : 0 ≤ ((u m).2.re + -(u n).2.re) * ((u m).2.re + -(u n).2.re) := mul_self_nonneg _
      have h4 : 0 ≤ ((u m).2.im + -(u n).2.im) * ((u m).2.im + -(u n).2.im) := mul_self_nonneg _
      nlinarith
    have hc1i : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        ((u m).1.im - (u n).1.im) * ((u m).1.im - (u n).1.im) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hC (w₁ * ε) (mul_pos hw₁ hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have hmn := hN m n hm hn
      rw [hnorm] at hmn
      simp only [Cpx.add, Cpx.neg] at hmn
      have h1 : 0 ≤ ((u m).1.re + -(u n).1.re) * ((u m).1.re + -(u n).1.re) := mul_self_nonneg _
      have h3 : 0 ≤ ((u m).2.re + -(u n).2.re) * ((u m).2.re + -(u n).2.re) := mul_self_nonneg _
      have h4 : 0 ≤ ((u m).2.im + -(u n).2.im) * ((u m).2.im + -(u n).2.im) := mul_self_nonneg _
      nlinarith
    have hc2r : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        ((u m).2.re - (u n).2.re) * ((u m).2.re - (u n).2.re) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hC (w₂ * ε) (mul_pos hw₂ hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have hmn := hN m n hm hn
      rw [hnorm] at hmn
      simp only [Cpx.add, Cpx.neg] at hmn
      have h1 : 0 ≤ ((u m).1.re + -(u n).1.re) * ((u m).1.re + -(u n).1.re) := mul_self_nonneg _
      have h2 : 0 ≤ ((u m).1.im + -(u n).1.im) * ((u m).1.im + -(u n).1.im) := mul_self_nonneg _
      have h4 : 0 ≤ ((u m).2.im + -(u n).2.im) * ((u m).2.im + -(u n).2.im) := mul_self_nonneg _
      nlinarith
    have hc2i : ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        ((u m).2.im - (u n).2.im) * ((u m).2.im - (u n).2.im) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hC (w₂ * ε) (mul_pos hw₂ hε)
      refine ⟨N, fun m n hm hn => ?_⟩
      have hmn := hN m n hm hn
      rw [hnorm] at hmn
      simp only [Cpx.add, Cpx.neg] at hmn
      have h1 : 0 ≤ ((u m).1.re + -(u n).1.re) * ((u m).1.re + -(u n).1.re) := mul_self_nonneg _
      have h2 : 0 ≤ ((u m).1.im + -(u n).1.im) * ((u m).1.im + -(u n).1.im) := mul_self_nonneg _
      have h3 : 0 ≤ ((u m).2.re + -(u n).2.re) * ((u m).2.re + -(u n).2.re) := mul_self_nonneg _
      nlinarith
    obtain ⟨x1r, hx1r⟩ := real_cauchy_complete (fun n => (u n).1.re) hc1r
    obtain ⟨x1i, hx1i⟩ := real_cauchy_complete (fun n => (u n).1.im) hc1i
    obtain ⟨x2r, hx2r⟩ := real_cauchy_complete (fun n => (u n).2.re) hc2r
    obtain ⟨x2i, hx2i⟩ := real_cauchy_complete (fun n => (u n).2.im) hc2i
    refine ⟨(⟨x1r, x1i⟩, ⟨x2r, x2i⟩), fun ε hε => ?_⟩
    obtain ⟨N1, hN1⟩ := hx1r (ε / (4 * w₁)) (div_pos hε (by linarith))
    obtain ⟨N2, hN2⟩ := hx1i (ε / (4 * w₁)) (div_pos hε (by linarith))
    obtain ⟨N3, hN3⟩ := hx2r (ε / (4 * w₂)) (div_pos hε (by linarith))
    obtain ⟨N4, hN4⟩ := hx2i (ε / (4 * w₂)) (div_pos hε (by linarith))
    refine ⟨max (max N1 N2) (max N3 N4), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have hn2 : N2 ≤ n := le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have hn3 : N3 ≤ n := le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn4 : N4 ≤ n := le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    rw [hnorm]
    simp only [Cpx.add, Cpx.neg]
    have hm1 : w₁ * (((u n).1.re - x1r) * ((u n).1.re - x1r)) < ε / 4 := by
      have := mul_lt_mul_of_pos_left (hN1 n hn1) hw₁
      have heq : w₁ * (ε / (4 * w₁)) = ε / 4 := by field_simp [ne_of_gt hw₁]
      linarith
    have hm2 : w₁ * (((u n).1.im - x1i) * ((u n).1.im - x1i)) < ε / 4 := by
      have := mul_lt_mul_of_pos_left (hN2 n hn2) hw₁
      have heq : w₁ * (ε / (4 * w₁)) = ε / 4 := by field_simp [ne_of_gt hw₁]
      linarith
    have hm3 : w₂ * (((u n).2.re - x2r) * ((u n).2.re - x2r)) < ε / 4 := by
      have := mul_lt_mul_of_pos_left (hN3 n hn3) hw₂
      have heq : w₂ * (ε / (4 * w₂)) = ε / 4 := by field_simp [ne_of_gt hw₂]
      linarith
    have hm4 : w₂ * (((u n).2.im - x2i) * ((u n).2.im - x2i)) < ε / 4 := by
      have := mul_lt_mul_of_pos_left (hN4 n hn4) hw₂
      have heq : w₂ * (ε / (4 * w₂)) = ε / 4 := by field_simp [ne_of_gt hw₂]
      linarith
    nlinarith

private def signRep (H : ComplexHilbert) : UnitaryRep Bool H where
  act b x := if b then H.neg x else x
  act_add b x y := by cases b <;> simp [h_neg_add]
  act_smul b a x := by cases b <;> simp [h_smul_neg]
  act_inner b x y := by
    cases b
    · rfl
    · simp only [ite_true, h_inner_neg_left, h_inner_neg_right]
      apply cpx_ext <;> simp [Cpx.neg]
  act_surj b y := by
    cases b
    · exact ⟨y, rfl⟩
    · exact ⟨H.neg y, h_neg_neg H y⟩

private noncomputable def concreteSetup : GelbartJacquetSetup Bool where
  Ltilde := weightedCpx2Hilbert 1 1 (by norm_num) (by norm_num)
  rep := signRep (weightedCpx2Hilbert 1 1 (by norm_num) (by norm_num))
  I := Bool
  negI := Bool.not
  negI_negI y := by cases y <;> rfl
  Fiber := Cpx
  eval p y := if y then p.2 else p.1
  eval_inj a b h := by
    have h0 := h false
    have h1 := h true
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    simp only [↓reduceIte] at h1
    exact Prod.ext h0 h1
  M _ z := Cpx.neg z
  M_involution _ z := by apply cpx_ext <;> simp [Cpx.neg]
  J p := (Cpx.neg p.2, Cpx.neg p.1)
  eval_J h y := by cases y <;> rfl
  J_add h₁ h₂ := by
    apply Prod.ext <;> apply cpx_ext <;>
      simp only [weightedCpx2Hilbert, Cpx.add, Cpx.neg] <;> ring
  J_smul c h := by
    apply Prod.ext <;> apply cpx_ext <;>
      simp only [weightedCpx2Hilbert, Cpx.mul, Cpx.neg] <;> ring
  J_inner h₁ h₂ := by
    apply cpx_ext <;>
      simp only [weightedCpx2Hilbert, Cpx.add, Cpx.mul, Cpx.conj, Cpx.neg] <;> ring
  J_equivariant g h := by
    cases g
    · rfl
    · apply Prod.ext <;> apply cpx_ext <;>
        simp [signRep, weightedCpx2Hilbert, Cpx.neg]
  Vperp := weightedCpx2Hilbert 1 2 (by norm_num) (by norm_num)
  repV := signRep (weightedCpx2Hilbert 1 2 (by norm_num) (by norm_num))
  Phi p := (p.2, Cpx.neg p.2)
  Phi_add u v := by
    apply Prod.ext
    · rfl
    · apply cpx_ext <;> simp only [weightedCpx2Hilbert, Cpx.add, Cpx.neg] <;> ring
  Phi_smul c v := by
    apply Prod.ext
    · rfl
    · apply cpx_ext <;> simp only [weightedCpx2Hilbert, Cpx.mul, Cpx.neg] <;> ring
  Phi_equivariant g v := by
    cases g
    · rfl
    · apply Prod.ext <;> apply cpx_ext <;>
        simp [signRep, weightedCpx2Hilbert, Cpx.neg]
  Phi_mem_L v y := by
    cases y
    · rfl
    · apply cpx_ext <;> simp [Cpx.neg]
  Phi_bounded := by
    refine ⟨1, by norm_num, fun v => ?_⟩
    simp only [ComplexHilbert.normSq, weightedCpx2Hilbert, Cpx.add, Cpx.mul, Cpx.conj, Cpx.neg]
    have h1 : 0 ≤ v.1.re * v.1.re := mul_self_nonneg _
    have h2 : 0 ≤ v.1.im * v.1.im := mul_self_nonneg _
    nlinarith
  Phi_isometry_on_Vcont v hv := by
    have hv1 : v.1 = Cpx.zero := by
      have horth := hv (v.1, Cpx.zero) (by
        apply Prod.ext <;> apply cpx_ext <;> simp [weightedCpx2Hilbert, Cpx.zero, Cpx.neg])
      have hre := congrArg Cpx.re horth
      simp only [weightedCpx2Hilbert, Cpx.add, Cpx.mul, Cpx.conj, Cpx.zero] at hre
      have h1 : 0 ≤ v.1.re * v.1.re := mul_self_nonneg _
      have h2 : 0 ≤ v.1.im * v.1.im := mul_self_nonneg _
      have hr : v.1.re = 0 := mul_self_eq_zero.mp (by nlinarith)
      have hi : v.1.im = 0 := mul_self_eq_zero.mp (by nlinarith)
      exact cpx_ext hr hi
    simp only [ComplexHilbert.normSq, weightedCpx2Hilbert, Cpx.add, Cpx.mul, Cpx.conj, Cpx.neg,
               hv1, Cpx.zero]
    ring
  MellinImages := fun _ => True
  mellin_dense x ε hε := by
    refine ⟨x, trivial, ?_⟩
    rw [h_sub_self, h_normSq_zero]
    exact hε
  pseudo_eisenstein_formula h _ := by
    refine ⟨(Cpx.zero, Cpx.mul Cpx.half (Cpx.add h.1 (Cpx.neg h.2))), ?_⟩
    apply Prod.ext
    · rfl
    · apply cpx_ext <;>
        simp only [symmetrize, weightedCpx2Hilbert, Cpx.mul, Cpx.add, Cpx.neg, Cpx.half] <;>
        ring

private theorem concrete_nondegenerate :
    (∃ y : concreteSetup.I, concreteSetup.negI y ≠ y) ∧
    (∃ (y : concreteSetup.I) (f : concreteSetup.Fiber), concreteSetup.M y f ≠ f) ∧
    (∃ v : concreteSetup.Vperp.Carrier, Vsp concreteSetup v ∧ v ≠ concreteSetup.Vperp.zero) ∧
    (∃ v : concreteSetup.Vperp.Carrier, Vcont concreteSetup v ∧ v ≠ concreteSetup.Vperp.zero) ∧
    (∃ a : concreteSetup.Ltilde.Carrier,
      InL concreteSetup.toDirectIntegralSystem a ∧ a ≠ concreteSetup.Ltilde.zero) ∧
    (∃ h : concreteSetup.Ltilde.Carrier, ¬ InL concreteSetup.toDirectIntegralSystem h) := by
  refine ⟨⟨false, by simp [concreteSetup]⟩, ⟨false, Cpx.one, ?_⟩,
          ⟨(Cpx.one, Cpx.zero), ?_, ?_⟩,
          ⟨(Cpx.zero, Cpx.one), ?_, ?_⟩,
          ⟨(Cpx.one, Cpx.neg Cpx.one), ?_, ?_⟩,
          ⟨(Cpx.one, Cpx.one), ?_⟩⟩
  · intro h
    have hre := congrArg Cpx.re h
    simp only [concreteSetup, Cpx.neg, Cpx.one] at hre
    linarith
  · apply Prod.ext <;> apply cpx_ext <;>
      simp [concreteSetup, weightedCpx2Hilbert, Cpx.zero, Cpx.neg]
  · intro h
    have hre := congrArg (fun p : Cpx × Cpx => p.1.re) h
    simp only [concreteSetup, weightedCpx2Hilbert, Cpx.one, Cpx.zero] at hre
    linarith
  · intro w hw
    have hw2 : w.2 = Cpx.zero := congrArg Prod.fst hw
    apply cpx_ext <;>
      simp only [concreteSetup, weightedCpx2Hilbert, hw2, Cpx.add, Cpx.mul, Cpx.conj, Cpx.zero,
                 Cpx.one] <;> ring
  · intro h
    have hre := congrArg (fun p : Cpx × Cpx => p.2.re) h
    simp only [concreteSetup, weightedCpx2Hilbert, Cpx.one, Cpx.zero] at hre
    linarith
  · intro y
    cases y
    · rfl
    · apply cpx_ext <;> simp [concreteSetup, Cpx.neg, Cpx.one]
  · intro h
    have hre := congrArg (fun p : Cpx × Cpx => p.1.re) h
    simp only [concreteSetup, weightedCpx2Hilbert, Cpx.one, Cpx.zero] at hre
    linarith
  · intro h
    have h0 := h false
    have hre := congrArg Cpx.re h0
    simp [concreteSetup, Cpx.neg, Cpx.one] at hre
    linarith

/-! ## Final solution matching `OMA.S_mo_386859.main` -/

theorem OMA.solution : type_of% @OMA.S_mo_386859.main := by
  refine ⟨?_, ?_, ?_, ⟨Bool, concreteSetup, concrete_nondegenerate⟩⟩
  · intro G S
    exact ⟨symmetrize_inL S, symmetrize_fix S, symmetrize_idemp S,
           symmetrize_self_adjoint S, symmetrize_contractive S,
           symmetrize_equivariant S, isClosed_inL S⟩
  · intro G S
    exact ⟨rangePhi_dense_inL S, rangePhi_orth_trivial S⟩
  · intro G S
    refine ⟨vperp_decomp S, inRangePhi_closed S, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨v, _, hv⟩ := phi_surj_vcont S a ha
      exact ⟨v, hv⟩
    · intro a ha
      obtain ⟨v, hvC, hvPhi⟩ := phi_surj_vcont S a ha
      exact ⟨v, hvC, hvPhi, fun v' hv'C hv'Phi => phi_inj_vcont S hv'C hvC (hv'Phi.trans hvPhi.symm)⟩
    · intro v₁ v₂ hv₁ hv₂
      exact phi_inner_vcont S hv₁ hv₂
    · intro g v hv
      exact ⟨vcont_rep_invariant S g hv, S.Phi_equivariant g v⟩
