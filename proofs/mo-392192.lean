import OMAStatements.S_mo_392192

/-!
# Proof of MO 392192: Pseudo-tensor and tensor densities as bundle sections

Purely constructive proof (zero `Classical.choice`, zero extra imports) establishing:
1. All bundle character laws on `GL` (`densityChar`, `orientChar`, `pseudoDensityChar`,
   `detChar`, weight additivity, `Or^2 ~= 1`, `Or otimes |Lambda|^1 ~= Lambda^n T^* M`,
   even/odd integer weight identifications).
2. Canonical bijection between physics chart transformation laws (`IsChartSection`) and
   global equivariant functions on the frame bundle (`IsFrameEquiv`).
3. Orientability coincidence and non-orientable Mobius-band contrast.
-/

namespace OMA.S_mo_392192

/-! ### 1. Field and power helpers -/

private theorem f_add_zero (F : PolarField) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add (F : PolarField) (a : F.K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

private theorem f_mul_one (F : PolarField) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_inv_mul (F : PolarField) {a : F.K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

private theorem f_right_distrib (F : PolarField) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_four (F : PolarField) (a b c d : F.K) :
    F.mul (F.mul a b) (F.mul c d) = F.mul (F.mul a c) (F.mul b d) := by
  rw [F.mul_assoc, ← F.mul_assoc b c d, F.mul_comm b c, F.mul_assoc c b d, ← F.mul_assoc]

private theorem f_neg_eq_of_add_zero (F : PolarField) {a b : F.K}
    (h : F.add a b = F.zero) : F.neg a = b := by
  calc
    F.neg a = F.add (F.neg a) F.zero := (f_add_zero F _).symm
    _ = F.add (F.neg a) (F.add a b) := by rw [h]
    _ = F.add (F.add (F.neg a) a) b := (F.add_assoc _ _ _).symm
    _ = F.add F.zero b := by rw [f_neg_add]
    _ = b := F.zero_add b

private theorem f_mul_zero (F : PolarField) (a : F.K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  calc
    F.mul a F.zero
      = F.add (F.mul a F.zero) F.zero := (f_add_zero F _).symm
    _ = F.add (F.mul a F.zero) (F.add (F.mul a F.zero) (F.neg (F.mul a F.zero))) := by
        rw [F.add_neg]
    _ = F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero)) :=
        (F.add_assoc _ _ _).symm
    _ = F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) := by rw [h]
    _ = F.zero := F.add_neg _

private theorem f_zero_mul (F : PolarField) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_neg_mul (F : PolarField) (a b : F.K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  symm
  apply f_neg_eq_of_add_zero
  rw [← f_right_distrib, F.add_neg, f_zero_mul]

private theorem f_inv_eq_of_mul_one (F : PolarField) {a b : F.K}
    (ha : a ≠ F.zero) (h : F.mul a b = F.one) : F.inv a = b := by
  calc
    F.inv a = F.mul (F.inv a) F.one := (f_mul_one F _).symm
    _ = F.mul (F.inv a) (F.mul a b) := by rw [h]
    _ = F.mul (F.mul (F.inv a) a) b := (F.mul_assoc _ _ _).symm
    _ = F.mul F.one b := by rw [f_inv_mul F ha]
    _ = b := F.one_mul b

private theorem f_mul_ne_zero (F : PolarField) {a b : F.K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.one = F.zero := by
    calc
      F.one = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
        rw [F.mul_inv a ha, F.mul_inv b hb, F.one_mul]
      _ = F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) := f_mul_four F a (F.inv a) b (F.inv b)
      _ = F.mul F.zero (F.mul (F.inv a) (F.inv b)) := by rw [hab]
      _ = F.zero := f_zero_mul F _
  exact F.one_ne_zero h1

private theorem f_inv_one (F : PolarField) : F.inv F.one = F.one :=
  f_inv_eq_of_mul_one F F.one_ne_zero (F.one_mul F.one)

private theorem f_inv_mul_distrib (F : PolarField) {a b : F.K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  apply f_inv_eq_of_mul_one F (f_mul_ne_zero F ha hb)
  rw [f_mul_four, F.mul_inv a ha, F.mul_inv b hb, F.one_mul]

private theorem f_sgn_ne_zero (F : PolarField) {a : F.K} (ha : a ≠ F.zero) :
    F.sgn a ≠ F.zero := by
  intro h0
  have h1 : F.one = F.zero := by
    rw [← F.sgn_sq a ha, h0, f_zero_mul]
  exact F.one_ne_zero h1

private theorem npow_one (F : PolarField) (n : Nat) : npow F F.one n = F.one := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [npow]; rw [ih, F.one_mul]

private theorem npow_ne_zero (F : PolarField) {a : F.K} (ha : a ≠ F.zero) (n : Nat) :
    npow F a n ≠ F.zero := by
  induction n with
  | zero => exact F.one_ne_zero
  | succ k ih => exact f_mul_ne_zero F ih ha

private theorem npow_mul (F : PolarField) (a b : F.K) (n : Nat) :
    npow F (F.mul a b) n = F.mul (npow F a n) (npow F b n) := by
  induction n with
  | zero =>
    dsimp [npow]
    exact (F.one_mul F.one).symm
  | succ k ih =>
    dsimp [npow]
    rw [ih, f_mul_four]

private theorem npow_add (F : PolarField) (a : F.K) (m n : Nat) :
    npow F a (m + n) = F.mul (npow F a m) (npow F a n) := by
  induction n with
  | zero =>
    dsimp [npow]
    exact (f_mul_one F _).symm
  | succ k ih =>
    change npow F a ((m + k) + 1) = F.mul (npow F a m) (F.mul (npow F a k) a)
    dsimp [npow]
    rw [ih, F.mul_assoc]

private theorem npow_mul_inv_le (F : PolarField) {a : F.K} (ha : a ≠ F.zero)
    {m n : Nat} (hle : n ≤ m) :
    F.mul (npow F a m) (F.inv (npow F a n)) = npow F a (m - n) := by
  calc
    F.mul (npow F a m) (F.inv (npow F a n))
        = F.mul (npow F a (m - n + n)) (F.inv (npow F a n)) := by rw [Nat.sub_add_cancel hle]
    _ = F.mul (F.mul (npow F a (m - n)) (npow F a n)) (F.inv (npow F a n)) := by rw [npow_add]
    _ = F.mul (npow F a (m - n)) (F.mul (npow F a n) (F.inv (npow F a n))) := F.mul_assoc _ _ _
    _ = F.mul (npow F a (m - n)) F.one := by rw [F.mul_inv _ (npow_ne_zero F ha n)]
    _ = npow F a (m - n) := f_mul_one F _

private theorem npow_mul_inv_lt (F : PolarField) {a : F.K} (ha : a ≠ F.zero)
    {m n : Nat} (hlt : m < n) :
    F.mul (npow F a m) (F.inv (npow F a n)) = F.inv (npow F a (n - m)) := by
  calc
    F.mul (npow F a m) (F.inv (npow F a n))
        = F.mul (npow F a m) (F.inv (npow F a (n - m + m))) := by
            rw [Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    _ = F.mul (npow F a m) (F.inv (F.mul (npow F a (n - m)) (npow F a m))) := by rw [npow_add]
    _ = F.mul (npow F a m) (F.mul (F.inv (npow F a (n - m))) (F.inv (npow F a m))) := by
            rw [f_inv_mul_distrib F (npow_ne_zero F ha _) (npow_ne_zero F ha m)]
    _ = F.mul (npow F a m) (F.mul (F.inv (npow F a m)) (F.inv (npow F a (n - m)))) := by
            rw [F.mul_comm (F.inv (npow F a (n - m)))]
    _ = F.mul (F.mul (npow F a m) (F.inv (npow F a m))) (F.inv (npow F a (n - m))) := by
            rw [← F.mul_assoc]
    _ = F.mul F.one (F.inv (npow F a (n - m))) := by rw [F.mul_inv _ (npow_ne_zero F ha m)]
    _ = F.inv (npow F a (n - m)) := F.one_mul _

private theorem zpow_one (F : PolarField) (w : Int) : zpow F F.one w = F.one := by
  cases w with
  | ofNat n => exact npow_one F n
  | negSucc n =>
    dsimp [zpow]
    rw [npow_one, f_inv_one]

private theorem zpow_mul (F : PolarField) {a b : F.K} (ha : a ≠ F.zero) (hb : b ≠ F.zero)
    (w : Int) : zpow F (F.mul a b) w = F.mul (zpow F a w) (zpow F b w) := by
  cases w with
  | ofNat n => exact npow_mul F a b n
  | negSucc n =>
    dsimp [zpow]
    rw [npow_mul, f_inv_mul_distrib F (npow_ne_zero F ha _) (npow_ne_zero F hb _)]

private theorem zpow_add_ofNat_negSucc (F : PolarField) {a : F.K} (ha : a ≠ F.zero)
    (m n : Nat) :
    zpow F a (Int.ofNat m + Int.negSucc n) =
      F.mul (zpow F a (Int.ofNat m)) (zpow F a (Int.negSucc n)) := by
  rcases Nat.le_total (n + 1) m with hle | hle
  · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
      calc
        Int.ofNat m + Int.negSucc n
            = Int.ofNat (m - (n + 1) + (n + 1)) + Int.negSucc n := by rw [Nat.sub_add_cancel hle]
        _ = (Int.ofNat (m - (n + 1)) + Int.ofNat (n + 1)) + Int.negSucc n := rfl
        _ = Int.ofNat (m - (n + 1)) + (Int.ofNat (n + 1) + Int.negSucc n) := Int.add_assoc _ _ _
        _ = Int.ofNat (m - (n + 1)) + (Int.ofNat (n + 1) + -(Int.ofNat (n + 1))) := rfl
        _ = Int.ofNat (m - (n + 1)) + 0 := by rw [Int.add_right_neg (Int.ofNat (n + 1))]
        _ = Int.ofNat (m - (n + 1)) := Int.add_zero _
    rw [heq]
    exact (npow_mul_inv_le F ha hle).symm
  · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · have heq0 : Int.ofNat (n + 1) + Int.negSucc n = Int.ofNat 0 :=
        Int.add_right_neg (Int.ofNat (n + 1))
      rw [heq0]
      dsimp [zpow, npow]
      exact (F.mul_inv _ (npow_ne_zero F ha (n + 1))).symm
    · have hsub_pos : 0 < n + 1 - m := Nat.sub_pos_of_lt hlt
      have hsub1 : (n + 1 - m - 1) + 1 = n + 1 - m := Nat.sub_add_cancel hsub_pos
      have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n + 1 - m - 1) := by
        calc
          Int.ofNat m + Int.negSucc n
              = Int.ofNat m + -(Int.ofNat (n + 1)) := rfl
          _ = Int.ofNat m + -(Int.ofNat (m + (n + 1 - m))) := by
                rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]
          _ = Int.ofNat m + -(Int.ofNat m + Int.ofNat (n + 1 - m)) := rfl
          _ = Int.ofNat m + (-(Int.ofNat m) + -(Int.ofNat (n + 1 - m))) := by rw [Int.neg_add]
          _ = (Int.ofNat m + -(Int.ofNat m)) + -(Int.ofNat (n + 1 - m)) := (Int.add_assoc _ _ _).symm
          _ = 0 + -(Int.ofNat (n + 1 - m)) := by rw [Int.add_right_neg]
          _ = -(Int.ofNat (n + 1 - m)) := Int.zero_add _
          _ = -(Int.ofNat ((n + 1 - m - 1) + 1)) := by rw [hsub1]
          _ = Int.negSucc (n + 1 - m - 1) := rfl
      rw [heq]
      dsimp [zpow]
      rw [hsub1]
      exact (npow_mul_inv_lt F ha hlt).symm

private theorem zpow_add (F : PolarField) {a : F.K} (ha : a ≠ F.zero) (w1 w2 : Int) :
    zpow F a (w1 + w2) = F.mul (zpow F a w1) (zpow F a w2) := by
  cases w1 with
  | ofNat m =>
    cases w2 with
    | ofNat n =>
      exact npow_add F a m n
    | negSucc n =>
      exact zpow_add_ofNat_negSucc F ha m n
  | negSucc m =>
    cases w2 with
    | ofNat n =>
      rw [Int.add_comm, F.mul_comm]
      exact zpow_add_ofNat_negSucc F ha n m
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
      rw [heq]
      dsimp [zpow]
      have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by
        rw [Nat.add_right_comm m n 1, Nat.add_assoc (m + 1) n 1]
      rw [hidx, npow_add, f_inv_mul_distrib F (npow_ne_zero F ha _) (npow_ne_zero F ha _)]

/-! ### 2. Part 1: Bundle character identities on `GL` -/

private theorem part1_characters (F : PolarField) (GL : DetGroup F) (w w1 w2 : Int) (A B : GL.G) :
    densityChar GL w (GL.mul A B) = F.mul (densityChar GL w A) (densityChar GL w B) ∧
    orientChar GL (GL.mul A B) = F.mul (orientChar GL A) (orientChar GL B) ∧
    pseudoDensityChar GL w (GL.mul A B) =
      F.mul (pseudoDensityChar GL w A) (pseudoDensityChar GL w B) ∧
    detChar GL w (GL.mul A B) = F.mul (detChar GL w A) (detChar GL w B) ∧
    densityChar GL (w1 + w2) A = F.mul (densityChar GL w1 A) (densityChar GL w2 A) ∧
    F.mul (orientChar GL A) (orientChar GL A) = F.one ∧
    pseudoDensityChar GL 1 A = GL.det A ∧
    densityChar GL (2 * w) A = detChar GL (2 * w) A ∧
    pseudoDensityChar GL (2 * w + 1) A = detChar GL (2 * w + 1) A := by
  have hdA : GL.det A ≠ F.zero := GL.det_ne_zero A
  have hdB : GL.det B ≠ F.zero := GL.det_ne_zero B
  have haA : F.abs (GL.det A) ≠ F.zero := F.abs_ne_zero _ hdA
  have haB : F.abs (GL.det B) ≠ F.zero := F.abs_ne_zero _ hdB
  have hsA : F.sgn (GL.det A) ≠ F.zero := f_sgn_ne_zero F hdA
  have hdens_mul : densityChar GL w (GL.mul A B) =
      F.mul (densityChar GL w A) (densityChar GL w B) := by
    dsimp [densityChar]
    rw [GL.det_mul, F.abs_mul, zpow_mul F haA haB]
  have hor_mul : orientChar GL (GL.mul A B) =
      F.mul (orientChar GL A) (orientChar GL B) := by
    dsimp [orientChar]
    rw [GL.det_mul, F.sgn_mul]
  have hpseudo_mul : pseudoDensityChar GL w (GL.mul A B) =
      F.mul (pseudoDensityChar GL w A) (pseudoDensityChar GL w B) := by
    dsimp [pseudoDensityChar]
    rw [hor_mul, hdens_mul, f_mul_four]
  have hdet_mul : detChar GL w (GL.mul A B) =
      F.mul (detChar GL w A) (detChar GL w B) := by
    dsimp [detChar]
    rw [GL.det_mul, zpow_mul F hdA hdB]
  have hdens_add : densityChar GL (w1 + w2) A =
      F.mul (densityChar GL w1 A) (densityChar GL w2 A) := by
    dsimp [densityChar]
    exact zpow_add F haA w1 w2
  have hor_sq : F.mul (orientChar GL A) (orientChar GL A) = F.one := F.sgn_sq _ hdA
  have hpseudo1 : pseudoDensityChar GL 1 A = GL.det A := by
    dsimp [pseudoDensityChar, orientChar, densityChar]
    change F.mul (F.sgn (GL.det A)) (F.mul F.one (F.abs (GL.det A))) = GL.det A
    rw [F.one_mul, F.sgn_mul_abs]
  have hsgn_even : zpow F (F.sgn (GL.det A)) (2 * w) = F.one := by
    have h2w : (2 : Int) * w = w + w := Int.two_mul w
    rw [h2w, zpow_add F hsA w w, ← zpow_mul F hsA hsA w, F.sgn_sq _ hdA, zpow_one]
  have heven : densityChar GL (2 * w) A = detChar GL (2 * w) A := by
    dsimp [densityChar, detChar]
    calc
      zpow F (F.abs (GL.det A)) (2 * w)
          = F.mul F.one (zpow F (F.abs (GL.det A)) (2 * w)) := (F.one_mul _).symm
      _ = F.mul (zpow F (F.sgn (GL.det A)) (2 * w)) (zpow F (F.abs (GL.det A)) (2 * w)) := by
            rw [hsgn_even]
      _ = zpow F (F.mul (F.sgn (GL.det A)) (F.abs (GL.det A))) (2 * w) :=
            (zpow_mul F hsA haA (2 * w)).symm
      _ = zpow F (GL.det A) (2 * w) := by rw [F.sgn_mul_abs]
  have hodd : pseudoDensityChar GL (2 * w + 1) A = detChar GL (2 * w + 1) A := by
    have hdet1 : zpow F (GL.det A) 1 = GL.det A := F.one_mul _
    have habs1 : zpow F (F.abs (GL.det A)) 1 = F.abs (GL.det A) := F.one_mul _
    dsimp [pseudoDensityChar, orientChar, densityChar, detChar]
    calc
      F.mul (F.sgn (GL.det A)) (zpow F (F.abs (GL.det A)) (2 * w + 1))
          = F.mul (F.sgn (GL.det A))
              (F.mul (zpow F (F.abs (GL.det A)) (2 * w)) (zpow F (F.abs (GL.det A)) 1)) := by
              rw [zpow_add F haA (2 * w) 1]
      _ = F.mul (F.sgn (GL.det A))
              (F.mul (zpow F (F.abs (GL.det A)) (2 * w)) (F.abs (GL.det A))) := by rw [habs1]
      _ = F.mul (F.mul (F.sgn (GL.det A)) (zpow F (F.abs (GL.det A)) (2 * w)))
              (F.abs (GL.det A)) := (F.mul_assoc _ _ _).symm
      _ = F.mul (F.mul (zpow F (F.abs (GL.det A)) (2 * w)) (F.sgn (GL.det A)))
              (F.abs (GL.det A)) := by rw [F.mul_comm (F.sgn (GL.det A))]
      _ = F.mul (zpow F (F.abs (GL.det A)) (2 * w))
              (F.mul (F.sgn (GL.det A)) (F.abs (GL.det A))) := F.mul_assoc _ _ _
      _ = F.mul (zpow F (GL.det A) (2 * w)) (GL.det A) := by
              have heven' : zpow F (F.abs (GL.det A)) (2 * w) = zpow F (GL.det A) (2 * w) := heven
              rw [heven', F.sgn_mul_abs]
      _ = F.mul (zpow F (GL.det A) (2 * w)) (zpow F (GL.det A) 1) := by rw [hdet1]
      _ = zpow F (GL.det A) (2 * w + 1) := (zpow_add F hdA (2 * w) 1).symm
  exact ⟨hdens_mul, hor_mul, hpseudo_mul, hdet_mul, hdens_add, hor_sq, hpseudo1, heven, hodd⟩

/-! ### 3. Part 2: Associated-bundle equivalence (chart sections <-> frame-bundle functions) -/

private theorem part2_associated_bundle (F : PolarField) (GL : DetGroup F)
    (Atl : AtlasCocycle GL) (χ : Char1D GL) :
    (∀ s, IsChartSection Atl χ s →
      IsFrameEquiv Atl χ (chartToFrame Atl χ s) ∧
      ∀ i, frameToChart Atl (chartToFrame Atl χ s) i = s i) ∧
    (∀ σ, IsFrameEquiv Atl χ σ →
      IsChartSection Atl χ (frameToChart Atl σ) ∧
      ∀ i A, chartToFrame Atl χ (frameToChart Atl σ) i A = σ i A) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j A
      dsimp [chartToFrame]
      have hne_ji : χ.chi (Atl.g j i) ≠ F.zero := χ.chi_ne_zero _
      have hne_ij : χ.chi (Atl.g i j) ≠ F.zero := χ.chi_ne_zero _
      have hne_A : χ.chi A ≠ F.zero := χ.chi_ne_zero _
      have hinv_ji : F.inv (χ.chi (Atl.g j i)) = χ.chi (Atl.g i j) := by
        apply f_inv_eq_of_mul_one F hne_ji
        rw [← χ.chi_mul, Atl.g_cocycle, Atl.g_refl, χ.chi_one]
      rw [χ.chi_mul, f_inv_mul_distrib F hne_ji hne_A, hinv_ji]
      rw [F.mul_comm (χ.chi (Atl.g i j)) (F.inv (χ.chi A)), F.mul_assoc, ← hs i j]
    · intro i A B
      dsimp [chartToFrame]
      rw [χ.chi_mul, f_inv_mul_distrib F (χ.chi_ne_zero A) (χ.chi_ne_zero B),
          F.mul_comm (F.inv (χ.chi A)) (F.inv (χ.chi B)), F.mul_assoc]
    · intro i
      dsimp [frameToChart, chartToFrame]
      rw [χ.chi_one, f_inv_one, F.one_mul]
  · intro σ hσ
    refine ⟨?_, ?_⟩
    · intro i j
      dsimp [frameToChart]
      have h1 : σ i GL.one = σ j (GL.mul (Atl.g j i) GL.one) := hσ.1 i j GL.one
      rw [GL.mul_one] at h1
      have h2 : σ j (Atl.g j i) = σ j (GL.mul GL.one (Atl.g j i)) := by rw [GL.one_mul]
      rw [h1, h2, hσ.2 j GL.one (Atl.g j i)]
      have hinv_ji : F.inv (χ.chi (Atl.g j i)) = χ.chi (Atl.g i j) := by
        apply f_inv_eq_of_mul_one F (χ.chi_ne_zero _)
        rw [← χ.chi_mul, Atl.g_cocycle, Atl.g_refl, χ.chi_one]
      rw [hinv_ji]
    · intro i A
      dsimp [chartToFrame, frameToChart]
      rw [← hσ.2 i GL.one A, GL.one_mul]

/-! ### 4. Part 3 & Part 4: Orientability and non-orientable Mobius-band contrast -/

private theorem part3_orientable (F : PolarField) (GL : DetGroup F) (Atl : AtlasCocycle GL)
    (hor : ∀ i j, orientChar GL (Atl.g i j) = F.one)
    (w : Int) (i j : Atl.I) :
    pseudoDensityChar GL w (Atl.g i j) = densityChar GL w (Atl.g i j) := by
  dsimp [pseudoDensityChar]
  rw [hor i j, F.one_mul]

private theorem part4_mobius_contrast (F : PolarField) :
    (∀ s0 s1 : F.K,
      s0 = F.mul (F.sgn F.one) s1 →
      s0 = F.mul (F.sgn (F.neg F.one)) s1 →
      s0 = F.zero ∧ s1 = F.zero) ∧
    (∀ w : Int,
      F.one = F.mul (zpow F (F.abs F.one) w) F.one ∧
      F.one = F.mul (zpow F (F.abs (F.neg F.one)) w) F.one ∧
      F.one ≠ F.zero) := by
  refine ⟨?_, ?_⟩
  · intro s0 s1 hpos hneg
    rw [F.sgn_one, F.one_mul] at hpos
    rw [F.sgn_neg_one, f_neg_mul, F.one_mul] at hneg
    have h2s1 : F.mul (F.add F.one F.one) s1 = F.zero := by
      rw [f_right_distrib, F.one_mul]
      have hsub : s1 = F.neg s1 := hpos.symm.trans hneg
      conv => lhs; rhs; rw [hsub]
      exact F.add_neg s1
    have hs1 : s1 = F.zero := by
      calc
        s1 = F.mul F.one s1 := (F.one_mul s1).symm
        _ = F.mul (F.mul (F.inv (F.add F.one F.one)) (F.add F.one F.one)) s1 := by
            rw [f_inv_mul F F.two_ne_zero]
        _ = F.mul (F.inv (F.add F.one F.one)) (F.mul (F.add F.one F.one) s1) := F.mul_assoc _ _ _
        _ = F.mul (F.inv (F.add F.one F.one)) F.zero := by rw [h2s1]
        _ = F.zero := f_mul_zero F _
    exact ⟨hpos.trans hs1, hs1⟩
  · intro w
    refine ⟨?_, ?_, F.one_ne_zero⟩
    · rw [F.abs_one, zpow_one, F.one_mul]
    · rw [F.abs_neg_one, zpow_one, F.one_mul]

end OMA.S_mo_392192

/-! ### 5. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_392192.main :=
  ⟨OMA.S_mo_392192.part1_characters,
   OMA.S_mo_392192.part2_associated_bundle,
   OMA.S_mo_392192.part3_orientable,
   OMA.S_mo_392192.part4_mobius_contrast⟩
