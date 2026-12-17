import OMAStatements.S_mo_292055

/-!
# Proof for mo-292055: Smooth Rational Curves with `C² < -1` on Surfaces of General Type with `q = p_g = 0`

Constructive, zero-`Classical.choice` proof of `OMA.S_mo_292055.main`:
1. Discrete Cauchy–Schwarz and the Algebraic Hodge Index Theorem on `ℤ^{1, m}`.
2. Adjunction consequences and the sharp minimum `k = 0` via fake projective planes (`K_X² = 9`).
3. Positive–negative splitting for `(-2)`-curves and constructive integer Gaussian elimination
   yielding `IsZLinIndep C` and `r ≤ m = 9 - K_X² ≤ 8`.
4. Explicit `GenTypeSurface` realizations for every `k ∈ {0, 1, ..., 8}` (`K_X² = 9` for `k = 0`,
   `A_k`-chains in `K_X⊥ ⊂ ℤ^{1, k+1}` for `1 ≤ k ≤ 7`, and an `E_8` root basis in `ℤ^{1, 8}`
   for `k = 8`).
5. Infinitely many `C² ≤ -3` adjunction classes on `K_X² = 8` (`m = 1`).
-/

open OMA.S_mo_292055

-- ============================================================================
-- Section 1: Finite Integer Sums and Discrete Cauchy–Schwarz
-- ============================================================================

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

private theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.add_mul]

private theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, f i ≥ 0) :
    sumFin n f ≥ 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

private theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (h : ∀ i, f i ≥ 0) (hz : sumFin n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFin] at hz
    have h1 : sumFin n (fun i => f i.castSucc) ≥ 0 := sumFin_nonneg (fun i => h i.castSucc)
    have h2 : f (Fin.last n) ≥ 0 := h (Fin.last n)
    have hsum0 : sumFin n (fun i => f i.castSucc) = 0 := by omega
    have hlast0 : f (Fin.last n) = 0 := by omega
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast0
    · intro j
      exact ih (fun k => h k.castSucc) hsum0 j

private theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h' : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) ≥ 0 := Int.mul_nonneg h' h'
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    omega

private theorem int_sq_eq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with hx | hx <;> exact hx

private theorem sumFin_sq_nonneg {n : Nat} (f : Fin n → Int) :
    sumFin n (fun i => f i * f i) ≥ 0 :=
  sumFin_nonneg (fun i => int_sq_nonneg (f i))

private theorem sumFin_sq_eq_zero {n : Nat} (f : Fin n → Int)
    (hz : sumFin n (fun i => f i * f i) = 0) : ∀ i, f i = 0 := by
  intro i
  exact int_sq_eq_zero (f i) (sumFin_eq_zero_of_nonneg (fun k => int_sq_nonneg (f k)) hz i)

private theorem sumFin_quad_nonneg (n : Nat) (a b : Fin n → Int) (x y : Int) :
    sumFin n (fun i => a i * a i) * (y * y) -
    2 * sumFin n (fun i => a i * b i) * (x * y) +
    sumFin n (fun i => b i * b i) * (x * x) ≥ 0 := by
  have h1 : sumFin n (fun i => (a i * y - b i * x) * (a i * y - b i * x)) ≥ 0 :=
    sumFin_sq_nonneg (fun i => a i * y - b i * x)
  have h2 : sumFin n (fun i => (a i * y - b i * x) * (a i * y - b i * x)) =
      sumFin n (fun i => a i * a i) * (y * y) -
      2 * sumFin n (fun i => a i * b i) * (x * y) +
      sumFin n (fun i => b i * b i) * (x * x) := by
    have hterm : ∀ i, (a i * y - b i * x) * (a i * y - b i * x) =
        (a i * a i * (y * y) - 2 * (a i * b i) * (x * y)) + b i * b i * (x * x) := by
      intro i
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p1 : a i * y * (a i * y) = a i * a i * (y * y) := by
        rw [Int.mul_assoc, Int.mul_left_comm y (a i) y, ← Int.mul_assoc]
      have p2 : a i * y * (b i * x) = a i * b i * (x * y) := by
        rw [Int.mul_assoc, Int.mul_left_comm y (b i) x, ← Int.mul_assoc, Int.mul_comm y x]
      have p3 : b i * x * (a i * y) = a i * b i * (x * y) := by
        rw [Int.mul_assoc, Int.mul_left_comm x (a i) y, ← Int.mul_assoc, Int.mul_comm (b i) (a i)]
      have p4 : b i * x * (b i * x) = b i * b i * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x (b i) x, ← Int.mul_assoc]
      have p5 : 2 * (a i * b i) * (x * y) = a i * b i * (x * y) + a i * b i * (x * y) := by
        have : (2 : Int) * (a i * b i) = a i * b i + a i * b i := by omega
        rw [this, Int.add_mul]
      rw [p1, p2, p3, p4, p5]
      omega
    rw [sumFin_congr hterm, sumFin_add, sumFin_sub]
    rw [sumFin_mul_right (fun i => a i * a i) (y * y)]
    rw [sumFin_mul_right (fun i => b i * b i) (x * x)]
    have hmid : sumFin n (fun i => 2 * (a i * b i) * (x * y)) =
        2 * sumFin n (fun i => a i * b i) * (x * y) := by
      rw [sumFin_mul_right (fun i => 2 * (a i * b i)) (x * y),
          sumFin_mul_left 2 (fun i => a i * b i)]
    rw [hmid]
  omega

private theorem cauchy_schwarz (n : Nat) (a b : Fin n → Int) :
    sumFin n (fun i => a i * b i) * sumFin n (fun i => a i * b i) ≤
    sumFin n (fun i => a i * a i) * sumFin n (fun i => b i * b i) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    let A := sumFin n (fun i => a i.castSucc * a i.castSucc)
    let B := sumFin n (fun i => b i.castSucc * b i.castSucc)
    let C := sumFin n (fun i => a i.castSucc * b i.castSucc)
    let x := a (Fin.last n)
    let y := b (Fin.last n)
    change (C + x * y) * (C + x * y) ≤ (A + x * x) * (B + y * y)
    have hih : C * C ≤ A * B := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    have hq : A * (y * y) - 2 * C * (x * y) + B * (x * x) ≥ 0 :=
      sumFin_quad_nonneg n (fun i => a i.castSucc) (fun i => b i.castSucc) x y
    have hexp1 : (A + x * x) * (B + y * y) =
        A * B + A * (y * y) + B * (x * x) + (x * y) * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hxy : x * x * (y * y) = (x * y) * (x * y) := by
        rw [Int.mul_assoc, Int.mul_left_comm x y y, ← Int.mul_assoc]
      have hbx : x * x * B = B * (x * x) := Int.mul_comm _ _
      rw [hxy, hbx]
      omega
    have hexp2 : (C + x * y) * (C + x * y) =
        C * C + 2 * C * (x * y) + (x * y) * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : x * y * C = C * (x * y) := Int.mul_comm _ _
      have h2 : 2 * C * (x * y) = C * (x * y) + C * (x * y) := by
        have : (2 : Int) * C = C + C := by omega
        rw [this, Int.add_mul]
      rw [hcomm, h2]
      omega
    omega

-- ============================================================================
-- Section 2: Bilinearity and Algebraic Hodge Index Theorem on ℤ^{1, m}
-- ============================================================================

private theorem inter_symm {m : Nat} (u v : NSVec m) : inter u v = inter v u := by
  simp only [inter]
  rw [Int.mul_comm (u 0) (v 0)]
  congr 1
  exact sumFin_congr (fun i => Int.mul_comm (u i.succ) (v i.succ))

private theorem inter_add_right {m : Nat} (u v w : NSVec m) :
    inter u (fun j => v j + w j) = inter u v + inter u w := by
  simp only [inter]
  rw [Int.mul_add]
  have h : sumFin m (fun i => u i.succ * (v i.succ + w i.succ)) =
      sumFin m (fun i => u i.succ * v i.succ) + sumFin m (fun i => u i.succ * w i.succ) := by
    rw [sumFin_congr (fun i => Int.mul_add (u i.succ) (v i.succ) (w i.succ)), sumFin_add]
  rw [h]
  omega

private theorem inter_sub_right {m : Nat} (u v w : NSVec m) :
    inter u (fun j => v j - w j) = inter u v - inter u w := by
  simp only [inter]
  rw [Int.mul_sub]
  have h : sumFin m (fun i => u i.succ * (v i.succ - w i.succ)) =
      sumFin m (fun i => u i.succ * v i.succ) - sumFin m (fun i => u i.succ * w i.succ) := by
    rw [sumFin_congr (fun i => Int.mul_sub (u i.succ) (v i.succ) (w i.succ)), sumFin_sub]
  rw [h]
  omega

private theorem inter_smul_right {m : Nat} (c : Int) (u v : NSVec m) :
    inter u (fun j => c * v j) = c * inter u v := by
  simp only [inter]
  have h0 : u 0 * (c * v 0) = c * (u 0 * v 0) := by
    rw [Int.mul_left_comm]
  have hs : sumFin m (fun i => u i.succ * (c * v i.succ)) =
      c * sumFin m (fun i => u i.succ * v i.succ) := by
    rw [sumFin_congr (fun i => Int.mul_left_comm (u i.succ) c (v i.succ)), sumFin_mul_left]
  rw [h0, hs, Int.mul_sub]

private theorem inter_linComb_right {m r : Nat} (u : NSVec m) (a : Fin r → Int)
    (C : Fin r → NSVec m) :
    inter u (linComb a C) = sumFin r (fun i => a i * inter u (C i)) := by
  induction r with
  | zero =>
    simp only [linComb, inter, sumFin]
    have h0 : u 0 * 0 = 0 := Int.mul_zero (u 0)
    have hs : sumFin m (fun i => u i.succ * 0) = 0 := by
      rw [sumFin_congr (fun i => Int.mul_zero (u i.succ)), sumFin_zero]
    omega
  | succ r ih =>
    have hsplit : linComb a C = fun j =>
        linComb (fun i => a i.castSucc) (fun i => C i.castSucc) j +
        a (Fin.last r) * C (Fin.last r) j := by
      funext j
      simp only [linComb, sumFin]
    rw [hsplit, inter_add_right, ih, inter_smul_right]
    simp only [sumFin]

private theorem inter_linComb_left {m r : Nat} (a : Fin r → Int)
    (C : Fin r → NSVec m) (v : NSVec m) :
    inter (linComb a C) v = sumFin r (fun i => a i * inter (C i) v) := by
  rw [inter_symm, inter_linComb_right]
  exact sumFin_congr (fun i => by rw [inter_symm])

private theorem hodge_ortho (m : Nat) (H D : NSVec m) (hH : selfInter H > 0)
    (hHD : inter H D = 0) :
    selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ j, D j = 0) := by
  let h0 := H 0
  let d0 := D 0
  let A := sumFin m (fun i => H i.succ * H i.succ)
  let B := sumFin m (fun i => D i.succ * D i.succ)
  let C := sumFin m (fun i => H i.succ * D i.succ)
  have hH_def : selfInter H = h0 * h0 - A := rfl
  have hD_def : selfInter D = d0 * d0 - B := rfl
  have hHD_def : inter H D = h0 * d0 - C := rfl
  have hA_nonneg : A ≥ 0 := sumFin_sq_nonneg (fun i => H i.succ)
  have hB_nonneg : B ≥ 0 := sumFin_sq_nonneg (fun i => D i.succ)
  have hh0_sq_pos : h0 * h0 > 0 := by omega
  have hh0_ne : h0 ≠ 0 := by
    intro hz
    have : h0 * h0 = 0 := by rw [hz]; rfl
    omega
  have hcs : C * C ≤ A * B := cauchy_schwarz m (fun i => H i.succ) (fun i => D i.succ)
  have h_eq : h0 * d0 = C := by omega
  have h_mul : (h0 * h0) * selfInter D = C * C - (h0 * h0) * B := by
    rw [hD_def, Int.mul_sub]
    have h1 : h0 * h0 * (d0 * d0) = (h0 * d0) * (h0 * d0) := by
      rw [Int.mul_assoc, Int.mul_left_comm h0 d0 d0, ← Int.mul_assoc]
    rw [h1, h_eq]
  have h_le : (h0 * h0) * selfInter D ≤ -(selfInter H * B) := by
    rw [h_mul, hH_def, Int.sub_mul]
    omega
  have hHB_nonneg : selfInter H * B ≥ 0 := Int.mul_nonneg (by omega) hB_nonneg
  have hD_le : selfInter D ≤ 0 := by
    by_cases hpos : selfInter D > 0
    · have : (h0 * h0) * selfInter D > 0 := Int.mul_pos hh0_sq_pos hpos
      omega
    · omega
  refine ⟨hD_le, ⟨?_, ?_⟩⟩
  · intro hD0
    rw [hD0, Int.mul_zero] at h_le
    have hHB0 : selfInter H * B = 0 := by omega
    have hB0 : B = 0 := by
      rcases Int.mul_eq_zero.mp hHB0 with h1 | h2
      · omega
      · exact h2
    have hDsucc : ∀ i : Fin m, D i.succ = 0 := sumFin_sq_eq_zero (fun i => D i.succ) hB0
    have hC0 : C = 0 := by
      have hc : ∀ i : Fin m, H i.succ * D i.succ = 0 := fun i => by rw [hDsucc i, Int.mul_zero]
      exact (sumFin_congr hc).trans (sumFin_zero m)
    rw [hC0] at h_eq
    have hd0 : d0 = 0 := by
      rcases Int.mul_eq_zero.mp h_eq with h1 | h2
      · exact absurd h1 hh0_ne
      · exact h2
    intro j
    refine Fin.cases ?_ ?_ j
    · exact hd0
    · exact hDsucc
  · intro hzero
    rw [hD_def]
    have h0' : d0 = 0 := hzero 0
    have hB0 : B = 0 := by
      have : ∀ i : Fin m, D i.succ * D i.succ = 0 := fun i => by rw [hzero i.succ]; rfl
      exact (sumFin_congr this).trans (sumFin_zero m)
    rw [h0', hB0]
    rfl

private theorem hodge_index (m : Nat) (H D : NSVec m) (hH : selfInter H > 0) :
    inter H D * inter H D ≥ selfInter H * selfInter D ∧
    (inter H D = 0 → selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ j, D j = 0)) := by
  refine ⟨?_, fun hHD => hodge_ortho m H D hH hHD⟩
  let W : NSVec m := fun j => inter H D * H j - selfInter H * D j
  have hHW : inter H W = 0 := by
    show inter H (fun j => inter H D * H j - selfInter H * D j) = 0
    rw [inter_sub_right, inter_smul_right, inter_smul_right]
    change inter H D * selfInter H - selfInter H * inter H D = 0
    rw [Int.mul_comm (inter H D) (selfInter H)]
    omega
  have hW_le : selfInter W ≤ 0 := (hodge_ortho m H W hH hHW).1
  have hW_val : selfInter W = selfInter H * (selfInter H * selfInter D - inter H D * inter H D) := by
    have h1 : selfInter W = inter W W := rfl
    rw [h1]
    show inter W (fun j => inter H D * H j - selfInter H * D j) = _
    rw [inter_sub_right, inter_smul_right, inter_smul_right]
    have hWH : inter W H = 0 := (inter_symm W H).trans hHW
    rw [hWH, Int.mul_zero]
    have hWD : inter W D = inter H D * inter H D - selfInter H * selfInter D := by
      rw [inter_symm]
      show inter D (fun j => inter H D * H j - selfInter H * D j) = _
      rw [inter_sub_right, inter_smul_right, inter_smul_right]
      rw [inter_symm D H]
      rfl
    rw [hWD]
    rw [Int.zero_sub, Int.mul_sub, Int.mul_sub]
    omega
  rw [hW_val] at hW_le
  by_cases hlt : inter H D * inter H D < selfInter H * selfInter D
  · have hpos : selfInter H * selfInter D - inter H D * inter H D > 0 := by omega
    have : selfInter H * (selfInter H * selfInter D - inter H D * inter H D) > 0 :=
      Int.mul_pos hH hpos
    omega
  · omega

-- ============================================================================
-- Section 3: (-2)-Curve Linear Independence and Constructive Dimension Bound
-- ============================================================================

private theorem negTwo_linIndep {m r : Nat} (S : GenTypeSurface m) (C : Fin r → NSVec m)
    (hcfg : IsNegTwoConfig S C) : IsZLinIndep C := by
  intro a ha
  let p : Fin r → Int := fun i => if a i ≥ 0 then a i else 0
  let q : Fin r → Int := fun i => if a i ≥ 0 then 0 else -a i
  have hp_nonneg : ∀ i, p i ≥ 0 := fun i => by
    dsimp [p]; split <;> omega
  have hq_nonneg : ∀ i, q i ≥ 0 := fun i => by
    dsimp [q]; split <;> omega
  have ha_split : ∀ i, a i = p i - q i := fun i => by
    dsimp [p, q]; split <;> omega
  have hpq_zero : ∀ i, p i * q i = 0 := fun i => by
    dsimp [p, q]; split <;> simp
  let Dp : NSVec m := linComb p C
  let Dq : NSVec m := linComb q C
  have hDp_eq_Dq : Dp = Dq := by
    funext j
    have hj := ha j
    have hsub : linComb a C j = Dp j - Dq j := by
      simp only [linComb, Dp, Dq]
      rw [← sumFin_sub]
      refine sumFin_congr (fun i => ?_)
      rw [ha_split i, Int.sub_mul]
    omega
  have hK_sq_pos : selfInter S.K > 0 := by
    have := S.K_sq
    have := S.m_le_eight
    omega
  have hKC_zero : ∀ i, inter S.K (C i) = 0 := by
    intro i
    have hrat := (hcfg.1 i).1
    have hsq := (hcfg.1 i).2
    have hadj := hrat.1
    omega
  have hKDp : inter S.K Dp = 0 := by
    dsimp [Dp]
    rw [inter_linComb_right]
    have hz : ∀ i, p i * inter S.K (C i) = 0 := fun i => by rw [hKC_zero i, Int.mul_zero]
    exact (sumFin_congr hz).trans (sumFin_zero r)
  have hDp_sq_nonneg : selfInter Dp ≥ 0 := by
    have h1 : selfInter Dp = inter Dp Dq := by rw [← hDp_eq_Dq]; rfl
    rw [h1]
    dsimp [Dp, Dq]
    rw [inter_linComb_left]
    refine sumFin_nonneg (fun i => ?_)
    rw [inter_linComb_right, ← sumFin_mul_left]
    refine sumFin_nonneg (fun j => ?_)
    by_cases hij : i = j
    · subst hij
      have : p i * (q i * inter (C i) (C i)) = (p i * q i) * inter (C i) (C i) := by
        rw [Int.mul_assoc]
      rw [this, hpq_zero i, Int.zero_mul]
      omega
    · have hcij : inter (C i) (C j) ≥ 0 := hcfg.2 i j hij
      exact Int.mul_nonneg (hp_nonneg i) (Int.mul_nonneg (hq_nonneg j) hcij)
  have h_hodge := hodge_ortho m S.K Dp hK_sq_pos hKDp
  have hDp_sq_zero : selfInter Dp = 0 := by omega
  have hDp_zero : ∀ j, Dp j = 0 := h_hodge.2.mp hDp_sq_zero
  have hHDp_zero : inter S.H Dp = 0 := by
    simp only [inter]
    rw [hDp_zero 0, Int.mul_zero]
    have hs : sumFin m (fun i => S.H i.succ * Dp i.succ) = 0 := by
      rw [sumFin_congr (fun i => by rw [hDp_zero i.succ, Int.mul_zero]), sumFin_zero]
    omega
  have hHDp_sum : sumFin r (fun i => p i * inter S.H (C i)) = 0 := by
    rw [← inter_linComb_right S.H p C]
    exact hHDp_zero
  have hp_zero : ∀ i, p i = 0 := by
    have hterm_zero := sumFin_eq_zero_of_nonneg
      (fun i => Int.mul_nonneg (hp_nonneg i) (by have := (hcfg.1 i).1.2.2; omega)) hHDp_sum
    intro i
    rcases Int.mul_eq_zero.mp (hterm_zero i) with h1 | h2
    · exact h1
    · have := (hcfg.1 i).1.2.2; omega
  have hHDq_sum : sumFin r (fun i => q i * inter S.H (C i)) = 0 := by
    rw [← inter_linComb_right S.H q C]
    show inter S.H Dq = 0
    rw [← hDp_eq_Dq]
    exact hHDp_zero
  have hq_zero : ∀ i, q i = 0 := by
    have hterm_zero := sumFin_eq_zero_of_nonneg
      (fun i => Int.mul_nonneg (hq_nonneg i) (by have := (hcfg.1 i).1.2.2; omega)) hHDq_sum
    intro i
    rcases Int.mul_eq_zero.mp (hterm_zero i) with h1 | h2
    · exact h1
    · have := (hcfg.1 i).1.2.2; omega
  intro i
  rw [ha_split i, hp_zero i, hq_zero i]
  rfl

/-- Constructive search for a nonzero entry of `f : Fin r → Int`. -/
private def findNonzero : (r : Nat) → (Fin r → Int) → Option (Fin r)
  | 0, _ => none
  | r + 1, f =>
    if f (Fin.last r) ≠ 0 then some (Fin.last r)
    else (findNonzero r (fun i => f i.castSucc)).map Fin.castSucc

private theorem findNonzero_some {r : Nat} {f : Fin r → Int} {p : Fin r}
    (h : findNonzero r f = some p) : f p ≠ 0 := by
  induction r with
  | zero => simp [findNonzero] at h
  | succ r ih =>
    simp only [findNonzero] at h
    split at h
    · rename_i hne
      injection h with hp
      subst hp
      exact hne
    · cases hf : findNonzero r (fun i => f i.castSucc) with
      | none => rw [hf] at h; simp at h
      | some q =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ih hf

private theorem findNonzero_none {r : Nat} {f : Fin r → Int}
    (h : findNonzero r f = none) : ∀ i, f i = 0 := by
  induction r with
  | zero => intro i; exact Fin.elim0 i
  | succ r ih =>
    simp only [findNonzero] at h
    split at h
    · simp at h
    · rename_i hlast
      have hlast0 : f (Fin.last r) = 0 := by
        by_cases h0 : f (Fin.last r) = 0
        · exact h0
        · exact absurd h0 hlast
      cases hf : findNonzero r (fun i => f i.castSucc) with
      | some q => rw [hf] at h; simp at h
      | none =>
        intro i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast0
        · exact ih hf

/-- Order-preserving embedding `Fin r → Fin (r + 1)` skipping index `p`. -/
private def skipIdx {r : Nat} (p : Fin (r + 1)) (k : Fin r) : Fin (r + 1) :=
  if k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- Insert value `v` at index `p` and place `b` on the remaining indices. -/
private def insertAt {r : Nat} (p : Fin (r + 1)) (v : Int) (b : Fin r → Int)
    (i : Fin (r + 1)) : Int :=
  if h1 : i.val < p.val then b ⟨i.val, by omega⟩
  else if h2 : i.val = p.val then v
  else b ⟨i.val - 1, by omega⟩

private theorem insertAt_self {r : Nat} (p : Fin (r + 1)) (v : Int) (b : Fin r → Int) :
    insertAt p v b p = v := by
  simp only [insertAt]
  have h1 : ¬ p.val < p.val := by omega
  simp [h1]

private theorem insertAt_skipIdx {r : Nat} (p : Fin (r + 1)) (v : Int) (b : Fin r → Int)
    (k : Fin r) : insertAt p v b (skipIdx p k) = b k := by
  simp only [skipIdx, insertAt]
  by_cases hlt : k.val < p.val
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have h1 : ¬ k.val + 1 < p.val := by omega
    have h2 : k.val + 1 ≠ p.val := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1

private theorem sumFin_skipIdx {r : Nat} (p : Fin (r + 1)) (f : Fin (r + 1) → Int) :
    sumFin (r + 1) f = f p + sumFin r (fun k => f (skipIdx p k)) := by
  induction r with
  | zero =>
    have hp : p = 0 := by apply Fin.ext; omega
    subst hp
    simp [sumFin]
  | succ r ih =>
    refine Fin.lastCases ?_ ?_ p
    · have hcongr : sumFin (r + 1) (fun k => f (skipIdx (Fin.last (r + 1)) k)) =
          sumFin (r + 1) (fun k => f k.castSucc) := by
        refine sumFin_congr (fun k => congrArg f ?_)
        apply Fin.ext
        simp [skipIdx]
      rw [hcongr]
      change sumFin (r + 1) (fun i => f i.castSucc) + f (Fin.last (r + 1)) = _
      omega
    · intro p0
      have hih := ih p0 (fun i => f i.castSucc)
      have hlast : skipIdx p0.castSucc (Fin.last r) = Fin.last (r + 1) := by
        apply Fin.ext
        simp only [skipIdx]
        have hlt : ¬ r < p0.val := by
          have := p0.isLt
          omega
        simp [hlt]
      have hcast : ∀ k : Fin r, skipIdx p0.castSucc k.castSucc = (skipIdx p0 k).castSucc := by
        intro k
        apply Fin.ext
        simp only [skipIdx]
        by_cases hlt : k.val < p0.val
        · simp [hlt]
        · simp [hlt]
      change sumFin (r + 1) (fun i => f i.castSucc) + f (Fin.last (r + 1)) =
        f p0.castSucc + (sumFin r (fun k => f (skipIdx p0.castSucc k.castSucc)) +
          f (skipIdx p0.castSucc (Fin.last r)))
      rw [hih, hlast, sumFin_congr (fun k => congrArg f (hcast k))]
      omega

private theorem dep_of_gt : ∀ (n r : Nat) (V : Fin r → Fin n → Int),
    n < r → ∃ a : Fin r → Int, (∃ i, a i ≠ 0) ∧ ∀ j : Fin n, sumFin r (fun i => a i * V i j) = 0 := by
  intro n
  induction n with
  | zero =>
    intro r V hlt
    let i0 : Fin r := ⟨0, hlt⟩
    refine ⟨fun i => if i = i0 then 1 else 0, ⟨i0, by simp⟩, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro r V hlt
    let c : Fin r → Int := fun i => V i (Fin.last n)
    cases hfind : findNonzero r c with
    | none =>
      have hc0 : ∀ i, V i (Fin.last n) = 0 := findNonzero_none hfind
      have hlt' : n < r := by omega
      rcases ih r (fun i j => V i j.castSucc) hlt' with ⟨a, ⟨i0, hi0⟩, hsum⟩
      refine ⟨a, ⟨i0, hi0⟩, ?_⟩
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [sumFin_congr (fun i => by rw [hc0 i, Int.mul_zero]), sumFin_zero]
      · exact hsum
    | some p =>
      have hcp_ne : c p ≠ 0 := findNonzero_some hfind
      cases r with
      | zero => omega
      | succ r' =>
        have hlt' : n < r' := by omega
        let W : Fin r' → Fin n → Int := fun k j =>
          c p * V (skipIdx p k) j.castSucc - c (skipIdx p k) * V p j.castSucc
        rcases ih r' W hlt' with ⟨b, ⟨k0, hk0⟩, hWsum⟩
        let a : Fin (r' + 1) → Int :=
          insertAt p (-(sumFin r' (fun k => b k * c (skipIdx p k)))) (fun k => c p * b k)
        have ha_p : a p = -(sumFin r' (fun k => b k * c (skipIdx p k))) := insertAt_self p _ _
        have ha_s : ∀ k : Fin r', a (skipIdx p k) = c p * b k := fun k => insertAt_skipIdx p _ _ k
        refine ⟨a, ⟨skipIdx p k0, ?_⟩, ?_⟩
        · rw [ha_s k0]
          intro h0
          rcases Int.mul_eq_zero.mp h0 with h1 | h2
          · exact hcp_ne h1
          · exact hk0 h2
        · intro j
          rw [sumFin_skipIdx p (fun i => a i * V i j), ha_p]
          have hrest : sumFin r' (fun k => a (skipIdx p k) * V (skipIdx p k) j) =
              sumFin r' (fun k => c p * b k * V (skipIdx p k) j) :=
            sumFin_congr (fun k => by rw [ha_s k])
          rw [hrest]
          refine Fin.lastCases ?_ ?_ j
          · change -(sumFin r' (fun k => b k * c (skipIdx p k))) * c p +
              sumFin r' (fun k => c p * b k * c (skipIdx p k)) = 0
            have h1 : sumFin r' (fun k => c p * b k * c (skipIdx p k)) =
                c p * sumFin r' (fun k => b k * c (skipIdx p k)) := by
              rw [sumFin_congr (fun k => Int.mul_assoc (c p) (b k) (c (skipIdx p k))),
                  sumFin_mul_left]
            rw [h1, Int.neg_mul, Int.mul_comm (sumFin r' (fun k => b k * c (skipIdx p k))) (c p)]
            omega
          · intro j0
            have h1 : -(sumFin r' (fun k => b k * c (skipIdx p k))) * V p j0.castSucc +
                sumFin r' (fun k => c p * b k * V (skipIdx p k) j0.castSucc) =
                sumFin r' (fun k => b k * W k j0) := by
              rw [Int.neg_mul, ← sumFin_mul_right]
              have hsub : sumFin r' (fun k => c p * b k * V (skipIdx p k) j0.castSucc) -
                  sumFin r' (fun k => b k * c (skipIdx p k) * V p j0.castSucc) =
                  sumFin r' (fun k => b k * W k j0) := by
                rw [← sumFin_sub]
                refine sumFin_congr (fun k => ?_)
                dsimp [W]
                rw [Int.mul_sub]
                have p1 : c p * b k * V (skipIdx p k) j0.castSucc =
                    b k * (c p * V (skipIdx p k) j0.castSucc) := by
                  rw [Int.mul_comm (c p) (b k), Int.mul_assoc]
                have p2 : b k * c (skipIdx p k) * V p j0.castSucc =
                    b k * (c (skipIdx p k) * V p j0.castSucc) := by
                  rw [Int.mul_assoc]
                rw [p1, p2]
              omega
            rw [h1, hWsum j0]

private theorem negTwo_card_le {m r : Nat} (S : GenTypeSurface m) (C : Fin r → NSVec m)
    (hcfg : IsNegTwoConfig S C) (hind : IsZLinIndep C) : r ≤ m := by
  by_cases hle : r ≤ m
  · exact hle
  · exfalso
    have hlt : m + 1 < r + 1 := by omega
    let V : Fin (r + 1) → NSVec m := Fin.cases S.K C
    rcases dep_of_gt (m + 1) (r + 1) V hlt with ⟨a, ⟨i0, hi0⟩, hsum⟩
    have hV0 : V 0 = S.K := rfl
    have hVs : ∀ i : Fin r, V i.succ = C i := fun _ => rfl
    have hKC_zero : ∀ i : Fin r, inter S.K (C i) = 0 := by
      intro i
      have := (hcfg.1 i).1.1
      have := (hcfg.1 i).2
      omega
    have hlin0 : linComb a V = fun _ => 0 := funext hsum
    have hK_lin : inter S.K (linComb a V) = 0 := by
      rw [hlin0]
      simp only [inter]
      rw [Int.mul_zero]
      have hs : sumFin m (fun i => S.K i.succ * 0) = 0 := by
        rw [sumFin_congr (fun i => Int.mul_zero (S.K i.succ)), sumFin_zero]
      omega
    rw [inter_linComb_right] at hK_lin
    rw [sumFin_skipIdx 0 (fun i => a i * inter S.K (V i))] at hK_lin
    have hskip0 : ∀ k : Fin r, skipIdx (0 : Fin (r + 1)) k = k.succ := fun k => by
      apply Fin.ext
      simp [skipIdx]
    have hrest0 : sumFin r (fun k => a (skipIdx (0 : Fin (r + 1)) k) *
        inter S.K (V (skipIdx (0 : Fin (r + 1)) k))) = 0 := by
      have hz : ∀ k : Fin r, a (skipIdx (0 : Fin (r + 1)) k) *
          inter S.K (V (skipIdx (0 : Fin (r + 1)) k)) = 0 := by
        intro k
        rw [hskip0 k, hVs k, hKC_zero k, Int.mul_zero]
      exact (sumFin_congr hz).trans (sumFin_zero r)
    rw [hrest0, hV0] at hK_lin
    have hK_sq_pos : selfInter S.K > 0 := by
      have := S.K_sq
      have := S.m_le_eight
      omega
    have ha0 : a 0 = 0 := by
      change a 0 * selfInter S.K + 0 = 0 at hK_lin
      have hmul : a 0 * selfInter S.K = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with h1 | h2
      · exact h1
      · omega
    have hC_sum : ∀ j, linComb (fun k => a k.succ) C j = 0 := by
      intro j
      have hj := hsum j
      rw [sumFin_skipIdx 0 (fun i => a i * V i j), ha0, Int.zero_mul] at hj
      have hcongr : sumFin r (fun k => a (skipIdx (0 : Fin (r + 1)) k) *
          V (skipIdx (0 : Fin (r + 1)) k) j) =
          sumFin r (fun k => a k.succ * C k j) :=
        sumFin_congr (fun k => by rw [hskip0 k, hVs k])
      rw [hcongr] at hj
      simp only [linComb]
      omega
    have ha_succ : ∀ k : Fin r, a k.succ = 0 := hind (fun k => a k.succ) hC_sum
    refine Fin.cases ?_ ?_ i0 hi0
    · exact fun h => h ha0
    · exact fun k h => h (ha_succ k)

-- ============================================================================
-- Section 4: Standard Surfaces of General Type and Explicit k ∈ {0, ..., 8}
-- ============================================================================

private def canonicalK (m : Nat) : NSVec m :=
  fun j => if j.val = 0 then 3 else -1

private def stdAmple (m : Nat) : NSVec m :=
  fun j => if j.val = 0 then 100 else -((m + 1 - j.val : Nat) : Int)

private theorem int_even_sq_sub_three (x : Int) : ∃ t : Int, x * x - 3 * x = 2 * t := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hfac : x * x - 3 * x = x * (x - 3) := by
    rw [Int.mul_sub, Int.mul_comm 3 x]
  rcases hmod with h0 | h1
  · let q := x / 2
    have hx : x = 2 * q := by omega
    refine ⟨q * (x - 3), ?_⟩
    rw [hfac]
    calc x * (x - 3) = (2 * q) * (x - 3) := by rw [hx]
      _ = 2 * (q * (x - 3)) := Int.mul_assoc 2 q (x - 3)
  · let q := (x - 3) / 2
    have hx : x - 3 = 2 * q := by omega
    refine ⟨x * q, ?_⟩
    rw [hfac]
    calc x * (x - 3) = x * (2 * q) := by rw [hx]
      _ = 2 * (x * q) := Int.mul_left_comm x 2 q

private theorem int_even_sq_add_self (x : Int) : ∃ t : Int, x * x + x = 2 * t := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hfac : x * x + x = x * (x + 1) := by
    rw [Int.mul_add, Int.mul_one]
  rcases hmod with h0 | h1
  · let q := x / 2
    have hx : x = 2 * q := by omega
    refine ⟨q * (x + 1), ?_⟩
    rw [hfac]
    calc x * (x + 1) = (2 * q) * (x + 1) := by rw [hx]
      _ = 2 * (q * (x + 1)) := Int.mul_assoc 2 q (x + 1)
  · let q := (x + 1) / 2
    have hx : x + 1 = 2 * q := by omega
    refine ⟨x * q, ?_⟩
    rw [hfac]
    calc x * (x + 1) = x * (2 * q) := by rw [hx]
      _ = 2 * (x * q) := Int.mul_left_comm x 2 q

private theorem sumFin_even {n : Nat} (f : Fin n → Int) (h : ∀ i, ∃ t : Int, f i = 2 * t) :
    ∃ T : Int, sumFin n f = 2 * T := by
  induction n with
  | zero => exact ⟨0, by simp [sumFin]⟩
  | succ n ih =>
    rcases ih (fun i => f i.castSucc) (fun i => h i.castSucc) with ⟨T1, hT1⟩
    rcases h (Fin.last n) with ⟨T2, hT2⟩
    refine ⟨T1 + T2, ?_⟩
    simp only [sumFin]
    rw [hT1, hT2]
    omega

private theorem sumFin_const (n : Nat) (c : Int) : sumFin n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    have hsucc : ((n + 1 : Nat) : Int) * c = (n : Int) * c + c := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    rw [hsucc]

private theorem sumFin_bound_le {n : Nat} {f : Fin n → Int} {B : Int}
    (h : ∀ i, f i ≤ B) : sumFin n f ≤ (n : Int) * B := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    have hsucc : ((n + 1 : Nat) : Int) * B = (n : Int) * B + B := by
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

private def mkStdSurface (m : Nat) (hm : m ≤ 8) : GenTypeSurface m where
  m_le_eight := hm
  K := canonicalK m
  H := stdAmple m
  K_sq := by
    simp only [selfInter, inter, canonicalK]
    have h0 : (if (0 : Fin (m + 1)).val = 0 then (3 : Int) else -1) = 3 := rfl
    have hs : ∀ i : Fin m, (if i.succ.val = 0 then (3 : Int) else -1) *
        (if i.succ.val = 0 then (3 : Int) else -1) = 1 := by
      intro i
      simp
    rw [h0, sumFin_congr hs, sumFin_const]
    omega
  K_char := by
    intro v
    have hsplit : selfInter v - inter (canonicalK m) v =
        (v 0 * v 0 - 3 * v 0) - sumFin m (fun i => v i.succ * v i.succ + v i.succ) := by
      simp only [selfInter, inter, canonicalK]
      have h0 : (if (0 : Fin (m + 1)).val = 0 then (3 : Int) else -1) = 3 := rfl
      rw [h0]
      have hs : sumFin m (fun i => v i.succ * v i.succ) -
          sumFin m (fun i => (if i.succ.val = 0 then (3 : Int) else -1) * v i.succ) =
          sumFin m (fun i => v i.succ * v i.succ + v i.succ) := by
        rw [← sumFin_sub]
        refine sumFin_congr (fun i => ?_)
        simp
      omega
    rw [hsplit]
    rcases int_even_sq_sub_three (v 0) with ⟨t0, ht0⟩
    rcases sumFin_even (fun i : Fin m => v i.succ * v i.succ + v i.succ)
      (fun i => int_even_sq_add_self (v i.succ)) with ⟨ts, hts⟩
    exact ⟨t0 - ts, by omega⟩
  H_sq_pos := by
    simp only [selfInter, inter, stdAmple]
    have h0 : (if (0 : Fin (m + 1)).val = 0 then (100 : Int)
        else -((m + 1 - (0 : Fin (m + 1)).val : Nat) : Int)) = 100 := rfl
    rw [h0]
    have hle : sumFin m (fun i =>
        (if i.succ.val = 0 then (100 : Int) else -((m + 1 - i.succ.val : Nat) : Int)) *
        (if i.succ.val = 0 then (100 : Int) else -((m + 1 - i.succ.val : Nat) : Int))) ≤
        (m : Int) * 64 := by
      refine sumFin_bound_le (fun i => ?_)
      have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne, ↓reduceIte, Int.neg_mul_neg]
      have hval' : ((m + 1 - i.succ.val : Nat) : Int) ≤ 8 := by omega
      have hval0 : ((m + 1 - i.succ.val : Nat) : Int) ≥ 0 := by omega
      exact Int.mul_le_mul hval' hval' hval0 (by omega)
    omega
  HK_pos := by
    simp only [inter, stdAmple, canonicalK]
    have h0a : (if (0 : Fin (m + 1)).val = 0 then (100 : Int)
        else -((m + 1 - (0 : Fin (m + 1)).val : Nat) : Int)) = 100 := rfl
    have h0b : (if (0 : Fin (m + 1)).val = 0 then (3 : Int) else -1) = 3 := rfl
    rw [h0a, h0b]
    have hle : sumFin m (fun i =>
        (if i.succ.val = 0 then (100 : Int) else -((m + 1 - i.succ.val : Nat) : Int)) *
        (if i.succ.val = 0 then (3 : Int) else -1)) ≤ (m : Int) * 8 := by
      refine sumFin_bound_le (fun i => ?_)
      have hne : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne, ↓reduceIte, Int.neg_mul_neg, Int.mul_one]
      omega
    omega

private def rootDiff (m : Nat) (idx : Nat) : NSVec m :=
  fun j => if j.val = idx + 1 then 1 else if j.val = idx + 2 then -1 else 0

private def e8ExtraRoot : NSVec 8 :=
  fun j => if j.val = 0 then 1 else if j.val ≤ 3 then -1 else 0

private theorem sumFin_single {n : Nat} (p : Fin n) (f : Fin n → Int)
    (h : ∀ i, i ≠ p → f i = 0) : sumFin n f = f p := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    simp only [sumFin]
    refine Fin.lastCases ?_ ?_ p h
    · intro h'
      have hz : sumFin n (fun i => f i.castSucc) = 0 := by
        refine (sumFin_congr (fun i => h' i.castSucc ?_)).trans (sumFin_zero n)
        intro heq
        have hval : i.val = n := congrArg Fin.val heq
        have hi : i.val < n := i.isLt
        omega
      omega
    · intro p0 h'
      have hlast : f (Fin.last n) = 0 := by
        refine h' (Fin.last n) ?_
        intro heq
        have hval : n = p0.val := congrArg Fin.val heq
        have hp : p0.val < n := p0.isLt
        omega
      have hih := ih p0 (fun i => f i.castSucc) (fun i hi => h' i.castSucc (fun heq => by
        apply hi
        apply Fin.ext
        have hval : i.castSucc.val = p0.castSucc.val := congrArg Fin.val heq
        exact hval))
      omega

private theorem sumFin_pair {n : Nat} (p q : Fin n) (hpq : p ≠ q) (f : Fin n → Int)
    (h : ∀ i, i ≠ p → i ≠ q → f i = 0) : sumFin n f = f p + f q := by
  have hdecomp : ∀ i : Fin n, f i = (if i = p then f p else 0) + (if i = q then f q else 0) := by
    intro i
    by_cases hip : i = p
    · subst hip
      simp [hpq]
    · by_cases hiq : i = q
      · subst hiq
        simp [hip]
      · simp [hip, hiq, h i hip hiq]
  rw [sumFin_congr hdecomp, sumFin_add]
  have h1 : sumFin n (fun i => if i = p then f p else 0) = f p := by
    have := sumFin_single p (fun i => if i = p then f p else 0) (fun i hi => by simp [hi])
    simpa using this
  have h2 : sumFin n (fun i => if i = q then f q else 0) = f q := by
    have := sumFin_single q (fun i => if i = q then f q else 0) (fun i hi => by simp [hi])
    simpa using this
  rw [h1, h2]

private theorem inter_rootDiff_eval {m : Nat} (u : NSVec m) (idx : Nat) (hidx : idx + 1 < m) :
    inter u (rootDiff m idx) = u ⟨idx + 2, by omega⟩ - u ⟨idx + 1, by omega⟩ := by
  simp only [inter, rootDiff]
  have h0 : (if (0 : Fin (m + 1)).val = idx + 1 then (1 : Int)
      else if (0 : Fin (m + 1)).val = idx + 2 then -1 else 0) = 0 := by
    simp
  rw [h0, Int.mul_zero]
  let p : Fin m := ⟨idx, by omega⟩
  let q : Fin m := ⟨idx + 1, hidx⟩
  have hpq : p ≠ q := by
    intro heq
    have := congrArg Fin.val heq
    dsimp [p, q] at this
    omega
  have hpair := sumFin_pair p q hpq
    (fun i : Fin m => u i.succ * (if i.succ.val = idx + 1 then (1 : Int)
      else if i.succ.val = idx + 2 then -1 else 0))
    (fun i hip hiq => by
      have h1 : i.val ≠ idx := by
        intro heq; apply hip; apply Fin.ext; exact heq
      have h2 : i.val ≠ idx + 1 := by
        intro heq; apply hiq; apply Fin.ext; exact heq
      simp [h1, h2])
  rw [hpair]
  have hp_val : p.succ = ⟨idx + 1, by omega⟩ := rfl
  have hq_val : q.succ = ⟨idx + 2, by omega⟩ := rfl
  have hp_eq : p.succ.val = idx + 1 := rfl
  have hq_eq : q.succ.val = idx + 2 := rfl
  have hne : idx + 2 ≠ idx + 1 := by omega
  simp only [hp_eq, hq_eq, hne, ↓reduceIte, Int.mul_one]
  rw [hp_val, hq_val]
  have hneg : u ⟨idx + 2, by omega⟩ * (-1 : Int) = -u ⟨idx + 2, by omega⟩ := by
    rw [Int.mul_neg, Int.mul_one]
  rw [hneg]
  omega

private theorem rootDiff_isSmoothRat {m : Nat} (hm : m ≤ 8) (idx : Nat) (hidx : idx + 1 < m) :
    IsSmoothRatCurve (mkStdSurface m hm) (rootDiff m idx) ∧
    selfInter (rootDiff m idx) = -2 := by
  have hK : inter (mkStdSurface m hm).K (rootDiff m idx) = 0 := by
    rw [inter_rootDiff_eval _ idx hidx]
    simp only [mkStdSurface, canonicalK]
    simp
  have hsq : selfInter (rootDiff m idx) = -2 := by
    show inter (rootDiff m idx) (rootDiff m idx) = -2
    rw [inter_rootDiff_eval _ idx hidx]
    simp only [rootDiff]
    simp
  have hH : inter (mkStdSurface m hm).H (rootDiff m idx) > 0 := by
    rw [inter_rootDiff_eval _ idx hidx]
    simp only [mkStdSurface, stdAmple]
    have h1 : idx + 2 ≠ 0 := by omega
    have h2 : idx + 1 ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    omega
  exact ⟨⟨by omega, by omega, hH⟩, hsq⟩

private theorem rootDiff_inter_nonneg {m : Nat} (i j : Nat) (hj : j + 1 < m)
    (hij : i ≠ j) : inter (rootDiff m i) (rootDiff m j) ≥ 0 := by
  rw [inter_rootDiff_eval _ j hj]
  simp only [rootDiff]
  split <;> split <;> omega

private theorem e8ExtraRoot_isSmoothRat :
    IsSmoothRatCurve (mkStdSurface 8 (Nat.le_refl 8)) e8ExtraRoot ∧
    selfInter e8ExtraRoot = -2 := by
  have hK : inter (mkStdSurface 8 (Nat.le_refl 8)).K e8ExtraRoot = 0 := by decide
  have hsq : selfInter e8ExtraRoot = -2 := by decide
  have hH : inter (mkStdSurface 8 (Nat.le_refl 8)).H e8ExtraRoot > 0 := by decide
  exact ⟨⟨by omega, by omega, hH⟩, hsq⟩

private theorem e8ExtraRoot_inter_rootDiff (idx : Nat) (hidx : idx < 7) :
    inter (rootDiff 8 idx) e8ExtraRoot ≥ 0 := by
  rw [inter_symm, inter_rootDiff_eval e8ExtraRoot idx (by omega)]
  simp only [e8ExtraRoot]
  have h1 : idx + 2 ≠ 0 := by omega
  have h2 : idx + 1 ≠ 0 := by omega
  simp only [h1, h2, ↓reduceIte]
  split <;> split <;> omega

private theorem exists_negTwoConfig (k : Nat) (hk : k ≤ 8) :
    ∃ (m : Nat) (S : GenTypeSurface m) (C : Fin k → NSVec m), IsNegTwoConfig S C := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨0, mkStdSurface 0 (by omega), Fin.elim0,
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  · by_cases hk8 : k = 8
    · subst hk8
      let S := mkStdSurface 8 (Nat.le_refl 8)
      let C : Fin 8 → NSVec 8 := fun i =>
        if i.val < 7 then rootDiff 8 i.val else e8ExtraRoot
      refine ⟨8, S, C, ⟨?_, ?_⟩⟩
      · intro i
        dsimp [C]
        split
        · rename_i hlt
          exact rootDiff_isSmoothRat (Nat.le_refl 8) i.val (by omega)
        · exact e8ExtraRoot_isSmoothRat
      · intro i j hij
        dsimp [C]
        split <;> split
        · rename_i hi hj
          exact rootDiff_inter_nonneg i.val j.val (by omega) (fun h => hij (Fin.ext h))
        · rename_i hi _
          exact e8ExtraRoot_inter_rootDiff i.val hi
        · rename_i _ hj
          rw [inter_symm]
          exact e8ExtraRoot_inter_rootDiff j.val hj
        · exfalso
          apply hij
          apply Fin.ext
          omega
    · have hm : k + 1 ≤ 8 := by omega
      let S := mkStdSurface (k + 1) hm
      let C : Fin k → NSVec (k + 1) := fun i => rootDiff (k + 1) i.val
      refine ⟨k + 1, S, C, ⟨?_, ?_⟩⟩
      · intro i
        exact rootDiff_isSmoothRat hm i.val (by omega)
      · intro i j hij
        exact rootDiff_inter_nonneg i.val j.val (by omega) (fun h => hij (Fin.ext h))

-- ============================================================================
-- Section 5: Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_292055.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Part 1: Algebraic Hodge Index Theorem on ℤ^{1, m}
  · exact hodge_index
  -- Part 2a: Adjunction forces C² < -1 and characterizes (-2)-curves
  · intro m S C hC
    rcases hC with ⟨hadj, hnef, _⟩
    exact ⟨by omega, by omega⟩
  -- Part 2b: Sharp minimum k = 0 via fake projective planes (K_X² = 9, m = 0)
  · refine ⟨⟨mkStdSurface 0 (by omega)⟩, ?_⟩
    intro S C
    have hsq : selfInter C ≥ 0 := by
      simp only [selfInter, inter, sumFin]
      have := int_sq_nonneg (C 0)
      omega
    refine ⟨?_, hsq⟩
    intro hC
    rcases hC with ⟨hadj, hnef, _⟩
    omega
  -- Part 3: Linear independence and sharp bound r ≤ m = 9 - K_X² ≤ 8 for (-2)-curves
  · intro m r S C hcfg
    have hind := negTwo_linIndep S C hcfg
    exact ⟨hind, negTwo_card_le S C hcfg hind⟩
  -- Part 4: Explicit realizations for every k ∈ {0, 1, 2, 3, 4, 5, 6, 7, 8}
  · exact exists_negTwoConfig
  -- Part 5: Contrast for K_X² = 8 (m = 1): infinitely many C² ≤ -3 adjunction classes
  · let Cfam : Nat → NSVec 1 := fun t j => if j.val = 0 then (t : Int) else (t : Int) + 2
    refine ⟨mkStdSurface 1 (by omega), Cfam, ?_⟩
    intro t
    have hK : inter (mkStdSurface 1 (by omega)).K (Cfam t) = 4 * (t : Int) + 2 := by
      simp only [inter, mkStdSurface, canonicalK, Cfam, sumFin]
      change 3 * (t : Int) - (0 + (-1) * ((t : Int) + 2)) = 4 * (t : Int) + 2
      omega
    have hsq : selfInter (Cfam t) = -4 * (t : Int) - 4 := by
      simp only [selfInter, inter, Cfam, sumFin]
      change (t : Int) * (t : Int) - (0 + ((t : Int) + 2) * ((t : Int) + 2)) = -4 * (t : Int) - 4
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have hH : inter (mkStdSurface 1 (by omega)).H (Cfam t) > 0 := by
      simp only [inter, mkStdSurface, stdAmple, Cfam, sumFin]
      change 100 * (t : Int) - (0 + (-1) * ((t : Int) + 2)) > 0
      omega
    exact ⟨⟨by omega, by omega, hH⟩, hsq⟩
