import OMAStatements.S_mo_205922

namespace OMA.P_mo_205922

open OMA.S_mo_205922

/-!
## Part 1: Pairing Bijection and Finite-Sum Algebra
-/

private lemma sqUnpair_sqPair (a b : Nat) : sqUnpair (sqPair a b) = (a, b) := by
  unfold sqPair sqUnpair
  by_cases hab : a < b
  · simp only [if_pos hab]
    have hsq : Nat.sqrt (b * b + a) = b := by
      have hle : b * b ≤ b * b + a := Nat.le_add_right _ _
      have hlt : b * b + a < (b + 1) * (b + 1) := by
        have : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
        omega
      have h1 : b ≤ Nat.sqrt (b * b + a) := Nat.le_sqrt.mpr hle
      have h2 : Nat.sqrt (b * b + a) < b + 1 := Nat.sqrt_lt.mpr hlt
      omega
    rw [hsq]
    have hsub : b * b + a - b * b = a := Nat.add_sub_cancel_left _ _
    rw [hsub, if_pos hab]
  · simp only [if_neg hab]
    have hsq : Nat.sqrt (a * a + a + b) = a := by
      have hle : a * a ≤ a * a + a + b := by omega
      have hlt : a * a + a + b < (a + 1) * (a + 1) := by
        have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
        omega
      have h1 : a ≤ Nat.sqrt (a * a + a + b) := Nat.le_sqrt.mpr hle
      have h2 : Nat.sqrt (a * a + a + b) < a + 1 := Nat.sqrt_lt.mpr hlt
      omega
    rw [hsq]
    have hsub : a * a + a + b - a * a = a + b := by omega
    have hnot : ¬ (a + b < a) := by omega
    rw [hsub, if_neg hnot]
    have hsub2 : a + b - a = b := by omega
    rw [hsub2]

private lemma sqPair_sqUnpair (n : Nat) : sqPair (sqUnpair n).1 (sqUnpair n).2 = n := by
  unfold sqPair sqUnpair
  set s := Nat.sqrt n
  have hle : s * s ≤ n := Nat.sqrt_le n
  have hlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hlt' : n < s * s + 2 * s + 1 := by
    have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    omega
  by_cases h : n - s * s < s
  · simp only [if_pos h]
    omega
  · simp only [if_neg h]
    have hnot : ¬ (s < n - s * s - s) := by omega
    rw [if_neg hnot]
    omega

private lemma sqPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : sqPair a₁ b₁ = sqPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h' := congrArg sqUnpair h
  rw [sqUnpair_sqPair, sqUnpair_sqPair] at h'
  exact Prod.mk.inj h'

private lemma sqPair_lt_mul {a b B : Nat} (ha : a < B) (hb : b < B) :
    sqPair a b < B * B := by
  unfold sqPair
  by_cases hab : a < b
  · rw [if_pos hab]
    have h1 : b + 1 ≤ B := by omega
    have h2 : (b + 1) * (b + 1) ≤ B * B := Nat.mul_le_mul h1 h1
    have h3 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by ring
    omega
  · rw [if_neg hab]
    have h1 : a + 1 ≤ B := by omega
    have h2 : (a + 1) * (a + 1) ≤ B * B := Nat.mul_le_mul h1 h1
    have h3 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
    omega

private lemma sqUnpair_ge_of_ge_mul {k B : Nat} (hk : B * B ≤ k) :
    B ≤ (sqUnpair k).1 ∨ B ≤ (sqUnpair k).2 := by
  unfold sqUnpair
  dsimp only
  set s := Nat.sqrt k
  have hBs : B ≤ s := by
    by_contra hlt
    have h1 : s + 1 ≤ B := by omega
    have h2 : (s + 1) * (s + 1) ≤ B * B := Nat.mul_le_mul h1 h1
    have h3 : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
    omega
  by_cases h : k - s * s < s
  · rw [if_pos h]; exact Or.inr hBs
  · rw [if_neg h]; exact Or.inl hBs

private lemma sqUnpair_lt_of_lt_mul {k B : Nat} (hk : k < B * B) :
    (sqUnpair k).1 < B ∧ (sqUnpair k).2 < B := by
  unfold sqUnpair
  dsimp only
  set s := Nat.sqrt k
  have hsB : s < B := Nat.sqrt_lt.mpr hk
  have hle : s * s ≤ k := Nat.sqrt_le k
  have hlt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  have hlt' : k < s * s + 2 * s + 1 := by
    have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    omega
  by_cases h : k - s * s < s
  · rw [if_pos h]; exact ⟨by omega, hsB⟩
  · rw [if_neg h]; exact ⟨hsB, by omega⟩

private lemma sumC_congr {n : Nat} {f g : Nat → ℂ} (h : ∀ k, k < n → f k = g k) :
    sumC n f = sumC n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumC]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private lemma sumC_zero (n : Nat) : sumC n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumC, ih, add_zero]

private lemma sumC_add (n : Nat) (f g : Nat → ℂ) :
    sumC n (fun k => f k + g k) = sumC n f + sumC n g := by
  induction n with
  | zero => simp [sumC]
  | succ m ih => simp only [sumC, ih]; ring

private lemma sumC_sub (n : Nat) (f g : Nat → ℂ) :
    sumC n (fun k => f k - g k) = sumC n f - sumC n g := by
  induction n with
  | zero => simp [sumC]
  | succ m ih => simp only [sumC, ih]; ring

private lemma sumC_mul_left (n : Nat) (c : ℂ) (f : Nat → ℂ) :
    sumC n (fun k => c * f k) = c * sumC n f := by
  induction n with
  | zero => simp [sumC]
  | succ m ih => simp only [sumC, ih]; ring

private lemma sumC_mul_right (n : Nat) (f : Nat → ℂ) (c : ℂ) :
    sumC n (fun k => f k * c) = sumC n f * c := by
  induction n with
  | zero => simp [sumC]
  | succ m ih => simp only [sumC, ih]; ring

private lemma sumC_conj (n : Nat) (f : Nat → ℂ) :
    starRingEnd ℂ (sumC n f) = sumC n (fun k => starRingEnd ℂ (f k)) := by
  induction n with
  | zero => simp [sumC]
  | succ m ih => simp only [sumC, map_add, ih]

private lemma sumC_extend {N M : Nat} (hNM : N ≤ M) (f : Nat → ℂ)
    (hf : ∀ k, N ≤ k → f k = 0) : sumC M f = sumC N f := by
  induction M with
  | zero =>
    have hN : N = 0 := by omega
    subst hN; rfl
  | succ m ih =>
    by_cases h : N ≤ m
    · simp only [sumC, hf m h, add_zero]
      exact ih h
    · have hEq : N = m + 1 := by omega
      subst hEq; rfl

private lemma sumC_shift (a b : Nat) (f : Nat → ℂ) :
    sumC (a + b) f = sumC a f + sumC b (fun k => f (a + k)) := by
  induction b with
  | zero => simp [sumC]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumC, ih]
    ring

private lemma sumC_swap (M N : Nat) (f : Nat → Nat → ℂ) :
    sumC M (fun a => sumC N (fun b => f a b)) =
      sumC N (fun b => sumC M (fun a => f a b)) := by
  induction M with
  | zero => simp [sumC, sumC_zero]
  | succ m ih =>
    simp only [sumC, ih]
    rw [← sumC_add]

private lemma sumC_kronecker_left {N i : Nat} (hi : i < N) (f : Nat → ℂ) :
    sumC N (fun k => kronecker i k * f k) = f i := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumC]
    by_cases him : i < m
    · rw [ih him]
      have hne : i ≠ m := by omega
      simp [kronecker, hne]
    · have heq : i = m := by omega
      subst heq
      have h0 : sumC i (fun k => kronecker i k * f k) = 0 := by
        rw [sumC_congr (g := fun _ => 0) (fun k hk => by
          have hne : i ≠ k := by omega
          simp [kronecker, hne]), sumC_zero]
      rw [h0, zero_add]
      simp [kronecker]

private lemma sumC_kronecker_right {N j : Nat} (hj : j < N) (f : Nat → ℂ) :
    sumC N (fun k => f k * kronecker k j) = f j := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumC]
    by_cases hjm : j < m
    · rw [ih hjm]
      have hne : m ≠ j := by omega
      simp [kronecker, hne]
    · have heq : j = m := by omega
      subst heq
      have h0 : sumC j (fun k => f k * kronecker k j) = 0 := by
        rw [sumC_congr (g := fun _ => 0) (fun k hk => by
          have hne : k ≠ j := by omega
          simp [kronecker, hne]), sumC_zero]
      rw [h0, zero_add]
      simp [kronecker]

private lemma sumC_sq (B : Nat) (f : Nat → ℂ) :
    sumC (B * B) f = sumC B (fun a => sumC B (fun b => f (sqPair a b))) := by
  induction B with
  | zero => rfl
  | succ n ih =>
    have hmul : (n + 1) * (n + 1) = (n * n + n) + (n + 1) := by ring
    rw [hmul, sumC_shift, sumC_shift, ih]
    have h1 : sumC n (fun a => f (n * n + a)) = sumC n (fun a => f (sqPair a n)) := by
      refine sumC_congr ?_
      intro a ha
      unfold sqPair
      rw [if_pos ha]
    have h2 : sumC (n + 1) (fun b => f (n * n + n + b)) = sumC (n + 1) (fun b => f (sqPair n b)) := by
      refine sumC_congr ?_
      intro b _
      unfold sqPair
      have hnot : ¬ (n < b) := by omega
      rw [if_neg hnot]
    rw [h1, h2]
    simp only [sumC]
    rw [← sumC_add]

/-!
## Part 2: Rank-1 Orthogonal Projection and Explicit Action `cpAct`
-/

private def sumR : Nat → (Nat → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

private lemma sumR_nonneg (n : Nat) (f : Nat → ℝ) (hf : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumR n f := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    simp only [sumR]
    exact add_nonneg (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))) (hf m (Nat.lt_succ_self m))

private lemma sumR_pos_of_mem {n k : Nat} (hk : k < n) (f : Nat → ℝ)
    (hf : ∀ j, j < n → 0 ≤ f j) (hpos : 0 < f k) :
    0 < sumR n f := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumR]
    by_cases hkm : k < m
    · exact add_pos_of_pos_of_nonneg
        (ih hkm (fun j hj => hf j (Nat.lt_succ_of_lt hj))) (hf m (Nat.lt_succ_self m))
    · have heq : k = m := by omega
      subst heq
      exact add_pos_of_nonneg_of_pos
        (sumR_nonneg k f (fun j hj => hf j (Nat.lt_succ_of_lt hj))) hpos

private lemma sumR_congr {n : Nat} {f g : Nat → ℝ} (h : ∀ k, k < n → f k = g k) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumR]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private lemma sumR_mul_left (n : Nat) (c : ℝ) (f : Nat → ℝ) :
    sumR n (fun k => c * f k) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih]; ring

private lemma sumR_extend {N M : Nat} (hNM : N ≤ M) (f : Nat → ℝ)
    (hf : ∀ k, N ≤ k → f k = 0) : sumR M f = sumR N f := by
  induction M with
  | zero =>
    have hN : N = 0 := by omega
    subst hN; rfl
  | succ m ih =>
    by_cases h : N ≤ m
    · simp only [sumR, hf m h, add_zero]
      exact ih h
    · have hEq : N = m + 1 := by omega
      subst hEq; rfl

private lemma innerProd_self_eq_sumR (N : Nat) (v : Nat → ℂ) :
    innerProd N v v = (sumR N (fun k => Complex.normSq (v k)) : ℂ) := by
  induction N with
  | zero => simp [innerProd, sumC, sumR]
  | succ m ih =>
    unfold innerProd at ih ⊢
    simp only [sumC, sumR, Complex.ofReal_add]
    rw [ih]
    have hmc : starRingEnd ℂ (v m) * v m = (Complex.normSq (v m) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hmc]

private def normSqV (v : NonzeroFinVec) : ℝ :=
  sumR v.bound (fun k => Complex.normSq (v.val k))

private lemma normSqV_pos (v : NonzeroFinVec) : 0 < normSqV v := by
  rcases v.nonzero with ⟨k, hk⟩
  have hkb : k < v.bound := by
    by_contra hge
    exact hk (v.support k (by omega))
  exact sumR_pos_of_mem hkb (fun j => Complex.normSq (v.val j))
    (fun j _ => Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hk)

private lemma normSqV_ne_zero (v : NonzeroFinVec) : (normSqV v : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (normSqV_pos v))

private noncomputable def projEntry (v : NonzeroFinVec) (a b : Nat) : ℂ :=
  v.val a * starRingEnd ℂ (v.val b) / (normSqV v : ℂ)

private lemma projEntry_support (v : NonzeroFinVec) {a b : Nat}
    (h : v.bound ≤ a ∨ v.bound ≤ b) : projEntry v a b = 0 := by
  unfold projEntry
  rcases h with ha | hb
  · rw [v.support a ha, zero_mul, zero_div]
  · rw [v.support b hb, map_zero, mul_zero, zero_div]

private lemma projEntry_adjoint (v : NonzeroFinVec) (a b : Nat) :
    starRingEnd ℂ (projEntry v b a) = projEntry v a b := by
  unfold projEntry
  rw [map_div₀, map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_comm]

private lemma projEntry_lineEquiv {u v : NonzeroFinVec} (h : LineEquiv u v) (a b : Nat) :
    projEntry u a b = projEntry v a b := by
  rcases h with ⟨c, hc, hval⟩
  have hns : normSqV v = Complex.normSq c * normSqV u := by
    set B := max u.bound v.bound
    have hB1 : normSqV v = sumR B (fun k => Complex.normSq (v.val k)) :=
      (sumR_extend (le_max_right _ _) _ (fun k hk => by rw [v.support k hk, map_zero])).symm
    have hB2 : normSqV u = sumR B (fun k => Complex.normSq (u.val k)) :=
      (sumR_extend (le_max_left _ _) _ (fun k hk => by rw [u.support k hk, map_zero])).symm
    rw [hB1, hB2, ← sumR_mul_left]
    refine sumR_congr ?_
    intro k _
    rw [hval k, Complex.normSq_mul]
  unfold projEntry
  rw [hval a, hval b, hns, map_mul, Complex.ofReal_mul]
  have hcc : c * starRingEnd ℂ c = (Complex.normSq c : ℂ) := Complex.mul_conj c
  have hcn : (Complex.normSq c : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hc))
  have hun : (normSqV u : ℂ) ≠ 0 := normSqV_ne_zero u
  have hnum : c * u.val a * (starRingEnd ℂ c * starRingEnd ℂ (u.val b)) =
      (Complex.normSq c : ℂ) * (u.val a * starRingEnd ℂ (u.val b)) := by
    rw [← hcc]; ring
  rw [hnum, mul_div_mul_left _ _ hcn]

private lemma projEntry_idem (v : NonzeroFinVec) {B : Nat} (hB : v.bound ≤ B) (a b : Nat) :
    sumC B (fun k => projEntry v a k * projEntry v k b) = projEntry v a b := by
  have hsum : sumC B (fun k => projEntry v a k * projEntry v k b) =
      (v.val a * starRingEnd ℂ (v.val b) / ((normSqV v : ℂ) * (normSqV v : ℂ))) *
        sumC B (fun k => starRingEnd ℂ (v.val k) * v.val k) := by
    rw [← sumC_mul_left]
    refine sumC_congr ?_
    intro k _
    unfold projEntry
    ring
  rw [hsum]
  have hinner : sumC B (fun k => starRingEnd ℂ (v.val k) * v.val k) = (normSqV v : ℂ) := by
    rw [sumC_extend hB _ (fun k hk => by rw [v.support k hk, mul_zero])]
    exact innerProd_self_eq_sumR v.bound v.val
  rw [hinner]
  have hne : (normSqV v : ℂ) ≠ 0 := normSqV_ne_zero v
  unfold projEntry
  rw [← div_div, div_mul_cancel₀ _ hne]

private lemma projEntry_tensor (u v : NonzeroFinVec) (a b a' b' : Nat) :
    projEntry (tensorFinVec u v) (sqPair a b) (sqPair a' b') =
      projEntry u a a' * projEntry v b b' := by
  have hns : (normSqV (tensorFinVec u v) : ℂ) = (normSqV u : ℂ) * (normSqV v : ℂ) := by
    set B := max u.bound v.bound
    have h1 : (normSqV (tensorFinVec u v) : ℂ) =
        innerProd (B * B) (vecTensor u.val v.val) (vecTensor u.val v.val) :=
      (innerProd_self_eq_sumR (B * B) (vecTensor u.val v.val)).symm
    rw [h1]
    unfold innerProd
    rw [sumC_sq]
    have h2 : sumC B (fun i => sumC B (fun j =>
        starRingEnd ℂ (vecTensor u.val v.val (sqPair i j)) * vecTensor u.val v.val (sqPair i j))) =
        sumC B (fun i => (starRingEnd ℂ (u.val i) * u.val i) *
          sumC B (fun j => starRingEnd ℂ (v.val j) * v.val j)) := by
      refine sumC_congr ?_
      intro i _
      rw [← sumC_mul_left]
      refine sumC_congr ?_
      intro j _
      unfold vecTensor
      rw [sqUnpair_sqPair, map_mul]
      ring
    rw [h2, sumC_mul_right]
    have hu : sumC B (fun i => starRingEnd ℂ (u.val i) * u.val i) = (normSqV u : ℂ) := by
      rw [sumC_extend (le_max_left _ _) _ (fun k hk => by rw [u.support k hk, mul_zero])]
      exact innerProd_self_eq_sumR u.bound u.val
    have hv : sumC B (fun j => starRingEnd ℂ (v.val j) * v.val j) = (normSqV v : ℂ) := by
      rw [sumC_extend (le_max_right _ _) _ (fun k hk => by rw [v.support k hk, mul_zero])]
      exact innerProd_self_eq_sumR v.bound v.val
    rw [hu, hv]
  unfold projEntry
  change vecTensor u.val v.val (sqPair a b) *
      starRingEnd ℂ (vecTensor u.val v.val (sqPair a' b')) / (normSqV (tensorFinVec u v) : ℂ) =
      (u.val a * starRingEnd ℂ (u.val a') / (normSqV u : ℂ)) *
        (v.val b * starRingEnd ℂ (v.val b') / (normSqV v : ℂ))
  rw [hns]
  unfold vecTensor
  rw [sqUnpair_sqPair, sqUnpair_sqPair, map_mul]
  ring

private noncomputable def actMat (v : NonzeroFinVec) (U : UInf) (k l : Nat) : ℂ :=
  let p := sqUnpair k
  let q := sqUnpair l
  kronecker k l + projEntry v p.1 q.1 * (U.1 p.2 q.2 - kronecker p.2 q.2)

private lemma actMat_sqPair (v : NonzeroFinVec) (U : UInf) (a b a' b' : Nat) :
    actMat v U (sqPair a b) (sqPair a' b') =
      kronecker a a' * kronecker b b' + projEntry v a a' * (U.1 b b' - kronecker b b') := by
  unfold actMat
  rw [sqUnpair_sqPair, sqUnpair_sqPair]
  have hk : kronecker (sqPair a b) (sqPair a' b') = kronecker a a' * kronecker b b' := by
    unfold kronecker
    by_cases ha : a = a'
    · by_cases hb : b = b'
      · subst ha; subst hb; simp
      · have hne : sqPair a b ≠ sqPair a' b' := fun h => hb (sqPair_inj h).2
        rw [if_neg hne, if_pos ha, if_neg hb, mul_zero]
    · have hne : sqPair a b ≠ sqPair a' b' := fun h => ha (sqPair_inj h).1
      simp [ha, hne]
  rw [hk]

private lemma unitary_extend {U : UInf} {N M : Nat} (hNM : N ≤ M)
    (hsupp : ∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j)
    (hL : ∀ i j, i < N → j < N → matMulN N (adjoint U.1) U.1 i j = kronecker i j)
    (hR : ∀ i j, i < N → j < N → matMulN N U.1 (adjoint U.1) i j = kronecker i j) :
    (∀ i j, M ≤ i ∨ M ≤ j → U.1 i j = kronecker i j) ∧
    (∀ i j, i < M → j < M → matMulN M (adjoint U.1) U.1 i j = kronecker i j) ∧
    (∀ i j, i < M → j < M → matMulN M U.1 (adjoint U.1) i j = kronecker i j) := by
  refine ⟨fun i j hij => hsupp i j (by omega), ?_, ?_⟩
  · intro i j hi hj
    by_cases hin : i < N
    · by_cases hjn : j < N
      · unfold matMulN
        rw [sumC_extend hNM _ (fun k hk => by
          rw [hsupp k j (Or.inl hk)]
          have hne : k ≠ j := by omega
          simp [kronecker, hne])]
        exact hL i j hin hjn
      · unfold matMulN
        have h0 : sumC M (fun k => adjoint U.1 i k * U.1 k j) = 0 := by
          rw [sumC_congr (g := fun _ => 0) (fun k _ => by
            rw [hsupp k j (Or.inr (by omega))]
            by_cases hkj : k = j
            · subst hkj
              unfold adjoint
              rw [hsupp k i (Or.inl (by omega))]
              have hne : k ≠ i := by omega
              simp [kronecker, hne]
            · simp [kronecker, hkj]), sumC_zero]
        rw [h0]
        have hne : i ≠ j := by omega
        simp [kronecker, hne]
    · unfold matMulN
      rw [sumC_congr (g := fun k => kronecker i k * U.1 k j) (fun k _ => by
        unfold adjoint
        rw [hsupp k i (Or.inr (by omega))]
        have hck : starRingEnd ℂ (kronecker k i) = kronecker i k := by
          unfold kronecker
          by_cases h : k = i
          · subst h; simp
          · have h' : i ≠ k := fun he => h he.symm
            simp [h, h']
        rw [hck]), sumC_kronecker_left hi]
      exact hsupp i j (Or.inl (by omega))
  · intro i j hi hj
    by_cases hin : i < N
    · by_cases hjn : j < N
      · unfold matMulN
        rw [sumC_extend hNM _ (fun k hk => by
          rw [hsupp i k (Or.inr hk)]
          have hne : i ≠ k := by omega
          simp [kronecker, hne])]
        exact hR i j hin hjn
      · unfold matMulN
        have h0 : sumC M (fun k => U.1 i k * adjoint U.1 k j) = 0 := by
          rw [sumC_congr (g := fun _ => 0) (fun k _ => by
            unfold adjoint
            rw [hsupp j k (Or.inl (by omega))]
            by_cases hjk : j = k
            · subst hjk
              rw [hsupp i j (Or.inr (by omega))]
              have hne : i ≠ j := by omega
              simp [kronecker, hne]
            · simp [kronecker, hjk]), sumC_zero]
        rw [h0]
        have hne : i ≠ j := by omega
        simp [kronecker, hne]
    · unfold matMulN
      rw [sumC_congr (fun k _ => by
        rw [hsupp i k (Or.inl (by omega))]), sumC_kronecker_left hi]
      unfold adjoint
      rw [hsupp j i (Or.inr (by omega))]
      unfold kronecker
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun he => h he.symm
        simp [h, h']

private lemma actMat_support (v : NonzeroFinVec) (U : UInf) {N B : Nat}
    (hvB : v.bound ≤ B) (hNB : N ≤ B)
    (hsupp : ∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j)
    {k l : Nat} (hkl : B * B ≤ k ∨ B * B ≤ l) :
    actMat v U k l = kronecker k l := by
  unfold actMat
  dsimp only
  rcases hkl with hk | hl
  · rcases sqUnpair_ge_of_ge_mul hk with h1 | h2
    · rw [projEntry_support v (Or.inl (le_trans hvB h1)), zero_mul, add_zero]
    · rw [hsupp _ _ (Or.inl (le_trans hNB h2)), sub_self, mul_zero, add_zero]
  · rcases sqUnpair_ge_of_ge_mul hl with h1 | h2
    · rw [projEntry_support v (Or.inr (le_trans hvB h1)), zero_mul, add_zero]
    · rw [hsupp _ _ (Or.inr (le_trans hNB h2)), sub_self, mul_zero, add_zero]

private lemma actMat_mul_formula (v : NonzeroFinVec) (U₁ U₂ : UInf) {B : Nat}
    (hvB : v.bound ≤ B) {k l : Nat} (hk : k < B * B) (hl : l < B * B) :
    matMulN (B * B) (actMat v U₁) (actMat v U₂) k l =
      kronecker k l +
        projEntry v (sqUnpair k).1 (sqUnpair l).1 *
          (matMulN B U₁.1 U₂.1 (sqUnpair k).2 (sqUnpair l).2 -
            kronecker (sqUnpair k).2 (sqUnpair l).2) := by
  have hk_eq : k = sqPair (sqUnpair k).1 (sqUnpair k).2 := (sqPair_sqUnpair k).symm
  have hl_eq : l = sqPair (sqUnpair l).1 (sqUnpair l).2 := (sqPair_sqUnpair l).symm
  set a₁ := (sqUnpair k).1
  set b₁ := (sqUnpair k).2
  set a₂ := (sqUnpair l).1
  set b₂ := (sqUnpair l).2
  have ha₁ : a₁ < B := (sqUnpair_lt_of_lt_mul hk).1
  have hb₁ : b₁ < B := (sqUnpair_lt_of_lt_mul hk).2
  have ha₂ : a₂ < B := (sqUnpair_lt_of_lt_mul hl).1
  have hb₂ : b₂ < B := (sqUnpair_lt_of_lt_mul hl).2
  have hkr : kronecker k l = kronecker a₁ a₂ * kronecker b₁ b₂ := by
    rw [hk_eq, hl_eq]
    unfold kronecker
    by_cases ha : a₁ = a₂
    · by_cases hb : b₁ = b₂
      · rw [if_pos (by rw [ha, hb]), if_pos ha, if_pos hb, mul_one]
      · have hne : sqPair a₁ b₁ ≠ sqPair a₂ b₂ := fun h => hb (sqPair_inj h).2
        rw [if_neg hne, if_pos ha, if_neg hb, mul_zero]
    · have hne : sqPair a₁ b₁ ≠ sqPair a₂ b₂ := fun h => ha (sqPair_inj h).1
      rw [if_neg hne, if_neg ha, zero_mul]
  rw [hkr]
  unfold matMulN
  rw [sumC_sq]
  have hstep : sumC B (fun a => sumC B (fun b =>
      actMat v U₁ k (sqPair a b) * actMat v U₂ (sqPair a b) l)) =
      sumC B (fun a => sumC B (fun b =>
        (kronecker a₁ a * kronecker b₁ b + projEntry v a₁ a * (U₁.1 b₁ b - kronecker b₁ b)) *
        (kronecker a a₂ * kronecker b b₂ + projEntry v a a₂ * (U₂.1 b b₂ - kronecker b b₂)))) := by
    refine sumC_congr (fun a _ => sumC_congr (fun b _ => ?_))
    rw [hk_eq, hl_eq, actMat_sqPair, actMat_sqPair]
  rw [hstep]
  have hexpand : ∀ a b,
      (kronecker a₁ a * kronecker b₁ b + projEntry v a₁ a * (U₁.1 b₁ b - kronecker b₁ b)) *
      (kronecker a a₂ * kronecker b b₂ + projEntry v a a₂ * (U₂.1 b b₂ - kronecker b b₂)) =
      (kronecker a₁ a * kronecker a a₂) * (kronecker b₁ b * kronecker b b₂) +
      (kronecker a₁ a * projEntry v a a₂) * (kronecker b₁ b * (U₂.1 b b₂ - kronecker b b₂)) +
      (projEntry v a₁ a * kronecker a a₂) * ((U₁.1 b₁ b - kronecker b₁ b) * kronecker b b₂) +
      (projEntry v a₁ a * projEntry v a a₂) *
        ((U₁.1 b₁ b - kronecker b₁ b) * (U₂.1 b b₂ - kronecker b b₂)) := fun a b => by ring
  rw [sumC_congr (fun a _ => sumC_congr (fun b _ => hexpand a b))]
  simp only [sumC_add, sumC_mul_left, sumC_mul_right]
  rw [sumC_kronecker_left ha₁, sumC_kronecker_left hb₁,
      sumC_kronecker_left ha₁, sumC_kronecker_left hb₁,
      sumC_kronecker_right ha₂, sumC_kronecker_right hb₂,
      projEntry_idem v hvB a₁ a₂]
  have hprod : sumC B (fun b => (U₁.1 b₁ b - kronecker b₁ b) * (U₂.1 b b₂ - kronecker b b₂)) =
      sumC B (fun b => U₁.1 b₁ b * U₂.1 b b₂) - U₂.1 b₁ b₂ - U₁.1 b₁ b₂ + kronecker b₁ b₂ := by
    have hsub : ∀ b, (U₁.1 b₁ b - kronecker b₁ b) * (U₂.1 b b₂ - kronecker b b₂) =
        U₁.1 b₁ b * U₂.1 b b₂ - kronecker b₁ b * U₂.1 b b₂ - U₁.1 b₁ b * kronecker b b₂ +
          kronecker b₁ b * kronecker b b₂ := fun b => by ring
    rw [sumC_congr (fun b _ => hsub b), sumC_add, sumC_sub, sumC_sub,
        sumC_kronecker_left hb₁, sumC_kronecker_right hb₂, sumC_kronecker_left hb₁]
  rw [hprod]
  ring

private lemma actMat_adjoint (v : NonzeroFinVec) (U : UInf) :
    adjoint (actMat v U) = actMat v (uAdj U) := by
  funext k l
  unfold adjoint actMat uAdj
  dsimp only
  rw [map_add, map_mul, map_sub, projEntry_adjoint]
  have hkr : ∀ i j, starRingEnd ℂ (kronecker j i) = kronecker i j := by
    intro i j
    unfold kronecker
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun he => h he.symm
      simp [h, h']
  rw [hkr k l, hkr (sqUnpair k).2 (sqUnpair l).2]
  rfl

private lemma actMat_unitary (v : NonzeroFinVec) (U : UInf) : IsUnitaryMat (actMat v U) := by
  rcases U.2 with ⟨N, hsupp, hL, hR⟩
  set B := max v.bound N
  have hex := unitary_extend (le_max_right v.bound N) hsupp hL hR
  refine ⟨B * B, fun k l => actMat_support v U (le_max_left _ _) (le_max_right _ _) hsupp, ?_, ?_⟩
  · intro k l hk hl
    rw [actMat_adjoint, actMat_mul_formula v (uAdj U) U (le_max_left _ _) hk hl]
    have h1 := hex.2.1 (sqUnpair k).2 (sqUnpair l).2 (sqUnpair_lt_of_lt_mul hk).2 (sqUnpair_lt_of_lt_mul hl).2
    change kronecker k l + projEntry v (sqUnpair k).1 (sqUnpair l).1 *
      (matMulN B (adjoint U.1) U.1 (sqUnpair k).2 (sqUnpair l).2 - kronecker (sqUnpair k).2 (sqUnpair l).2) =
      kronecker k l
    rw [h1, sub_self, mul_zero, add_zero]
  · intro k l hk hl
    rw [actMat_adjoint, actMat_mul_formula v U (uAdj U) (le_max_left _ _) hk hl]
    have h1 := hex.2.2 (sqUnpair k).2 (sqUnpair l).2 (sqUnpair_lt_of_lt_mul hk).2 (sqUnpair_lt_of_lt_mul hl).2
    change kronecker k l + projEntry v (sqUnpair k).1 (sqUnpair l).1 *
      (matMulN B U.1 (adjoint U.1) (sqUnpair k).2 (sqUnpair l).2 - kronecker (sqUnpair k).2 (sqUnpair l).2) =
      kronecker k l
    rw [h1, sub_self, mul_zero, add_zero]

private noncomputable def cpAct : CPInf → UInf → UInf :=
  Quotient.lift (fun v U => ⟨actMat v U, actMat_unitary v U⟩)
    (fun u v huv => by
      funext U
      apply Subtype.ext
      funext k l
      unfold actMat
      dsimp only
      rw [projEntry_lineEquiv huv])

/-!
## Part 3: Spectral Characterization, Uniqueness, and Group Homomorphism
-/

private lemma opApply_extend {U : UInf} {w y : Nat → ℂ} {N M : Nat} (hNM : N ≤ M)
    (hsupp : ∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j)
    (happ : ∀ i, y i = if i < N then sumC N (fun j => U.1 i j * w j) else w i) :
    ∀ i, y i = if i < M then sumC M (fun j => U.1 i j * w j) else w i := by
  intro i
  rw [happ i]
  by_cases hiN : i < N
  · have hiM : i < M := lt_of_lt_of_le hiN hNM
    rw [if_pos hiN, if_pos hiM]
    exact (sumC_extend hNM _ (fun j hj => by
      rw [hsupp i j (Or.inr hj)]
      have hne : i ≠ j := by omega
      simp [kronecker, hne])).symm
  · rw [if_neg hiN]
    by_cases hiM : i < M
    · rw [if_pos hiM]
      rw [sumC_congr (fun j _ => by rw [hsupp i j (Or.inl (by omega))]), sumC_kronecker_left hiM]
    · rw [if_neg hiM]

private lemma cpAct_apply_on_line (v : NonzeroFinVec) (U : UInf) (w y : Nat → ℂ)
    (hU : OpApply U w y) :
    OpApply (cpAct (cpMk v) U) (vecTensor v.val w) (vecTensor v.val y) := by
  rcases hU with ⟨N, hsupp, happ⟩
  set B := max v.bound N
  have happB := opApply_extend (le_max_right v.bound N) hsupp happ
  refine ⟨B * B, fun k l => actMat_support v U (le_max_left _ _) (le_max_right _ _) hsupp, ?_⟩
  intro k
  by_cases hk : k < B * B
  · rw [if_pos hk]
    change vecTensor v.val y k = sumC (B * B) (fun l => actMat v U k l * vecTensor v.val w l)
    rw [sumC_sq]
    have hk_eq : k = sqPair (sqUnpair k).1 (sqUnpair k).2 := (sqPair_sqUnpair k).symm
    set a := (sqUnpair k).1
    set b := (sqUnpair k).2
    have ha : a < B := (sqUnpair_lt_of_lt_mul hk).1
    have hb : b < B := (sqUnpair_lt_of_lt_mul hk).2
    have h1 : sumC B (fun a' => sumC B (fun b' =>
        actMat v U k (sqPair a' b') * vecTensor v.val w (sqPair a' b'))) =
        sumC B (fun a' => sumC B (fun b' =>
          (kronecker a a' * v.val a') * (kronecker b b' * w b') +
          (projEntry v a a' * v.val a') * ((U.1 b b' - kronecker b b') * w b'))) := by
      refine sumC_congr (fun a' _ => sumC_congr (fun b' _ => ?_))
      rw [hk_eq, actMat_sqPair]
      unfold vecTensor
      rw [sqUnpair_sqPair]
      ring
    rw [h1]
    simp only [sumC_add, sumC_mul_left, sumC_mul_right]
    rw [sumC_kronecker_left ha, sumC_kronecker_left hb]
    have hpv : sumC B (fun a' => projEntry v a a' * v.val a') = v.val a := by
      have hfactor : sumC B (fun a' => projEntry v a a' * v.val a') =
          (v.val a / (normSqV v : ℂ)) * sumC B (fun a' => starRingEnd ℂ (v.val a') * v.val a') := by
        rw [← sumC_mul_left]
        refine sumC_congr (fun a' _ => ?_)
        unfold projEntry
        ring
      rw [hfactor, sumC_extend (le_max_left _ _) _ (fun k hk => by rw [v.support k hk, mul_zero])]
      change (v.val a / (normSqV v : ℂ)) * innerProd v.bound v.val v.val = v.val a
      rw [innerProd_self_eq_sumR v.bound v.val]
      exact div_mul_cancel₀ (v.val a) (normSqV_ne_zero v)
    rw [hpv]
    have hUw : sumC B (fun b' => (U.1 b b' - kronecker b b') * w b') = y b - w b := by
      have hsub : ∀ b', (U.1 b b' - kronecker b b') * w b' = U.1 b b' * w b' - kronecker b b' * w b' :=
        fun b' => by ring
      rw [sumC_congr (fun b' _ => hsub b'), sumC_sub, sumC_kronecker_left hb]
      have hyb := happB b
      rw [if_pos hb] at hyb
      rw [← hyb]
    rw [hUw]
    unfold vecTensor
    dsimp only
    ring
  · rw [if_neg hk]
    rcases sqUnpair_ge_of_ge_mul (by omega : B * B ≤ k) with h1 | h2
    · unfold vecTensor
      dsimp only
      rw [v.support _ (le_trans (le_max_left _ _) h1), zero_mul, zero_mul]
    · unfold vecTensor
      dsimp only
      have hy := happB (sqUnpair k).2
      rw [if_neg (by omega : ¬ ((sqUnpair k).2 < B))] at hy
      rw [hy]

private lemma cpAct_apply_on_orth (v : NonzeroFinVec) (U : UInf) (u w : Nat → ℂ)
    (horth : innerProd v.bound v.val u = 0) :
    OpApply (cpAct (cpMk v) U) (vecTensor u w) (vecTensor u w) := by
  rcases U.2 with ⟨N, hsupp, _, _⟩
  set B := max v.bound N
  refine ⟨B * B, fun k l => actMat_support v U (le_max_left _ _) (le_max_right _ _) hsupp, ?_⟩
  intro k
  by_cases hk : k < B * B
  · rw [if_pos hk]
    change vecTensor u w k = sumC (B * B) (fun l => actMat v U k l * vecTensor u w l)
    rw [sumC_sq]
    have hk_eq : k = sqPair (sqUnpair k).1 (sqUnpair k).2 := (sqPair_sqUnpair k).symm
    set a := (sqUnpair k).1
    set b := (sqUnpair k).2
    have ha : a < B := (sqUnpair_lt_of_lt_mul hk).1
    have hb : b < B := (sqUnpair_lt_of_lt_mul hk).2
    have h1 : sumC B (fun a' => sumC B (fun b' =>
        actMat v U k (sqPair a' b') * vecTensor u w (sqPair a' b'))) =
        sumC B (fun a' => sumC B (fun b' =>
          (kronecker a a' * u a') * (kronecker b b' * w b') +
          (projEntry v a a' * u a') * ((U.1 b b' - kronecker b b') * w b'))) := by
      refine sumC_congr (fun a' _ => sumC_congr (fun b' _ => ?_))
      rw [hk_eq, actMat_sqPair]
      unfold vecTensor
      rw [sqUnpair_sqPair]
      ring
    rw [h1]
    simp only [sumC_add, sumC_mul_left, sumC_mul_right]
    rw [sumC_kronecker_left ha, sumC_kronecker_left hb]
    have hpu : sumC B (fun a' => projEntry v a a' * u a') = 0 := by
      have hfactor : sumC B (fun a' => projEntry v a a' * u a') =
          (v.val a / (normSqV v : ℂ)) * sumC B (fun a' => starRingEnd ℂ (v.val a') * u a') := by
        rw [← sumC_mul_left]
        refine sumC_congr (fun a' _ => ?_)
        unfold projEntry
        ring
      rw [hfactor, sumC_extend (le_max_left _ _) _ (fun k hk => by rw [v.support k hk, map_zero, zero_mul])]
      change (v.val a / (normSqV v : ℂ)) * innerProd v.bound v.val u = 0
      rw [horth, mul_zero]
    rw [hpu, zero_mul, add_zero]
    rfl
  · rw [if_neg hk]

private lemma opApply_exists (U : UInf) (w : Nat → ℂ) : ∃ y, OpApply U w y := by
  rcases U.2 with ⟨N, hsupp, _, _⟩
  exact ⟨fun i => if i < N then sumC N (fun j => U.1 i j * w j) else w i, N, hsupp, fun _ => rfl⟩

private lemma opApply_unique {U : UInf} {w y₁ y₂ : Nat → ℂ}
    (h₁ : OpApply U w y₁) (h₂ : OpApply U w y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨N₁, hs₁, ha₁⟩
  rcases h₂ with ⟨N₂, hs₂, ha₂⟩
  set M := max N₁ N₂
  have hm₁ := opApply_extend (le_max_left N₁ N₂) hs₁ ha₁
  have hm₂ := opApply_extend (le_max_right N₁ N₂) hs₂ ha₂
  funext i
  rw [hm₁ i, hm₂ i]

private lemma opApply_lin {U : UInf} {w₁ w₂ y₁ y₂ : Nat → ℂ} (c : ℂ)
    (h₁ : OpApply U w₁ y₁) (h₂ : OpApply U w₂ y₂) :
    OpApply U (fun k => c * w₁ k + w₂ k) (fun k => c * y₁ k + y₂ k) := by
  rcases h₁ with ⟨N₁, hs₁, ha₁⟩
  rcases h₂ with ⟨N₂, hs₂, ha₂⟩
  set M := max N₁ N₂
  have hm₁ := opApply_extend (le_max_left N₁ N₂) hs₁ ha₁
  have hm₂ := opApply_extend (le_max_right N₁ N₂) hs₂ ha₂
  refine ⟨M, fun i j hij => hs₁ i j (by omega), fun i => ?_⟩
  dsimp only
  rw [hm₁ i, hm₂ i]
  by_cases hi : i < M
  · rw [if_pos hi, if_pos hi, if_pos hi]
    rw [← sumC_mul_left, ← sumC_add]
    refine sumC_congr (fun j _ => by ring)
  · rw [if_neg hi, if_neg hi, if_neg hi]

private lemma opApply_basis (U : UInf) (l : Nat) :
    OpApply U (fun j => kronecker j l) (fun i => U.1 i l) := by
  rcases U.2 with ⟨N, hsupp, _, _⟩
  set M := max N (l + 1)
  have hlM : l < M := by omega
  refine ⟨M, fun i j hij => hsupp i j (by omega), fun i => ?_⟩
  dsimp only
  by_cases hi : i < M
  · rw [if_pos hi, sumC_kronecker_right hlM]
  · rw [if_neg hi, hsupp i l (Or.inl (by omega))]

private lemma cpAct_unique (act' : CPInf → UInf → UInf)
    (h1 : ∀ (v : NonzeroFinVec) (U : UInf) (w y : Nat → ℂ),
      OpApply U w y → OpApply (act' (cpMk v) U) (vecTensor v.val w) (vecTensor v.val y))
    (h2 : ∀ (v : NonzeroFinVec) (U : UInf) (u w : Nat → ℂ),
      innerProd v.bound v.val u = 0 →
      OpApply (act' (cpMk v) U) (vecTensor u w) (vecTensor u w)) :
    act' = cpAct := by
  funext x U
  refine Quotient.inductionOn x ?_
  intro v
  apply Subtype.ext
  funext k l
  set a' := (sqUnpair l).1
  set b' := (sqUnpair l).2
  set c : ℂ := starRingEnd ℂ (v.val a') / (normSqV v : ℂ)
  set u : Nat → ℂ := fun a => kronecker a a' - c * v.val a
  set w : Nat → ℂ := fun b => kronecker b b'
  have horth : innerProd v.bound v.val u = 0 := by
    unfold innerProd
    have hsplit : ∀ a, starRingEnd ℂ (v.val a) * u a =
        starRingEnd ℂ (v.val a) * kronecker a a' - c * (starRingEnd ℂ (v.val a) * v.val a) :=
      fun a => by dsimp only [u]; ring
    rw [sumC_congr (fun a _ => hsplit a), sumC_sub, sumC_mul_left]
    have hself : sumC v.bound (fun a => starRingEnd ℂ (v.val a) * v.val a) = (normSqV v : ℂ) :=
      innerProd_self_eq_sumR v.bound v.val
    rw [hself]
    have hfirst : sumC v.bound (fun a => starRingEnd ℂ (v.val a) * kronecker a a') =
        starRingEnd ℂ (v.val a') := by
      by_cases ha' : a' < v.bound
      · exact sumC_kronecker_right ha' (fun a => starRingEnd ℂ (v.val a))
      · rw [v.support a' (by omega), map_zero]
        rw [sumC_congr (g := fun _ => 0) (fun a ha => by
          have hne : a ≠ a' := by omega
          simp [kronecker, hne]), sumC_zero]
    rw [hfirst]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (normSqV_ne_zero v), sub_self]
  rcases opApply_exists U w with ⟨y, hy⟩
  have ha1 := opApply_lin c (h1 v U w y hy) (h2 v U u w horth)
  have ha2 := opApply_lin c (cpAct_apply_on_line v U w y hy) (cpAct_apply_on_orth v U u w horth)
  have hbasis : (fun m => c * vecTensor v.val w m + vecTensor u w m) = (fun m => kronecker m l) := by
    funext m
    have hval : c * vecTensor v.val w m + vecTensor u w m =
        kronecker (sqUnpair m).1 a' * kronecker (sqUnpair m).2 b' := by
      unfold vecTensor
      dsimp only [u, w]
      ring
    rw [hval]
    unfold kronecker
    by_cases hml : m = l
    · subst hml; simp [a', b']
    · have hne : (sqUnpair m).1 ≠ a' ∨ (sqUnpair m).2 ≠ b' := by
        by_contra hboth
        push Not at hboth
        have hpair : sqUnpair m = sqUnpair l := Prod.ext hboth.1 hboth.2
        have := congrArg (fun p => sqPair p.1 p.2) hpair
        rw [sqPair_sqUnpair, sqPair_sqUnpair] at this
        exact hml this
      rcases hne with hne1 | hne2
      · simp [hml, hne1]
      · simp [hml, hne2]
  rw [hbasis] at ha1 ha2
  have heq1 := opApply_unique (opApply_basis (act' (cpMk v) U) l) ha1
  have heq2 := opApply_unique (opApply_basis (cpAct (cpMk v) U) l) ha2
  exact congrFun (heq1.trans heq2.symm) k

private lemma cpAct_uId (x : CPInf) : cpAct x uId = uId := by
  refine Quotient.inductionOn x ?_
  intro v
  apply Subtype.ext
  funext k l
  change actMat v uId k l = kronecker k l
  unfold actMat uId
  simp

private lemma cpAct_uAdj (x : CPInf) (U : UInf) : cpAct x (uAdj U) = uAdj (cpAct x U) := by
  refine Quotient.inductionOn x ?_
  intro v
  apply Subtype.ext
  exact (actMat_adjoint v U).symm

private lemma cpAct_isMatProd (x : CPInf) (U₁ U₂ U₃ : UInf) (h : IsMatProd U₁ U₂ U₃) :
    IsMatProd (cpAct x U₁) (cpAct x U₂) (cpAct x U₃) := by
  refine Quotient.inductionOn x ?_
  intro v
  rcases h with ⟨N, hsupp, hmul⟩
  set B := max v.bound N
  have h1 : ∀ i j, N ≤ i ∨ N ≤ j → U₁.1 i j = kronecker i j := fun i j hij => (hsupp i j hij).1
  have h2 : ∀ i j, N ≤ i ∨ N ≤ j → U₂.1 i j = kronecker i j := fun i j hij => (hsupp i j hij).2.1
  have h3 : ∀ i j, N ≤ i ∨ N ≤ j → U₃.1 i j = kronecker i j := fun i j hij => (hsupp i j hij).2.2
  have hmulB : ∀ i j, i < B → j < B → matMulN B U₁.1 U₂.1 i j = U₃.1 i j := by
    intro i j hi hj
    by_cases hiN : i < N
    · by_cases hjN : j < N
      · unfold matMulN
        rw [sumC_extend (le_max_right v.bound N) _ (fun k hk => by
          rw [h1 i k (Or.inr hk)]
          have hne : i ≠ k := by omega
          simp [kronecker, hne])]
        exact hmul i j hiN hjN
      · unfold matMulN
        rw [sumC_congr (fun k _ => by rw [h2 k j (Or.inr (by omega))]), sumC_kronecker_right hj,
            h1 i j (Or.inr (by omega)), h3 i j (Or.inr (by omega))]
    · unfold matMulN
      rw [sumC_congr (fun k _ => by rw [h1 i k (Or.inl (by omega))]), sumC_kronecker_left hi,
          h2 i j (Or.inl (by omega)), h3 i j (Or.inl (by omega))]
  refine ⟨B * B, fun k l hkl => ⟨actMat_support v U₁ (le_max_left _ _) (le_max_right _ _) h1 hkl,
    actMat_support v U₂ (le_max_left _ _) (le_max_right _ _) h2 hkl,
    actMat_support v U₃ (le_max_left _ _) (le_max_right _ _) h3 hkl⟩, ?_⟩
  intro k l hk hl
  change matMulN (B * B) (actMat v U₁) (actMat v U₂) k l = actMat v U₃ k l
  rw [actMat_mul_formula v U₁ U₂ (le_max_left _ _) hk hl,
      hmulB _ _ (sqUnpair_lt_of_lt_mul hk).2 (sqUnpair_lt_of_lt_mul hl).2]
  rfl

/-!
## Part 4: Finite-Support Permutation Unitaries and Rational Continuous Paths in `U(∞)`
-/

private noncomputable def circlePath (t : ℝ) : ℂ :=
  let d : ℂ := ((1 + t * t : ℝ) : ℂ)
  ((((1 - t * t : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) / d) ^ 2

private lemma circlePath_zero : circlePath 0 = 1 := by
  unfold circlePath
  simp

private lemma circlePath_one : circlePath 1 = -1 := by
  unfold circlePath
  dsimp only
  have h : ((((1 - 1 * 1 : ℝ) : ℂ) + ((2 * 1 : ℝ) : ℂ) * Complex.I) / ((1 + 1 * 1 : ℝ) : ℂ)) =
      Complex.I := by
    have hnum : (((1 - 1 * 1 : ℝ) : ℂ) + ((2 * 1 : ℝ) : ℂ) * Complex.I) = (2 : ℂ) * Complex.I := by
      norm_num
    have hden : ((1 + 1 * 1 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [hnum, hden, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [h, Complex.I_sq]

private lemma circlePath_normSq (t : ℝ) : Complex.normSq (circlePath t) = 1 := by
  unfold circlePath
  dsimp only
  rw [sq, Complex.normSq_mul, Complex.normSq_div, Complex.normSq_ofReal]
  have hnum : Complex.normSq (((1 - t * t : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I) =
      (1 + t * t) * (1 + t * t) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    ring
  have hpos : (1 + t * t) * (1 + t * t) ≠ 0 := by
    have h1 : (0 : ℝ) < 1 + t * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t)
    exact ne_of_gt (mul_pos h1 h1)
  rw [hnum, div_self hpos, one_mul]

private lemma circlePath_mul_conj (t : ℝ) :
    starRingEnd ℂ (circlePath t) * circlePath t = 1 := by
  rw [mul_comm, Complex.mul_conj, circlePath_normSq]
  simp

private lemma normSq_add_le (z w : ℂ) :
    Complex.normSq (z + w) ≤ 2 * (Complex.normSq z + Complex.normSq w) := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im]
  have hdiff : 2 * (z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im)) -
      ((z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im)) =
      (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) := by ring
  have hnn : 0 ≤ (z.re - w.re) * (z.re - w.re) + (z.im - w.im) * (z.im - w.im) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact sub_nonneg.mp (hdiff ▸ hnn)

private lemma circlePath_lipschitz (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Complex.normSq (circlePath s - circlePath t) ≤ 64 * (s - t) ^ 2 := by
  set u : ℝ → ℂ := fun x =>
    (((1 - x * x : ℝ) : ℂ) + ((2 * x : ℝ) : ℂ) * Complex.I) / ((1 + x * x : ℝ) : ℂ)
  have hu_norm : ∀ x : ℝ, Complex.normSq (u x) = 1 := by
    intro x
    dsimp only [u]
    rw [Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    have h1 : (0 : ℝ) < 1 + x * x := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg x)
    have hpos : (1 + x * x) * (1 + x * x) ≠ 0 := ne_of_gt (mul_pos h1 h1)
    have hnum : (1 - x * x + (2 * x * 0 - 0 * 1)) * (1 - x * x + (2 * x * 0 - 0 * 1)) +
        (0 + (2 * x * 1 + 0 * 0)) * (0 + (2 * x * 1 + 0 * 0)) = (1 + x * x) * (1 + x * x) := by ring
    rw [hnum, div_self hpos]
  have hdiff : circlePath s - circlePath t = (u s + u t) * (u s - u t) := by
    change u s ^ 2 - u t ^ 2 = (u s + u t) * (u s - u t)
    ring
  rw [hdiff, Complex.normSq_mul]
  have hsum_le : Complex.normSq (u s + u t) ≤ 4 := by
    have h1 := normSq_add_le (u s) (u t)
    rw [hu_norm s, hu_norm t] at h1
    have h2 : (2 : ℝ) * (1 + 1) = 4 := by norm_num
    rw [h2] at h1
    exact h1
  have hus_sub : Complex.normSq (u s - u t) ≤ 16 * (s - t) ^ 2 := by
    have hds_pos : (0 : ℝ) < 1 + s * s := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg s)
    have hdt_pos : (0 : ℝ) < 1 + t * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t)
    have hds : ((1 + s * s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hds_pos)
    have hdt : ((1 + t * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdt_pos)
    have hrew : u s - u t =
        ((((2 * (t - s) * (s + t) : ℝ) : ℂ) + ((2 * (s - t) * (1 - s * t) : ℝ) : ℂ) * Complex.I) /
          (((1 + s * s) * (1 + t * t) : ℝ) : ℂ)) := by
      dsimp only [u]
      rw [div_sub_div _ _ hds hdt]
      congr 1
      · push_cast; ring
      · push_cast; ring
    rw [hrew, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im]
    have hds1 : (1 : ℝ) ≤ 1 + s * s := le_add_of_nonneg_right (mul_self_nonneg s)
    have hdt1 : (1 : ℝ) ≤ 1 + t * t := le_add_of_nonneg_right (mul_self_nonneg t)
    have hd1 : (1 : ℝ) ≤ (1 + s * s) * (1 + t * t) := by
      simpa using mul_le_mul hds1 hdt1 zero_le_one (le_of_lt hds_pos)
    have hden_ge1 : (1 : ℝ) ≤ ((1 + s * s) * (1 + t * t)) * ((1 + s * s) * (1 + t * t)) := by
      simpa using mul_le_mul hd1 hd1 zero_le_one (le_trans zero_le_one hd1)
    have hden_pos : (0 : ℝ) < ((1 + s * s) * (1 + t * t)) * ((1 + s * s) * (1 + t * t)) :=
      lt_of_lt_of_le zero_lt_one hden_ge1
    have hst_sum : s + t ≤ 2 := by
      have := add_le_add hs1 ht1; norm_num at this; exact this
    have hst_sq : (s + t) * (s + t) ≤ 4 := by
      have h1 := mul_le_mul hst_sum hst_sum (add_nonneg hs0 ht0) (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at h1; exact h1
    have hst_prod_nn : 0 ≤ s * t := mul_nonneg hs0 ht0
    have hst_prod_le1 : s * t ≤ 1 := by
      simpa using mul_le_mul hs1 ht1 ht0 zero_le_one
    have h1mst_nn : 0 ≤ 1 - s * t := sub_nonneg.mpr hst_prod_le1
    have h1mst_le1 : 1 - s * t ≤ 1 := sub_le_self 1 hst_prod_nn
    have h1mst_sq : (1 - s * t) * (1 - s * t) ≤ 1 := by
      simpa using mul_le_mul h1mst_le1 h1mst_le1 h1mst_nn zero_le_one
    have hnum_eq :
        (2 * (t - s) * (s + t) + (2 * (s - t) * (1 - s * t) * 0 - 0 * 1)) *
        (2 * (t - s) * (s + t) + (2 * (s - t) * (1 - s * t) * 0 - 0 * 1)) +
        (0 + (2 * (s - t) * (1 - s * t) * 1 + 0 * 0)) *
        (0 + (2 * (s - t) * (1 - s * t) * 1 + 0 * 0)) =
        (4 * ((s + t) * (s + t)) + 4 * ((1 - s * t) * (1 - s * t))) * (s - t) ^ 2 := by ring
    rw [hnum_eq]
    have hcoeff : 4 * ((s + t) * (s + t)) + 4 * ((1 - s * t) * (1 - s * t)) ≤ 20 := by
      have h1 : 4 * ((s + t) * (s + t)) ≤ 4 * 4 := mul_le_mul_of_nonneg_left hst_sq (by norm_num)
      have h2 : 4 * ((1 - s * t) * (1 - s * t)) ≤ 4 * 1 := mul_le_mul_of_nonneg_left h1mst_sq (by norm_num)
      have h3 := add_le_add h1 h2
      norm_num at h3; exact h3
    -- Wait: 4 * 4 + 4 * 1 = 20 ≤ 20, even better: (s+t)^2 + (1-st)^2 = 1 + s^2 + t^2 + s^2 t^2 = (1+s^2)(1+t^2) ≤ 4!
    have hmagic : (s + t) * (s + t) + (1 - s * t) * (1 - s * t) = (1 + s * s) * (1 + t * t) := by ring
    have h1s2 : 1 + s * s ≤ 2 := by
      have hss : s * s ≤ 1 := by simpa using mul_le_mul hs1 hs1 hs0 zero_le_one
      have h1 := add_le_add_right hss 1; norm_num at h1; exact h1
    have h1t2 : 1 + t * t ≤ 2 := by
      have htt : t * t ≤ 1 := by simpa using mul_le_mul ht1 ht1 ht0 zero_le_one
      have h1 := add_le_add_right htt 1; norm_num at h1; exact h1
    have hprod_le4 : (1 + s * s) * (1 + t * t) ≤ 4 := by
      have h1 := mul_le_mul h1s2 h1t2 (le_of_lt hdt_pos) (by norm_num : (0 : ℝ) ≤ 2)
      norm_num at h1; exact h1
    have hnum_le : (4 * ((s + t) * (s + t)) + 4 * ((1 - s * t) * (1 - s * t))) * (s - t) ^ 2 ≤
        16 * (s - t) ^ 2 := by
      have h4 : 4 * ((s + t) * (s + t)) + 4 * ((1 - s * t) * (1 - s * t)) =
          4 * ((1 + s * s) * (1 + t * t)) := by rw [← mul_add, hmagic]
      rw [h4]
      have h16 : 4 * ((1 + s * s) * (1 + t * t)) ≤ 16 := by
        have := mul_le_mul_of_nonneg_left hprod_le4 (by norm_num : (0 : ℝ) ≤ 4)
        norm_num at this; exact this
      exact mul_le_mul_of_nonneg_right h16 (sq_nonneg (s - t))
    have _ := hcoeff
    exact div_le_of_le_mul₀ (le_of_lt hden_pos) (mul_nonneg (by norm_num) (sq_nonneg _))
      (le_trans hnum_le (le_mul_of_one_le_right (mul_nonneg (by norm_num) (sq_nonneg _)) hden_ge1))
  have h64 : (4 : ℝ) * (16 * (s - t) ^ 2) = 64 * (s - t) ^ 2 := by ring
  rw [← h64]
  exact mul_le_mul hsum_le hus_sub (Complex.normSq_nonneg _) (by norm_num)

private noncomputable def swapPathMat (p q : Nat) (t : ℝ) (i j : Nat) : ℂ :=
  kronecker i j +
    ((circlePath t - 1) / 2) * (kronecker i p - kronecker i q) * (kronecker j p - kronecker j q)

private lemma swapPathMat_unitary {p q : Nat} (hpq : p ≠ q) (t : ℝ) :
    IsUnitaryMat (swapPathMat p q t) := by
  set M := max p q + 1
  have hp : p < M := by omega
  have hq : q < M := by omega
  have hsupp : ∀ i j, M ≤ i ∨ M ≤ j → swapPathMat p q t i j = kronecker i j := by
    intro i j hij
    unfold swapPathMat
    rcases hij with hi | hj
    · have hip : i ≠ p := by omega
      have hiq : i ≠ q := by omega
      simp [kronecker, hip, hiq]
    · have hjp : j ≠ p := by omega
      have hjq : j ≠ q := by omega
      simp [kronecker, hjp, hjq]
  have hadj : ∀ i j, adjoint (swapPathMat p q t) i j =
      kronecker i j +
        ((starRingEnd ℂ (circlePath t) - 1) / 2) *
          (kronecker i p - kronecker i q) * (kronecker j p - kronecker j q) := by
    intro i j
    unfold adjoint swapPathMat
    have hkr : ∀ a b, starRingEnd ℂ (kronecker a b) = kronecker b a := by
      intro a b
      unfold kronecker
      by_cases h : a = b
      · subst h; simp
      · have h' : b ≠ a := fun he => h he.symm
        simp [h, h']
    have hkr' : ∀ a b, starRingEnd ℂ (kronecker a b) = kronecker a b := by
      intro a b
      unfold kronecker
      by_cases h : a = b
      · subst h; simp
      · simp [h]
    rw [map_add, map_mul, map_mul, map_div₀, map_sub, map_sub, map_sub,
        hkr j i, hkr' j p, hkr' j q, hkr' i p, hkr' i q]
    have h2 : starRingEnd ℂ (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    have h1 : starRingEnd ℂ (1 : ℂ) = 1 := map_one _
    rw [h2, h1]
    ring
  have hprod : ∀ (c₁ c₂ : ℂ), c₁ + c₂ + c₁ * c₂ = 0 →
      ∀ i j, i < M → j < M →
        sumC M (fun k =>
          (kronecker i k + (c₁ / 2) * (kronecker i p - kronecker i q) * (kronecker k p - kronecker k q)) *
          (kronecker k j + (c₂ / 2) * (kronecker k p - kronecker k q) * (kronecker j p - kronecker j q))) =
        kronecker i j := by
    intro c₁ c₂ hc i j hi hj
    set ui := kronecker i p - kronecker i q
    set vj := kronecker j p - kronecker j q
    have hexp : ∀ k,
        (kronecker i k + (c₁ / 2) * ui * (kronecker k p - kronecker k q)) *
        (kronecker k j + (c₂ / 2) * (kronecker k p - kronecker k q) * vj) =
        kronecker i k * kronecker k j +
        (c₂ / 2) * vj * (kronecker i k * (kronecker k p - kronecker k q)) +
        (c₁ / 2) * ui * ((kronecker k p - kronecker k q) * kronecker k j) +
        (c₁ / 2) * (c₂ / 2) * ui * vj * ((kronecker k p - kronecker k q) * (kronecker k p - kronecker k q)) :=
      fun k => by ring
    rw [sumC_congr (fun k _ => hexp k)]
    simp only [sumC_add, sumC_mul_left]
    rw [sumC_kronecker_left hi, sumC_kronecker_left hi, sumC_kronecker_right hj]
    have hsq : sumC M (fun k => (kronecker k p - kronecker k q) * (kronecker k p - kronecker k q)) = 2 := by
      have hsub : ∀ k, (kronecker k p - kronecker k q) * (kronecker k p - kronecker k q) =
          kronecker k p * kronecker k p - 2 * (kronecker k p * kronecker k q) + kronecker k q * kronecker k q :=
        fun k => by ring
      rw [sumC_congr (fun k _ => hsub k), sumC_add, sumC_sub, sumC_mul_left,
          sumC_kronecker_right hp, sumC_kronecker_right hq, sumC_kronecker_right hq]
      simp [kronecker, hpq.symm]
      norm_num
    rw [hsq]
    have hfinal : kronecker i j + (c₂ / 2) * vj * ui + (c₁ / 2) * ui * vj +
        (c₁ / 2) * (c₂ / 2) * ui * vj * 2 =
        kronecker i j + (c₁ + c₂ + c₁ * c₂) * (ui * vj / 2) := by ring
    rw [hfinal, hc, zero_mul, add_zero]
  have hc1 : (starRingEnd ℂ (circlePath t) - 1) + (circlePath t - 1) +
      (starRingEnd ℂ (circlePath t) - 1) * (circlePath t - 1) = 0 := by
    calc (starRingEnd ℂ (circlePath t) - 1) + (circlePath t - 1) +
        (starRingEnd ℂ (circlePath t) - 1) * (circlePath t - 1)
        = starRingEnd ℂ (circlePath t) * circlePath t - 1 := by ring
      _ = 1 - 1 := by rw [circlePath_mul_conj t]
      _ = 0 := sub_self 1
  have hc2 : (circlePath t - 1) + (starRingEnd ℂ (circlePath t) - 1) +
      (circlePath t - 1) * (starRingEnd ℂ (circlePath t) - 1) = 0 := by
    calc (circlePath t - 1) + (starRingEnd ℂ (circlePath t) - 1) +
        (circlePath t - 1) * (starRingEnd ℂ (circlePath t) - 1)
        = starRingEnd ℂ (circlePath t) * circlePath t - 1 := by ring
      _ = 1 - 1 := by rw [circlePath_mul_conj t]
      _ = 0 := sub_self 1
  refine ⟨M, hsupp, ?_, ?_⟩
  · intro i j hi hj
    unfold matMulN
    rw [sumC_congr (fun k _ => by rw [hadj i k])]
    exact hprod _ _ hc1 i j hi hj
  · intro i j hi hj
    unfold matMulN
    rw [sumC_congr (fun k _ => by rw [hadj k j])]
    exact hprod _ _ hc2 i j hi hj

private noncomputable def swapPath {p q : Nat} (hpq : p ≠ q) (t : ℝ) : UInf :=
  ⟨swapPathMat p q t, swapPathMat_unitary hpq t⟩

private lemma swapPath_zero {p q : Nat} (hpq : p ≠ q) : swapPath hpq 0 = uId := by
  apply Subtype.ext
  funext i j
  change swapPathMat p q 0 i j = kronecker i j
  unfold swapPathMat
  rw [circlePath_zero]
  simp

private def swapFn (p q k : Nat) : Nat :=
  if k = p then q else if k = q then p else k

private lemma swapPath_one {p q : Nat} (hpq : p ≠ q) (i j : Nat) :
    (swapPath hpq 1).1 i j = kronecker i (swapFn p q j) := by
  change swapPathMat p q 1 i j = kronecker i (swapFn p q j)
  unfold swapPathMat swapFn kronecker
  rw [circlePath_one]
  by_cases hjp : j = p
  · subst hjp
    rw [if_pos rfl]
    by_cases hij : i = j
    · subst hij
      simp [hpq]
      ring
    · by_cases hiq : i = q
      · subst hiq
        simp [hpq, hpq.symm]
        norm_num
      · simp [hij, hiq, hpq]
  · by_cases hjq : j = q
    · subst hjq
      rw [if_neg hjp, if_pos rfl]
      by_cases hij : i = j
      · subst hij
        simp [hpq.symm]
        ring
      · by_cases hip : i = p
        · subst hip
          simp [hpq, hpq.symm]
          norm_num
        · simp [hij, hip, hpq.symm]
    · simp [hjp, hjq]

private lemma swapPath_isContPath {p q : Nat} (hpq : p ≠ q) : IsContPath (swapPath hpq) := by
  refine ⟨⟨max p q + 1, fun t i j hij => ?_⟩, ?_⟩
  · change swapPathMat p q t i j = kronecker i j
    unfold swapPathMat
    rcases hij with hi | hj
    · have hip : i ≠ p := by omega
      have hiq : i ≠ q := by omega
      simp [kronecker, hip, hiq]
    · have hjp : j ≠ p := by omega
      have hjq : j ≠ q := by omega
      simp [kronecker, hjp, hjq]
  · intro i j ε hε
    refine ⟨min 1 (ε / 1024), lt_min zero_lt_one (div_pos hε (by norm_num)), ?_⟩
    intro s t hs0 hs1 ht0 ht1 hst
    change Complex.normSq (swapPathMat p q s i j - swapPathMat p q t i j) < ε
    have hdiff : swapPathMat p q s i j - swapPathMat p q t i j =
        (circlePath s - circlePath t) *
          ((kronecker i p - kronecker i q) * (kronecker j p - kronecker j q) / 2) := by
      unfold swapPathMat
      ring
    rw [hdiff, Complex.normSq_mul]
    have hfac : Complex.normSq ((kronecker i p - kronecker i q) * (kronecker j p - kronecker j q) / 2) ≤ 1 := by
      have hk1 : Complex.normSq (kronecker i p - kronecker i q) ≤ 1 := by
        unfold kronecker
        by_cases h1 : i = p
        · subst h1; simp [hpq]
        · by_cases h2 : i = q
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hk2 : Complex.normSq (kronecker j p - kronecker j q) ≤ 1 := by
        unfold kronecker
        by_cases h1 : j = p
        · subst h1; simp [hpq]
        · by_cases h2 : j = q
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [Complex.normSq_div, Complex.normSq_mul]
      have h2 : Complex.normSq (2 : ℂ) = 4 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
      rw [h2]
      have hmul1 : Complex.normSq (kronecker i p - kronecker i q) *
          Complex.normSq (kronecker j p - kronecker j q) ≤ 1 :=
        le_trans (mul_le_mul hk1 hk2 (Complex.normSq_nonneg _) zero_le_one) (by norm_num)
      exact div_le_of_le_mul₀ (by norm_num) zero_le_one (le_trans hmul1 (by norm_num))
    have hlip := circlePath_lipschitz s t hs0 hs1 ht0 ht1
    have hsq : (s - t) ^ 2 < ε / 1024 := by
      have h1 : |s - t| < 1 := lt_of_lt_of_le hst (min_le_left _ _)
      have h2 : |s - t| < ε / 1024 := lt_of_lt_of_le hst (min_le_right _ _)
      have habs : (s - t) ^ 2 = |s - t| * |s - t| := by rw [← sq, sq_abs]
      rw [habs]
      calc |s - t| * |s - t| ≤ 1 * |s - t| := mul_le_mul_of_nonneg_right (le_of_lt h1) (abs_nonneg _)
        _ = |s - t| := one_mul _
        _ < ε / 1024 := h2
    have hbound : Complex.normSq (circlePath s - circlePath t) *
        Complex.normSq ((kronecker i p - kronecker i q) * (kronecker j p - kronecker j q) / 2) ≤
        Complex.normSq (circlePath s - circlePath t) := by
      simpa using mul_le_mul_of_nonneg_left hfac (Complex.normSq_nonneg _)
    calc Complex.normSq (circlePath s - circlePath t) *
          Complex.normSq ((kronecker i p - kronecker i q) * (kronecker j p - kronecker j q) / 2)
        ≤ Complex.normSq (circlePath s - circlePath t) := hbound
      _ ≤ 64 * (s - t) ^ 2 := hlip
      _ < 64 * (ε / 1024) := mul_lt_mul_of_pos_left hsq (by norm_num)
      _ = ε / 16 := by ring
      _ < ε := div_lt_self hε (by norm_num)

private lemma unitary_entry_normSq_le_one (U : UInf) (i j : Nat) :
    Complex.normSq (U.1 i j) ≤ 1 := by
  rcases U.2 with ⟨N, hsupp, hL, _⟩
  by_cases hi : i < N
  · by_cases hj : j < N
    · have hjj := hL j j hj hj
      unfold matMulN adjoint at hjj
      have hsum : sumC N (fun k => starRingEnd ℂ (U.1 k j) * U.1 k j) =
          (sumR N (fun k => Complex.normSq (U.1 k j)) : ℂ) :=
        innerProd_self_eq_sumR N (fun k => U.1 k j)
      rw [hsum] at hjj
      simp [kronecker] at hjj
      have hreal : sumR N (fun k => Complex.normSq (U.1 k j)) = 1 :=
        Complex.ofReal_injective (by simpa using hjj)
      have hle : ∀ (m : Nat) (f : Nat → ℝ), (∀ k, k < m → 0 ≤ f k) →
          ∀ k, k < m → f k ≤ sumR m f := by
        intro m f hf
        induction m with
        | zero => intro k hk; omega
        | succ n ih =>
          intro k hk
          simp only [sumR]
          by_cases hkn : k < n
          · exact le_trans (ih (fun a ha => hf a (Nat.lt_succ_of_lt ha)) k hkn)
              (le_add_of_nonneg_right (hf n (Nat.lt_succ_self n)))
          · have heq : k = n := by omega
            subst heq
            exact le_add_of_nonneg_left (sumR_nonneg k f (fun a ha => hf a (Nat.lt_succ_of_lt ha)))
      have h1 := hle N (fun k => Complex.normSq (U.1 k j)) (fun k _ => Complex.normSq_nonneg _) i hi
      rw [hreal] at h1
      exact h1
    · rw [hsupp i j (Or.inr (by omega))]
      unfold kronecker
      by_cases h : i = j <;> simp [h]
  · rw [hsupp i j (Or.inl (by omega))]
    unfold kronecker
    by_cases h : i = j <;> simp [h]

private def uMulMat (M : Nat) (A B : Nat → Nat → ℂ) (i j : Nat) : ℂ :=
  if i < M ∧ j < M then matMulN M A B i j else kronecker i j

private lemma uMul_isUnitary {U V : UInf} {M : Nat}
    (hU : ∀ i j, M ≤ i ∨ M ≤ j → U.1 i j = kronecker i j)
    (hV : ∀ i j, M ≤ i ∨ M ≤ j → V.1 i j = kronecker i j) :
    IsUnitaryMat (uMulMat M U.1 V.1) := by
  rcases U.2 with ⟨N₁, hs₁, hL₁, hR₁⟩
  rcases V.2 with ⟨N₂, hs₂, hL₂, hR₂⟩
  set K := max M (max N₁ N₂)
  have heU := unitary_extend (M := K) (le_trans (le_max_left N₁ N₂) (le_max_right M (max N₁ N₂))) hs₁ hL₁ hR₁
  have heV := unitary_extend (M := K) (le_trans (le_max_right N₁ N₂) (le_max_right M (max N₁ N₂))) hs₂ hL₂ hR₂
  have hUM : ∀ i j, i < M → j < M → matMulN M (adjoint U.1) U.1 i j = kronecker i j ∧
      matMulN M U.1 (adjoint U.1) i j = kronecker i j := by
    intro i j hi hj
    have hiK : i < K := lt_of_lt_of_le hi (le_max_left M (max N₁ N₂))
    have hjK : j < K := lt_of_lt_of_le hj (le_max_left M (max N₁ N₂))
    constructor
    · rw [← heU.2.1 i j hiK hjK]
      unfold matMulN
      exact (sumC_extend (le_max_left M (max N₁ N₂)) _ (fun k hk => by
        rw [hU k j (Or.inl hk)]
        have hne : k ≠ j := by omega
        simp [kronecker, hne])).symm
    · rw [← heU.2.2 i j hiK hjK]
      unfold matMulN
      exact (sumC_extend (le_max_left M (max N₁ N₂)) _ (fun k hk => by
        rw [hU i k (Or.inr hk)]
        have hne : i ≠ k := by omega
        simp [kronecker, hne])).symm
  have hVM : ∀ i j, i < M → j < M → matMulN M (adjoint V.1) V.1 i j = kronecker i j ∧
      matMulN M V.1 (adjoint V.1) i j = kronecker i j := by
    intro i j hi hj
    have hiK : i < K := lt_of_lt_of_le hi (le_max_left M (max N₁ N₂))
    have hjK : j < K := lt_of_lt_of_le hj (le_max_left M (max N₁ N₂))
    constructor
    · rw [← heV.2.1 i j hiK hjK]
      unfold matMulN
      exact (sumC_extend (le_max_left M (max N₁ N₂)) _ (fun k hk => by
        rw [hV k j (Or.inl hk)]
        have hne : k ≠ j := by omega
        simp [kronecker, hne])).symm
    · rw [← heV.2.2 i j hiK hjK]
      unfold matMulN
      exact (sumC_extend (le_max_left M (max N₁ N₂)) _ (fun k hk => by
        rw [hV i k (Or.inr hk)]
        have hne : i ≠ k := by omega
        simp [kronecker, hne])).symm
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i j hij
    unfold uMulMat
    have hnot : ¬ (i < M ∧ j < M) := by omega
    rw [if_neg hnot]
  · intro i j hi hj
    unfold matMulN adjoint uMulMat
    unfold matMulN
    have h1 : sumC M (fun k =>
        starRingEnd ℂ (if k < M ∧ i < M then sumC M (fun r => U.1 k r * V.1 r i) else kronecker k i) *
        (if k < M ∧ j < M then sumC M (fun s => U.1 k s * V.1 s j) else kronecker k j)) =
        sumC M (fun r => sumC M (fun s =>
          starRingEnd ℂ (V.1 r i) * V.1 s j * sumC M (fun k => adjoint U.1 r k * U.1 k s))) := by
      have hinner : sumC M (fun k =>
          starRingEnd ℂ (if k < M ∧ i < M then sumC M (fun r => U.1 k r * V.1 r i) else kronecker k i) *
          (if k < M ∧ j < M then sumC M (fun s => U.1 k s * V.1 s j) else kronecker k j)) =
          sumC M (fun k => sumC M (fun r => sumC M (fun s =>
            starRingEnd ℂ (V.1 r i) * V.1 s j * (adjoint U.1 r k * U.1 k s)))) := by
        refine sumC_congr (fun k hk => ?_)
        rw [if_pos ⟨hk, hi⟩, if_pos ⟨hk, hj⟩, sumC_conj, ← sumC_mul_right]
        refine sumC_congr (fun r _ => ?_)
        rw [← sumC_mul_left]
        refine sumC_congr (fun s _ => ?_)
        unfold adjoint
        rw [map_mul]
        ring
      rw [hinner, sumC_swap]
      refine sumC_congr (fun r _ => ?_)
      rw [sumC_swap]
      refine sumC_congr (fun s _ => ?_)
      rw [← sumC_mul_left]
    rw [h1]
    have h2 : sumC M (fun r => sumC M (fun s =>
        starRingEnd ℂ (V.1 r i) * V.1 s j * sumC M (fun k => adjoint U.1 r k * U.1 k s))) =
        sumC M (fun r => adjoint V.1 i r * V.1 r j) := by
      refine sumC_congr (fun r hr => ?_)
      rw [sumC_congr (g := fun s => kronecker r s * (starRingEnd ℂ (V.1 r i) * V.1 s j)) (fun s hs => by
        change starRingEnd ℂ (V.1 r i) * V.1 s j * matMulN M (adjoint U.1) U.1 r s = _
        rw [(hUM r s hr hs).1, mul_comm]), sumC_kronecker_left hr]
      unfold adjoint
      ring
    rw [h2]
    exact (hVM i j hi hj).1
  · intro i j hi hj
    unfold matMulN adjoint uMulMat
    unfold matMulN
    have h1 : sumC M (fun k =>
        (if i < M ∧ k < M then sumC M (fun r => U.1 i r * V.1 r k) else kronecker i k) *
        starRingEnd ℂ (if j < M ∧ k < M then sumC M (fun s => U.1 j s * V.1 s k) else kronecker j k)) =
        sumC M (fun r => sumC M (fun s =>
          U.1 i r * starRingEnd ℂ (U.1 j s) * sumC M (fun k => V.1 r k * adjoint V.1 k s))) := by
      have hinner : sumC M (fun k =>
          (if i < M ∧ k < M then sumC M (fun r => U.1 i r * V.1 r k) else kronecker i k) *
          starRingEnd ℂ (if j < M ∧ k < M then sumC M (fun s => U.1 j s * V.1 s k) else kronecker j k)) =
          sumC M (fun k => sumC M (fun r => sumC M (fun s =>
            U.1 i r * starRingEnd ℂ (U.1 j s) * (V.1 r k * adjoint V.1 k s)))) := by
        refine sumC_congr (fun k hk => ?_)
        rw [if_pos ⟨hi, hk⟩, if_pos ⟨hj, hk⟩, sumC_conj, ← sumC_mul_right]
        refine sumC_congr (fun r _ => ?_)
        rw [← sumC_mul_left]
        refine sumC_congr (fun s _ => ?_)
        unfold adjoint
        rw [map_mul]
        ring
      rw [hinner, sumC_swap]
      refine sumC_congr (fun r _ => ?_)
      rw [sumC_swap]
      refine sumC_congr (fun s _ => ?_)
      rw [← sumC_mul_left]
    rw [h1]
    have h2 : sumC M (fun r => sumC M (fun s =>
        U.1 i r * starRingEnd ℂ (U.1 j s) * sumC M (fun k => V.1 r k * adjoint V.1 k s))) =
        sumC M (fun r => U.1 i r * adjoint U.1 r j) := by
      refine sumC_congr (fun r hr => ?_)
      rw [sumC_congr (g := fun s => kronecker r s * (U.1 i r * starRingEnd ℂ (U.1 j s))) (fun s hs => by
        change U.1 i r * starRingEnd ℂ (U.1 j s) * matMulN M V.1 (adjoint V.1) r s = _
        rw [(hVM r s hr hs).2, mul_comm]), sumC_kronecker_left hr]
      unfold adjoint
      ring
    rw [h2]
    exact (hUM i j hi hj).2

private lemma sumC_normSq_le_four (n : Nat) (f : Nat → ℂ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k, k < n → Complex.normSq (f k) ≤ B) :
    Complex.normSq (sumC n f) ≤ (4 ^ n : ℝ) * B := by
  induction n with
  | zero =>
    simp only [sumC, map_zero, pow_zero, one_mul]
    exact hB0
  | succ m ih =>
    simp only [sumC]
    have h1 := normSq_add_le (sumC m f) (f m)
    have h2 : Complex.normSq (sumC m f) ≤ (4 ^ m : ℝ) * B :=
      ih (fun k hk => hB k (Nat.lt_succ_of_lt hk))
    have h3 : Complex.normSq (f m) ≤ B := hB m (Nat.lt_succ_self m)
    have hpow : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have h3' : B ≤ (4 ^ m : ℝ) * B := le_mul_of_one_le_left hB0 hpow
    have hsum : Complex.normSq (sumC m f) + Complex.normSq (f m) ≤ (4 ^ m : ℝ) * B + (4 ^ m : ℝ) * B :=
      add_le_add h2 (le_trans h3 h3')
    have h4 : 2 * (Complex.normSq (sumC m f) + Complex.normSq (f m)) ≤
        2 * ((4 ^ m : ℝ) * B + (4 ^ m : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    have h5 : 2 * ((4 ^ m : ℝ) * B + (4 ^ m : ℝ) * B) = (4 ^ (m + 1) : ℝ) * B := by
      rw [pow_succ]; ring
    rw [h5] at h4
    exact le_trans h1 h4

private lemma uMul_path_isContPath {γ₁ γ₂ : ℝ → UInf} {M : Nat}
    (h₁ : ∀ t i j, M ≤ i ∨ M ≤ j → (γ₁ t).1 i j = kronecker i j)
    (h₂ : ∀ t i j, M ≤ i ∨ M ≤ j → (γ₂ t).1 i j = kronecker i j)
    (hc₁ : IsContPath γ₁) (hc₂ : IsContPath γ₂) :
    IsContPath (fun t => ⟨uMulMat M (γ₁ t).1 (γ₂ t).1, uMul_isUnitary (h₁ t) (h₂ t)⟩) := by
  refine ⟨⟨M, fun t i j hij => ?_⟩, ?_⟩
  · change uMulMat M (γ₁ t).1 (γ₂ t).1 i j = kronecker i j
    unfold uMulMat
    have hnot : ¬ (i < M ∧ j < M) := by omega
    rw [if_neg hnot]
  · intro i j ε hε
    by_cases hij : i < M ∧ j < M
    · have hpow : (0 : ℝ) < 4 ^ M := pow_pos (by norm_num) M
      have hden : (0 : ℝ) < 8 * (4 ^ M : ℝ) := mul_pos (by norm_num) hpow
      set η := ε / (8 * (4 ^ M : ℝ))
      have hη_pos : 0 < η := div_pos hε hden
      have hfind : ∀ k : Nat, ∃ δ : ℝ, 0 < δ ∧
          ∀ r, r < k → ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |s - t| < δ →
            Complex.normSq ((γ₁ s).1 i r - (γ₁ t).1 i r) < η ∧
            Complex.normSq ((γ₂ s).1 r j - (γ₂ t).1 r j) < η := by
        intro k
        induction k with
        | zero => exact ⟨1, zero_lt_one, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
        | succ m ih =>
          rcases ih with ⟨δ₀, hδ₀, hm⟩
          rcases hc₁.2 i m η hη_pos with ⟨δ₁, hδ₁, h1m⟩
          rcases hc₂.2 m j η hη_pos with ⟨δ₂, hδ₂, h2m⟩
          refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), ?_⟩
          intro r hr s t hs0 hs1 ht0 ht1 hst
          by_cases hrm : r < m
          · exact hm r hrm s t hs0 hs1 ht0 ht1 (lt_of_lt_of_le hst (min_le_left _ _))
          · have heq : r = m := by omega
            subst heq
            exact ⟨h1m s t hs0 hs1 ht0 ht1 (lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_left _ _))),
                   h2m s t hs0 hs1 ht0 ht1 (lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
      rcases hfind M with ⟨δ, hδ, hM⟩
      refine ⟨δ, hδ, fun s t hs0 hs1 ht0 ht1 hst => ?_⟩
      change Complex.normSq (uMulMat M (γ₁ s).1 (γ₂ s).1 i j - uMulMat M (γ₁ t).1 (γ₂ t).1 i j) < ε
      unfold uMulMat matMulN
      rw [if_pos hij, if_pos hij, ← sumC_sub]
      have hterm : ∀ r, r < M →
          Complex.normSq ((γ₁ s).1 i r * (γ₂ s).1 r j - (γ₁ t).1 i r * (γ₂ t).1 r j) ≤ 4 * η := by
        intro r hr
        have hrew : (γ₁ s).1 i r * (γ₂ s).1 r j - (γ₁ t).1 i r * (γ₂ t).1 r j =
            ((γ₁ s).1 i r - (γ₁ t).1 i r) * (γ₂ s).1 r j +
            (γ₁ t).1 i r * ((γ₂ s).1 r j - (γ₂ t).1 r j) := by ring
        rw [hrew]
        have hadd := normSq_add_le
          (((γ₁ s).1 i r - (γ₁ t).1 i r) * (γ₂ s).1 r j)
          ((γ₁ t).1 i r * ((γ₂ s).1 r j - (γ₂ t).1 r j))
        rw [Complex.normSq_mul, Complex.normSq_mul] at hadd
        have hb1 := unitary_entry_normSq_le_one (γ₂ s) r j
        have hb2 := unitary_entry_normSq_le_one (γ₁ t) i r
        have hst' := hM r hr s t hs0 hs1 ht0 ht1 hst
        have hp1 : Complex.normSq ((γ₁ s).1 i r - (γ₁ t).1 i r) * Complex.normSq ((γ₂ s).1 r j) ≤ η :=
          le_trans (mul_le_mul_of_nonneg_left hb1 (Complex.normSq_nonneg _)) (by rw [mul_one]; exact le_of_lt hst'.1)
        have hp2 : Complex.normSq ((γ₁ t).1 i r) * Complex.normSq ((γ₂ s).1 r j - (γ₂ t).1 r j) ≤ η :=
          le_trans (mul_le_mul_of_nonneg_right hb2 (Complex.normSq_nonneg _)) (by rw [one_mul]; exact le_of_lt hst'.2)
        have hsum : Complex.normSq ((γ₁ s).1 i r - (γ₁ t).1 i r) * Complex.normSq ((γ₂ s).1 r j) +
            Complex.normSq ((γ₁ t).1 i r) * Complex.normSq ((γ₂ s).1 r j - (γ₂ t).1 r j) ≤ η + η :=
          add_le_add hp1 hp2
        have hmul2 : 2 * (Complex.normSq ((γ₁ s).1 i r - (γ₁ t).1 i r) * Complex.normSq ((γ₂ s).1 r j) +
            Complex.normSq ((γ₁ t).1 i r) * Complex.normSq ((γ₂ s).1 r j - (γ₂ t).1 r j)) ≤ 2 * (η + η) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
        have h4 : 2 * (η + η) = 4 * η := by ring
        rw [h4] at hmul2
        exact le_trans hadd hmul2
      have hle := sumC_normSq_le_four M
        (fun r => (γ₁ s).1 i r * (γ₂ s).1 r j - (γ₁ t).1 i r * (γ₂ t).1 r j)
        (4 * η) (mul_nonneg (by norm_num) (le_of_lt hη_pos)) hterm
      have hcalc : (4 ^ M : ℝ) * (4 * η) = ε / 2 := by
        dsimp only [η]
        have hne : (4 ^ M : ℝ) ≠ 0 := ne_of_gt hpow
        have h1 : (4 ^ M : ℝ) * (4 * (ε / (8 * (4 ^ M : ℝ)))) =
            (4 * (4 ^ M : ℝ)) * (ε / (2 * (4 * (4 ^ M : ℝ)))) := by ring
        rw [h1, div_mul_eq_div_div, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hne)]
      rw [hcalc] at hle
      exact lt_of_le_of_lt hle (div_lt_self hε one_lt_two)
    · refine ⟨1, zero_lt_one, fun s t _ _ _ _ _ => ?_⟩
      change Complex.normSq (uMulMat M (γ₁ s).1 (γ₂ s).1 i j - uMulMat M (γ₁ t).1 (γ₂ t).1 i j) < ε
      unfold uMulMat
      rw [if_neg hij, if_neg hij, sub_self, map_zero]
      exact hε

private def permMat (π : Nat → Nat) (i j : Nat) : ℂ :=
  kronecker i (π j)

private lemma perm_path_exists (M : Nat) :
    ∀ (π : Nat → Nat),
      (∀ a b, π a = π b → a = b) →
      (∀ k, M ≤ k → π k = k) →
      ∃ (W : UInf) (γ : ℝ → UInf),
        IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
        (∀ t i j, M ≤ i ∨ M ≤ j → (γ t).1 i j = kronecker i j) ∧
        (∀ i j, W.1 i j = permMat π i j) := by
  induction M with
  | zero =>
    intro π _ hfix
    refine ⟨uId, fun _ => uId, ?_, rfl, rfl, fun _ _ _ _ => rfl, ?_⟩
    · refine ⟨⟨0, fun _ _ _ _ => rfl⟩, fun _ _ ε hε => ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ => by
        simp [uId, hε]⟩⟩
    · intro i j
      unfold permMat uId
      rw [hfix j (Nat.zero_le _)]
  | succ m ih =>
    intro π hinj hfix
    by_cases hm : π m = m
    · have hfix' : ∀ k, m ≤ k → π k = k := by
        intro k hk
        by_cases hkm : k = m
        · subst hkm; exact hm
        · exact hfix k (by omega)
      rcases ih π hinj hfix' with ⟨W, γ, hcont, h0, h1, hsupp, hW⟩
      exact ⟨W, γ, hcont, h0, h1, fun t i j hij => hsupp t i j (by omega), hW⟩
    · set p := π m
      have hpm_lt : p < m := by
        by_contra hge
        have hpm : m ≤ p := by omega
        by_cases hp_eq : p = m
        · exact hm hp_eq
        · have hge1 : m + 1 ≤ p := by omega
          have := hinj m p (by rw [hfix p hge1])
          omega
      have hpm_ne : p ≠ m := by omega
      set π' : Nat → Nat := fun k => swapFn p m (π k)
      have hswap_inv : ∀ x, swapFn p m (swapFn p m x) = x := by
        intro x
        unfold swapFn
        by_cases h1 : x = p
        · subst h1; simp [hpm_ne.symm]
        · by_cases h2 : x = m
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hinj' : ∀ a b, π' a = π' b → a = b := by
        intro a b hab
        have := congrArg (swapFn p m) hab
        dsimp only [π'] at this
        rw [hswap_inv, hswap_inv] at this
        exact hinj a b this
      have hfix' : ∀ k, m ≤ k → π' k = k := by
        intro k hk
        dsimp only [π']
        by_cases hkm : k = m
        · subst hkm
          unfold swapFn
          rw [if_pos rfl]
        · have hkm1 : m + 1 ≤ k := by omega
          rw [hfix k hkm1]
          unfold swapFn
          have h1 : k ≠ p := by omega
          have h2 : k ≠ m := by omega
          rw [if_neg h1, if_neg h2]
      rcases ih π' hinj' hfix' with ⟨W', γ', hcont', h0', h1', hsupp', hW'⟩
      have hsuppS : ∀ t i j, m + 1 ≤ i ∨ m + 1 ≤ j → (swapPath hpm_ne t).1 i j = kronecker i j := by
        intro t i j hij
        change swapPathMat p m t i j = kronecker i j
        unfold swapPathMat
        rcases hij with hi | hj
        · have hip : i ≠ p := by omega
          have him : i ≠ m := by omega
          simp [kronecker, hip, him]
        · have hjp : j ≠ p := by omega
          have hjm : j ≠ m := by omega
          simp [kronecker, hjp, hjm]
      have hsuppG : ∀ t i j, m + 1 ≤ i ∨ m + 1 ≤ j → (γ' t).1 i j = kronecker i j :=
        fun t i j hij => hsupp' t i j (by omega)
      set γ : ℝ → UInf := fun t =>
        ⟨uMulMat (m + 1) (swapPath hpm_ne t).1 (γ' t).1, uMul_isUnitary (hsuppS t) (hsuppG t)⟩
      refine ⟨γ 1, γ, uMul_path_isContPath hsuppS hsuppG (swapPath_isContPath hpm_ne) hcont', ?_, rfl, ?_, ?_⟩
      · apply Subtype.ext
        funext i j
        change uMulMat (m + 1) (swapPath hpm_ne 0).1 (γ' 0).1 i j = kronecker i j
        rw [swapPath_zero, h0']
        unfold uMulMat matMulN uId
        by_cases hij : i < m + 1 ∧ j < m + 1
        · rw [if_pos hij, sumC_kronecker_left hij.1]
        · rw [if_neg hij]
      · intro t i j hij
        change uMulMat (m + 1) (swapPath hpm_ne t).1 (γ' t).1 i j = kronecker i j
        unfold uMulMat
        have hnot : ¬ (i < m + 1 ∧ j < m + 1) := by omega
        rw [if_neg hnot]
      · intro i j
        change uMulMat (m + 1) (swapPath hpm_ne 1).1 (γ' 1).1 i j = permMat π i j
        rw [h1']
        unfold uMulMat matMulN permMat
        by_cases hij : i < m + 1 ∧ j < m + 1
        · rw [if_pos hij]
          have hπ'j : π' j < m + 1 := by
            by_cases hjm : j < m
            · have : π' j < m := by
                by_contra hge
                have hfixj := hfix' (π' j) (by omega)
                have := hinj' j (π' j) hfixj.symm
                omega
              omega
            · have hjm' : j = m := by omega
              subst hjm'
              rw [hfix' j (le_refl _)]
              omega
          rw [sumC_congr (fun k _ => by rw [swapPath_one hpm_ne i k, hW' k j])]
          unfold permMat
          rw [sumC_kronecker_right hπ'j]
          dsimp only [π']
          rw [hswap_inv]
        · rw [if_neg hij]
          have hge : m + 1 ≤ i ∨ m + 1 ≤ j := by omega
          rcases hge with hi | hj
          · by_cases hjm : m + 1 ≤ j
            · rw [hfix j hjm]
            · have hπj_lt : π j < m + 1 := by
                by_contra hge2
                have hfixj := hfix (π j) (by omega)
                have := hinj j (π j) hfixj.symm
                omega
              unfold kronecker
              have hne1 : i ≠ j := by omega
              have hne2 : i ≠ π j := by omega
              simp [hne1, hne2]
          · rw [hfix j hj]

private lemma isConjBy_of_perm {W U₁ U₂ : UInf} {M : Nat} (π : Nat → Nat)
    (hinj : ∀ a b, π a = π b → a = b)
    (hfix : ∀ k, M ≤ k → π k = k)
    (hW : ∀ i j, W.1 i j = permMat π i j)
    (hU₁ : ∀ i j, M ≤ i ∨ M ≤ j → U₁.1 i j = kronecker i j)
    (hU₂ : ∀ i j, M ≤ i ∨ M ≤ j → U₂.1 i j = kronecker i j)
    (hconj : ∀ i j, U₁.1 (π i) (π j) = U₂.1 i j) :
    IsConjBy W U₁ U₂ := by
  have hπlt : ∀ k, k < M → π k < M := by
    intro k hk
    by_contra hge
    have := hinj k (π k) (hfix (π k) (by omega)).symm
    omega
  have hWsupp : ∀ i j, M ≤ i ∨ M ≤ j → W.1 i j = kronecker i j := by
    intro i j hij
    rw [hW i j]
    unfold permMat
    rcases hij with hi | hj
    · by_cases hjm : M ≤ j
      · rw [hfix j hjm]
      · have hπj := hπlt j (by omega)
        unfold kronecker
        have h1 : i ≠ π j := by omega
        have h2 : i ≠ j := by omega
        simp [h1, h2]
    · rw [hfix j hj]
  set ProdWU : UInf := ⟨uMulMat M W.1 U₂.1, uMul_isUnitary hWsupp hU₂⟩
  refine ⟨ProdWU, ?_, ?_⟩
  · refine ⟨M, fun i j hij => ⟨hWsupp i j hij, hU₂ i j hij, ?_⟩, fun i j hi hj => ?_⟩
    · change uMulMat M W.1 U₂.1 i j = kronecker i j
      unfold uMulMat
      rw [if_neg (by omega : ¬ (i < M ∧ j < M))]
    · change matMulN M W.1 U₂.1 i j = uMulMat M W.1 U₂.1 i j
      unfold uMulMat
      rw [if_pos ⟨hi, hj⟩]
  · have hAdjsupp : ∀ i j, M ≤ i ∨ M ≤ j → (uAdj W).1 i j = kronecker i j := by
      intro i j hij
      change adjoint W.1 i j = kronecker i j
      unfold adjoint
      rw [hWsupp j i hij.symm]
      unfold kronecker
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun he => h he.symm
        simp [h, h']
    refine ⟨M, fun i j hij => ⟨?_, hAdjsupp i j hij, hU₁ i j hij⟩, ?_⟩
    · change uMulMat M W.1 U₂.1 i j = kronecker i j
      unfold uMulMat
      rw [if_neg (by omega : ¬ (i < M ∧ j < M))]
    · intro i j hi hj
      have hsurj : ∀ y, y < M → ∃ x, x < M ∧ π x = y := by
        intro y hy
        by_contra hnone
        push Not at hnone
        have hWunit : matMulN M W.1 (adjoint W.1) y y = kronecker y y := by
          rcases W.2 with ⟨Nw, hsW, hLW, hRW⟩
          set K := max M Nw
          have heW := unitary_extend (M := K) (le_max_right M Nw) hsW hLW hRW
          have hyK : y < K := lt_of_lt_of_le hy (le_max_left M Nw)
          rw [← heW.2.2 y y hyK hyK]
          unfold matMulN
          exact (sumC_extend (le_max_left M Nw) _ (fun k hk => by
            rw [hWsupp y k (Or.inr hk)]
            have hne : y ≠ k := by omega
            simp [kronecker, hne])).symm
        unfold matMulN at hWunit
        have h0 : sumC M (fun k => W.1 y k * adjoint W.1 k y) = 0 := by
          rw [sumC_congr (g := fun _ => 0) (fun k hk => by
            rw [hW y k]
            unfold permMat
            have hne : y ≠ π k := fun he => hnone k hk he.symm
            simp [kronecker, hne]), sumC_zero]
        rw [h0] at hWunit
        simp [kronecker] at hWunit
      rcases hsurj i hi with ⟨a, ha, rfl⟩
      rcases hsurj j hj with ⟨b, hb, rfl⟩
      unfold matMulN
      have hstep : sumC M (fun k => ProdWU.1 (π a) k * (uAdj W).1 k (π b)) =
          sumC M (fun k => U₂.1 a k * kronecker k b) := by
        refine sumC_congr (fun k hk => ?_)
        have h1 : ProdWU.1 (π a) k = U₂.1 a k := by
          change uMulMat M W.1 U₂.1 (π a) k = U₂.1 a k
          unfold uMulMat matMulN
          rw [if_pos ⟨hi, hk⟩]
          rw [sumC_congr (g := fun r => permMat π (π a) r * U₂.1 r k) (fun r _ => by rw [hW (π a) r])]
          unfold permMat
          have hkr : ∀ r, kronecker (π a) (π r) = kronecker a r := by
            intro r
            unfold kronecker
            by_cases har : a = r
            · subst har; simp
            · have hne : π a ≠ π r := fun h => har (hinj a r h)
              simp [har, hne]
          rw [sumC_congr (g := fun r => kronecker a r * U₂.1 r k) (fun r _ => by rw [hkr r]),
              sumC_kronecker_left ha]
        have h2 : (uAdj W).1 k (π b) = kronecker k b := by
          change adjoint W.1 k (π b) = kronecker k b
          unfold adjoint
          rw [hW (π b) k]
          unfold permMat kronecker
          by_cases hkb : k = b
          · subst hkb; simp
          · have hne : π b ≠ π k := fun h => hkb (hinj b k h).symm
            simp [hkb, hne]
        rw [h1, h2]
      rw [hstep, sumC_kronecker_right hb, hconj a b]

/-!
## Part 5: Extending Partial Bijections on `[0, M)` and Proving Unitality & H-Space Compatibility
-/

private lemma extend_partial_bij (M : Nat) :
    ∀ (k : Nat) (f g : Nat → Nat),
      (∀ a, a < k → f a < M ∧ g a < M) →
      (∀ a b, a < k → b < k → f a = f b → a = b) →
      (∀ a b, a < k → b < k → g a = g b → a = b) →
      ∃ π : Nat → Nat,
        (∀ a b, π a = π b → a = b) ∧
        (∀ n, M ≤ n → π n = n) ∧
        (∀ a, a < k → π (f a) = g a) := by
  intro k
  induction k with
  | zero =>
    intro f g _ _ _
    exact ⟨id, fun _ _ h => h, fun _ _ => rfl, fun _ ha => (Nat.not_lt_zero _ ha).elim⟩
  | succ m ih =>
    intro f g hlt hf hg
    rcases ih f g (fun a ha => hlt a (Nat.lt_succ_of_lt ha))
      (fun a b ha hb => hf a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb))
      (fun a b ha hb => hg a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb)) with
      ⟨π₀, hinj₀, hfix₀, hmap₀⟩
    set p := π₀ (f m)
    set q := g m
    have hswap_inv : ∀ x, swapFn p q (swapFn p q x) = x := by
      intro x
      unfold swapFn
      by_cases hpq : p = q
      · rw [hpq]
        by_cases h : x = q <;> simp [h]
      · by_cases h1 : x = p
        · subst h1; simp [Ne.symm hpq]
        · by_cases h2 : x = q
          · subst h2; simp [h1]
          · simp [h1, h2]
    set π : Nat → Nat := fun x => swapFn p q (π₀ x)
    have hfmM : f m < M := (hlt m (Nat.lt_succ_self m)).1
    have hgmM : q < M := (hlt m (Nat.lt_succ_self m)).2
    have hpM : p < M := by
      by_contra hge
      have := hinj₀ (f m) p (hfix₀ p (by omega)).symm
      omega
    refine ⟨π, ?_, ?_, ?_⟩
    · intro a b hab
      have := congrArg (swapFn p q) hab
      dsimp only [π] at this
      rw [hswap_inv, hswap_inv] at this
      exact hinj₀ a b this
    · intro n hn
      dsimp only [π]
      rw [hfix₀ n hn]
      unfold swapFn
      have h1 : n ≠ p := by omega
      have h2 : n ≠ q := by omega
      rw [if_neg h1, if_neg h2]
    · intro a ha
      dsimp only [π]
      by_cases ham : a < m
      · rw [hmap₀ a ham]
        have hga_neq_q : g a ≠ q := fun he => by
          have := hg a m (Nat.lt_succ_of_lt ham) (Nat.lt_succ_self m) he
          omega
        have hga_neq_p : g a ≠ p := fun he => by
          have h1 : π₀ (f a) = π₀ (f m) := by rw [hmap₀ a ham]; exact he
          have h2 : f a = f m := hinj₀ _ _ h1
          have := hf a m (Nat.lt_succ_of_lt ham) (Nat.lt_succ_self m) h2
          omega
        unfold swapFn
        rw [if_neg hga_neq_p, if_neg hga_neq_q]
      · have heq : a = m := by omega
        subst heq
        unfold swapFn
        rw [if_pos rfl]

private lemma cpAct_unitality (N : Nat) :
    ∃ (W : UInf) (γ : ℝ → UInf),
      IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
      ∀ U : UInf, (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) →
        IsConjBy W (cpAct cpBase U) U := by
  set M := max N (max 1 N * max 1 N)
  have hfg := extend_partial_bij M N (fun b => b) (fun b => sqPair 0 b)
    (fun b hb => ⟨by omega, lt_of_lt_of_le (sqPair_lt_mul (by omega : 0 < max 1 N) (by omega : b < max 1 N)) (le_max_right _ _)⟩)
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => (sqPair_inj h).2)
  rcases hfg with ⟨π, hinj, hfix, hmap⟩
  rcases perm_path_exists M π hinj hfix with ⟨W, γ, hcont, h0, h1, _, hW⟩
  refine ⟨W, γ, hcont, h0, h1, fun U hU => ?_⟩
  let e0 : NonzeroFinVec := {
    val := fun k => kronecker k 0
    bound := 1
    support := fun n hn => by
      unfold kronecker
      have hne : n ≠ 0 := by omega
      rw [if_neg hne]
    nonzero := ⟨0, by simp [kronecker]⟩
  }
  have he0_norm : normSqV e0 = 1 := by
    unfold normSqV
    simp [sumR, e0, kronecker]
  have he0_proj : ∀ a b, projEntry e0 a b = kronecker a 0 * kronecker b 0 := by
    intro a b
    unfold projEntry
    rw [he0_norm]
    dsimp only [e0]
    simp only [Complex.ofReal_one, div_one]
    have hkr : starRingEnd ℂ (kronecker b 0) = kronecker b 0 := by
      unfold kronecker; by_cases h : b = 0 <;> simp [h]
    rw [hkr]
  have hactSupp : ∀ i j, M ≤ i ∨ M ≤ j → (cpAct cpBase U).1 i j = kronecker i j := by
    intro i j hij
    have hB : max 1 N * max 1 N ≤ M := le_max_right _ _
    exact actMat_support e0 U (le_max_left 1 N) (le_max_right 1 N) hU (by omega)
  have hUsuppM : ∀ i j, M ≤ i ∨ M ≤ j → U.1 i j = kronecker i j :=
    fun i j hij => hU i j (by omega)
  refine isConjBy_of_perm π hinj hfix hW hactSupp hUsuppM ?_
  intro i j
  change actMat e0 U (π i) (π j) = U.1 i j
  by_cases hi : i < N
  · by_cases hj : j < N
    · rw [hmap i hi, hmap j hj, actMat_sqPair, he0_proj]
      simp [kronecker]
    · rw [hU i j (Or.inr (by omega))]
      unfold actMat
      dsimp only
      have hkr : kronecker (π i) (π j) = kronecker i j := by
        unfold kronecker
        have h1 : i ≠ j := by omega
        have h2 : π i ≠ π j := fun h => h1 (hinj i j h)
        simp [h1, h2]
      rw [hkr, he0_proj]
      by_cases h0 : (sqUnpair (π j)).1 = 0
      · have hge : N ≤ (sqUnpair (π j)).2 := by
          by_contra hlt
          have hlt' : (sqUnpair (π j)).2 < N := by omega
          have hpair : sqPair 0 (sqUnpair (π j)).2 = π j := by
            rw [← h0, sqPair_sqUnpair]
          have heq : π (sqUnpair (π j)).2 = π j := by rw [hmap _ hlt', hpair]
          have := hinj _ _ heq
          omega
        rw [hU _ _ (Or.inr hge), sub_self, mul_zero, add_zero]
      · simp [kronecker, h0]
  · rw [hU i j (Or.inl (by omega))]
    unfold actMat
    dsimp only
    have hkr : kronecker (π i) (π j) = kronecker i j := by
      unfold kronecker
      by_cases hij : i = j
      · subst hij; simp
      · have hne : π i ≠ π j := fun h => hij (hinj i j h)
        simp [hij, hne]
    rw [hkr, he0_proj]
    by_cases h0 : (sqUnpair (π i)).1 = 0
    · have hge : N ≤ (sqUnpair (π i)).2 := by
        by_contra hlt
        have hlt' : (sqUnpair (π i)).2 < N := by omega
        have hpair : sqPair 0 (sqUnpair (π i)).2 = π i := by
          rw [← h0, sqPair_sqUnpair]
        have heq : π (sqUnpair (π i)).2 = π i := by rw [hmap _ hlt', hpair]
        have := hinj _ _ heq
        omega
      rw [hU _ _ (Or.inl hge), sub_self, mul_zero, add_zero]
    · simp [kronecker, h0]

private lemma cpAct_hspace_compat (N : Nat) :
    ∃ (W : UInf) (γ : ℝ → UInf),
      IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧
      ∀ (u v : NonzeroFinVec) (U : UInf),
        u.bound ≤ N → v.bound ≤ N →
        (∀ i j, N ≤ i ∨ N ≤ j → U.1 i j = kronecker i j) →
        IsConjBy W (cpAct (cpMk u) (cpAct (cpMk v) U)) (cpAct (cpMul (cpMk u) (cpMk v)) U) := by
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨uId, fun _ => uId,
      ⟨⟨0, fun _ _ _ _ => rfl⟩, fun _ _ ε hε => ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ => by simp [uId, hε]⟩⟩,
      rfl, rfl, fun u _ _ hu _ _ => ?_⟩
    rcases u.nonzero with ⟨k, hk⟩
    exact absurd (u.support k (by omega)) hk
  · set B := max N (N * N)
    set M := B * B
    let idxA : Nat → Nat := fun r => r / (N * N)
    let idxB : Nat → Nat := fun r => (r % (N * N)) / N
    let idxC : Nat → Nat := fun r => r % N
    let f : Nat → Nat := fun r => sqPair (sqPair (idxA r) (idxB r)) (idxC r)
    let g : Nat → Nat := fun r => sqPair (idxA r) (sqPair (idxB r) (idxC r))
    have hNpos : 0 < N := by omega
    have hNNpos : 0 < N * N := Nat.mul_pos hNpos hNpos
    have hbounds : ∀ r, r < N * (N * N) → idxA r < N ∧ idxB r < N ∧ idxC r < N := by
      intro r hr
      refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (N * N) N]; exact hr), ?_, Nat.mod_lt r hNpos⟩
      exact Nat.div_lt_of_lt_mul (Nat.mod_lt r hNNpos)
    have hrec : ∀ r, r < N * (N * N) → r = idxA r * (N * N) + idxB r * N + idxC r := by
      intro r _
      have h1 : r = (r / (N * N)) * (N * N) + r % (N * N) := by
        have := Nat.div_add_mod r (N * N); rw [Nat.mul_comm] at this; omega
      have h2 : r % (N * N) = ((r % (N * N)) / N) * N + (r % (N * N)) % N := by
        have := Nat.div_add_mod (r % (N * N)) N; rw [Nat.mul_comm] at this; omega
      have h3 : (r % (N * N)) % N = r % N :=
        Nat.mod_mod_of_dvd r ⟨N, rfl⟩
      dsimp only [idxA, idxB, idxC]
      omega
    have hfinj : ∀ r₁ r₂, r₁ < N * (N * N) → r₂ < N * (N * N) → f r₁ = f r₂ → r₁ = r₂ := by
      intro r₁ r₂ h₁ h₂ heq
      have hp := sqPair_inj heq
      have hp2 := sqPair_inj hp.1
      rw [hrec r₁ h₁, hrec r₂ h₂, hp2.1, hp2.2, hp.2]
    have hginj : ∀ r₁ r₂, r₁ < N * (N * N) → r₂ < N * (N * N) → g r₁ = g r₂ → r₁ = r₂ := by
      intro r₁ r₂ h₁ h₂ heq
      have hp := sqPair_inj heq
      have hp2 := sqPair_inj hp.2
      rw [hrec r₁ h₁, hrec r₂ h₂, hp.1, hp2.1, hp2.2]
    have hflt : ∀ r, r < N * (N * N) → f r < M ∧ g r < M := by
      intro r hr
      rcases hbounds r hr with ⟨ha, hb, hc⟩
      have hab : sqPair (idxA r) (idxB r) < B :=
        lt_of_lt_of_le (sqPair_lt_mul ha hb) (le_max_right N (N * N))
      have hbc : sqPair (idxB r) (idxC r) < B :=
        lt_of_lt_of_le (sqPair_lt_mul hb hc) (le_max_right N (N * N))
      have haB : idxA r < B := lt_of_lt_of_le ha (le_max_left N (N * N))
      have hcB : idxC r < B := lt_of_lt_of_le hc (le_max_left N (N * N))
      exact ⟨sqPair_lt_mul hab hcB, sqPair_lt_mul haB hbc⟩
    rcases extend_partial_bij M (N * (N * N)) f g hflt hfinj hginj with ⟨π, hinj, hfix, hmap⟩
    rcases perm_path_exists M π hinj hfix with ⟨W, γ, hcont, h0, h1, _, hW⟩
    refine ⟨W, γ, hcont, h0, h1, fun u v U hu hv hU => ?_⟩
    have hactV_supp : ∀ i j, B ≤ i ∨ B ≤ j → (cpAct (cpMk v) U).1 i j = kronecker i j := by
      intro i j hij
      have hNN : N * N ≤ B := le_max_right N (N * N)
      exact actMat_support v U hv (le_refl N) hU (by omega)
    have hLHS_supp : ∀ i j, M ≤ i ∨ M ≤ j → (cpAct (cpMk u) (cpAct (cpMk v) U)).1 i j = kronecker i j :=
      fun i j hij => actMat_support u (cpAct (cpMk v) U) (le_trans hu (le_max_left N (N * N))) (le_refl B) hactV_supp hij
    have hRHS_supp : ∀ i j, M ≤ i ∨ M ≤ j → (cpAct (cpMul (cpMk u) (cpMk v)) U).1 i j = kronecker i j := by
      intro i j hij
      have htb : (tensorFinVec u v).bound ≤ B := by
        change max u.bound v.bound * max u.bound v.bound ≤ B
        exact le_trans (Nat.mul_le_mul (max_le hu hv) (max_le hu hv)) (le_max_right N (N * N))
      exact actMat_support (tensorFinVec u v) U htb (le_max_left N (N * N)) hU hij
    have htriple : ∀ a b c, a < N → b < N → c < N →
        π (sqPair (sqPair a b) c) = sqPair a (sqPair b c) := by
      intro a b c ha hb hc
      set r := a * (N * N) + b * N + c
      have hbc_lt : b * N + c < N * N := by
        have h1 : (b + 1) * N ≤ N * N := Nat.mul_le_mul_right N hb
        have h2 : (b + 1) * N = b * N + N := Nat.succ_mul b N
        omega
      have hr : r < N * (N * N) := by
        have h1 : (a + 1) * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) ha
        have h2 : (a + 1) * (N * N) = a * (N * N) + N * N := Nat.succ_mul a (N * N)
        dsimp only [r]
        omega
      have hA : idxA r = a := by
        dsimp only [idxA, r]
        rw [Nat.add_assoc, Nat.mul_comm a (N * N), Nat.mul_add_div hNNpos, Nat.div_eq_of_lt hbc_lt, Nat.add_zero]
      have hmod : r % (N * N) = b * N + c := by
        dsimp only [r]
        rw [Nat.add_assoc, Nat.mul_comm a (N * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hbc_lt]
      have hB : idxB r = b := by
        dsimp only [idxB]
        rw [hmod, Nat.mul_comm b N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt hc, Nat.add_zero]
      have hC : idxC r = c := by
        dsimp only [idxC]
        have h3 : (r % (N * N)) % N = r % N := Nat.mod_mod_of_dvd r ⟨N, rfl⟩
        rw [← h3, hmod, Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hmapr := hmap r hr
      dsimp only [f, g] at hmapr
      rw [hA, hB, hC] at hmapr
      exact hmapr
    refine isConjBy_of_perm π hinj hfix hW hLHS_supp hRHS_supp ?_
    intro i j
    change actMat u (cpAct (cpMk v) U) (π i) (π j) = actMat (tensorFinVec u v) U i j
    set p₁ := sqUnpair i
    set a₁ := (sqUnpair p₁.1).1
    set b₁ := (sqUnpair p₁.1).2
    set c₁ := p₁.2
    set p₂ := sqUnpair j
    set a₂ := (sqUnpair p₂.1).1
    set b₂ := (sqUnpair p₂.1).2
    set c₂ := p₂.2
    have hi_eq : i = sqPair (sqPair a₁ b₁) c₁ := by
      dsimp only [a₁, b₁, c₁, p₁]
      rw [sqPair_sqUnpair, sqPair_sqUnpair]
    have hj_eq : j = sqPair (sqPair a₂ b₂) c₂ := by
      dsimp only [a₂, b₂, c₂, p₂]
      rw [sqPair_sqUnpair, sqPair_sqUnpair]
    have hkr_ij : kronecker (π i) (π j) = kronecker i j := by
      unfold kronecker
      by_cases hij : i = j
      · subst hij; simp
      · have hne : π i ≠ π j := fun h => hij (hinj i j h)
        simp [hij, hne]
    by_cases h1 : a₁ < N ∧ b₁ < N ∧ c₁ < N
    · by_cases h2 : a₂ < N ∧ b₂ < N ∧ c₂ < N
      · rw [hi_eq, hj_eq, htriple a₁ b₁ c₁ h1.1 h1.2.1 h1.2.2, htriple a₂ b₂ c₂ h2.1 h2.2.1 h2.2.2]
        have hLHS : actMat u (cpAct (cpMk v) U) (sqPair a₁ (sqPair b₁ c₁)) (sqPair a₂ (sqPair b₂ c₂)) =
            kronecker a₁ a₂ * (kronecker b₁ b₂ * kronecker c₁ c₂) +
              projEntry u a₁ a₂ * (projEntry v b₁ b₂ * (U.1 c₁ c₂ - kronecker c₁ c₂)) := by
          rw [actMat_sqPair]
          change kronecker a₁ a₂ * kronecker (sqPair b₁ c₁) (sqPair b₂ c₂) +
            projEntry u a₁ a₂ * (actMat v U (sqPair b₁ c₁) (sqPair b₂ c₂) - kronecker (sqPair b₁ c₁) (sqPair b₂ c₂)) = _
          rw [actMat_sqPair]
          have hkr2 : kronecker (sqPair b₁ c₁) (sqPair b₂ c₂) = kronecker b₁ b₂ * kronecker c₁ c₂ := by
            unfold kronecker
            by_cases hb : b₁ = b₂
            · by_cases hc : c₁ = c₂
              · rw [if_pos (by rw [hb, hc]), if_pos hb, if_pos hc, mul_one]
              · have hne : sqPair b₁ c₁ ≠ sqPair b₂ c₂ := fun h => hc (sqPair_inj h).2
                rw [if_neg hne, if_pos hb, if_neg hc, mul_zero]
            · have hne : sqPair b₁ c₁ ≠ sqPair b₂ c₂ := fun h => hb (sqPair_inj h).1
              rw [if_neg hne, if_neg hb, zero_mul]
          rw [hkr2]
          ring
        have hRHS : actMat (tensorFinVec u v) U (sqPair (sqPair a₁ b₁) c₁) (sqPair (sqPair a₂ b₂) c₂) =
            (kronecker a₁ a₂ * kronecker b₁ b₂) * kronecker c₁ c₂ +
              (projEntry u a₁ a₂ * projEntry v b₁ b₂) * (U.1 c₁ c₂ - kronecker c₁ c₂) := by
          rw [actMat_sqPair, projEntry_tensor]
          have hkr2 : kronecker (sqPair a₁ b₁) (sqPair a₂ b₂) = kronecker a₁ a₂ * kronecker b₁ b₂ := by
            unfold kronecker
            by_cases ha : a₁ = a₂
            · by_cases hb : b₁ = b₂
              · rw [if_pos (by rw [ha, hb]), if_pos ha, if_pos hb, mul_one]
              · have hne : sqPair a₁ b₁ ≠ sqPair a₂ b₂ := fun h => hb (sqPair_inj h).2
                rw [if_neg hne, if_pos ha, if_neg hb, mul_zero]
            · have hne : sqPair a₁ b₁ ≠ sqPair a₂ b₂ := fun h => ha (sqPair_inj h).1
              rw [if_neg hne, if_neg ha, zero_mul]
          rw [hkr2]
        rw [hLHS, hRHS]
        ring
      · have hRHS_0 : actMat (tensorFinVec u v) U i j = kronecker i j := by
          rw [hi_eq, hj_eq]
          unfold actMat
          dsimp only
          rw [sqUnpair_sqPair, sqUnpair_sqPair, projEntry_tensor]
          by_cases ha2 : a₂ < N
          · by_cases hb2 : b₂ < N
            · have hc2 : N ≤ c₂ := by omega
              rw [hU c₁ c₂ (Or.inr hc2), sub_self, mul_zero, add_zero]
            · rw [projEntry_support v (Or.inr (by omega)), mul_zero, zero_mul, add_zero]
          · rw [projEntry_support u (Or.inr (by omega)), zero_mul, zero_mul, add_zero]
        have hLHS_0 : actMat u (cpAct (cpMk v) U) (π i) (π j) = kronecker (π i) (π j) := by
          set q := sqUnpair (π j)
          set qa := q.1
          set qb := (sqUnpair q.2).1
          set qc := (sqUnpair q.2).2
          have hπj_eq : π j = sqPair qa (sqPair qb qc) := by
            dsimp only [qa, qb, qc, q]
            rw [sqPair_sqUnpair, sqPair_sqUnpair]
          have hnot_q : ¬ (qa < N ∧ qb < N ∧ qc < N) := by
            intro hq
            have heq : π (sqPair (sqPair qa qb) qc) = π j := by
              rw [htriple qa qb qc hq.1 hq.2.1 hq.2.2, ← hπj_eq]
            have hjeq := hinj _ _ heq
            rw [hj_eq] at hjeq
            have hp := sqPair_inj hjeq
            have hp2 := sqPair_inj hp.1
            omega
          unfold actMat
          dsimp only
          change kronecker (π i) (π j) + projEntry u (sqUnpair (π i)).1 q.1 *
            (actMat v U (sqUnpair (π i)).2 q.2 - kronecker (sqUnpair (π i)).2 q.2) = kronecker (π i) (π j)
          by_cases hqa : qa < N
          · unfold actMat
            dsimp only
            by_cases hqb : qb < N
            · have hqc : N ≤ qc := by omega
              rw [hU _ _ (Or.inr hqc), sub_self, mul_zero, add_zero, sub_self, mul_zero, add_zero]
            · rw [projEntry_support v (Or.inr (by omega)), zero_mul, add_zero, sub_self, mul_zero, add_zero]
          · rw [projEntry_support u (Or.inr (by omega)), zero_mul, add_zero]
        rw [hLHS_0, hRHS_0, hkr_ij]
    · have hRHS_0 : actMat (tensorFinVec u v) U i j = kronecker i j := by
        rw [hi_eq, hj_eq]
        unfold actMat
        dsimp only
        rw [sqUnpair_sqPair, sqUnpair_sqPair, projEntry_tensor]
        by_cases ha1 : a₁ < N
        · by_cases hb1 : b₁ < N
          · have hc1 : N ≤ c₁ := by omega
            rw [hU c₁ c₂ (Or.inl hc1), sub_self, mul_zero, add_zero]
          · rw [projEntry_support v (Or.inl (by omega)), mul_zero, zero_mul, add_zero]
        · rw [projEntry_support u (Or.inl (by omega)), zero_mul, zero_mul, add_zero]
      have hLHS_0 : actMat u (cpAct (cpMk v) U) (π i) (π j) = kronecker (π i) (π j) := by
        set q := sqUnpair (π i)
        set qa := q.1
        set qb := (sqUnpair q.2).1
        set qc := (sqUnpair q.2).2
        have hπi_eq : π i = sqPair qa (sqPair qb qc) := by
          dsimp only [qa, qb, qc, q]
          rw [sqPair_sqUnpair, sqPair_sqUnpair]
        have hnot_q : ¬ (qa < N ∧ qb < N ∧ qc < N) := by
          intro hq
          have heq : π (sqPair (sqPair qa qb) qc) = π i := by
            rw [htriple qa qb qc hq.1 hq.2.1 hq.2.2, ← hπi_eq]
          have hieq := hinj _ _ heq
          rw [hi_eq] at hieq
          have hp := sqPair_inj hieq
          have hp2 := sqPair_inj hp.1
          omega
        unfold actMat
        dsimp only
        change kronecker (π i) (π j) + projEntry u q.1 (sqUnpair (π j)).1 *
          (actMat v U q.2 (sqUnpair (π j)).2 - kronecker q.2 (sqUnpair (π j)).2) = kronecker (π i) (π j)
        by_cases hqa : qa < N
        · unfold actMat
          dsimp only
          by_cases hqb : qb < N
          · have hqc : N ≤ qc := by omega
            rw [hU _ _ (Or.inl hqc), sub_self, mul_zero, add_zero, sub_self, mul_zero, add_zero]
          · rw [projEntry_support v (Or.inl (by omega)), zero_mul, add_zero, sub_self, mul_zero, add_zero]
        · rw [projEntry_support u (Or.inl (by omega)), zero_mul, add_zero]
      rw [hLHS_0, hRHS_0, hkr_ij]

theorem main_proof : type_of% @OMA.S_mo_205922.main :=
  ⟨cpAct,
    cpAct_apply_on_line,
    cpAct_apply_on_orth,
    cpAct_unique,
    cpAct_uId,
    cpAct_isMatProd,
    cpAct_uAdj,
    cpAct_unitality,
    cpAct_hspace_compat⟩

end OMA.P_mo_205922

theorem OMA.solution : type_of% @OMA.S_mo_205922.main := OMA.P_mo_205922.main_proof
