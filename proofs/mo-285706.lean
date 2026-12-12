import OMAStatements.S_mo_285706
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Proof for `mo-285706`: Concavification of Orlicz function

Source: https://mathoverflow.net/questions/285706

We prove `OMA.S_mo_285706.main`, giving a complete, self-contained proof of the equivalence
between:
1. `p`-convexity and `2`-concavity of the unit vector basis of the Orlicz sequence space `ℓ_M`, and
2. Equivalence near `0` of `u ↦ M(u^{1/p})` to a convex function `φ` on `[0, ∞)` and of
   `u ↦ M(u^{1/2})` to a concave function `ψ` on `[0, ∞)` (both nonnegative and vanishing at `0`).

## Proof Outline
1. **Orlicz & Luxemburg norm basics**: Continuity, monotonicity, sub-homogeneity `M(c t) ≤ c M(t)`
   for `c ∈ [0, 1]`, positive homogeneity, and the exact characterization `∑_k M(|x_k| / ‖x‖_M) = 1`
   whenever `x ≠ 0`.
2. **Forward direction (`⇒`)**:
   - Testing `2`-concavity on `m` disjoint constant blocks yields the `Δ₂`-condition near `0`
     (`M(2 t) ≤ K₀ M(t)`) and the quasi-antitone slope inequality
     `M(v^{1/2}) / v ≤ K₂ M(u^{1/2}) / u` for `0 < u ≤ v ≤ v₀`.
   - Testing `p`-convexity on `m` disjoint constant blocks together with `Δ₂` yields the
     quasi-monotone slope inequality `M(u^{1/p}) / u ≤ K₁ M(v^{1/p}) / v` for `0 < u ≤ v ≤ u₀`.
   - Purely algebraic convexification `φ(u) = sSup ({0} ∪ {(g(s)/s)(u - s) : s ∈ (0, u₀]})` and
     concavification `ψ(u) = sInf {h(s) + (h(s)/s) u : s ∈ (0, v₀]}` produce global convex/concave
     functions on `[0, ∞)` equivalent near `0` to `M(u^{1/p})` and `M(u^{1/2})`.
3. **Converse direction (`⇐`)**:
   - `p`-convexity follows from Jensen's inequality (`ConvexOn.map_sum_le`) applied to `φ` after
     uniformly rescaling into `[0, u₀]`.
   - `2`-concavity follows by combining concavity of `ψ` (decreasing slope `ψ(u)/u`) with
     convexity of `M` (`M(c t) ≤ c M(t)`) to obtain `ψ(u) ≤ ε ψ(v) + C (ψ(v)/v) u` for all
     `u, v ∈ (0, v₀]`, then summing over coordinates and vectors.
-/

open Filter Set Topology

namespace OMA.P_mo_285706

open OMA.S_mo_285706

/-! ### Section 1: Basic properties of Orlicz functions -/

lemma orlicz_continuous {M : ℝ → ℝ} (hM : IsOrliczFunction M) : Continuous M :=
  hM.convex.locallyLipschitz.continuous

lemma orlicz_mul_le {M : ℝ → ℝ} (hM : IsOrliczFunction M) {c t : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : M (c * t) ≤ c * M t := by
  have h1 : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hconv := hM.convex.2 (mem_univ t) (mem_univ 0) hc0 h1 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hM.zero] at hconv
  exact hconv

lemma orlicz_monotoneOn {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    MonotoneOn M (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (mem_Ici.mp hb) with rfl | hb_pos
  · have ha0 : a = 0 := le_antisymm hab (mem_Ici.mp ha)
    rw [ha0]
  · have hc0 : 0 ≤ a / b := div_nonneg (mem_Ici.mp ha) hb_pos.le
    have hc1 : a / b ≤ 1 := (div_le_one hb_pos).mpr hab
    have hmul := orlicz_mul_le hM hc0 hc1 (t := b)
    rw [div_mul_cancel₀ _ hb_pos.ne'] at hmul
    have hle : (a / b) * M b ≤ 1 * M b := mul_le_mul_of_nonneg_right hc1 (hM.nonneg b)
    linarith

lemma orlicz_strictMonoOn {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    StrictMonoOn M (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hc0 : 0 ≤ a / b := div_nonneg ha hb_pos.le
  have hc_lt : a / b < 1 := (div_lt_one hb_pos).mpr hab
  have hmul := orlicz_mul_le hM hc0 hc_lt.le (t := b)
  rw [div_mul_cancel₀ _ hb_pos.ne'] at hmul
  have hpos : 0 < M b := hM.pos b hb_pos
  have hlt : (a / b) * M b < 1 * M b := mul_lt_mul_of_pos_right hc_lt hpos
  linarith

lemma orlicz_exists_gt_one {M : ℝ → ℝ} (hM : IsOrliczFunction M) :
    ∃ R : ℝ, 0 < R ∧ 1 < M R := by
  have h := (tendsto_atTop.mp hM.tendsto_atTop) 2
  rcases h.exists_forall_of_atTop with ⟨B, hB⟩
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  have h2 : (2 : ℝ) ≤ M (max B 1) := hB (max B 1) (le_max_left _ _)
  linarith

lemma orlicz_exists_small {M : ℝ → ℝ} (hM : IsOrliczFunction M) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ M t ≤ ε := by
  have hcont : Tendsto M (𝓝 0) (𝓝 (M 0)) := (orlicz_continuous hM).continuousAt.tendsto
  rw [hM.zero] at hcont
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), M x < ε := hcont.eventually (Iio_mem_nhds hε)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ / 2, half_pos hδ, (hδ_lt ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-! ### Section 2: Basic properties of the Luxemburg norm -/

lemma luxemburgSet_nonempty {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) :
    { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1 }.Nonempty := by
  have hcont : Tendsto (fun ρ : ℝ => ∑ k : Fin n, M (|x k| / ρ)) atTop
      (𝓝 (∑ k : Fin n, M 0)) := by
    refine tendsto_finset_sum _ fun k _ => ?_
    have hdiv : Tendsto (fun ρ : ℝ => |x k| / ρ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact (orlicz_continuous hM).continuousAt.tendsto.comp hdiv
  simp only [hM.zero, Finset.sum_const_zero] at hcont
  have hev : ∀ᶠ ρ in atTop, ∑ k : Fin n, M (|x k| / ρ) < 1 :=
    hcont.eventually (Iio_mem_nhds zero_lt_one)
  rcases hev.exists_forall_of_atTop with ⟨B, hB⟩
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  exact (hB (max B 1) (le_max_left _ _)).le

lemma luxemburgSet_bddBelow (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    BddBelow { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|x k| / ρ) ≤ 1 } :=
  ⟨0, fun _ h => h.1.le⟩

lemma luxemburgNorm_nonneg (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ luxemburgNorm M x :=
  Real.sInf_nonneg fun _ h => h.1.le

lemma luxemburgNorm_le_of_sum_le_one (M : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hsum : ∑ k : Fin n, M (|x k| / ρ) ≤ 1) :
    luxemburgNorm M x ≤ ρ :=
  csInf_le (luxemburgSet_bddBelow M x) ⟨hρ, hsum⟩

lemma luxemburgNorm_zero {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} :
    luxemburgNorm M (0 : Fin n → ℝ) = 0 := by
  apply le_antisymm _ (luxemburgNorm_nonneg M _)
  by_contra hpos
  push_neg at hpos
  have hmem : luxemburgNorm M (0 : Fin n → ℝ) / 2 ∈
      { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|(0 : Fin n → ℝ) k| / ρ) ≤ 1 } := by
    refine ⟨half_pos hpos, ?_⟩
    simp [hM.zero]
  have hle : luxemburgNorm M (0 : Fin n → ℝ) ≤ luxemburgNorm M (0 : Fin n → ℝ) / 2 := csInf_le (luxemburgSet_bddBelow M (0 : Fin n → ℝ)) hmem
  linarith

lemma luxemburgNorm_pos_of_ne_zero {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ}
    {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < luxemburgNorm M x := by
  have ⟨k, hk⟩ : ∃ k : Fin n, x k ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases orlicz_exists_gt_one hM with ⟨R, hR_pos, hMR⟩
  have hlb : |x k| / R ≤ luxemburgNorm M x := by
    refine le_csInf (luxemburgSet_nonempty hM x) fun ρ hρ => ?_
    have hk_le : M (|x k| / ρ) ≤ 1 := by
      have hterm := Finset.single_le_sum (f := fun i => M (|x i| / ρ))
        (fun i _ => hM.nonneg _) (Finset.mem_univ k)
      linarith [hρ.2]
    have hlt : |x k| / ρ < R := by
      by_contra hge
      push_neg at hge
      have := orlicz_monotoneOn hM hR_pos.le (div_nonneg (abs_nonneg _) hρ.1.le) hge
      linarith
    have h1 : |x k| < R * ρ := (div_lt_iff₀ hρ.1).mp hlt
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  exact lt_of_lt_of_le (div_pos (abs_pos.mpr hk) hR_pos) hlb

lemma luxemburgNorm_eq_zero_iff {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (x : Fin n → ℝ) :
    luxemburgNorm M x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    linarith [luxemburgNorm_pos_of_ne_zero hM hx]
  · rintro rfl
    exact luxemburgNorm_zero hM

lemma luxemburgNorm_sum_le_one {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ}
    {x : Fin n → ℝ} (hx : 0 < luxemburgNorm M x) :
    ∑ k : Fin n, M (|x k| / luxemburgNorm M x) ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  let g : ℝ → ℝ := fun ρ => ∑ k : Fin n, M (|x k| / ρ)
  have htend : Tendsto g (𝓝 (luxemburgNorm M x)) (𝓝 (g (luxemburgNorm M x))) := by
    refine tendsto_finset_sum _ fun k _ => ?_
    exact ((orlicz_continuous hM).continuousAt.comp
      (continuousAt_const.div continuousAt_id hx.ne')).tendsto
  have hev : ∀ᶠ ρ in 𝓝 (luxemburgNorm M x), 1 < g ρ :=
    htend.eventually (Ioi_mem_nhds hgt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  have ⟨ρ, hρ_mem, hρ_lt⟩ := exists_lt_of_csInf_lt (luxemburgSet_nonempty hM x)
    (b := luxemburgNorm M x + δ) (lt_add_of_pos_right (luxemburgNorm M x) hδ_pos)
  have hρ_ge : luxemburgNorm M x ≤ ρ := csInf_le (luxemburgSet_bddBelow M x) hρ_mem
  have hdist : dist ρ (luxemburgNorm M x) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hρ_ge)]
    linarith
  have hg_gt : 1 < ∑ k : Fin n, M (|x k| / ρ) := hδ hdist
  linarith [hρ_mem.2]

lemma luxemburgNorm_sum_eq_one {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ}
    {x : Fin n → ℝ} (hx : 0 < luxemburgNorm M x) :
    ∑ k : Fin n, M (|x k| / luxemburgNorm M x) = 1 := by
  apply le_antisymm (luxemburgNorm_sum_le_one hM hx)
  by_contra hlt
  push_neg at hlt
  let g : ℝ → ℝ := fun ρ => ∑ k : Fin n, M (|x k| / ρ)
  have htend : Tendsto g (𝓝 (luxemburgNorm M x)) (𝓝 (g (luxemburgNorm M x))) := by
    refine tendsto_finset_sum _ fun k _ => ?_
    exact ((orlicz_continuous hM).continuousAt.comp
      (continuousAt_const.div continuousAt_id hx.ne')).tendsto
  have hev : ∀ᶠ ρ in 𝓝 (luxemburgNorm M x), g ρ < 1 :=
    htend.eventually (Iio_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  let ρ' : ℝ := luxemburgNorm M x - min (δ / 2) (luxemburgNorm M x / 2)
  have hρ'_pos : 0 < ρ' := by
    have : min (δ / 2) (luxemburgNorm M x / 2) ≤ luxemburgNorm M x / 2 := min_le_right _ _
    linarith
  have hρ'_lt : ρ' < luxemburgNorm M x := by
    have : 0 < min (δ / 2) (luxemburgNorm M x / 2) := lt_min (half_pos hδ_pos) (half_pos hx)
    linarith
  have hdist : dist ρ' (luxemburgNorm M x) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ'_lt)]
    have : min (δ / 2) (luxemburgNorm M x / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hg_lt : g ρ' < 1 := hδ hdist
  have hle := luxemburgNorm_le_of_sum_le_one M x hρ'_pos hg_lt.le
  linarith

lemma one_lt_sum_of_lt_luxemburgNorm {M : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hlt : ρ < luxemburgNorm M x) :
    1 < ∑ k : Fin n, M (|x k| / ρ) := by
  by_contra hle
  push_neg at hle
  linarith [luxemburgNorm_le_of_sum_le_one M x hρ hle]

lemma luxemburgNorm_smul {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    luxemburgNorm M (fun k => c * x k) = |c| * luxemburgNorm M x := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, abs_zero]
    exact luxemburgNorm_zero hM
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hset : { ρ : ℝ | 0 < ρ ∧ ∑ k : Fin n, M (|c * x k| / ρ) ≤ 1 } =
        (|c| * ·) '' { r : ℝ | 0 < r ∧ ∑ k : Fin n, M (|x k| / r) ≤ 1 } := by
      ext ρ
      simp only [mem_setOf_eq, mem_image]
      constructor
      · intro ⟨hρ, hsum⟩
        refine ⟨ρ / |c|, ⟨div_pos hρ hc_pos, ?_⟩, mul_div_cancel₀ _ hc_pos.ne'⟩
        convert hsum using 2 with k
        rw [abs_mul, div_div_eq_mul_div, mul_comm]
      · rintro ⟨r, ⟨hr, hsum⟩, rfl⟩
        refine ⟨mul_pos hc_pos hr, ?_⟩
        convert hsum using 2 with k
        rw [abs_mul, mul_div_mul_left _ _ hc_pos.ne']
    apply le_antisymm
    · refine (div_le_iff₀' hc_pos).mp ?_
      refine le_csInf (luxemburgSet_nonempty hM x) fun r hr => ?_
      refine (div_le_iff₀' hc_pos).mpr ?_
      refine csInf_le (luxemburgSet_bddBelow M _) ?_
      rw [hset]
      exact ⟨r, hr, rfl⟩
    · refine le_csInf (luxemburgSet_nonempty hM _) fun ρ hρ => ?_
      rw [hset] at hρ
      rcases hρ with ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le (luxemburgSet_bddBelow M x) hr) hc_pos.le

lemma luxemburgNorm_mono {M : ℝ → ℝ} (hM : IsOrliczFunction M) {n : ℕ} {x y : Fin n → ℝ}
    (hxy : ∀ k, |x k| ≤ |y k|) : luxemburgNorm M x ≤ luxemburgNorm M y := by
  refine le_csInf (luxemburgSet_nonempty hM y) fun ρ hρ => ?_
  refine luxemburgNorm_le_of_sum_le_one M x hρ.1 ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans hρ.2
  exact orlicz_monotoneOn hM (div_nonneg (abs_nonneg _) hρ.1.le)
    (div_nonneg (abs_nonneg _) hρ.1.le) (div_le_div_of_nonneg_right (hxy k) hρ.1.le)

/-! ### Section 3: Forward direction (`p`-convexity and `2`-concavity ⇒ convex/concave equiv) -/

/-- Testing `2`-concavity on `m` disjoint blocks of length `N` with constant value `t`. -/
lemma two_concave_block_bound {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {C : ℝ} (hC : 0 < C)
    (hconc : ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ),
      (∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        C * luxemburgNorm M (fun k => (∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)))
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (hMt : M t ≤ 1) :
    M t ≤ 2 * (m : ℝ) * M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) := by
  -- Choose `N = ⌈1 / M t⌉₊`, so `1 ≤ N * M t ≤ 2`.
  let N : ℕ := Nat.ceil (1 / M t)
  have hMt_pos : 0 < M t := hM.pos t ht
  have hN_ge : 1 / M t ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) ≤ 1 / M t := (one_le_div hMt_pos).mpr hMt
    have h2 : (1 : ℝ) ≤ (N : ℝ) := h1.trans hN_ge
    exact Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one h2)
  have hN_le : (N : ℝ) ≤ 2 / M t := by
    have h1 : (N : ℝ) < 1 / M t + 1 := Nat.ceil_lt_add_one (div_nonneg zero_le_one hMt_pos.le)
    have h2 : (1 : ℝ) ≤ 1 / M t := (one_le_div hMt_pos).mpr hMt
    have h3 : (2 : ℝ) / M t = 1 / M t + 1 / M t := by ring
    linarith
  -- Construct `m` disjoint blocks of size `N` in `Fin (m * N)` with entries `t`.
  let x : Fin m → Fin (m * N) → ℝ := fun j k =>
    if k.val / N = j.val then t else 0
  have hnorm_ge_one : ∀ j : Fin m, 1 ≤ luxemburgNorm M (x j) := by
    intro j
    by_contra hlt
    push_neg at hlt
    have hsum_gt : False := by
      have hcard : (Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val)).card = N := by
        have hbij : Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val) =
            Finset.univ.image (fun r : Fin N =>
              (⟨j.val * N + r.val, by
                calc j.val * N + r.val < j.val * N + N := Nat.add_lt_add_left r.isLt _
                  _ = (j.val + 1) * N := by ring
                  _ ≤ m * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt j.isLt)⟩ : Fin (m * N))) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk
            refine ⟨⟨k.val % N, Nat.mod_lt _ hN_pos⟩, ?_⟩
            apply Fin.ext
            dsimp
            rw [← hk, mul_comm, Nat.div_add_mod]
          · rintro ⟨r, rfl⟩
            dsimp
            rw [Nat.mul_comm j.val N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt r.isLt, add_zero]
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro r₁ r₂ h
          apply Fin.ext
          have := congr_arg Fin.val h
          dsimp at this
          omega
      have hsum_eq : ∑ k : Fin (m * N), M (|x j k| / 1) = (N : ℝ) * M t := by
        have : ∑ k : Fin (m * N), M (|x j k| / 1) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val), M t := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [x]
          split_ifs
          · rw [abs_of_pos ht, div_one]
          · rw [abs_zero, zero_div, hM.zero]
        rw [this, Finset.sum_const, hcard, nsmul_eq_mul]
      have h1 : 1 ≤ (N : ℝ) * M t := (div_le_iff₀ hMt_pos).mp hN_ge
      let ρ : ℝ := (luxemburgNorm M (x j) + 1) / 2
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [luxemburgNorm_nonneg M (x j)]
      have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
      have hρ_gt : luxemburgNorm M (x j) < ρ := by dsimp only [ρ]; linarith
      have ⟨ρ₀, hρ₀_mem, hρ₀_lt⟩ :=
        exists_lt_of_csInf_lt (luxemburgSet_nonempty hM (x j)) (b := ρ) hρ_gt
      have hρ₀_lt_one : ρ₀ < 1 := by linarith
      have hsum_ρ₀ : ∑ k : Fin (m * N), M (|x j k| / ρ₀) = (N : ℝ) * M (t / ρ₀) := by
        have : ∑ k : Fin (m * N), M (|x j k| / ρ₀) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val), M (t / ρ₀) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [x]
          split_ifs
          · rw [abs_of_pos ht]
          · rw [abs_zero, zero_div, hM.zero]
        rw [this, Finset.sum_const, hcard, nsmul_eq_mul]
      have ht_lt : t < t / ρ₀ := (lt_div_iff₀ hρ₀_mem.1).mpr (by nlinarith)
      have hM_lt : M t < M (t / ρ₀) :=
        orlicz_strictMonoOn hM ht.le (div_nonneg ht.le hρ₀_mem.1.le) ht_lt
      have hN_cast_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hgt_one : 1 < (N : ℝ) * M (t / ρ₀) := by nlinarith
      linarith [hρ₀_mem.2, hsum_ρ₀]
    exact hsum_gt
  -- Evaluate the square-sum vector `g k = (∑_j |x j k|^2)^{1/2} = t` for every `k`.
  have hg_eq : (fun k : Fin (m * N) => (∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) =
      fun _ => t := by
    ext k
    have hk_div : k.val / N < m := Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm m N])
    let j₀ : Fin m := ⟨k.val / N, hk_div⟩
    have hsum : ∑ j : Fin m, |x j k| ^ (2 : ℝ) = t ^ (2 : ℝ) := by
      rw [Finset.sum_eq_single j₀]
      · simp [x, j₀, abs_of_pos ht]
      · intro j _ hne
        have hne' : k.val / N ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [x, hne']
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum, ← Real.rpow_mul ht.le]
    norm_num
  have hconc_app := hconc m (m * N) x
  rw [hg_eq] at hconc_app
  have hlhs_ge : (m : ℝ) ^ (1 / 2 : ℝ) ≤
      (∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    have hsum_ge : (m : ℝ) ≤ ∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ) := by
      calc (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := hnorm_ge_one j
          exact Real.one_le_rpow h1 (by norm_num)
    exact Real.rpow_le_rpow (Nat.cast_nonneg m) hsum_ge (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnorm_g_ge : (m : ℝ) ^ (1 / 2 : ℝ) / C ≤ luxemburgNorm M (fun _ : Fin (m * N) => t) := by
    exact (div_le_iff₀ hC).mpr (by linarith)
  let ρ : ℝ := (m : ℝ) ^ (1 / 2 : ℝ) / (2 * C)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < luxemburgNorm M (fun _ : Fin (m * N) => t) := by
    have : 0 < (m : ℝ) ^ (1 / 2 : ℝ) / C := by positivity
    have : ρ = ((m : ℝ) ^ (1 / 2 : ℝ) / C) / 2 := by unfold ρ; ring
    linarith
  have hgt := one_lt_sum_of_lt_luxemburgNorm hρ_pos hρ_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, abs_of_pos ht] at hgt
  have hdiv_eq : t / ρ = 2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ) := by
    unfold ρ
    field_simp
  rw [hdiv_eq] at hgt
  have hmul_le : (m : ℝ) * (N : ℝ) * M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) ≤
      (m : ℝ) * (2 / M t) * M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) := by
    have hnn : 0 ≤ (m : ℝ) * M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_nonneg hm_pos.le (hM.nonneg _)
    nlinarith
  have h1 : 1 < (m : ℝ) * (2 / M t) * M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) := by linarith
  have h2 : M t < 2 * (m : ℝ) * M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) := by
    have := mul_lt_mul_of_pos_right h1 hMt_pos
    field_simp [hMt_pos.ne'] at this
    linarith
  exact h2.le

/-- `Δ₂`-condition near `0` deduced from `2`-concavity: `∃ K₀ ≥ 1, t₀ > 0` such that
`M (2 * t) ≤ K₀ * M t` for all `t ∈ [0, t₀]`. -/
lemma delta2_of_two_concave {M : ℝ → ℝ} (hM : IsOrliczFunction M) (h2 : IsQConcave M 2) :
    ∃ (K₀ t₀ : ℝ), 1 ≤ K₀ ∧ 0 < t₀ ∧ ∀ t ∈ Icc (0 : ℝ) t₀, M (2 * t) ≤ K₀ * M t := by
  rcases h2 with ⟨C, hC, hconc⟩
  rcases orlicz_exists_small hM zero_lt_one with ⟨t₁, ht₁_pos, hMt₁⟩
  let m : ℕ := max 1 (Nat.ceil ((4 * C) ^ 2))
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_ge : (4 * C) ^ 2 ≤ (m : ℝ) := by
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hsqrt_ge : 4 * C ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((4 * C) ^ 2) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hm_ge (by norm_num)
    have h2 : ((4 * C) ^ 2) ^ (1 / 2 : ℝ) = 4 * C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  refine ⟨2 * (m : ℝ), t₁ / 2, ?_, half_pos ht₁_pos, ?_⟩
  · have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
    linarith
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hM.zero]
    · have h2t_pos : 0 < 2 * t := by linarith
      have h2t_le : 2 * t ≤ t₁ := by linarith [ht.2]
      have hM2t : M (2 * t) ≤ 1 :=
        (orlicz_monotoneOn hM h2t_pos.le ht₁_pos.le h2t_le).trans hMt₁
      have hbd := two_concave_block_bound hM hC hconc hm_pos h2t_pos hM2t
      have harg_le : 2 * C * (2 * t) / (m : ℝ) ^ (1 / 2 : ℝ) ≤ t := by
        have hm_rpow_pos : 0 < (m : ℝ) ^ (1 / 2 : ℝ) := by positivity
        rw [div_le_iff₀ hm_rpow_pos]
        nlinarith
      have hM_mono : M (2 * C * (2 * t) / (m : ℝ) ^ (1 / 2 : ℝ)) ≤ M t :=
        orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr ht_pos.le) harg_le
      have hm_nn : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
      exact hbd.trans (mul_le_mul_of_nonneg_left hM_mono hm_nn)

/-- Iterated `Δ₂`-scaling: for any `S ≥ 1`, there exists `K_S ≥ 1` such that
`M (S * t) ≤ K_S * M t` for all `t ∈ [0, t₀ / S]`. -/
lemma delta2_scale {M : ℝ → ℝ} (hM : IsOrliczFunction M) {K₀ t₀ : ℝ}
    (hK₀ : 1 ≤ K₀) (ht₀ : 0 < t₀) (hΔ : ∀ t ∈ Icc (0 : ℝ) t₀, M (2 * t) ≤ K₀ * M t)
    {S : ℝ} (hS : 1 ≤ S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) (t₀ / S), M (S * t) ≤ K * M t := by
  have hpow : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → (2 : ℝ) ^ k * t ≤ 2 * t₀ →
      M ((2 : ℝ) ^ k * t) ≤ K₀ ^ k * M t := by
    intro k
    induction k with
    | zero =>
      intro t _ _; simp
    | succ k ih =>
      intro t ht hle
      have h2t_le : (2 : ℝ) ^ k * t ≤ t₀ := by
        have : (2 : ℝ) ^ (k + 1) * t = 2 * ((2 : ℝ) ^ k * t) := by ring
        linarith
      have h1 : M (2 * ((2 : ℝ) ^ k * t)) ≤ K₀ * M ((2 : ℝ) ^ k * t) :=
        hΔ _ ⟨by positivity, h2t_le⟩
      have h2 : M ((2 : ℝ) ^ k * t) ≤ K₀ ^ k * M t := ih t ht (by linarith)
      calc M ((2 : ℝ) ^ (k + 1) * t) = M (2 * ((2 : ℝ) ^ k * t)) := by ring_nf
        _ ≤ K₀ * M ((2 : ℝ) ^ k * t) := h1
        _ ≤ K₀ * (K₀ ^ k * M t) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = K₀ ^ (k + 1) * M t := by ring
  -- Pick `k` with `S ≤ 2 ^ k`.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, S ≤ (2 : ℝ) ^ k := by
    refine ⟨Nat.ceil S, ?_⟩
    have h1 : S ≤ (Nat.ceil S : ℝ) := Nat.le_ceil S
    have h2 : (Nat.ceil S : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil S) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil S)).le
    exact h1.trans h2
  -- Actually we need `(2 : ℝ) ^ k * t ≤ 2 * t₀`, so restrict to `t ≤ t₀ / 2^k` or pick minimal `k`.
  -- Even simpler: pick `k` minimal with `S ≤ 2 ^ k`, then `2 ^ k ≤ 2 * S`!
  have hex : ∃ k : ℕ, S ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * S := by
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
    let P : ℕ → Prop := fun n => S ≤ (2 : ℝ) ^ n
    have hP : ∃ n, P n := ⟨k, hk⟩
    classical
    set k₀ := Nat.find hP with hk₀_def
    have hk₀ : S ≤ (2 : ℝ) ^ k₀ := Nat.find_spec hP
    refine ⟨k₀, hk₀, ?_⟩
    cases hk₀_eq : k₀ with
    | zero =>
      rw [hk₀_eq] at hk₀
      simp only [pow_zero] at hk₀ ⊢
      linarith
    | succ m =>
      have hlt : ¬ S ≤ (2 : ℝ) ^ m := Nat.find_min hP (by omega : m < Nat.find hP)
      push_neg at hlt
      rw [pow_succ']
      linarith
  rcases hex with ⟨k₀, hS_le, h2k_le⟩
  refine ⟨K₀ ^ k₀, one_le_pow₀ hK₀, ?_⟩
  intro t ht
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have h2kt_le : (2 : ℝ) ^ k₀ * t ≤ 2 * t₀ := by
    have ht_mul : S * t ≤ t₀ := by rw [mul_comm]; exact (le_div_iff₀ hS_pos).mp ht.2
    nlinarith [ht.1]
  have hmono : M (S * t) ≤ M ((2 : ℝ) ^ k₀ * t) :=
    orlicz_monotoneOn hM (Set.mem_Ici.mpr (mul_nonneg hS_pos.le ht.1)) (Set.mem_Ici.mpr (mul_nonneg (by positivity) ht.1)) (mul_le_mul_of_nonneg_right hS_le ht.1)
  exact hmono.trans (hpow k₀ t ht.1 h2kt_le)

/-- Testing `p`-convexity on `m` disjoint constant blocks yields `M(t / (C * m^{1/p})) ≤ 2 M(t) / m`. -/
lemma p_convex_block_bound {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p)
    {C : ℝ} (hC : 0 < C)
    (hconv : ∀ (m n : ℕ) (x : Fin m → Fin n → ℝ),
      luxemburgNorm M (fun k => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)) ≤
        C * (∑ j : Fin m, (luxemburgNorm M (x j)) ^ p) ^ (1 / p))
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (hMt : M t ≤ 1 / 2) :
    (m : ℝ) * M (t / (C * (m : ℝ) ^ (1 / p))) ≤ 2 * M t := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hMt_pos : 0 < M t := hM.pos t ht
  let N : ℕ := Nat.floor (1 / M t)
  have hN_le : (N : ℝ) ≤ 1 / M t := Nat.floor_le (div_nonneg zero_le_one hMt_pos.le)
  have hN_gt : 1 / M t - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  have hinv_ge : (2 : ℝ) ≤ 1 / M t := by
    rw [le_div_iff₀ hMt_pos]; linarith
  have hN_ge : 1 / (2 * M t) ≤ (N : ℝ) := by
    have : 1 / (2 * M t) = (1 / M t) / 2 := by ring
    linarith
  have hN_pos : 0 < N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact (@Nat.cast_pos ℝ _ _ _).mp (by linarith : (0 : ℝ) < (N : ℝ))
  let x : Fin m → Fin (m * N) → ℝ := fun j k =>
    if k.val / N = j.val then t else 0
  have hnorm_le_one : ∀ j : Fin m, luxemburgNorm M (x j) ≤ 1 := by
    intro j
    refine luxemburgNorm_le_of_sum_le_one M (x j) zero_lt_one ?_
    have hcard : (Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val)).card = N := by
      have hbij : Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val) =
          Finset.univ.image (fun r : Fin N =>
            (⟨j.val * N + r.val, by
              calc j.val * N + r.val < j.val * N + N := Nat.add_lt_add_left r.isLt _
                _ = (j.val + 1) * N := by ring
                _ ≤ m * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt j.isLt)⟩ : Fin (m * N))) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hk
          refine ⟨⟨k.val % N, Nat.mod_lt _ hN_pos⟩, ?_⟩
          apply Fin.ext; dsimp; rw [← hk, mul_comm, Nat.div_add_mod]
        · rintro ⟨r, rfl⟩
          dsimp; rw [Nat.mul_comm j.val N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ h; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
    have hsum_eq : ∑ k : Fin (m * N), M (|x j k| / 1) = (N : ℝ) * M t := by
      have : ∑ k : Fin (m * N), M (|x j k| / 1) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (m * N) => k.val / N = j.val), M t := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [x]
        split_ifs
        · rw [abs_of_pos ht, div_one]
        · rw [abs_zero, zero_div, hM.zero]
      rw [this, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hsum_eq]
    exact (le_div_iff₀ hMt_pos).mp hN_le
  have hg_eq : (fun k : Fin (m * N) => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)) = fun _ => t := by
    ext k
    have hk_div : k.val / N < m := Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm m N])
    let j₀ : Fin m := ⟨k.val / N, hk_div⟩
    have hsum : ∑ j : Fin m, |x j k| ^ p = t ^ p := by
      rw [Finset.sum_eq_single j₀]
      · simp [x, j₀, abs_of_pos ht]
      · intro j _ hne
        have hne' : k.val / N ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [x, hne', Real.zero_rpow hp_pos.ne']
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hsum, ← Real.rpow_mul ht.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hconv_app := hconv m (m * N) x
  rw [hg_eq] at hconv_app
  have hrhs_le : (∑ j : Fin m, (luxemburgNorm M (x j)) ^ p) ^ (1 / p) ≤ (m : ℝ) ^ (1 / p) := by
    have hsum_le : ∑ j : Fin m, (luxemburgNorm M (x j)) ^ p ≤ (m : ℝ) := by
      calc ∑ j : Fin m, (luxemburgNorm M (x j)) ^ p
          ≤ ∑ _j : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Real.rpow_le_one (luxemburgNorm_nonneg M _) (hnorm_le_one j) hp_pos.le
        _ = (m : ℝ) := by simp
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg M _) _)
      hsum_le (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let ρ : ℝ := C * (m : ℝ) ^ (1 / p)
  have hρ_pos : 0 < ρ := by positivity
  have hnorm_g_le : luxemburgNorm M (fun _ : Fin (m * N) => t) ≤ ρ :=
    hconv_app.trans (mul_le_mul_of_nonneg_left hrhs_le hC.le)
  have hnorm_g_pos : 0 < luxemburgNorm M (fun _ : Fin (m * N) => t) := by
    refine luxemburgNorm_pos_of_ne_zero hM ?_
    intro h0
    have hmn_pos : 0 < m * N := Nat.mul_pos hm hN_pos
    have := congr_fun h0 ⟨0, hmn_pos⟩
    simp only [Pi.zero_apply] at this
    linarith
  have hsum_le : ∑ k : Fin (m * N), M (|t| / ρ) ≤ 1 := by
    calc ∑ k : Fin (m * N), M (|t| / ρ)
        ≤ ∑ k : Fin (m * N), M (|t| / luxemburgNorm M (fun _ : Fin (m * N) => t)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
            (div_le_div_of_nonneg_left (abs_nonneg t) hnorm_g_pos hnorm_g_le)
      _ ≤ 1 := luxemburgNorm_sum_le_one hM hnorm_g_pos
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, abs_of_pos ht] at hsum_le
  have h1 : (m : ℝ) * (1 / (2 * M t)) * M (t / ρ) ≤ 1 := by
    have hnn : 0 ≤ (m : ℝ) * M (t / ρ) := mul_nonneg hm_pos.le (hM.nonneg _)
    nlinarith
  have h2 := (mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * M t by linarith))
  field_simp [hMt_pos.ne'] at h2
  simpa [ρ] using h2

/-- Quasi-monotone slope for `g(u) = M(u^{1/p})` from `p`-convexity and `Δ₂`. -/
lemma quasi_mono_of_p_convex {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p)
    (hp_conv : IsPConvex M p) (h2_conc : IsQConcave M 2) :
    ∃ (K₁ u₀ : ℝ), 1 ≤ K₁ ∧ 0 < u₀ ∧
      ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
        M (u ^ (1 / p)) / u ≤ K₁ * (M (v ^ (1 / p)) / v) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases hp_conv with ⟨C, hC, hconv⟩
  rcases delta2_of_two_concave hM h2_conc with ⟨K₀, t₀, hK₀, ht₀, hΔ⟩
  let S : ℝ := max 1 C
  have hS : 1 ≤ S := le_max_left _ _
  have hC_le_S : C ≤ S := le_max_right _ _
  rcases delta2_scale hM hK₀ ht₀ hΔ hS with ⟨K_S, hKS, hscale⟩
  rcases orlicz_exists_small hM (show (0 : ℝ) < 1 / 2 by norm_num) with ⟨t₁, ht₁_pos, hMt₁⟩
  let t₂ : ℝ := min t₀ t₁
  have ht₂_pos : 0 < t₂ := lt_min ht₀ ht₁_pos
  let u₀ : ℝ := t₂ ^ p
  have hu₀_pos : 0 < u₀ := Real.rpow_pos_of_pos ht₂_pos p
  refine ⟨4 * K_S, u₀, by linarith, hu₀_pos, ?_⟩
  intro u v hu huv hv
  have hv_pos : 0 < v := lt_of_lt_of_le hu huv
  let s : ℝ := u ^ (1 / p)
  let t : ℝ := v ^ (1 / p)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hu _
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hv_pos _
  have ht_le_t₂ : t ≤ t₂ := by
    have h1 : v ^ (1 / p) ≤ u₀ ^ (1 / p) := Real.rpow_le_rpow hv_pos.le hv (by positivity)
    have h2 : u₀ ^ (1 / p) = t₂ := by
      simp only [u₀, ← Real.rpow_mul ht₂_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    linarith
  have hMt : M t ≤ 1 / 2 :=
    (orlicz_monotoneOn hM ht_pos.le ht₁_pos.le (ht_le_t₂.trans (min_le_right _ _))).trans hMt₁
  let m : ℕ := Nat.floor (v / u)
  have hvu_ge : 1 ≤ v / u := (one_le_div hu).mpr huv
  have hm_pos : 0 < m := by
    have : 1 ≤ m := Nat.le_floor (by simpa using hvu_ge : ((1 : ℕ) : ℝ) ≤ v / u)
    exact lt_of_lt_of_le zero_lt_one this
  have hm_le : (m : ℝ) ≤ v / u := Nat.floor_le (by positivity)
  have hm_ge : v / (2 * u) ≤ (m : ℝ) := by
    have h1 : v / u - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2 : v / (2 * u) = (v / u) / 2 := by ring
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    linarith
  have hblock := p_convex_block_bound hM hp hC hconv hm_pos ht_pos hMt
  -- Show `s / S ≤ t / (C * m^{1/p})`.
  have hs_le_div : s ≤ t / (m : ℝ) ^ (1 / p) := by
    have hm_rpow : (m : ℝ) ^ (1 / p) ≤ (v / u) ^ (1 / p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by positivity)
    have hdiv_rpow : (v / u) ^ (1 / p) = t / s := Real.div_rpow hv_pos.le hu.le _
    rw [hdiv_rpow] at hm_rpow
    have h1 : s * (m : ℝ) ^ (1 / p) ≤ t := by
      have := (mul_le_mul_of_nonneg_left hm_rpow hs_pos.le)
      rwa [mul_div_cancel₀ _ hs_pos.ne'] at this
    exact (le_div_iff₀ (by positivity)).mpr h1
  have hs_div_S_le : s / S ≤ t / (C * (m : ℝ) ^ (1 / p)) := by
    calc s / S ≤ (t / (m : ℝ) ^ (1 / p)) / S := div_le_div_of_nonneg_right hs_le_div (by positivity)
      _ = t / (S * (m : ℝ) ^ (1 / p)) := by rw [div_div, mul_comm]
      _ ≤ t / (C * (m : ℝ) ^ (1 / p)) := by
        exact div_le_div_of_nonneg_left ht_pos.le (by positivity)
          (mul_le_mul_of_nonneg_right hC_le_S (by positivity))
  have hs_le_t₀ : s / S ≤ t₀ / S := by
    have hs_le_t : s ≤ t := Real.rpow_le_rpow hu.le huv (by positivity)
    exact div_le_div_of_nonneg_right (hs_le_t.trans (ht_le_t₂.trans (min_le_left _ _))) (by positivity)
  have hMs : M s ≤ K_S * M (s / S) := by
    have h1 := hscale (s / S) ⟨by positivity, hs_le_t₀⟩
    rwa [mul_div_cancel₀ _ (by linarith)] at h1
  have hM_mono : M (s / S) ≤ M (t / (C * (m : ℝ) ^ (1 / p))) :=
    orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hs_div_S_le
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmain : (m : ℝ) * M s ≤ 2 * K_S * M t := by
    calc (m : ℝ) * M s ≤ (m : ℝ) * (K_S * M (s / S)) :=
          mul_le_mul_of_nonneg_left hMs hm_pos_r.le
      _ = K_S * ((m : ℝ) * M (s / S)) := by ring
      _ ≤ K_S * ((m : ℝ) * M (t / (C * (m : ℝ) ^ (1 / p)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_mono hm_pos_r.le) (by linarith)
      _ ≤ K_S * (2 * M t) := mul_le_mul_of_nonneg_left hblock (by linarith)
      _ = 2 * K_S * M t := by ring
  have hvu_Ms : (v / (2 * u)) * M s ≤ 2 * K_S * M t :=
    (mul_le_mul_of_nonneg_right hm_ge (hM.nonneg s)).trans hmain
  have hfinal : M s / u ≤ (4 * K_S) * (M t / v) := by
    rw [div_le_iff₀ hu]
    -- Direct algebraic derivation from `hvu_Ms`:
    have h2 : M s * v ≤ 4 * K_S * M t * u := by
      have h3 := mul_le_mul_of_nonneg_right hvu_Ms (show 0 ≤ 2 * u by linarith)
      field_simp [hu.ne'] at h3
      linarith
    have h3 : M s ≤ 4 * K_S * M t * u / v := (le_div_iff₀ hv_pos).mpr h2
    calc M s ≤ 4 * K_S * M t * u / v := h3
      _ = 4 * K_S * (M t / v) * u := by ring
  exact hfinal

/-- Quasi-antitone slope for `h(u) = M(u^{1/2})` from `2`-concavity and `Δ₂`. -/
lemma quasi_anti_of_two_concave {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    (h2_conc : IsQConcave M 2) :
    ∃ (K₂ v₀ : ℝ), 1 ≤ K₂ ∧ 0 < v₀ ∧
      ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ v₀ →
        M (v ^ (1 / 2 : ℝ)) / v ≤ K₂ * (M (u ^ (1 / 2 : ℝ)) / u) := by
  rcases h2_conc with ⟨C, hC, hconc⟩
  rcases delta2_of_two_concave hM ⟨C, hC, hconc⟩ with ⟨K₀, t₀, hK₀, ht₀, hΔ⟩
  let S : ℝ := max 1 (2 * C)
  have hS : 1 ≤ S := le_max_left _ _
  have h2C_le_S : 2 * C ≤ S := le_max_right _ _
  rcases delta2_scale hM hK₀ ht₀ hΔ hS with ⟨K_S, hKS, hscale⟩
  rcases orlicz_exists_small hM zero_lt_one with ⟨t₁, ht₁_pos, hMt₁⟩
  let t₂ : ℝ := min (t₀ / S) t₁
  have ht₂_pos : 0 < t₂ := lt_min (div_pos ht₀ (by linarith)) ht₁_pos
  let v₀ : ℝ := t₂ ^ (2 : ℝ)
  have hv₀_pos : 0 < v₀ := Real.rpow_pos_of_pos ht₂_pos _
  refine ⟨4 * K_S, v₀, by linarith, hv₀_pos, ?_⟩
  intro u v hu huv hv
  have hv_pos : 0 < v := lt_of_lt_of_le hu huv
  let s : ℝ := u ^ (1 / 2 : ℝ)
  let t : ℝ := v ^ (1 / 2 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hu _
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hv_pos _
  have ht_le_t₂ : t ≤ t₂ := by
    have h1 : v ^ (1 / 2 : ℝ) ≤ v₀ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hv_pos.le hv (by norm_num)
    have h2 : v₀ ^ (1 / 2 : ℝ) = t₂ := by
      simp only [v₀, ← Real.rpow_mul ht₂_pos.le]
      norm_num
    linarith
  have hMt : M t ≤ 1 :=
    (orlicz_monotoneOn hM ht_pos.le ht₁_pos.le (ht_le_t₂.trans (min_le_right _ _))).trans hMt₁
  let m : ℕ := Nat.ceil (v / u)
  have hvu_ge : 1 ≤ v / u := (one_le_div hu).mpr huv
  have hm_ge : v / u ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (hvu_ge.trans hm_ge))
  have hm_le : (m : ℝ) ≤ 2 * (v / u) := by
    have h1 : (m : ℝ) < v / u + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hblock := two_concave_block_bound hM hC hconc hm_pos ht_pos hMt
  -- Show `2 * C * t / m^{1/2} ≤ S * s`.
  have hdiv_le_s : t / (m : ℝ) ^ (1 / 2 : ℝ) ≤ s := by
    have hm_rpow : (v / u) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hm_ge (by norm_num)
    rw [Real.div_rpow hv_pos.le hu.le] at hm_rpow
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hm_rpow hs_pos.le
    rw [mul_div_cancel₀ _ hs_pos.ne'] at this
    exact this
  have harg_le : 2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ) ≤ S * s := by
    calc 2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)
        = (2 * C) * (t / (m : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ S * s := mul_le_mul h2C_le_S hdiv_le_s (by positivity) (by linarith)
  have hs_le_t₀S : s ≤ t₀ / S := by
    have hs_le_t : s ≤ t := Real.rpow_le_rpow hu.le huv (by norm_num)
    exact hs_le_t.trans (ht_le_t₂.trans (min_le_left _ _))
  have hM_arg : M (2 * C * t / (m : ℝ) ^ (1 / 2 : ℝ)) ≤ K_S * M s :=
    (orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) harg_le).trans
      (hscale s ⟨hs_pos.le, hs_le_t₀S⟩)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : M t ≤ 2 * (m : ℝ) * (K_S * M s) :=
    hblock.trans (mul_le_mul_of_nonneg_left hM_arg (by linarith))
  have h2 : M t ≤ 4 * (v / u) * K_S * M s := by
    have hnn : 0 ≤ K_S * M s := mul_nonneg (by linarith) (hM.nonneg s)
    nlinarith
  rw [div_le_iff₀ hv_pos]
  calc M t ≤ 4 * (v / u) * K_S * M s := h2
    _ = 4 * K_S * (M s / u) * v := by field_simp [hu.ne']

/-- Purely algebraic convexification of `g(u) = M(u^{1/p})` on `[0, ∞)` using `sSup` of affine
minorants. -/
lemma exists_convex_equiv {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p)
    {K₁ u₀ : ℝ} (hK₁ : 1 ≤ K₁) (hu₀ : 0 < u₀)
    (hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ u₀ →
      M (u ^ (1 / p)) / u ≤ K₁ * (M (v ^ (1 / p)) / v))
    (hΔ : ∃ K₀ t₀ : ℝ, 1 ≤ K₀ ∧ 0 < t₀ ∧ ∀ t ∈ Icc (0 : ℝ) t₀, M (2 * t) ≤ K₀ * M t) :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ φ u) ∧
      EquivNearZero (fun u => M (u ^ (1 / p))) φ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases hΔ with ⟨K₀, t₀, hK₀, ht₀, hΔ2⟩
  let g : ℝ → ℝ := fun u => M (u ^ (1 / p))
  -- Shrink `u₁ ≤ u₀` so `u₁^{1/p} ≤ 2 * t₀`, ensuring `M(2 * (u/2)^{1/p}) ≤ K₀ M((u/2)^{1/p})`.
  let u₁ : ℝ := min u₀ (t₀ ^ p)
  have hu₁ : 0 < u₁ := lt_min hu₀ (Real.rpow_pos_of_pos ht₀ p)
  have hu₁_le_u₀ : u₁ ≤ u₀ := min_le_left _ _
  let S : ℝ → Set ℝ := fun u =>
    {0} ∪ { y : ℝ | ∃ s ∈ Ioc (0 : ℝ) u₁, y = (g s / s) * (u - s) }
  let φ : ℝ → ℝ := fun u => sSup (S u)
  have hS_ne : ∀ u, (S u).Nonempty := fun u => ⟨0, Or.inl rfl⟩
  have hS_bdd : ∀ u ≥ 0, BddAbove (S u) := by
    intro u hu
    refine ⟨K₁ * (g u₁ / u₁) * u, ?_⟩
    rintro y (rfl | ⟨s, hs, rfl⟩)
    · have : 0 ≤ g u₁ := hM.nonneg _
      positivity
    · have hslope : g s / s ≤ K₁ * (g u₁ / u₁) :=
        hmono s u₁ hs.1 hs.2 hu₁_le_u₀
      have h1 : (g s / s) * (u - s) ≤ (g s / s) * u := by
        have hnn : 0 ≤ g s / s := div_nonneg (hM.nonneg _) hs.1.le
        nlinarith [hs.1]
      exact h1.trans (mul_le_mul_of_nonneg_right hslope hu)
  have hφ_nonneg : ∀ u ≥ 0, 0 ≤ φ u := fun u hu =>
    le_csSup (hS_bdd u hu) (Or.inl rfl)
  have hφ_zero : φ 0 = 0 := by
    apply le_antisymm _ (hφ_nonneg 0 le_rfl)
    refine csSup_le (hS_ne 0) ?_
    rintro y (rfl | ⟨s, hs, rfl⟩)
    · exact le_rfl
    · have hnn : 0 ≤ g s / s := div_nonneg (hM.nonneg _) hs.1.le
      nlinarith [hs.1]
  have hφ_conv : ConvexOn ℝ (Ici (0 : ℝ)) φ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro u hu v hv a b ha hb hab
    have huv_nn : 0 ≤ a * u + b * v := by nlinarith [Set.mem_Ici.mp hu, Set.mem_Ici.mp hv]
    refine csSup_le (hS_ne _) ?_
    rintro y (rfl | ⟨s, hs, rfl⟩)
    · exact add_nonneg (mul_nonneg ha (hφ_nonneg u hu)) (mul_nonneg hb (hφ_nonneg v hv))
    · have hlin : (g s / s) * ((a * u + b * v) - s) =
          a * ((g s / s) * (u - s)) + b * ((g s / s) * (v - s)) := by
        linear_combination (g s / s) * s * hab
      simp only [smul_eq_mul]
      rw [hlin]
      have h1 : (g s / s) * (u - s) ≤ φ u :=
        le_csSup (hS_bdd u hu) (Or.inr ⟨s, hs, rfl⟩)
      have h2 : (g s / s) * (v - s) ≤ φ v :=
        le_csSup (hS_bdd v hv) (Or.inr ⟨s, hs, rfl⟩)
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  -- Equivalence near `0`: `K₀⁻¹ * g u ≤ φ u ≤ K₁ * g u` on `[0, u₁]`.
  let A : ℝ := max K₁ K₀
  have hA : 1 ≤ A := hK₁.trans (le_max_left _ _)
  refine ⟨φ, hφ_conv, hφ_zero, hφ_nonneg, A, u₁, hA, hu₁, ?_⟩
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [Real.zero_rpow (inv_ne_zero hp_pos.ne'), hM.zero, hφ_zero]
  · -- Upper bound: `φ u ≤ K₁ * g u`, so `A⁻¹ * φ u ≤ g u`? Wait: we need
    -- `A⁻¹ * φ u ≤ g u ∧ g u ≤ A * φ u`!
    -- Show `φ u ≤ K₁ * g u` (gives `A⁻¹ * φ u ≤ g u`) and `g u ≤ K₀ * φ u` (gives `g u ≤ A * φ u`).
    have hφ_le : φ u ≤ K₁ * g u := by
      refine csSup_le (hS_ne u) ?_
      rintro y (rfl | ⟨s, hs, rfl⟩)
      · exact mul_nonneg (by linarith) (hM.nonneg _)
      · by_cases hsu : s ≤ u
        · have hslope := hmono s u hs.1 hsu (hu.2.trans hu₁_le_u₀)
          have h1 : (g s / s) * (u - s) ≤ (g s / s) * u := by
            have hnn : 0 ≤ g s / s := div_nonneg (hM.nonneg _) hs.1.le
            nlinarith [hs.1]
          calc (g s / s) * (u - s) ≤ (g s / s) * u := h1
            _ ≤ (K₁ * (g u / u)) * u := mul_le_mul_of_nonneg_right hslope hu_pos.le
            _ = K₁ * g u := by field_simp [hu_pos.ne']
        · push_neg at hsu
          have hnn : 0 ≤ g s / s := div_nonneg (hM.nonneg _) hs.1.le
          have hneg : (g s / s) * (u - s) ≤ 0 := by nlinarith
          exact hneg.trans (mul_nonneg (by linarith) (hM.nonneg _))
    have hg_le : g u ≤ K₀ * φ u := by
      have hs_mem : u / 2 ∈ Ioc (0 : ℝ) u₁ := ⟨half_pos hu_pos, by linarith [hu.2]⟩
      have hlb : g (u / 2) ≤ φ u := by
        have h1 : (g (u / 2) / (u / 2)) * (u - u / 2) ≤ φ u :=
          le_csSup (hS_bdd u hu_pos.le) (Or.inr ⟨u / 2, hs_mem, rfl⟩)
        have h2 : (g (u / 2) / (u / 2)) * (u - u / 2) = g (u / 2) := by
          field_simp [hu_pos.ne']
          ring
        linarith
      -- `u^{1/p} = 2^{1/p} * (u/2)^{1/p} ≤ 2 * (u/2)^{1/p}` since `1 ≤ p`.
      have harg_le : u ^ (1 / p) ≤ 2 * (u / 2) ^ (1 / p) := by
        have h1 : u ^ (1 / p) = (2 : ℝ) ^ (1 / p) * (u / 2) ^ (1 / p) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          congr 1; ring
        have h2 : (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one hp_pos |>.mpr hp)
        rw [Real.rpow_one] at h2
        rw [h1]
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
      have hhalf_le_t₀ : (u / 2) ^ (1 / p) ≤ t₀ := by
        have h1 : (u / 2) ^ (1 / p) ≤ (t₀ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) (by linarith [hu.2, min_le_right u₀ (t₀ ^ p)]) (by positivity)
        have h2 : (t₀ ^ p) ^ (1 / p) = t₀ := by
          rw [← Real.rpow_mul ht₀.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        linarith
      have hM_le : g u ≤ K₀ * g (u / 2) :=
        (orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) harg_le).trans
          (hΔ2 _ ⟨by positivity, hhalf_le_t₀⟩)
      exact hM_le.trans (mul_le_mul_of_nonneg_left hlb (by linarith))
    constructor
    · rw [inv_mul_le_iff₀ (by linarith : 0 < A)]
      exact hφ_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg _))
    · exact hg_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hφ_nonneg u hu_pos.le))

/-- Purely algebraic concavification of `h(u) = M(u^{1/2})` on `[0, ∞)` using `sInf` of affine
majorants. -/
lemma exists_concave_equiv {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {K₂ v₀ : ℝ} (hK₂ : 1 ≤ K₂) (hv₀ : 0 < v₀)
    (hanti : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ v₀ →
      M (v ^ (1 / 2 : ℝ)) / v ≤ K₂ * (M (u ^ (1 / 2 : ℝ)) / u)) :
    ∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧
      EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ := by
  let h : ℝ → ℝ := fun u => M (u ^ (1 / 2 : ℝ))
  let T : ℝ → Set ℝ := fun u =>
    { y : ℝ | ∃ s ∈ Ioc (0 : ℝ) v₀, y = h s + (h s / s) * u }
  let ψ : ℝ → ℝ := fun u => sInf (T u)
  have hT_ne : ∀ u, (T u).Nonempty := fun u => ⟨_, ⟨v₀, ⟨hv₀, le_rfl⟩, rfl⟩⟩
  have hT_bdd : ∀ u ≥ 0, BddBelow (T u) := by
    intro u hu
    refine ⟨0, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    have h1 : 0 ≤ h s := hM.nonneg _
    have h2 : 0 ≤ (h s / s) * u := mul_nonneg (div_nonneg h1 hs.1.le) hu
    linarith
  have hψ_nonneg : ∀ u ≥ 0, 0 ≤ ψ u := by
    intro u hu
    refine le_csInf (hT_ne u) ?_
    rintro y ⟨s, hs, rfl⟩
    exact add_nonneg (hM.nonneg _) (mul_nonneg (div_nonneg (hM.nonneg _) hs.1.le) hu)
  have hψ_zero : ψ 0 = 0 := by
    apply le_antisymm _ (hψ_nonneg 0 le_rfl)
    by_contra hpos
    push_neg at hpos
    rcases orlicz_exists_small hM (half_pos hpos) with ⟨t, ht_pos, hMt⟩
    let s : ℝ := min v₀ (t ^ 2)
    have hs_pos : 0 < s := lt_min hv₀ (sq_pos_of_pos ht_pos)
    have hs_mem : s ∈ Ioc (0 : ℝ) v₀ := ⟨hs_pos, min_le_left _ _⟩
    have hψ_le : ψ 0 ≤ h s := by
      have := csInf_le (hT_bdd 0 le_rfl) ⟨s, hs_mem, by ring⟩
      simpa using this
    have hs_rpow : s ^ (1 / 2 : ℝ) ≤ t := by
      have h1 : s ^ (1 / 2 : ℝ) ≤ (t ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hs_pos.le (min_le_right _ _) (by norm_num)
      have h2 : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      linarith
    have hhs_le : h s ≤ ψ 0 / 2 :=
      (orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr ht_pos.le) hs_rpow).trans hMt
    linarith
  have hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ := by
    refine ⟨convex_Ici 0, ?_⟩
    intro u hu v hv a b ha hb hab
    refine le_csInf (hT_ne _) ?_
    rintro y ⟨s, hs, rfl⟩
    have h1 : ψ u ≤ h s + (h s / s) * u := csInf_le (hT_bdd u hu) ⟨s, hs, rfl⟩
    have h2 : ψ v ≤ h s + (h s / s) * v := csInf_le (hT_bdd v hv) ⟨s, hs, rfl⟩
    have hlin : a * (h s + (h s / s) * u) + b * (h s + (h s / s) * v) =
        h s + (h s / s) * (a * u + b * v) := by
      linear_combination h s * hab
    have hsum := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    simp only [smul_eq_mul]
    linarith
  -- Equivalence near `0`: `K₂⁻¹ * h u ≤ ψ u ≤ 2 * h u` on `[0, v₀]`, so `A = max 2 K₂`.
  let A : ℝ := max 2 K₂
  have hA : 1 ≤ A := by linarith [le_max_left (2 : ℝ) K₂]
  refine ⟨ψ, hψ_conc, hψ_zero, hψ_nonneg, A, v₀, hA, hv₀, ?_⟩
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp [h, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), hM.zero, hψ_zero]
  · have hψ_le : ψ u ≤ 2 * h u := by
      have h1 : ψ u ≤ h u + (h u / u) * u :=
        csInf_le (hT_bdd u hu_pos.le) ⟨u, ⟨hu_pos, hu.2⟩, rfl⟩
      rw [div_mul_cancel₀ _ hu_pos.ne'] at h1
      linarith
    have hh_le : h u ≤ K₂ * ψ u := by
      have hlb : h u / K₂ ≤ ψ u := by
        refine le_csInf (hT_ne u) ?_
        rintro y ⟨s, hs, rfl⟩
        by_cases hus : u ≤ s
        · have hu_rpow : u ^ (1 / 2 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hu_pos.le hus (by norm_num)
          have hhu_le_hs : h u ≤ h s :=
            orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by have := hs.1; positivity)) hu_rpow
          have hdiv_le : h u / K₂ ≤ h u := div_le_self (hM.nonneg _) hK₂
          have hterm_nn : 0 ≤ (h s / s) * u :=
            mul_nonneg (div_nonneg (hM.nonneg _) hs.1.le) hu_pos.le
          linarith
        · push_neg at hus
          have hslope := hanti s u hs.1 hus.le hu.2
          have h1 : h u / K₂ ≤ (h s / s) * u := by
            rw [div_le_iff₀ (by linarith : 0 < K₂)]
            have h2 := (div_le_iff₀ hu_pos).mp hslope
            linarith
          linarith [hM.nonneg (s ^ (1 / 2 : ℝ))]
      exact (div_le_iff₀ (by linarith : 0 < K₂)).mp hlb |>.trans (by rw [mul_comm])
    constructor
    · rw [inv_mul_le_iff₀ (by linarith : 0 < A)]
      exact hψ_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg _))
    · exact hh_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hψ_nonneg u hu_pos.le))

/-! ### Section 4: Converse direction (convex/concave equiv ⇒ `p`-convexity and `2`-concavity) -/

/-- `p`-convexity of `ℓ_M` from equivalence near `0` of `u ↦ M(u^{1/p})` to a convex function `φ`. -/
lemma p_convex_of_convex_equiv {M : ℝ → ℝ} (hM : IsOrliczFunction M) {p : ℝ} (hp : 1 ≤ p)
    {φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ (Ici (0 : ℝ)) φ) (hφ_zero : φ 0 = 0)
    (hφ_nn : ∀ u, 0 ≤ u → 0 ≤ φ u)
    (heq : EquivNearZero (fun u => M (u ^ (1 / p))) φ) :
    IsPConvex M p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases heq with ⟨A, u₀, hA, hu₀, hA_bd⟩
  rcases orlicz_exists_gt_one hM with ⟨R, hR_pos, hMR⟩
  -- Pick `α ∈ (0, 1]` such that `(α * R) ^ p ≤ u₀`.
  let α : ℝ := min 1 (u₀ ^ (1 / p) / R)
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos hu₀ _) hR_pos)
  have hα_le_one : α ≤ 1 := min_le_left _ _
  have hαR_le : (α * R) ^ p ≤ u₀ := by
    have h1 : α * R ≤ u₀ ^ (1 / p) := by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (u₀ ^ (1 / p) / R)) hR_pos.le
      rwa [div_mul_cancel₀ _ hR_pos.ne'] at this
    calc (α * R) ^ p ≤ (u₀ ^ (1 / p)) ^ p := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
      _ = u₀ := by rw [← Real.rpow_mul hu₀.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  -- Constant `C = A ^ 2 / α`.
  refine ⟨A ^ 2 / α, by positivity, ?_⟩
  intro m n x
  set S : ℝ := (∑ j : Fin m, (luxemburgNorm M (x j)) ^ p) ^ (1 / p)
  have hS_nn : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
    Real.rpow_nonneg (luxemburgNorm_nonneg M _) _) _
  by_cases hS_zero : S = 0
  · -- Then every `x j = 0`, so both sides are `0`.
    have hx_zero : ∀ j : Fin m, x j = 0 := by
      intro j
      have hsum_zero : ∑ i : Fin m, (luxemburgNorm M (x i)) ^ p = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : Fin m, (luxemburgNorm M (x i)) ^ p :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ =>
            Real.rpow_nonneg (luxemburgNorm_nonneg M _) _) (Ne.symm hne)
        have : 0 < S := Real.rpow_pos_of_pos hpos _
        linarith
      have hj_zero : (luxemburgNorm M (x j)) ^ p = 0 := by
        have hle := Finset.single_le_sum (f := fun i => (luxemburgNorm M (x i)) ^ p)
          (fun i _ => Real.rpow_nonneg (luxemburgNorm_nonneg M _) _) (Finset.mem_univ j)
        exact le_antisymm (by linarith) (Real.rpow_nonneg (luxemburgNorm_nonneg M _) _)
      have hnj : luxemburgNorm M (x j) = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (luxemburgNorm_nonneg M (x j)) (Ne.symm hne)
        linarith [Real.rpow_pos_of_pos hpos p]
      exact (luxemburgNorm_eq_zero_iff hM _).mp hnj
    have hg_zero : (fun k : Fin n => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)) = 0 := by
      ext k
      simp [hx_zero, Real.zero_rpow hp_pos.ne', Real.zero_rpow (inv_ne_zero hp_pos.ne')]
    rw [hg_zero, luxemburgNorm_zero hM, hS_zero, mul_zero]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS_zero)
    have hSp : S ^ p = ∑ j : Fin m, (luxemburgNorm M (x j)) ^ p := by
      dsimp only [S]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (luxemburgNorm_nonneg M _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    -- Show `∑_k M (|g k| / (A^2 / α * S)) ≤ 1`.
    refine luxemburgNorm_le_of_sum_le_one M _ (by positivity) ?_
    let g : Fin n → ℝ := fun k => (∑ j : Fin m, |x j k| ^ p) ^ (1 / p)
    have hg_nn : ∀ k, 0 ≤ g k := fun k =>
      Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) _
    -- Active indices `J = {j | luxemburgNorm M (x j) > 0}`.
    let J : Finset (Fin m) := Finset.univ.filter (fun j => 0 < luxemburgNorm M (x j))
    let w : Fin m → ℝ := fun j => (luxemburgNorm M (x j)) ^ p / S ^ p
    have hw_nn : ∀ j ∈ J, 0 ≤ w j := fun j _ =>
      div_nonneg (Real.rpow_nonneg (luxemburgNorm_nonneg M _) _) (Real.rpow_nonneg hS_pos.le _)
    have hw_sum : ∑ j ∈ J, w j = 1 := by
      have hsum_J : ∑ j ∈ J, (luxemburgNorm M (x j)) ^ p = S ^ p := by
        rw [hSp, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rfl
        · have h0 : luxemburgNorm M (x j) = 0 :=
            le_antisymm (not_lt.mp h) (luxemburgNorm_nonneg M _)
          rw [h0, Real.zero_rpow hp_pos.ne']
      dsimp only [w]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [hsum_J, div_self (Real.rpow_pos_of_pos hS_pos p).ne']
    -- For each `j ∈ J` and `k`, `|x j k| / ‖x j‖_M ≤ R`.
    have hcoord_le_R : ∀ j ∈ J, ∀ k : Fin n, |x j k| / luxemburgNorm M (x j) ≤ R := by
      intro j hj k
      have hj_pos : 0 < luxemburgNorm M (x j) := (Finset.mem_filter.mp hj).2
      have h1 : M (|x j k| / luxemburgNorm M (x j)) ≤ 1 := by
        have hterm := Finset.single_le_sum
          (f := fun i => M (|x j i| / luxemburgNorm M (x j)))
          (fun i _ => hM.nonneg _) (Finset.mem_univ k)
        exact hterm.trans (luxemburgNorm_sum_le_one hM hj_pos)
      by_contra hgt
      push_neg at hgt
      have := orlicz_monotoneOn hM (Set.mem_Ici.mpr hR_pos.le) (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hj_pos.le)) hgt.le
      linarith
    -- For each `k`, `(α * g k / S)^p = ∑_{j ∈ J} w j * (α * |x j k| / ‖x j‖_M)^p ≤ u₀`.
    have hpoint : ∀ k : Fin n,
        M (α * g k / S) ≤ A ^ 2 * ∑ j ∈ J, w j * M (|x j k| / luxemburgNorm M (x j)) := by
      intro k
      let u_k : ℝ := (α * g k / S) ^ p
      let y_jk : Fin m → ℝ := fun j => (α * |x j k| / luxemburgNorm M (x j)) ^ p
      have hu_eq : u_k = ∑ j ∈ J, w j * y_jk j := by
        dsimp only [u_k, g, w, y_jk]
        have h1 : (α * (∑ j : Fin m, |x j k| ^ p) ^ (1 / p) / S) ^ p =
            (α / S) ^ p * (∑ j : Fin m, |x j k| ^ p) := by
          rw [mul_div_right_comm, Real.mul_rpow (by positivity) (hg_nn k),
            ← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        rw [h1, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · have hj_pos : 0 < luxemburgNorm M (x j) := hj
          rw [Real.div_rpow hα_pos.le hS_pos.le,
            Real.div_rpow (by positivity) hj_pos.le,
            Real.mul_rpow hα_pos.le (abs_nonneg _)]
          field_simp [(Real.rpow_pos_of_pos hj_pos p).ne', (Real.rpow_pos_of_pos hS_pos p).ne']
        · have hj0 : luxemburgNorm M (x j) = 0 :=
            le_antisymm (not_lt.mp hj) (luxemburgNorm_nonneg M _)
          have hxj0 : x j = 0 := (luxemburgNorm_eq_zero_iff hM _).mp hj0
          simp [hxj0, Real.zero_rpow hp_pos.ne']
      have hy_in : ∀ j ∈ J, y_jk j ∈ Icc (0 : ℝ) u₀ := by
        intro j hj
        have hj_pos : 0 < luxemburgNorm M (x j) := (Finset.mem_filter.mp hj).2
        refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
        have h1 : α * |x j k| / luxemburgNorm M (x j) ≤ α * R := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hcoord_le_R j hj k) hα_pos.le
        exact (Real.rpow_le_rpow (by positivity) h1 hp_pos.le).trans hαR_le
      have hu_in : u_k ∈ Icc (0 : ℝ) u₀ := by
        refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
        rw [hu_eq]
        calc ∑ j ∈ J, w j * y_jk j
            ≤ ∑ j ∈ J, w j * u₀ := Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (hy_in j hj).2 (hw_nn j hj)
          _ = (∑ j ∈ J, w j) * u₀ := (Finset.sum_mul _ _ _).symm
          _ = u₀ := by rw [hw_sum, one_mul]
      have hM_eq_u : M (α * g k / S) = M (u_k ^ (1 / p)) := by
        dsimp only [u_k]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      rw [hM_eq_u]
      have h1 : M (u_k ^ (1 / p)) ≤ A * φ u_k := (hA_bd u_k hu_in).2
      have hjensen : φ u_k ≤ ∑ j ∈ J, w j * φ (y_jk j) := by
        rw [hu_eq]
        simpa [smul_eq_mul] using
          hφ_conv.map_sum_le hw_nn hw_sum (fun j hj => (hy_in j hj).1)
      have h2 : ∑ j ∈ J, w j * φ (y_jk j) ≤
          A * ∑ j ∈ J, w j * M (|x j k| / luxemburgNorm M (x j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_pos : 0 < luxemburgNorm M (x j) := (Finset.mem_filter.mp hj).2
        have hφ_le_M : φ (y_jk j) ≤ A * M (y_jk j ^ (1 / p)) := by
          have := (hA_bd (y_jk j) (hy_in j hj)).1
          exact (inv_mul_le_iff₀ (by linarith : 0 < A)).mp this
        have hy_rpow : y_jk j ^ (1 / p) = α * |x j k| / luxemburgNorm M (x j) := by
          dsimp only [y_jk]
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        rw [hy_rpow] at hφ_le_M
        have hM_α : M (α * |x j k| / luxemburgNorm M (x j)) ≤
            M (|x j k| / luxemburgNorm M (x j)) := by
          rw [mul_div_assoc]
          exact orlicz_monotoneOn hM (Set.mem_Ici.mpr (mul_nonneg hα_pos.le (div_nonneg (abs_nonneg _) hj_pos.le))) (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hj_pos.le))
            (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hj_pos.le) hα_le_one)
        have h3 : φ (y_jk j) ≤ A * M (|x j k| / luxemburgNorm M (x j)) :=
          hφ_le_M.trans (mul_le_mul_of_nonneg_left hM_α (by linarith))
        calc w j * φ (y_jk j) ≤ w j * (A * M (|x j k| / luxemburgNorm M (x j))) :=
              mul_le_mul_of_nonneg_left h3 (hw_nn j hj)
          _ = A * (w j * M (|x j k| / luxemburgNorm M (x j))) := by ring
      calc M (u_k ^ (1 / p)) ≤ A * φ u_k := h1
        _ ≤ A * (∑ j ∈ J, w j * φ (y_jk j)) := mul_le_mul_of_nonneg_left hjensen (by linarith)
        _ ≤ A * (A * ∑ j ∈ J, w j * M (|x j k| / luxemburgNorm M (x j))) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = A ^ 2 * ∑ j ∈ J, w j * M (|x j k| / luxemburgNorm M (x j)) := by ring
    -- Scale down by `A ^ 2` using convexity of `M` (`M(t / A^2) ≤ (1 / A^2) M(t)`).
    have hA2_ge : 1 ≤ A ^ 2 := by nlinarith
    have hA2_pos : 0 < A ^ 2 := by positivity
    calc ∑ k : Fin n, M (|g k| / (A ^ 2 / α * S))
        = ∑ k : Fin n, M ((A ^ 2)⁻¹ * (α * g k / S)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_of_nonneg (hg_nn k)]
          congr 1; field_simp [hA2_pos.ne', hα_pos.ne', hS_pos.ne']
      _ ≤ ∑ k : Fin n, (A ^ 2)⁻¹ * M (α * g k / S) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact orlicz_mul_le hM (inv_nonneg.mpr hA2_pos.le) (inv_le_one_of_one_le₀ hA2_ge)
      _ ≤ ∑ k : Fin n, (A ^ 2)⁻¹ * (A ^ 2 * ∑ j ∈ J, w j * M (|x j k| / luxemburgNorm M (x j))) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (inv_nonneg.mpr hA2_pos.le)
      _ = ∑ k : Fin n, ∑ j ∈ J, w j * M (|x j k| / luxemburgNorm M (x j)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_assoc, inv_mul_cancel₀ hA2_pos.ne', one_mul]
      _ = ∑ j ∈ J, w j * ∑ k : Fin n, M (|x j k| / luxemburgNorm M (x j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j ∈ J, w j * 1 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_pos : 0 < luxemburgNorm M (x j) := (Finset.mem_filter.mp hj).2
          exact mul_le_mul_of_nonneg_left (luxemburgNorm_sum_le_one hM hj_pos) (hw_nn j hj)
      _ = 1 := by simp [hw_sum]

/-- Helper for a nonnegative concave function `ψ` on `[0, ∞)` with `ψ 0 = 0`:
`ψ(γ * s) ≥ γ * ψ(s)` for `γ ∈ [0, 1]`, and `ψ` is non-decreasing and has non-increasing slope. -/
lemma concave_mul_ge {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ) (hψ_zero : ψ 0 = 0)
    {γ s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hs : 0 ≤ s) :
    γ * ψ s ≤ ψ (γ * s) := by
  have h1 := hψ_conc.2 (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hγ0 (sub_nonneg.mpr hγ1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hψ_zero] at h1
  exact h1

lemma concave_slope_antitone {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ)
    (hψ_zero : ψ 0 = 0) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ψ v / v ≤ ψ u / u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have h1 := concave_mul_ge hψ_conc hψ_zero (div_nonneg hu.le hv.le) ((div_le_one hv).mpr huv) hv.le
  rw [div_mul_cancel₀ _ hv.ne'] at h1
  rw [div_le_div_iff₀ hv hu]
  have h2 : u * ψ v ≤ ψ u * v := (div_le_iff₀ hv).mp (by rw [div_mul_eq_mul_div] at h1; exact h1)
  linarith

lemma concave_monotoneOn {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ)
    (hψ_nn : ∀ u, 0 ≤ u → 0 ≤ ψ u) : MonotoneOn ψ (Ici (0 : ℝ)) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    push_neg at hgt
    -- If `ψ b < ψ a`, then for large `c > b`, `ψ c < 0`, contradicting `hψ_nn`.
    let d : ℝ := ψ a - ψ b
    have hd : 0 < d := sub_pos.mpr hgt
    let lam : ℝ := (ψ b + 1) / d + 1
    have hlam_pos : 0 < lam := by
      have : 0 ≤ ψ b := hψ_nn b hb
      positivity
    let c : ℝ := b + lam * (b - a)
    have hc_ge : 0 ≤ c := by
      have : 0 < b - a := sub_pos.mpr hlt
      have : 0 ≤ a := ha
      nlinarith
    -- Write `b = (lam / (1 + lam)) * a + (1 / (1 + lam)) * c`.
    have hcomb : (lam / (1 + lam)) * a + (1 / (1 + lam)) * c = b := by
      dsimp only [c]
      field_simp [show (1 + lam) ≠ 0 by linarith]
      ring
    have hconc := hψ_conc.2 ha (Set.mem_Ici.mpr hc_ge)
      (show 0 ≤ lam / (1 + lam) from div_nonneg hlam_pos.le (by linarith))
      (show 0 ≤ 1 / (1 + lam) from div_nonneg zero_le_one (by linarith))
      (by field_simp [show (1 + lam) ≠ 0 by linarith]; ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb] at hconc
    have hmul := mul_le_mul_of_nonneg_right hconc (show 0 ≤ 1 + lam by linarith)
    field_simp [show (1 + lam) ≠ 0 by linarith] at hmul
    have hψc_nn : 0 ≤ ψ c := hψ_nn c hc_ge
    have hlam_d : ψ b + 1 < lam * d := by
      dsimp only [lam]
      field_simp [hd.ne']
      linarith
    nlinarith

/-- `2`-concavity of `ℓ_M` from equivalence near `0` of `u ↦ M(u^{1/2})` to a concave function `ψ`. -/
lemma two_concave_of_concave_equiv {M : ℝ → ℝ} (hM : IsOrliczFunction M)
    {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) ψ) (hψ_zero : ψ 0 = 0)
    (hψ_nn : ∀ u, 0 ≤ u → 0 ≤ ψ u)
    (heq : EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ) :
    IsQConcave M 2 := by
  rcases heq with ⟨A, v₀, hA, hv₀, hA_bd⟩
  rcases orlicz_exists_gt_one hM with ⟨R, hR_pos, hMR⟩
  -- Pick `α ∈ (0, 1]` such that `(α * R)^2 ≤ v₀`.
  let α : ℝ := min 1 (v₀ ^ (1 / 2 : ℝ) / R)
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos hv₀ _) hR_pos)
  have hα_le_one : α ≤ 1 := min_le_left _ _
  have hαR_sq : (α * R) ^ 2 ≤ v₀ := by
    have h1 : α * R ≤ v₀ ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (v₀ ^ (1 / 2 : ℝ) / R)) hR_pos.le
      rwa [div_mul_cancel₀ _ hR_pos.ne'] at this
    calc (α * R) ^ 2 ≤ (v₀ ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith [mul_nonneg hα_pos.le hR_pos.le]
      _ = v₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hv₀.le]; norm_num
  -- Uniform lower bound `η * M t ≤ M (α * t)` for all `t ∈ [0, R]`.
  let t₀ : ℝ := min (v₀ ^ (1 / 2 : ℝ)) R
  have ht₀_pos : 0 < t₀ := lt_min (Real.rpow_pos_of_pos hv₀ _) hR_pos
  let η : ℝ := min (A⁻¹ ^ 2 * α ^ 2) (M (α * t₀) / M R)
  have hη_pos : 0 < η := by
    refine lt_min (by positivity) (div_pos (hM.pos _ (mul_pos hα_pos ht₀_pos)) (hM.pos R hR_pos))
  have hη_le : ∀ t ∈ Icc (0 : ℝ) R, η * M t ≤ M (α * t) := by
    intro t ht
    by_cases hle : t ≤ t₀
    · have ht_sq_le : t ^ 2 ≤ v₀ := by
        have h1 : t ≤ v₀ ^ (1 / 2 : ℝ) := hle.trans (min_le_left _ _)
        calc t ^ 2 ≤ (v₀ ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith [ht.1]
          _ = v₀ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hv₀.le]; norm_num
      have hαt_sq_le : (α * t) ^ 2 ≤ v₀ := by
        calc (α * t) ^ 2 ≤ (α * R) ^ 2 := pow_le_pow_left₀ (mul_nonneg hα_pos.le ht.1) (mul_le_mul_of_nonneg_left ht.2 hα_pos.le) 2
          _ ≤ v₀ := hαR_sq
      have h1 : A⁻¹ * ψ ((α * t) ^ 2) ≤ M (α * t) := by
        have hb := (hA_bd ((α * t) ^ 2) ⟨sq_nonneg _, hαt_sq_le⟩).1
        have hrpow : ((α * t) ^ 2) ^ (1 / 2 : ℝ) = α * t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hα_pos.le ht.1)]; norm_num
        dsimp only at hb; rwa [hrpow] at hb
      have h2 : α ^ 2 * ψ (t ^ 2) ≤ ψ ((α * t) ^ 2) := by
        have : (α * t) ^ 2 = α ^ 2 * t ^ 2 := by ring
        rw [this]
        exact concave_mul_ge hψ_conc hψ_zero (sq_nonneg α) (by nlinarith) (sq_nonneg t)
      have h3 : A⁻¹ * M t ≤ ψ (t ^ 2) := by
        have hb := (hA_bd (t ^ 2) ⟨sq_nonneg _, ht_sq_le⟩).2
        have hrpow : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1]; norm_num
        dsimp only at hb; rw [hrpow] at hb
        exact (inv_mul_le_iff₀ (by linarith : 0 < A)).mpr hb
      calc η * M t ≤ (A⁻¹ ^ 2 * α ^ 2) * M t :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (hM.nonneg t)
        _ = A⁻¹ * (α ^ 2 * (A⁻¹ * M t)) := by ring
        _ ≤ A⁻¹ * (α ^ 2 * ψ (t ^ 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg α)) (by positivity)
        _ ≤ A⁻¹ * ψ ((α * t) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ M (α * t) := h1
    · push_neg at hle
      have hMt_le : M t ≤ M R := orlicz_monotoneOn hM ht.1 hR_pos.le ht.2
      have hMα_ge : M (α * t₀) ≤ M (α * t) :=
        orlicz_monotoneOn hM (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by have := ht.1; positivity)) (mul_le_mul_of_nonneg_left hle.le hα_pos.le)
      calc η * M t ≤ (M (α * t₀) / M R) * M t :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (hM.nonneg t)
        _ ≤ (M (α * t₀) / M R) * M R :=
            mul_le_mul_of_nonneg_left hMt_le (div_nonneg (hM.nonneg _) (hM.pos R hR_pos).le)
        _ = M (α * t₀) := div_mul_cancel₀ _ (hM.pos R hR_pos).ne'
        _ ≤ M (α * t) := hMα_ge
  -- Key pointwise inequality for `ψ`: pick `c ∈ (0, 1]` with `A^2 * c ≤ η / (2 * A^2)`.
  let c : ℝ := min 1 (η / (2 * A ^ 4))
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_bound : A ^ 2 * c ≤ η / (2 * A ^ 2) := by
    have h1 : c ≤ η / (2 * A ^ 4) := min_le_right _ _
    calc A ^ 2 * c ≤ A ^ 2 * (η / (2 * A ^ 4)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg A)
      _ = η / (2 * A ^ 2) := by field_simp [show A ≠ 0 by linarith]
  have hψ_split : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) v₀ → v ∈ Ioc (0 : ℝ) v₀ →
      ψ u ≤ (η / (2 * A ^ 2)) * ψ v + (1 / c ^ 2) * (ψ v / v) * u := by
    intro u v hu hv
    by_cases hle : u ≤ c ^ 2 * v
    · have hcv_in : c ^ 2 * v ∈ Icc (0 : ℝ) v₀ := by
        refine ⟨by have := hv.1; positivity, ?_⟩
        calc c ^ 2 * v ≤ 1 * v := mul_le_mul_of_nonneg_right (by nlinarith) hv.1.le
          _ = v := one_mul v
          _ ≤ v₀ := hv.2
      have h1 : ψ u ≤ ψ (c ^ 2 * v) := concave_monotoneOn hψ_conc hψ_nn hu.1 hcv_in.1 hle
      have h2 : ψ (c ^ 2 * v) ≤ A * M (c * v ^ (1 / 2 : ℝ)) := by
        have hb := (hA_bd (c ^ 2 * v) hcv_in).1
        have hrpow : (c ^ 2 * v) ^ (1 / 2 : ℝ) = c * v ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (sq_nonneg c) hv.1.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hc_pos.le]
          norm_num
        dsimp only at hb; rw [hrpow] at hb
        exact (inv_mul_le_iff₀ (by linarith : 0 < A)).mp hb
      have h3 : M (c * v ^ (1 / 2 : ℝ)) ≤ c * M (v ^ (1 / 2 : ℝ)) :=
        orlicz_mul_le hM hc_pos.le hc_le_one
      have h4 : M (v ^ (1 / 2 : ℝ)) ≤ A * ψ v := (hA_bd v ⟨hv.1.le, hv.2⟩).2
      have h5 : ψ u ≤ (η / (2 * A ^ 2)) * ψ v := by
        calc ψ u ≤ A * (c * (A * ψ v)) := h1.trans (h2.trans
              (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hc_pos.le))
                (by linarith)))
          _ = (A ^ 2 * c) * ψ v := by ring
          _ ≤ (η / (2 * A ^ 2)) * ψ v := mul_le_mul_of_nonneg_right hc_bound (hψ_nn v hv.1.le)
      have hnn : 0 ≤ (1 / c ^ 2) * (ψ v / v) * u := by
        have := hψ_nn v hv.1.le; have := hu.1; have := hv.1
        positivity
      linarith
    · push_neg at hle
      have hcv_pos : 0 < c ^ 2 * v := by have := hv.1; positivity
      have hu_pos : 0 < u := lt_trans hcv_pos hle
      have hslope : ψ u / u ≤ ψ (c ^ 2 * v) / (c ^ 2 * v) :=
        concave_slope_antitone hψ_conc hψ_zero hcv_pos hle.le
      have hcv_le_v : c ^ 2 * v ≤ v := mul_le_of_le_one_left hv.1.le (by nlinarith [hc_pos, hc_le_one])
      have hmono : ψ (c ^ 2 * v) ≤ ψ v := concave_monotoneOn hψ_conc hψ_nn hcv_pos.le hv.1.le hcv_le_v
      have h1 : ψ u ≤ (1 / c ^ 2) * (ψ v / v) * u := by
        rw [← div_le_iff₀ hu_pos]
        calc ψ u / u ≤ ψ (c ^ 2 * v) / (c ^ 2 * v) := hslope
          _ ≤ ψ v / (c ^ 2 * v) := div_le_div_of_nonneg_right hmono hcv_pos.le
          _ = (1 / c ^ 2) * (ψ v / v) := by field_simp [hc_pos.ne', hv.1.ne']
      have hnn : 0 ≤ (η / (2 * A ^ 2)) * ψ v := by
        have := hψ_nn v hv.1.le
        positivity
      linarith
  -- Final `2`-concavity constant `C = ((2 * A ^ 2) / (η * c ^ 2)) ^ (1 / 2 : ℝ)`.
  let Csq : ℝ := (2 * A ^ 2) / (η * c ^ 2)
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Csq ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hCsq_pos _, ?_⟩
  intro m n x
  let g : Fin n → ℝ := fun k => (∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hg_nn : ∀ k, 0 ≤ g k := fun k =>
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hxj_le_g : ∀ j k, |x j k| ≤ g k := by
    intro j k
    have h1 : |x j k| ^ (2 : ℝ) ≤ ∑ i : Fin m, |x i k| ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun i => |x i k| ^ (2 : ℝ))
        (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (abs_nonneg _)] at h2
    have h21 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h21, Real.rpow_one] at h2
    exact h2
  set G : ℝ := luxemburgNorm M g
  by_cases hG_zero : G = 0
  · have hg0 : g = 0 := (luxemburgNorm_eq_zero_iff hM g).mp hG_zero
    have hx0 : ∀ j : Fin m, x j = 0 := by
      intro j
      ext k
      have h1 : |x j k| ≤ 0 := by simpa [hg0] using hxj_le_g j k
      exact abs_nonpos_iff.mp h1
    simp only [hx0, luxemburgNorm_zero hM, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0),
      Finset.sum_const_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), hG_zero, mul_zero,
      le_refl]
  · have hG_pos : 0 < G := lt_of_le_of_ne (luxemburgNorm_nonneg M g) (Ne.symm hG_zero)
    -- Normalize by `G`: let `y j k = x j k / G`, `g' k = g k / G`, so `‖g'‖_M = 1`.
    suffices hnorm : ∑ j : Fin m, (luxemburgNorm M (x j) / G) ^ (2 : ℝ) ≤ Csq by
      have h1 : (∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ)) / G ^ (2 : ℝ) ≤ Csq := by
        rw [div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
        convert hnorm using 2 with j
        rw [Real.div_rpow (luxemburgNorm_nonneg M _) hG_pos.le]
      have h2 : ∑ j : Fin m, (luxemburgNorm M (x j)) ^ (2 : ℝ) ≤ Csq * G ^ (2 : ℝ) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hG_pos _)).mp h1
      have h3 := Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (luxemburgNorm_nonneg M _) _)
        h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow hCsq_pos.le (Real.rpow_nonneg hG_pos.le _),
        ← Real.rpow_mul hG_pos.le] at h3
      have h21 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h21, Real.rpow_one] at h3
      exact h3
    -- Now prove `∑_j (‖x_j‖_M / G)^2 ≤ Csq`.
    have hg_le_R : ∀ k : Fin n, g k / G ≤ R := by
      intro k
      have h1 : M (g k / G) ≤ 1 := by
        have hterm := Finset.single_le_sum (f := fun i => M (|g i| / G))
          (fun i _ => hM.nonneg _) (Finset.mem_univ k)
        rw [abs_of_nonneg (hg_nn k)] at hterm
        exact hterm.trans (luxemburgNorm_sum_le_one hM hG_pos)
      by_contra hgt
      push_neg at hgt
      linarith [orlicz_monotoneOn hM (Set.mem_Ici.mpr hR_pos.le) (Set.mem_Ici.mpr (div_nonneg (hg_nn k) hG_pos.le)) hgt.le]
    have hsum_ψg : ∑ k : Fin n, ψ ((α * (g k / G)) ^ 2) ≤ A := by
      have h1 : ∑ k : Fin n, ψ ((α * (g k / G)) ^ 2) ≤ A * ∑ k : Fin n, M (α * (g k / G)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hsq_le : (α * (g k / G)) ^ 2 ≤ v₀ := by
          calc (α * (g k / G)) ^ 2 ≤ (α * R) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hg_le_R k) hα_pos.le) 2
            _ ≤ v₀ := hαR_sq
        have hb := (hA_bd ((α * (g k / G)) ^ 2) ⟨sq_nonneg _, hsq_le⟩).1
        have hrpow : ((α * (g k / G)) ^ 2) ^ (1 / 2 : ℝ) = α * (g k / G) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        dsimp only at hb; rw [hrpow] at hb
        exact (inv_mul_le_iff₀ (by linarith : 0 < A)).mp hb
      have h2 : ∑ k : Fin n, M (α * (g k / G)) ≤ 1 := by
        calc ∑ k : Fin n, M (α * (g k / G))
            ≤ ∑ k : Fin n, M (|g k| / G) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_of_nonneg (hg_nn k)]
              exact orlicz_monotoneOn hM (Set.mem_Ici.mpr (mul_nonneg hα_pos.le (div_nonneg (hg_nn k) hG_pos.le))) (Set.mem_Ici.mpr (div_nonneg (hg_nn k) hG_pos.le))
                (mul_le_of_le_one_left (by positivity) hα_le_one)
          _ ≤ 1 := luxemburgNorm_sum_le_one hM hG_pos
      nlinarith
    -- For each `j`, prove `(η / (2 * A)) * (‖x_j‖_M / G)^2 ≤ (1 / c^2) * ∑_{k, g k > 0} (ψ(v_k) / v_k) * (α * |x j k| / G)^2`.
    let Kpos : Finset (Fin n) := Finset.univ.filter (fun k => 0 < g k)
    let v_k : Fin n → ℝ := fun k => (α * (g k / G)) ^ 2
    have hper_j : ∀ j : Fin m,
        (η / (2 * A)) * (luxemburgNorm M (x j) / G) ^ (2 : ℝ) ≤
          (1 / c ^ 2) * ∑ k ∈ Kpos, (ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2 := by
      intro j
      by_cases hj0 : luxemburgNorm M (x j) = 0
      · rw [hj0, zero_div, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), mul_zero]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
        have hvk_pos : 0 < v_k k := by
          have hgk : 0 < g k := (Finset.mem_filter.mp hk).2
          dsimp only [v_k]; positivity
        exact mul_nonneg (div_nonneg (hψ_nn _ hvk_pos.le) hvk_pos.le) (sq_nonneg _)
      · have hj_pos : 0 < luxemburgNorm M (x j) :=
          lt_of_le_of_ne (luxemburgNorm_nonneg M _) (Ne.symm hj0)
        let t_j : ℝ := (luxemburgNorm M (x j) / G) ^ (2 : ℝ)
        have ht_j_eq : t_j = (luxemburgNorm M (x j) / G) ^ 2 := by
          dsimp only [t_j]; norm_cast
        have ht_j_nn : 0 ≤ t_j := by rw [ht_j_eq]; exact sq_nonneg _
        -- Lower bound: `(η / A) * t_j ≤ t_j * ∑_{k ∈ Kpos} ψ ((α * |x j k| / ‖x j‖_M)^2)`.
        have hcoord_R : ∀ k : Fin n, |x j k| / luxemburgNorm M (x j) ≤ R := by
          intro k
          have h1 : M (|x j k| / luxemburgNorm M (x j)) ≤ 1 :=
            (Finset.single_le_sum (f := fun i => M (|x j i| / luxemburgNorm M (x j)))
              (fun i _ => hM.nonneg _) (Finset.mem_univ k)).trans
              (luxemburgNorm_sum_le_one hM hj_pos)
          by_contra hgt
          push_neg at hgt
          linarith [orlicz_monotoneOn hM (Set.mem_Ici.mpr hR_pos.le) (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hj_pos.le)) hgt.le]
        have hsum_eq1 : ∑ k : Fin n, M (|x j k| / luxemburgNorm M (x j)) = 1 :=
          luxemburgNorm_sum_eq_one hM hj_pos
        have hsum_α_ge : η ≤ ∑ k ∈ Kpos, M (α * (|x j k| / luxemburgNorm M (x j))) := by
          have h1 : η ≤ ∑ k : Fin n, M (α * (|x j k| / luxemburgNorm M (x j))) := by
            calc η = η * ∑ k : Fin n, M (|x j k| / luxemburgNorm M (x j)) := by rw [hsum_eq1, mul_one]
              _ = ∑ k : Fin n, η * M (|x j k| / luxemburgNorm M (x j)) := Finset.mul_sum _ _ _
              _ ≤ ∑ k : Fin n, M (α * (|x j k| / luxemburgNorm M (x j))) :=
                Finset.sum_le_sum fun k _ => hη_le _ ⟨by positivity, hcoord_R k⟩
          have h2 : ∑ k : Fin n, M (α * (|x j k| / luxemburgNorm M (x j))) =
              ∑ k ∈ Kpos, M (α * (|x j k| / luxemburgNorm M (x j))) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with hk
            · rfl
            · have hgk0 : g k = 0 := le_antisymm (not_lt.mp hk) (hg_nn k)
              have hxjk0 : x j k = 0 := abs_nonpos_iff.mp (by simpa [hgk0] using hxj_le_g j k)
              simp [hxjk0, hM.zero]
          linarith
        have hsum_ψ_ge : η / A ≤ ∑ k ∈ Kpos, ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) := by
          rw [div_le_iff₀ (by linarith : 0 < A)]
          calc η ≤ ∑ k ∈ Kpos, M (α * (|x j k| / luxemburgNorm M (x j))) := hsum_α_ge
            _ ≤ ∑ k ∈ Kpos, A * ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hsq_le : (α * (|x j k| / luxemburgNorm M (x j))) ^ 2 ≤ v₀ := by
                calc (α * (|x j k| / luxemburgNorm M (x j))) ^ 2 ≤ (α * R) ^ 2 := by
                      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hcoord_R k) hα_pos.le) 2
                  _ ≤ v₀ := hαR_sq
              have hb := (hA_bd ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2)
                ⟨sq_nonneg _, hsq_le⟩).2
              have hrpow : ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) ^ (1 / 2 : ℝ) =
                  α * (|x j k| / luxemburgNorm M (x j)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
              dsimp only at hb; rwa [hrpow] at hb
            _ = A * ∑ k ∈ Kpos, ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) :=
              (Finset.mul_sum _ _ _).symm
            _ = (∑ k ∈ Kpos, ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2)) * A := mul_comm _ _
        -- Apply `hψ_split` at each `k ∈ Kpos`.
        have hsum_split :
            ∑ k ∈ Kpos, t_j * ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) ≤
            t_j * (η / (2 * A ^ 2)) * (∑ k ∈ Kpos, ψ (v_k k)) +
            (1 / c ^ 2) * ∑ k ∈ Kpos, (ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2 := by
          have hterm_le : ∀ k ∈ Kpos,
              t_j * ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) ≤
              t_j * (η / (2 * A ^ 2)) * ψ (v_k k) +
              (1 / c ^ 2) * ((ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2) := by
            intro k hk
            have hgk_pos : 0 < g k := (Finset.mem_filter.mp hk).2
            have hu_in : (α * (|x j k| / luxemburgNorm M (x j))) ^ 2 ∈ Icc (0 : ℝ) v₀ := by
              refine ⟨sq_nonneg _, ?_⟩
              calc (α * (|x j k| / luxemburgNorm M (x j))) ^ 2 ≤ (α * R) ^ 2 := by
                    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hcoord_R k) hα_pos.le) 2
                _ ≤ v₀ := hαR_sq
            have hv_in : v_k k ∈ Ioc (0 : ℝ) v₀ := by
              refine ⟨by dsimp only [v_k]; positivity, ?_⟩
              dsimp only [v_k]
              calc (α * (g k / G)) ^ 2 ≤ (α * R) ^ 2 := by exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hg_le_R k) hα_pos.le) 2
                _ ≤ v₀ := hαR_sq
            have hsp := hψ_split _ _ hu_in hv_in
            have hmul := mul_le_mul_of_nonneg_left hsp ht_j_nn
            have halg : t_j * ((1 / c ^ 2) * (ψ (v_k k) / v_k k) *
                (α * (|x j k| / luxemburgNorm M (x j))) ^ 2) =
                (1 / c ^ 2) * ((ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2) := by
              rw [ht_j_eq]
              field_simp [hj_pos.ne', hG_pos.ne']
            linarith
          calc ∑ k ∈ Kpos, t_j * ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2)
              ≤ ∑ k ∈ Kpos, (t_j * (η / (2 * A ^ 2)) * ψ (v_k k) +
                  (1 / c ^ 2) * ((ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2)) :=
                Finset.sum_le_sum hterm_le
            _ = (∑ k ∈ Kpos, t_j * (η / (2 * A ^ 2)) * ψ (v_k k)) +
                (∑ k ∈ Kpos, (1 / c ^ 2) * ((ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2)) :=
                Finset.sum_add_distrib
            _ = t_j * (η / (2 * A ^ 2)) * (∑ k ∈ Kpos, ψ (v_k k)) +
                (1 / c ^ 2) * ∑ k ∈ Kpos, (ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2 := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hKpos_le : ∑ k ∈ Kpos, ψ (v_k k) ≤ A := by
          calc ∑ k ∈ Kpos, ψ (v_k k) ≤ ∑ k : Fin n, ψ (v_k k) :=
                Finset.sum_le_univ_sum_of_nonneg fun k => hψ_nn _ (sq_nonneg _)
            _ ≤ A := hsum_ψg
        have h1 : t_j * (η / A) ≤ ∑ k ∈ Kpos, t_j * ψ ((α * (|x j k| / luxemburgNorm M (x j))) ^ 2) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_ψ_ge ht_j_nn
        have h2 : t_j * (η / (2 * A ^ 2)) * (∑ k ∈ Kpos, ψ (v_k k)) ≤ t_j * (η / (2 * A)) := by
          calc t_j * (η / (2 * A ^ 2)) * (∑ k ∈ Kpos, ψ (v_k k))
              ≤ t_j * (η / (2 * A ^ 2)) * A :=
                mul_le_mul_of_nonneg_left hKpos_le (by positivity)
            _ = t_j * (η / (2 * A)) := by field_simp [show A ≠ 0 by linarith]
        have h3 : t_j * (η / A) - t_j * (η / (2 * A)) = (η / (2 * A)) * t_j := by ring
        linarith
    -- Sum `hper_j` over `j : Fin m` and swap sums!
    have hsum_j :
        (η / (2 * A)) * ∑ j : Fin m, (luxemburgNorm M (x j) / G) ^ (2 : ℝ) ≤
          (1 / c ^ 2) * A := by
      calc (η / (2 * A)) * ∑ j : Fin m, (luxemburgNorm M (x j) / G) ^ (2 : ℝ)
          = ∑ j : Fin m, (η / (2 * A)) * (luxemburgNorm M (x j) / G) ^ (2 : ℝ) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin m, (1 / c ^ 2) *
              ∑ k ∈ Kpos, (ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2 :=
            Finset.sum_le_sum fun j _ => hper_j j
        _ = (1 / c ^ 2) * ∑ j : Fin m, ∑ k ∈ Kpos,
              (ψ (v_k k) / v_k k) * (α * (|x j k| / G)) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (1 / c ^ 2) * ∑ k ∈ Kpos, (ψ (v_k k) / v_k k) *
              ∑ j : Fin m, (α * (|x j k| / G)) ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ = (1 / c ^ 2) * ∑ k ∈ Kpos, ψ (v_k k) := by
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hgk_pos : 0 < g k := (Finset.mem_filter.mp hk).2
            have hvk_pos : 0 < v_k k := by dsimp only [v_k]; positivity
            have hsum_eq_vk : ∑ j : Fin m, (α * (|x j k| / G)) ^ 2 = v_k k := by
              dsimp only [v_k, g]
              have h1 : ∀ j : Fin m, (α * (|x j k| / G)) ^ 2 =
                  (α / G) ^ 2 * |x j k| ^ (2 : ℝ) := by
                intro j
                have : |x j k| ^ (2 : ℝ) = |x j k| ^ 2 := by norm_cast
                rw [this]; ring
              simp_rw [h1, ← Finset.mul_sum]
              have h2 : ((∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
                  ∑ j : Fin m, |x j k| ^ (2 : ℝ) := by
                rw [← Real.rpow_natCast,
                  ← Real.rpow_mul (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _)]
                norm_num
              calc (α / G) ^ 2 * ∑ j : Fin m, |x j k| ^ (2 : ℝ)
                  = (α / G) ^ 2 * ((∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by rw [h2]
                _ = (α * ((∑ j : Fin m, |x j k| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) / G)) ^ 2 := by ring
            rw [hsum_eq_vk, div_mul_cancel₀ _ hvk_pos.ne']
        _ ≤ (1 / c ^ 2) * A := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ k ∈ Kpos, ψ (v_k k) ≤ ∑ k : Fin n, ψ (v_k k) :=
                  Finset.sum_le_univ_sum_of_nonneg fun k => hψ_nn _ (sq_nonneg _)
              _ ≤ A := hsum_ψg
    have hcoeff_pos : 0 < η / (2 * A) := by positivity
    have hfinal : ∑ j : Fin m, (luxemburgNorm M (x j) / G) ^ (2 : ℝ) ≤ (1 / c ^ 2) * A / (η / (2 * A)) :=
      (le_div_iff₀ hcoeff_pos).mpr (by rw [mul_comm]; exact hsum_j)
    calc ∑ j : Fin m, (luxemburgNorm M (x j) / G) ^ (2 : ℝ)
        ≤ (1 / c ^ 2) * A / (η / (2 * A)) := hfinal
      _ = Csq := by dsimp only [Csq]; field_simp [hc_pos.ne', hη_pos.ne', show A ≠ 0 by linarith]

/-! ### Section 5: Main equivalence -/

theorem main_proof :
    ∀ (M : ℝ → ℝ) (p : ℝ),
      IsOrliczFunction M → 1 ≤ p →
      ((IsPConvex M p ∧ IsQConcave M 2) ↔
       ((∃ φ : ℝ → ℝ, ConvexOn ℝ (Ici (0 : ℝ)) φ ∧ φ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ φ u) ∧
           EquivNearZero (fun u => M (u ^ (1 / p))) φ) ∧
        (∃ ψ : ℝ → ℝ, ConcaveOn ℝ (Ici (0 : ℝ)) ψ ∧ ψ 0 = 0 ∧ (∀ u, 0 ≤ u → 0 ≤ ψ u) ∧
           EquivNearZero (fun u => M (u ^ (1 / 2 : ℝ))) ψ))) := by
  intro M p hM hp
  constructor
  · rintro ⟨hp_conv, h2_conc⟩
    have hΔ := delta2_of_two_concave hM h2_conc
    rcases quasi_mono_of_p_convex hM hp hp_conv h2_conc with ⟨K₁, u₀, hK₁, hu₀, hmono⟩
    rcases quasi_anti_of_two_concave hM h2_conc with ⟨K₂, v₀, hK₂, hv₀, hanti⟩
    exact ⟨exists_convex_equiv hM hp hK₁ hu₀ hmono hΔ,
      exists_concave_equiv hM hK₂ hv₀ hanti⟩
  · rintro ⟨⟨φ, hφ_conv, hφ_zero, hφ_nn, hφ_eq⟩, ⟨ψ, hψ_conc, hψ_zero, hψ_nn, hψ_eq⟩⟩
    exact ⟨p_convex_of_convex_equiv hM hp hφ_conv hφ_zero hφ_nn hφ_eq,
      two_concave_of_concave_equiv hM hψ_conc hψ_zero hψ_nn hψ_eq⟩

end OMA.P_mo_285706

/-- Main theorem establishing `OMA.S_mo_285706.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_285706.main :=
  OMA.P_mo_285706.main_proof
