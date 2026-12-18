import OMAStatements.S_mo_281240
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.P_mo_281240

open OMA.S_mo_281240

/-! ### 1. Play Generation from Two Strategies -/

private structure PlayPrefix (n : Nat) where
  seq : Fin (n + 1) → ℝ
  pos : ∀ i, 0 < seq i
  dec : ∀ i : Fin n, seq i.succ < seq i.castSucc

private def finSnoc {n : Nat} (f : Fin n → ℝ) (x : ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then f ⟨i.val, h⟩ else x

private theorem finSnoc_last {n : Nat} (f : Fin n → ℝ) (x : ℝ) :
    finSnoc f x (Fin.last n) = x := by
  dsimp only [finSnoc, Fin.last]
  rw [dif_neg (Nat.lt_irrefl n)]

private theorem finSnoc_castSucc {n : Nat} (f : Fin n → ℝ) (x : ℝ) (j : Fin n) :
    finSnoc f x j.castSucc = f j := by
  dsimp only [finSnoc, Fin.castSucc, Fin.castAdd, Fin.castLE]
  rw [dif_pos j.isLt]

private def extendPrefix {n : Nat} (p : PlayPrefix n) (r : ℝ)
    (hrpos : 0 < r) (hrlt : r < p.seq (Fin.last n)) : PlayPrefix (n + 1) where
  seq := finSnoc p.seq r
  pos := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · rw [finSnoc_last]; exact hrpos
    · intro j; rw [finSnoc_castSucc]; exact p.pos j
  dec := fun i => by
    refine Fin.lastCases ?_ ?_ i
    · change finSnoc p.seq r (Fin.last (n + 1)) < finSnoc p.seq r (Fin.castSucc (Fin.last n))
      rw [finSnoc_last, finSnoc_castSucc]
      exact hrlt
    · intro j
      have h1 : (Fin.castSucc j).succ = Fin.castSucc j.succ := rfl
      rw [h1, finSnoc_castSucc, finSnoc_castSucc]
      exact p.dec j

private def pairPrefix (s1 : Strategy1) (s2 : Strategy2) : (k : Nat) → PlayPrefix (2 * k + 1)
  | 0 =>
      let p0 : PlayPrefix 0 :=
        { seq := fun _ => s1.first.1
          pos := fun _ => s1.first.2
          dec := fun i => Fin.elim0 i }
      let m1 := s2.next 0 p0.seq p0.pos p0.dec
      extendPrefix p0 m1.1 m1.2.1 m1.2.2
  | k + 1 =>
      let prev := pairPrefix s1 s2 k
      let m_even := s1.next k prev.seq prev.pos prev.dec
      let mid := extendPrefix prev m_even.1 m_even.2.1 m_even.2.2
      let m_odd := s2.next (k + 1) mid.seq mid.pos mid.dec
      extendPrefix mid m_odd.1 m_odd.2.1 m_odd.2.2

private theorem pairPrefix_succ_eq (s1 : Strategy1) (s2 : Strategy2) (k : Nat)
    (m : Nat) (hm : m < 2 * k + 2) :
    (pairPrefix s1 s2 (k + 1)).seq ⟨m, by omega⟩ = (pairPrefix s1 s2 k).seq ⟨m, hm⟩ := by
  dsimp only [pairPrefix, extendPrefix]
  have h1 : (⟨m, by omega⟩ : Fin (2 * (k + 1) + 2)) =
      Fin.castSucc (Fin.castSucc (⟨m, hm⟩ : Fin (2 * k + 2))) := Fin.ext rfl
  rw [h1, finSnoc_castSucc, finSnoc_castSucc]

private theorem pairPrefix_agree_le (s1 : Strategy1) (s2 : Strategy2) :
    ∀ (k1 k2 : Nat) (_hle : k1 ≤ k2) (m : Nat) (h1 : m < 2 * k1 + 2),
      (pairPrefix s1 s2 k2).seq ⟨m, by omega⟩ = (pairPrefix s1 s2 k1).seq ⟨m, h1⟩ := by
  intro k1 k2 hle
  induction k2 with
  | zero =>
    have hk : k1 = 0 := Nat.eq_zero_of_le_zero hle
    subst hk
    intro _ _; rfl
  | succ k2 ih =>
    intro m h1
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      subst heq; rfl
    | inr hlt =>
      have hle' : k1 ≤ k2 := Nat.le_of_lt_succ hlt
      rw [pairPrefix_succ_eq s1 s2 k2 m (by omega)]
      exact ih hle' m h1

private theorem pairPrefix_agree (s1 : Strategy1) (s2 : Strategy2)
    (k1 k2 m : Nat) (h1 : m < 2 * k1 + 2) (h2 : m < 2 * k2 + 2) :
    (pairPrefix s1 s2 k1).seq ⟨m, h1⟩ = (pairPrefix s1 s2 k2).seq ⟨m, h2⟩ := by
  cases Nat.le_total k1 k2 with
  | inl h => exact (pairPrefix_agree_le s1 s2 k1 k2 h m h1).symm
  | inr h => exact pairPrefix_agree_le s1 s2 k2 k1 h m h2

private def playOf (s1 : Strategy1) (s2 : Strategy2) (n : Nat) : ℝ :=
  (pairPrefix s1 s2 n).seq ⟨n, by omega⟩

private theorem playOf_eq_prefix (s1 : Strategy1) (s2 : Strategy2)
    (k m : Nat) (hm : m < 2 * k + 2) :
    playOf s1 s2 m = (pairPrefix s1 s2 k).seq ⟨m, hm⟩ :=
  pairPrefix_agree s1 s2 m k m (by omega) hm

private theorem playOf_legal (s1 : Strategy1) (s2 : Strategy2) :
    IsLegalPlay (playOf s1 s2) := by
  constructor
  · intro n
    exact (pairPrefix s1 s2 n).pos ⟨n, by omega⟩
  · intro n
    rw [playOf_eq_prefix s1 s2 (n + 1) (n + 1) (by omega),
        playOf_eq_prefix s1 s2 (n + 1) n (by omega)]
    exact (pairPrefix s1 s2 (n + 1)).dec ⟨n, by omega⟩

private theorem playOf_follows (s1 : Strategy1) (s2 : Strategy2) :
    FollowsS1 s1 (playOf s1 s2) (playOf_legal s1 s2) ∧
    FollowsS2 s2 (playOf s1 s2) (playOf_legal s1 s2) := by
  constructor
  · constructor
    · change (pairPrefix s1 s2 0).seq ⟨0, by omega⟩ = s1.first.1
      dsimp only [pairPrefix, extendPrefix]
      have h0 : (⟨0, by omega⟩ : Fin 2) = Fin.castSucc (0 : Fin 1) := Fin.ext rfl
      rw [h0, finSnoc_castSucc]
    · intro k
      rw [playOf_eq_prefix s1 s2 (k + 1) (2 * k + 2) (by omega)]
      have hseq : (fun i : Fin (2 * k + 2) => playOf s1 s2 i.val) = (pairPrefix s1 s2 k).seq := by
        funext i; exact playOf_eq_prefix s1 s2 k i.val i.isLt
      have hsub : (pairPrefix s1 s2 (k + 1)).seq ⟨2 * k + 2, by omega⟩ =
          (s1.next k (pairPrefix s1 s2 k).seq (pairPrefix s1 s2 k).pos (pairPrefix s1 s2 k).dec).1 := by
        dsimp only [pairPrefix, extendPrefix]
        have h1 : (⟨2 * k + 2, by omega⟩ : Fin (2 * (k + 1) + 2)) =
            Fin.castSucc (Fin.last (2 * k + 2)) := Fin.ext rfl
        rw [h1, finSnoc_castSucc, finSnoc_last]
      rw [hsub]
      have hcongr : ∀ (f g : Fin (2 * k + 2) → ℝ) (hf : f = g)
          (hp1 : ∀ i, 0 < f i) (hd1 : ∀ i : Fin (2 * k + 1), f i.succ < f i.castSucc)
          (hp2 : ∀ i, 0 < g i) (hd2 : ∀ i : Fin (2 * k + 1), g i.succ < g i.castSucc),
          (s1.next k f hp1 hd1).1 = (s1.next k g hp2 hd2).1 := by
        intro f g hf; subst hf; intro _ _ _ _; rfl
      exact hcongr _ _ hseq.symm _ _ _ _
  · intro k
    cases k with
    | zero =>
      rw [playOf_eq_prefix s1 s2 0 1 (by omega)]
      have hseq : (fun i : Fin 1 => playOf s1 s2 i.val) = (fun _ : Fin 1 => s1.first.1) := by
        funext i
        have hi : i.val = 0 := by omega
        rw [hi]
        change (pairPrefix s1 s2 0).seq ⟨0, by omega⟩ = s1.first.1
        dsimp only [pairPrefix, extendPrefix]
        have h0 : (⟨0, by omega⟩ : Fin 2) = Fin.castSucc (0 : Fin 1) := Fin.ext rfl
        rw [h0, finSnoc_castSucc]
      have hsub : (pairPrefix s1 s2 0).seq ⟨1, by omega⟩ =
          (s2.next 0 (fun _ => s1.first.1) (fun _ => s1.first.2) (fun i => Fin.elim0 i)).1 := by
        dsimp only [pairPrefix, extendPrefix]
        have h1 : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := Fin.ext rfl
        rw [h1, finSnoc_last]
      rw [hsub]
      have hcongr : ∀ (f g : Fin 1 → ℝ) (hf : f = g)
          (hp1 : ∀ i, 0 < f i) (hd1 : ∀ i : Fin 0, f i.succ < f i.castSucc)
          (hp2 : ∀ i, 0 < g i) (hd2 : ∀ i : Fin 0, g i.succ < g i.castSucc),
          (s2.next 0 f hp1 hd1).1 = (s2.next 0 g hp2 hd2).1 := by
        intro f g hf; subst hf; intro _ _ _ _; rfl
      exact hcongr _ _ hseq.symm _ _ _ _
    | succ k =>
      rw [playOf_eq_prefix s1 s2 (k + 1) (2 * (k + 1) + 1) (by omega)]
      let prev := pairPrefix s1 s2 k
      let m_even := s1.next k prev.seq prev.pos prev.dec
      let mid := extendPrefix prev m_even.1 m_even.2.1 m_even.2.2
      have hseq : (fun i : Fin (2 * (k + 1) + 1) => playOf s1 s2 i.val) = mid.seq := by
        funext i
        rw [playOf_eq_prefix s1 s2 (k + 1) i.val (by omega)]
        dsimp only [pairPrefix, extendPrefix]
        have hi : (⟨i.val, by omega⟩ : Fin (2 * (k + 1) + 2)) = Fin.castSucc i := Fin.ext rfl
        rw [hi, finSnoc_castSucc]
        rfl
      have hsub : (pairPrefix s1 s2 (k + 1)).seq ⟨2 * (k + 1) + 1, by omega⟩ =
          (s2.next (k + 1) mid.seq mid.pos mid.dec).1 := by
        dsimp only [pairPrefix, extendPrefix]
        have h1 : (⟨2 * (k + 1) + 1, by omega⟩ : Fin (2 * (k + 1) + 2)) =
            Fin.last (2 * (k + 1) + 1) := Fin.ext rfl
        rw [h1, finSnoc_last]
        rfl
      rw [hsub]
      have hcongr : ∀ (f g : Fin (2 * (k + 1) + 1) → ℝ) (hf : f = g)
          (hp1 : ∀ i, 0 < f i) (hd1 : ∀ i : Fin (2 * (k + 1)), f i.succ < f i.castSucc)
          (hp2 : ∀ i, 0 < g i) (hd2 : ∀ i : Fin (2 * (k + 1)), g i.succ < g i.castSucc),
          (s2.next (k + 1) f hp1 hd1).1 = (s2.next (k + 1) g hp2 hd2).1 := by
        intro f g hf; subst hf; intro _ _ _ _; rfl
      exact hcongr _ _ hseq.symm _ _ _ _

/-! ### 2. Partial Sums, Series Bounds, and Monotone Convergence -/

private theorem partialSum_lt_succ {x : Nat → ℝ} (hpos : ∀ n, 0 < x n) (n : Nat) :
    partialSum x n < partialSum x (n + 1) := by
  dsimp only [partialSum]
  linarith [hpos n]

private theorem partialSum_mono {x : Nat → ℝ} (hpos : ∀ n, 0 < x n) {m n : Nat} (hmn : m ≤ n) :
    partialSum x m ≤ partialSum x n := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm; exact le_refl _
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hmn with
    | inl heq => subst heq; exact le_refl _
    | inr hlt =>
      exact le_trans (ih (Nat.le_of_lt_succ hlt)) (le_of_lt (partialSum_lt_succ hpos n))

private theorem partialSum_le_of_hasSeriesSum {x : Nat → ℝ} (hpos : ∀ n, 0 < x n)
    {s : ℝ} (hs : HasSeriesSum x s) (n : Nat) :
    partialSum x n ≤ s := by
  by_contra hlt
  have hlt : s < partialSum x n := not_le.mp hlt
  rcases hs (partialSum x n - s) (by linarith) with ⟨N, hN⟩
  have hge := partialSum_mono hpos (Nat.le_max_left n N)
  have hlt2 := hN (Nat.max n N) (Nat.le_max_right n N)
  rw [abs_of_nonneg (by linarith)] at hlt2
  linarith

private theorem partialSum_lt_of_hasSeriesSum {x : Nat → ℝ} (hpos : ∀ n, 0 < x n)
    {s : ℝ} (hs : HasSeriesSum x s) (n : Nat) :
    partialSum x n < s :=
  lt_of_lt_of_le (partialSum_lt_succ hpos n) (partialSum_le_of_hasSeriesSum hpos hs (n + 1))

private theorem hasSeriesSum_le_of_bdd {x : Nat → ℝ} {s B : ℝ}
    (hs : HasSeriesSum x s) (hB : ∀ n, partialSum x n ≤ B) : s ≤ B := by
  by_contra hlt
  have hlt : B < s := not_le.mp hlt
  rcases hs (s - B) (by linarith) with ⟨N, hN⟩
  have h1 := hN N (le_refl N)
  have h2 := hB N
  rw [abs_of_nonpos (by linarith)] at h1
  linarith

private theorem hasSeriesSum_of_bddAbove {x : Nat → ℝ} (hpos : ∀ n, 0 < x n)
    {B : ℝ} (hB : ∀ n, partialSum x n ≤ B) :
    ∃ s : ℝ, HasSeriesSum x s ∧ s ≤ B := by
  let S : Set ℝ := Set.range (partialSum x)
  have hne : S.Nonempty := ⟨0, 0, rfl⟩
  have hbdd : BddAbove S := ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
  rcases Real.exists_isLUB hne hbdd with ⟨s, hs_lub⟩
  refine ⟨s, ?_, hs_lub.2 (by rintro _ ⟨n, rfl⟩; exact hB n)⟩
  intro ε hε
  have hnotub : ¬ (s - ε ∈ upperBounds S) := fun hub => by
    have hle := hs_lub.2 hub
    linarith
  have hex : ∃ y ∈ S, s - ε < y := by
    by_contra hall
    apply hnotub
    intro y hy
    by_contra hlt
    exact hall ⟨y, hy, not_le.mp hlt⟩
  rcases hex with ⟨y, ⟨N, rfl⟩, hlt⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 : partialSum x N ≤ partialSum x n := partialSum_mono hpos hn
  have h2 : partialSum x n ≤ s := hs_lub.1 ⟨n, rfl⟩
  rw [abs_of_nonpos (by linarith)]
  linarith

private theorem partialSum_scale (c : ℝ) (x : Nat → ℝ) (n : Nat) :
    partialSum (fun k => c * x k) n = c * partialSum x n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    dsimp only [partialSum]
    rw [ih, mul_add]

private theorem hasSeriesSum_scale {c : ℝ} (hc : 0 < c) {x : Nat → ℝ} {s : ℝ}
    (hs : HasSeriesSum x s) : HasSeriesSum (fun k => c * x k) (c * s) := by
  intro ε hε
  rcases hs (ε / c) (div_pos hε hc) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [partialSum_scale, ← mul_sub, abs_mul, abs_of_pos hc]
  have h1 := hN n hn
  have h2 := mul_lt_mul_of_pos_left h1 hc
  rwa [mul_div_cancel₀ ε (ne_of_gt hc)] at h2

/-! ### 3. Part 1: Foundations & Positive Scaling Invariance -/

private theorem mutual_excl (A : ℝ → Prop) : ¬ (Player1Wins A ∧ Player2Wins A) := by
  rintro ⟨⟨s1, h1⟩, ⟨s2, h2⟩⟩
  rcases playOf_follows s1 s2 with ⟨hf1, hf2⟩
  rcases h1 (playOf s1 s2) (playOf_legal s1 s2) hf1 with ⟨s, hs, hAs⟩
  exact h2 (playOf s1 s2) (playOf_legal s1 s2) hf2 s hs hAs

private theorem mono_wins (A B : ℝ → Prop) (hAB : ∀ r : ℝ, A r → B r) :
    (Player1Wins A → Player1Wins B) ∧ (Player2Wins B → Player2Wins A) :=
  ⟨fun ⟨s1, h1⟩ => ⟨s1, fun x hleg hf =>
      let ⟨s, hs, hAs⟩ := h1 x hleg hf
      ⟨s, hs, hAB s hAs⟩⟩,
   fun ⟨s2, h2⟩ => ⟨s2, fun x hleg hf s hs hAs =>
      h2 x hleg hf s hs (hAB s hAs)⟩⟩

private theorem p1_wins_pos_witness (A : ℝ → Prop) (h : Player1Wins A) :
    ∃ r : ℝ, 0 < r ∧ A r := by
  rcases h with ⟨s1, h1⟩
  let s2 : Strategy2 :=
    { next := fun k h hp _ =>
        ⟨h (Fin.last (2 * k)) / 2, half_pos (hp _), half_lt_self (hp _)⟩ }
  rcases playOf_follows s1 s2 with ⟨hf1, _⟩
  rcases h1 (playOf s1 s2) (playOf_legal s1 s2) hf1 with ⟨s, hs, hAs⟩
  have hpos : 0 < s := by
    have hlt := partialSum_lt_of_hasSeriesSum (playOf_legal s1 s2).1 hs 0
    simpa [partialSum] using hlt
  exact ⟨s, hpos, hAs⟩

private noncomputable def scaleS1 (c : ℝ) (hc : 0 < c) (s1 : Strategy1) : Strategy1 where
  first := ⟨c * s1.first.1, mul_pos hc s1.first.2⟩
  next := fun k h hp hd =>
    let res := s1.next k (fun i => h i / c)
      (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hd i) hc)
    ⟨c * res.1, mul_pos hc res.2.1, by
      have hlt := mul_lt_mul_of_pos_left res.2.2 hc
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at hlt⟩

private noncomputable def scaleS2 (c : ℝ) (hc : 0 < c) (s2 : Strategy2) : Strategy2 where
  next := fun k h hp hd =>
    let res := s2.next k (fun i => h i / c)
      (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hd i) hc)
    ⟨c * res.1, mul_pos hc res.2.1, by
      have hlt := mul_lt_mul_of_pos_left res.2.2 hc
      rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at hlt⟩

private theorem scaling_invariance_dir {c : ℝ} (hc : 0 < c) (A : ℝ → Prop) :
    (Player1Wins A → Player1Wins (fun r => A (r / c))) ∧
    (Player2Wins A → Player2Wins (fun r => A (r / c))) := by
  constructor
  · rintro ⟨s1, h1⟩
    refine ⟨scaleS1 c hc s1, fun x hleg hf => ?_⟩
    let y : Nat → ℝ := fun n => x n / c
    have hy_leg : IsLegalPlay y :=
      ⟨fun n => div_pos (hleg.1 n) hc, fun n => div_lt_div_of_pos_right (hleg.2 n) hc⟩
    have hy_f : FollowsS1 s1 y hy_leg := by
      constructor
      · dsimp only [y]; rw [hf.1]; exact mul_div_cancel_left₀ _ (ne_of_gt hc)
      · intro k
        dsimp only [y]
        rw [hf.2 k]
        exact mul_div_cancel_left₀ _ (ne_of_gt hc)
    rcases h1 y hy_leg hy_f with ⟨s, hs, hAs⟩
    have hx_eq : (fun n => c * y n) = x := funext fun n => mul_div_cancel₀ (x n) (ne_of_gt hc)
    have hxs : HasSeriesSum x (c * s) := by
      rw [← hx_eq]; exact hasSeriesSum_scale hc hs
    refine ⟨c * s, hxs, ?_⟩
    show A (c * s / c)
    rwa [mul_div_cancel_left₀ _ (ne_of_gt hc)]
  · rintro ⟨s2, h2⟩
    refine ⟨scaleS2 c hc s2, fun x hleg hf s hs hAs => ?_⟩
    let y : Nat → ℝ := fun n => x n / c
    have hy_leg : IsLegalPlay y :=
      ⟨fun n => div_pos (hleg.1 n) hc, fun n => div_lt_div_of_pos_right (hleg.2 n) hc⟩
    have hy_f : FollowsS2 s2 y hy_leg := fun k => by
      dsimp only [y]
      rw [hf k]
      exact mul_div_cancel_left₀ _ (ne_of_gt hc)
    have hy_eq : (fun n => c⁻¹ * x n) = y := funext fun n => by
      dsimp only [y]; rw [div_eq_inv_mul]
    have hys : HasSeriesSum y (s / c) := by
      rw [← hy_eq, div_eq_inv_mul]
      exact hasSeriesSum_scale (inv_pos.mpr hc) hs
    exact h2 y hy_leg hy_f (s / c) hys hAs

private theorem scaling_invariance (c : ℝ) (hc : 0 < c) (A : ℝ → Prop) :
    (Player1Wins (fun r => A (r / c)) ↔ Player1Wins A) ∧
    (Player2Wins (fun r => A (r / c)) ↔ Player2Wins A) := by
  have h1 := scaling_invariance_dir hc A
  have h2 := scaling_invariance_dir (inv_pos.mpr hc) (fun r => A (r / c))
  have heq : (fun r => A (r / c⁻¹ / c)) = A := funext fun r => by
    rw [div_inv_eq_mul, mul_div_cancel_right₀ _ (ne_of_gt hc)]
  rw [heq] at h2
  exact ⟨⟨h2.1, h1.1⟩, ⟨h2.2, h1.2⟩⟩

/-! ### 4. Part 2: Exact Open-Interval Dichotomy & Positive Rays -/

private theorem p1_wins_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h2ab : 2 * a ≤ b) :
    Player1Wins (fun r => a < r ∧ r < b) := by
  let x0 : ℝ := if 0 < a then a else b / 2
  have hx0_pos : 0 < x0 := by
    dsimp only [x0]; split_ifs with h
    · exact h
    · exact half_pos (lt_of_le_of_lt ha hab)
  have hx0_ge : a ≤ x0 := by
    dsimp only [x0]; split_ifs with h
    · exact le_refl a
    · have ha0 : a = 0 := le_antisymm (not_lt.mp h) ha
      rw [ha0]; exact le_of_lt (half_pos (lt_of_le_of_lt ha hab))
  have hx0_2le : 2 * x0 ≤ b := by
    dsimp only [x0]; split_ifs with h
    · exact h2ab
    · linarith
  let s1 : Strategy1 :=
    { first := ⟨x0, hx0_pos⟩
      next := fun k h hp hd =>
        let last := h (Fin.last (2 * k + 1))
        let δ := b - (h ⟨0, by omega⟩ + h ⟨1, by omega⟩)
        let step := if 0 < δ then min (last / 2) (δ / (4 : ℝ) ^ (k + 1)) else last / 2
        ⟨step, by
          dsimp only [step]; split_ifs with hδ
          · exact lt_min (half_pos (hp _)) (div_pos hδ (pow_pos (by norm_num) _))
          · exact half_pos (hp _),
         by
          dsimp only [step]; split_ifs with hδ
          · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hp _))
          · exact half_lt_self (hp _)⟩ }
  refine ⟨s1, fun x hleg hf => ?_⟩
  have hx0 : x 0 = x0 := hf.1
  have hx1_lt : x 1 < x 0 := hleg.2 0
  have hδ : 0 < b - (x 0 + x 1) := by linarith
  let δ := b - (x 0 + x 1)
  have hstep_le : ∀ k : Nat, x (2 * k + 2) ≤ δ / (4 : ℝ) ^ (k + 1) := by
    intro k
    rw [hf.2 k]
    dsimp only [s1]
    rw [if_pos hδ]
    exact min_le_right _ _
  have hbound_even : ∀ k : Nat,
      partialSum x (2 * k + 2) ≤ x 0 + x 1 + δ * (2 / 3) * (1 - 1 / (4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      simp [partialSum]
    | succ k ih =>
      have hsum : partialSum x (2 * (k + 1) + 2) =
          partialSum x (2 * k + 2) + x (2 * k + 2) + x (2 * k + 3) := by
        have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
        rw [heq]; dsimp only [partialSum]
      rw [hsum]
      have h1 : x (2 * k + 2) ≤ δ / (4 : ℝ) ^ (k + 1) := hstep_le k
      have h2 : x (2 * k + 3) < x (2 * k + 2) := hleg.2 (2 * k + 2)
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := pow_pos (by norm_num) k
      have halg : δ * (2 / 3) * (1 - 1 / (4 : ℝ) ^ k) +
          2 * (δ / (4 : ℝ) ^ (k + 1)) =
          δ * (2 / 3) * (1 - 1 / (4 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]; field_simp; ring
      linarith
  have hB : ∀ n : Nat, partialSum x n ≤ x 0 + x 1 + δ * (2 / 3) := by
    intro n
    have h1 := partialSum_mono hleg.1 (show n ≤ 2 * n + 2 by omega)
    have h2 := hbound_even n
    have h3 : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ n := div_nonneg (by norm_num) (le_of_lt (pow_pos (by norm_num) n))
    have h4 : δ * (2 / 3) * (1 - 1 / (4 : ℝ) ^ n) ≤ δ * (2 / 3) := by nlinarith
    linarith
  rcases hasSeriesSum_of_bddAbove hleg.1 hB with ⟨s, hs, hsB⟩
  refine ⟨s, hs, ?_, ?_⟩
  · have hlt := partialSum_lt_of_hasSeriesSum hleg.1 hs 1
    dsimp only [partialSum] at hlt
    linarith
  · linarith

private theorem tail_decay_bound {x : Nat → ℝ} (hleg : IsLegalPlay x) {ε : ℝ} (hε : 0 < ε)
    (hx1 : x 1 ≤ ε / 4) (hrec : ∀ k : Nat, x (2 * k + 3) = x (2 * k + 2) / 4) :
    ∀ n : Nat, partialSum x n ≤ x 0 + ε * (2 / 3) := by
  have hodd : ∀ k : Nat, x (2 * k + 1) ≤ (ε / 4) / (4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simpa using hx1
    | succ k ih =>
      have h1 : x (2 * k + 2) < x (2 * k + 1) := hleg.2 (2 * k + 1)
      have h2 : x (2 * (k + 1) + 1) = x (2 * k + 2) / 4 := hrec k
      rw [h2, pow_succ, ← div_div]
      linarith
  have hbound : ∀ k : Nat,
      partialSum x (2 * k + 1) ≤ x 0 + ε * (2 / 3) * (1 - 1 / (4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp [partialSum]
    | succ k ih =>
      have hsum : partialSum x (2 * (k + 1) + 1) =
          partialSum x (2 * k + 1) + x (2 * k + 1) + x (2 * k + 2) := by
        have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        rw [heq]; dsimp only [partialSum]
      rw [hsum]
      have h1 : x (2 * k + 1) ≤ (ε / 4) / (4 : ℝ) ^ k := hodd k
      have h2 : x (2 * k + 2) < x (2 * k + 1) := hleg.2 (2 * k + 1)
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := pow_pos (by norm_num) k
      have halg : ε * (2 / 3) * (1 - 1 / (4 : ℝ) ^ k) +
          2 * ((ε / 4) / (4 : ℝ) ^ k) =
          ε * (2 / 3) * (1 - 1 / (4 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]; field_simp; ring
      linarith
  intro n
  have h1 := partialSum_mono hleg.1 (show n ≤ 2 * n + 1 by omega)
  have h2 := hbound n
  have h3 : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ n := div_nonneg (by norm_num) (le_of_lt (pow_pos (by norm_num) n))
  have h4 : ε * (2 / 3) * (1 - 1 / (4 : ℝ) ^ n) ≤ ε * (2 / 3) := by nlinarith
  linarith

private theorem p2_wins_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h2ab : b < 2 * a) :
    Player2Wins (fun r => a < r ∧ r < b) := by
  let s2 : Strategy2 :=
    { next := fun k =>
        match k with
        | 0 => fun h hp _ =>
            let x0 := h ⟨0, by omega⟩
            let move :=
              if b ≤ x0 then x0 / 2
              else if b / 2 < x0 then b / 2
              else min (x0 / 2) ((a - x0) / 4)
            ⟨move, by
              dsimp only [move]
              split_ifs with h1 h2
              · exact half_pos (hp _)
              · exact half_pos (lt_of_le_of_lt ha hab)
              · exact lt_min (half_pos (hp _)) (by linarith),
             by
              dsimp only [move]
              split_ifs with h1 h2
              · exact half_lt_self (hp _)
              · exact h2
              · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hp _))⟩
        | k' + 1 => fun h hp _ =>
            let last := h (Fin.last (2 * (k' + 1)))
            ⟨last / 4, by linarith [hp (Fin.last (2 * (k' + 1)))],
             by linarith [hp (Fin.last (2 * (k' + 1)))]⟩ }
  refine ⟨s2, fun x hleg hf s hs ⟨hsa, hsb⟩ => ?_⟩
  by_cases h1 : b ≤ x 0
  · have hlt := partialSum_lt_of_hasSeriesSum hleg.1 hs 1
    dsimp only [partialSum] at hlt
    linarith
  · by_cases h2 : b / 2 < x 0
    · have hx1 : x 1 = b / 2 := by
        have hm := hf 0
        dsimp only [s2] at hm
        rw [if_neg h1, if_pos h2] at hm
        exact hm
      have hlt := partialSum_lt_of_hasSeriesSum hleg.1 hs 2
      dsimp only [partialSum] at hlt
      linarith
    · have hax : 0 < a - x 0 := by linarith
      have hx1 : x 1 ≤ (a - x 0) / 4 := by
        have hm := hf 0
        dsimp only [s2] at hm
        rw [if_neg h1, if_neg h2] at hm
        rw [hm]
        exact min_le_right _ _
      have hrec : ∀ k : Nat, x (2 * k + 3) = x (2 * k + 2) / 4 := fun k => hf (k + 1)
      have hB := tail_decay_bound hleg hax hx1 hrec
      have hsle := hasSeriesSum_le_of_bdd hs hB
      linarith

private theorem open_interval_dichotomy (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    (Player1Wins (fun r => a < r ∧ r < b) ↔ 2 * a ≤ b) ∧
    (Player2Wins (fun r => a < r ∧ r < b) ↔ b < 2 * a) := by
  constructor
  · constructor
    · intro h1
      by_contra hlt
      exact mutual_excl _ ⟨h1, p2_wins_interval ha hab (not_le.mp hlt)⟩
    · exact p1_wins_interval ha hab
  · constructor
    · intro h2
      by_contra hle
      exact mutual_excl _ ⟨p1_wins_interval ha hab (not_lt.mp hle), h2⟩
    · exact p2_wins_interval ha hab

private theorem p1_wins_ray (a : ℝ) (ha : 0 ≤ a) : Player1Wins (fun r => a < r) :=
  (mono_wins (fun r => a < r ∧ r < 2 * a + 1) (fun r => a < r) (fun _ h => h.1)).1
    (p1_wins_interval ha (by linarith) (by linarith))

/-! ### 5. Part 3: Every Finite Set Is Won by Player II -/

private noncomputable def minGapAbove : List ℝ → ℝ → ℝ
  | [], _ => 1
  | r :: rs, x0 =>
      let rest := minGapAbove rs x0
      if x0 < r then min (r - x0) rest else rest

private theorem minGapAbove_pos : ∀ (F : List ℝ) (x0 : ℝ), 0 < minGapAbove F x0
  | [], _ => by norm_num [minGapAbove]
  | r :: rs, x0 => by
      dsimp only [minGapAbove]
      split_ifs with h
      · exact lt_min (by linarith) (minGapAbove_pos rs x0)
      · exact minGapAbove_pos rs x0

private theorem minGapAbove_le : ∀ (F : List ℝ) (x0 r : ℝ),
    r ∈ F → x0 < r → minGapAbove F x0 ≤ r - x0
  | [], _, _, h, _ => False.elim (List.not_mem_nil h)
  | a :: rs, x0, r, hmem, hlt => by
      dsimp only [minGapAbove]
      rcases List.mem_cons.mp hmem with rfl | hrs
      · rw [if_pos hlt]; exact min_le_left _ _
      · split_ifs with ha
        · exact le_trans (min_le_right _ _) (minGapAbove_le rs x0 r hrs hlt)
        · exact minGapAbove_le rs x0 r hrs hlt

private theorem p2_wins_finite (F : List ℝ) : Player2Wins (fun r => r ∈ F) := by
  let s2 : Strategy2 :=
    { next := fun k =>
        match k with
        | 0 => fun h hp _ =>
            let x0 := h ⟨0, by omega⟩
            let ε := minGapAbove F x0
            ⟨min (x0 / 2) (ε / 4),
             lt_min (half_pos (hp _)) (by linarith [minGapAbove_pos F x0]),
             lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hp _))⟩
        | k' + 1 => fun h hp _ =>
            let last := h (Fin.last (2 * (k' + 1)))
            ⟨last / 4, by linarith [hp (Fin.last (2 * (k' + 1)))],
             by linarith [hp (Fin.last (2 * (k' + 1)))]⟩ }
  refine ⟨s2, fun x hleg hf s hs hsF => ?_⟩
  let ε := minGapAbove F (x 0)
  have hε : 0 < ε := minGapAbove_pos F (x 0)
  have hx1 : x 1 ≤ ε / 4 := by
    have hm := hf 0
    dsimp only [s2] at hm
    rw [hm]
    exact min_le_right _ _
  have hrec : ∀ k : Nat, x (2 * k + 3) = x (2 * k + 2) / 4 := fun k => hf (k + 1)
  have hB := tail_decay_bound hleg hε hx1 hrec
  have hsle := hasSeriesSum_le_of_bdd hs hB
  have hslt : x 0 < s := by
    have h1 := partialSum_lt_of_hasSeriesSum hleg.1 hs 1
    dsimp only [partialSum] at h1
    linarith
  have hgap := minGapAbove_le F (x 0) s hsF hslt
  linarith

/-! ### 6. Part 4: Structural Non-Regularity of $\Game_{\mathrm{Ban}}$ -/

private theorem non_filter_non_prime_non_trans :
    (∃ A B : ℝ → Prop, Player1Wins A ∧ Player1Wins B ∧ Player2Wins (fun r => A r ∧ B r)) ∧
    (∃ A B : ℝ → Prop, Player2Wins A ∧ Player2Wins B ∧ Player1Wins (fun r => A r ∨ B r)) ∧
    (∃ (A : ℝ → Prop) (t : ℝ), Player1Wins A ∧ Player2Wins (fun r => A (r - t))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun r => 0 < r ∧ r < 3, fun r => 2 < r ∧ r < 6,
      p1_wins_interval (by norm_num) (by norm_num) (by norm_num),
      p1_wins_interval (by norm_num) (by norm_num) (by norm_num), ?_⟩
    exact (mono_wins (fun r => (0 < r ∧ r < 3) ∧ (2 < r ∧ r < 6)) (fun r => 2 < r ∧ r < 3)
      (fun _ ⟨⟨_, h3⟩, ⟨h2, _⟩⟩ => ⟨h2, h3⟩)).2
      (p2_wins_interval (by norm_num) (by norm_num) (by norm_num))
  · refine ⟨fun r => 2 < r ∧ r < 7 / 2, fun r => 3 < r ∧ r < 5,
      p2_wins_interval (by norm_num) (by norm_num) (by norm_num),
      p2_wins_interval (by norm_num) (by norm_num) (by norm_num), ?_⟩
    exact (mono_wins (fun r => 2 < r ∧ r < 5) (fun r => (2 < r ∧ r < 7 / 2) ∨ (3 < r ∧ r < 5))
      (fun r ⟨h2, h5⟩ => by
        by_cases h : r < 7 / 2
        · exact Or.inl ⟨h2, h⟩
        · exact Or.inr ⟨by linarith, h5⟩)).1
      (p1_wins_interval (by norm_num) (by norm_num) (by norm_num))
  · refine ⟨fun r => 0 < r ∧ r < 1, 2,
      p1_wins_interval (by norm_num) (by norm_num) (by norm_num), ?_⟩
    exact (mono_wins (fun r => 0 < r - 2 ∧ r - 2 < 1) (fun r => 2 < r ∧ r < 3)
      (fun _ ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)).2
      (p2_wins_interval (by norm_num) (by norm_num) (by norm_num))

end OMA.P_mo_281240

theorem OMA.solution : type_of% @OMA.S_mo_281240.main :=
  ⟨⟨OMA.P_mo_281240.mutual_excl,
    OMA.P_mo_281240.mono_wins,
    OMA.P_mo_281240.p1_wins_pos_witness,
    OMA.P_mo_281240.scaling_invariance⟩,
   ⟨OMA.P_mo_281240.open_interval_dichotomy,
    OMA.P_mo_281240.p1_wins_ray⟩,
   OMA.P_mo_281240.p2_wins_finite,
   OMA.P_mo_281240.non_filter_non_prime_non_trans⟩
