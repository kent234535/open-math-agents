import OMAStatements.S_mo_350085
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proof of MO 350085: Power Operations on Kac Coordinates of Finite-Order Elements in Lie Groups

We prove `OMA.S_mo_350085.main` completely constructively (zero `Classical.choice`):
1. For any `AffineRootDatum`, we unify the affine and finite simple reflections via `extRoot`,
   prove the Cartan diagonal and Kac-mark kernel identities, the exact Kac-coordinate reflection
   formula, involution, Kac-hyperplane sum `1`, and exact barycenter energy drop, and deduce
   termination of greedy alcove reduction on `k • x` by strong induction on `ℕ`.
2. For type `A_{n+1}` (`SU(n + 2)`), we prove `reduceA` maps the zero-sum hyperplane into the
   fundamental alcove within the same `W_aff(A_{n+1})`-orbit, is invariant under `affWeylEquivA`,
   and fixes every element of `inAlcoveA`; uniqueness in the fundamental alcove and all power-map
   laws (`powerA 1`, `powerA 0`, multiplicativity, and `d`-periodicity) follow immediately.
-/

open OMA.S_mo_350085

section Part1General

private lemma bilinear_symm {r : ℕ} (G : Fin r → Fin r → ℚ)
    (hsymm : ∀ p q : Fin r, G p q = G q p) (x y : Fin r → ℚ) :
    bilinear G x y = bilinear G y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hsymm q p]
  ring

private lemma bilinear_sub_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x y z : Fin r → ℚ) :
    bilinear G (fun p => x p - y p) z = bilinear G x z - bilinear G y z := by
  unfold bilinear
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma bilinear_neg_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x y : Fin r → ℚ) :
    bilinear G (fun p => -x p) y = -bilinear G x y := by
  unfold bilinear
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma bilinear_smul_left {r : ℕ} (G : Fin r → Fin r → ℚ) (c : ℚ) (x y : Fin r → ℚ) :
    bilinear G (fun p => c * x p) y = c * bilinear G x y := by
  unfold bilinear
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma bilinear_sum_left {r s : ℕ} (G : Fin r → Fin r → ℚ)
    (f : Fin s → (Fin r → ℚ)) (y : Fin r → ℚ) :
    bilinear G (fun p => ∑ i : Fin s, f i p) y = ∑ i : Fin s, bilinear G (f i) y := by
  unfold bilinear
  have h1 : ∀ p : Fin r, (∑ q : Fin r, G p q * (∑ i : Fin s, f i p) * y q) =
      ∑ i : Fin s, ∑ q : Fin r, G p q * f i p * y q := by
    intro p
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [h1]
  rw [Finset.sum_comm]

private lemma bilinear_zero_left {r : ℕ} (G : Fin r → Fin r → ℚ) (y : Fin r → ℚ) :
    bilinear G 0 y = 0 := by
  unfold bilinear
  simp

private lemma bilinear_nonneg (D : AffineRootDatum) (x : Fin D.rank → ℚ) :
    0 ≤ bilinear D.gram x x := by
  by_cases hx : x = 0
  · subst hx; rw [bilinear_zero_left]
  · exact le_of_lt (D.gram_pos x hx)

private lemma extRoot_ne_zero (D : AffineRootDatum) (j : Fin (D.rank + 1)) :
    extRoot D j ≠ 0 := by
  refine Fin.cases ?_ ?_ j
  · intro h
    apply D.highestRoot_ne_zero
    funext p
    have hp := congrFun h p
    change -highestRoot D p = 0 at hp
    exact neg_eq_zero.mp hp
  · intro k
    exact D.simpleRoot_ne_zero k

private lemma extRoot_norm_pos (D : AffineRootDatum) (j : Fin (D.rank + 1)) :
    0 < bilinear D.gram (extRoot D j) (extRoot D j) :=
  D.gram_pos (extRoot D j) (extRoot_ne_zero D j)

private lemma cartan_spec_ext (D : AffineRootDatum) (j i : Fin (D.rank + 1)) :
    (D.cartan j i : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) =
      2 * bilinear D.gram (extRoot D i) (extRoot D j) :=
  D.cartan_spec j i

private lemma cartan_diag (D : AffineRootDatum) (j : Fin (D.rank + 1)) :
    D.cartan j j = 2 := by
  have hspec := D.cartan_spec j j
  have hpos : bilinear D.gram (extRoot D j) (extRoot D j) ≠ 0 :=
    ne_of_gt (extRoot_norm_pos D j)
  have hq : (D.cartan j j : ℚ) = 2 := by
    apply mul_right_cancel₀ hpos
    exact hspec
  exact_mod_cast hq

private lemma kacMark_cartan_sum (D : AffineRootDatum) (j : Fin (D.rank + 1)) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℤ) * D.cartan j i = 0 := by
  have hpos : bilinear D.gram (extRoot D j) (extRoot D j) ≠ 0 :=
    ne_of_gt (extRoot_norm_pos D j)
  have hq : (∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * (D.cartan j i : ℚ)) *
      bilinear D.gram (extRoot D j) (extRoot D j) = 0 := by
    rw [Finset.sum_mul]
    have hterm : ∀ i : Fin (D.rank + 1),
        (kacMark D i : ℚ) * (D.cartan j i : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) =
        2 * bilinear D.gram (fun p => (kacMark D i : ℚ) * extRoot D i p) (extRoot D j) := by
      intro i
      rw [mul_assoc, cartan_spec_ext D j i, bilinear_smul_left]
      ring
    simp only [hterm, ← Finset.mul_sum, ← bilinear_sum_left]
    have hsum0 : (fun p : Fin D.rank => ∑ i : Fin (D.rank + 1),
        (kacMark D i : ℚ) * extRoot D i p) = 0 := by
      funext p
      rw [Fin.sum_univ_succ]
      change (1 : ℚ) * (-highestRoot D p) +
        ∑ k : Fin D.rank, (D.marks k : ℚ) * D.simpleRoot k p = 0
      change (1 : ℚ) * (-highestRoot D p) + highestRoot D p = 0
      ring
    rw [hsum0, bilinear_zero_left, mul_zero]
  have hq0 : ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * (D.cartan j i : ℚ) = 0 :=
    (mul_eq_zero.mp hq).resolve_right hpos
  exact_mod_cast hq0

private lemma kacCoord_eq (D : AffineRootDatum) (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)) :
    kacCoord D x i = (if i = 0 then (1 : ℚ) else 0) + bilinear D.gram x (extRoot D i) := by
  refine Fin.cases ?_ ?_ i
  · simp only [kacCoord, extRoot, Fin.cases_zero, ↓reduceIte]
    rw [bilinear_symm D.gram D.gram_symm x (fun p => -highestRoot D p), bilinear_neg_left,
      bilinear_symm D.gram D.gram_symm]
    ring
  · intro k
    simp only [kacCoord, extRoot, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, zero_add]

private lemma affineRefl_eq (D : AffineRootDatum) (j : Fin (D.rank + 1))
    (x : Fin D.rank → ℚ) (p : Fin D.rank) :
    affineRefl D j x p = x p - (2 * kacCoord D x j /
      bilinear D.gram (extRoot D j) (extRoot D j)) * extRoot D j p := by
  refine Fin.cases ?_ ?_ j
  · simp only [affineRefl, extRoot, Fin.cases_zero]
    have hnorm : bilinear D.gram (fun q => -highestRoot D q) (fun q => -highestRoot D q) =
        bilinear D.gram (highestRoot D) (highestRoot D) := by
      rw [bilinear_neg_left, bilinear_symm D.gram D.gram_symm, bilinear_neg_left,
        bilinear_symm D.gram D.gram_symm, neg_neg]
    rw [hnorm]
    ring
  · intro k
    simp only [affineRefl, extRoot, Fin.cases_succ]

private lemma kacCoord_affineRefl (D : AffineRootDatum) (j : Fin (D.rank + 1))
    (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)) :
    kacCoord D (affineRefl D j x) i = kacCoord D x i - (D.cartan j i : ℚ) * kacCoord D x j := by
  rw [kacCoord_eq, kacCoord_eq]
  have href : affineRefl D j x = fun p =>
      x p - (2 * kacCoord D x j / bilinear D.gram (extRoot D j) (extRoot D j)) * extRoot D j p :=
    funext (affineRefl_eq D j x)
  rw [href, bilinear_sub_left, bilinear_smul_left]
  have hspec := cartan_spec_ext D j i
  have hpos : bilinear D.gram (extRoot D j) (extRoot D j) ≠ 0 :=
    ne_of_gt (extRoot_norm_pos D j)
  have hbil : bilinear D.gram (extRoot D j) (extRoot D i) =
      (D.cartan j i : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) / 2 := by
    rw [bilinear_symm D.gram D.gram_symm]
    linarith
  rw [hbil]
  field_simp [hpos]
  ring

private lemma affineRefl_involutive (D : AffineRootDatum) (j : Fin (D.rank + 1))
    (x : Fin D.rank → ℚ) :
    affineRefl D j (affineRefl D j x) = x := by
  funext p
  rw [affineRefl_eq, affineRefl_eq, kacCoord_affineRefl, cartan_diag]
  push_cast
  ring

private lemma kacCoord_sum_eq_one (D : AffineRootDatum) (x : Fin D.rank → ℚ) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * kacCoord D x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [kacMark, kacCoord, Fin.cases_zero, Fin.cases_succ, Nat.cast_one, one_mul]
  have hsum : ∑ i : Fin D.rank, (D.marks i : ℚ) * bilinear D.gram x (D.simpleRoot i) =
      bilinear D.gram x (highestRoot D) := by
    rw [bilinear_symm D.gram D.gram_symm]
    unfold highestRoot
    rw [bilinear_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bilinear_smul_left, bilinear_symm D.gram D.gram_symm]
  rw [hsum]
  ring

private lemma kacCoord_barycenter (D : AffineRootDatum) (j : Fin (D.rank + 1)) :
    kacCoord D (alcoveBarycenter D) j = 1 / ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) := by
  set M : ℚ := ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ)
  have hMpos : 0 < M := by
    dsimp only [M]; exact Nat.cast_pos.mpr (by omega)
  have hMne : M ≠ 0 := ne_of_gt hMpos
  have hpair : ∀ k : Fin D.rank,
      bilinear D.gram (alcoveBarycenter D) (D.simpleRoot k) = 1 / M := by
    intro k
    change bilinear D.gram (fun p => (1 / M) * ∑ i : Fin D.rank, D.fundCoweight i p)
      (D.simpleRoot k) = 1 / M
    rw [bilinear_smul_left, bilinear_sum_left]
    simp only [D.dual_pairing, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  refine Fin.cases ?_ ?_ j
  · simp only [kacCoord, Fin.cases_zero]
    have hhr : bilinear D.gram (alcoveBarycenter D) (highestRoot D) =
        ((∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) / M := by
      rw [bilinear_symm D.gram D.gram_symm]
      unfold highestRoot
      rw [bilinear_sum_left]
      have hterm : ∀ i : Fin D.rank,
          bilinear D.gram (fun p => (D.marks i : ℚ) * D.simpleRoot i p) (alcoveBarycenter D) =
          (D.marks i : ℚ) * (1 / M) := by
        intro i
        rw [bilinear_smul_left, bilinear_symm D.gram D.gram_symm, hpair i]
      simp only [hterm, ← Finset.sum_mul, Nat.cast_sum]
      ring
    rw [hhr]
    have hMdef : M = 1 + ((∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) := by
      simp [M]
    field_simp [hMne]
    linarith
  · intro k
    simp only [kacCoord, Fin.cases_succ]
    exact hpair k

private lemma energy_drop (D : AffineRootDatum) (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    bilinear D.gram (affineRefl D j x - alcoveBarycenter D)
        (affineRefl D j x - alcoveBarycenter D) -
      bilinear D.gram (x - alcoveBarycenter D) (x - alcoveBarycenter D) =
      (4 / (((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
        bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D x j := by
  set p := alcoveBarycenter D
  set α := extRoot D j
  set N := bilinear D.gram α α
  have hNne : N ≠ 0 := ne_of_gt (extRoot_norm_pos D j)
  set c : ℚ := 2 * kacCoord D x j / N
  have hdiff : affineRefl D j x - p = fun q => (x - p) q - c * α q := by
    funext q
    change affineRefl D j x q - p q = (x q - p q) - c * α q
    rw [affineRefl_eq]
    ring
  have hxp : bilinear D.gram (x - p) α = kacCoord D x j - kacCoord D p j := by
    change bilinear D.gram (fun q => x q - p q) α = _
    rw [bilinear_sub_left, kacCoord_eq D x j, kacCoord_eq D p j]
    ring
  have hsubR : ∀ u v w : Fin D.rank → ℚ,
      bilinear D.gram u (fun q => v q - w q) = bilinear D.gram u v - bilinear D.gram u w := by
    intro u v w
    rw [bilinear_symm D.gram D.gram_symm, bilinear_sub_left,
      bilinear_symm D.gram D.gram_symm v u, bilinear_symm D.gram D.gram_symm w u]
  have h1 : bilinear D.gram (fun q => (x - p) q - c * α q) (fun q => (x - p) q - c * α q) =
      bilinear D.gram (x - p) (x - p) - 2 * c * bilinear D.gram (x - p) α + c * c * N := by
    rw [bilinear_sub_left, hsubR, hsubR,
      bilinear_symm D.gram D.gram_symm (x - p) (fun q => c * α q),
      bilinear_smul_left, bilinear_symm D.gram D.gram_symm α (x - p),
      bilinear_smul_left, bilinear_symm D.gram D.gram_symm α (fun q => c * α q),
      bilinear_smul_left]
    dsimp only [N]
    ring
  rw [hdiff, h1, hxp, kacCoord_barycenter D j]
  dsimp only [c]
  have hMne : ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNne, hMne]
  ring

private lemma hasOrderDiv_scale (D : AffineRootDatum) (d : ℕ) (x : Fin D.rank → ℚ)
    (hx : hasOrderDiv D d x) (k : ℤ) :
    hasOrderDiv D d (fun p => (k : ℚ) * x p) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · rcases hx 0 with ⟨z, hz⟩
    simp only [kacCoord, Fin.cases_zero] at hz ⊢
    rw [bilinear_smul_left]
    refine ⟨(d : ℤ) * (1 - k) + k * z, ?_⟩
    push_cast
    rw [← hz]
    ring
  · intro m
    rcases hx m.succ with ⟨z, hz⟩
    simp only [kacCoord, Fin.cases_succ] at hz ⊢
    rw [bilinear_smul_left]
    refine ⟨k * z, ?_⟩
    push_cast
    rw [← hz]
    ring

private lemma hasOrderDiv_affineRefl (D : AffineRootDatum) (d : ℕ) (x : Fin D.rank → ℚ)
    (hx : hasOrderDiv D d x) (j : Fin (D.rank + 1)) :
    hasOrderDiv D d (affineRefl D j x) := by
  intro i
  rw [kacCoord_affineRefl]
  rcases hx i with ⟨zi, hzi⟩
  rcases hx j with ⟨zj, hzj⟩
  refine ⟨zi - D.cartan j i * zj, ?_⟩
  push_cast
  rw [← hzi, ← hzj]
  ring

private lemma alcove_reduction_aux (D : AffineRootDatum) (d : ℕ) (hd : 0 < d) :
    let M : ℚ := ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ)
    let Bmax : ℚ := ∑ j : Fin (D.rank + 1), bilinear D.gram (extRoot D j) (extRoot D j)
    let δ : ℚ := 4 / (M * (d : ℚ) * Bmax)
    ∀ (N : ℕ) (y : Fin D.rank → ℚ),
      hasOrderDiv D d y →
      bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D) < (N : ℚ) * δ →
      ∃ w : List (Fin (D.rank + 1)),
        inAlcove D (applyReflWord D w y) ∧ hasOrderDiv D d (applyReflWord D w y) := by
  intro M Bmax δ N
  induction N with
  | zero =>
    intro y _ hlt
    have hnn := bilinear_nonneg D (y - alcoveBarycenter D)
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ N ih =>
    intro y hy hlt
    by_cases halc : inAlcove D y
    · exact ⟨[], halc, hy⟩
    · have hex : ∃ j : Fin (D.rank + 1), kacCoord D y j < 0 := by
        unfold inAlcove at halc
        push Not at halc
        exact halc
      rcases hex with ⟨j, hj⟩
      have hMpos : 0 < M := by
        dsimp only [M]; exact Nat.cast_pos.mpr (by omega)
      have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
      have hnorm_pos : 0 < bilinear D.gram (extRoot D j) (extRoot D j) := extRoot_norm_pos D j
      have hnorm_le : bilinear D.gram (extRoot D j) (extRoot D j) ≤ Bmax :=
        Finset.single_le_sum (fun m _ => le_of_lt (extRoot_norm_pos D m)) (Finset.mem_univ j)
      have hBpos : 0 < Bmax := lt_of_lt_of_le hnorm_pos hnorm_le
      rcases hy j with ⟨z, hz⟩
      have hz_neg : z < 0 := by
        have hmul : (z : ℚ) < 0 := by
          rw [← hz]
          exact mul_neg_of_pos_of_neg hdpos hj
        exact_mod_cast hmul
      have hz_le : z ≤ -1 := Int.le_sub_one_of_lt hz_neg
      have hcoord_le : kacCoord D y j ≤ -(1 / (d : ℚ)) := by
        have h1 : (d : ℚ) * kacCoord D y j ≤ -1 := by
          rw [hz]; exact_mod_cast hz_le
        have h2 : kacCoord D y j * (d : ℚ) ≤ (-1 / (d : ℚ)) * (d : ℚ) := by
          field_simp [ne_of_gt hdpos]
          linarith
        have h3 := le_of_mul_le_mul_right h2 hdpos
        rw [neg_div] at h3
        exact h3
      have hstep : (4 / (M * bilinear D.gram (extRoot D j) (extRoot D j))) *
          kacCoord D y j ≤ -δ := by
        have hcoeff_pos : 0 < 4 / (M * bilinear D.gram (extRoot D j) (extRoot D j)) :=
          div_pos (by norm_num) (mul_pos hMpos hnorm_pos)
        have h1 : (4 / (M * bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D y j ≤
            (4 / (M * bilinear D.gram (extRoot D j) (extRoot D j))) * (-(1 / (d : ℚ))) :=
          mul_le_mul_of_nonneg_left hcoord_le (le_of_lt hcoeff_pos)
        have h2 : δ ≤ 4 / (M * bilinear D.gram (extRoot D j) (extRoot D j)) * (1 / (d : ℚ)) := by
          dsimp only [δ]
          have hden1 : 0 < M * (d : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) :=
            mul_pos (mul_pos hMpos hdpos) hnorm_pos
          have hden2 : M * (d : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) ≤
              M * (d : ℚ) * Bmax :=
            mul_le_mul_of_nonneg_left hnorm_le (le_of_lt (mul_pos hMpos hdpos))
          have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 4) hden1 hden2
          have heq : 4 / (M * bilinear D.gram (extRoot D j) (extRoot D j)) * (1 / (d : ℚ)) =
              4 / (M * (d : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j)) := by
            field_simp [ne_of_gt hMpos, ne_of_gt hdpos, ne_of_gt hnorm_pos]
          rw [heq]
          exact hdiv
        linarith
      have hdrop := energy_drop D j y
      have hlt' : bilinear D.gram (affineRefl D j y - alcoveBarycenter D)
          (affineRefl D j y - alcoveBarycenter D) < (N : ℚ) * δ := by
        push_cast at hlt
        linarith
      rcases ih (affineRefl D j y) (hasOrderDiv_affineRefl D d y hy j) hlt' with ⟨w, hw1, hw2⟩
      exact ⟨j :: w, hw1, hw2⟩

private lemma alcove_reduction_exists (D : AffineRootDatum) (d : ℕ) (hd : 0 < d)
    (x : Fin D.rank → ℚ) (hx : hasOrderDiv D d x) (k : ℤ) :
    ∃ w : List (Fin (D.rank + 1)),
      inAlcove D (applyReflWord D w (fun p => (k : ℚ) * x p)) ∧
      hasOrderDiv D d (applyReflWord D w (fun p => (k : ℚ) * x p)) := by
  let M : ℚ := ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ)
  let Bmax : ℚ := ∑ j : Fin (D.rank + 1), bilinear D.gram (extRoot D j) (extRoot D j)
  let δ : ℚ := 4 / (M * (d : ℚ) * Bmax)
  have hMpos : 0 < M := by dsimp only [M]; exact Nat.cast_pos.mpr (by omega)
  have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hBpos : 0 < Bmax :=
    lt_of_lt_of_le (extRoot_norm_pos D 0)
      (Finset.single_le_sum (fun m _ => le_of_lt (extRoot_norm_pos D m)) (Finset.mem_univ 0))
  have hδpos : 0 < δ := div_pos (by norm_num) (mul_pos (mul_pos hMpos hdpos) hBpos)
  let y : Fin D.rank → ℚ := fun p => (k : ℚ) * x p
  let E : ℚ := bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D)
  let N : ℕ := Nat.floor (E / δ) + 1
  have hlt : E < (N : ℚ) * δ := by
    have h1 : E / δ < (N : ℚ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (E / δ)
    exact (div_lt_iff₀ hδpos).mp h1
  exact alcove_reduction_aux D d hd N y (hasOrderDiv_scale D d x hx k) hlt

end Part1General

section Part2TypeA

private lemma perm_exists_equiv {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
      ∃ σ : Equiv.Perm (Fin l₁.length),
        ∀ i : Fin l₁.length,
          l₁.getD i.val = l₂.getD (σ i).val := by
  intro l₁ l₂ h
  induction h with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    let σ' : Equiv.Perm (Fin (l₁.length + 1)) :=
      { toFun := Fin.cases 0 (fun i => (σ i).succ)
        invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨σ', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact hσ j
  | @swap a b l =>
    let σ : Equiv.Perm (Fin (l.length + 2)) :=
      Equiv.swap ⟨0, Nat.zero_lt_succ _⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    refine ⟨σ, fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      have h0 : σ ⟨0, hk⟩ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ :=
        Equiv.swap_apply_left _ _
      rw [h0]
      rfl
    | 1 =>
      have h1 : σ ⟨1, hk⟩ = ⟨0, Nat.zero_lt_succ _⟩ :=
        Equiv.swap_apply_right _ _
      rw [h1]
      rfl
    | k + 2 =>
      have hne0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ ⟨0, Nat.zero_lt_succ _⟩ := by
        intro heq; cases heq
      have hne1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ := by
        intro heq; cases heq
      have hk2 : σ ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      rw [hk2]
      rfl
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, hσ₁⟩
    rcases ih₂ with ⟨σ₂, hσ₂⟩
    have hlen : l₁.length = l₂.length := h₁₂.length_eq
    let e : Fin l₁.length ≃ Fin l₂.length := finCongr hlen
    let σ : Equiv.Perm (Fin l₁.length) := σ₁.trans (e.trans (σ₂.trans e.symm))
    refine ⟨σ, fun i => ?_⟩
    have h1 := hσ₁ i
    have h2 := hσ₂ (e (σ₁ i))
    have hval1 : (e (σ₁ i)).val = (σ₁ i).val := rfl
    have hval2 : (σ i).val = (σ₂ (e (σ₁ i))).val := rfl
    rw [h1, ← hval1, h2, hval2]

private lemma sum_fract_eq_neg_sum_floor {n : ℕ} (x : Fin (n + 2) → ℚ) (hx : sumZero n x) :
    ∑ i : Fin (n + 2), Int.fract (x i) = (-(∑ i : Fin (n + 2), Int.floor (x i)) : ℤ) := by
  have h1 : ∑ i : Fin (n + 2), Int.fract (x i) =
      ∑ i : Fin (n + 2), (x i - (Int.floor (x i) : ℚ)) := by
    refine Finset.sum_congr rfl fun i _ => rfl
  rw [h1, Finset.sum_sub_distrib, hx, zero_sub]
  push_cast
  rfl

private lemma neg_sum_floor_bounds {n : ℕ} (x : Fin (n + 2) → ℚ) (hx : sumZero n x) :
    0 ≤ -(∑ i : Fin (n + 2), Int.floor (x i)) ∧
    -(∑ i : Fin (n + 2), Int.floor (x i)) < (n + 2 : ℤ) := by
  have hsum := sum_fract_eq_neg_sum_floor x hx
  have h0 : (0 : ℚ) ≤ ∑ i : Fin (n + 2), Int.fract (x i) :=
    Finset.sum_nonneg fun i _ => Int.fract_nonneg (x i)
  have hlt : ∑ i : Fin (n + 2), Int.fract (x i) < ((n + 2 : ℕ) : ℚ) := by
    have hlt1 : ∑ i : Fin (n + 2), Int.fract (x i) < ∑ _i : Fin (n + 2), (1 : ℚ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => Int.fract_lt_one (x i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hlt1
  rw [hsum] at h0 hlt
  constructor
  · exact_mod_cast h0
  · exact_mod_cast hlt

private def cyclicShift (N r : ℕ) (hr : r < N) : Equiv.Perm (Fin N) where
  toFun i :=
    if h : i.val < r then ⟨N - r + i.val, by omega⟩
    else ⟨i.val - r, by omega⟩
  invFun j :=
    if h : j.val < N - r then ⟨j.val + r, by omega⟩
    else ⟨j.val - (N - r), by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < r
    · simp only [h, ↓reduceDIte]
      have h2 : ¬(N - r + i.val < N - r) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h2 : i.val - r < N - r := by omega
      simp only [h2, ↓reduceDIte]
      omega
  right_inv j := by
    apply Fin.ext
    by_cases h : j.val < N - r
    · simp only [h, ↓reduceDIte]
      have h2 : ¬(j.val + r < r) := by omega
      simp only [h2, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceDIte]
      have h2 : j.val - (N - r) < r := by omega
      simp only [h2, ↓reduceDIte]
      omega

private lemma getD_of_lt {α : Type} (l : List α) (d : α) (k : ℕ) (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

private lemma sorted_getD_mono (s : List ℚ) (hpair : s.Pairwise (· ≤ ·))
    {a b : ℕ} (hab : a ≤ b) (hb : b < s.length) :
    s.getD a 0 ≤ s.getD b 0 := by
  have ha : a < s.length := lt_of_le_of_lt hab hb
  rw [getD_of_lt s 0 a ha, getD_of_lt s 0 b hb]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpair a b ha hb hlt

private lemma reduceA_inAlcove_and_equiv (n : ℕ) (x : Fin (n + 2) → ℚ) (hx : sumZero n x) :
    inAlcoveA n (reduceA n x) ∧ affWeylEquivA n x (reduceA n x) := by
  let f : Fin (n + 2) → ℚ := fun i => Int.fract (x i)
  let s : List ℚ := List.insertionSort (· ≤ ·) (List.ofFn f)
  let r : ℕ := (-(∑ i : Fin (n + 2), Int.floor (x i))).toNat
  have hbounds := neg_sum_floor_bounds x hx
  have hr_eq : (r : ℤ) = -(∑ i : Fin (n + 2), Int.floor (x i)) :=
    Int.toNat_of_nonneg hbounds.1
  have hr_lt : r < n + 2 := by omega
  have hperm : s.Perm (List.ofFn f) := List.perm_insertionSort (· ≤ ·) (List.ofFn f)
  have hlen : s.length = n + 2 := by rw [hperm.length_eq, List.length_ofFn]
  have hpair : s.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) (List.ofFn f)
  have hs_mem : ∀ k : ℕ, k < n + 2 → 0 ≤ s.getD k 0 ∧ s.getD k 0 < 1 := by
    intro k hk
    have hks : k < s.length := by rw [hlen]; exact hk
    rw [getD_of_lt s 0 k hks]
    have hmem : s[k] ∈ List.ofFn f := hperm.subset (List.getElem_mem hks)
    rw [List.mem_ofFn] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [← hi]
    exact ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
  let rot : Equiv.Perm (Fin (n + 2)) := cyclicShift (n + 2) r hr_lt
  have hred_eq : ∀ i : Fin (n + 2),
      reduceA n x i = s.getD (rot i).val 0 - (if i.val < r then (1 : ℚ) else 0) := by
    intro i
    change (if i.val < r then s.getD (n + 2 - r + i.val) 0 - 1 else s.getD (i.val - r) 0) = _
    by_cases h : i.val < r
    · simp only [h, ↓reduceIte, rot, cyclicShift, Equiv.coe_fn_mk, ↓reduceDIte]
    · simp only [h, ↓reduceIte, rot, cyclicShift, Equiv.coe_fn_mk, ↓reduceDIte, sub_zero]
  have hperm_eq := perm_exists_equiv hperm
  rcases hperm_eq with ⟨σs, hσs⟩
  let eLen : Fin (n + 2) ≃ Fin s.length := finCongr hlen.symm
  let eFn : Fin s.length ≃ Fin (n + 2) := finCongr hlen
  let τ : Equiv.Perm (Fin (n + 2)) := eLen.trans (σs.trans eFn)
  have hs_tau : ∀ k : Fin (n + 2), s.getD k.val 0 = f (τ k) := by
    intro k
    have h1 := congrFun (hσs (eLen k)) 0
    have h2 : (List.ofFn f).getD (σs (eLen k)).val 0 = f (τ k) := by
      have hlt' : (σs (eLen k)).val < (List.ofFn f).length := by
        rw [List.length_ofFn]; exact (eFn (σs (eLen k))).isLt
      rw [getD_of_lt (List.ofFn f) 0 _ hlt', List.getElem_ofFn]
      rfl
    exact h1.trans h2
  have hsum_s : ∑ i : Fin (n + 2), s.getD (rot i).val 0 = (r : ℚ) := by
    have h1 : ∑ i : Fin (n + 2), s.getD (rot i).val 0 = ∑ k : Fin (n + 2), s.getD k.val 0 :=
      Equiv.sum_comp rot (fun k => s.getD k.val 0)
    rw [h1]
    have h2 : ∑ k : Fin (n + 2), s.getD k.val 0 = ∑ k : Fin (n + 2), f (τ k) :=
      Finset.sum_congr rfl fun k _ => hs_tau k
    rw [h2, Equiv.sum_comp τ f, sum_fract_eq_neg_sum_floor x hx, ← hr_eq]
    norm_cast
  have hcard_lt : (∑ i : Fin (n + 2), if i.val < r then (1 : ℚ) else 0) = (r : ℚ) := by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin (n + 2) => i.val < r)).card = r := by
      have heq : Finset.univ.filter (fun i : Fin (n + 2) => i.val < r) =
          (Finset.range r).attach.image (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) hr_lt⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.val, hi, rfl⟩
        · rintro ⟨k, hk, rfl⟩; exact hk
      rw [heq, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        apply Subtype.ext
        exact congrArg Fin.val hab
    exact_mod_cast hcard
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · unfold sumZero
      simp only [hred_eq, Finset.sum_sub_distrib, hsum_s, hcard_lt, sub_self]
    · intro i j hij
      change (if i.val < r then s.getD (n + 2 - r + i.val) 0 - 1 else s.getD (i.val - r) 0) ≤
        (if j.val < r then s.getD (n + 2 - r + j.val) 0 - 1 else s.getD (j.val - r) 0)
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [hi, hj, ↓reduceIte, sub_le_sub_iff_right]
        exact sorted_getD_mono s hpair (by omega) (by rw [hlen]; omega)
      · simp only [hi, hj, ↓reduceIte]
        have h1 := (hs_mem (n + 2 - r + i.val) (by omega)).2
        have h2 := (hs_mem (j.val - r) (by omega)).1
        linarith
      · have : i.val ≤ j.val := hij; omega
      · simp only [hi, hj, ↓reduceIte]
        exact sorted_getD_mono s hpair (by omega) (by rw [hlen]; omega)
    · change (if n + 1 < r then s.getD (n + 2 - r + (n + 1)) 0 - 1 else s.getD (n + 1 - r) 0) -
        (if 0 < r then s.getD (n + 2 - r + 0) 0 - 1 else s.getD (0 - r) 0) ≤ 1
      have hnr : ¬(n + 1 < r) := by omega
      simp only [hnr, ↓reduceIte]
      by_cases hr0 : 0 < r
      · simp only [hr0, ↓reduceIte, add_zero]
        have hle : s.getD (n + 1 - r) 0 ≤ s.getD (n + 2 - r) 0 :=
          sorted_getD_mono s hpair (by omega) (by rw [hlen]; omega)
        linarith
      · simp only [hr0, ↓reduceIte]
        have h1 := (hs_mem (n + 1 - r) (by omega)).2
        have h2 := (hs_mem (0 - r) (by omega)).1
        linarith
  · let σ : Equiv.Perm (Fin (n + 2)) := rot.trans τ
    let z : Fin (n + 2) → ℤ := fun i => -Int.floor (x (σ i)) - (if i.val < r then 1 else 0)
    refine ⟨σ, z, ?_, ?_⟩
    · have hsum_z : ∑ i : Fin (n + 2), z i =
          -(∑ i : Fin (n + 2), Int.floor (x (σ i))) -
            (∑ i : Fin (n + 2), if i.val < r then (1 : ℤ) else 0) := by
        simp only [z, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [hsum_z, Equiv.sum_comp σ (fun i => Int.floor (x i)), ← hr_eq]
      have hcard_z : (∑ i : Fin (n + 2), if i.val < r then (1 : ℤ) else 0) = (r : ℤ) := by
        exact_mod_cast hcard_lt
      rw [hcard_z, sub_self]
    · intro i
      rw [hred_eq i, hs_tau (rot i)]
      change f (σ i) - (if i.val < r then (1 : ℚ) else 0) = x (σ i) + (z i : ℚ)
      have hf_eq : f (σ i) = x (σ i) - (Int.floor (x (σ i)) : ℚ) := rfl
      rw [hf_eq]
      dsimp only [z]
      by_cases hi : i.val < r
      · simp only [hi, ↓reduceIte]; push_cast; ring
      · simp only [hi, ↓reduceIte]; push_cast; ring

private lemma perm_ofFn_comp {m : ℕ} {α : Type} (f : Fin m → α) (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (fun i : Fin m => f (σ i))).Perm (List.ofFn f) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have hmap : List.map (fun i => f (σ i)) (List.finRange m) =
      List.map f (List.map σ (List.finRange m)) := by
    rw [List.map_map]; rfl
  rw [hmap]
  apply List.Perm.map
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).map σ.injective) (List.nodup_finRange m)]
  intro a
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨σ.symm a, Equiv.apply_symm_apply σ a⟩

private lemma reduceA_eq_of_affWeylEquivA (n : ℕ) (x y : Fin (n + 2) → ℚ)
    (heq : affWeylEquivA n x y) :
    reduceA n y = reduceA n x := by
  rcases heq with ⟨σ, z, hz_sum, hxy⟩
  have hfract : ∀ i : Fin (n + 2), Int.fract (y i) = Int.fract (x (σ i)) := by
    intro i
    rw [hxy i, Int.fract_add_intCast]
  have hfloor : ∀ i : Fin (n + 2), Int.floor (y i) = Int.floor (x (σ i)) + z i := by
    intro i
    rw [hxy i, Int.floor_add_intCast]
  have hr_eq : (-(∑ i : Fin (n + 2), Int.floor (y i))).toNat =
      (-(∑ i : Fin (n + 2), Int.floor (x i))).toNat := by
    congr 1
    have hs : ∑ i : Fin (n + 2), Int.floor (y i) = ∑ i : Fin (n + 2), Int.floor (x i) := by
      simp only [hfloor, Finset.sum_add_distrib, hz_sum, add_zero]
      exact Equiv.sum_comp σ (fun i => Int.floor (x i))
    rw [hs]
  have hperm_ofFn : (List.ofFn (fun i : Fin (n + 2) => Int.fract (y i))).Perm
      (List.ofFn (fun i : Fin (n + 2) => Int.fract (x i))) := by
    have h1 : List.ofFn (fun i : Fin (n + 2) => Int.fract (y i)) =
        List.ofFn (fun i : Fin (n + 2) => Int.fract (x (σ i))) := by
      congr 1; funext i; exact hfract i
    rw [h1]
    exact perm_ofFn_comp (fun i => Int.fract (x i)) σ
  have hs_eq : List.insertionSort (· ≤ ·) (List.ofFn (fun i : Fin (n + 2) => Int.fract (y i))) =
      List.insertionSort (· ≤ ·) (List.ofFn (fun i : Fin (n + 2) => Int.fract (x i))) := by
    apply List.Perm.eq_of_pairwise
    · intro a b _ _ hab hba; exact le_antisymm hab hba
    · exact List.pairwise_insertionSort (· ≤ ·) _
    · exact List.pairwise_insertionSort (· ≤ ·) _
    · exact (List.perm_insertionSort (· ≤ ·) _).trans
        (hperm_ofFn.trans (List.perm_insertionSort (· ≤ ·) _).symm)
  funext i
  unfold reduceA
  rw [hs_eq, hr_eq]

private lemma inAlcoveA_bounds {n : ℕ} {u : Fin (n + 2) → ℚ} (hu : inAlcoveA n u) :
    ∀ i : Fin (n + 2), -1 < u i ∧ u i < 1 := by
  rcases hu with ⟨hsum, hmono, hdiam⟩
  have h0_gt : -1 < u ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
    by_contra hle
    push Not at hle
    have hall : ∀ i : Fin (n + 2), u i ≤ 0 := fun i => by
      have hi := hmono i ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_of_lt_succ i.isLt)
      linarith
    have hlt0 : ∑ i : Fin (n + 2), u i < 0 := by
      have h1 : ∑ i : Fin (n + 2), u i ≤ u ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
        have hsplit := Fin.sum_univ_succ u
        have hrest : ∑ i : Fin (n + 1), u i.succ ≤ 0 :=
          Finset.sum_nonpos fun i _ => hall i.succ
        have h0eq : u 0 = u ⟨0, Nat.zero_lt_succ (n + 1)⟩ := rfl
        linarith
      linarith
    unfold sumZero at hsum
    linarith
  have hlast_lt : u ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ < 1 := by
    by_contra hge
    push Not at hge
    have hall : ∀ i : Fin (n + 2), 0 ≤ u i := fun i => by
      have hi := hmono ⟨0, Nat.zero_lt_succ (n + 1)⟩ i (Nat.zero_le i.val)
      linarith
    have hgt0 : 0 < ∑ i : Fin (n + 2), u i := by
      have h1 : u ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ≤ ∑ i : Fin (n + 2), u i :=
        Finset.single_le_sum (fun i _ => hall i) (Finset.mem_univ _)
      linarith
    unfold sumZero at hsum
    linarith
  intro i
  exact ⟨lt_of_lt_of_le h0_gt (hmono ⟨0, Nat.zero_lt_succ (n + 1)⟩ i (Nat.zero_le i.val)),
    lt_of_le_of_lt (hmono i ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_of_lt_succ i.isLt)) hlast_lt⟩

private lemma reduceA_eq_self_of_inAlcoveA (n : ℕ) (u : Fin (n + 2) → ℚ) (hu : inAlcoveA n u) :
    reduceA n u = u := by
  have hbd := inAlcoveA_bounds hu
  rcases hu with ⟨hsum, hmono, hdiam⟩
  let negSet : Finset (Fin (n + 2)) := Finset.univ.filter (fun i : Fin (n + 2) => u i < 0)
  let r₀ : ℕ := negSet.card
  have hr₀_le : r₀ ≤ n + 2 := by
    calc r₀ ≤ (Finset.univ : Finset (Fin (n + 2))).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n + 2 := Fintype.card_fin (n + 2)
  have hneg_iff : ∀ i : Fin (n + 2), u i < 0 ↔ i.val < r₀ := by
    have hdown : ∀ a b : Fin (n + 2), a ≤ b → u b < 0 → u a < 0 := fun a b hab hb =>
      lt_of_le_of_lt (hmono a b hab) hb
    have hset : negSet = Finset.univ.filter (fun i : Fin (n + 2) => i.val < r₀) := by
      by_cases hne : negSet.Nonempty
      · let m := negSet.max' hne
        have hm_mem : m ∈ negSet := Finset.max'_mem negSet hne
        have hm_neg : u m < 0 := (Finset.mem_filter.mp hm_mem).2
        have hneg_eq : negSet = Finset.univ.filter (fun i : Fin (n + 2) => i.val < m.val + 1) := by
          ext i
          simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            have hle := Finset.le_max' negSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
            exact Nat.lt_succ_of_le hle
          · intro hi
            exact hdown i m (Nat.le_of_lt_succ hi) hm_neg
        have hr₀_eq : r₀ = m.val + 1 := by
          dsimp only [r₀]
          rw [hneg_eq]
          have hcard : (Finset.univ.filter (fun i : Fin (n + 2) => i.val < m.val + 1)).card =
              m.val + 1 := by
            have heq : Finset.univ.filter (fun i : Fin (n + 2) => i.val < m.val + 1) =
                (Finset.range (m.val + 1)).attach.image
                  (fun k => ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) (Nat.succ_le_of_lt m.isLt)⟩) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
              exact ⟨fun hi => ⟨i.val, hi, rfl⟩, fun ⟨k, hk, hEq⟩ => hEq ▸ hk⟩
            rw [heq, Finset.card_image_of_injective]
            · simp
            · intro a b hab; apply Subtype.ext; exact congrArg Fin.val hab
          exact hcard
        rw [hr₀_eq]
        exact hneg_eq
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hr₀0 : r₀ = 0 := by dsimp only [r₀]; rw [hne, Finset.card_empty]
        rw [hne, hr₀0]
        ext i; simp
    intro i
    have hmem : i ∈ negSet ↔ i ∈ Finset.univ.filter (fun j : Fin (n + 2) => j.val < r₀) := by
      rw [hset]
    simpa only [negSet, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  have hfloor : ∀ i : Fin (n + 2), Int.floor (u i) = if i.val < r₀ then -1 else 0 := by
    intro i
    by_cases hi : i.val < r₀
    · simp only [hi, ↓reduceIte]
      have hneg : u i < 0 := (hneg_iff i).mpr hi
      have hgt : (-1 : ℚ) ≤ u i := le_of_lt (hbd i).1
      exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hgt, by push_cast; linarith⟩
    · simp only [hi, ↓reduceIte]
      have hge : 0 ≤ u i := not_lt.mp (fun h => hi ((hneg_iff i).mp h))
      have hlt : u i < 1 := (hbd i).2
      exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast hge, by push_cast; linarith⟩
  have hsum_fl : -(∑ i : Fin (n + 2), Int.floor (u i)) = (r₀ : ℤ) := by
    simp only [hfloor]
    have h1 : ∑ i : Fin (n + 2), (if i.val < r₀ then (-1 : ℤ) else 0) =
        -(∑ i : Fin (n + 2), if i.val < r₀ then (1 : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [h1, neg_neg, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun i : Fin (n + 2) => i.val < r₀)).card = r₀ := by
      have heq : Finset.univ.filter (fun i : Fin (n + 2) => i.val < r₀) = negSet := by
        ext i; simp only [negSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hneg_iff i).symm
      rw [heq]
    exact_mod_cast hcard
  have hr₀_lt : r₀ < n + 2 := by
    have hb := (neg_sum_floor_bounds u hsum).2
    rw [hsum_fl] at hb
    exact_mod_cast hb
  let rot : Equiv.Perm (Fin (n + 2)) := cyclicShift (n + 2) r₀ hr₀_lt
  let L : List ℚ := List.ofFn (fun j : Fin (n + 2) => Int.fract (u (rot.symm j)))
  have hL_pair : L.Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have ha' : a < n + 2 := by simpa [L] using ha
    have hb' : b < n + 2 := by simpa [L] using hb
    dsimp only [L]
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have hfa : Int.fract (u (rot.symm ⟨a, ha'⟩)) =
        if h : a < n + 2 - r₀ then u ⟨a + r₀, by omega⟩ else u ⟨a - (n + 2 - r₀), by omega⟩ + 1 := by
      by_cases h1 : a < n + 2 - r₀
      · simp only [h1, ↓reduceDIte, rot, cyclicShift, Equiv.coe_fn_symm_mk]
        have hfl := hfloor ⟨a + r₀, by omega⟩
        have hnot : ¬(a + r₀ < r₀) := by omega
        simp only [hnot, ↓reduceIte] at hfl
        change u ⟨a + r₀, _⟩ - (Int.floor (u ⟨a + r₀, _⟩) : ℚ) = _
        rw [hfl]; simp
      · simp only [h1, ↓reduceDIte, rot, cyclicShift, Equiv.coe_fn_symm_mk]
        have hfl := hfloor ⟨a - (n + 2 - r₀), by omega⟩
        have hlt : a - (n + 2 - r₀) < r₀ := by omega
        simp only [hlt, ↓reduceIte] at hfl
        change u ⟨a - (n + 2 - r₀), _⟩ - (Int.floor (u ⟨a - (n + 2 - r₀), _⟩) : ℚ) = _
        rw [hfl]; push_cast; ring
    have hfb : Int.fract (u (rot.symm ⟨b, hb'⟩)) =
        if h : b < n + 2 - r₀ then u ⟨b + r₀, by omega⟩ else u ⟨b - (n + 2 - r₀), by omega⟩ + 1 := by
      by_cases h1 : b < n + 2 - r₀
      · simp only [h1, ↓reduceDIte, rot, cyclicShift, Equiv.coe_fn_symm_mk]
        have hfl := hfloor ⟨b + r₀, by omega⟩
        have hnot : ¬(b + r₀ < r₀) := by omega
        simp only [hnot, ↓reduceIte] at hfl
        change u ⟨b + r₀, _⟩ - (Int.floor (u ⟨b + r₀, _⟩) : ℚ) = _
        rw [hfl]; simp
      · simp only [h1, ↓reduceDIte, rot, cyclicShift, Equiv.coe_fn_symm_mk]
        have hfl := hfloor ⟨b - (n + 2 - r₀), by omega⟩
        have hlt : b - (n + 2 - r₀) < r₀ := by omega
        simp only [hlt, ↓reduceIte] at hfl
        change u ⟨b - (n + 2 - r₀), _⟩ - (Int.floor (u ⟨b - (n + 2 - r₀), _⟩) : ℚ) = _
        rw [hfl]; push_cast; ring
    rw [hfa, hfb]
    by_cases ha1 : a < n + 2 - r₀ <;> by_cases hb1 : b < n + 2 - r₀
    · simp only [ha1, hb1, ↓reduceDIte]
      exact hmono ⟨a + r₀, by omega⟩ ⟨b + r₀, by omega⟩ (by change a + r₀ ≤ b + r₀; omega)
    · simp only [ha1, hb1, ↓reduceDIte]
      have h1 := hmono ⟨a + r₀, by omega⟩ ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
        (by change a + r₀ ≤ n + 1; omega)
      have h2 := hmono ⟨0, Nat.zero_lt_succ (n + 1)⟩ ⟨b - (n + 2 - r₀), by omega⟩
        (Nat.zero_le _)
      linarith
    · omega
    · simp only [ha1, hb1, ↓reduceDIte, add_le_add_iff_right]
      exact hmono ⟨a - (n + 2 - r₀), by omega⟩ ⟨b - (n + 2 - r₀), by omega⟩
        (by change a - (n + 2 - r₀) ≤ b - (n + 2 - r₀); omega)
  have hL_perm : L.Perm (List.ofFn (fun i : Fin (n + 2) => Int.fract (u i))) :=
    perm_ofFn_comp (fun i => Int.fract (u i)) rot.symm
  have hs_eq : List.insertionSort (· ≤ ·) (List.ofFn (fun i : Fin (n + 2) => Int.fract (u i))) = L := by
    apply List.Perm.eq_of_pairwise
    · intro a b _ _ hab hba; exact le_antisymm hab hba
    · exact List.pairwise_insertionSort (· ≤ ·) _
    · exact hL_pair
    · exact (List.perm_insertionSort (· ≤ ·) _).trans hL_perm.symm
  funext i
  unfold reduceA
  rw [hs_eq, hsum_fl, Int.toNat_natCast]
  by_cases hi : i.val < r₀
  · simp only [hi, ↓reduceIte]
    have hlt : n + 2 - r₀ + i.val < L.length := by rw [List.length_ofFn]; omega
    rw [getD_of_lt L 0 _ hlt, List.getElem_ofFn]
    have hsym : rot.symm ⟨n + 2 - r₀ + i.val, by omega⟩ = i := by
      have hrot : rot i = ⟨n + 2 - r₀ + i.val, by omega⟩ := by
        apply Fin.ext; simp [rot, cyclicShift, hi]
      rw [← hrot, Equiv.symm_apply_apply]
    rw [hsym]
    have hfl := hfloor i
    simp only [hi, ↓reduceIte] at hfl
    change (u i - (Int.floor (u i) : ℚ)) - 1 = u i
    rw [hfl]; push_cast; ring
  · simp only [hi, ↓reduceIte]
    have hlt : i.val - r₀ < L.length := by rw [List.length_ofFn]; omega
    rw [getD_of_lt L 0 _ hlt, List.getElem_ofFn]
    have hsym : rot.symm ⟨i.val - r₀, by omega⟩ = i := by
      have hrot : rot i = ⟨i.val - r₀, by omega⟩ := by
        apply Fin.ext; simp [rot, cyclicShift, hi]
      rw [← hrot, Equiv.symm_apply_apply]
    rw [hsym]
    have hfl := hfloor i
    simp only [hi, ↓reduceIte] at hfl
    change u i - (Int.floor (u i) : ℚ) = u i
    rw [hfl]; simp

private lemma inAlcoveA_unique (n : ℕ) (x y : Fin (n + 2) → ℚ)
    (hx : inAlcoveA n x) (hy : inAlcoveA n y) (heq : affWeylEquivA n x y) :
    x = y := by
  rw [← reduceA_eq_self_of_inAlcoveA n x hx, ← reduceA_eq_self_of_inAlcoveA n y hy]
  exact (reduceA_eq_of_affWeylEquivA n x y heq).symm

private lemma affWeylEquivA_scale (n : ℕ) (m : ℤ) (x y : Fin (n + 2) → ℚ)
    (heq : affWeylEquivA n x y) :
    affWeylEquivA n (fun i => (m : ℚ) * x i) (fun i => (m : ℚ) * y i) := by
  rcases heq with ⟨σ, z, hz_sum, hxy⟩
  refine ⟨σ, fun i => m * z i, ?_, ?_⟩
  · rw [← Finset.mul_sum, hz_sum, mul_zero]
  · intro i
    dsimp only
    rw [hxy i]
    push_cast
    ring

private lemma inAlcoveA_zero (n : ℕ) : inAlcoveA n 0 := by
  refine ⟨?_, fun _ _ _ => le_rfl, ?_⟩
  · unfold sumZero; simp
  · simp

private lemma powerA_laws (n : ℕ) (x : Fin (n + 2) → ℚ) (hx : inAlcoveA n x) :
    (∀ k : ℤ, inAlcoveA n (powerA n k x) ∧
      affWeylEquivA n (fun i => (k : ℚ) * x i) (powerA n k x)) ∧
    powerA n 1 x = x ∧
    powerA n 0 x = 0 ∧
    (∀ m k : ℤ, powerA n (m * k) x = powerA n m (powerA n k x)) ∧
    (∀ d : ℕ, 0 < d → (∀ i : Fin (n + 2), ∃ z : ℤ, (d : ℚ) * x i = z) →
      (∀ k : ℤ, powerA n (k + (d : ℤ)) x = powerA n k x) ∧
      powerA n (d : ℤ) x = 0) := by
  have hscale_sum : ∀ k : ℤ, sumZero n (fun i => (k : ℚ) * x i) := fun k => by
    unfold sumZero
    rw [← Finset.mul_sum, hx.1, mul_zero]
  have hpow_alc : ∀ k : ℤ, inAlcoveA n (powerA n k x) ∧
      affWeylEquivA n (fun i => (k : ℚ) * x i) (powerA n k x) := fun k =>
    reduceA_inAlcove_and_equiv n (fun i => (k : ℚ) * x i) (hscale_sum k)
  have hpow1 : powerA n 1 x = x := by
    unfold powerA
    have h1 : (fun i : Fin (n + 2) => ((1 : ℤ) : ℚ) * x i) = x := by
      funext i; simp
    rw [h1]
    exact reduceA_eq_self_of_inAlcoveA n x hx
  have hpow0 : powerA n 0 x = 0 := by
    unfold powerA
    have h0 : (fun i : Fin (n + 2) => ((0 : ℤ) : ℚ) * x i) = 0 := by
      funext i; simp
    rw [h0]
    exact reduceA_eq_self_of_inAlcoveA n 0 (inAlcoveA_zero n)
  have hpow_mul : ∀ m k : ℤ, powerA n (m * k) x = powerA n m (powerA n k x) := by
    intro m k
    have heq := affWeylEquivA_scale n m (fun i => (k : ℚ) * x i) (powerA n k x) (hpow_alc k).2
    have hmk : (fun i : Fin (n + 2) => (m : ℚ) * ((k : ℚ) * x i)) =
        (fun i : Fin (n + 2) => ((m * k : ℤ) : ℚ) * x i) := by
      funext i; push_cast; ring
    rw [hmk] at heq
    exact (reduceA_eq_of_affWeylEquivA n _ _ heq).symm
  refine ⟨hpow_alc, hpow1, hpow0, hpow_mul, ?_⟩
  intro d _ hd_int
  have hz_all : ∃ z : Fin (n + 2) → ℤ, ∀ i : Fin (n + 2), (d : ℚ) * x i = z i := by
    refine ⟨fun i => Int.floor ((d : ℚ) * x i), fun i => ?_⟩
    dsimp only
    rcases hd_int i with ⟨zi, hzi⟩
    rw [hzi, Int.floor_intCast]
  rcases hz_all with ⟨z, hz⟩
  have hz_sum : ∑ i : Fin (n + 2), z i = 0 := by
    have hq : ((∑ i : Fin (n + 2), z i : ℤ) : ℚ) = 0 := by
      push_cast
      have h1 : ∑ i : Fin (n + 2), (z i : ℚ) = ∑ i : Fin (n + 2), (d : ℚ) * x i :=
        Finset.sum_congr rfl fun i _ => (hz i).symm
      rw [h1, ← Finset.mul_sum, hx.1, mul_zero]
    exact_mod_cast hq
  have hper : ∀ k : ℤ, powerA n (k + (d : ℤ)) x = powerA n k x := by
    intro k
    have heq : affWeylEquivA n (fun i => (k : ℚ) * x i)
        (fun i => ((k + (d : ℤ) : ℤ) : ℚ) * x i) := by
      refine ⟨Equiv.refl _, z, hz_sum, fun i => ?_⟩
      simp only [Equiv.refl_apply]
      push_cast
      rw [add_mul, hz i]
    exact reduceA_eq_of_affWeylEquivA n _ _ heq
  refine ⟨hper, ?_⟩
  have hd0 := hper 0
  rw [zero_add, hpow0] at hd0
  exact hd0

end Part2TypeA

theorem OMA.solution : type_of% @OMA.S_mo_350085.main := by
  refine ⟨fun D => ⟨cartan_diag D, kacMark_cartan_sum D, kacCoord_affineRefl D,
      affineRefl_involutive D, kacCoord_sum_eq_one D, energy_drop D,
      alcove_reduction_exists D⟩,
    fun n => ⟨reduceA_inAlcove_and_equiv n, inAlcoveA_unique n, powerA_laws n⟩⟩
