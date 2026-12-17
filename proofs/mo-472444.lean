import OMAStatements.S_mo_472444
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.Real.Sqrt

open OMA.S_mo_472444

namespace OMA.P_mo_472444

/-! ### Section 1: Part 1 (`K₃` Embedding & `K₄`-Freeness of `unitDistGraph`) -/

private theorem part1_triangle :
    ∃ f : Fin 3 → ℝ × ℝ, ∀ i j : Fin 3, i ≠ j → unitDistGraph.Adj (f i) (f j) := by
  let f : Fin 3 → ℝ × ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (1, 0)
    | ⟨2, _⟩ => (1 / 2, Real.sqrt 3 / 2)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨f, fun i j hij => ?_⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij
  | ⟨0, _⟩, ⟨1, _⟩ => show ((0 : ℝ) - 1) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 1; norm_num
  | ⟨1, _⟩, ⟨0, _⟩ => show ((1 : ℝ) - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 1; norm_num
  | ⟨0, _⟩, ⟨2, _⟩ =>
    show ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1
    calc ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  | ⟨2, _⟩, ⟨0, _⟩ =>
    show ((1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 = 1
    calc ((1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  | ⟨1, _⟩, ⟨2, _⟩ =>
    show ((1 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1
    calc ((1 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  | ⟨2, _⟩, ⟨1, _⟩ =>
    show ((1 / 2 : ℝ) - 1) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2 = 1
    calc ((1 / 2 : ℝ) - 1) ^ 2 + (Real.sqrt 3 / 2 - 0) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num

private theorem gram3_in_R2_det_zero (u1 u2 v1 v2 w1 w2 : ℝ) :
    let uu := u1 ^ 2 + u2 ^ 2
    let vv := v1 ^ 2 + v2 ^ 2
    let ww := w1 ^ 2 + w2 ^ 2
    let uv := u1 * v1 + u2 * v2
    let uw := u1 * w1 + u2 * w2
    let vw := v1 * w1 + v2 * w2
    uu * (vv * ww - vw ^ 2) - uv * (uv * ww - vw * uw) + uw * (uv * vw - vv * uw) = 0 := by
  dsimp only
  ring

private theorem part1_k4_free : unitDistGraph.CliqueFree 4 := by
  intro s hs
  let e : Fin 4 ≃ s := (s.equivFinOfCardEq hs.2).symm
  let p : Fin 4 → ℝ × ℝ := fun i => (e i).1
  have hadj : ∀ i j : Fin 4, i ≠ j → unitDistGraph.Adj (p i) (p j) := by
    intro i j hij
    have hne : p i ≠ p j := fun h => hij (e.injective (Subtype.ext h))
    exact hs.1 (e i).2 (e j).2 hne
  let u1 : ℝ := (p 1).1 - (p 0).1
  let u2 : ℝ := (p 1).2 - (p 0).2
  let v1 : ℝ := (p 2).1 - (p 0).1
  let v2 : ℝ := (p 2).2 - (p 0).2
  let w1 : ℝ := (p 3).1 - (p 0).1
  let w2 : ℝ := (p 3).2 - (p 0).2
  have hu : u1 ^ 2 + u2 ^ 2 = 1 := hadj 1 0 (by decide)
  have hv : v1 ^ 2 + v2 ^ 2 = 1 := hadj 2 0 (by decide)
  have hw : w1 ^ 2 + w2 ^ 2 = 1 := hadj 3 0 (by decide)
  have huv_d : (u1 - v1) ^ 2 + (u2 - v2) ^ 2 = 1 := by
    have h := hadj 1 2 (by decide)
    show ((p 1).1 - (p 0).1 - ((p 2).1 - (p 0).1)) ^ 2 +
      ((p 1).2 - (p 0).2 - ((p 2).2 - (p 0).2)) ^ 2 = 1
    have h1 : (p 1).1 - (p 0).1 - ((p 2).1 - (p 0).1) = (p 1).1 - (p 2).1 := by ring
    have h2 : (p 1).2 - (p 0).2 - ((p 2).2 - (p 0).2) = (p 1).2 - (p 2).2 := by ring
    rw [h1, h2]
    exact h
  have huw_d : (u1 - w1) ^ 2 + (u2 - w2) ^ 2 = 1 := by
    have h := hadj 1 3 (by decide)
    show ((p 1).1 - (p 0).1 - ((p 3).1 - (p 0).1)) ^ 2 +
      ((p 1).2 - (p 0).2 - ((p 3).2 - (p 0).2)) ^ 2 = 1
    have h1 : (p 1).1 - (p 0).1 - ((p 3).1 - (p 0).1) = (p 1).1 - (p 3).1 := by ring
    have h2 : (p 1).2 - (p 0).2 - ((p 3).2 - (p 0).2) = (p 1).2 - (p 3).2 := by ring
    rw [h1, h2]
    exact h
  have hvw_d : (v1 - w1) ^ 2 + (v2 - w2) ^ 2 = 1 := by
    have h := hadj 2 3 (by decide)
    show ((p 2).1 - (p 0).1 - ((p 3).1 - (p 0).1)) ^ 2 +
      ((p 2).2 - (p 0).2 - ((p 3).2 - (p 0).2)) ^ 2 = 1
    have h1 : (p 2).1 - (p 0).1 - ((p 3).1 - (p 0).1) = (p 2).1 - (p 3).1 := by ring
    have h2 : (p 2).2 - (p 0).2 - ((p 3).2 - (p 0).2) = (p 2).2 - (p 3).2 := by ring
    rw [h1, h2]
    exact h
  have huv : u1 * v1 + u2 * v2 = 1 / 2 := by linarith
  have huw : u1 * w1 + u2 * w2 = 1 / 2 := by linarith
  have hvw : v1 * w1 + v2 * w2 = 1 / 2 := by linarith
  have hdet := gram3_in_R2_det_zero u1 u2 v1 v2 w1 w2
  dsimp only at hdet
  rw [hu, hv, hw, huv, huw, hvw] at hdet
  norm_num at hdet

/-! ### Section 2: Part 2 (Moser Spindle 7-Vertex Lower Bound `χ(ℝ²) ≥ 4`) -/

private noncomputable def moserRot (p : ℝ × ℝ) : ℝ × ℝ :=
  ((5 * p.1 - Real.sqrt 11 * p.2) / 6, (Real.sqrt 11 * p.1 + 5 * p.2) / 6)

private theorem moserRot_dist_sq (p q : ℝ × ℝ) :
    ((moserRot p).1 - (moserRot q).1) ^ 2 + ((moserRot p).2 - (moserRot q).2) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  dsimp only [moserRot]
  calc ((5 * p.1 - Real.sqrt 11 * p.2) / 6 - (5 * q.1 - Real.sqrt 11 * q.2) / 6) ^ 2 +
        ((Real.sqrt 11 * p.1 + 5 * p.2) / 6 - (Real.sqrt 11 * q.1 + 5 * q.2) / 6) ^ 2
    _ = ((25 + Real.sqrt 11 ^ 2) / 36) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
    _ = ((25 + 11) / 36) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rw [hs11]
    _ = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by ring

private theorem moserRot_adj {p q : ℝ × ℝ} (h : unitDistGraph.Adj p q) :
    unitDistGraph.Adj (moserRot p) (moserRot q) := by
  show ((moserRot p).1 - (moserRot q).1) ^ 2 + ((moserRot p).2 - (moserRot q).2) ^ 2 = 1
  rw [moserRot_dist_sq]
  exact h

private noncomputable def moserSpindle : Fin 7 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1 / 2, Real.sqrt 3 / 2)
  | ⟨2, _⟩ => (-1 / 2, Real.sqrt 3 / 2)
  | ⟨3, _⟩ => (0, Real.sqrt 3)
  | ⟨4, _⟩ => moserRot (1 / 2, Real.sqrt 3 / 2)
  | ⟨5, _⟩ => moserRot (-1 / 2, Real.sqrt 3 / 2)
  | ⟨6, _⟩ => moserRot (0, Real.sqrt 3)

private theorem rhombus_forces_eq (c : Fin 7 → Fin 3) {a b d e : Fin 7}
    (hab : c a ≠ c b) (had : c a ≠ c d) (hbd : c b ≠ c d)
    (hbe : c b ≠ c e) (hde : c d ≠ c e) : c e = c a := by
  have ha : (c a).1 < 3 := (c a).2
  have hb : (c b).1 < 3 := (c b).2
  have hd : (c d).1 < 3 := (c d).2
  have he : (c e).1 < 3 := (c e).2
  have h1 : (c a).1 ≠ (c b).1 := fun h => hab (Fin.ext h)
  have h2 : (c a).1 ≠ (c d).1 := fun h => had (Fin.ext h)
  have h3 : (c b).1 ≠ (c d).1 := fun h => hbd (Fin.ext h)
  have h4 : (c b).1 ≠ (c e).1 := fun h => hbe (Fin.ext h)
  have h5 : (c d).1 ≠ (c e).1 := fun h => hde (Fin.ext h)
  exact Fin.ext (by omega)

private theorem part2_moser_finite :
    ∃ f : Fin 7 → ℝ × ℝ, ¬ Nonempty ((unitDistGraph.comap f).Coloring (Fin 3)) := by
  refine ⟨moserSpindle, ?_⟩
  rintro ⟨c⟩
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hrot0 : moserRot (0, 0) = (0, 0) := by
    dsimp only [moserRot]
    ext <;> ring
  have e01 : unitDistGraph.Adj (moserSpindle 0) (moserSpindle 1) := by
    show ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1
    calc ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  have e02 : unitDistGraph.Adj (moserSpindle 0) (moserSpindle 2) := by
    show ((0 : ℝ) - (-1 / 2)) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2 = 1
    calc ((0 : ℝ) - (-1 / 2)) ^ 2 + ((0 : ℝ) - Real.sqrt 3 / 2) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  have e12 : unitDistGraph.Adj (moserSpindle 1) (moserSpindle 2) := by
    show ((1 / 2 : ℝ) - (-1 / 2)) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3 / 2) ^ 2 = 1
    norm_num
  have e13 : unitDistGraph.Adj (moserSpindle 1) (moserSpindle 3) := by
    show ((1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2 = 1
    calc ((1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  have e23 : unitDistGraph.Adj (moserSpindle 2) (moserSpindle 3) := by
    show ((-1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2 = 1
    calc ((-1 / 2 : ℝ) - 0) ^ 2 + (Real.sqrt 3 / 2 - Real.sqrt 3) ^ 2
      _ = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 / 4 + 3 / 4 := by rw [hs3]
      _ = 1 := by norm_num
  have e04 : unitDistGraph.Adj (moserSpindle 0) (moserSpindle 4) := by
    show unitDistGraph.Adj (0, 0) (moserRot (1 / 2, Real.sqrt 3 / 2))
    rw [← hrot0]
    exact moserRot_adj e01
  have e05 : unitDistGraph.Adj (moserSpindle 0) (moserSpindle 5) := by
    show unitDistGraph.Adj (0, 0) (moserRot (-1 / 2, Real.sqrt 3 / 2))
    rw [← hrot0]
    exact moserRot_adj e02
  have e45 : unitDistGraph.Adj (moserSpindle 4) (moserSpindle 5) := moserRot_adj e12
  have e46 : unitDistGraph.Adj (moserSpindle 4) (moserSpindle 6) := moserRot_adj e13
  have e56 : unitDistGraph.Adj (moserSpindle 5) (moserSpindle 6) := moserRot_adj e23
  have e36 : unitDistGraph.Adj (moserSpindle 3) (moserSpindle 6) := by
    show ((0 : ℝ) - (5 * 0 - Real.sqrt 11 * Real.sqrt 3) / 6) ^ 2 +
      (Real.sqrt 3 - (Real.sqrt 11 * 0 + 5 * Real.sqrt 3) / 6) ^ 2 = 1
    calc ((0 : ℝ) - (5 * 0 - Real.sqrt 11 * Real.sqrt 3) / 6) ^ 2 +
          (Real.sqrt 3 - (Real.sqrt 11 * 0 + 5 * Real.sqrt 3) / 6) ^ 2
      _ = (Real.sqrt 11 ^ 2 + 1) * Real.sqrt 3 ^ 2 / 36 := by ring
      _ = (11 + 1) * 3 / 36 := by rw [hs11, hs3]
      _ = 1 := by norm_num
  have hc30 : c 3 = c 0 :=
    rhombus_forces_eq c (c.valid e01) (c.valid e02) (c.valid e12) (c.valid e13) (c.valid e23)
  have hc60 : c 6 = c 0 :=
    rhombus_forces_eq c (c.valid e04) (c.valid e05) (c.valid e45) (c.valid e46) (c.valid e56)
  exact c.valid e36 (hc30.trans hc60.symm)

private theorem part2_plane_not_3_colorable :
    ¬ Nonempty (unitDistGraph.Coloring (Fin 3)) := by
  rintro ⟨c⟩
  rcases part2_moser_finite with ⟨f, hf⟩
  exact hf ⟨SimpleGraph.Coloring.mk (fun i => c (f i)) (fun h => c.valid h)⟩

/-! ### Section 3: Part 3 (Hadwiger-Isbell Shifted-Brick 7-Coloring `χ(ℝ²) ≤ 7`) -/

private noncomputable def brickRow (p : ℝ × ℝ) : Int :=
  Int.floor (20 * p.2 / 11)

private noncomputable def brickCol (p : ℝ × ℝ) : Int :=
  Int.floor (5 * (p.1 - (brickRow p : ℝ) / 2) / 4)

private noncomputable def brickColor (p : ℝ × ℝ) : Fin 7 :=
  ⟨((brickCol p + 3 * brickRow p) % 7).toNat, by
    have h1 : 0 ≤ (brickCol p + 3 * brickRow p) % 7 := Int.emod_nonneg _ (by decide)
    have h2 : (brickCol p + 3 * brickRow p) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

private theorem brickRow_bounds (p : ℝ × ℝ) :
    (11 : ℝ) / 20 * (brickRow p : ℝ) ≤ p.2 ∧
      p.2 < (11 : ℝ) / 20 * ((brickRow p : ℝ) + 1) := by
  have h1 : (brickRow p : ℝ) ≤ 20 * p.2 / 11 := Int.floor_le (20 * p.2 / 11)
  have h2 : 20 * p.2 / 11 < (brickRow p : ℝ) + 1 := Int.lt_floor_add_one (20 * p.2 / 11)
  constructor <;> linarith

private theorem brickCol_bounds (p : ℝ × ℝ) :
    (4 : ℝ) / 5 * (brickCol p : ℝ) + (brickRow p : ℝ) / 2 ≤ p.1 ∧
      p.1 < (4 : ℝ) / 5 * ((brickCol p : ℝ) + 1) + (brickRow p : ℝ) / 2 := by
  have h1 : (brickCol p : ℝ) ≤ 5 * (p.1 - (brickRow p : ℝ) / 2) / 4 :=
    Int.floor_le (5 * (p.1 - (brickRow p : ℝ) / 2) / 4)
  have h2 : 5 * (p.1 - (brickRow p : ℝ) / 2) / 4 < (brickCol p : ℝ) + 1 :=
    Int.lt_floor_add_one (5 * (p.1 - (brickRow p : ℝ) / 2) / 4)
  constructor <;> linarith

private theorem part3_seven_coloring : Nonempty (unitDistGraph.Coloring (Fin 7)) := by
  refine ⟨SimpleGraph.Coloring.mk brickColor ?_⟩
  intro p q hadj hcol
  have hdist : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := hadj
  have hdx_sq : (p.1 - q.1) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ (p.2 - q.2) ^ 2 := sq_nonneg _
    linarith only [hdist, h0]
  have hdy_sq : (p.2 - q.2) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ (p.1 - q.1) ^ 2 := sq_nonneg _
    linarith only [hdist, h0]
  have hdx_le : p.1 - q.1 ≤ 1 := by nlinarith only [hdx_sq]
  have hdx_ge : -1 ≤ p.1 - q.1 := by nlinarith only [hdx_sq]
  have hdy_le : p.2 - q.2 ≤ 1 := by nlinarith only [hdy_sq]
  have hdy_ge : -1 ≤ p.2 - q.2 := by nlinarith only [hdy_sq]
  let dj : Int := brickRow p - brickRow q
  let di : Int := brickCol p - brickCol q
  have hdj_cast : (dj : ℝ) = (brickRow p : ℝ) - (brickRow q : ℝ) := by
    simp only [dj, Int.cast_sub]
  have hdi_cast : (di : ℝ) = (brickCol p : ℝ) - (brickCol q : ℝ) := by
    simp only [di, Int.cast_sub]
  have hrp := brickRow_bounds p
  have hrq := brickRow_bounds q
  have hcp := brickCol_bounds p
  have hcq := brickCol_bounds q
  have hdy_lo : (11 : ℝ) / 20 * ((dj : ℝ) - 1) < p.2 - q.2 := by linarith
  have hdy_hi : p.2 - q.2 < (11 : ℝ) / 20 * ((dj : ℝ) + 1) := by linarith
  have hdx_lo : (4 : ℝ) / 5 * ((di : ℝ) - 1) + (dj : ℝ) / 2 < p.1 - q.1 := by linarith
  have hdx_hi : p.1 - q.1 < (4 : ℝ) / 5 * ((di : ℝ) + 1) + (dj : ℝ) / 2 := by linarith
  have hdj_le2 : dj ≤ 2 := by
    by_contra h
    have h3 : (3 : Int) ≤ dj := by omega
    have h3r : (3 : ℝ) ≤ (dj : ℝ) := by exact_mod_cast h3
    linarith
  have hdj_ge2 : -2 ≤ dj := by
    by_contra h
    have h3 : dj ≤ -3 := by omega
    have h3r : (dj : ℝ) ≤ -3 := by exact_mod_cast h3
    linarith
  have hmod : (di + 3 * dj) % 7 = 0 := by
    have hval : ((brickCol p + 3 * brickRow p) % 7).toNat =
        ((brickCol q + 3 * brickRow q) % 7).toNat := congrArg Fin.val hcol
    have hp0 : 0 ≤ (brickCol p + 3 * brickRow p) % 7 := Int.emod_nonneg _ (by decide)
    have hq0 : 0 ≤ (brickCol q + 3 * brickRow q) % 7 := Int.emod_nonneg _ (by decide)
    have hmod_eq : (brickCol p + 3 * brickRow p) % 7 = (brickCol q + 3 * brickRow q) % 7 := by
      omega
    have hdiff : di + 3 * dj = (brickCol p + 3 * brickRow p) - (brickCol q + 3 * brickRow q) := by
      dsimp only [di, dj]
      omega
    omega
  have hdj_cases : dj = -2 ∨ dj = -1 ∨ dj = 0 ∨ dj = 1 ∨ dj = 2 := by omega
  rcases hdj_cases with h | h | h | h | h
  · -- dj = -2
    have hdj_r : (dj : ℝ) = -2 := by exact_mod_cast h
    have hdi_cases : di ≤ -1 ∨ 6 ≤ di := by omega
    rcases hdi_cases with hi | hi
    · have hir : (di : ℝ) ≤ -1 := by exact_mod_cast hi
      linarith
    · have hir : (6 : ℝ) ≤ (di : ℝ) := by exact_mod_cast hi
      linarith
  · -- dj = -1
    have hdj_r : (dj : ℝ) = -1 := by exact_mod_cast h
    have hdi_cases : di ≤ -4 ∨ 3 ≤ di := by omega
    rcases hdi_cases with hi | hi
    · have hir : (di : ℝ) ≤ -4 := by exact_mod_cast hi
      linarith
    · have hir : (3 : ℝ) ≤ (di : ℝ) := by exact_mod_cast hi
      linarith
  · -- dj = 0
    have hdj_r : (dj : ℝ) = 0 := by exact_mod_cast h
    have hdi_cases : di = 0 ∨ 7 ≤ di ∨ di ≤ -7 := by omega
    rcases hdi_cases with hi | hi | hi
    · have hir : (di : ℝ) = 0 := by exact_mod_cast hi
      have hdx_abs_lt : (p.1 - q.1) ^ 2 < (4 / 5 : ℝ) ^ 2 := by
        nlinarith only [hdx_lo, hdx_hi, hdj_r, hir]
      have hdy_abs_lt : (p.2 - q.2) ^ 2 < (11 / 20 : ℝ) ^ 2 := by
        nlinarith only [hdy_lo, hdy_hi, hdj_r]
      linarith only [hdist, hdx_abs_lt, hdy_abs_lt]
    · have hir : (7 : ℝ) ≤ (di : ℝ) := by exact_mod_cast hi
      linarith
    · have hir : (di : ℝ) ≤ -7 := by exact_mod_cast hi
      linarith
  · -- dj = 1
    have hdj_r : (dj : ℝ) = 1 := by exact_mod_cast h
    have hdi_cases : di ≤ -3 ∨ 4 ≤ di := by omega
    rcases hdi_cases with hi | hi
    · have hir : (di : ℝ) ≤ -3 := by exact_mod_cast hi
      linarith
    · have hir : (4 : ℝ) ≤ (di : ℝ) := by exact_mod_cast hi
      linarith
  · -- dj = 2
    have hdj_r : (dj : ℝ) = 2 := by exact_mod_cast h
    have hdi_cases : di ≤ -6 ∨ 1 ≤ di := by omega
    rcases hdi_cases with hi | hi
    · have hir : (di : ℝ) ≤ -6 := by exact_mod_cast hi
      linarith
    · have hir : (1 : ℝ) ≤ (di : ℝ) := by exact_mod_cast hi
      linarith

private theorem part3_finite_seven_coloring :
    ∀ (n : Nat) (f : Fin n → ℝ × ℝ), Nonempty ((unitDistGraph.comap f).Coloring (Fin 7)) := by
  intro n f
  rcases part3_seven_coloring with ⟨c⟩
  exact ⟨SimpleGraph.Coloring.mk (fun i => c (f i)) (fun h => c.valid h)⟩

/-! ### Section 4: Part 4 (Clique-Gluing & Critical-Degree Bottlenecks) -/

private theorem part4_clique_gluing :
    ∀ {V : Type} (G : SimpleGraph V) (A B : Set V) (k : Nat),
      (∀ v : V, v ∈ A ∨ v ∈ B) →
      (∀ u v : V, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
      (∀ u v : V, u ∈ A ∩ B → v ∈ A ∩ B → u ≠ v → G.Adj u v) →
      Nonempty ((G.induce A).Coloring (Fin k)) →
      Nonempty ((G.induce B).Coloring (Fin k)) →
      Nonempty (G.Coloring (Fin k)) := by
  classical
  intro V G A B k hcov hsep hclique hcA hcB
  rcases hcA with ⟨cA⟩
  rcases hcB with ⟨cB⟩
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun col : Fin k => ∃ v : V, ∃ hv : v ∈ A ∩ B, cB ⟨v, hv.2⟩ = col)
  have hS_ex : ∀ col : S, ∃ v : V, ∃ hv : v ∈ A ∩ B, cB ⟨v, hv.2⟩ = col.1 :=
    fun col => (Finset.mem_filter.mp col.2).2
  let g : S → Fin k := fun col =>
    let v := Classical.choose (hS_ex col)
    let hv := Classical.choose (Classical.choose_spec (hS_ex col))
    cA ⟨v, hv.1⟩
  have hg_eq : ∀ (v : V) (hv : v ∈ A ∩ B) (hmem : cB ⟨v, hv.2⟩ ∈ S),
      g ⟨cB ⟨v, hv.2⟩, hmem⟩ = cA ⟨v, hv.1⟩ := by
    intro v hv hmem
    let col : S := ⟨cB ⟨v, hv.2⟩, hmem⟩
    let v' := Classical.choose (hS_ex col)
    let hv' : v' ∈ A ∩ B := Classical.choose (Classical.choose_spec (hS_ex col))
    have hcb_eq : cB ⟨v', hv'.2⟩ = cB ⟨v, hv.2⟩ :=
      Classical.choose_spec (Classical.choose_spec (hS_ex col))
    have hv_eq : v' = v := by
      by_contra hne
      have hadj : G.Adj v' v := hclique v' v hv' hv hne
      exact cB.valid (v := ⟨v', hv'.2⟩) (w := ⟨v, hv.2⟩) hadj hcb_eq
    show cA ⟨v', hv'.1⟩ = cA ⟨v, hv.1⟩
    congr 1
    exact Subtype.ext hv_eq
  have hg_inj : Function.Injective g := by
    intro col1 col2 hEq
    let v1 := Classical.choose (hS_ex col1)
    let hv1 : v1 ∈ A ∩ B := Classical.choose (Classical.choose_spec (hS_ex col1))
    have hcb1 : cB ⟨v1, hv1.2⟩ = col1.1 :=
      Classical.choose_spec (Classical.choose_spec (hS_ex col1))
    let v2 := Classical.choose (hS_ex col2)
    let hv2 : v2 ∈ A ∩ B := Classical.choose (Classical.choose_spec (hS_ex col2))
    have hcb2 : cB ⟨v2, hv2.2⟩ = col2.1 :=
      Classical.choose_spec (Classical.choose_spec (hS_ex col2))
    have hv_eq : v1 = v2 := by
      by_contra hne
      have hadj : G.Adj v1 v2 := hclique v1 v2 hv1 hv2 hne
      exact cA.valid (v := ⟨v1, hv1.1⟩) (w := ⟨v2, hv2.1⟩) hadj hEq
    apply Subtype.ext
    rw [← hcb1, ← hcb2]
    congr 1
    exact Subtype.ext hv_eq
  let T : Finset (Fin k) := Finset.univ.image g
  have hT_card : T.card = S.card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
  have hSc_card : Sᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hT_card]
  have hcard_coe : Fintype.card (Sᶜ : Finset (Fin k)) = Fintype.card (Tᶜ : Finset (Fin k)) := by
    rw [Fintype.card_coe, Fintype.card_coe, hSc_card]
  let eComp : (Sᶜ : Finset (Fin k)) ≃ (Tᶜ : Finset (Fin k)) := Fintype.equivOfCardEq hcard_coe
  let σ : Fin k → Fin k := fun col =>
    if h : col ∈ S then g ⟨col, h⟩
    else (eComp ⟨col, Finset.mem_compl.mpr h⟩).1
  have hσ_inj : Function.Injective σ := by
    intro c1 c2 hEq
    by_cases h1 : c1 ∈ S <;> by_cases h2 : c2 ∈ S
    · simp only [σ, h1, h2, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hg_inj hEq)
    · simp only [σ, h1, h2, ↓reduceDIte] at hEq
      have hmemT : g ⟨c1, h1⟩ ∈ T := Finset.mem_image_of_mem g (Finset.mem_univ _)
      have hnotT : (eComp ⟨c2, Finset.mem_compl.mpr h2⟩).1 ∉ T :=
        Finset.mem_compl.mp (eComp ⟨c2, Finset.mem_compl.mpr h2⟩).2
      exact absurd (hEq ▸ hmemT) hnotT
    · simp only [σ, h1, h2, ↓reduceDIte] at hEq
      have hmemT : g ⟨c2, h2⟩ ∈ T := Finset.mem_image_of_mem g (Finset.mem_univ _)
      have hnotT : (eComp ⟨c1, Finset.mem_compl.mpr h1⟩).1 ∉ T :=
        Finset.mem_compl.mp (eComp ⟨c1, Finset.mem_compl.mpr h1⟩).2
      exact absurd (hEq.symm ▸ hmemT) hnotT
    · simp only [σ, h1, h2, ↓reduceDIte] at hEq
      have hsub : eComp ⟨c1, Finset.mem_compl.mpr h1⟩ = eComp ⟨c2, Finset.mem_compl.mpr h2⟩ :=
        Subtype.ext hEq
      exact congrArg Subtype.val (eComp.injective hsub)
  have hσ_agree : ∀ (v : V) (hv : v ∈ A ∩ B), σ (cB ⟨v, hv.2⟩) = cA ⟨v, hv.1⟩ := by
    intro v hv
    have hmem : cB ⟨v, hv.2⟩ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, rfl⟩⟩
    simp only [σ, hmem, ↓reduceDIte]
    exact hg_eq v hv hmem
  let f : V → Fin k := fun v =>
    if hv : v ∈ A then cA ⟨v, hv⟩
    else σ (cB ⟨v, (hcov v).resolve_left hv⟩)
  have hf_on_B : ∀ (v : V) (hvB : v ∈ B), f v = σ (cB ⟨v, hvB⟩) := by
    intro v hvB
    by_cases hvA : v ∈ A
    · simp only [f, hvA, ↓reduceDIte]
      exact (hσ_agree v ⟨hvA, hvB⟩).symm
    · simp only [f, hvA, ↓reduceDIte]
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro u v hadj
  rcases hsep u v hadj with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
  · simp only [f, huA, hvA, ↓reduceDIte]
    exact cA.valid (v := ⟨u, huA⟩) (w := ⟨v, hvA⟩) hadj
  · rw [hf_on_B u huB, hf_on_B v hvB]
    intro hEq
    exact cB.valid (v := ⟨u, huB⟩) (w := ⟨v, hvB⟩) hadj (hσ_inj hEq)

private theorem part4_critical_degree :
    ∀ (n k : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n),
      ¬ Nonempty (G.Coloring (Fin k)) →
      Nonempty ((G.induce {u : Fin n | u ≠ v}).Coloring (Fin k)) →
      k ≤ (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card := by
  intro n k G _ v hnot hdel
  rcases hdel with ⟨c⟩
  by_contra hlt
  let N : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => G.Adj v u)
  have hcard_lt : N.card < k := Nat.lt_of_not_ge hlt
  let used : Finset (Fin k) :=
    N.attach.image (fun u => c ⟨u.1, (G.ne_of_adj (Finset.mem_filter.mp u.2).2).symm⟩)
  have hused_le : used.card ≤ N.card := by
    calc used.card ≤ N.attach.card := Finset.card_image_le
      _ = N.card := Finset.card_attach
  have hused_lt : used.card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hex_free : ∃ col : Fin k, col ∉ used := by
    by_contra hall
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := by
      intro col _
      by_contra hmem
      exact hall ⟨col, hmem⟩
    have hle : (Finset.univ : Finset (Fin k)).card ≤ used.card := Finset.card_le_card hsub
    omega
  rcases hex_free with ⟨col, hcol_not⟩
  let f : Fin n → Fin k := fun u =>
    if hu : u = v then col else c ⟨u, hu⟩
  refine hnot ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y hadj
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy
    exact absurd hadj (G.loopless.irrefl _)
  · subst hx
    simp only [f, ↓reduceDIte, hy]
    intro hEq
    have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj⟩
    have hmem : c ⟨y, hy⟩ ∈ used :=
      Finset.mem_image.mpr ⟨⟨y, hyN⟩, Finset.mem_attach _ _, rfl⟩
    exact hcol_not (hEq ▸ hmem)
  · subst hy
    simp only [f, hx, ↓reduceDIte]
    intro hEq
    have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hadj.symm⟩
    have hmem : c ⟨x, hx⟩ ∈ used :=
      Finset.mem_image.mpr ⟨⟨x, hxN⟩, Finset.mem_attach _ _, rfl⟩
    exact hcol_not (hEq.symm ▸ hmem)
  · simp only [f, hx, hy, ↓reduceDIte]
    exact c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj

end OMA.P_mo_472444

theorem OMA.solution : type_of% @OMA.S_mo_472444.main :=
  ⟨⟨OMA.P_mo_472444.part1_triangle, OMA.P_mo_472444.part1_k4_free⟩,
    ⟨OMA.P_mo_472444.part2_moser_finite, OMA.P_mo_472444.part2_plane_not_3_colorable⟩,
    ⟨OMA.P_mo_472444.part3_seven_coloring, OMA.P_mo_472444.part3_finite_seven_coloring⟩,
    ⟨OMA.P_mo_472444.part4_clique_gluing, OMA.P_mo_472444.part4_critical_degree⟩⟩
