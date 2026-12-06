import OMAReductions.R_mo_463658_R1

/-!
Proof of `OMA.R_mo_463658_R1.H2`: if a `CellColouring w r` has no `positiveEdge`
crossing from `(0, r + 1)` to `(w + 2, r + 1)`, then it must contain a
monochromatic 4-connected internal `arm`.

We argue by contraposition: assuming `¬ arm a`, we define a lower cell region
`inS` separating the bottom row `y = 0` and left/right lower halves from the top
row `y = 2r + 1` and upper halves by removing the top-connected `true` cells and
adding the bottom-connected `false` cells. Every 4-adjacent boundary of `inS`
corresponds to a `positiveEdge`. A deterministic, injective wall-following walk
along `∂ inS` starting from `(1, r + 1)` facing East cannot leave through the
top, bottom, or left boundaries and cannot enter a cycle, so it must reach
`(w + 2, r + 1)`, yielding `crossing a`.
-/

namespace OMA.P_mo_463658_R1_H2

open OMA.S_mo_463658
open scoped Classical

private lemma adjacent_symm {u v : Vertex} (h : adjacent u v) : adjacent v u := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private lemma adjacent_y_diff {u v : Vertex} (h : adjacent u v) :
    v.2 = u.2 ∨ v.2 = u.2 + 1 ∨ u.2 = v.2 + 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma ivt_up {w r : ℕ} {a : CellColouring w r} {b : Bool} {u v : Vertex}
    (hreach : Relation.ReflTransGen
      (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = b) ∧
                  (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour a q.1 q.2 = b) ∧
                  adjacent p q) u v)
    (k : ℕ) (huk : u.2 ≤ k) (hkv : k ≤ v.2)
    (hv : 1 ≤ v.1 ∧ v.1 ≤ w ∧ v.2 < 2 * r + 2 ∧ colour a v.1 v.2 = b) :
    ∃ x : ℕ, accessible a b (x, k) v := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have heq : v.2 = k := by omega
    refine ⟨v.1, ?_⟩
    have hv' : (v.1, k) = v := by ext <;> simp [heq]
    rw [hv']
    exact ⟨hv, hv, Relation.ReflTransGen.refl⟩
  | @head p m hstep hrest ih =>
    by_cases hmk : m.2 ≤ k
    · exact ih hmk
    · have hdy := adjacent_y_diff hstep.2.2
      have hpk : p.2 = k := by omega
      refine ⟨p.1, ?_⟩
      have hp' : (p.1, k) = p := by ext <;> simp [hpk]
      rw [hp']
      exact ⟨hstep.1, hv, Relation.ReflTransGen.head hstep hrest⟩

private lemma ivt_down {w r : ℕ} {a : CellColouring w r} {b : Bool} {u v : Vertex}
    (hreach : Relation.ReflTransGen
      (fun p q => (1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ colour a p.1 p.2 = b) ∧
                  (1 ≤ q.1 ∧ q.1 ≤ w ∧ q.2 < 2 * r + 2 ∧ colour a q.1 q.2 = b) ∧
                  adjacent p q) u v)
    (k : ℕ) (hku : k ≤ u.2) (hvk : v.2 ≤ k)
    (hv : 1 ≤ v.1 ∧ v.1 ≤ w ∧ v.2 < 2 * r + 2 ∧ colour a v.1 v.2 = b) :
    ∃ x : ℕ, accessible a b (x, k) v := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have heq : v.2 = k := by omega
    refine ⟨v.1, ?_⟩
    have hv' : (v.1, k) = v := by ext <;> simp [heq]
    rw [hv']
    exact ⟨hv, hv, Relation.ReflTransGen.refl⟩
  | @head p m hstep hrest ih =>
    by_cases hkm : k ≤ m.2
    · exact ih hkm
    · have hdy := adjacent_y_diff hstep.2.2
      have hpk : p.2 = k := by omega
      refine ⟨p.1, ?_⟩
      have hp' : (p.1, k) = p := by ext <;> simp [hpk]
      rw [hp']
      exact ⟨hstep.1, hv, Relation.ReflTransGen.head hstep hrest⟩

private def Ttop {w r : ℕ} (a : CellColouring w r) (p : Vertex) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ ∃ x : ℕ, accessible a true p (x, 2 * r + 1)

private def Fbot {w r : ℕ} (a : CellColouring w r) (p : Vertex) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 < 2 * r + 2 ∧ ∃ x : ℕ, accessible a false p (x, 0)

private noncomputable def inS {w r : ℕ} (a : CellColouring w r) (x y : ℕ) : Bool :=
  decide ((colour a x y = true ∧ ¬ Ttop a (x, y)) ∨ Fbot a (x, y))

private lemma no_Ttop_le_r {w r : ℕ} {a : CellColouring w r} (hnarm : ¬ arm a)
    {p : Vertex} (hp : Ttop a p) : r + 2 ≤ p.2 := by
  by_contra hlt
  have hle : p.2 ≤ r + 1 := by omega
  rcases hp with ⟨_, _, _, y, hacc⟩
  obtain ⟨x, hx⟩ := ivt_up hacc.2.2 (r + 1) hle (by simp; omega) hacc.2.1
  exact hnarm ⟨x, y, Or.inl hx⟩

private lemma no_Fbot_ge_r1 {w r : ℕ} {a : CellColouring w r} (hnarm : ¬ arm a)
    {p : Vertex} (hp : Fbot a p) : p.2 + 1 ≤ r := by
  by_contra hlt
  have hge : r ≤ p.2 := by omega
  rcases hp with ⟨_, _, _, y, hacc⟩
  obtain ⟨x, hx⟩ := ivt_down hacc.2.2 r hge (by simp) hacc.2.1
  exact hnarm ⟨x, y, Or.inr hx⟩

private lemma colour_side {w r : ℕ} (a : CellColouring w r) {x y : ℕ}
    (hx : x = 0 ∨ x = w + 1) : colour a x y = decide (y ≤ r) := by
  unfold colour
  have hnot : ¬ (0 < x ∧ x ≤ w) := by omega
  simp [hnot]

private lemma inS_side {w r : ℕ} (a : CellColouring w r) {x y : ℕ}
    (hx : x = 0 ∨ x = w + 1) : inS a x y = decide (y ≤ r) := by
  have ht : ¬ Ttop a (x, y) := fun h => by rcases h with ⟨h1, h2, _⟩; omega
  have hf : ¬ Fbot a (x, y) := fun h => by rcases h with ⟨h1, h2, _⟩; omega
  simp [inS, ht, hf, colour_side a hx]

private lemma inS_bot {w r : ℕ} {a : CellColouring w r} (hnarm : ¬ arm a)
    {x : ℕ} (hx : x ≤ w + 1) : inS a x 0 = true := by
  by_cases hc : colour a x 0 = true
  · have ht : ¬ Ttop a (x, 0) := fun h => by have := no_Ttop_le_r hnarm h; simp at this
    simp [inS, hc, ht]
  · have hcf : colour a x 0 = false := Bool.eq_false_iff.mpr hc
    have h1 : 1 ≤ x ∧ x ≤ w := by
      by_contra hnot
      have hside : x = 0 ∨ x = w + 1 := by omega
      have := colour_side a (y := 0) hside
      simp [hcf] at this
    have hf : Fbot a (x, 0) :=
      ⟨h1.1, h1.2, by omega, x, ⟨⟨h1.1, h1.2, by omega, hcf⟩, ⟨h1.1, h1.2, by omega, hcf⟩, Relation.ReflTransGen.refl⟩⟩
    simp [inS, hf]

private lemma inS_top {w r : ℕ} {a : CellColouring w r} (hnarm : ¬ arm a)
    {x : ℕ} (hx : x ≤ w + 1) : inS a x (2 * r + 1) = false := by
  have hf : ¬ Fbot a (x, 2 * r + 1) := fun h => by
    have := no_Fbot_ge_r1 hnarm h
    simp at this
    omega
  by_cases hc : colour a x (2 * r + 1) = true
  · have h1 : 1 ≤ x ∧ x ≤ w := by
      by_contra hnot
      have hside : x = 0 ∨ x = w + 1 := by omega
      have hcs := colour_side a (y := 2 * r + 1) hside
      rw [hc] at hcs
      simp at hcs
      omega
    have ht : Ttop a (x, 2 * r + 1) :=
      ⟨h1.1, h1.2, by omega, x, ⟨⟨h1.1, h1.2, by omega, hc⟩, ⟨h1.1, h1.2, by omega, hc⟩, Relation.ReflTransGen.refl⟩⟩
    simp [inS, ht, hf]
  · simp [inS, hc, hf]

private lemma inS_adj_colour_ne {w r : ℕ} {a : CellColouring w r} (hnarm : ¬ arm a)
    {p q : Vertex} (hp1 : p.1 ≤ w + 1) (hp2 : p.2 < 2 * r + 2)
    (hq1 : q.1 ≤ w + 1) (hq2 : q.2 < 2 * r + 2)
    (hadj : adjacent p q) (hne : inS a p.1 p.2 ≠ inS a q.1 q.2) :
    colour a p.1 p.2 ≠ colour a q.1 q.2 := by
  suffices h : ∀ u v : Vertex, u.1 ≤ w + 1 → u.2 < 2 * r + 2 → v.1 ≤ w + 1 → v.2 < 2 * r + 2 →
      adjacent u v → inS a u.1 u.2 = true → inS a v.1 v.2 = false →
      colour a u.1 u.2 ≠ colour a v.1 v.2 by
    cases hu : inS a p.1 p.2 <;> cases hv : inS a q.1 q.2
    · simp [hu, hv] at hne
    · exact (h q p hq1 hq2 hp1 hp2 (adjacent_symm hadj) hv hu).symm
    · exact h p q hp1 hp2 hq1 hq2 hadj hu hv
    · simp [hu, hv] at hne
  intro u v hu1 hu2 hv1 hv2 huv huT hvF hc
  simp only [inS, decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and, not_not] at huT hvF
  by_cases hcu : colour a u.1 u.2 = true
  · have hcv : colour a v.1 v.2 = true := by rw [← hc, hcu]
    have hnuT : ¬ Ttop a u := by
      rcases huT with ⟨_, hnt⟩ | hf
      · exact hnt
      · exfalso
        rcases hf with ⟨_, _, _, _, hacc⟩
        have hcol := hacc.1.2.2.2
        rw [hcu] at hcol
        cases hcol
    have hvT : Ttop a v := hvF.1 hcv
    by_cases huIn : 1 ≤ u.1 ∧ u.1 ≤ w
    · rcases hvT with ⟨_, _, _, x, hacc⟩
      apply hnuT
      refine ⟨huIn.1, huIn.2, hu2, x, ?_⟩
      exact ⟨⟨huIn.1, huIn.2, hu2, hcu⟩, hacc.2.1,
        Relation.ReflTransGen.head ⟨⟨huIn.1, huIn.2, hu2, hcu⟩, hacc.1, huv⟩ hacc.2.2⟩
    · have huSide : u.1 = 0 ∨ u.1 = w + 1 := by omega
      have hcs := colour_side a (y := u.2) huSide
      rw [hcu] at hcs
      have hur : u.2 ≤ r := by simp at hcs; exact hcs
      have hvr : v.2 ≤ r := by
        rcases hvT with ⟨hv1', hv2', _⟩
        rcases huv with rfl | rfl | rfl | rfl <;> simp at * <;> omega
      have := no_Ttop_le_r hnarm hvT
      omega
  · have hcu' : colour a u.1 u.2 = false := Bool.eq_false_iff.mpr hcu
    have hcv : colour a v.1 v.2 = false := by rw [← hc, hcu']
    have hfu : Fbot a u := by
      rcases huT with ⟨hcol, _⟩ | hf
      · rw [hcu'] at hcol; cases hcol
      · exact hf
    have hnfv : ¬ Fbot a v := hvF.2
    by_cases hvIn : 1 ≤ v.1 ∧ v.1 ≤ w
    · rcases hfu with ⟨_, _, _, x, hacc⟩
      apply hnfv
      refine ⟨hvIn.1, hvIn.2, hv2, x, ?_⟩
      exact ⟨⟨hvIn.1, hvIn.2, hv2, hcv⟩, hacc.2.1,
        Relation.ReflTransGen.head ⟨⟨hvIn.1, hvIn.2, hv2, hcv⟩, hacc.1, adjacent_symm huv⟩ hacc.2.2⟩
    · have hvSide : v.1 = 0 ∨ v.1 = w + 1 := by omega
      have hcs := colour_side a (y := v.2) hvSide
      rw [hcv] at hcs
      have hvr : r + 1 ≤ v.2 := by simp at hcs; omega
      have hugt : r + 1 ≤ u.2 := by
        rcases hfu with ⟨hu1', hu2', _⟩
        rcases huv with rfl | rfl | rfl | rfl <;> simp at * <;> omega
      have := no_Fbot_ge_r1 hnarm hfu
      omega

private def stepPos (x y : ℕ) (d : Fin 4) : ℕ × ℕ :=
  match d with
  | 0 => (x + 1, y)
  | 1 => (x, y + 1)
  | 2 => (x - 1, y)
  | 3 => (x, y - 1)

private def stepBack (x y : ℕ) (d : Fin 4) : ℕ × ℕ :=
  match d with
  | 0 => (x - 1, y)
  | 1 => (x, y - 1)
  | 2 => (x + 1, y)
  | 3 => (x, y + 1)

private def behindCells (x y : ℕ) (d : Fin 4) : (ℕ × ℕ) × (ℕ × ℕ) :=
  match d with
  | 0 => ((x - 1, y - 1), (x - 1, y))
  | 1 => ((x, y - 1), (x - 1, y - 1))
  | 2 => ((x, y), (x, y - 1))
  | 3 => ((x - 1, y), (x, y))

private def aheadCells (x y : ℕ) (d : Fin 4) : (ℕ × ℕ) × (ℕ × ℕ) :=
  match d with
  | 0 => ((x, y - 1), (x, y))
  | 1 => ((x, y), (x - 1, y))
  | 2 => ((x - 1, y), (x - 1, y - 1))
  | 3 => ((x - 1, y - 1), (x, y - 1))

private def nextDirLocal (b00 b10 b11 b01 : Bool) (d : Fin 4) : Fin 4 :=
  let (ra, la) :=
    match d with
    | 0 => (b10, b11)
    | 1 => (b11, b01)
    | 2 => (b01, b00)
    | 3 => (b00, b10)
  match ra, la with
  | true, false => d
  | true, true => d + 1
  | false, _ => d + 3

private def behindLocal (b00 b10 b11 b01 : Bool) (d : Fin 4) : Bool × Bool :=
  match d with
  | 0 => (b00, b01)
  | 1 => (b10, b00)
  | 2 => (b11, b10)
  | 3 => (b01, b11)

private def aheadLocal (b00 b10 b11 b01 : Bool) (d : Fin 4) : Bool × Bool :=
  match d with
  | 0 => (b10, b11)
  | 1 => (b11, b01)
  | 2 => (b01, b00)
  | 3 => (b00, b10)

private lemma local_pres (b00 b10 b11 b01 : Bool) (d : Fin 4)
    (h : behindLocal b00 b10 b11 b01 d = (true, false)) :
    aheadLocal b00 b10 b11 b01 (nextDirLocal b00 b10 b11 b01 d) = (true, false) := by
  revert b00 b10 b11 b01 d h; decide

private lemma local_inj (b00 b10 b11 b01 : Bool) (d₁ d₂ : Fin 4)
    (h₁ : behindLocal b00 b10 b11 b01 d₁ = (true, false))
    (h₂ : behindLocal b00 b10 b11 b01 d₂ = (true, false))
    (heq : nextDirLocal b00 b10 b11 b01 d₁ = nextDirLocal b00 b10 b11 b01 d₂) :
    d₁ = d₂ := by
  revert b00 b10 b11 b01 d₁ d₂ h₁ h₂ heq; decide

private def nextDir (f : ℕ → ℕ → Bool) (x y : ℕ) (d : Fin 4) : Fin 4 :=
  nextDirLocal (f (x - 1) (y - 1)) (f x (y - 1)) (f x y) (f (x - 1) y) d

private lemma behind_stepPos {x y : ℕ} (_hx : 1 ≤ x) (_hy : 1 ≤ y) (d : Fin 4) :
    behindCells (stepPos x y d).1 (stepPos x y d).2 d = aheadCells x y d := by
  fin_cases d <;> simp [stepPos, behindCells, aheadCells]

private lemma stepBack_stepPos {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (d : Fin 4) :
    stepBack (stepPos x y d).1 (stepPos x y d).2 d = (x, y) := by
  fin_cases d <;> simp [stepPos, stepBack, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]

private lemma behind_eq_local (f : ℕ → ℕ → Bool) (x y : ℕ) (d : Fin 4) :
    (f (behindCells x y d).1.1 (behindCells x y d).1.2,
     f (behindCells x y d).2.1 (behindCells x y d).2.2) =
      behindLocal (f (x - 1) (y - 1)) (f x (y - 1)) (f x y) (f (x - 1) y) d := by
  fin_cases d <;> rfl

private lemma ahead_eq_local (f : ℕ → ℕ → Bool) (x y : ℕ) (d : Fin 4) :
    (f (aheadCells x y d).1.1 (aheadCells x y d).1.2,
     f (aheadCells x y d).2.1 (aheadCells x y d).2.2) =
      aheadLocal (f (x - 1) (y - 1)) (f x (y - 1)) (f x y) (f (x - 1) y) d := by
  fin_cases d <;> rfl

private lemma nextDir_pres {f : ℕ → ℕ → Bool} {x y : ℕ} {d : Fin 4}
    (h1 : f (behindCells x y d).1.1 (behindCells x y d).1.2 = true)
    (h2 : f (behindCells x y d).2.1 (behindCells x y d).2.2 = false) :
    let nd := nextDir f x y d
    f (aheadCells x y nd).1.1 (aheadCells x y nd).1.2 = true ∧
    f (aheadCells x y nd).2.1 (aheadCells x y nd).2.2 = false := by
  have hloc : behindLocal (f (x - 1) (y - 1)) (f x (y - 1)) (f x y) (f (x - 1) y) d = (true, false) := by
    rw [← behind_eq_local]; exact Prod.ext h1 h2
  have hres := local_pres _ _ _ _ d hloc
  rw [← ahead_eq_local] at hres
  exact ⟨congrArg Prod.fst hres, congrArg Prod.snd hres⟩

private lemma step_positiveEdge {w r : ℕ} {a : CellColouring w r} (hnarm : ¬ arm a)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ w + 1) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * r + 1)
    {nd : Fin 4}
    (ha1 : inS a (aheadCells x y nd).1.1 (aheadCells x y nd).1.2 = true)
    (ha2 : inS a (aheadCells x y nd).2.1 (aheadCells x y nd).2.2 = false)
    (hy_top : y = 2 * r + 1 → nd ≠ 1)
    (hy_bot : y = 1 → nd ≠ 3) :
    positiveEdge a (x, y) (stepPos x y nd) ∨ positiveEdge a (stepPos x y nd) (x, y) := by
  have hlt1 : nd = 1 → y < 2 * r + 1 := fun h => by
    by_contra hge
    exact hy_top (by omega) h
  have hgt3 : nd = 3 → 1 < y := fun h => by
    by_contra hle
    exact hy_bot (by omega) h
  fin_cases nd
  · simp only [stepPos]
    refine Or.inl (Or.inl ⟨rfl, by omega, hy1, hy2, ?_⟩)
    exact inS_adj_colour_ne hnarm (p := (x, y - 1)) (q := (x, y))
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inl (by ext <;> simp [Nat.sub_add_cancel hy1])))
      (by simp only [aheadCells] at ha1 ha2; rw [ha1, ha2]; decide)
  · have hlt := hlt1 rfl
    simp only [stepPos]
    refine Or.inl (Or.inr ⟨rfl, hx1, by omega, hy1, hlt, ?_⟩)
    exact inS_adj_colour_ne hnarm (p := (x - 1, y)) (q := (x, y))
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by ext <;> simp [Nat.sub_add_cancel hx1]))
      (by simp only [aheadCells] at ha1 ha2; rw [ha2, ha1]; decide)
  · simp only [stepPos]
    refine Or.inr (Or.inl ⟨by simp [Nat.sub_add_cancel hx1], by omega, hy1, hy2, ?_⟩)
    exact inS_adj_colour_ne hnarm (p := (x - 1, y - 1)) (q := (x - 1, y))
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr (Or.inl (by ext <;> simp [Nat.sub_add_cancel hy1])))
      (by simp only [aheadCells] at ha1 ha2; rw [ha2, ha1]; decide)
  · have hgt := hgt3 rfl
    simp only [stepPos]
    refine Or.inr (Or.inr ⟨by simp [Nat.sub_add_cancel hy1], hx1, by omega, by omega, by omega, ?_⟩)
    exact inS_adj_colour_ne hnarm (p := (x - 1, y - 1)) (q := (x, y - 1))
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by ext <;> simp [Nat.sub_add_cancel hx1]))
      (by simp only [aheadCells] at ha1 ha2; rw [ha1, ha2]; decide)

/-- Main theorem: failure of a `positiveEdge` crossing implies a monochromatic internal arm. -/
theorem solve : OMA.R_mo_463658_R1.H2 := by
  intro w r a hncross
  by_contra hnarm
  let State := Fin (w + 1) × Fin (2 * r + 1) × Fin 4
  let xpos (s : State) : ℕ := s.1.val + 1
  let ypos (s : State) : ℕ := s.2.1.val + 1
  let dir (s : State) : Fin 4 := s.2.2
  let validS (s : State) : Prop :=
    inS a (behindCells (xpos s) (ypos s) (dir s)).1.1 (behindCells (xpos s) (ypos s) (dir s)).1.2 = true ∧
    inS a (behindCells (xpos s) (ypos s) (dir s)).2.1 (behindCells (xpos s) (ypos s) (dir s)).2.2 = false
  have step_aux : ∀ s : State, validS s →
      (stepPos (xpos s) (ypos s) (nextDir (inS a) (xpos s) (ypos s) (dir s)) = (w + 2, r + 1)) ∨
      ∃ s' : State, validS s' ∧
        (xpos s', ypos s') = stepPos (xpos s) (ypos s) (nextDir (inS a) (xpos s) (ypos s) (dir s)) ∧
        dir s' = nextDir (inS a) (xpos s) (ypos s) (dir s) ∧
        (positiveEdge a (xpos s, ypos s) (xpos s', ypos s') ∨
         positiveEdge a (xpos s', ypos s') (xpos s, ypos s)) := by
    intro s hs
    set x := xpos s
    set y := ypos s
    set d := dir s
    set nd := nextDir (inS a) x y d
    have hx1 : 1 ≤ x := by simp [x, xpos]
    have hx2 : x ≤ w + 1 := by have := s.1.isLt; simp [x, xpos]; omega
    have hy1 : 1 ≤ y := by simp [y, ypos]
    have hy2 : y ≤ 2 * r + 1 := by have := s.2.1.isLt; simp [y, ypos]; omega
    obtain ⟨ha1, ha2⟩ := nextDir_pres hs.1 hs.2
    change inS a (aheadCells x y nd).1.1 (aheadCells x y nd).1.2 = true at ha1
    change inS a (aheadCells x y nd).2.1 (aheadCells x y nd).2.2 = false at ha2
    have hy_top : y = 2 * r + 1 → nd ≠ 1 := by
      intro hyend hnd
      rw [hnd] at ha1
      simp only [aheadCells, hyend] at ha1
      have := inS_top hnarm (x := x) (by omega)
      rw [this] at ha1; cases ha1
    have hy_bot : y = 1 → nd ≠ 3 := by
      intro hyend hnd
      rw [hnd] at ha2
      simp only [aheadCells, hyend] at ha2
      have := inS_bot hnarm (x := x) (by omega)
      rw [this] at ha2; cases ha2
    have hx_left : x = 1 → nd ≠ 2 := by
      intro hxend hnd
      rw [hnd] at ha1 ha2
      simp only [aheadCells, hxend] at ha1 ha2
      rw [inS_side a (Or.inl rfl)] at ha1 ha2
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha1 ha2
      omega
    by_cases hright : x = w + 1 ∧ nd = 0
    · left
      rcases hright with ⟨hxend, hnd⟩
      rw [hnd] at ha1 ha2
      simp only [aheadCells, hxend] at ha1 ha2
      rw [inS_side a (Or.inr rfl)] at ha1 ha2
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha1 ha2
      have hyr : y = r + 1 := by omega
      simp [stepPos, hnd, hxend, hyr]
    · right
      have hpedge := step_positiveEdge hnarm hx1 hx2 hy1 hy2 ha1 ha2 hy_top hy_bot
      have hnd0 : nd = 0 → x ≤ w := fun h => by by_contra hge; exact hright ⟨by omega, h⟩
      have hnd2 : nd = 2 → 1 < x := fun h => by by_contra hle; exact hx_left (by omega) h
      have hnd1 : nd = 1 → y < 2 * r + 1 := fun h => by by_contra hge; exact hy_top (by omega) h
      have hnd3 : nd = 3 → 1 < y := fun h => by by_contra hle; exact hy_bot (by omega) h
      set p := stepPos x y nd
      have hp_eq : p = stepPos x y nd := rfl
      have hp1 : 1 ≤ p.1 ∧ p.1 ≤ w + 1 := by
        rw [hp_eq]
        rcases (by omega : nd.val = 0 ∨ nd.val = 1 ∨ nd.val = 2 ∨ nd.val = 3) with h | h | h | h
        · have hnd : nd = 0 := Fin.ext h
          have := hnd0 hnd; rw [hnd]; simp [stepPos]; omega
        · have hnd : nd = 1 := Fin.ext h
          rw [hnd]; simp [stepPos]; omega
        · have hnd : nd = 2 := Fin.ext h
          have := hnd2 hnd; rw [hnd]; simp [stepPos]; omega
        · have hnd : nd = 3 := Fin.ext h
          rw [hnd]; simp [stepPos]; omega
      have hp2 : 1 ≤ p.2 ∧ p.2 ≤ 2 * r + 1 := by
        rw [hp_eq]
        rcases (by omega : nd.val = 0 ∨ nd.val = 1 ∨ nd.val = 2 ∨ nd.val = 3) with h | h | h | h
        · have hnd : nd = 0 := Fin.ext h
          rw [hnd]; simp [stepPos]; omega
        · have hnd : nd = 1 := Fin.ext h
          have := hnd1 hnd; rw [hnd]; simp [stepPos]; omega
        · have hnd : nd = 2 := Fin.ext h
          rw [hnd]; simp [stepPos]; omega
        · have hnd : nd = 3 := Fin.ext h
          have := hnd3 hnd; rw [hnd]; simp [stepPos]; omega
      let s' : State := (⟨p.1 - 1, by omega⟩, ⟨p.2 - 1, by omega⟩, nd)
      have hxp : xpos s' = p.1 := by simp [s', xpos]; omega
      have hyp : ypos s' = p.2 := by simp [s', ypos]; omega
      have hbh := behind_stepPos hx1 hy1 nd
      have hval : validS s' := by
        dsimp only [validS]
        rw [hxp, hyp]
        change inS a (behindCells p.1 p.2 nd).1.1 (behindCells p.1 p.2 nd).1.2 = true ∧
               inS a (behindCells p.1 p.2 nd).2.1 (behindCells p.1 p.2 nd).2.2 = false
        rw [show p = stepPos x y nd from rfl, hbh]
        exact ⟨ha1, ha2⟩
      refine ⟨s', hval, Prod.ext hxp hyp, rfl, ?_⟩
      rwa [hxp, hyp]
  -- Start state (1, r + 1, 0)
  let s0 : State := (⟨0, Nat.zero_lt_succ w⟩, ⟨r, by omega⟩, 0)
  have hs0_x : xpos s0 = 1 := rfl
  have hs0_y : ypos s0 = r + 1 := rfl
  have hs0_d : dir s0 = 0 := rfl
  have hs0_val : validS s0 := by
    dsimp only [validS]
    rw [hs0_x, hs0_y, hs0_d]
    simp only [behindCells, Nat.sub_self, Nat.add_sub_cancel]
    rw [inS_side a (Or.inl rfl), inS_side a (Or.inl rfl)]
    simp
  have hstart_edge : positiveEdge a (0, r + 1) (xpos s0, ypos s0) := by
    rw [hs0_x, hs0_y]
    refine Or.inl ⟨rfl, by omega, by omega, by omega, ?_⟩
    rw [colour_side a (Or.inl rfl), colour_side a (Or.inl rfl)]
    simp
  -- Reachable sequence from s0 while avoiding (w + 2, r + 1)
  have no_exit : ∀ s : State, validS s →
      Relation.ReflTransGen (fun u v => positiveEdge a u v ∨ positiveEdge a v u) (0, r + 1) (xpos s, ypos s) →
      stepPos (xpos s) (ypos s) (nextDir (inS a) (xpos s) (ypos s) (dir s)) ≠ (w + 2, r + 1) := by
    intro s hs hreach hhit
    apply hncross
    -- If it hits (w+2, r+1), step_positiveEdge gives the edge from (xpos s, ypos s) to (w+2, r+1)
    set x := xpos s
    set y := ypos s
    set d := dir s
    set nd := nextDir (inS a) x y d
    obtain ⟨ha1, ha2⟩ := nextDir_pres hs.1 hs.2
    change inS a (aheadCells x y nd).1.1 (aheadCells x y nd).1.2 = true at ha1
    change inS a (aheadCells x y nd).2.1 (aheadCells x y nd).2.2 = false at ha2
    have hx1 : 1 ≤ x := by simp [x, xpos]
    have hx2 : x ≤ w + 1 := by have := s.1.isLt; simp [x, xpos]; omega
    have hy1 : 1 ≤ y := by simp [y, ypos]
    have hy2 : y ≤ 2 * r + 1 := by have := s.2.1.isLt; simp [y, ypos]; omega
    have hy_top : y = 2 * r + 1 → nd ≠ 1 := by
      intro hyend hnd; rw [hnd] at ha1; simp only [aheadCells, hyend] at ha1
      have := inS_top hnarm (x := x) (by omega); rw [this] at ha1; cases ha1
    have hy_bot : y = 1 → nd ≠ 3 := by
      intro hyend hnd; rw [hnd] at ha2; simp only [aheadCells, hyend] at ha2
      have := inS_bot hnarm (x := x) (by omega); rw [this] at ha2; cases ha2
    have hpedge := step_positiveEdge hnarm hx1 hx2 hy1 hy2 ha1 ha2 hy_top hy_bot
    rw [hhit] at hpedge
    exact Relation.ReflTransGen.tail hreach hpedge
  -- Construct infinite sequence f : ℕ → State
  let nextS (s : State) : State :=
    if h : validS s ∧
        stepPos (xpos s) (ypos s) (nextDir (inS a) (xpos s) (ypos s) (dir s)) ≠ (w + 2, r + 1) then
      Classical.choose ((step_aux s h.1).resolve_left h.2)
    else s
  let f : ℕ → State := fun n => nextS^[n] s0
  have hf_inv : ∀ n : ℕ, validS (f n) ∧
      Relation.ReflTransGen (fun u v => positiveEdge a u v ∨ positiveEdge a v u) (0, r + 1) (xpos (f n), ypos (f n)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hs0_val, Relation.ReflTransGen.single (Or.inl hstart_edge)⟩
    | succ n ih =>
      have hne := no_exit (f n) ih.1 ih.2
      have hcond : validS (f n) ∧
          stepPos (xpos (f n)) (ypos (f n)) (nextDir (inS a) (xpos (f n)) (ypos (f n)) (dir (f n))) ≠ (w + 2, r + 1) :=
        ⟨ih.1, hne⟩
      have hspec := Classical.choose_spec ((step_aux (f n) hcond.1).resolve_left hcond.2)
      have hfn1 : f (n + 1) = nextS (f n) := Function.iterate_succ_apply' nextS n s0
      rw [hfn1]
      dsimp only [nextS]
      rw [dif_pos hcond]
      exact ⟨hspec.1, Relation.ReflTransGen.tail ih.2 hspec.2.2.2⟩
  have hf_step : ∀ n : ℕ,
      (xpos (f (n + 1)), ypos (f (n + 1))) =
        stepPos (xpos (f n)) (ypos (f n)) (nextDir (inS a) (xpos (f n)) (ypos (f n)) (dir (f n))) ∧
      dir (f (n + 1)) = nextDir (inS a) (xpos (f n)) (ypos (f n)) (dir (f n)) := by
    intro n
    have ih := hf_inv n
    have hne := no_exit (f n) ih.1 ih.2
    have hcond : validS (f n) ∧
        stepPos (xpos (f n)) (ypos (f n)) (nextDir (inS a) (xpos (f n)) (ypos (f n)) (dir (f n))) ≠ (w + 2, r + 1) :=
      ⟨ih.1, hne⟩
    have hspec := Classical.choose_spec ((step_aux (f n) hcond.1).resolve_left hcond.2)
    have hfn1 : f (n + 1) = nextS (f n) := Function.iterate_succ_apply' nextS n s0
    rw [hfn1]
    dsimp only [nextS]
    rw [dif_pos hcond]
    exact ⟨hspec.2.1, hspec.2.2.1⟩
  -- Injectivity of f via pigeonhole + no predecessor for s0 + local injectivity
  have hcoll : ∃ i : ℕ, ∃ j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨i, j, hlt, heq⟩
    · exact ⟨j, i, hlt, heq.symm⟩
  let i0 := Nat.find hcoll
  have hi0_spec : ∃ j : ℕ, i0 < j ∧ f i0 = f j := Nat.find_spec hcoll
  rcases hi0_spec with ⟨j, hij, hfeq⟩
  rcases Nat.eq_zero_or_pos i0 with hi0 | hi0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hstep := hf_step m
    have hfm : f 0 = s0 := rfl
    rw [hi0] at hfeq
    rw [← hfeq, hfm, hs0_x, hs0_y, hs0_d] at hstep
    have hnd : nextDir (inS a) (xpos (f m)) (ypos (f m)) (dir (f m)) = 0 := hstep.2.symm
    have hpos := hstep.1
    rw [hnd] at hpos
    simp only [stepPos] at hpos
    have hx_ge : 1 ≤ xpos (f m) := by simp [xpos]
    have hx_eq : xpos (f m) + 1 = 1 := congrArg Prod.fst hpos |>.symm
    omega
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i0 ≠ 0)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [hk_eq] at hfeq
    have hk := hf_step k
    have hm := hf_step m
    rw [hfeq] at hk
    have hnd_eq : nextDir (inS a) (xpos (f k)) (ypos (f k)) (dir (f k)) =
        nextDir (inS a) (xpos (f m)) (ypos (f m)) (dir (f m)) := hk.2.symm.trans hm.2
    have hpos_eq : stepPos (xpos (f k)) (ypos (f k)) (nextDir (inS a) (xpos (f k)) (ypos (f k)) (dir (f k))) =
        stepPos (xpos (f m)) (ypos (f m)) (nextDir (inS a) (xpos (f m)) (ypos (f m)) (dir (f m))) :=
      hk.1.symm.trans hm.1
    rw [hnd_eq] at hpos_eq
    have hxk1 : 1 ≤ xpos (f k) := by simp [xpos]
    have hyk1 : 1 ≤ ypos (f k) := by simp [ypos]
    have hxm1 : 1 ≤ xpos (f m) := by simp [xpos]
    have hym1 : 1 ≤ ypos (f m) := by simp [ypos]
    have hxy : (xpos (f k), ypos (f k)) = (xpos (f m), ypos (f m)) := by
      have h1 := stepBack_stepPos hxk1 hyk1 (nextDir (inS a) (xpos (f m)) (ypos (f m)) (dir (f m)))
      have h2 := stepBack_stepPos hxm1 hym1 (nextDir (inS a) (xpos (f m)) (ypos (f m)) (dir (f m)))
      rw [← h1, ← h2, hpos_eq]
    have hx_eq : xpos (f k) = xpos (f m) := congrArg Prod.fst hxy
    have hy_eq : ypos (f k) = ypos (f m) := congrArg Prod.snd hxy
    have hvk := (hf_inv k).1
    have hvm := (hf_inv m).1
    have hd_eq : dir (f k) = dir (f m) := by
      dsimp only [validS] at hvk hvm
      have hvk' : behindLocal (inS a (xpos (f k) - 1) (ypos (f k) - 1))
          (inS a (xpos (f k)) (ypos (f k) - 1)) (inS a (xpos (f k)) (ypos (f k)))
          (inS a (xpos (f k) - 1) (ypos (f k))) (dir (f k)) = (true, false) := by
        rw [← behind_eq_local]; exact Prod.ext hvk.1 hvk.2
      have hvm' : behindLocal (inS a (xpos (f m) - 1) (ypos (f m) - 1))
          (inS a (xpos (f m)) (ypos (f m) - 1)) (inS a (xpos (f m)) (ypos (f m)))
          (inS a (xpos (f m) - 1) (ypos (f m))) (dir (f m)) = (true, false) := by
        rw [← behind_eq_local]; exact Prod.ext hvm.1 hvm.2
      rw [← hx_eq, ← hy_eq] at hvm' hnd_eq
      exact local_inj _ _ _ _ (dir (f k)) (dir (f m)) hvk' hvm' hnd_eq
    have hstate_eq : f k = f m :=
      Prod.ext (Fin.ext (by have : (f k).1.val + 1 = (f m).1.val + 1 := hx_eq; omega))
        (Prod.ext (Fin.ext (by have : (f k).2.1.val + 1 = (f m).2.1.val + 1 := hy_eq; omega)) hd_eq)
    exact Nat.find_min hcoll (by omega : k < i0) ⟨m, by omega, hstate_eq⟩

end OMA.P_mo_463658_R1_H2

/-- `mo-463658.R1.H2`: failure of a positive-edge interface crossing implies a monochromatic arm. -/
theorem OMA.solution : OMA.R_mo_463658_R1.H2 :=
  OMA.P_mo_463658_R1_H2.solve
