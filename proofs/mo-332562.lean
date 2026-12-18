import OMAStatements.S_mo_332562
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_332562

/-! ## Section 1: Basic Counting and Odd-Cycle Local Laws -/

private lemma proper3_of_orbit {k : ℕ} (L : List (Fin 5 × Fin k × Fin k))
    (c : (Fin 5 × Fin k) → TileColor)
    (h : (List.finRange 5).all (fun s =>
      L.all (fun e => decide (c (s, e.2.1) ≠ c (s + e.1, e.2.2)))) = true) :
    IsProper3Coloring (rotAdj L) c := by
  intro u v huv
  simp only [rotAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at huv
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  rcases huv with ⟨e, heL, ⟨⟨hu2, hv1⟩, hv2⟩ | ⟨⟨hv2, hu1⟩, hu2⟩⟩
  · have hne := h u.1 e heL
    have hu : u = (u.1, e.2.1) := Prod.ext rfl hu2
    have hv : v = (u.1 + e.1, e.2.2) := Prod.ext hv1 hv2
    rw [hu, hv]; exact hne
  · have hne := h v.1 e heL
    have hv : v = (v.1, e.2.1) := Prod.ext rfl hv2
    have hu : u = (v.1 + e.1, e.2.2) := Prod.ext hu1 hu2
    rw [hu, hv]; exact hne.symm

private lemma redCount_add_nonRedCount {V : Type*} [Fintype V] (c : V → TileColor) :
    redCount c + nonRedCount c = Fintype.card V := by
  simpa [redCount, nonRedCount] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v => c v = TileColor.red)

private lemma redCount_eq_sum_indRed {V : Type*} [Fintype V] (c : V → TileColor) :
    redCount c = ∑ v : V, indRed c v := by
  simp only [redCount, indRed, Finset.card_filter]

private lemma indRed_edge_le_one {V : Type*} {adj : V → V → Prop} {c : V → TileColor}
    (hc : IsProper3Coloring adj c) {u v : V} (huv : adj u v) :
    indRed c u + indRed c v ≤ 1 := by
  have hne := hc u v huv
  unfold indRed
  cases hu : c u <;> cases hv : c v <;> simp_all

private lemma indRed_triangle_eq_one {V : Type*} {adj : V → V → Prop} {c : V → TileColor}
    (hc : IsProper3Coloring adj c) {a b d : V} (ht : IsTriangle adj a b d) :
    indRed c a + indRed c b + indRed c d = 1 := by
  have hab := hc a b ht.1
  have hbd := hc b d ht.2.1
  have hda := hc d a ht.2.2
  unfold indRed
  cases ha : c a <;> cases hb : c b <;> cases hd : c d <;> simp_all

private lemma indRed_fiveCycle_bounds {V : Type*} {adj : V → V → Prop} {c : V → TileColor}
    (hc : IsProper3Coloring adj c) {v₀ v₁ v₂ v₃ v₄ : V} (h5 : IsFiveCycle adj v₀ v₁ v₂ v₃ v₄) :
    1 ≤ indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ ∧
    indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ ≤ 2 := by
  have h01 := hc v₀ v₁ h5.1
  have h12 := hc v₁ v₂ h5.2.1
  have h23 := hc v₂ v₃ h5.2.2.1
  have h34 := hc v₃ v₄ h5.2.2.2.1
  have h40 := hc v₄ v₀ h5.2.2.2.2
  constructor
  · by_contra hlt
    have hsum0 : indRed c v₀ + indRed c v₁ + indRed c v₂ + indRed c v₃ + indRed c v₄ = 0 := by
      omega
    have h0 : c v₀ ≠ TileColor.red := by
      intro h; simp [indRed, h] at hsum0
    have h1 : c v₁ ≠ TileColor.red := by
      intro h; simp [indRed, h] at hsum0
    have h2 : c v₂ ≠ TileColor.red := by
      intro h; simp [indRed, h] at hsum0
    have h3 : c v₃ ≠ TileColor.red := by
      intro h; simp [indRed, h] at hsum0
    have h4 : c v₄ ≠ TileColor.red := by
      intro h; simp [indRed, h] at hsum0
    cases c0 : c v₀ <;> cases c1 : c v₁ <;> cases c2 : c v₂ <;>
      cases c3 : c v₃ <;> cases c4 : c v₄ <;> simp_all
  · have e01 := indRed_edge_le_one hc h5.1
    have e12 := indRed_edge_le_one hc h5.2.1
    have e23 := indRed_edge_le_one hc h5.2.2.1
    by_cases h4 : c v₄ = TileColor.red
    · have h0 : c v₀ ≠ TileColor.red := fun h => h40 (h4.trans h.symm)
      have h3 : c v₃ ≠ TileColor.red := fun h => h34 (h.trans h4.symm)
      have hi0 : indRed c v₀ = 0 := by simp [indRed, h0]
      have hi3 : indRed c v₃ = 0 := by simp [indRed, h3]
      have hi4 : indRed c v₄ = 1 := by simp [indRed, h4]
      omega
    · have hi4 : indRed c v₄ = 0 := by simp [indRed, h4]
      omega

private lemma no_proper2Coloring_of_triangle {V : Type*} {adj : V → V → Prop}
    {a b d : V} (ht : IsTriangle adj a b d) :
    ¬ ∃ c₂ : V → Bool, IsProper2Coloring adj c₂ := by
  rintro ⟨c₂, hc₂⟩
  have h1 := hc₂ a b ht.1
  have h2 := hc₂ b d ht.2.1
  have h3 := hc₂ d a ht.2.2
  cases ha : c₂ a <;> cases hb : c₂ b <;> cases hd : c₂ d <;> simp_all

/-! ## Section 2: Part 1 — Universal 4-Regular Ceiling & Non-Bipartite Gap -/

private lemma four_regular_balance {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    4 * redCount c +
      ∑ v ∈ Finset.univ.filter (fun v => c v ≠ TileColor.red),
        ((Finset.univ.filter (fun u => c u ≠ TileColor.red)).filter (fun u => adj v u)).card =
      4 * nonRedCount c := by
  let R : Finset V := Finset.univ.filter (fun v => c v = TileColor.red)
  let N : Finset V := Finset.univ.filter (fun v => c v ≠ TileColor.red)
  have hsym := hreg.2.1
  have hdeg := hreg.2.2
  have hR_sum : ∑ u ∈ R, (N.filter (fun v => adj u v)).card = 4 * R.card := by
    have hpt : ∀ u ∈ R, (N.filter (fun v => adj u v)).card = 4 := by
      intro u hu
      have huR : c u = TileColor.red := (Finset.mem_filter.mp hu).2
      have hfilt : N.filter (fun v => adj u v) = Finset.univ.filter (fun v => adj u v) := by
        ext v
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun huv => ⟨fun hv => hc u v huv (huR.trans hv.symm), huv⟩⟩
      rw [hfilt, hdeg u]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap : ∑ u ∈ R, (N.filter (fun v => adj u v)).card =
      ∑ v ∈ N, (R.filter (fun u => adj v u)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : adj u v
    · simp [huv, hsym u v huv]
    · have hvu : ¬ adj v u := fun h => huv (hsym v u h)
      simp [huv, hvu]
  have hN_split : ∀ v ∈ N,
      (R.filter (fun u => adj v u)).card + (N.filter (fun u => adj v u)).card = 4 := by
    intro v _
    have h1 : R.filter (fun u => adj v u) =
        (Finset.univ.filter (fun u => adj v u)).filter (fun u => c u = TileColor.red) := by
      ext u; simp [R, and_comm]
    have h2 : N.filter (fun u => adj v u) =
        (Finset.univ.filter (fun u => adj v u)).filter (fun u => c u ≠ TileColor.red) := by
      ext u; simp [N, and_comm]
    rw [h1, h2, Finset.card_filter_add_card_filter_not, hdeg v]
  have hN_sum : ∑ v ∈ N, ((R.filter (fun u => adj v u)).card +
      (N.filter (fun u => adj v u)).card) = 4 * N.card := by
    rw [Finset.sum_congr rfl hN_split, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, ← hswap, hR_sum] at hN_sum
  exact hN_sum

private lemma part1a_four_regular_ceiling {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    redCount c ≤ nonRedCount c ∧
    (redCount c = nonRedCount c ↔
      ∃ c₂ : V → Bool, IsProper2Coloring adj c₂ ∧
        ∀ v, c₂ v = true ↔ c v = TileColor.red) := by
  have hbal := four_regular_balance adj hreg c hc
  constructor
  · omega
  · constructor
    · intro heq
      have hzero : ∑ v ∈ Finset.univ.filter (fun v => c v ≠ TileColor.red),
          ((Finset.univ.filter (fun u => c u ≠ TileColor.red)).filter (fun u => adj v u)).card = 0 := by
        omega
      rw [Finset.sum_eq_zero_iff] at hzero
      refine ⟨fun v => decide (c v = TileColor.red), ?_, fun v => by simp⟩
      intro u v huv heq2
      by_cases hu : c u = TileColor.red
      · have hv : c v = TileColor.red := by simpa [hu] using heq2.symm
        exact hc u v huv (hu.trans hv.symm)
      · have hv : c v ≠ TileColor.red := by
          intro h; simp [hu, h] at heq2
        have hcard0 := hzero u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
        rw [Finset.card_eq_zero] at hcard0
        have hmem : v ∈ (Finset.univ.filter (fun w => c w ≠ TileColor.red)).filter (fun w => adj u w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, huv⟩
        rw [hcard0] at hmem
        exact Finset.notMem_empty v hmem
    · rintro ⟨c₂, hc₂, hiff⟩
      have hzero : ∑ v ∈ Finset.univ.filter (fun v => c v ≠ TileColor.red),
          ((Finset.univ.filter (fun u => c u ≠ TileColor.red)).filter (fun u => adj v u)).card = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu huv
        have hvN : c v ≠ TileColor.red := (Finset.mem_filter.mp hv).2
        have huN : c u ≠ TileColor.red := (Finset.mem_filter.mp hu).2
        have hvF : c₂ v = false := by
          cases h : c₂ v
          · rfl
          · exact False.elim (hvN ((hiff v).mp h))
        have huF : c₂ u = false := by
          cases h : c₂ u
          · rfl
          · exact False.elim (huN ((hiff u).mp h))
        exact hc₂ v u huv (hvF.trans huF.symm)
      omega

private lemma tri_has_two_nonRed_ordered_edges {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hreg : Is4Regular adj) (c : V → TileColor) (hc : IsProper3Coloring adj c)
    (t : V × V × V) (ht : IsTriangle adj t.1 t.2.1 t.2.2) :
    2 ≤ ∑ v ∈ Finset.univ.filter (fun v => c v ≠ TileColor.red),
          ∑ u ∈ (Finset.univ.filter (fun u => c u ≠ TileColor.red)).filter (fun u => adj v u),
            if triHasEdge t v u = true then 1 else 0 := by
  rcases t with ⟨a, b, d⟩
  have hab : adj a b := ht.1
  have hbd : adj b d := ht.2.1
  have hda : adj d a := ht.2.2
  have hsym := hreg.2.1
  have hirr := hreg.1
  have hpair : ∃ x y : V, x ≠ y ∧ c x ≠ TileColor.red ∧ c y ≠ TileColor.red ∧
      adj x y ∧ triHasEdge (a, b, d) x y = true ∧ triHasEdge (a, b, d) y x = true := by
    by_cases ha : c a = TileColor.red
    · have hb : c b ≠ TileColor.red := fun h => hc a b hab (ha.trans h.symm)
      have hd : c d ≠ TileColor.red := fun h => hc d a hda (h.trans ha.symm)
      refine ⟨b, d, fun h => hirr b (h ▸ hbd), hb, hd, hbd, ?_, ?_⟩ <;>
        simp [triHasEdge]
    · by_cases hb : c b = TileColor.red
      · have hd : c d ≠ TileColor.red := fun h => hc b d hbd (hb.trans h.symm)
        refine ⟨d, a, fun h => hirr d (h ▸ hda), hd, ha, hda, ?_, ?_⟩ <;>
          simp [triHasEdge]
      · refine ⟨a, b, fun h => hirr a (h ▸ hab), ha, hb, hab, ?_, ?_⟩ <;>
          simp [triHasEdge]
  rcases hpair with ⟨x, y, hxy, hxN, hyN, hadj, htxy, htyx⟩
  let N : Finset V := Finset.univ.filter (fun v => c v ≠ TileColor.red)
  let f : V → ℕ := fun v =>
    ∑ u ∈ N.filter (fun u => adj v u), if triHasEdge (a, b, d) v u = true then 1 else 0
  have hxmem : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxN⟩
  have hymem : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyN⟩
  have hfx : 1 ≤ f x := by
    have hsub : ({y} : Finset V) ⊆ N.filter (fun u => adj x u) := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact Finset.mem_filter.mpr ⟨hymem, hadj⟩
    calc 1 = ∑ u ∈ ({y} : Finset V), (if triHasEdge (a, b, d) x u = true then 1 else 0) := by
            simp only [Finset.sum_singleton, htxy, ↓reduceIte]
      _ ≤ f x := Finset.sum_le_sum_of_subset hsub
  have hfy : 1 ≤ f y := by
    have hsub : ({x} : Finset V) ⊆ N.filter (fun u => adj y u) := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact Finset.mem_filter.mpr ⟨hxmem, hsym x y hadj⟩
    calc 1 = ∑ u ∈ ({x} : Finset V), (if triHasEdge (a, b, d) y u = true then 1 else 0) := by
            simp only [Finset.sum_singleton, htyx, ↓reduceIte]
      _ ≤ f y := Finset.sum_le_sum_of_subset hsub
  have hsub2 : ({x, y} : Finset V) ⊆ N := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hxmem
    · rw [Finset.mem_singleton.mp hu']; exact hymem
  calc 2 ≤ f x + f y := by omega
    _ = ∑ v ∈ ({x, y} : Finset V), f v := by rw [Finset.sum_pair hxy]
    _ ≤ ∑ v ∈ N, f v := Finset.sum_le_sum_of_subset hsub2

private lemma list_sum_swap {α β : Type*} (l : List α) (s : Finset β) (f : α → β → ℕ) :
    (l.map (fun a => ∑ b ∈ s, f a b)).sum = ∑ b ∈ s, (l.map (fun a => f a b)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_map_ite_eq_filter_length {α : Type*} (l : List α) (p : α → Bool) :
    (l.map (fun a => if p a = true then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      cases hp : p a <;> simp [hp, ih, Nat.add_comm]

private lemma part1c_triangle_multiplicity_gap {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj]
    (hreg : Is4Regular adj) (tris : List (V × V × V))
    (htris : ∀ t ∈ tris, IsTriangle adj t.1 t.2.1 t.2.2)
    (hmult : ∀ u v, adj u v → (tris.filter (fun t => triHasEdge t u v)).length ≤ 2)
    (c : V → TileColor) (hc : IsProper3Coloring adj c) :
    8 * redCount c + tris.length ≤ 4 * Fintype.card V := by
  let N : Finset V := Finset.univ.filter (fun v => c v ≠ TileColor.red)
  have hlow : 2 * tris.length ≤
      (tris.map (fun t =>
        ∑ v ∈ N, ∑ u ∈ N.filter (fun u => adj v u),
          if triHasEdge t v u = true then 1 else 0)).sum := by
    clear hmult
    induction tris with
    | nil => simp
    | cons t tl ih =>
        have ht1 : 2 ≤ ∑ v ∈ N, ∑ u ∈ N.filter (fun u => adj v u),
            if triHasEdge t v u = true then 1 else 0 :=
          tri_has_two_nonRed_ordered_edges adj hreg c hc t (htris t (by simp))
        have htl := ih (fun x hx => htris x (by simp [hx]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
  rw [list_sum_swap] at hlow
  have hswap2 :
      (∑ v ∈ N, (tris.map (fun t => ∑ u ∈ N.filter (fun u => adj v u),
          if triHasEdge t v u = true then 1 else 0)).sum) =
      ∑ v ∈ N, ∑ u ∈ N.filter (fun u => adj v u),
        (tris.filter (fun t => triHasEdge t v u)).length := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [list_sum_swap]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact list_map_ite_eq_filter_length tris (fun t => triHasEdge t v u)
  rw [hswap2] at hlow
  have hup :
      (∑ v ∈ N, ∑ u ∈ N.filter (fun u => adj v u),
        (tris.filter (fun t => triHasEdge t v u)).length) ≤
      2 * ∑ v ∈ N, (N.filter (fun u => adj v u)).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ∑ u ∈ N.filter (fun u => adj v u), (tris.filter (fun t => triHasEdge t v u)).length
        ≤ ∑ _u ∈ N.filter (fun u => adj v u), 2 :=
            Finset.sum_le_sum fun u hu => hmult v u (Finset.mem_filter.mp hu).2
      _ = 2 * (N.filter (fun u => adj v u)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbal : 4 * redCount c + ∑ v ∈ N, (N.filter (fun u => adj v u)).card = 4 * nonRedCount c :=
    four_regular_balance adj hreg c hc
  have htot := redCount_add_nonRedCount c
  omega

/-! ## Section 3: Part 2 — Penrose Substitution / Deflation Cassini Law -/

private lemma part2_penrose_cassini :
    ∀ n : ℕ,
      let p := penroseCounts n
      ((p.1 : ℤ) ^ 2 - (p.1 : ℤ) * (p.2 : ℤ) - (p.2 : ℤ) ^ 2 = 1) ∧
      0 < p.1 ∧ p.2 ≤ p.1 := by
  intro n
  induction n with
  | zero =>
      simp [penroseCounts]
  | succ k ih =>
      rcases ih with ⟨hcass, hpos, hle⟩
      dsimp only [penroseCounts]
      refine ⟨?_, by omega, by omega⟩
      push_cast
      calc
        (2 * (penroseCounts k).1 + (penroseCounts k).2 : ℤ) ^ 2 -
            (2 * (penroseCounts k).1 + (penroseCounts k).2) *
              ((penroseCounts k).1 + (penroseCounts k).2) -
            ((penroseCounts k).1 + (penroseCounts k).2) ^ 2
            = (penroseCounts k).1 ^ 2 - (penroseCounts k).1 * (penroseCounts k).2 -
                (penroseCounts k).2 ^ 2 := by ring
        _ = 1 := hcass

/-! ## Section 4: Part 3 — Exact `P3` Level-2 20-Tile Rhombic Patch -/

private def p3L2Color : (Fin 5 × Fin 4) → TileColor
  | (0, 0) => .red   | (0, 1) => .blue  | (0, 2) => .green | (0, 3) => .red
  | (1, 0) => .blue  | (1, 1) => .green | (1, 2) => .red   | (1, 3) => .green
  | (2, 0) => .red   | (2, 1) => .blue  | (2, 2) => .green | (2, 3) => .red
  | (3, 0) => .blue  | (3, 1) => .green | (3, 2) => .red   | (3, 3) => .blue
  | (4, 0) => .green | (4, 1) => .red   | (4, 2) => .blue  | (4, 3) => .red

private lemma p3L2_sector_bound (c : (Fin 5 × Fin 4) → TileColor)
    (hc : IsProper3Coloring p3Level2Adj c) (s : Fin 5) :
    indRed c (s, 2) + indRed c (s, 3) +
    (indRed c (s, 3) + indRed c (s + 1, 1)) +
    (indRed c (s, 0) + indRed c (s, 1) + indRed c (s, 2)) +
    (indRed c (s, 0) + indRed c (s, 2) + indRed c (s, 3) +
      indRed c (s + 1, 1) + indRed c (s + 1, 0)) ≤ 5 := by
  have he1 : p3Level2Adj (s, 2) (s, 3) := by fin_cases s <;> rfl
  have he2 : p3Level2Adj (s, 3) (s + 1, 1) := by fin_cases s <;> rfl
  have ht : IsTriangle p3Level2Adj (s, 0) (s, 1) (s, 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have h5 : IsFiveCycle p3Level2Adj (s, 0) (s, 2) (s, 3) (s + 1, 1) (s + 1, 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have b1 := indRed_edge_le_one hc he1
  have b2 := indRed_edge_le_one hc he2
  have b3 := indRed_triangle_eq_one hc ht
  have b4 := (indRed_fiveCycle_bounds hc h5).2
  omega

private lemma part3_p3Level2 :
    (¬ ∃ c₂ : (Fin 5 × Fin 4) → Bool, IsProper2Coloring p3Level2Adj c₂) ∧
    (∃ c : (Fin 5 × Fin 4) → TileColor,
      IsProper3Coloring p3Level2Adj c ∧ redCount c = 8 ∧ nonRedCount c = 12) ∧
    (∀ c : (Fin 5 × Fin 4) → TileColor,
      IsProper3Coloring p3Level2Adj c →
        redCount c ≤ 8 ∧ 3 * redCount c ≤ 2 * nonRedCount c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_proper2Coloring_of_triangle (a := (0, 0)) (b := (0, 1)) (d := (0, 2))
      ⟨rfl, rfl, rfl⟩
  · exact ⟨p3L2Color, proper3_of_orbit _ p3L2Color (by decide), by decide, by decide⟩
  · intro c hc
    have hsum :
        (∑ s : Fin 5,
          (indRed c (s, 2) + indRed c (s, 3) +
           (indRed c (s, 3) + indRed c (s + 1, 1)) +
           (indRed c (s, 0) + indRed c (s, 1) + indRed c (s, 2)) +
           (indRed c (s, 0) + indRed c (s, 2) + indRed c (s, 3) +
             indRed c (s + 1, 1) + indRed c (s + 1, 0)))) ≤ 25 := by
      calc _ ≤ ∑ _s : Fin 5, 5 := Finset.sum_le_sum fun s _ => p3L2_sector_bound c hc s
        _ = 25 := by decide
    have hrc : redCount c =
        ∑ s : Fin 5, (indRed c (s, 0) + indRed c (s, 1) + indRed c (s, 2) + indRed c (s, 3)) := by
      rw [redCount_eq_sum_indRed, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.sum_univ_four]
    have h3 : 3 * redCount c ≤ 25 := by
      rw [hrc]
      simp only [Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd] at hsum ⊢
      omega
    have htot : redCount c + nonRedCount c = 20 := by
      simpa using redCount_add_nonRedCount c
    omega

/-! ## Section 5: Part 4 — Exact `P3` Level-3 60-Tile Rhombic Patch -/

private def p3L3Color : (Fin 5 × Fin 12) → TileColor
  | (0, 0) => .blue  | (0, 1) => .green | (0, 2) => .red   | (0, 3) => .blue
  | (0, 4) => .green | (0, 5) => .red   | (0, 6) => .blue  | (0, 7) => .green
  | (0, 8) => .blue  | (0, 9) => .red   | (0, 10) => .green | (0, 11) => .red
  | (1, 0) => .red   | (1, 1) => .green | (1, 2) => .red   | (1, 3) => .blue
  | (1, 4) => .green | (1, 5) => .red   | (1, 6) => .blue  | (1, 7) => .green
  | (1, 8) => .blue  | (1, 9) => .red   | (1, 10) => .green | (1, 11) => .red
  | (2, 0) => .blue  | (2, 1) => .red   | (2, 2) => .red   | (2, 3) => .blue
  | (2, 4) => .red   | (2, 5) => .green | (2, 6) => .blue  | (2, 7) => .green
  | (2, 8) => .blue  | (2, 9) => .red   | (2, 10) => .red  | (2, 11) => .green
  | (3, 0) => .green | (3, 1) => .blue  | (3, 2) => .green | (3, 3) => .red
  | (3, 4) => .green | (3, 5) => .blue  | (3, 6) => .blue  | (3, 7) => .red
  | (3, 8) => .red   | (3, 9) => .blue  | (3, 10) => .green | (3, 11) => .red
  | (4, 0) => .red   | (4, 1) => .green | (4, 2) => .red   | (4, 3) => .blue
  | (4, 4) => .green | (4, 5) => .red   | (4, 6) => .blue  | (4, 7) => .green
  | (4, 8) => .blue  | (4, 9) => .red   | (4, 10) => .green | (4, 11) => .red

private lemma p3L3_proper : IsProper3Coloring p3Level3Adj p3L3Color :=
  proper3_of_orbit _ p3L3Color (by decide)

private lemma p3L3_sector_bound (c : (Fin 5 × Fin 12) → TileColor)
    (hc : IsProper3Coloring p3Level3Adj c) (s : Fin 5) :
    (indRed c (s, 2) + indRed c (s, 3)) +
    3 * (indRed c (s, 7) + indRed c (s, 9)) +
    3 * (indRed c (s, 8) + indRed c (s, 9)) +
    3 * (indRed c (s, 10) + indRed c (s, 11)) +
    2 * (indRed c (s, 0) + indRed c (s, 1) + indRed c (s + 1, 0)) +
    3 * (indRed c (s, 3) + indRed c (s, 4) + indRed c (s, 5)) +
    3 * (indRed c (s, 4) + indRed c (s, 6) + indRed c (s + 1, 2)) +
    3 * (indRed c (s, 5) + indRed c (s, 8) + indRed c (s, 10)) +
    3 * (indRed c (s, 6) + indRed c (s, 11) + indRed c (s + 1, 7)) +
    2 * (indRed c (s, 1) + indRed c (s + 1, 0) + indRed c (s + 1, 1) +
      indRed c (s + 1, 3) + indRed c (s + 1, 2)) ≤ 28 := by
  have he1 : p3Level3Adj (s, 2) (s, 3) := by fin_cases s <;> rfl
  have he2 : p3Level3Adj (s, 7) (s, 9) := by fin_cases s <;> rfl
  have he3 : p3Level3Adj (s, 8) (s, 9) := by fin_cases s <;> rfl
  have he4 : p3Level3Adj (s, 10) (s, 11) := by fin_cases s <;> rfl
  have ht1 : IsTriangle p3Level3Adj (s, 0) (s, 1) (s + 1, 0) := by
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have ht2 : IsTriangle p3Level3Adj (s, 3) (s, 4) (s, 5) := by
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have ht3 : IsTriangle p3Level3Adj (s, 4) (s, 6) (s + 1, 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have ht4 : IsTriangle p3Level3Adj (s, 5) (s, 8) (s, 10) := by
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have ht5 : IsTriangle p3Level3Adj (s, 6) (s, 11) (s + 1, 7) := by
    refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have h5 : IsFiveCycle p3Level3Adj (s, 1) (s + 1, 0) (s + 1, 1) (s + 1, 3) (s + 1, 2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
  have b1 := indRed_edge_le_one hc he1
  have b2 := indRed_edge_le_one hc he2
  have b3 := indRed_edge_le_one hc he3
  have b4 := indRed_edge_le_one hc he4
  have bt1 := indRed_triangle_eq_one hc ht1
  have bt2 := indRed_triangle_eq_one hc ht2
  have bt3 := indRed_triangle_eq_one hc ht3
  have bt4 := indRed_triangle_eq_one hc ht4
  have bt5 := indRed_triangle_eq_one hc ht5
  have b5 := (indRed_fiveCycle_bounds hc h5).2
  omega

private lemma sum_fin12 (f : Fin 12 → ℕ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) = _
  omega

private lemma part4_p3Level3 :
    (¬ ∃ c₂ : (Fin 5 × Fin 12) → Bool, IsProper2Coloring p3Level3Adj c₂) ∧
    (∃ c : (Fin 5 × Fin 12) → TileColor,
      IsProper3Coloring p3Level3Adj c ∧ redCount c = 23 ∧ nonRedCount c = 37) ∧
    (∀ c : (Fin 5 × Fin 12) → TileColor,
      IsProper3Coloring p3Level3Adj c →
        redCount c ≤ 23 ∧ 37 * redCount c ≤ 23 * nonRedCount c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_proper2Coloring_of_triangle (a := (0, 0)) (b := (0, 1)) (d := (1, 0))
      ⟨rfl, rfl, rfl⟩
  · exact ⟨p3L3Color, p3L3_proper, by decide, by decide⟩
  · intro c hc
    have hsum :
        (∑ s : Fin 5,
          ((indRed c (s, 2) + indRed c (s, 3)) +
           3 * (indRed c (s, 7) + indRed c (s, 9)) +
           3 * (indRed c (s, 8) + indRed c (s, 9)) +
           3 * (indRed c (s, 10) + indRed c (s, 11)) +
           2 * (indRed c (s, 0) + indRed c (s, 1) + indRed c (s + 1, 0)) +
           3 * (indRed c (s, 3) + indRed c (s, 4) + indRed c (s, 5)) +
           3 * (indRed c (s, 4) + indRed c (s, 6) + indRed c (s + 1, 2)) +
           3 * (indRed c (s, 5) + indRed c (s, 8) + indRed c (s, 10)) +
           3 * (indRed c (s, 6) + indRed c (s, 11) + indRed c (s + 1, 7)) +
           2 * (indRed c (s, 1) + indRed c (s + 1, 0) + indRed c (s + 1, 1) +
             indRed c (s + 1, 3) + indRed c (s + 1, 2)))) ≤ 140 := by
      calc _ ≤ ∑ _s : Fin 5, 28 := Finset.sum_le_sum fun s _ => p3L3_sector_bound c hc s
        _ = 140 := by decide
    have hrc : redCount c =
        ∑ s : Fin 5,
          (indRed c (s, 0) + indRed c (s, 1) + indRed c (s, 2) + indRed c (s, 3) +
           indRed c (s, 4) + indRed c (s, 5) + indRed c (s, 6) + indRed c (s, 7) +
           indRed c (s, 8) + indRed c (s, 9) + indRed c (s, 10) + indRed c (s, 11)) := by
      rw [redCount_eq_sum_indRed, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => sum_fin12 (fun i => indRed c (s, i))
    have h6 : 6 * redCount c ≤ 140 := by
      rw [hrc]
      simp only [Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd] at hsum ⊢
      linarith
    have htot : redCount c + nonRedCount c = 60 := by
      simpa using redCount_add_nonRedCount c
    omega

/-! ## Section 6: Part 5 — Exact `P2` Kite-and-Dart 10-Tile Sun-Ace Patch -/

private def p2SunAceColor : (Fin 5 × Fin 2) → TileColor
  | (0, 0) => .red   | (0, 1) => .blue
  | (1, 0) => .green | (1, 1) => .red
  | (2, 0) => .blue  | (2, 1) => .red
  | (3, 0) => .green | (3, 1) => .red
  | (4, 0) => .blue  | (4, 1) => .green

private lemma part5_p2SunAce :
    (¬ ∃ c₂ : (Fin 5 × Fin 2) → Bool, IsProper2Coloring p2SunAceAdj c₂) ∧
    (∃ S : Finset (Fin 5 × Fin 2), IsIndependentSet p2SunAceAdj S ∧ S.card = 5) ∧
    (∃ c : (Fin 5 × Fin 2) → TileColor,
      IsProper3Coloring p2SunAceAdj c ∧ redCount c = 4 ∧ nonRedCount c = 6) ∧
    (∀ c : (Fin 5 × Fin 2) → TileColor,
      IsProper3Coloring p2SunAceAdj c →
        redCount c ≤ 4 ∧ 3 * redCount c ≤ 2 * nonRedCount c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact no_proper2Coloring_of_triangle (a := (0, 0)) (b := (1, 0)) (d := (0, 1))
      ⟨rfl, rfl, rfl⟩
  · refine ⟨Finset.univ.filter (fun p : Fin 5 × Fin 2 => p.2 = 1), ?_, by decide⟩
    intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [p2SunAceAdj, rotAdj]
  · exact ⟨p2SunAceColor, proper3_of_orbit _ p2SunAceColor (by decide), by decide, by decide⟩
  · intro c hc
    have hsun : IsFiveCycle p2SunAceAdj (0, 0) (1, 0) (2, 0) (3, 0) (4, 0) :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hsun_ge := (indRed_fiveCycle_bounds hc hsun).1
    have hace : ∀ s : Fin 5, indRed c (s, 0) + indRed c (s + 1, 0) + indRed c (s, 1) = 1 := by
      intro s
      have ht : IsTriangle p2SunAceAdj (s, 0) (s + 1, 0) (s, 1) := by
        refine ⟨?_, ?_, ?_⟩ <;> fin_cases s <;> rfl
      exact indRed_triangle_eq_one hc ht
    have hsum_ace :
        (∑ s : Fin 5, (indRed c (s, 0) + indRed c (s + 1, 0) + indRed c (s, 1))) = 5 := by
      rw [Finset.sum_congr rfl fun s _ => hace s]
      decide
    have hrc : redCount c = ∑ s : Fin 5, (indRed c (s, 0) + indRed c (s, 1)) := by
      rw [redCount_eq_sum_indRed, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => by rw [Fin.sum_univ_two]
    have hle4 : redCount c ≤ 4 := by
      rw [hrc]
      simp only [Fin.sum_univ_five, Fin.isValue, Fin.reduceAdd] at hsum_ace ⊢
      omega
    have htot : redCount c + nonRedCount c = 10 := by
      simpa using redCount_add_nonRedCount c
    omega

end OMA.S_mo_332562

theorem OMA.solution : type_of% @OMA.S_mo_332562.main :=
  ⟨⟨fun adj _ hreg c hc => OMA.S_mo_332562.part1a_four_regular_ceiling adj hreg c hc,
    fun _adj _c hc =>
      ⟨fun _a _b _d ht => OMA.S_mo_332562.indRed_triangle_eq_one hc ht,
       fun _v₀ _v₁ _v₂ _v₃ _v₄ h5 => OMA.S_mo_332562.indRed_fiveCycle_bounds hc h5⟩,
    fun adj _ hreg tris htris hmult c hc =>
      OMA.S_mo_332562.part1c_triangle_multiplicity_gap adj hreg tris htris hmult c hc⟩,
   OMA.S_mo_332562.part2_penrose_cassini,
   OMA.S_mo_332562.part3_p3Level2,
   OMA.S_mo_332562.part4_p3Level3,
   OMA.S_mo_332562.part5_p2SunAce⟩
