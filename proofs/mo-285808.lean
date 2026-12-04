import OMAStatements.S_mo_285808

namespace MO285808

open scoped symmDiff
open SimpleGraph OMA.S_mo_285808

noncomputable section

abbrev Vertex := Finset ℕ × ℤ
abbrev Ambient := (ℕ → Bool) × ℤ
local instance sequenceMetric : MetricSpace (ℕ → Bool) := PiNat.metricSpace

def indicator (a : Finset ℕ) (i : ℕ) : Bool := decide (i ∈ a)

def embed (x : Vertex) : Ambient := (indicator x.1, x.2)

def G : SimpleGraph Vertex where
  Adj x y := x ≠ y ∧ (x.1 ∆ y.1).card ≤ 1
  symm := ⟨fun {x y} h => by
    exact ⟨h.1.symm, by simpa [symmDiff_comm] using h.2⟩
    ⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def lengthTo (x y : Vertex) : ℕ :=
  if x = y then 0 else max 1 (x.1 ∆ y.1).card

theorem embed_injective : Function.Injective embed := by
  intro x y h
  have hh := congrArg Prod.fst h
  apply Prod.ext
  · ext i
    have hbits := congrFun hh i
    simpa [embed, indicator] using hbits
  · exact congrArg (fun z : Ambient => z.2) h

theorem diff_subset_union (a b c : Finset ℕ) : a ∆ c ⊆ (a ∆ b) ∪ (b ∆ c) := by
  intro i
  simp only [Finset.mem_union, Finset.mem_symmDiff]
  tauto

theorem diff_card_triangle (a b c : Finset ℕ) :
    (a ∆ c).card ≤ (a ∆ b).card + (b ∆ c).card :=
  (Finset.card_le_card (diff_subset_union a b c)).trans (Finset.card_union_le _ _)

theorem toggle_from (a : Finset ℕ) (i : ℕ) : a ∆ (a ∆ {i}) = {i} := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

theorem toggle_diff_erase {a b : Finset ℕ} {i : ℕ} (hi : i ∈ a ∆ b) :
    (a ∆ {i}) ∆ b = (a ∆ b).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase, ne_eq] at hi ⊢
    tauto
  · simp [Finset.mem_symmDiff, h]

theorem toggle_adj (x y : Vertex) (i : ℕ) : G.Adj x (x.1 ∆ {i}, y.2) := by
  change x ≠ (x.1 ∆ {i}, y.2) ∧ (x.1 ∆ (x.1 ∆ {i} : Finset ℕ)).card ≤ 1
  rw [toggle_from]
  refine ⟨?_, by simp⟩
  intro he
  have hf := congrArg Prod.fst he
  have h := toggle_from x.1 i
  change x.1 = x.1 ∆ {i} at hf
  rw [← hf, symmDiff_self] at h
  simp at h

theorem lengthTo_step {x y : Vertex} (hxy : x ≠ y) :
    ∃ z, G.Adj x z ∧ lengthTo z y + 1 = lengthTo x y := by
  by_cases hadj : (x.1 ∆ y.1).card ≤ 1
  · exact ⟨y, ⟨hxy, hadj⟩, by simp [lengthTo, hxy, max_eq_left hadj]⟩
  · obtain ⟨i, hi⟩ : (x.1 ∆ y.1).Nonempty := by
      exact Finset.card_pos.mp (by omega)
    let z : Vertex := (x.1 ∆ {i}, y.2)
    have hc : (z.1 ∆ y.1).card = (x.1 ∆ y.1).card - 1 := by
      change ((x.1 ∆ {i}) ∆ y.1).card = _
      rw [toggle_diff_erase hi, Finset.card_erase_of_mem hi]
    have hzy : z ≠ y := by
      intro he
      rw [he, symmDiff_self] at hc
      simp at hc
      omega
    exact ⟨z, toggle_adj x y i, by unfold lengthTo; simp only [if_neg hxy, if_neg hzy]; omega⟩

theorem exists_walk_lengthTo (x y : Vertex) : ∃ p : G.Walk x y, p.length = lengthTo x y := by
  induction hlen : lengthTo x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = y
    · subst x
      exact ⟨.nil, by simpa [lengthTo] using hlen⟩
    · obtain ⟨z, hz, hzlen⟩ := lengthTo_step h
      obtain ⟨p, hp⟩ := ih (lengthTo z y) (by omega) z rfl
      exact ⟨.cons hz p, by simpa [hp, hlen, Nat.add_comm] using hzlen⟩

theorem G_connected : G.Connected where
  preconnected := fun x y => ⟨(exists_walk_lengthTo x y).choose⟩
  nonempty := inferInstance

theorem diff_card_le_walk {x y : Vertex} (p : G.Walk x y) :
    (x.1 ∆ y.1).card ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have ht := diff_card_triangle a.1 b.1 c.1
    have ha : (a.1 ∆ b.1).card ≤ 1 := hab.2
    simp only [Walk.length_cons]
    omega

theorem graph_dist (x y : Vertex) : G.dist x y = lengthTo x y := by
  obtain ⟨p, hp⟩ := exists_walk_lengthTo x y
  refine le_antisymm (hp ▸ dist_le p) ?_
  by_cases hxy : x = y
  · simp [lengthTo, hxy]
  · obtain ⟨q, hq⟩ := G_connected.exists_walk_length_eq_dist x y
    have hd := diff_card_le_walk q
    rw [hq] at hd
    have h1 := G_connected.pos_dist_of_ne hxy
    simp only [lengthTo, if_neg hxy]
    omega

theorem indicator_diff {a b : Finset ℕ} {i : ℕ} :
    indicator a i ≠ indicator b i ↔ i ∈ a ∆ b := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [indicator, Finset.mem_symmDiff, ha, hb]

theorem toggle_indicator_same {a : Finset ℕ} {i j : ℕ} (hj : j ≠ i) :
    indicator (a ∆ {i}) j = indicator a j := by
  simp [indicator, Finset.mem_symmDiff, hj]

theorem toggle_indicator_at {a b : Finset ℕ} {i : ℕ} (hi : i ∈ a ∆ b) :
    indicator (a ∆ {i}) i = indicator b i := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp_all [indicator, Finset.mem_symmDiff]

theorem correction_horizontal {x y z : Vertex} {i : ℕ} (hxz : G.Adj x z)
    (hi : i ∈ x.1 ∆ y.1) (hz : indicator z.1 i = indicator y.1 i) :
    z.1 = x.1 ∆ {i} := by
  have hz' : i ∈ x.1 ∆ z.1 := indicator_diff.mp (by rwa [hz, indicator_diff])
  have hsub : ({i} : Finset ℕ) ⊆ x.1 ∆ z.1 := Finset.singleton_subset_iff.mpr hz'
  have he := Finset.eq_of_subset_of_card_le hsub (by simpa using hxz.2)
  have hh := congrArg (fun s => x.1 ∆ s) he
  simpa [← symmDiff_assoc] using hh.symm

theorem graph_dist_descent {x y : Vertex} (hxy : x ≠ y) :
    (∃ z, GreedyNext G embed x y z) ∧
    ∀ z, GreedyNext G embed x y z → G.dist z y + 1 = G.dist x y := by
  by_cases hd : (x.1 ∆ y.1).card ≤ 1
  · have hadj : G.Adj x y := ⟨hxy, hd⟩
    refine ⟨⟨y, hadj, fun w _ => by simp⟩, ?_⟩
    intro z hz
    have he : embed z = embed y := dist_eq_zero.mp (by simpa using hz.2 y hadj)
    have hzy := embed_injective he
    subst z
    simp [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  · have hseq : indicator x.1 ≠ indicator y.1 := by
      have hne : x.1 ≠ y.1 := by
        intro he
        simp [he] at hd
      have hn : (x.1 ∆ y.1).Nonempty := Finset.symmDiff_nonempty.mpr hne
      exact fun he => (indicator_diff.mpr hn.choose_spec) (congrFun he _)
    let i : ℕ := PiNat.firstDiff (indicator x.1) (indicator y.1)
    have hi : i ∈ x.1 ∆ y.1 := indicator_diff.mp (PiNat.apply_firstDiff_ne hseq)
    let z : Vertex := (x.1 ∆ {i}, y.2)
    have hadj : G.Adj x z := toggle_adj x y i
    have hclose : dist (embed z) (embed y) < (1 / 2 : ℝ) ^ i := by
      have hagree : ∀ j < i + 1, indicator z.1 j = indicator y.1 j := by
        intro j hj
        by_cases hji : j = i
        · subst j
          exact toggle_indicator_at hi
        · change indicator (x.1 ∆ {i}) j = _
          rw [toggle_indicator_same hji]
          exact PiNat.apply_eq_of_lt_firstDiff (show j < i by omega)
      have hh := (PiNat.mem_cylinder_iff_dist_le
        (x := indicator y.1) (y := indicator z.1) (n := i + 1)).mp hagree
      have hp : (1 / 2 : ℝ) ^ (i + 1) < (1 / 2 : ℝ) ^ i := by
        rw [pow_succ]
        have hpos : 0 < (1 / 2 : ℝ) ^ i := by positivity
        linarith
      have he : dist (embed z) (embed y) = dist (indicator z.1) (indicator y.1) := by
        simp [embed, z, Prod.dist_eq]
      rw [he]
      exact hh.trans_lt hp
    have hcorrect (w : Vertex) (hw : G.Adj x w)
        (h : dist (embed w) (embed y) < (1 / 2 : ℝ) ^ i) : w.1 = z.1 := by
      apply correction_horizontal hw hi
      have hh : dist (indicator w.1) (indicator y.1) ≤ dist (embed w) (embed y) := by
        exact le_max_left _ _
      exact PiNat.apply_eq_of_dist_lt (hh.trans_lt h) le_rfl
    refine ⟨⟨z, hadj, ?_⟩, ?_⟩
    · intro w hw
      by_cases h : dist (embed w) (embed y) < (1 / 2 : ℝ) ^ i
      · have he := hcorrect w hw h
        change max (dist (indicator z.1) (indicator y.1)) (dist z.2 y.2) ≤
          max (dist (indicator w.1) (indicator y.1)) (dist w.2 y.2)
        simpa [he, show z.2 = y.2 from rfl, max_eq_left dist_nonneg] using
          (le_max_left (dist (indicator z.1) (indicator y.1)) (dist w.2 y.2))
      · exact hclose.le.trans (le_of_not_gt h)
    · intro w hw
      have hfirst := hcorrect w hw.1 ((hw.2 z hadj).trans_lt hclose)
      have hc : (w.1 ∆ y.1).card = (x.1 ∆ y.1).card - 1 := by
        rw [hfirst]
        change ((x.1 ∆ {i}) ∆ y.1).card = _
        rw [toggle_diff_erase hi, Finset.card_erase_of_mem hi]
      have hwy : w ≠ y := by
        intro he
        rw [he, symmDiff_self] at hc
        simp at hc
        omega
      simp only [graph_dist, lengthTo, if_neg hwy, if_neg hxy]
      omega

theorem greedyWalk_iff (x t : Vertex) (n : ℕ) :
    GreedyWalk G embed t x n ↔ n = G.dist x t := by
  constructor
  · intro walk
    induction walk with
    | stop => simp
    | step hx hs _ ih =>
      rw [ih, (graph_dist_descent hx).2 _ hs]
  · rintro rfl
    induction hl : G.dist x t using Nat.strong_induction_on generalizing x with
    | h m ih =>
      by_cases h : x = t
      · subst x
        simp at hl
        subst m
        exact GreedyWalk.stop
      · obtain ⟨v, hv⟩ := (graph_dist_descent h).1
        have hd := (graph_dist_descent h).2 v hv
        have hs := ih (G.dist v t) (by omega) v rfl
        rw [← hd] at hl
        exact hl ▸ GreedyWalk.step h hv hs

def flip (s : Finset ℕ) (f : ℕ → Bool) (i : ℕ) : Bool :=
  if i ∈ s then !f i else f i

theorem flip_eq_at (s : Finset ℕ) (f g : ℕ → Bool) (i : ℕ) :
    flip s f i = flip s g i ↔ f i = g i := by
  by_cases h : i ∈ s <;> simp [flip, h]

theorem flip_involutive (s : Finset ℕ) : Function.Involutive (flip s) := by
  intro f
  funext i
  by_cases h : i ∈ s <;> simp [flip, h]

theorem flip_dist (s : Finset ℕ) (f g : ℕ → Bool) :
    dist (flip s f) (flip s g) = dist f g := by
  by_cases he : f = g
  · subst g
    simp
  · have hn : flip s f ≠ flip s g := (flip_involutive s).injective.ne he
    have hfirst : PiNat.firstDiff (flip s f) (flip s g) = PiNat.firstDiff f g := by
      apply le_antisymm
      · by_contra! h
        exact PiNat.apply_firstDiff_ne he
          ((flip_eq_at s f g _).mp (PiNat.apply_eq_of_lt_firstDiff h))
      · by_contra! h
        exact PiNat.apply_firstDiff_ne hn
          ((flip_eq_at s f g _).mpr (PiNat.apply_eq_of_lt_firstDiff h))
    rw [PiNat.dist_eq_of_ne hn, PiNat.dist_eq_of_ne he, hfirst]

def shiftAmbient (s : Finset ℕ) (b : ℤ) : Ambient ≃ᵢ Ambient where
  toEquiv :=
    { toFun := fun x => (flip s x.1, x.2 + b)
      invFun := fun x => (flip s x.1, x.2 - b)
      left_inv := fun x => Prod.ext (flip_involutive s x.1) (by simp)
      right_inv := fun x => Prod.ext (flip_involutive s x.1) (by simp) }
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change max (dist (flip s x.1) (flip s y.1)) (dist (x.2 + b) (y.2 + b)) =
      max (dist x.1 y.1) (dist x.2 y.2)
    rw [flip_dist, dist_add_right]

theorem shift_twice (a s : Finset ℕ) : (a ∆ s) ∆ s = a := by
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

def shiftVertex (s : Finset ℕ) (b : ℤ) : Equiv.Perm Vertex where
  toFun := fun x => (x.1 ∆ s, x.2 + b)
  invFun := fun x => (x.1 ∆ s, x.2 - b)
  left_inv := fun x => Prod.ext (shift_twice x.1 s) (by simp)
  right_inv := fun x => Prod.ext (shift_twice x.1 s) (by simp)

theorem commute_shift (s : Finset ℕ) (b : ℤ) (v : Vertex) :
    shiftAmbient s b (embed v) = embed (shiftVertex s b v) := by
  apply Prod.ext
  · ext i
    change flip s (indicator v.1) i = indicator (v.1 ∆ s) i
    by_cases ha : i ∈ v.1 <;> by_cases hb : i ∈ s <;>
      simp [flip, indicator, Finset.mem_symmDiff, ha, hb]
  · rfl

theorem shift_adj_iff (s : Finset ℕ) (b : ℤ) (u v : Vertex) :
    G.Adj (shiftVertex s b u) (shiftVertex s b v) ↔ G.Adj u v := by
  have he : (u.1 ∆ s) ∆ (v.1 ∆ s) = u.1 ∆ v.1 := by
    ext i
    simp only [Finset.mem_symmDiff]
    tauto
  change (shiftVertex s b u ≠ shiftVertex s b v ∧
    ((u.1 ∆ s) ∆ (v.1 ∆ s)).card ≤ 1) ↔ (u ≠ v ∧ (u.1 ∆ v.1).card ≤ 1)
  rw [he, ne_eq, (shiftVertex s b).injective.eq_iff]

theorem symmetries_transitive (u v : Vertex) :
    ∃ h : symmetries G embed, h.val.2 u = v := by
  let s := u.1 ∆ v.1
  let b := v.2 - u.2
  refine ⟨⟨(shiftAmbient s b, shiftVertex s b), commute_shift s b, shift_adj_iff s b⟩, ?_⟩
  apply Prod.ext
  · change u.1 ∆ (u.1 ∆ v.1) = v.1
    simp
  · change u.2 + (v.2 - u.2) = v.2
    omega

theorem unbounded_edges (x : Vertex) (R : ℝ) :
    ∃ y, G.Adj x y ∧ R < dist (embed x) (embed y) := by
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt R
  let y : Vertex := (x.1, x.2 + (n + 1 : ℕ))
  have hne : x ≠ y := by
    intro h
    have he := congrArg (fun z : Vertex => z.2) h
    change x.2 = x.2 + (n + 1 : ℕ) at he
    omega
  refine ⟨y, ⟨hne, by simp [y]⟩, ?_⟩
  have hv : (n : ℝ) < dist x.2 y.2 := by
    change (n : ℝ) < dist (x.2 : ℝ) ((y.2 : ℤ) : ℝ)
    rw [Real.dist_eq]
    simp only [y, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one, Int.cast_one]
    have he : (x.2 : ℝ) - ((x.2 : ℝ) + ((n : ℝ) + 1)) = -((n : ℝ) + 1) := by ring
    rw [he, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  exact (hn.trans hv).trans_le (le_max_right _ _)

theorem infinite_neighbors (x : Vertex) : {y | G.Adj x y}.Infinite := by
  intro hf
  obtain ⟨R, hR⟩ := (hf.image (fun y => dist (embed x) (embed y))).bddAbove
  obtain ⟨y, hy, hgt⟩ := unbounded_edges x R
  exact hgt.not_ge (hR (Set.mem_image_of_mem _ hy))

theorem distant_in_small_balls :
    ∃ u, ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ,
      ∃ v, dist (embed u) (embed v) < ε ∧ N < G.dist u v := by
  refine ⟨(∅, 0), fun ε hε N => ?_⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let v : Vertex := (Finset.Ico m (m + N + 1), 0)
  have hc : v.1.card = N + 1 := by
    change (Finset.Ico m (m + N + 1)).card = N + 1
    rw [Nat.card_Ico]
    omega
  refine ⟨v, ?_, ?_⟩
  · have hhor : dist (indicator (∅ : Finset ℕ)) (indicator v.1) ≤ (1 / 2 : ℝ) ^ m := by
      apply (PiNat.mem_cylinder_iff_dist_le (x := indicator v.1)).mp
      intro j hj
      have hmem : j ∉ v.1 := by simp [v, Finset.mem_Ico, not_le.mpr hj]
      simp [indicator, hmem]
    exact (by simpa [embed, v, Prod.dist_eq] using hhor.trans_lt hm)
  · have hne : (∅, 0) ≠ v := by
      intro h
      have hcard := congrArg (fun u : Vertex => u.1.card) h
      simp only [Finset.card_empty, hc] at hcard
      omega
    rw [graph_dist]
    have he : (∅ : Finset ℕ) ∆ v.1 = v.1 := by ext i; simp [Finset.mem_symmDiff]
    simp only [lengthTo, if_neg hne, he, hc]
    omega

theorem ambientSymmetries_preserve {X V : Type*} [MetricSpace X]
    {graph : SimpleGraph V} {ι : V → X} {e : X ≃ᵢ X} (h : e ∈ ambientSymmetries graph ι) :
    ∃ p : Equiv.Perm V, (∀ x, e (ι x) = ι (p x)) ∧
      (∀ x y, graph.Adj (p x) (p y) ↔ graph.Adj x y) := by
  obtain ⟨⟨f, p⟩, hm, he⟩ := h
  change f = e at he
  subst e
  exact ⟨p, hm.1, hm.2⟩

theorem ambientSymmetries_transitive (u v : Vertex) :
    ∃ e : ambientSymmetries G embed, e.val (embed u) = embed v := by
  obtain ⟨p, hp⟩ := symmetries_transitive u v
  exact ⟨⟨p.val.1, ⟨p.val, p.property, rfl⟩⟩, by rw [p.property.1 u, hp]⟩
end

end MO285808

open MO285808 in
theorem OMA.solution : type_of% @OMA.S_mo_285808.main := by
  letI : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  exact ⟨Ambient, Vertex, inferInstance, G, embed, embed_injective, G_connected,
    ambientSymmetries_transitive, infinite_neighbors, unbounded_edges,
    fun _ _ h => graph_dist_descent h, greedyWalk_iff, distant_in_small_balls⟩
