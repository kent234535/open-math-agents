import OMAStatements.S_mo_371370

/-!
Source: https://mathoverflow.net/questions/371370
Credit: @kent234535

Pack disjoint two-step right neighborhoods. An isolated retained center gives a
left witness of size d. An auxiliary Bernoulli law gives exponential decay for
the probability that no packed center is isolated. Conditioning on the exact
sample size costs at most the reciprocal of the modal binomial mass.
-/

namespace OMA.S_mo_371370

open Finset Filter
open scoped Topology

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

theorem mem_sampledNeighbors_iff_induced (G : Graph L R) (S : Finset R)
    (X : Finset L) (hX : X ⊆ active G S) (r : R) :
    r ∈ sampledNeighbors G S X ↔
      ∃ hr : r ∈ S, ∃ u, ∃ hu : u ∈ X,
        (G.induce (sampleVertices G S)).Adj
          ⟨.inl u, hX hu⟩ ⟨.inr r, hr⟩ := by
  classical
  simp [sampledNeighbors, SimpleGraph.induce]

noncomputable def footprint (G : Graph L R) (r : R) : Finset R :=
  (leftOf G r).biUnion (rightOf G)

private theorem mem_leftOf (G : Graph L R) (r : R) (u : L) :
    u ∈ leftOf G r ↔ G.Adj (.inl u) (.inr r) := by
  classical
  simp [leftOf]

private theorem mem_rightOf (G : Graph L R) (u : L) (r : R) :
    r ∈ rightOf G u ↔ G.Adj (.inl u) (.inr r) := by
  classical
  simp [rightOf]

theorem footprint_symm (G : Graph L R) (r s : R) :
    s ∈ footprint G r ↔ r ∈ footprint G s := by
  change s ∈ (leftOf G r).biUnion (rightOf G) ↔
    r ∈ (leftOf G s).biUnion (rightOf G)
  simp only [mem_biUnion, mem_leftOf, mem_rightOf]
  exact exists_congr fun _ => and_comm

theorem mem_footprint_self (G : Graph L R) (r : R) (h : (leftOf G r).Nonempty) :
    r ∈ footprint G r := by
  obtain ⟨u, hu⟩ := h
  exact mem_biUnion.mpr ⟨u, hu, (mem_rightOf G u r).mpr ((mem_leftOf G r u).mp hu)⟩

theorem card_footprint_le (G : Graph L R) {d D : ℕ}
    (hr : ∀ r, (leftOf G r).card = d) (hl : ∀ u, (rightOf G u).card = D) (r : R) :
    (footprint G r).card ≤ d * D := by
  classical
  calc
    _ ≤ ∑ u ∈ leftOf G r, (rightOf G u).card := card_biUnion_le
    _ = d * D := by simp [hl, hr]

private theorem pack_centers {F : R → Finset R} {B : ℕ} (hB : 0 < B)
    (hself : ∀ r, r ∈ F r) (hsymm : ∀ r s, s ∈ F r ↔ r ∈ F s)
    (hsize : ∀ r, (F r).card ≤ B) :
    ∀ (e : ℕ) (S : Finset R), B * B * e ≤ S.card →
      ∃ J ⊆ S, J.card = e ∧
        ∀ r ∈ J, ∀ s ∈ J, r ≠ s → Disjoint (F r) (F s) := by
  intro e
  induction e with
  | zero =>
    intro S _
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    simp
  | succ e ih =>
    intro S he
    have hS : 0 < S.card := lt_of_lt_of_le (by positivity) he
    obtain ⟨r, hr⟩ := card_pos.mp hS
    let conflict := (F r).biUnion F
    have hconflict : conflict.card ≤ B * B := by
      calc
        _ ≤ ∑ t ∈ F r, (F t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ F r, B := sum_le_sum fun _ _ => hsize _
        _ = (F r).card * B := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hsize r)
    have hsplit : S.card = (S \ conflict).card + (S ∩ conflict).card := by
      simp
    have hsub : (S ∩ conflict).card ≤ conflict.card := card_le_card inter_subset_right
    have he' : B * B * e ≤ (S \ conflict).card := by
      rw [Nat.mul_succ] at he
      omega
    obtain ⟨J, hJ, hcard, hpair⟩ := ih (S \ conflict) he'
    have hnot : r ∉ J := by
      intro hrJ
      exact (mem_sdiff.mp (hJ hrJ)).2 (mem_biUnion.mpr ⟨r, hself r, hself r⟩)
    have hdisj (s : R) (hs : s ∈ J) : Disjoint (F r) (F s) := by
      refine disjoint_left.mpr ?_
      intro t htr hts
      exact (mem_sdiff.mp (hJ hs)).2 (mem_biUnion.mpr ⟨t, htr, (hsymm s t).mp hts⟩)
    refine ⟨insert r J, ?_, by simp [hnot, hcard], ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hr
      · exact (mem_sdiff.mp (hJ hx)).1
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxJ
      · rcases mem_insert.mp hy with rfl | hyJ
        · exact (hxy rfl).elim
        · exact hdisj y hyJ
      · rcases mem_insert.mp hy with rfl | hyJ
        · exact (hdisj x hxJ).symm
        · exact hpair x hxJ y hyJ hxy

theorem pack_footprints (G : Graph L R) {d D e : ℕ} (hd : 0 < d) (hD : 0 < D)
    (hr : ∀ r, (leftOf G r).card = d) (hl : ∀ u, (rightOf G u).card = D)
    (he : (d * D) * (d * D) * e ≤ Fintype.card R) :
    ∃ J : Finset R, J.card = e ∧
      ∀ r ∈ J, ∀ s ∈ J, r ≠ s → Disjoint (footprint G r) (footprint G s) := by
  obtain ⟨J, _, hcard, hpair⟩ := pack_centers (B := d * D)
    (by positivity)
    (fun r => mem_footprint_self G r (card_pos.mp (by rwa [hr])))
    (footprint_symm G) (card_footprint_le G hr hl) e univ (by simpa using he)
  exact ⟨J, hcard, hpair⟩

theorem sampledNeighbors_of_isolated_right (G : Graph L R) (S : Finset R) (r : R)
    (hn : (leftOf G r).Nonempty) (h : S ∩ footprint G r = {r}) :
    leftOf G r ⊆ active G S ∧ sampledNeighbors G S (leftOf G r) = {r} := by
  classical
  have hr' : r ∈ S ∩ footprint G r := by rw [h]; simp
  have hr : r ∈ S := (mem_inter.mp hr').1
  constructor
  · intro u hu
    simpa [active] using ⟨r, hr, (mem_leftOf G r u).mp hu⟩
  · ext t
    simp only [sampledNeighbors, mem_filter]
    constructor
    · rintro ⟨ht, u, hu, hut⟩
      have hb : t ∈ footprint G r := mem_biUnion.mpr ⟨u, hu, (mem_rightOf G u t).2 hut⟩
      rw [← h]
      exact mem_inter.mpr ⟨ht, hb⟩
    · intro ht
      have htr : t = r := mem_singleton.mp ht
      subst t
      obtain ⟨u, hu⟩ := hn
      exact ⟨hr, u, hu, (mem_leftOf G r u).mp hu⟩

noncomputable def weight (p : ℝ) (U S : Finset R) : ℝ :=
  p ^ S.card * (1 - p) ^ (U.card - S.card)

noncomputable def mass (p : ℝ) (U : Finset R) (Q : Finset R → Prop) : ℝ := by
  classical
  exact ∑ S ∈ U.powerset, if Q S then weight p U S else 0

private theorem mass_congr_on (p : ℝ) (U : Finset R) {Q P : Finset R → Prop}
    (h : ∀ S ⊆ U, Q S ↔ P S) : mass p U Q = mass p U P := by
  classical
  unfold mass
  apply sum_congr rfl
  intro S hS
  rw [propext (h S (mem_powerset.mp hS))]

private theorem mass_mono (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (U : Finset R) {Q P : Finset R → Prop} (h : ∀ S ⊆ U, Q S → P S) :
    mass p U Q ≤ mass p U P := by
  classical
  unfold mass
  apply sum_le_sum
  intro S hS
  by_cases hQ : Q S
  · simp [hQ, h S (mem_powerset.mp hS) hQ]
  · simp only [hQ, if_false]
    split_ifs
    · unfold weight
      positivity
    · rfl

private theorem mass_split (p : ℝ) (V W : Finset R) (hVW : Disjoint V W)
    (Q P : Finset R → Prop) :
    mass p (V ∪ W) (fun S => Q (S ∩ V) ∧ P (S ∩ W)) = mass p V Q * mass p W P := by
  classical
  have recover (S : Finset R) (hS : S ⊆ V ∪ W) : (S ∩ V) ∪ (S ∩ W) = S := by
    ext r
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      rcases mem_union.mp (hS hs) with hv | hw
      · exact Or.inl ⟨hs, hv⟩
      · exact Or.inr ⟨hs, hw⟩
  have meet_left (A B : Finset R) (hA : A ⊆ V) (hB : B ⊆ W) : (A ∪ B) ∩ V = A := by
    ext r
    simp only [mem_union, mem_inter]
    constructor
    · rintro ⟨ha | hb, hv⟩
      · exact ha
      · exact (disjoint_left.mp hVW hv (hB hb)).elim
    · exact fun ha => ⟨Or.inl ha, hA ha⟩
  have meet_right (A B : Finset R) (hA : A ⊆ V) (hB : B ⊆ W) : (A ∪ B) ∩ W = B := by
    rw [union_comm]
    ext r
    simp only [mem_union, mem_inter]
    constructor
    · rintro ⟨hb | ha, hw⟩
      · exact hb
      · exact (disjoint_left.mp hVW (hA ha) hw).elim
    · exact fun hb => ⟨Or.inl hb, hB hb⟩
  unfold mass
  rw [sum_mul_sum]
  let f := fun A : Finset R × Finset R =>
    (if Q A.1 then weight p V A.1 else 0) * (if P A.2 then weight p W A.2 else 0)
  have hf := sum_product V.powerset W.powerset f
  dsimp [f] at hf
  rw [← hf]
  refine sum_bij (fun S _ => (S ∩ V, S ∩ W)) ?_ ?_ ?_ ?_
  · intro S _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro A hA B hB he
    calc
      A = (A ∩ V) ∪ (A ∩ W) := (recover A (mem_powerset.mp hA)).symm
      _ = (B ∩ V) ∪ (B ∩ W) := congrArg (fun T : Finset R × Finset R => T.1 ∪ T.2) he
      _ = B := recover B (mem_powerset.mp hB)
  · rintro ⟨A, B⟩ hab
    have ha := mem_powerset.mp (mem_product.mp hab).1
    have hb := mem_powerset.mp (mem_product.mp hab).2
    refine ⟨A ∪ B, mem_powerset.mpr (union_subset_union ha hb), ?_⟩
    simp [meet_left A B ha hb, meet_right A B ha hb]
  · intro S hS
    have hD : Disjoint (S ∩ V) (S ∩ W) :=
      disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hVW)
    have hsc : (S ∩ V).card + (S ∩ W).card = S.card := by
      rw [← card_union_of_disjoint hD, recover S (mem_powerset.mp hS)]
    have hvc := card_le_card (inter_subset_right : S ∩ V ⊆ V)
    have hwc := card_le_card (inter_subset_right : S ∩ W ⊆ W)
    have hcut : (V ∪ W).card - S.card =
        (V.card - (S ∩ V).card) + (W.card - (S ∩ W).card) := by
      rw [card_union_of_disjoint hVW]
      omega
    by_cases hQ : Q (S ∩ V) <;> by_cases hP : P (S ∩ W)
    all_goals simp only [hQ, hP, true_and, false_and, and_false, if_true, if_false,
        mul_zero, zero_mul]
    unfold weight
    rw [hcut, ← hsc, pow_add, pow_add]
    ring

private theorem mass_total (p : ℝ) (U : Finset R) : mass p U (fun _ => True) = 1 := by
  classical
  simp only [mass, if_true, weight]
  rw [sum_powerset_apply_card (fun i => p ^ i * (1 - p) ^ (U.card - i))]
  simpa only [nsmul_eq_mul, mul_comm (↑(U.card.choose _) : ℝ), add_sub_cancel,
    one_pow] using (add_pow p (1-p) U.card).symm

private theorem mass_single (p : ℝ) {U A : Finset R} (hAU : A ⊆ U) :
    mass p U (fun S => S = A) = weight p U A := by
  classical
  unfold mass
  rw [sum_eq_single A]
  · simp
  · intro S hS hn
    simp [hn]
  · intro hn
    exact (hn (mem_powerset.mpr hAU)).elim

private theorem mass_avoid_single (p : ℝ) {U A : Finset R} (hAU : A ⊆ U) :
    mass p U (fun S => S ≠ A) = 1 - weight p U A := by
  classical
  have hsum : mass p U (fun S => S ≠ A) + mass p U (fun S => S = A)
      = mass p U (fun _ => True) := by
    simp only [mass, ← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    by_cases h : S = A <;> simp [h]
  rw [mass_total, mass_single p hAU] at hsum
  linarith

private theorem mass_avoid_packed (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : 0 ≤ θ)
    (F : R → Finset R) (J U : Finset R)
    (hsub : ∀ r ∈ J, F r ⊆ U) (hs : ∀ r ∈ J, r ∈ F r)
    (hw : ∀ r ∈ J, 1 - θ ≤ weight p (F r) {r})
    (hD : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → Disjoint (F r) (F s)) :
    mass p U (fun S => ∀ r ∈ J, S ∩ F r ≠ {r}) ≤ θ ^ J.card := by
  classical
  induction J using Finset.induction_on generalizing U with
  | empty => simp [mass_total]
  | @insert r J hr ih =>
    have hV : F r ⊆ U := hsub r (mem_insert_self _ _)
    let V := F r
    let W := U \ V
    have hVW : Disjoint V W :=
      disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hw).2 hv
    have hU : V ∪ W = U := by simpa [W] using union_sdiff_of_subset hV
    have hrest (s : R) (hst : s ∈ J) : F s ⊆ W := by
      intro t ht
      refine mem_sdiff.mpr ⟨hsub s (mem_insert_of_mem hst) ht, ?_⟩
      intro hv
      exact disjoint_left.mp
        (hD r (mem_insert_self _ _) s (mem_insert_of_mem hst) (by
          intro he; subst s; exact hr hst)) hv ht
    have hrewrite : mass p U (fun S => ∀ s ∈ insert r J, S ∩ F s ≠ {s}) =
        mass p V (fun S => S ≠ {r}) *
          mass p W (fun S => ∀ s ∈ J, S ∩ F s ≠ {s}) := by
      rw [← hU, ← mass_split p V W hVW]
      apply mass_congr_on
      intro S hS
      have hInt (s : R) (ht : s ∈ J) : (S ∩ W) ∩ F s = S ∩ F s := by
        rw [inter_assoc, inter_eq_right.mpr (hrest s ht)]
      simp only [forall_mem_insert, V]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨ha, fun s hs => by rw [hInt s hs]; exact hb s hs⟩
      · rintro ⟨ha, hb⟩
        exact ⟨ha, fun s hs => by simpa only [hInt s hs] using hb s hs⟩
    rw [hrewrite, card_insert_of_notMem hr, pow_succ']
    have hleft : mass p V (fun S => S ≠ {r}) ≤ θ := by
      have hm := mass_avoid_single p (singleton_subset_iff.mpr (hs r (mem_insert_self _ _)))
      change mass p V (fun S => S ≠ {r}) = 1 - weight p V {r} at hm
      rw [hm]
      linarith [hw r (mem_insert_self _ _)]
    have hright := ih W hrest
      (fun s hs' => hs s (mem_insert_of_mem hs'))
      (fun s hs' => hw s (mem_insert_of_mem hs'))
      (fun s hs' t ht hne => hD s (mem_insert_of_mem hs') t (mem_insert_of_mem ht) hne)
    have h0 : 0 ≤ mass p W (fun S => ∀ s ∈ J, S ∩ F s ≠ {s}) := by
      unfold mass
      apply sum_nonneg
      intro S hS
      split_ifs
      · unfold weight
        positivity
      · rfl
    exact mul_le_mul hleft hright h0 hθ

private theorem slice_mass_lb (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    1 ≤ ((m : ℝ) + 1) * ((m.choose k : ℝ) *
      ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m-k)) := by
  let p : ℝ := (k : ℝ) / m
  let q : ℝ := 1 - p
  let f : ℕ → ℝ := fun j => p ^ j * q ^ (m-j) * (m.choose j : ℝ)
  have hm : (0 : ℝ) < m := by exact_mod_cast (hk.trans hkm)
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := (div_lt_one hm).mpr (by exact_mod_cast hkm)
  have hq : 0 < q := by dsimp [q]; linarith
  have hpq : (m : ℝ) * p = k := by dsimp [p]; field_simp
  have hf (j : ℕ) : 0 ≤ f j := by unfold f; positivity
  have hstep (j : ℕ) (hj : j < m) :
      f (j+1) * (((j : ℝ) + 1) * q) = f j * (((m : ℝ) - j) * p) := by
    have hchoose : (m.choose (j+1) : ℝ) * ((j : ℝ)+1) =
        (m.choose j : ℝ) * ((m : ℝ)-j) := by
      have he := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m j)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj.le] using he
    have hsub : m - j = m - (j+1) + 1 := by omega
    dsimp [f]
    have hpow : q ^ (m-j) = q ^ (m-(j+1)) * q := by rw [hsub, pow_succ]
    rw [hpow, pow_succ]
    calc
      _ = (p ^ j * p * (q ^ (m-(j+1)) * q)) *
          ((m.choose (j+1) : ℝ) * (↑j+1)) := by ring
      _ = _ := by rw [hchoose]; ring
  have hup (j : ℕ) (hj : j < k) : f j ≤ f (j+1) := by
    have he : ((j : ℝ) + 1) * q ≤ ((m : ℝ) - j) * p := by
      dsimp [q]
      have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      nlinarith only [hpq, hj', hp]
    have hpos : 0 < ((j : ℝ) + 1) * q := by positivity
    have hmul : f j * (((j : ℝ)+1)*q) ≤ f (j+1) * (((j : ℝ)+1)*q) := by
      rw [hstep j (hj.trans hkm)]
      exact mul_le_mul_of_nonneg_left he (hf j)
    by_contra! h
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right h hpos)
  have hdown (j : ℕ) (hkj : k ≤ j) (hj : j < m) : f (j+1) ≤ f j := by
    have he : ((m : ℝ) - j) * p ≤ ((j : ℝ) + 1) * q := by
      dsimp [q]
      have hj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      nlinarith only [hpq, hj', hp']
    have hpos : 0 < ((j : ℝ) + 1) * q := by positivity
    have hmul : f (j+1) * (((j : ℝ)+1)*q) ≤ f j * (((j : ℝ)+1)*q) := by
      rw [hstep j hj]
      exact mul_le_mul_of_nonneg_left he (hf j)
    by_contra! h
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right h hpos)
  have chainUp (a b : ℕ) (ha : a ≤ b) (hb : b ≤ k) : f a ≤ f b := by
    induction b, ha using Nat.le_induction with
    | base => rfl
    | succ j haj ih => exact (ih (by omega)).trans (hup j (by omega))
  have chainDown (j : ℕ) (hj : k ≤ j) (hj' : j ≤ m) : f j ≤ f k := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih => exact (hdown j hkj (by omega)).trans (ih (by omega))
  have hmode (j : ℕ) (hj : j ≤ m) : f j ≤ f k := by
    by_cases h : j ≤ k
    · exact chainUp j k h le_rfl
    · exact chainDown j (by omega) hj
  have hunit : (p + q) ^ m = 1 := by dsimp [q]; ring_nf
  have hb := add_pow p q m
  rw [hunit] at hb
  have htop : (∑ j ∈ range (m + 1), f j) ≤
      ∑ _j ∈ range (m + 1), f k := sum_le_sum fun j hj => hmode j (by
        have := mem_range.mp hj
        omega)
  rw [← hb] at htop
  · simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at htop
    dsimp [f, p, q] at htop
    convert htop using 1; ring

end OMA.S_mo_371370

open Finset Filter OMA.S_mo_371370
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_371370.main := by
  classical
  intro d D B hd hD hB ε hε
  let b := d * D
  let M := b * b
  let c : ℝ := (1 / (B : ℝ)) * (1 / 2 : ℝ) ^ b
  let θ : ℝ := 1 - c
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hBR : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c ≤ 1 := by
    dsimp only [c]
    have hB' : (1 : ℝ) / B ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hp' : (1 / 2 : ℝ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa only [one_mul] using mul_le_mul hB' hp' (by positivity : 0 ≤ (1 / 2 : ℝ) ^ b) zero_le_one
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ' : θ < 1 := by dsimp [θ]; linarith
  have hn : ‖θ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hθ]
  have hlin : Summable (fun j : ℕ => (j : ℝ) * θ ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hg : Summable (fun j : ℕ => θ ^ j) := summable_geometric_of_norm_lt_one hn
  have hdecay : Tendsto (fun j : ℕ => (M : ℝ) * ((j : ℝ)+1) * θ ^ j) atTop (𝓝 0) := by
    have ht := ((hlin.add hg).mul_left (M : ℝ)).tendsto_atTop_zero
    convert ht using 1
    ext j
    ring
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hdecay.eventually_lt_const hε)
  refine ⟨M * j₀ + 1, ?_⟩
  intro k hk L R _ _ _ _ G _ _ hm1 hm2 hr hl
  let m := Fintype.card R
  let P : ℝ := (k : ℝ)/m
  let j := m / M
  have hk' : 0 < k := by omega
  have hm : 0 < m := by dsimp [m]; omega
  have hkm : k < m := by dsimp [m]; omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hP : 0 < P := by dsimp [P]; positivity
  have hP2 : P ≤ 1/2 := by
    apply (div_le_iff₀ hmR).mpr
    have : (2 : ℝ) * k ≤ m := by exact_mod_cast hm1
    linarith
  have hPinv : (1 : ℝ)/B ≤ P := by
    have hBpos : (0 : ℝ) < B := by positivity
    have hz : (m : ℝ) ≤ (B : ℝ) * k := by exact_mod_cast hm2
    exact (div_le_div_iff₀ hBpos hmR).mpr (by simpa [mul_comm] using hz)
  have hP1 : P ≤ 1 := by linarith
  have hq : (1/2 : ℝ) ≤ 1-P := by linarith
  have hpack : M * j ≤ m := Nat.mul_div_le m M
  obtain ⟨J, hJ, hdisjoint⟩ := pack_footprints G (by omega) hD hr hl hpack
  have hw (r : R) (h : r ∈ J) : 1 - θ ≤ weight P (footprint G r) {r} := by
    have hcard := card_footprint_le G hr hl r
    have he : (footprint G r).card - 1 ≤ b := by dsimp [b]; omega
    have hcθ : 1 - θ = c := by dsimp [θ]; ring
    rw [hcθ]
    simp only [c, weight, card_singleton, pow_one]
    calc
      _ ≤ P * (1 / 2 : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right hPinv (by positivity)
      _ ≤ P * (1 / 2 : ℝ) ^ ((footprint G r).card - 1) := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le he
        rw [ht, pow_add]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _) hP.le
  have hmass := mass_avoid_packed P θ hP.le hP1 hθ (footprint G) J univ
    (fun _ _ => subset_univ _) (fun r _ => mem_footprint_self G r (card_pos.mp (by
      rw [hr]; omega))) hw hdisjoint
  rw [hJ] at hmass
  have hlow :
      mass P univ (fun S => S ∈ samplesWithoutWitness G k d) ≤ θ ^ j := by
    refine (mass_mono P hP.le hP1 _ ?_).trans hmass
    intro S _ hS r hR hE
    have hn : (leftOf G r).Nonempty := card_pos.mp (by rw [hr]; omega)
    obtain ⟨hactive, hsingle⟩ := sampledNeighbors_of_isolated_right G S r hn hE
    exact (mem_filter.mp hS).2 ⟨leftOf G r, hactive, hr r, by simp [hsingle]⟩
  let w : ℝ := P ^ k * (1-P) ^ (m-k)
  have hmass_eq : mass P univ (fun S => S ∈ samplesWithoutWitness G k d) =
      ((samplesWithoutWitness G k d).card : ℝ) * w := by
    have hsub : samplesWithoutWitness G k d ⊆ (univ : Finset R).powerset :=
      fun S _ => mem_powerset.mpr (subset_univ S)
    let term : Finset R → ℝ := fun S =>
      @ite ℝ (S ∈ samplesWithoutWitness G k d) (Classical.propDecidable _) (weight P univ S) 0
    change (∑ S ∈ (univ : Finset R).powerset, term S) = _
    calc
      _ = ∑ S ∈ samplesWithoutWitness G k d, term S :=
        (sum_subset (f := term) hsub (fun S _ hS => by simp [term, hS])).symm
      _ = ∑ _S ∈ samplesWithoutWitness G k d, w := by
        apply sum_congr rfl
        intro S hS
        have hcS : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
        simp [term, hS, weight, hcS, m, w]
      _ = _ := by simp [nsmul_eq_mul]
  rw [hmass_eq] at hlow
  have hslice : 1 ≤ ((m : ℝ)+1) * ((m.choose k : ℝ) * w) := by
    simpa [w, P, mul_assoc] using slice_mass_lb m k hk' hkm
  have hj : j₀ ≤ j := (Nat.le_div_iff_mul_le hM).mpr (by
    have : M * j₀ ≤ m := by dsimp [m]; omega
    simpa [Nat.mul_comm] using this)
  have hsize : m + 1 ≤ M * (j + 1) := by
    have hmod := Nat.mod_lt m hM
    have he := Nat.mod_add_div m M
    have hsum : m < M * j + M := by dsimp [j]; omega
    rw [Nat.mul_succ]
    omega
  have hmSize : (m : ℝ) + 1 ≤ (M : ℝ) * ((j : ℝ) + 1) := by exact_mod_cast hsize
  have hsmall : ((m : ℝ) + 1) * θ ^ j ≤ ε :=
    (mul_le_mul_of_nonneg_right hmSize (pow_nonneg hθ _)).trans (hj₀ j hj).le
  change ((samplesWithoutWitness G k d).card : ℝ) ≤ ε * (m.choose k : ℝ)
  calc
    _ ≤ ((samplesWithoutWitness G k d).card : ℝ) * (((m : ℝ)+1) * ((m.choose k : ℝ) * w)) := by
      simpa using mul_le_mul_of_nonneg_left hslice (Nat.cast_nonneg (samplesWithoutWitness G k d).card)
    _ = (((m : ℝ)+1) * (((samplesWithoutWitness G k d).card : ℝ) * w)) * (m.choose k : ℝ) := by ring
    _ ≤ (((m : ℝ)+1) * θ ^ j) * (m.choose k : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
