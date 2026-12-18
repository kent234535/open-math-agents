import OMAStatements.S_mo_405263

open scoped BigOperators
open OMA.S_mo_405263

/-! ### Section 1: Molecule algebra and duality pairing -/

private lemma addMol_zero {X : Type*} (m : Molecule X) : addMol m (zeroMol X) = m :=
  Subtype.ext (add_zero m.1)

private lemma zero_addMol {X : Type*} (m : Molecule X) : addMol (zeroMol X) m = m :=
  Subtype.ext (zero_add m.1)

private lemma addMol_assoc {X : Type*} (m₁ m₂ m₃ : Molecule X) :
    addMol (addMol m₁ m₂) m₃ = addMol m₁ (addMol m₂ m₃) :=
  Subtype.ext (add_assoc m₁.1 m₂.1 m₃.1)

private lemma smulMol_zero {X : Type*} (m : Molecule X) : smulMol 0 m = zeroMol X :=
  Subtype.ext (zero_smul ℝ m.1)

private lemma smulMol_zeroMol {X : Type*} (a : ℝ) : smulMol a (zeroMol X) = zeroMol X :=
  Subtype.ext (smul_zero a)

private lemma smulMol_one {X : Type*} (m : Molecule X) : smulMol 1 m = m :=
  Subtype.ext (one_smul ℝ m.1)

private lemma smulMol_smul {X : Type*} (a b : ℝ) (m : Molecule X) :
    smulMol a (smulMol b m) = smulMol (a * b) m :=
  Subtype.ext (smul_smul a b m.1)

private lemma smulMol_add {X : Type*} (a : ℝ) (m₁ m₂ : Molecule X) :
    smulMol a (addMol m₁ m₂) = addMol (smulMol a m₁) (smulMol a m₂) :=
  Subtype.ext (smul_add a m₁.1 m₂.1)

private lemma pairing_zero {X : Type*} (f : X → ℝ) : pairing f (zeroMol X) = 0 := by
  simp [pairing, zeroMol]

private lemma pairing_elemMol {X : Type*} (f : X → ℝ) (p q : X) :
    pairing f (elemMol p q) = f p - f q := by
  classical
  dsimp [pairing, elemMol]
  rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rw [Finsupp.sum_neg_index (fun _ => zero_mul _)]
  simp [sub_eq_add_neg]

private lemma pairing_smul {X : Type*} (f : X → ℝ) (a : ℝ) (m : Molecule X) :
    pairing f (smulMol a m) = a * pairing f m := by
  dsimp [pairing, smulMol]
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _)]
  simp [Finsupp.sum, Finset.mul_sum, mul_assoc]

private lemma pairing_add {X : Type*} (f : X → ℝ) (m₁ m₂ : Molecule X) :
    pairing f (addMol m₁ m₂) = pairing f m₁ + pairing f m₂ := by
  dsimp [pairing, addMol]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma pairing_sub {X : Type*} (f : X → ℝ) (m₁ m₂ : Molecule X) :
    pairing f (subMol m₁ m₂) = pairing f m₁ - pairing f m₂ := by
  dsimp [subMol]
  rw [pairing_add, pairing_smul]
  ring

private lemma pairing_add_const {X : Type*} (f : X → ℝ) (c : ℝ) (m : Molecule X) :
    pairing (fun x => f x + c) m = pairing f m := by
  have h : pairing (fun x => f x + c) m = pairing f m + (m.1.sum fun _ a => a) * c := by
    simp [pairing, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [h, m.2, zero_mul, add_zero]

private lemma molOfList_append {X : Type*} (L₁ L₂ : List (ℝ × X × X)) :
    molOfList (L₁ ++ L₂) = addMol (molOfList L₁) (molOfList L₂) := by
  induction L₁ with
  | nil => simp [molOfList, zero_addMol]
  | cons hd tl ih =>
    rcases hd with ⟨a, p, q⟩
    simp [molOfList, ih, addMol_assoc]

private lemma listCost_append {X : Type*} [PseudoMetricSpace X] (L₁ L₂ : List (ℝ × X × X)) :
    listCost (L₁ ++ L₂) = listCost L₁ + listCost L₂ := by
  induction L₁ with
  | nil => simp [listCost]
  | cons hd tl ih =>
    rcases hd with ⟨a, p, q⟩
    simp [listCost, ih, add_assoc]

private lemma listCost_nonneg {X : Type*} [PseudoMetricSpace X] (L : List (ℝ × X × X)) :
    0 ≤ listCost L := by
  induction L with
  | nil => simp [listCost]
  | cons hd tl ih =>
    rcases hd with ⟨a, p, q⟩
    exact add_nonneg (mul_nonneg (abs_nonneg a) dist_nonneg) ih

private lemma molOfList_scale {X : Type*} (a : ℝ) (L : List (ℝ × X × X)) :
    molOfList (L.map fun ⟨c, p, q⟩ => (a * c, p, q)) = smulMol a (molOfList L) := by
  induction L with
  | nil => simp [molOfList, smulMol_zeroMol]
  | cons hd tl ih =>
    rcases hd with ⟨c, p, q⟩
    simp [molOfList, ih, smulMol_add, smulMol_smul]

private lemma listCost_scale {X : Type*} [PseudoMetricSpace X] (a : ℝ) (L : List (ℝ × X × X)) :
    listCost (L.map fun ⟨c, p, q⟩ => (a * c, p, q)) = |a| * listCost L := by
  induction L with
  | nil => simp [listCost]
  | cons hd tl ih =>
    rcases hd with ⟨c, p, q⟩
    simp [listCost, ih, abs_mul, mul_add, mul_assoc]

private lemma pairing_list_le {X : Type*} [PseudoMetricSpace X] {e : X} {L : ℝ} {f : X → ℝ}
    (hf : IsLip0 e L f) (Lst : List (ℝ × X × X)) :
    |pairing f (molOfList Lst)| ≤ L * listCost Lst := by
  induction Lst with
  | nil => simp [molOfList, listCost, pairing_zero]
  | cons hd tl ih =>
    rcases hd with ⟨a, p, q⟩
    simp only [molOfList, listCost, pairing_add, pairing_smul, pairing_elemMol, mul_add]
    calc
      |a * (f p - f q) + pairing f (molOfList tl)|
          ≤ |a * (f p - f q)| + |pairing f (molOfList tl)| := abs_add_le _ _
      _ = |a| * |f p - f q| + |pairing f (molOfList tl)| := by rw [abs_mul]
      _ ≤ |a| * (L * dist p q) + L * listCost tl :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2.2 p q) (abs_nonneg a)) ih
      _ = L * (|a| * dist p q) + L * listCost tl := by ring

private lemma molOfList_map_elem {X : Type*} (e : X) (l : List X) (g : X → ℝ) :
    (molOfList (l.map fun x => (g x, x, e))).1 =
      (l.map fun x => g x • (Finsupp.single x (1 : ℝ) - Finsupp.single e (1 : ℝ))).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    change (g hd • (Finsupp.single hd (1 : ℝ) - Finsupp.single e (1 : ℝ))) +
      (molOfList (tl.map fun x => (g x, x, e))).1 = _
    rw [ih]
    rfl

private lemma exists_list_of_mol {X : Type*} (e : X) (m : Molecule X) :
    ∃ L : List (ℝ × X × X), molOfList L = m := by
  classical
  refine ⟨m.1.support.toList.map (fun x => (m.1 x, x, e)), ?_⟩
  apply Subtype.ext
  rw [molOfList_map_elem]
  have hsum : (m.1.support.toList.map fun x =>
      m.1 x • (Finsupp.single x (1 : ℝ) - Finsupp.single e (1 : ℝ))).sum =
      ∑ x ∈ m.1.support, m.1 x • (Finsupp.single x (1 : ℝ) - Finsupp.single e (1 : ℝ)) := by
    simp
  rw [hsum]
  ext y
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_apply, smul_eq_mul,
    mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  have h1 : (∑ x ∈ m.1.support, if x = y then m.1 x else 0) = m.1 y := by
    by_cases hy : y ∈ m.1.support
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hby; simp [hby]
      · intro h; exact (h hy).elim
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hy).symm
      · intro b hb
        have hby : b ≠ y := fun h => hy (h ▸ hb)
        simp [hby]
  have h2 : (∑ x ∈ m.1.support, if e = y then m.1 x else 0) = 0 := by
    by_cases hey : e = y
    · simp only [hey, ↓reduceIte]
      exact m.2
    · simp [hey]
  rw [h1, h2, sub_zero]

private lemma costSet_nonempty {X : Type*} [PseudoMetricSpace X] (e : X) (m : Molecule X) :
    { c : ℝ | ∃ L : List (ℝ × X × X), molOfList L = m ∧ listCost L = c }.Nonempty := by
  rcases exists_list_of_mol e m with ⟨L, hL⟩
  exact ⟨listCost L, L, hL, rfl⟩

private lemma costSet_bddBelow {X : Type*} [PseudoMetricSpace X] (m : Molecule X) :
    BddBelow { c : ℝ | ∃ L : List (ℝ × X × X), molOfList L = m ∧ listCost L = c } :=
  ⟨0, by rintro c ⟨L, _, rfl⟩; exact listCost_nonneg L⟩

/-! ### Section 2: Arens-Eells norm axioms and `Lip_0` duality -/

private lemma aeNorm_nonneg {X : Type*} [PseudoMetricSpace X] (m : Molecule X) :
    0 ≤ aeNorm m :=
  Real.sInf_nonneg (by rintro c ⟨L, _, rfl⟩; exact listCost_nonneg L)

private lemma aeNorm_le_listCost {X : Type*} [PseudoMetricSpace X]
    {m : Molecule X} {L : List (ℝ × X × X)} (hL : molOfList L = m) :
    aeNorm m ≤ listCost L :=
  csInf_le (costSet_bddBelow m) ⟨L, hL, rfl⟩

private lemma pairing_abs_le_aeNorm {X : Type*} [PseudoMetricSpace X] {e : X} {L : ℝ} {f : X → ℝ}
    (hf : IsLip0 e L f) (m : Molecule X) : |pairing f m| ≤ L * aeNorm m := by
  rcases eq_or_lt_of_le hf.2.1 with rfl | hLpos
  · rcases exists_list_of_mol e m with ⟨Lst, rfl⟩
    have h := pairing_list_le hf Lst
    simp only [zero_mul] at h ⊢
    exact h
  · rw [← div_le_iff₀' hLpos]
    refine le_csInf (costSet_nonempty e m) ?_
    rintro c ⟨Lst, rfl, rfl⟩
    rw [div_le_iff₀' hLpos]
    exact pairing_list_le hf Lst

private lemma aeNorm_zero {X : Type*} [PseudoMetricSpace X] : aeNorm (zeroMol X) = 0 :=
  le_antisymm (aeNorm_le_listCost (L := []) rfl) (aeNorm_nonneg _)

private lemma aeNorm_elemMol {X : Type*} [PseudoMetricSpace X] (p q : X) :
    aeNorm (elemMol p q) = dist p q := by
  refine le_antisymm ?_ ?_
  · have hrep : molOfList [(1, p, q)] = elemMol p q := by
      simp [molOfList, smulMol_one, addMol_zero]
    have hle := aeNorm_le_listCost hrep
    simpa [listCost] using hle
  · have hf : IsLip0 q 1 (fun x => dist x q) :=
      ⟨dist_self q, zero_le_one, fun x y => by simpa using abs_dist_sub_le x y q⟩
    have h := pairing_abs_le_aeNorm hf (elemMol p q)
    rw [pairing_elemMol, dist_self, sub_zero, abs_of_nonneg dist_nonneg, one_mul] at h
    exact h

private lemma aeNorm_smul {X : Type*} [PseudoMetricSpace X] (e : X) (a : ℝ) (m : Molecule X) :
    aeNorm (smulMol a m) = |a| * aeNorm m := by
  by_cases ha : a = 0
  · subst ha
    simp [smulMol_zero, aeNorm_zero]
  have habs : 0 < |a| := abs_pos.mpr ha
  have hle : ∀ (t : ℝ) (w : Molecule X), t ≠ 0 → aeNorm (smulMol t w) ≤ |t| * aeNorm w := by
    intro t w ht
    have htabs : 0 < |t| := abs_pos.mpr ht
    rw [← div_le_iff₀' htabs]
    refine le_csInf (costSet_nonempty e w) ?_
    rintro c ⟨L, rfl, rfl⟩
    rw [div_le_iff₀' htabs, ← listCost_scale t L]
    exact aeNorm_le_listCost (molOfList_scale t L)
  refine le_antisymm (hle a m ha) ?_
  have hinv := hle a⁻¹ (smulMol a m) (inv_ne_zero ha)
  rw [smulMol_smul, inv_mul_cancel₀ ha, smulMol_one, abs_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt habs)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt habs), one_mul] at hmul

private lemma aeNorm_add {X : Type*} [PseudoMetricSpace X] (e : X) (m₁ m₂ : Molecule X) :
    aeNorm (addMol m₁ m₂) ≤ aeNorm m₁ + aeNorm m₂ := by
  have h1 : aeNorm (addMol m₁ m₂) - aeNorm m₂ ≤ aeNorm m₁ := by
    refine le_csInf (costSet_nonempty e m₁) ?_
    rintro c₁ ⟨L₁, rfl, rfl⟩
    have h2 : aeNorm (addMol (molOfList L₁) m₂) - listCost L₁ ≤ aeNorm m₂ := by
      refine le_csInf (costSet_nonempty e m₂) ?_
      rintro c₂ ⟨L₂, rfl, rfl⟩
      have hrep := aeNorm_le_listCost (molOfList_append L₁ L₂)
      rw [listCost_append] at hrep
      linarith
    linarith
  linarith

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma aeNorm_eq_zero_iff {X : Type*} [MetricSpace X] (m : Molecule X) :
    aeNorm m = 0 ↔ m = zeroMol X := by
  classical
  constructor
  · intro h0
    by_contra hne
    have hne1 : m.1 ≠ 0 := fun h => hne (Subtype.ext h)
    have hsupp : m.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne1
    rcases hsupp with ⟨p, hp⟩
    have hmp : m.1 p ≠ 0 := Finsupp.mem_support_iff.mp hp
    let S : Finset X := m.1.support.erase p
    let r : ℝ := if hS : S.Nonempty then S.inf' hS (fun q => dist p q) else 1
    have hr_pos : 0 < r := by
      dsimp [r]
      split_ifs with hS
      · rw [Finset.lt_inf'_iff]
        intro q hq
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        exact dist_pos.mpr hqp.symm
      · exact zero_lt_one
    have hr_le : ∀ q ∈ S, r ≤ dist q p := by
      intro q hq
      have hS : S.Nonempty := ⟨q, hq⟩
      dsimp [r]
      rw [dif_pos hS, dist_comm]
      exact Finset.inf'_le (fun q => dist p q) hq
    let g : X → ℝ := fun x => max 0 (r - dist x p)
    let f : X → ℝ := fun x => g x - g p
    have hf : IsLip0 p 1 f := by
      refine ⟨sub_self _, zero_le_one, fun x y => ?_⟩
      rw [one_mul]
      have hsub : f x - f y = max 0 (r - dist x p) - max 0 (r - dist y p) := by
        dsimp [f, g]; ring
      rw [hsub]
      calc
        |max 0 (r - dist x p) - max 0 (r - dist y p)|
            ≤ |(r - dist x p) - (r - dist y p)| := abs_max_zero_sub_le _ _
        _ = |dist y p - dist x p| := by ring_nf
        _ ≤ dist y x := abs_dist_sub_le y x p
        _ = dist x y := dist_comm y x
    have hpair : pairing f m = m.1 p * r := by
      have hc : pairing f m = pairing g m := by
        simpa [f, sub_eq_add_neg] using pairing_add_const g (-g p) m
      rw [hc]
      dsimp [pairing]
      rw [Finsupp.sum]
      rw [Finset.sum_eq_single p]
      · simp [g, dist_self, max_eq_right (le_of_lt hr_pos)]
      · intro q hq hqp
        have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hqp, hq⟩
        have hle : r - dist q p ≤ 0 := sub_nonpos.mpr (hr_le q hqS)
        simp [g, max_eq_left hle]
      · intro hp'; exact (hp' hp).elim
    have hle := pairing_abs_le_aeNorm hf m
    rw [hpair, h0, mul_zero, abs_mul, abs_of_pos hr_pos] at hle
    have hpos : 0 < |m.1 p| * r := mul_pos (abs_pos.mpr hmp) hr_pos
    linarith
  · rintro rfl
    exact aeNorm_zero

private lemma isLip0_iff_duality {X : Type*} [PseudoMetricSpace X] (e : X) (L : ℝ) (f : X → ℝ) :
    IsLip0 e L f ↔ (f e = 0 ∧ 0 ≤ L ∧ ∀ w : Molecule X, |pairing f w| ≤ L * aeNorm w) := by
  constructor
  · intro hf
    exact ⟨hf.1, hf.2.1, pairing_abs_le_aeNorm hf⟩
  · rintro ⟨hfe, hL, hbound⟩
    refine ⟨hfe, hL, fun x y => ?_⟩
    have h := hbound (elemMol x y)
    rwa [pairing_elemMol, aeNorm_elemMol] at h

/-! ### Section 3: Cycle obstruction and compactness of `HarmonicCompact` -/

private lemma cycle_obstruction (X : Type) (p₀ p₁ p₂ : X) :
    addMol (addMol (elemMol p₀ p₁) (elemMol p₁ p₂)) (elemMol p₂ p₀) = zeroMol X ∧
    ¬ ∃ f : X → ℝ,
      pairing f (elemMol p₀ p₁) = 1 ∧
      pairing f (elemMol p₁ p₂) = 0 ∧
      pairing f (elemMol p₂ p₀) = 0 := by
  constructor
  · apply Subtype.ext
    ext x
    simp [addMol, elemMol, zeroMol]
  · rintro ⟨f, h1, h2, h3⟩
    rw [pairing_elemMol] at h1 h2 h3
    linarith

private lemma harmonicVal_compact : IsCompact (Set.range harmonicVal) := by
  have hrange : Set.range harmonicVal =
      insert (0 : ℝ) (Set.range fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | none => exact Set.mem_insert 0 _
      | some n => exact Set.mem_insert_of_mem 0 ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some n, rfl⟩
  rw [hrange]
  have htend : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h1 : 1 / ε < (n : ℝ) + 1 := by
      have hle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  exact htend.isCompact_insert_range

/-! ### Section 4: Biorthogonality, `ℓ¹`-isometry, and Schauder basis on `HarmonicCompact` -/

private lemma step_pos (i : ℕ) : (0 : ℝ) < ((i : ℝ) + 1) * ((i : ℝ) + 2) := by
  positivity

private lemma harmonic_step_diff (i : ℕ) :
    harmonicVal (some i) - harmonicVal (some (i + 1)) =
      (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  dsimp [harmonicVal]
  push_cast
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (i : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma dist_harmonic_consec (i : ℕ) :
    dist (some i : HarmonicCompact) (some (i + 1)) =
      (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
  change |harmonicVal (some i) - harmonicVal (some (i + 1))| = _
  rw [harmonic_step_diff, abs_of_pos (div_pos one_pos (step_pos i))]

private lemma aeNorm_basisMol (i : ℕ) : aeNorm (basisMol i) = 1 := by
  dsimp [basisMol]
  rw [aeNorm_smul (none : HarmonicCompact), aeNorm_elemMol, dist_harmonic_consec,
    abs_of_pos (step_pos i)]
  have hne : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≠ 0 := ne_of_gt (step_pos i)
  field_simp

private lemma harmonicVal_anti {a b : ℕ} (hab : a ≤ b) :
    harmonicVal (some b) ≤ harmonicVal (some a) := by
  dsimp [harmonicVal]
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hab
  exact one_div_le_one_div_of_le ha hle

private lemma harmonicVal_nonneg (x : HarmonicCompact) : 0 ≤ harmonicVal x := by
  cases x with
  | none => exact le_refl 0
  | some n => dsimp [harmonicVal]; positivity

private lemma dualFunc_isLip0 (j : ℕ) : IsLip0 (none : HarmonicCompact) 1 (dualFunc j) := by
  refine ⟨rfl, zero_le_one, fun x y => ?_⟩
  rw [one_mul]
  change |dualFunc j x - dualFunc j y| ≤ |harmonicVal x - harmonicVal y|
  have hc_pos : (0 : ℝ) < (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
    div_pos one_pos (step_pos j)
  have hstep : harmonicVal (some j) - harmonicVal (some (j + 1)) =
      (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := harmonic_step_diff j
  have haux : ∀ u v : HarmonicCompact,
      dualFunc j u = (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) →
      dualFunc j v = 0 →
      (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ harmonicVal u - harmonicVal v := by
    intro u v hu hv
    cases u with
    | none =>
      dsimp [dualFunc] at hu
      linarith
    | some a =>
      have haj : a ≤ j := by
        dsimp [dualFunc] at hu
        by_contra h
        rw [if_neg h] at hu
        linarith
      have hua : harmonicVal (some j) ≤ harmonicVal (some a) := harmonicVal_anti haj
      cases v with
      | none =>
        have h0 : (0 : ℝ) ≤ harmonicVal (some (j + 1)) := harmonicVal_nonneg _
        have hnone : harmonicVal none = 0 := rfl
        linarith
      | some b =>
        have hjb : j + 1 ≤ b := by
          dsimp [dualFunc] at hv
          by_contra h
          have hbj : b ≤ j := by omega
          rw [if_pos hbj] at hv
          linarith
        have hvb : harmonicVal (some b) ≤ harmonicVal (some (j + 1)) := harmonicVal_anti hjb
        linarith
  have hcases : ∀ z : HarmonicCompact,
      dualFunc j z = (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ∨ dualFunc j z = 0 := by
    intro z
    cases z with
    | none => exact Or.inr rfl
    | some k =>
      dsimp [dualFunc]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  rcases hcases x with hx | hx <;> rcases hcases y with hy | hy
  · rw [hx, hy, sub_self, abs_zero]; exact abs_nonneg _
  · rw [hx, hy, sub_zero, abs_of_pos hc_pos]
    exact le_trans (haux x y hx hy) (le_abs_self _)
  · rw [hx, hy, zero_sub, abs_neg, abs_of_pos hc_pos, abs_sub_comm]
    exact le_trans (haux y x hy hx) (le_abs_self _)
  · rw [hx, hy, sub_self, abs_zero]; exact abs_nonneg _

private lemma pairing_dualFunc_basisMol (i j : ℕ) :
    pairing (dualFunc j) (basisMol i) = if i = j then 1 else 0 := by
  dsimp [basisMol]
  rw [pairing_smul, pairing_elemMol]
  dsimp [dualFunc]
  by_cases hij : i = j
  · subst hij
    have h1 : i ≤ i := le_refl i
    have h2 : ¬ (i + 1 ≤ i) := by omega
    rw [if_pos h1, if_neg h2, sub_zero, if_pos rfl]
    have hne : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≠ 0 := ne_of_gt (step_pos i)
    field_simp
  · rw [if_neg hij]
    by_cases hlt : i < j
    · have h1 : i ≤ j := le_of_lt hlt
      have h2 : i + 1 ≤ j := hlt
      rw [if_pos h1, if_pos h2, sub_self, mul_zero]
    · have h1 : ¬ (i ≤ j) := by omega
      have h2 : ¬ (i + 1 ≤ j) := by omega
      rw [if_neg h1, if_neg h2, sub_self, mul_zero]

private lemma sum_dualFunc_eq (N : ℕ) (x : HarmonicCompact) :
    ∑ i ∈ Finset.range N, dualFunc i x = max 0 (harmonicVal x - (1 : ℝ) / ((N : ℝ) + 1)) := by
  cases x with
  | none =>
    simp only [dualFunc, Finset.sum_const_zero, harmonicVal, zero_sub]
    have hneg : -((1 : ℝ) / ((N : ℝ) + 1)) ≤ 0 := by
      have : (0 : ℝ) < (1 : ℝ) / ((N : ℝ) + 1) := by positivity
      linarith
    exact (max_eq_left hneg).symm
  | some k =>
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, div_one, harmonicVal]
      have hle : (1 : ℝ) / ((k : ℝ) + 1) - 1 ≤ 0 := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
        linarith
      exact (max_eq_left hle).symm
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hkN : k < N
      · have hk_le : k ≤ N := le_of_lt hkN
        have hN_le : (1 : ℝ) / ((N : ℝ) + 1) ≤ harmonicVal (some k) := harmonicVal_anti hk_le
        have hN1_le : (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + 1) ≤ harmonicVal (some k) :=
          harmonicVal_anti (Nat.le_succ_of_le hk_le)
        rw [max_eq_right (sub_nonneg.mpr hN_le), max_eq_right (sub_nonneg.mpr hN1_le)]
        dsimp [dualFunc]
        rw [if_pos hk_le]
        have hstep := harmonic_step_diff N
        dsimp [harmonicVal] at hstep ⊢
        push_cast at hstep ⊢
        linarith
      · by_cases heq : k = N
        · subst heq
          have h0 : harmonicVal (some k) - (1 : ℝ) / ((k : ℝ) + 1) = 0 := by
            dsimp [harmonicVal]; ring
          rw [h0, max_self, zero_add]
          dsimp [dualFunc]
          rw [if_pos (le_refl k)]
          have hstep := harmonic_step_diff k
          have hpos : (0 : ℝ) ≤ (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
            le_of_lt (div_pos one_pos (step_pos k))
          dsimp [harmonicVal] at hstep ⊢
          push_cast at hstep ⊢
          rw [hstep, max_eq_right hpos]
        · have hgt : N < k := by omega
          have hle1 : harmonicVal (some k) - (1 : ℝ) / ((N : ℝ) + 1) ≤ 0 :=
            sub_nonpos.mpr (harmonicVal_anti (le_of_lt hgt))
          have hle2 : harmonicVal (some k) - (1 : ℝ) / (((N + 1 : ℕ) : ℝ) + 1) ≤ 0 :=
            sub_nonpos.mpr (harmonicVal_anti hgt)
          rw [max_eq_left hle1, max_eq_left hle2, zero_add]
          dsimp [dualFunc]
          rw [if_neg (by omega)]

private noncomputable def signComb (c : ℕ → ℝ) (N : ℕ) (x : HarmonicCompact) : ℝ :=
  ∑ i ∈ Finset.range N, (if 0 ≤ c i then (1 : ℝ) else -1) * dualFunc i x

private lemma dualFunc_mono_harmonicVal (i : ℕ) {x y : HarmonicCompact}
    (hxy : harmonicVal y ≤ harmonicVal x) : dualFunc i y ≤ dualFunc i x := by
  have hc : (0 : ℝ) ≤ (1 : ℝ) / (((i : ℝ) + 1) * ((i : ℝ) + 2)) :=
    le_of_lt (div_pos one_pos (step_pos i))
  cases y with
  | none =>
    cases x with
    | none => exact le_refl 0
    | some a =>
      dsimp [dualFunc]
      split_ifs
      · exact hc
      · exact le_refl 0
  | some b =>
    cases x with
    | none =>
      exfalso
      have hpos : (0 : ℝ) < (1 : ℝ) / ((b : ℝ) + 1) := by positivity
      dsimp [harmonicVal] at hxy
      linarith
    | some a =>
      have hab : a ≤ b := by
        by_contra hba
        have hlt : b < a := by omega
        have h1 : (b : ℝ) + 1 < (a : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
        have h2 : (1 : ℝ) / ((a : ℝ) + 1) < (1 : ℝ) / ((b : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) h1
        dsimp [harmonicVal] at hxy
        linarith
      dsimp [dualFunc]
      split_ifs with hbi hai
      · exact le_refl _
      · exact (hai (le_trans hab hbi)).elim
      · exact hc
      · exact le_refl 0

private lemma signComb_isLip0 (c : ℕ → ℝ) (N : ℕ) :
    IsLip0 (none : HarmonicCompact) 1 (signComb c N) := by
  refine ⟨by simp [signComb, dualFunc], zero_le_one, fun x y => ?_⟩
  rw [one_mul]
  change |signComb c N x - signComb c N y| ≤ |harmonicVal x - harmonicVal y|
  have haux : ∀ u v : HarmonicCompact, harmonicVal v ≤ harmonicVal u →
      |signComb c N u - signComb c N v| ≤ harmonicVal u - harmonicVal v := by
    intro u v hvu
    have hdiff : signComb c N u - signComb c N v =
        ∑ i ∈ Finset.range N,
          (if 0 ≤ c i then (1 : ℝ) else -1) * (dualFunc i u - dualFunc i v) := by
      dsimp [signComb]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hdiff]
    calc
      |∑ i ∈ Finset.range N, (if 0 ≤ c i then (1 : ℝ) else -1) * (dualFunc i u - dualFunc i v)|
          ≤ ∑ i ∈ Finset.range N,
              |(if 0 ≤ c i then (1 : ℝ) else -1) * (dualFunc i u - dualFunc i v)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range N, (dualFunc i u - dualFunc i v) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [abs_mul]
            have hsgn : |(if 0 ≤ c i then (1 : ℝ) else -1 : ℝ)| = 1 := by split_ifs <;> norm_num
            rw [hsgn, one_mul, abs_of_nonneg (sub_nonneg.mpr (dualFunc_mono_harmonicVal i hvu))]
      _ = (∑ i ∈ Finset.range N, dualFunc i u) - (∑ i ∈ Finset.range N, dualFunc i v) :=
            Finset.sum_sub_distrib _ _
      _ = max 0 (harmonicVal u - (1 : ℝ) / ((N : ℝ) + 1)) -
            max 0 (harmonicVal v - (1 : ℝ) / ((N : ℝ) + 1)) := by
            rw [sum_dualFunc_eq, sum_dualFunc_eq]
      _ ≤ |max 0 (harmonicVal u - (1 : ℝ) / ((N : ℝ) + 1)) -
            max 0 (harmonicVal v - (1 : ℝ) / ((N : ℝ) + 1))| := le_abs_self _
      _ ≤ |(harmonicVal u - (1 : ℝ) / ((N : ℝ) + 1)) -
            (harmonicVal v - (1 : ℝ) / ((N : ℝ) + 1))| := abs_max_zero_sub_le _ _
      _ = |harmonicVal u - harmonicVal v| := by ring_nf
      _ = harmonicVal u - harmonicVal v := abs_of_nonneg (sub_nonneg.mpr hvu)
  rcases le_total (harmonicVal y) (harmonicVal x) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux x y h
  · rw [abs_sub_comm (signComb c N x), abs_sub_comm (harmonicVal x),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux y x h

private lemma pairing_basisLinComb (f : HarmonicCompact → ℝ) (c : ℕ → ℝ) (N : ℕ) :
    pairing f (basisLinComb c N) = ∑ i ∈ Finset.range N, c i * pairing f (basisMol i) := by
  induction N with
  | zero => simp [basisLinComb, pairing_zero]
  | succ N ih =>
    simp only [basisLinComb, pairing_add, pairing_smul, Finset.sum_range_succ, ih]

private lemma pairing_dualFunc_basisLinComb (c : ℕ → ℝ) (N j : ℕ) :
    pairing (dualFunc j) (basisLinComb c N) = if j < N then c j else 0 := by
  rw [pairing_basisLinComb]
  have hsum : (∑ i ∈ Finset.range N, c i * pairing (dualFunc j) (basisMol i)) =
      ∑ i ∈ Finset.range N, if i = j then c i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing_dualFunc_basisMol]
    split_ifs <;> ring
  rw [hsum]
  by_cases hj : j < N
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro h; exact (h (Finset.mem_range.mpr hj)).elim
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbj : b ≠ j := fun h => hj (h ▸ Finset.mem_range.mp hb)
    simp [hbj]

private lemma pairing_signComb (c : ℕ → ℝ) (N : ℕ) (m : Molecule HarmonicCompact) :
    pairing (signComb c N) m =
      ∑ i ∈ Finset.range N, (if 0 ≤ c i then (1 : ℝ) else -1) * pairing (dualFunc i) m := by
  dsimp [pairing, signComb]
  simp only [Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma aeNorm_basisLinComb (c : ℕ → ℝ) (N : ℕ) :
    aeNorm (basisLinComb c N) = ∑ i ∈ Finset.range N, |c i| := by
  refine le_antisymm ?_ ?_
  · induction N with
    | zero => simp [basisLinComb, aeNorm_zero]
    | succ N ih =>
      simp only [basisLinComb, Finset.sum_range_succ]
      calc
        aeNorm (addMol (basisLinComb c N) (smulMol (c N) (basisMol N)))
            ≤ aeNorm (basisLinComb c N) + aeNorm (smulMol (c N) (basisMol N)) :=
              aeNorm_add (none : HarmonicCompact) _ _
        _ ≤ (∑ i ∈ Finset.range N, |c i|) + |c N| := by
              rw [aeNorm_smul (none : HarmonicCompact), aeNorm_basisMol, mul_one]
              exact add_le_add ih (le_refl _)
  · have h := pairing_abs_le_aeNorm (signComb_isLip0 c N) (basisLinComb c N)
    rw [one_mul, pairing_signComb] at h
    have heq : (∑ i ∈ Finset.range N,
        (if 0 ≤ c i then (1 : ℝ) else -1) * pairing (dualFunc i) (basisLinComb c N)) =
        ∑ i ∈ Finset.range N, |c i| := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [pairing_dualFunc_basisLinComb, if_pos (Finset.mem_range.mp hi)]
      split_ifs with hci
      · rw [one_mul, abs_of_nonneg hci]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hci)]
    rw [heq, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (c i))] at h
    exact h

private lemma basisLinComb_congr {c₁ c₂ : ℕ → ℝ} {N : ℕ} (h : ∀ i < N, c₁ i = c₂ i) :
    basisLinComb c₁ N = basisLinComb c₂ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    dsimp [basisLinComb]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h N (Nat.lt_succ_self N)]

private lemma schauderProj_idem (N : ℕ) (m : Molecule HarmonicCompact) :
    schauderProj N (schauderProj N m) = schauderProj N m := by
  dsimp [schauderProj]
  refine basisLinComb_congr fun i hi => ?_
  rw [pairing_dualFunc_basisLinComb, if_pos hi]

private lemma aeNorm_schauderProj_le (N : ℕ) (m : Molecule HarmonicCompact) :
    aeNorm (schauderProj N m) ≤ aeNorm m := by
  dsimp [schauderProj]
  rw [aeNorm_basisLinComb]
  let c : ℕ → ℝ := fun i => pairing (dualFunc i) m
  have h := pairing_abs_le_aeNorm (signComb_isLip0 c N) m
  rw [one_mul, pairing_signComb] at h
  have heq : (∑ i ∈ Finset.range N, (if 0 ≤ c i then (1 : ℝ) else -1) * c i) =
      ∑ i ∈ Finset.range N, |c i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hci
    · rw [one_mul, abs_of_nonneg hci]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hci)]
  dsimp only [c] at heq h
  rw [heq, abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h
  exact h

private lemma basisLinComb_apply_none (c : ℕ → ℝ) (N : ℕ) :
    (basisLinComb c N).1 none = 0 := by
  induction N with
  | zero => simp [basisLinComb, zeroMol]
  | succ N ih =>
    change (basisLinComb c N).1 none + (smulMol (c N) (basisMol N)).1 none = 0
    rw [ih, zero_add]
    simp [smulMol, basisMol, elemMol]

private lemma basisLinComb_apply_some (c : ℕ → ℝ) (N k : ℕ) :
    (basisLinComb c N).1 (some k) =
      (if k < N then c k * (((k : ℝ) + 1) * ((k : ℝ) + 2)) else 0) -
      (if 0 < k ∧ k ≤ N then c (k - 1) * (((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 2) else 0) := by
  induction N with
  | zero =>
    by_cases hk : k = 0 <;> simp [hk, basisLinComb, zeroMol]
  | succ N ih =>
    change (basisLinComb c N).1 (some k) + (smulMol (c N) (basisMol N)).1 (some k) = _
    rw [ih]
    have hterm : (smulMol (c N) (basisMol N)).1 (some k) =
        c N * (((N : ℝ) + 1) * ((N : ℝ) + 2)) *
          ((if N = k then (1 : ℝ) else 0) - (if N + 1 = k then (1 : ℝ) else 0)) := by
      simp [smulMol, basisMol, elemMol, Finsupp.single_apply, mul_assoc]
    rw [hterm]
    by_cases hkN : k = N
    · subst hkN
      have h1 : ¬ (k < k) := lt_irrefl k
      have h2 : k < k + 1 := Nat.lt_succ_self k
      have h3 : ¬ (k + 1 = k) := by omega
      by_cases hk0 : 0 < k
      · rw [if_neg h1, if_pos ⟨hk0, le_refl k⟩, if_pos rfl, if_neg h3,
          if_pos h2, if_pos ⟨hk0, Nat.le_succ k⟩]
        ring
      · rw [if_neg h1, if_neg (by omega), if_pos rfl, if_neg h3,
          if_pos h2, if_neg (by omega)]
        ring
    · by_cases hkN1 : k = N + 1
      · subst hkN1
        have h1 : ¬ (N + 1 < N) := by omega
        have h2 : ¬ (N + 1 < N + 1) := lt_irrefl _
        have h3 : ¬ (0 < N + 1 ∧ N + 1 ≤ N) := by omega
        have h4 : 0 < N + 1 ∧ N + 1 ≤ N + 1 := ⟨Nat.succ_pos N, le_refl _⟩
        rw [if_neg h1, if_neg h3, if_neg (by omega), if_pos rfl, if_neg h2, if_pos h4]
        simp only [Nat.add_sub_cancel]
        ring
      · have hlt_iff : k < N + 1 ↔ k < N := by omega
        have hle_iff : (0 < k ∧ k ≤ N + 1) ↔ (0 < k ∧ k ≤ N) := by omega
        rw [if_neg (Ne.symm hkN), if_neg (Ne.symm hkN1)]
        simp only [hlt_iff, hle_iff]
        ring

private lemma pairing_dualFunc_eq_partial_sum (j : ℕ) (m : Molecule HarmonicCompact) :
    pairing (dualFunc j) m * (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
      ∑ k ∈ Finset.range (j + 1), m.1 (some k) := by
  classical
  dsimp [pairing]
  rw [Finsupp.sum, Finset.sum_mul]
  have hterm : ∀ x ∈ m.1.support,
      m.1 x * dualFunc j x * (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        match x with
        | none => 0
        | some k => if k ≤ j then m.1 (some k) else 0 := by
    intro x _
    cases x with
    | none => simp [dualFunc]
    | some k =>
      dsimp [dualFunc]
      split_ifs
      · have hne : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≠ 0 := ne_of_gt (step_pos j)
        field_simp
      · ring
  rw [Finset.sum_congr rfl hterm]
  have hsub : (∑ x ∈ m.1.support,
      match x with
      | none => (0 : ℝ)
      | some k => if k ≤ j then m.1 (some k) else 0) =
      ∑ k ∈ Finset.range (j + 1), m.1 (some k) := by
    have h1 : (∑ k ∈ Finset.range (j + 1), m.1 (some k)) =
        ∑ x ∈ (Finset.range (j + 1)).image some, m.1 x := by
      rw [Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
    rw [h1]
    let g : HarmonicCompact → ℝ := fun x =>
      match x with
      | none => 0
      | some k => if k ≤ j then m.1 (some k) else 0
    let U : Finset HarmonicCompact := m.1.support ∪ (Finset.range (j + 1)).image some
    have hL : (∑ x ∈ m.1.support, g x) = ∑ x ∈ U, g x := by
      refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
      cases x with
      | none => rfl
      | some k =>
        dsimp [g]
        split_ifs
        · exact Finsupp.notMem_support_iff.mp hx
        · rfl
    have hR : (∑ x ∈ (Finset.range (j + 1)).image some, m.1 x) = ∑ x ∈ U, g x := by
      have hagree : (∑ x ∈ (Finset.range (j + 1)).image some, m.1 x) =
          ∑ x ∈ (Finset.range (j + 1)).image some, g x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        simp [g, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
      rw [hagree]
      refine Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_
      cases x with
      | none => rfl
      | some k =>
        have hnot : ¬ (k ≤ j) := fun hkj =>
          hx (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkj), rfl⟩)
        simp [g, hnot]
    exact hL.trans hR.symm
  exact hsub

private lemma subMol_schauderProj_eq (m : Molecule HarmonicCompact)
    {N : ℕ} (hN_pos : 0 < N) (hN : ∀ k ≥ N, m.1 (some k) = 0) :
    subMol m (schauderProj N m) = smulMol (m.1 none) (elemMol none (some N)) := by
  classical
  apply Subtype.ext
  ext x
  have hsum_range : (∑ k ∈ Finset.range N, m.1 (some k)) = -m.1 none := by
    have htotal : m.1.sum (fun _ c => c) = 0 := m.2
    rw [Finsupp.sum] at htotal
    let T : Finset HarmonicCompact := insert none ((Finset.range N).image some)
    have hsub : m.1.support ⊆ T := by
      intro y hy
      cases y with
      | none => exact Finset.mem_insert_self none _
      | some k =>
        have hk : k < N := by
          by_contra hge
          exact Finsupp.mem_support_iff.mp hy (hN k (by omega))
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    have hT : (∑ y ∈ T, m.1 y) = 0 :=
      (Finset.sum_subset hsub (fun y _ hy => Finsupp.notMem_support_iff.mp hy)).symm.trans htotal
    have hnone_not : (none : HarmonicCompact) ∉ (Finset.range N).image some := by
      simp
    rw [Finset.sum_insert hnone_not, Finset.sum_image (fun a _ b _ h => Option.some.inj h)] at hT
    linarith
  change m.1 x + (-1 : ℝ) * (schauderProj N m).1 x =
    m.1 none * ((Finsupp.single (none : HarmonicCompact) (1 : ℝ) - Finsupp.single (some N) (1 : ℝ)) x)
  cases x with
  | none =>
    rw [schauderProj, basisLinComb_apply_none]
    simp
  | some k =>
    rw [schauderProj, basisLinComb_apply_some]
    simp only [Finsupp.sub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      Option.some.injEq, zero_sub]
    by_cases hkN : k < N
    · have hkne : N ≠ k := by omega
      rw [if_pos hkN, if_neg hkne, neg_zero, mul_zero]
      rw [pairing_dualFunc_eq_partial_sum k m]
      by_cases hk0 : k = 0
      · subst hk0
        simp
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        rw [if_pos ⟨hpos, le_of_lt hkN⟩]
        have hmul : pairing (dualFunc (k - 1)) m * (((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 2) =
            pairing (dualFunc (k - 1)) m * ((((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 2)) := by
          ring
        rw [hmul, pairing_dualFunc_eq_partial_sum (k - 1) m]
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hpos
        rw [hk1, Finset.sum_range_succ]
        ring
    · by_cases heq : k = N
      · subst heq
        rw [if_neg (lt_irrefl k), if_pos ⟨hN_pos, le_refl k⟩, if_pos rfl]
        have hmul : pairing (dualFunc (k - 1)) m * (((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 2) =
            pairing (dualFunc (k - 1)) m * ((((k - 1 : ℕ) : ℝ) + 1) * (((k - 1 : ℕ) : ℝ) + 2)) := by
          ring
        rw [hmul, pairing_dualFunc_eq_partial_sum (k - 1) m, Nat.sub_add_cancel hN_pos,
          hsum_range, hN k (le_refl k)]
        ring
      · have hgt : N < k := by omega
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hN k (le_of_lt hgt)]
        ring

private lemma schauderProj_tendsto (m : Molecule HarmonicCompact) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, aeNorm (subMol m (schauderProj N m)) < ε := by
  let M : ℕ := m.1.support.sup (fun x => match x with | none => 0 | some k => k + 1)
  have hM : ∀ k ≥ M, m.1 (some k) = 0 := by
    intro k hk
    by_contra hne
    have hmem : some k ∈ m.1.support := Finsupp.mem_support_iff.mpr hne
    have hle : k + 1 ≤ M := Finset.le_sup (f := fun x => match x with | none => 0 | some k => k + 1) hmem
    omega
  rcases exists_nat_gt (|m.1 none| / ε) with ⟨N₁, hN₁⟩
  refine ⟨max M (max N₁ 1), fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  rw [subMol_schauderProj_eq m hNpos (fun k hk => hM k (le_trans hNM hk)),
    aeNorm_smul (none : HarmonicCompact), aeNorm_elemMol]
  have hdist : dist (none : HarmonicCompact) (some N) = (1 : ℝ) / ((N : ℝ) + 1) := by
    change |harmonicVal none - harmonicVal (some N)| = _
    dsimp [harmonicVal]
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
  rw [hdist]
  have hN1_lt : |m.1 none| / ε < (N : ℝ) + 1 := by
    have hle : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [mul_one_div, div_lt_iff₀ hposN]
  have hmul := (div_lt_iff₀ hε).mp hN1_lt
  linarith

private lemma schauder_coeff_unique (m : Molecule HarmonicCompact) (c : ℕ → ℝ)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, aeNorm (subMol m (basisLinComb c N)) < ε)
    (j : ℕ) : c j = pairing (dualFunc j) m := by
  by_contra hne
  let ε : ℝ := |pairing (dualFunc j) m - c j|
  have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  rcases hconv ε hε with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ (j + 1)
  have hjN : j < N := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  have hbound := pairing_abs_le_aeNorm (dualFunc_isLip0 j) (subMol m (basisLinComb c N))
  rw [one_mul, pairing_sub, pairing_dualFunc_basisLinComb, if_pos hjN] at hbound
  have hlt := hN₀ N (le_max_left _ _)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_405263.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ e m m₁ m₂ a p q
    exact ⟨aeNorm_nonneg m, aeNorm_eq_zero_iff m, aeNorm_smul e a m, aeNorm_add e m₁ m₂,
      aeNorm_elemMol p q, fun L f => isLip0_iff_duality e L f⟩
  · exact cycle_obstruction
  · exact harmonicVal_compact
  · intro i j
    exact ⟨aeNorm_basisMol i, dualFunc_isLip0 j, pairing_dualFunc_basisMol i j⟩
  · exact aeNorm_basisLinComb
  · intro m
    exact ⟨fun N => ⟨schauderProj_idem N m, aeNorm_schauderProj_le N m⟩,
      schauderProj_tendsto m, schauder_coeff_unique m⟩
