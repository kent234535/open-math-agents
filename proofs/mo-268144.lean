import OMAStatements.S_mo_268144
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace OMA.P_mo_268144

open OMA.S_mo_268144

/-! ### Section 1: Basic Helper Lemmas -/

private lemma cornerInterior_subset_cornerModel (m k : ℕ) :
    cornerInterior m k ⊆ cornerModel m k := by
  intro x hx i hi
  exact le_of_lt (hx i hi)

private lemma isOpen_cornerInterior (m k : ℕ) : IsOpen (cornerInterior m k) := by
  have heq : cornerInterior m k = ⋂ i ∈ bdyIndices m k, {x : Fin m → ℝ | 0 < x i} := by
    ext x
    simp only [cornerInterior, bdyIndices, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [heq]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)

private lemma dist_pi_lt_of_forall {m : ℕ} {x : Fin m → ℝ} {r : ℝ}
    (hr : 0 < r) (h : ∀ i : Fin m, |x i| < r) : dist x 0 < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  simpa [Real.dist_eq] using h i

private lemma hasDerivAt_line {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ => x + t • (Pi.single i (1 : ℝ) : Fin m → ℝ))
      (Pi.single i (1 : ℝ)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • (Pi.single i (1 : ℝ) : Fin m → ℝ))
      ((1 : ℝ) • (Pi.single i (1 : ℝ) : Fin m → ℝ)) 0 :=
    HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (Pi.single i (1 : ℝ) : Fin m → ℝ)
  simpa using HasDerivAt.const_add x h1

private lemma partialDeriv_eq_fderiv {m : ℕ} {g : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (i : Fin m) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i g x = fderiv ℝ g x (Pi.single i (1 : ℝ)) := by
  unfold partialDeriv
  have hcomp : HasDerivAt (fun t : ℝ => g (x + t • Pi.single i (1 : ℝ)))
      (fderiv ℝ g x (Pi.single i (1 : ℝ))) 0 := by
    have hgx : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
      simpa using hg.hasFDerivAt
    exact hgx.comp_hasDerivAt 0 (hasDerivAt_line x i)
  exact hcomp.deriv

private lemma contDiffOn_finset_prod {ι : Type*} [DecidableEq ι] {m : ℕ}
    {V : Set (Fin m → ℝ)} (s : Finset ι) (g : ι → (Fin m → ℝ) → ℝ)
    (hg : ∀ j ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (g j) V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ s, g j x) V := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (1 : ℝ)) V)
  | insert a s ha ih =>
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (g a) V := hg a (Finset.mem_insert_self a s)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ j ∈ s, g j x) V :=
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simpa [Finset.prod_insert ha] using h1.mul h2

/-! ### Section 2: Strict Hierarchy and Separating Examples -/

private theorem stronglySmooth_imp_joyceSmooth (m k n l : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (hf : IsStronglySmooth m k n l f) :
    IsJoyceSmooth m k n l f := by
  refine ⟨hf.1, fun u hu j hj => ?_⟩
  rcases hf.2 u hu j hj with ⟨V, hV, huV, hbranch⟩
  refine ⟨V, hV, huV, ?_⟩
  rcases hbranch with hzero | ⟨a, F, _, hF, hFpos, hfac⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨a, F, hF, hFpos, hfac⟩

private theorem joyceSmooth_imp_weaklySmooth (m k n l : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (hf : IsJoyceSmooth m k n l f) :
    IsWeaklySmooth m k n l f :=
  hf.1

private theorem sqMap_weaklySmooth_and_not_joyceSmooth :
    IsWeaklySmooth 1 0 1 1 sqMap ∧ ¬ IsJoyceSmooth 1 0 1 1 sqMap := by
  constructor
  · refine ⟨?_, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    · intro x _ j _
      exact sq_nonneg (x 0)
    · exact (contDiff_pi.mpr fun _ => (contDiff_apply ℝ ℝ (0 : Fin 1)).pow 2).contDiffOn
  · intro hJ
    have h0 : (0 : Fin 1 → ℝ) ∈ cornerModel 1 0 := fun i hi => absurd hi (Nat.not_lt_zero _)
    rcases hJ.2 0 h0 0 Nat.zero_lt_one with ⟨V, hV, h0V, hbranch⟩
    rcases Metric.isOpen_iff.mp hV 0 h0V with ⟨r, hr, hball⟩
    rcases hbranch with hzero | ⟨a, F, _, hFpos, hfac⟩
    · let x : Fin 1 → ℝ := fun _ => r / 2
      have hxV : x ∈ V := hball (dist_pi_lt_of_forall hr fun _ => by
        rw [abs_of_pos (half_pos hr)]; linarith)
      have hxM : x ∈ cornerModel 1 0 := fun i hi => absurd hi (Nat.not_lt_zero _)
      have hsq : (r / 2) ^ 2 = 0 := hzero x ⟨hxV, hxM⟩
      have hpos : 0 < (r / 2) ^ 2 := pow_pos (half_pos hr) 2
      linarith
    · have hbdy : bdyIndices 1 0 = ∅ := by
        ext i
        simp [bdyIndices]
      have hval := hfac 0 ⟨h0V, h0⟩
      rw [hbdy, Finset.prod_empty, mul_one] at hval
      have h0sq : sqMap 0 0 = 0 := by simp [sqMap]
      have hpos := hFpos 0 h0V
      linarith

private theorem addMap_weaklySmooth_and_not_joyceSmooth :
    IsWeaklySmooth 2 2 1 1 addMap ∧ ¬ IsJoyceSmooth 2 2 1 1 addMap := by
  constructor
  · refine ⟨?_, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    · intro x hx j _
      exact add_nonneg (hx 0 (by decide)) (hx 1 (by decide))
    · exact (contDiff_pi.mpr fun _ =>
        (contDiff_apply ℝ ℝ (0 : Fin 2)).add (contDiff_apply ℝ ℝ (1 : Fin 2))).contDiffOn
  · intro hJ
    have h0 : (0 : Fin 2 → ℝ) ∈ cornerModel 2 2 := fun _ _ => le_refl 0
    rcases hJ.2 0 h0 0 Nat.zero_lt_one with ⟨V, hV, h0V, hbranch⟩
    rcases Metric.isOpen_iff.mp hV 0 h0V with ⟨r, hr, hball⟩
    rcases hbranch with hzero | ⟨a, F, _, hFpos, hfac⟩
    · let x : Fin 2 → ℝ := fun _ => r / 2
      have hxV : x ∈ V := hball (dist_pi_lt_of_forall hr fun _ => by
        rw [abs_of_pos (half_pos hr)]; linarith)
      have hxM : x ∈ cornerModel 2 2 := fun _ _ => le_of_lt (half_pos hr)
      have hadd : r / 2 + r / 2 = 0 := hzero x ⟨hxV, hxM⟩
      linarith
    · have hbdy : bdyIndices 2 2 = Finset.univ := by
        ext i
        simp [bdyIndices]
        omega
      have hprod : ∀ x : Fin 2 → ℝ,
          ∏ i ∈ bdyIndices 2 2, (x i) ^ a i = (x 0) ^ a 0 * (x 1) ^ a 1 := by
        intro x
        rw [hbdy, Fin.prod_univ_two]
      have ha1 : a 1 = 0 := by
        by_contra hne
        let p : Fin 2 → ℝ := ![r / 2, 0]
        have hpV : p ∈ V := hball (dist_pi_lt_of_forall hr fun i => by
          fin_cases i
          · change |r / 2| < r
            rw [abs_of_pos (half_pos hr)]; linarith
          · change |(0 : ℝ)| < r
            simpa using hr)
        have hpM : p ∈ cornerModel 2 2 := fun i _ => by
          fin_cases i
          · exact le_of_lt (half_pos hr)
          · exact le_refl 0
        have hp := hfac p ⟨hpV, hpM⟩
        rw [hprod] at hp
        simp only [addMap, p, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
          zero_pow hne, mul_zero] at hp
        linarith
      have ha0 : a 0 = 0 := by
        by_contra hne
        let q : Fin 2 → ℝ := ![0, r / 2]
        have hqV : q ∈ V := hball (dist_pi_lt_of_forall hr fun i => by
          fin_cases i
          · change |(0 : ℝ)| < r
            simpa using hr
          · change |r / 2| < r
            rw [abs_of_pos (half_pos hr)]; linarith)
        have hqM : q ∈ cornerModel 2 2 := fun i _ => by
          fin_cases i
          · exact le_refl 0
          · exact le_of_lt (half_pos hr)
        have hq := hfac q ⟨hqV, hqM⟩
        rw [hprod] at hq
        simp only [addMap, q, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
          zero_pow hne, zero_mul, mul_zero] at hq
        linarith
      have hval := hfac 0 ⟨h0V, h0⟩
      rw [hprod, ha0, ha1] at hval
      simp only [addMap, Pi.zero_apply, add_zero, pow_zero, mul_one] at hval
      have hpos := hFpos 0 h0V
      linarith

private theorem sqMap_interiorJoyceSmooth_and_not_stronglySmooth :
    IsInteriorJoyceSmooth 1 1 1 1 sqMap ∧ ¬ IsStronglySmooth 1 1 1 1 sqMap := by
  have hbdy : bdyIndices 1 1 = {0} := by
    ext i
    fin_cases i
    simp [bdyIndices]
  constructor
  · refine ⟨⟨fun x _ _ _ => sq_nonneg (x 0), Set.univ, isOpen_univ, Set.subset_univ _,
        (contDiff_pi.mpr fun _ => (contDiff_apply ℝ ℝ (0 : Fin 1)).pow 2).contDiffOn⟩,
      fun u _ j _ => ⟨Set.univ, isOpen_univ, Set.mem_univ u, fun _ => 2, fun _ => 1,
        contDiffOn_const, fun _ _ => zero_lt_one, fun x _ => by
          rw [hbdy, Finset.prod_singleton, one_mul]; rfl⟩⟩
  · intro hS
    have h0 : (0 : Fin 1 → ℝ) ∈ cornerModel 1 1 := fun _ _ => le_refl 0
    rcases hS.2 0 h0 0 Nat.zero_lt_one with ⟨V, hV, h0V, hbranch⟩
    rcases Metric.isOpen_iff.mp hV 0 h0V with ⟨r, hr, hball⟩
    rcases hbranch with hzero | ⟨a, F, hsum, hF, hFpos, hfac⟩
    · let x : Fin 1 → ℝ := fun _ => r / 2
      have hxV : x ∈ V := hball (dist_pi_lt_of_forall hr fun _ => by
        rw [abs_of_pos (half_pos hr)]; linarith)
      have hxM : x ∈ cornerModel 1 1 := fun _ _ => le_of_lt (half_pos hr)
      have hsq : (r / 2) ^ 2 = 0 := hzero x ⟨hxV, hxM⟩
      have hpos : 0 < (r / 2) ^ 2 := pow_pos (half_pos hr) 2
      linarith
    · rw [hbdy, Finset.sum_singleton] at hsum
      have hF0pos : 0 < F 0 := hFpos 0 h0V
      have hcont0 : ContinuousAt F 0 := hF.continuousOn.continuousAt (hV.mem_nhds h0V)
      rcases Metric.continuousAt_iff.mp hcont0 (F 0 / 2) (half_pos hF0pos) with ⟨δ, hδ, hδball⟩
      have hcases : a 0 = 0 ∨ a 0 = 1 := by omega
      rcases hcases with ha0 | ha1
      · have hval := hfac 0 ⟨h0V, h0⟩
        rw [hbdy, Finset.prod_singleton, ha0] at hval
        simp only [sqMap, Pi.zero_apply, pow_zero, mul_one] at hval
        linarith
      · let t : ℝ := min (min (r / 2) (δ / 2)) (F 0 / 4)
        have htpos : 0 < t := lt_min (lt_min (half_pos hr) (half_pos hδ)) (by linarith)
        have htr : t < r := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
        have htδ : t < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
        have htF : t ≤ F 0 / 4 := min_le_right _ _
        let x : Fin 1 → ℝ := fun _ => t
        have hxV : x ∈ V := hball (dist_pi_lt_of_forall hr fun _ => by
          rw [abs_of_pos htpos]; exact htr)
        have hxM : x ∈ cornerModel 1 1 := fun _ _ => le_of_lt htpos
        have hval := hfac x ⟨hxV, hxM⟩
        rw [hbdy, Finset.prod_singleton, ha1, pow_one] at hval
        have hFx : F x = t := by
          have hsq : t * t = F x * t := by simpa [sqMap, x, sq] using hval
          exact (mul_right_cancel₀ htpos.ne' hsq).symm
        have hdist : dist x 0 < δ := dist_pi_lt_of_forall hδ fun _ => by
          rw [abs_of_pos htpos]; exact htδ
        have hclose : |F x - F 0| < F 0 / 2 := by
          simpa [Real.dist_eq] using hδball hdist
        rw [hFx] at hclose
        have hlow : F 0 / 2 < t := by linarith [(abs_lt.mp hclose).1]
        linarith

/-! ### Section 3: Preserved Categorical Features -/

private theorem id_stronglySmooth (m k : ℕ) : IsStronglySmooth m k m k id := by
  refine ⟨⟨fun _ hx => hx, Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_id⟩,
    fun u _ j hj => ⟨Set.univ, isOpen_univ, Set.mem_univ u, Or.inr ?_⟩⟩
  have hjmem : j ∈ bdyIndices m k := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  refine ⟨Pi.single j 1, fun _ => 1, ?_, contDiffOn_const, fun _ _ => zero_lt_one, ?_⟩
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact Pi.single_eq_of_ne hij 1
    · intro hnot
      exact absurd hjmem hnot
  · intro x _
    rw [one_mul, Finset.prod_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij 1, pow_zero]
    · intro hnot
      exact absurd hjmem hnot

private theorem weaklySmooth_comp (m k n l p r : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin p → ℝ))
    (hf : IsWeaklySmooth m k n l f) (hg : IsWeaklySmooth n l p r g) :
    IsWeaklySmooth m k p r (g ∘ f) := by
  rcases hf with ⟨hfmap, Uf, hUf, hMf, hfdiff⟩
  rcases hg with ⟨hgmap, Ug, hUg, hMg, hgdiff⟩
  refine ⟨hgmap.comp hfmap, Uf ∩ f ⁻¹' Ug,
    hfdiff.continuousOn.isOpen_inter_preimage hUf hUg, ?_, ?_⟩
  · intro x hx
    exact ⟨hMf hx, hMg (hfmap hx)⟩
  · exact hgdiff.comp (hfdiff.mono Set.inter_subset_left) Set.inter_subset_right

private lemma finset_prod_pow_eq_filter {ι : Type*} (s : Finset ι)
    (v : ι → ℝ) (b : ι → ℕ) :
    ∏ j ∈ s, (v j) ^ b j = ∏ j ∈ s.filter (fun j => b j ≠ 0), (v j) ^ b j := by
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro j hj hnot
  have hbj : b j = 0 := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
  rw [hbj, pow_zero]

private theorem joyceSmooth_comp (m k n l p r : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin p → ℝ))
    (hf : IsJoyceSmooth m k n l f) (hg : IsJoyceSmooth n l p r g) :
    IsJoyceSmooth m k p r (g ∘ f) := by
  refine ⟨weaklySmooth_comp m k n l p r f g hf.1 hg.1, fun u hu s hs => ?_⟩
  rcases hf.1 with ⟨hfmap, Uf, hUf, hMf, hfdiff⟩
  rcases hg.2 (f u) (hfmap hu) s hs with ⟨W, hW, hfuW, hgbranch⟩
  have hUW : IsOpen (Uf ∩ f ⁻¹' W) := hfdiff.continuousOn.isOpen_inter_preimage hUf hW
  have huUW : u ∈ Uf ∩ f ⁻¹' W := ⟨hMf hu, hfuW⟩
  rcases hgbranch with hgzero | ⟨b, G, hG, hGpos, hgfac⟩
  · refine ⟨Uf ∩ f ⁻¹' W, hUW, huUW, Or.inl fun x hx => hgzero (f x) ⟨hx.1.2, hfmap hx.2⟩⟩
  · let S : Finset (Fin n) := (bdyIndices n l).filter (fun j => b j ≠ 0)
    by_cases hhit : ∃ j ∈ S, ∃ Vj : Set (Fin m → ℝ),
        IsOpen Vj ∧ u ∈ Vj ∧ ∀ x ∈ Vj ∩ cornerModel m k, f x j = 0
    · rcases hhit with ⟨j, hjS, Vj, hVj, huVj, hfzero⟩
      refine ⟨(Uf ∩ f ⁻¹' W) ∩ Vj, hUW.inter hVj, ⟨huUW, huVj⟩, Or.inl fun x hx => ?_⟩
      have hgx := hgfac (f x) ⟨hx.1.1.2, hfmap hx.2⟩
      have hjmem : j ∈ bdyIndices n l := (Finset.mem_filter.mp hjS).1
      have hbj : b j ≠ 0 := (Finset.mem_filter.mp hjS).2
      have hfxj : f x j = 0 := hfzero x ⟨hx.1.2, hx.2⟩
      have hprod0 : ∏ j' ∈ bdyIndices n l, (f x j') ^ b j' = 0 :=
        Finset.prod_eq_zero hjmem (by rw [hfxj, zero_pow hbj])
      change g (f x) s = 0
      rw [hgx, hprod0, mul_zero]
    · have hpos_branch : ∀ j : {j // j ∈ S}, ∃ (Vj : Set (Fin m → ℝ)) (aj : Fin m → ℕ)
          (Fj : (Fin m → ℝ) → ℝ), IsOpen Vj ∧ u ∈ Vj ∧
          ContDiffOn ℝ (⊤ : ℕ∞) Fj Vj ∧ (∀ x ∈ Vj, 0 < Fj x) ∧
          (∀ x ∈ Vj ∩ cornerModel m k, f x j.1 = Fj x * ∏ i ∈ bdyIndices m k, (x i) ^ aj i) := by
        intro j
        have hjl : j.1.val < l := (Finset.mem_filter.mp (Finset.mem_filter.mp j.2).1).2
        rcases hf.2 u hu j.1 hjl with ⟨Vj, hVj, huVj, hfj | ⟨aj, Fj, hFj, hFjpos, hfjfac⟩⟩
        · exfalso
          exact hhit ⟨j.1, j.2, Vj, hVj, huVj, hfj⟩
        · exact ⟨Vj, aj, Fj, hVj, huVj, hFj, hFjpos, hfjfac⟩
      choose Vj aj Fj hVj huVj hFj hFjpos hfjfac using hpos_branch
      let V : Set (Fin m → ℝ) := (Uf ∩ f ⁻¹' W) ∩ ⋂ j : {j // j ∈ S}, Vj j
      have hVopen : IsOpen V :=
        hUW.inter (isOpen_iInter_of_finite fun j => hVj j)
      have huV : u ∈ V := ⟨huUW, Set.mem_iInter.mpr fun j => huVj j⟩
      let a : Fin m → ℕ := fun i => ∑ j ∈ S.attach, b j.1 * aj j i
      let F : (Fin m → ℝ) → ℝ := fun x => G (f x) * ∏ j ∈ S.attach, (Fj j x) ^ b j.1
      have hVsubW : Set.MapsTo f V W := fun x hx => hx.1.2
      have hVsubUf : V ⊆ Uf := Set.Subset.trans Set.inter_subset_left Set.inter_subset_left
      have hVsubVj : ∀ j : {j // j ∈ S}, V ⊆ Vj j := fun j x hx =>
        Set.mem_iInter.mp hx.2 j
      refine ⟨V, hVopen, huV, Or.inr ⟨a, F, ?_, ?_, ?_⟩⟩
      · refine (hG.comp (hfdiff.mono hVsubUf) hVsubW).mul ?_
        exact contDiffOn_finset_prod S.attach (fun j x => (Fj j x) ^ b j.1)
          fun j _ => ((hFj j).mono (hVsubVj j)).pow (b j.1)
      · intro x hx
        refine mul_pos (hGpos (f x) (hVsubW hx)) ?_
        exact Finset.prod_pos fun j _ => pow_pos (hFjpos j x (hVsubVj j hx)) (b j.1)
      · intro x hx
        change g (f x) s = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i
        rw [hgfac (f x) ⟨hx.1.1.2, hfmap hx.2⟩, finset_prod_pow_eq_filter]
        have hattach : ∏ j ∈ S, (f x j) ^ b j = ∏ j ∈ S.attach, (f x j.1) ^ b j.1 := by
          exact (Finset.prod_attach S fun j => (f x j) ^ b j).symm
        rw [hattach]
        have hsub : ∏ j ∈ S.attach, (f x j.1) ^ b j.1 =
            ∏ j ∈ S.attach, ((Fj j x) ^ b j.1 *
              ∏ i ∈ bdyIndices m k, (x i) ^ (b j.1 * aj j i)) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [hfjfac j x ⟨hVsubVj j hx.1, hx.2⟩, mul_pow, ← Finset.prod_pow]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [← pow_mul, mul_comm]
        rw [hsub, Finset.prod_mul_distrib, ← mul_assoc]
        congr 1
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro i _
        rw [← Finset.prod_pow_eq_pow_sum]

private theorem stronglySmooth_comp (m k n l p r : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin p → ℝ))
    (hf : IsStronglySmooth m k n l f) (hg : IsStronglySmooth n l p r g) :
    IsStronglySmooth m k p r (g ∘ f) := by
  refine ⟨weaklySmooth_comp m k n l p r f g hf.1 hg.1, fun u hu s hs => ?_⟩
  rcases hf.1 with ⟨hfmap, Uf, hUf, hMf, hfdiff⟩
  rcases hg.2 (f u) (hfmap hu) s hs with ⟨W, hW, hfuW, hgbranch⟩
  have hUW : IsOpen (Uf ∩ f ⁻¹' W) := hfdiff.continuousOn.isOpen_inter_preimage hUf hW
  have huUW : u ∈ Uf ∩ f ⁻¹' W := ⟨hMf hu, hfuW⟩
  rcases hgbranch with hgzero | ⟨b, G, hbsum, hG, hGpos, hgfac⟩
  · refine ⟨Uf ∩ f ⁻¹' W, hUW, huUW, Or.inl fun x hx => hgzero (f x) ⟨hx.1.2, hfmap hx.2⟩⟩
  · let S : Finset (Fin n) := (bdyIndices n l).filter (fun j => b j ≠ 0)
    by_cases hhit : ∃ j ∈ S, ∃ Vj : Set (Fin m → ℝ),
        IsOpen Vj ∧ u ∈ Vj ∧ ∀ x ∈ Vj ∩ cornerModel m k, f x j = 0
    · rcases hhit with ⟨j, hjS, Vj, hVj, huVj, hfzero⟩
      refine ⟨(Uf ∩ f ⁻¹' W) ∩ Vj, hUW.inter hVj, ⟨huUW, huVj⟩, Or.inl fun x hx => ?_⟩
      have hgx := hgfac (f x) ⟨hx.1.1.2, hfmap hx.2⟩
      have hjmem : j ∈ bdyIndices n l := (Finset.mem_filter.mp hjS).1
      have hbj : b j ≠ 0 := (Finset.mem_filter.mp hjS).2
      have hfxj : f x j = 0 := hfzero x ⟨hx.1.2, hx.2⟩
      have hprod0 : ∏ j' ∈ bdyIndices n l, (f x j') ^ b j' = 0 :=
        Finset.prod_eq_zero hjmem (by rw [hfxj, zero_pow hbj])
      change g (f x) s = 0
      rw [hgx, hprod0, mul_zero]
    · have hpos_branch : ∀ j : {j // j ∈ S}, ∃ (Vj : Set (Fin m → ℝ)) (aj : Fin m → ℕ)
          (Fj : (Fin m → ℝ) → ℝ), IsOpen Vj ∧ u ∈ Vj ∧
          (∑ i ∈ bdyIndices m k, aj i) ≤ 1 ∧
          ContDiffOn ℝ (⊤ : ℕ∞) Fj Vj ∧ (∀ x ∈ Vj, 0 < Fj x) ∧
          (∀ x ∈ Vj ∩ cornerModel m k, f x j.1 = Fj x * ∏ i ∈ bdyIndices m k, (x i) ^ aj i) := by
        intro j
        have hjl : j.1.val < l := (Finset.mem_filter.mp (Finset.mem_filter.mp j.2).1).2
        rcases hf.2 u hu j.1 hjl with ⟨Vj, hVj, huVj, hfj | ⟨aj, Fj, hajsum, hFj, hFjpos, hfjfac⟩⟩
        · exfalso
          exact hhit ⟨j.1, j.2, Vj, hVj, huVj, hfj⟩
        · exact ⟨Vj, aj, Fj, hVj, huVj, hajsum, hFj, hFjpos, hfjfac⟩
      choose Vj aj Fj hVj huVj hajsum hFj hFjpos hfjfac using hpos_branch
      let V : Set (Fin m → ℝ) := (Uf ∩ f ⁻¹' W) ∩ ⋂ j : {j // j ∈ S}, Vj j
      have hVopen : IsOpen V :=
        hUW.inter (isOpen_iInter_of_finite fun j => hVj j)
      have huV : u ∈ V := ⟨huUW, Set.mem_iInter.mpr fun j => huVj j⟩
      let a : Fin m → ℕ := fun i => ∑ j ∈ S.attach, b j.1 * aj j i
      let F : (Fin m → ℝ) → ℝ := fun x => G (f x) * ∏ j ∈ S.attach, (Fj j x) ^ b j.1
      have hVsubW : Set.MapsTo f V W := fun x hx => hx.1.2
      have hVsubUf : V ⊆ Uf := Set.Subset.trans Set.inter_subset_left Set.inter_subset_left
      have hVsubVj : ∀ j : {j // j ∈ S}, V ⊆ Vj j := fun j x hx =>
        Set.mem_iInter.mp hx.2 j
      refine ⟨V, hVopen, huV, Or.inr ⟨a, F, ?_, ?_, ?_, ?_⟩⟩
      · calc
          ∑ i ∈ bdyIndices m k, a i
              = ∑ j ∈ S.attach, ∑ i ∈ bdyIndices m k, b j.1 * aj j i := Finset.sum_comm
          _ = ∑ j ∈ S.attach, b j.1 * ∑ i ∈ bdyIndices m k, aj j i := by
                apply Finset.sum_congr rfl
                intro j _
                rw [← Finset.mul_sum]
          _ ≤ ∑ j ∈ S.attach, b j.1 * 1 := by
                apply Finset.sum_le_sum
                intro j _
                exact Nat.mul_le_mul_left (b j.1) (hajsum j)
          _ = ∑ j ∈ S, b j := by
                simp only [mul_one]
                exact Finset.sum_attach S b
          _ ≤ ∑ j ∈ bdyIndices n l, b j :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ 1 := hbsum
      · refine (hG.comp (hfdiff.mono hVsubUf) hVsubW).mul ?_
        exact contDiffOn_finset_prod S.attach (fun j x => (Fj j x) ^ b j.1)
          fun j _ => ((hFj j).mono (hVsubVj j)).pow (b j.1)
      · intro x hx
        refine mul_pos (hGpos (f x) (hVsubW hx)) ?_
        exact Finset.prod_pos fun j _ => pow_pos (hFjpos j x (hVsubVj j hx)) (b j.1)
      · intro x hx
        change g (f x) s = F x * ∏ i ∈ bdyIndices m k, (x i) ^ a i
        rw [hgfac (f x) ⟨hx.1.1.2, hfmap hx.2⟩, finset_prod_pow_eq_filter]
        have hattach : ∏ j ∈ S, (f x j) ^ b j = ∏ j ∈ S.attach, (f x j.1) ^ b j.1 := by
          exact (Finset.prod_attach S fun j => (f x j) ^ b j).symm
        rw [hattach]
        have hsub : ∏ j ∈ S.attach, (f x j.1) ^ b j.1 =
            ∏ j ∈ S.attach, ((Fj j x) ^ b j.1 *
              ∏ i ∈ bdyIndices m k, (x i) ^ (b j.1 * aj j i)) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [hfjfac j x ⟨hVsubVj j hx.1, hx.2⟩, mul_pow, ← Finset.prod_pow]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [← pow_mul, mul_comm]
        rw [hsub, Finset.prod_mul_distrib, ← mul_assoc]
        congr 1
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl
        intro i _
        rw [← Finset.prod_pow_eq_pow_sum]

private theorem terminal_stronglySmooth (m k : ℕ) :
    IsStronglySmooth m k 0 0 (fun _ => Fin.elim0) := by
  refine ⟨⟨fun _ _ j => j.elim0, Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_const⟩,
    fun _ _ j => j.elim0⟩

private theorem bdyIncl_stronglySmooth (m k : ℕ) :
    IsStronglySmooth m k (m + 1) (k + 1) (bdyIncl m) := by
  refine ⟨⟨?_, Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩, fun u _ j hj => ?_⟩
  · intro x hx j hj
    refine Fin.cases ?_ (fun i hi => ?_) j hj
    · intro _
      simp [bdyIncl]
    · exact hx i (Nat.lt_of_succ_lt_succ hi)
  · refine (contDiff_pi.mpr fun j => ?_).contDiffOn
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [bdyIncl] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin m → ℝ => (0 : ℝ)))
    · simpa [bdyIncl] using contDiff_apply ℝ ℝ i
  · refine Fin.cases ?_ (fun j' hj' => ?_) j hj
    · intro _
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ u, Or.inl fun _ _ => by simp [bdyIncl]⟩
    · have hj'k : j'.val < k := Nat.lt_of_succ_lt_succ hj'
      have hj'mem : j' ∈ bdyIndices m k := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'k⟩
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ u,
        Or.inr ⟨Pi.single j' 1, fun _ => 1, ?_, contDiffOn_const, fun _ _ => zero_lt_one, ?_⟩⟩
      · rw [Finset.sum_eq_single j']
        · simp
        · intro i _ hij
          exact Pi.single_eq_of_ne hij 1
        · intro hnot
          exact absurd hj'mem hnot
      · intro x _
        rw [one_mul, Finset.prod_eq_single j']
        · simp [bdyIncl]
        · intro i _ hij
          rw [Pi.single_eq_of_ne hij 1, pow_zero]
        · intro hnot
          exact absurd hj'mem hnot

/-! ### Section 4: Boundary-Stratum Preimages and Interior Preservation -/

private theorem interiorJoyceSmooth_mapsTo_interior (m k n l : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (hf : IsInteriorJoyceSmooth m k n l f) :
    Set.MapsTo f (cornerInterior m k) (cornerInterior n l) := by
  intro x hx j hj
  have hxM : x ∈ cornerModel m k := cornerInterior_subset_cornerModel m k hx
  rcases hf.2 x hxM j hj with ⟨V, _, hxV, a, F, _, hFpos, hfac⟩
  rw [hfac x ⟨hxV, hxM⟩]
  refine mul_pos (hFpos x hxV) (Finset.prod_pos fun i hi => ?_)
  exact pow_pos (hx i (Finset.mem_filter.mp hi).2) (a i)

private theorem sqMap_not_mapsTo_interior :
    ¬ Set.MapsTo sqMap (cornerInterior 1 0) (cornerInterior 1 1) := by
  intro hmap
  have h0 : (0 : Fin 1 → ℝ) ∈ cornerInterior 1 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
  have hpos := hmap h0 0 Nat.zero_lt_one
  simp [sqMap] at hpos

private theorem addMap_zero_iff (x : Fin 2 → ℝ) (hx : x ∈ cornerModel 2 2) :
    addMap x 0 = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : 0 ≤ x 0 := hx 0 (by decide)
    have h1 : 0 ≤ x 1 := hx 1 (by decide)
    have hx0 : x 0 = 0 := by
      have : x 0 + x 1 = 0 := h
      linarith
    have hx1 : x 1 = 0 := by
      have : x 0 + x 1 = 0 := h
      linarith
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · intro h
    subst h
    simp [addMap]

/-! ### Section 5: Pullback of Logarithmic (b-)1-Forms -/

private theorem interiorJoyceSmooth_bLogDeriv_continuous (m k n l : ℕ)
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (hf : IsInteriorJoyceSmooth m k n l f)
    (u : Fin m → ℝ) (hu : u ∈ cornerModel m k) (j : Fin n) (hj : j.val < l) :
    ∃ (V : Set (Fin m → ℝ)) (a : Fin m → ℕ), IsOpen V ∧ u ∈ V ∧
      ∀ i ∈ bdyIndices m k,
        ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ V ∧
          (u i = 0 → φ u = (a i : ℝ)) ∧
          ∀ x ∈ V ∩ cornerInterior m k,
            x i * partialDeriv i (fun y => f y j) x / f x j = φ x := by
  rcases hf.2 u hu j hj with ⟨V, hV, huV, a, F, hF, hFpos, hfac⟩
  refine ⟨V, a, hV, huV, fun i hi => ?_⟩
  let e : Fin m → ℝ := Pi.single i (1 : ℝ)
  let φ : (Fin m → ℝ) → ℝ := fun x => (a i : ℝ) + x i * partialDeriv i F x / F x
  refine ⟨φ, ?_, ?_, ?_⟩
  · have hF1 : ContDiffOn ℝ (1 : ℕ∞) F V := hF.of_le (by simp)
    have hfderiv_cont : ContinuousOn (fderiv ℝ F) V :=
      hF1.continuousOn_fderiv_of_isOpen hV le_rfl
    have hpd_eq : Set.EqOn (partialDeriv i F) (fun x => fderiv ℝ F x e) V := by
      intro x hx
      exact partialDeriv_eq_fderiv i
        ((hF1.differentiableOn (by simp) x hx).differentiableAt (hV.mem_nhds hx))
    have hpd_cont : ContinuousOn (partialDeriv i F) V := by
      have hcont_eval : ContinuousOn (fun x => fderiv ℝ F x e) V :=
        (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn hfderiv_cont
      exact hcont_eval.congr hpd_eq
    exact continuousOn_const.add
      (((continuous_apply i).continuousOn.mul hpd_cont).div hF.continuousOn
        fun x hx => (hFpos x hx).ne')
  · intro hui
    simp [φ, hui]
  · intro x ⟨hxV, hxInt⟩
    have hxM : x ∈ cornerModel m k := cornerInterior_subset_cornerModel m k hxInt
    have hOpenInt : IsOpen (V ∩ cornerInterior m k) := hV.inter (isOpen_cornerInterior m k)
    have hxOpen : x ∈ V ∩ cornerInterior m k := ⟨hxV, hxInt⟩
    let C : ℝ := ∏ r ∈ (bdyIndices m k).erase i, (x r) ^ a r
    have hCpos : 0 < C := Finset.prod_pos fun r hr =>
      pow_pos (hxInt r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2) (a r)
    have hxi_pos : 0 < x i := hxInt i (Finset.mem_filter.mp hi).2
    have hFx_pos : 0 < F x := hFpos x hxV
    have hline_cont : Continuous (fun t : ℝ => x + t • e) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), x + t • e ∈ V ∩ cornerInterior m k := by
      have h0mem : x + (0 : ℝ) • e ∈ V ∩ cornerInterior m k := by
        simpa using hxOpen
      exact hline_cont.continuousAt.preimage_mem_nhds (hOpenInt.mem_nhds h0mem)
    have heq_ev : (fun t : ℝ => f (x + t • e) j) =ᶠ[nhds (0 : ℝ)]
        (fun t : ℝ => F (x + t • e) * ((x i + t) ^ a i * C)) := by
      filter_upwards [hnhds] with t ht
      have hfac_t := hfac (x + t • e)
        ⟨ht.1, cornerInterior_subset_cornerModel m k ht.2⟩
      rw [hfac_t, ← Finset.mul_prod_erase (bdyIndices m k) _ hi]
      have hcoord_i : (x + t • e) i = x i + t := by
        simp [e]
      have hprod_rest :
          ∏ r ∈ (bdyIndices m k).erase i, ((x + t • e) r) ^ a r = C := by
        apply Finset.prod_congr rfl
        intro r hr
        have hri : r ≠ i := (Finset.mem_erase.mp hr).1
        simp [e, Pi.single_eq_of_ne hri]
      rw [hcoord_i, hprod_rest]
    have hFdiff_x : DifferentiableAt ℝ F x :=
      ((hF.of_le (by simp) : ContDiffOn ℝ (1 : ℕ∞) F V).differentiableOn (by simp) x hxV).differentiableAt
        (hV.mem_nhds hxV)
    have hF_deriv : HasDerivAt (fun t : ℝ => F (x + t • e))
        (partialDeriv i F x) 0 := by
      rw [partialDeriv_eq_fderiv i hFdiff_x]
      have hgx : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e) := by
        simpa using hFdiff_x.hasFDerivAt
      exact hgx.comp_hasDerivAt 0 (hasDerivAt_line x i)
    have hpow_deriv : HasDerivAt (fun t : ℝ => (x i + t) ^ a i)
        ((a i : ℝ) * (x i) ^ (a i - 1)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => x i + t) 1 0 :=
        HasDerivAt.const_add (x i) (hasDerivAt_id (0 : ℝ))
      have hp := HasDerivAt.pow hlin (a i)
      convert hp using 1 <;> try rfl
      simp
    have hmul_deriv : HasDerivAt
        (fun t : ℝ => F (x + t • e) * ((x i + t) ^ a i * C))
        (partialDeriv i F x * ((x i) ^ a i * C) +
          F x * (((a i : ℝ) * (x i) ^ (a i - 1)) * C)) 0 := by
      have hm := HasDerivAt.mul hF_deriv (HasDerivAt.mul_const hpow_deriv C)
      convert hm using 1 <;> try rfl
      simp
    have hpd_f : partialDeriv i (fun y => f y j) x =
        partialDeriv i F x * ((x i) ^ a i * C) +
          F x * (((a i : ℝ) * (x i) ^ (a i - 1)) * C) := by
      unfold partialDeriv
      rw [heq_ev.deriv_eq]
      exact hmul_deriv.deriv
    have hfxj : f x j = F x * ((x i) ^ a i * C) := by
      rw [hfac x ⟨hxV, hxM⟩, ← Finset.mul_prod_erase (bdyIndices m k) _ hi]
    have hxi_pow : x i * ((a i : ℝ) * (x i) ^ (a i - 1)) = (a i : ℝ) * (x i) ^ a i := by
      cases hai : a i with
      | zero => simp
      | succ d =>
        simp only [Nat.succ_sub_one, pow_succ]
        ring
    have hden_ne : F x * ((x i) ^ a i * C) ≠ 0 :=
      mul_ne_zero hFx_pos.ne' (mul_ne_zero (pow_pos hxi_pos (a i)).ne' hCpos.ne')
    have hFx_ne : F x ≠ 0 := hFx_pos.ne'
    rw [hpd_f, hfxj]
    change x i * (partialDeriv i F x * (x i ^ a i * C) +
        F x * ((a i : ℝ) * x i ^ (a i - 1) * C)) / (F x * (x i ^ a i * C)) =
      (a i : ℝ) + x i * partialDeriv i F x / F x
    field_simp [hden_ne, hFx_ne]
    calc
      x i * (partialDeriv i F x * x i ^ a i + F x * (a i : ℝ) * x i ^ (a i - 1))
          = x i * partialDeriv i F x * x i ^ a i +
            F x * (x i * ((a i : ℝ) * x i ^ (a i - 1))) := by ring
      _ = x i * partialDeriv i F x * x i ^ a i + F x * ((a i : ℝ) * x i ^ a i) := by
            rw [hxi_pow]
      _ = x i ^ a i * (F x * (a i : ℝ) + x i * partialDeriv i F x) := by ring

private theorem sqMap_logDeriv_unbounded (M : ℝ) :
    ∃ x : Fin 1 → ℝ, x 0 ≠ 0 ∧ |x 0| < 1 ∧
      M < partialDeriv 0 (fun y => sqMap y 0) x / sqMap x 0 := by
  let t : ℝ := 1 / (max M 2 + 1)
  have hden : 0 < max M 2 + 1 := by
    have : (2 : ℝ) ≤ max M 2 := le_max_right M 2
    linarith
  have htpos : 0 < t := one_div_pos.mpr hden
  have htlt1 : t < 1 := by
    rw [div_lt_one hden]
    have : (2 : ℝ) ≤ max M 2 := le_max_right M 2
    linarith
  let x : Fin 1 → ℝ := fun _ => t
  refine ⟨x, htpos.ne', by rw [abs_of_pos htpos]; exact htlt1, ?_⟩
  have hpd : partialDeriv 0 (fun y => sqMap y 0) x = 2 * t := by
    unfold partialDeriv sqMap
    let e0 : Fin 1 → ℝ := Pi.single (0 : Fin 1) (1 : ℝ)
    have hfun : (fun s : ℝ => ((x + s • e0) 0) ^ 2) = (fun s : ℝ => (t + s) ^ 2) := by
      ext s
      simp [x, e0]
    change deriv (fun s : ℝ => ((x + s • e0) 0) ^ 2) 0 = 2 * t
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => (t + s) ^ 2) (2 * t) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => t + s) 1 0 :=
        HasDerivAt.const_add t (hasDerivAt_id (0 : ℝ))
      have hp := HasDerivAt.pow hlin 2
      convert hp using 1 <;> try rfl
      simp
    exact hd.deriv
  rw [hpd]
  have hdiv : 2 * t / sqMap x 0 = 2 * (max M 2 + 1) := by
    simp only [sqMap, x, t]
    field_simp [hden.ne']
  rw [hdiv]
  have : M ≤ max M 2 := le_max_left M 2
  linarith

private theorem addMap_bLogDeriv_no_continuous_ext :
    ¬ ∃ φ : (Fin 2 → ℝ) → ℝ, ContinuousAt φ 0 ∧
      ∀ x ∈ cornerInterior 2 2,
        x 0 * partialDeriv 0 (fun y => addMap y 0) x / addMap x 0 = φ x := by
  rintro ⟨φ, hcont, hφ⟩
  have hpd : ∀ x : Fin 2 → ℝ, partialDeriv 0 (fun y => addMap y 0) x = 1 := by
    intro x
    unfold partialDeriv addMap
    let e0 : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
    have hfun : (fun s : ℝ => (x + s • e0) 0 + (x + s • e0) 1) =
        (fun s : ℝ => (x 0 + x 1) + s) := by
      ext s
      have he00 : e0 0 = 1 := by simp [e0]
      have he01 : e0 1 = 0 := by simp [e0]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he00, he01, mul_one, mul_zero, add_zero]
      ring
    change deriv (fun s : ℝ => (x + s • e0) 0 + (x + s • e0) 1) 0 = 1
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => (x 0 + x 1) + s) 1 0 :=
      HasDerivAt.const_add (x 0 + x 1) (hasDerivAt_id (0 : ℝ))
    exact hd.deriv
  rcases Metric.continuousAt_iff.mp hcont (1 / 4) (by norm_num) with ⟨δ, hδ, hδball⟩
  let p : Fin 2 → ℝ := ![3 * δ / 8, δ / 8]
  let q : Fin 2 → ℝ := ![δ / 8, 3 * δ / 8]
  have hpInt : p ∈ cornerInterior 2 2 := fun i _ => by
    fin_cases i <;> simp [p] <;> linarith
  have hqInt : q ∈ cornerInterior 2 2 := fun i _ => by
    fin_cases i <;> simp [q] <;> linarith
  have hpDist : dist p 0 < δ := dist_pi_lt_of_forall hδ fun i => by
    fin_cases i
    · change |3 * δ / 8| < δ
      rw [abs_of_pos (by linarith)]; linarith
    · change |δ / 8| < δ
      rw [abs_of_pos (by linarith)]; linarith
  have hqDist : dist q 0 < δ := dist_pi_lt_of_forall hδ fun i => by
    fin_cases i
    · change |δ / 8| < δ
      rw [abs_of_pos (by linarith)]; linarith
    · change |3 * δ / 8| < δ
      rw [abs_of_pos (by linarith)]; linarith
  have hφp : φ p = 3 / 4 := by
    rw [← hφ p hpInt, hpd p]
    simp only [addMap, p, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    field_simp [hδ.ne']
    ring
  have hφq : φ q = 1 / 4 := by
    rw [← hφ q hqInt, hpd q]
    simp only [addMap, q, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    field_simp [hδ.ne']
    ring
  have hclose_p : |3 / 4 - φ 0| < 1 / 4 := by
    simpa [Real.dist_eq, hφp] using hδball hpDist
  have hclose_q : |1 / 4 - φ 0| < 1 / 4 := by
    simpa [Real.dist_eq, hφq] using hδball hqDist
  have hp_hi := (abs_lt.mp hclose_p).2
  have hq_lo := (abs_lt.mp hclose_q).1
  linarith

/-! ### Section 6: Final Assembly -/

theorem main_proof :
    (∀ m k n l f, IsStronglySmooth m k n l f → IsJoyceSmooth m k n l f) ∧
    (∀ m k n l f, IsJoyceSmooth m k n l f → IsWeaklySmooth m k n l f) ∧
    (IsWeaklySmooth 1 0 1 1 sqMap ∧ ¬ IsJoyceSmooth 1 0 1 1 sqMap) ∧
    (IsWeaklySmooth 2 2 1 1 addMap ∧ ¬ IsJoyceSmooth 2 2 1 1 addMap) ∧
    (IsInteriorJoyceSmooth 1 1 1 1 sqMap ∧ ¬ IsStronglySmooth 1 1 1 1 sqMap) ∧
    (∀ m k, IsStronglySmooth m k m k id) ∧
    (∀ m k n l p r f g, IsWeaklySmooth m k n l f → IsWeaklySmooth n l p r g →
      IsWeaklySmooth m k p r (g ∘ f)) ∧
    (∀ m k n l p r f g, IsJoyceSmooth m k n l f → IsJoyceSmooth n l p r g →
      IsJoyceSmooth m k p r (g ∘ f)) ∧
    (∀ m k n l p r f g, IsStronglySmooth m k n l f → IsStronglySmooth n l p r g →
      IsStronglySmooth m k p r (g ∘ f)) ∧
    (∀ m k, IsStronglySmooth m k 0 0 (fun _ => Fin.elim0)) ∧
    (∀ m k, IsStronglySmooth m k (m + 1) (k + 1) (bdyIncl m)) ∧
    (∀ m k n l f, IsInteriorJoyceSmooth m k n l f →
      Set.MapsTo f (cornerInterior m k) (cornerInterior n l)) ∧
    (¬ Set.MapsTo sqMap (cornerInterior 1 0) (cornerInterior 1 1)) ∧
    (∀ x ∈ cornerModel 2 2, addMap x 0 = 0 ↔ x = 0) ∧
    (∀ m k n l f, IsInteriorJoyceSmooth m k n l f →
      ∀ u ∈ cornerModel m k, ∀ j : Fin n, j.val < l →
        ∃ (V : Set (Fin m → ℝ)) (a : Fin m → ℕ), IsOpen V ∧ u ∈ V ∧
          ∀ i ∈ bdyIndices m k,
            ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ V ∧
              (u i = 0 → φ u = (a i : ℝ)) ∧
              ∀ x ∈ V ∩ cornerInterior m k,
                x i * partialDeriv i (fun y => f y j) x / f x j = φ x) ∧
    (∀ M : ℝ, ∃ x : Fin 1 → ℝ, x 0 ≠ 0 ∧ |x 0| < 1 ∧
      M < partialDeriv 0 (fun y => sqMap y 0) x / sqMap x 0) ∧
    (¬ ∃ φ : (Fin 2 → ℝ) → ℝ, ContinuousAt φ 0 ∧
      ∀ x ∈ cornerInterior 2 2,
        x 0 * partialDeriv 0 (fun y => addMap y 0) x / addMap x 0 = φ x) :=
  ⟨stronglySmooth_imp_joyceSmooth,
   joyceSmooth_imp_weaklySmooth,
   sqMap_weaklySmooth_and_not_joyceSmooth,
   addMap_weaklySmooth_and_not_joyceSmooth,
   sqMap_interiorJoyceSmooth_and_not_stronglySmooth,
   id_stronglySmooth,
   weaklySmooth_comp,
   joyceSmooth_comp,
   stronglySmooth_comp,
   terminal_stronglySmooth,
   bdyIncl_stronglySmooth,
   interiorJoyceSmooth_mapsTo_interior,
   sqMap_not_mapsTo_interior,
   addMap_zero_iff,
   interiorJoyceSmooth_bLogDeriv_continuous,
   sqMap_logDeriv_unbounded,
   addMap_bLogDeriv_no_continuous_ext⟩

end OMA.P_mo_268144

theorem OMA.solution : type_of% @OMA.S_mo_268144.main :=
  OMA.P_mo_268144.main_proof
