import OMAStatements.S_mo_223869

open OMA.S_mo_223869
open Filter Set Topology

private theorem compact_minmax {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [CompactSpace A] [CompactSpace X] [Nonempty A] [Nonempty X]
    (g : A → X → ℝ) (hc : ∀ x, Continuous fun a => g a x)
    (hx : ∀ a, Continuous (g a)) :
    ∃ a₀ x₀, ∀ t : ℝ,
      (t ≤ g a₀ x₀ ↔ ∃ a, ∀ x, t ≤ g a x) ∧
      (t ≤ g a₀ x₀ ↔ ∀ x, t ≤ g a₀ x) := by
  classical
  have hMin (a : A) : ∃ x₀, ∀ x, g a x₀ ≤ g a x := by
    obtain ⟨x₀, _, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hx a).continuousOn
    exact ⟨x₀, fun x => h (mem_univ x)⟩
  choose arg harg using hMin
  let lower : A → ℝ := fun a => g a (arg a)
  have upper : UpperSemicontinuous lower := by
    intro a t ht
    have hev : ∀ᶠ a' in 𝓝 a, g a' (arg a) < t :=
      ((hc (arg a)).continuousAt.upperSemicontinuousAt) t ht
    exact hev.mono fun a' h => (harg a' (arg a)).trans_lt h
  obtain ⟨a₀, _, hMax⟩ :=
    UpperSemicontinuousOn.exists_isMaxOn Set.univ_nonempty isCompact_univ
      (upperSemicontinuousOn_univ_iff.mpr upper)
  refine ⟨a₀, arg a₀, fun t => ⟨?_, ?_⟩⟩
  · constructor
    · exact fun ht => ⟨a₀, fun x => ht.trans (harg a₀ x)⟩
    · rintro ⟨a, ha⟩
      exact (ha (arg a)).trans (hMax (mem_univ a))
  · exact ⟨fun ht x => ht.trans (harg a₀ x), fun h => h (arg a₀)⟩

private theorem threshold_compact {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    (g : A → X → ℝ) (hc : ∀ x, Continuous fun a => g a x) (t : ℝ) :
    (∃ a, ∀ x, t ≤ g a x) ↔ ∀ F : Finset X, ∃ a, ∀ x ∈ F, t ≤ g a x := by
  constructor
  · rintro ⟨a, ha⟩ F
    exact ⟨a, fun x _ => ha x⟩
  · intro h
    let cells : X → Set A := fun x => {a | t ≤ g a x}
    have hclosed (x : X) : IsClosed (cells x) := isClosed_le continuous_const (hc x)
    have hfinite (F : Finset X) : ((univ : Set A) ∩ ⋂ x ∈ F, cells x).Nonempty := by
      obtain ⟨a, ha⟩ := h F
      exact ⟨a, mem_univ _, mem_iInter.mpr fun x => mem_iInter.mpr fun hx => ha x hx⟩
    obtain ⟨a, _, ha⟩ := isCompact_univ.inter_iInter_nonempty cells hclosed hfinite
    exact ⟨a, fun x => mem_iInter.mp ha x⟩

private theorem sign_feasible {I : Type} {m : ℕ} (u : I → Fin m → ℝ) (t : ℝ) :
    signLP u t ↔ ∃ c : Weights m, ∀ i, t ≤ |mix c (u i)| := by
  classical
  constructor
  · rintro ⟨sign, c, h⟩
    refine ⟨c, fun i => ?_⟩
    have hi := h i
    cases he : sign i
    · exact (by simpa [he] using hi : t ≤ -(mix c (u i))).trans (neg_le_abs _)
    · exact (by simpa [he] using hi : t ≤ mix c (u i)).trans (le_abs_self _)
  · rintro ⟨c, h⟩
    refine ⟨fun i => decide (0 ≤ mix c (u i)), c, fun i => ?_⟩
    by_cases hi : 0 ≤ mix c (u i)
    · simpa [hi, abs_of_nonneg hi] using h i
    · simpa [hi, abs_of_neg (lt_of_not_ge hi)] using h i

private theorem continuous_weights {m : ℕ} (u : Fin m → ℝ) :
    Continuous fun c : Weights m => |mix c u| := by
  unfold mix
  apply Continuous.abs
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

theorem OMA.solution : type_of% @OMA.S_mo_223869.main := by
  classical
  constructor
  · intro n m _ _ A
    obtain ⟨c, i, h⟩ := compact_minmax (fun (c : Weights m) (i : Fin n) => |mix c (A i)|)
      (fun i => continuous_weights (A i)) (fun _ => continuous_of_discreteTopology)
    exact ⟨c, i, fun t => ⟨(h t).1.trans (sign_feasible A t).symm, (h t).2⟩⟩
  · intro d m _ X hX hne f hf
    let : CompactSpace X := isCompact_iff_compactSpace.mp hX
    let : Nonempty X := hne.to_subtype
    let u : X → Fin m → ℝ := fun x j => f j x
    let g : Weights m → X → ℝ := fun c x => |mix c (u x)|
    have hleft (x : X) : Continuous fun c => g c x := continuous_weights (u x)
    have hright (c : Weights m) : Continuous (g c) := by
      unfold g mix
      apply Continuous.abs
      exact continuous_finsetSum _ fun j _ => continuous_const.mul
        (continuousOn_iff_continuous_domRestrict.mp (hf j).continuousOn)
    obtain ⟨c, x₀, h⟩ := compact_minmax g hleft hright
    refine ⟨c, x₀, fun t => ⟨(h t).1.trans ?_, (h t).2⟩⟩
    rw [threshold_compact g hleft t]
    constructor
    · intro ht F
      obtain ⟨w, hw⟩ := ht F
      exact (sign_feasible (fun k : F => u k.val) t).mpr ⟨w, fun k => hw k.val k.property⟩
    · intro ht F
      obtain ⟨w, hw⟩ := (sign_feasible (fun k : F => u k.val) t).mp (ht F)
      exact ⟨w, fun k hk => hw ⟨k, hk⟩⟩
