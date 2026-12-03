import OMAStatements.S_mo_62498

open Polynomial OMA.S_mo_62498
open scoped BigOperators

private theorem sampleCount (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) :
    (samples xs k a).length = xs.length.choose k := by
  induction xs generalizing k a with
  | nil => cases k <;> simp [samples]
  | cons x xs ih =>
    cases k with
    | zero => simp [samples, ih]
    | succ k =>
      simp only [samples, List.length_append, ih, List.length_cons, Nat.choose_succ_succ]
      exact Nat.add_comm _ _

private theorem residueUpdate (M a x : BinaryPoly) :
    ((a %ₘ M) + x) %ₘ M = (a + x) %ₘ M := by
  have hidem : (a %ₘ M) %ₘ M = a %ₘ M := by
    by_cases h : M.Monic
    · exact (Polynomial.modByMonic_eq_self_iff h).mpr (Polynomial.degree_modByMonic_lt a h)
    · exact Polynomial.modByMonic_eq_of_not_monic _ h
  rw [Polynomial.add_modByMonic, Polynomial.add_modByMonic a x, hidem]

private theorem factorInResidue {F : Finset BinaryPoly}
    (hirr : ∀ q ∈ F, Irreducible q) (a : BinaryPoly) :
    (∃ q ∈ F, q ∣ a) ↔ ¬ IsCoprime (∏ q ∈ F, q) (a %ₘ (∏ q ∈ F, q)) := by
  classical
  let M : BinaryPoly := ∏ q ∈ F, q
  have congrDiv (q : BinaryPoly) (hq : q ∈ F) : q ∣ a %ₘ M ↔ q ∣ a := by
    have hM : q ∣ M := Finset.dvd_prod_of_mem (fun x => x) hq
    exact dvd_iff_dvd_of_dvd_sub (hM.trans (Polynomial.dvd_modByMonic_sub a M))
  change (∃ q ∈ F, q ∣ a) ↔ ¬ IsCoprime M (a %ₘ M)
  constructor
  · rintro ⟨q, hq, hqa⟩ hC
    have hqC := IsCoprime.prod_left_iff.mp hC q hq
    exact ((hirr q hq).coprime_iff_not_dvd.mp hqC) ((congrDiv q hq).mpr hqa)
  · intro hC
    by_contra! h
    apply hC
    exact IsCoprime.prod_left fun q hq =>
      (hirr q hq).coprime_iff_not_dvd.mpr (fun hd => h q hq ((congrDiv q hq).mp hd))

open Classical in
private theorem hitCount {F : Finset BinaryPoly}
    (hirr : ∀ q ∈ F, Irreducible q) (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) :
    ((samples xs k a).filter (fun p => decide (∃ q ∈ F, q ∣ p))).length =
      countHits (∏ q ∈ F, q) xs k (a %ₘ (∏ q ∈ F, q)) := by
  induction xs generalizing k a with
  | nil =>
    cases k with
    | zero =>
      by_cases h : ∃ q ∈ F, q ∣ a
      · simp [samples, countHits, h, (factorInResidue hirr a).mp h]
      · have hC := (not_congr (factorInResidue hirr a)).mp h
        simp [samples, countHits, h, hC]
    | succ k => simp [samples, countHits]
  | cons x xs ih =>
    cases k with
    | zero => simpa only [samples, countHits] using ih 0 a
    | succ k => simp only [samples, countHits, List.filter_append, List.length_append, ih,
        residueUpdate]

theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  intro lo hi d w F hF
  dsimp only
  have hirr : ∀ q ∈ F, Irreducible q := fun q hq => ((hF q).mp hq).1
  refine ⟨?_, ?_⟩
  · rw [sampleCount]
    simp
  · rw [hitCount hirr]
