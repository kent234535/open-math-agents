import OMAStatements.S_mo_222107

namespace OMA.P_mo_222107

open OMA.S_mo_222107

private theorem ofNat_eq (n : Nat) : Int.ofNat n = (n : Int) := rfl

section Part1

private theorem verma_proj_iff_jh {Λ I : Type} (D : BGGReciprocityData Λ I) (lam : Λ) :
    VermaIsProjective D lam ↔ ∀ μ : Λ, μ ≠ lam → D.jhMult μ lam = 0 := by
  unfold VermaIsProjective
  constructor
  · intro h μ hne
    rw [← D.bgg_reciprocity]
    exact h μ hne
  · intro h μ hne
    rw [D.bgg_reciprocity]
    exact h μ hne

private theorem verma_proj_imp_dominant {Λ I : Type} (D : BGGReciprocityData Λ I)
    (lam : Λ) (hproj : VermaIsProjective D lam) : IsDominant D lam := by
  intro i hneg
  have hne : D.dotRefl i lam ≠ lam := D.dotRefl_ne_of_neg lam i hneg
  have hge : 1 ≤ D.jhMult (D.dotRefl i lam) lam := D.verma_embed lam i hneg
  have hzero : D.jhMult (D.dotRefl i lam) lam = 0 := (verma_proj_iff_jh D lam).mp hproj _ hne
  omega

private theorem verma_proj_iff_dominant {Λ I : Type} (D : BGGReciprocityData Λ I)
    (hupper : ∀ μ lam : Λ, 0 < D.jhMult μ lam → μ ≠ lam → ¬ IsDominant D lam)
    (lam : Λ) : VermaIsProjective D lam ↔ IsDominant D lam := by
  constructor
  · exact verma_proj_imp_dominant D lam
  · intro hdom
    apply (verma_proj_iff_jh D lam).mpr
    intro μ hne
    cases hval : D.jhMult μ lam with
    | zero => rfl
    | succ n =>
      exfalso
      apply hupper μ lam _ hne hdom
      rw [hval]
      exact Nat.succ_pos n

end Part1

section Part2

private theorem sl2_bracket_he (μ : Int) (v : Nat → Int) :
    seqBracket (sl2H μ) (sl2E μ) v = seqSmul 2 (sl2E μ v) := by
  funext k
  unfold seqBracket seqSmul sl2H sl2E
  dsimp only
  have h1 : Int.ofNat (k + 1) * (μ - Int.ofNat k) * ((μ - 2 * Int.ofNat (k + 1)) * v (k + 1)) =
      (μ - 2 * Int.ofNat (k + 1)) * (Int.ofNat (k + 1) * (μ - Int.ofNat k) * v (k + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat (k + 1) * (μ - Int.ofNat k)),
        Int.mul_assoc]
  rw [h1, ← Int.sub_mul]
  congr 1
  simp only [ofNat_eq]
  omega

private theorem sl2_bracket_hf (μ : Int) (v : Nat → Int) :
    seqBracket (sl2H μ) sl2F v = seqSmul (-2) (sl2F v) := by
  funext k
  unfold seqBracket seqSmul sl2H
  cases k with
  | zero =>
    unfold sl2F
    rw [Int.mul_zero, Int.mul_zero, Int.sub_self]
  | succ k =>
    unfold sl2F
    rw [← Int.sub_mul]
    congr 1
    simp only [ofNat_eq]
    omega

private theorem sl2_bracket_ef (μ : Int) (v : Nat → Int) :
    seqBracket (sl2E μ) sl2F v = sl2H μ v := by
  funext k
  unfold seqBracket sl2E sl2H
  cases k with
  | zero =>
    unfold sl2F
    have hcoeff : Int.ofNat 1 * (μ - Int.ofNat 0) = μ - 2 * Int.ofNat 0 := by
      show 1 * (μ - 0) = μ - 2 * 0
      omega
    rw [hcoeff, Int.sub_zero]
  | succ k =>
    unfold sl2F
    rw [← Int.sub_mul]
    congr 1
    have ha : Int.ofNat (k + 2) = Int.ofNat (k + 1) + 1 := by
      simp only [ofNat_eq]; omega
    have hb : μ - Int.ofNat (k + 1) = μ - Int.ofNat k - 1 := by
      simp only [ofNat_eq]; omega
    rw [ha, hb, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    simp only [ofNat_eq]
    omega

end Part2

section Part3

private theorem vermaEmbed_inj (lam : Int) (v₁ v₂ : Nat → Int)
    (h : vermaEmbed lam v₁ = vermaEmbed lam v₂) : v₁ = v₂ := by
  funext k
  let m := (-(lam + 1)).toNat
  have hk := congrFun h (k + m)
  unfold vermaEmbed at hk
  have hnotlt : ¬ (k + m < m) := by omega
  rw [if_neg hnotlt, if_neg hnotlt] at hk
  have hsub : k + m - m = k := by omega
  rw [hsub] at hk
  exact hk

private theorem vermaEmbed_basis0 (lam : Int) :
    vermaEmbed lam (pbwBasis 0) = pbwBasis (-(lam + 1)).toNat := by
  funext k
  unfold vermaEmbed pbwBasis
  let m := (-(lam + 1)).toNat
  by_cases hlt : k < m
  · rw [if_pos hlt]
    have hne : k ≠ m := by omega
    rw [if_neg hne]
  · rw [if_neg hlt]
    by_cases heq : k = m
    · rw [if_pos heq]
      have hz : k - m = 0 := by omega
      rw [if_pos hz]
    · rw [if_neg heq]
      have hnz : k - m ≠ 0 := by omega
      rw [if_neg hnz]

private theorem vermaEmbed_H (lam : Int) (hlam : lam ≤ -2) (v : Nat → Int) :
    vermaEmbed lam (sl2H lam v) = sl2H (-lam - 2) (vermaEmbed lam v) := by
  funext k
  unfold vermaEmbed sl2H
  dsimp only
  let m := (-(lam + 1)).toNat
  by_cases hlt : k < m
  · rw [if_pos hlt, if_pos hlt, Int.mul_zero]
  · rw [if_neg hlt, if_neg hlt]
    congr 1
    simp only [ofNat_eq]
    omega

private theorem vermaEmbed_F (lam : Int) (hlam : lam ≤ -2) (v : Nat → Int) :
    vermaEmbed lam (sl2F v) = sl2F (vermaEmbed lam v) := by
  funext k
  let m := (-(lam + 1)).toNat
  have hm_pos : 1 ≤ m := by omega
  cases k with
  | zero =>
    unfold vermaEmbed sl2F
    dsimp only
    have h0 : 0 < m := by omega
    rw [if_pos h0]
  | succ k =>
    unfold vermaEmbed sl2F
    dsimp only
    by_cases hlt : k + 1 < m
    · rw [if_pos hlt]
      have hlt' : k < m := by omega
      rw [if_pos hlt']
    · rw [if_neg hlt]
      by_cases heq : k + 1 = m
      · have hlt' : k < m := by omega
        have hz : k + 1 - m = 0 := by omega
        rw [if_pos hlt', hz]
      · have hge : ¬ (k < m) := by omega
        rw [if_neg hge]
        have hsub : k + 1 - m = (k - m) + 1 := by omega
        rw [hsub]

private theorem vermaEmbed_E (lam : Int) (hlam : lam ≤ -2) (v : Nat → Int) :
    vermaEmbed lam (sl2E lam v) = sl2E (-lam - 2) (vermaEmbed lam v) := by
  funext k
  unfold vermaEmbed sl2E
  dsimp only
  let m := (-(lam + 1)).toNat
  by_cases hlt1 : k + 1 < m
  · have hlt0 : k < m := by omega
    rw [if_pos hlt0, if_pos hlt1, Int.mul_zero]
  · by_cases heq : k + 1 = m
    · have hlt0 : k < m := by omega
      rw [if_pos hlt0]
      have hz : (-lam - 2) - Int.ofNat k = 0 := by
        simp only [ofNat_eq]; omega
      rw [hz, Int.mul_zero, Int.zero_mul]
    · have hge0 : ¬ (k < m) := by omega
      rw [if_neg hge0, if_neg hlt1]
      have hsub : k + 1 - m = (k - m) + 1 := by omega
      rw [hsub]
      congr 1
      have ha : lam - Int.ofNat (k - m) = -(Int.ofNat (k + 1)) := by
        simp only [ofNat_eq]; omega
      have hb : (-lam - 2) - Int.ofNat k = -(Int.ofNat ((k - m) + 1)) := by
        simp only [ofNat_eq]; omega
      rw [ha, hb, Int.mul_neg, Int.mul_neg, Int.mul_comm]

private theorem dominant_no_proper_singular (lam μ : Int) (k : Nat)
    (hdom : -1 ≤ lam) (hk : 1 ≤ k)
    (hsing : sl2E μ (pbwBasis k) = (fun _ => 0)) : μ - 2 * Int.ofNat k ≠ lam := by
  have hk1 := congrFun hsing (k - 1)
  unfold sl2E pbwBasis at hk1
  have hsucc : (k - 1) + 1 = k := by omega
  rw [hsucc, if_pos rfl, Int.mul_one] at hk1
  simp only [ofNat_eq] at hk1 ⊢
  rcases Int.mul_eq_zero.mp hk1 with h1 | h2
  · omega
  · omega

end Part3

section Part4

private theorem sl2BGG_dom_iff (lam : Int) : IsDominant sl2BGGData lam ↔ -1 ≤ lam := by
  unfold IsDominant sl2BGGData
  constructor
  · intro h
    have h0 := h ()
    dsimp only at h0
    omega
  · intro h _
    dsimp only
    omega

private theorem sl2BGG_proj_iff (lam : Int) : VermaIsProjective sl2BGGData lam ↔ -1 ≤ lam := by
  rw [← sl2BGG_dom_iff lam]
  apply verma_proj_iff_dominant sl2BGGData
  intro μ lam' hpos hne hdom
  have hdom' : -1 ≤ lam' := (sl2BGG_dom_iff lam').mp hdom
  unfold sl2BGGData at hpos
  dsimp only at hpos
  by_cases hcond : μ = lam' ∨ (0 ≤ μ ∧ lam' = -μ - 2)
  · rcases hcond with heq | ⟨hμ, hlam'⟩
    · exact hne heq
    · omega
  · rw [if_neg hcond] at hpos
    omega

end Part4

theorem main_proof : type_of% @OMA.S_mo_222107.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ D
    exact ⟨verma_proj_imp_dominant D, verma_proj_iff_jh D, verma_proj_iff_dominant D⟩
  · intro μ v
    exact ⟨sl2_bracket_he μ v, sl2_bracket_hf μ v, sl2_bracket_ef μ v⟩
  · intro lam hlam
    exact ⟨vermaEmbed_inj lam, vermaEmbed_basis0 lam,
      fun v => ⟨vermaEmbed_H lam hlam v, vermaEmbed_F lam hlam v, vermaEmbed_E lam hlam v⟩⟩
  · exact dominant_no_proper_singular
  · refine ⟨sl2BGG_dom_iff, sl2BGG_proj_iff, ?_, ?_, ?_⟩
    · exact (sl2BGG_proj_iff 0).mpr (by omega)
    · exact (sl2BGG_proj_iff (-1)).mpr (by omega)
    · intro h
      have hle := (sl2BGG_proj_iff (-2)).mp h
      omega

end OMA.P_mo_222107

theorem OMA.solution : type_of% @OMA.S_mo_222107.main := OMA.P_mo_222107.main_proof
