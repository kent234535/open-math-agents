import OMAStatements.S_mo_353331

/-!
# Proof of MathOverflow 353331: On the role of `◇` (Jensen's diamond principle)

Complete proof of `OMA.S_mo_353331.main`:
1. Club filter on `ω₁`: tail sets `Set.Ioo α₀ ω₁` are club, and countable intersections
   of clubs are club.
2. Jensen's theorem: `◇ → CH` (`Cardinal.continuum = Cardinal.aleph 1`).
3. Kunen's equivalence theorem: `◇ ↔ ◇⁻` via diagonalization with a bijection `ω₁ × ℕ ≃ ω₁`.
4. Function-guessing equivalence: `◇ ↔ DiamondFunc` via graph coding with `ω₁ × ω₁ ≃ ω₁`.
-/

namespace MO353331Proof

open OMA.S_mo_353331
open scoped Classical

/-!
## Section 1: Basic Cofinality and Regularity Lemmas on `ω₁`
-/

section Omega1Basics

private theorem omega1_eq_ord : omega1 = (Cardinal.aleph.{0} 1).ord :=
  (Cardinal.ord_aleph 1).symm

private theorem omega1_cof : omega1.cof = Cardinal.aleph.{0} 1 := by
  rw [omega1_eq_ord]
  exact Cardinal.isRegular_aleph_one.cof_ord

private theorem aleph0_lt_aleph1 : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 := by
  rw [← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.mpr zero_lt_one

private theorem aleph0_le_aleph1 : Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} 1 :=
  le_of_lt aleph0_lt_aleph1

private theorem omega0_lt_omega1 : Ordinal.omega0 < omega1 := by
  have h0 : Ordinal.omega0 = Ordinal.omega.{0} 0 := Ordinal.omega_zero.symm
  rw [h0]
  exact Ordinal.omega_lt_omega.mpr zero_lt_one

private theorem succ_lt_omega1 {α : Ordinal.{0}} (hα : α < omega1) :
    Order.succ α < omega1 := by
  rw [omega1_eq_ord, Cardinal.lt_ord] at hα ⊢
  rw [Order.succ_eq_add_one, Ordinal.card_add, Ordinal.card_one]
  exact Cardinal.add_lt_of_lt aleph0_le_aleph1 hα
    (lt_of_lt_of_le Cardinal.one_lt_aleph0 aleph0_le_aleph1)

private theorem iSup_nat_lt_omega1 (f : ℕ → Ordinal.{0}) (hf : ∀ n : ℕ, f n < omega1) :
    iSup f < omega1 := by
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · rw [Ordinal.lift_id, omega1_cof, Cardinal.lift_id, Cardinal.mk_nat]
    exact aleph0_lt_aleph1
  · exact hf

private theorem iSup_small_lt_omega1 {ι : Type 1}
    (hι : Cardinal.mk ι < Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1))
    (f : ι → Ordinal.{0}) (hf : ∀ i : ι, f i < omega1) :
    iSup f < omega1 := by
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · rw [Cardinal.lift_id', ← Ordinal.lift_cof, omega1_cof]
    exact hι
  · exact hf

private theorem bddAbove_of_lt_omega1.{u} {ι : Type u} (f : ι → Ordinal.{0})
    (hf : ∀ i : ι, f i < omega1) : BddAbove (Set.range f) :=
  ⟨omega1, fun _ ⟨i, hi⟩ => hi ▸ le_of_lt (hf i)⟩

private theorem mk_Iio_omega1 :
    Cardinal.mk (Set.Iio omega1) = Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
  rw [Cardinal.mk_Iio_ordinal, omega1_eq_ord, Cardinal.card_ord]

private theorem mk_Iio_lt_aleph1 {α : Ordinal.{0}} (hα : α < omega1) :
    Cardinal.mk (Set.Iio α) < Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
  rw [omega1_eq_ord] at hα
  exact Cardinal.lt_ord.mp hα

end Omega1Basics

/-!
## Section 2: Club Filter on `ω₁` and Closure Clubs
-/

section ClubFilter

private theorem tail_isClub (α₀ : Ordinal.{0}) (hα₀ : α₀ < omega1) :
    IsClub (Set.Ioo α₀ omega1) := by
  refine ⟨fun _ h => h.2, fun α hα => ?_, fun α hα ⟨β, hβ, hβα⟩ _ => ⟨lt_trans hβ.1 hβα, hα⟩⟩
  let γ : Ordinal.{0} := Order.succ (max α α₀)
  have hmax : max α α₀ < omega1 := max_lt hα hα₀
  refine ⟨γ, ⟨lt_of_le_of_lt (le_max_right α α₀) (Order.lt_succ _), succ_lt_omega1 hmax⟩,
    lt_of_le_of_lt (le_max_left α α₀) (Order.lt_succ _)⟩

private theorem club_iInter (C : ℕ → Set Ordinal.{0}) (hC : ∀ n : ℕ, IsClub (C n)) :
    IsClub (⋂ n : ℕ, C n) := by
  refine ⟨fun α hα => (hC 0).1 α (Set.mem_iInter.mp hα 0), fun α hα => ?_, fun α hα hne hlim => ?_⟩
  · -- Unboundedness via diagonal zigzag recursion
    let nextIn : ℕ → Ordinal.{0} → Ordinal.{0} := fun n γ =>
      if h : γ < omega1 then Classical.choose ((hC n).2.1 γ h) else 0
    have hnext_mem : ∀ (n : ℕ) {γ : Ordinal.{0}}, γ < omega1 → nextIn n γ ∈ C n := by
      intro n γ hγ
      simp only [nextIn, dif_pos hγ]
      exact (Classical.choose_spec ((hC n).2.1 γ hγ)).1
    have hnext_gt : ∀ (n : ℕ) {γ : Ordinal.{0}}, γ < omega1 → γ < nextIn n γ := by
      intro n γ hγ
      simp only [nextIn, dif_pos hγ]
      exact (Classical.choose_spec ((hC n).2.1 γ hγ)).2
    have hnext_lt : ∀ (n : ℕ) {γ : Ordinal.{0}}, γ < omega1 → nextIn n γ < omega1 :=
      fun n _ hγ => (hC n).1 _ (hnext_mem n hγ)
    let step : Ordinal.{0} → ℕ → Ordinal.{0} := fun γ m =>
      Nat.rec (nextIn 0 γ) (fun k prev => nextIn (k + 1) prev) m
    have hstep_props : ∀ (m : ℕ) {γ : Ordinal.{0}}, γ < omega1 →
        step γ m < omega1 ∧ γ < step γ m ∧
        ∀ n : ℕ, n ≤ m → ∃ β ∈ C n, γ < β ∧ β ≤ step γ m := by
      intro m
      induction m with
      | zero =>
        intro γ hγ
        refine ⟨hnext_lt 0 hγ, hnext_gt 0 hγ, fun n hn => ?_⟩
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
        subst hn0
        exact ⟨nextIn 0 γ, hnext_mem 0 hγ, hnext_gt 0 hγ, le_refl _⟩
      | succ m ih =>
        intro γ hγ
        rcases ih hγ with ⟨hlt, hgt, hex⟩
        have hlt' : step γ (m + 1) < omega1 := hnext_lt (m + 1) hlt
        have hgt_step : step γ m < step γ (m + 1) := hnext_gt (m + 1) hlt
        refine ⟨hlt', lt_trans hgt hgt_step, fun n hn => ?_⟩
        by_cases hnm : n ≤ m
        · rcases hex n hnm with ⟨β, hβC, hγβ, hβle⟩
          exact ⟨β, hβC, hγβ, le_trans hβle (le_of_lt hgt_step)⟩
        · have hneq : n = m + 1 := by omega
          subst hneq
          exact ⟨step γ (m + 1), hnext_mem (m + 1) hlt, lt_trans hgt hgt_step, le_refl _⟩
    let seq : ℕ → Ordinal.{0} := fun k => Nat.rec α (fun m prev => step prev m) k
    have hseq_lt : ∀ k : ℕ, seq k < omega1 := by
      intro k
      induction k with
      | zero => exact hα
      | succ k ih => exact (hstep_props k ih).1
    have hseq_mono_step : ∀ k : ℕ, seq k < seq (k + 1) :=
      fun k => (hstep_props k (hseq_lt k)).2.1
    have hseq_mono : ∀ {a b : ℕ}, a ≤ b → seq a ≤ seq b := by
      intro a b hab
      induction hab with
      | refl => exact le_refl _
      | step _ ih => exact le_trans ih (le_of_lt (hseq_mono_step _))
    let L : Ordinal.{0} := iSup seq
    have hL_lt : L < omega1 := iSup_nat_lt_omega1 seq hseq_lt
    have hbdd : BddAbove (Set.range seq) := bddAbove_of_lt_omega1 seq hseq_lt
    have hle_L : ∀ k : ℕ, seq k ≤ L := fun k => le_ciSup hbdd k
    have hlt_L : ∀ k : ℕ, seq k < L := fun k => lt_of_lt_of_le (hseq_mono_step k) (hle_L (k + 1))
    refine ⟨L, Set.mem_iInter.mpr fun n => ?_, hlt_L 0⟩
    apply (hC n).2.2 L hL_lt
    · rcases (hstep_props n (hseq_lt n)).2.2 n (le_refl n) with ⟨β, hβC, _, hβle⟩
      exact ⟨β, hβC, lt_of_le_of_lt hβle (hlt_L (n + 1))⟩
    · intro γ hγL
      have hex_k : ∃ k : ℕ, γ < seq k := by
        by_contra hnone
        push Not at hnone
        exact not_le_of_gt hγL (ciSup_le hnone)
      rcases hex_k with ⟨k, hk⟩
      let m := max k n
      rcases (hstep_props m (hseq_lt m)).2.2 n (le_max_right k n) with ⟨β, hβC, hseqβ, hβle⟩
      exact ⟨β, hβC, lt_of_lt_of_le hk (le_trans (hseq_mono (le_max_left k n)) (le_of_lt hseqβ)),
        lt_of_le_of_lt hβle (hlt_L (m + 1))⟩
  · -- Closedness
    refine Set.mem_iInter.mpr fun n => (hC n).2.2 α hα ?_ ?_
    · rcases hne with ⟨β, hβ, hβα⟩
      exact ⟨β, Set.mem_iInter.mp hβ n, hβα⟩
    · intro γ hγα
      rcases hlim γ hγα with ⟨β, hβ, hγβ, hβα⟩
      exact ⟨β, Set.mem_iInter.mp hβ n, hγβ, hβα⟩

private theorem club_inter {C₁ C₂ : Set Ordinal.{0}} (h₁ : IsClub C₁) (h₂ : IsClub C₂) :
    IsClub (C₁ ∩ C₂) := by
  let fam : ℕ → Set Ordinal.{0} := fun n => if n = 0 then C₁ else C₂
  have hfam : ∀ n : ℕ, IsClub (fam n) := fun n => by
    by_cases h0 : n = 0
    · simp only [fam, if_pos h0]; exact h₁
    · simp only [fam, if_neg h0]; exact h₂
  have heq : C₁ ∩ C₂ = ⋂ n : ℕ, fam n := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ n
      by_cases h0 : n = 0
      · simp only [fam, if_pos h0]; exact h1
      · simp only [fam, if_neg h0]; exact h2
    · intro h
      exact ⟨by simpa [fam] using h 0, by simpa [fam] using h 1⟩
  rw [heq]
  exact club_iInter fam hfam

/-- The set of ordinals `< ω₁` closed under a function `f : ω₁ → ω₁` is a club in `ω₁`. -/
private theorem club_of_closed_under_fn (f : Ordinal.{0} → Ordinal.{0})
    (hf : ∀ α < omega1, f α < omega1) :
    IsClub { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, f ξ < α } := by
  refine ⟨fun _ h => h.1, fun α₀ hα₀ => ?_, fun α hα _ hlim => ⟨hα, fun ξ hξα => ?_⟩⟩
  · -- Unboundedness via `ω`-step closure
    let step : Ordinal.{0} → Ordinal.{0} := fun γ =>
      max (Order.succ γ) (iSup fun x : Set.Iio γ => Order.succ (f x.1))
    have hstep_lt : ∀ {γ : Ordinal.{0}}, γ < omega1 → step γ < omega1 := by
      intro γ hγ
      refine max_lt (succ_lt_omega1 hγ) ?_
      exact iSup_small_lt_omega1 (mk_Iio_lt_aleph1 hγ)
        (fun x : Set.Iio γ => Order.succ (f x.1))
        (fun x => succ_lt_omega1 (hf x.1 (lt_trans x.2 hγ)))
    let seq : ℕ → Ordinal.{0} := fun k => Nat.rec (Order.succ α₀) (fun _ prev => step prev) k
    have hseq_lt : ∀ k : ℕ, seq k < omega1 := by
      intro k
      induction k with
      | zero => exact succ_lt_omega1 hα₀
      | succ k ih => exact hstep_lt ih
    let L : Ordinal.{0} := iSup seq
    have hL_lt : L < omega1 := iSup_nat_lt_omega1 seq hseq_lt
    have hbdd : BddAbove (Set.range seq) := bddAbove_of_lt_omega1 seq hseq_lt
    have hle_L : ∀ k : ℕ, seq k ≤ L := fun k => le_ciSup hbdd k
    refine ⟨L, ⟨hL_lt, fun ξ hξL => ?_⟩, lt_of_lt_of_le (Order.lt_succ α₀) (hle_L 0)⟩
    have hex_k : ∃ k : ℕ, ξ < seq k := by
      by_contra hnone
      push Not at hnone
      exact not_le_of_gt hξL (ciSup_le hnone)
    rcases hex_k with ⟨k, hk⟩
    have hbdd_f : BddAbove (Set.range fun x : Set.Iio (seq k) => Order.succ (f x.1)) :=
      bddAbove_of_lt_omega1 _ fun x => succ_lt_omega1 (hf x.1 (lt_trans x.2 (hseq_lt k)))
    have hf_le : Order.succ (f ξ) ≤ seq (k + 1) :=
      le_trans (le_ciSup hbdd_f ⟨ξ, hk⟩) (le_max_right _ _)
    exact lt_of_lt_of_le (Order.lt_succ (f ξ)) (le_trans hf_le (hle_L (k + 1)))
  · rcases hlim ξ hξα with ⟨β, hβ, hξβ, hβα⟩
    exact lt_trans (hβ.2 ξ hξβ) hβα

end ClubFilter

/-!
## Section 3: Jensen's Theorem (`◇ → CH`)
-/

section DiamondImpliesCH

private theorem diamond_implies_CH (hD : Diamond) :
    Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 := by
  apply le_antisymm _ Cardinal.aleph_one_le_continuum
  rcases hD with ⟨A, _, hguess⟩
  have hclub : IsClub (Set.Ioo Ordinal.omega0 omega1) := tail_isClub Ordinal.omega0 omega0_lt_omega1
  have hcode : ∀ X : Set (Set.Iio Ordinal.omega0),
      ∃ δ : Set.Iio omega1, Ordinal.omega0 < δ.1 ∧ (Subtype.val '' X) = A δ.1 := by
    intro X
    have hXsub : (Subtype.val '' X : Set Ordinal.{0}) ⊆ Set.Iio omega1 := by
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩
      exact lt_trans hx omega0_lt_omega1
    rcases hguess (Subtype.val '' X) hXsub (Set.Ioo Ordinal.omega0 omega1) hclub with
      ⟨δ, hδclub, hδlt, hδeq⟩
    refine ⟨⟨δ, hδlt⟩, hδclub.1, ?_⟩
    rw [← hδeq]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, iff_self_and]
    rintro ⟨⟨x, hx⟩, _, rfl⟩
    exact lt_trans hx hδclub.1
  let encode : Set (Set.Iio Ordinal.omega0) → Set.Iio omega1 := fun X => Classical.choose (hcode X)
  have hinj : Function.Injective encode := by
    intro X₁ X₂ heq
    have h1 := (Classical.choose_spec (hcode X₁)).2
    have h2 := (Classical.choose_spec (hcode X₂)).2
    have himg : (Subtype.val '' X₁ : Set Ordinal.{0}) = Subtype.val '' X₂ := by
      calc (Subtype.val '' X₁ : Set Ordinal.{0}) = A (encode X₁).1 := h1
        _ = A (encode X₂).1 := by rw [heq]
        _ = Subtype.val '' X₂ := h2.symm
    exact Set.image_injective.mpr Subtype.val_injective himg
  have hle : Cardinal.mk (Set (Set.Iio Ordinal.omega0)) ≤ Cardinal.mk (Set.Iio omega1) :=
    Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set, Cardinal.mk_Iio_ordinal, Ordinal.card_omega0, mk_Iio_omega1] at hle
  have hle' : Cardinal.lift.{1, 0} Cardinal.continuum.{0} ≤
      Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
    rw [← Cardinal.two_power_aleph0, Cardinal.lift_power, Cardinal.lift_ofNat]
    exact hle
  exact Cardinal.lift_le.mp hle'

end DiamondImpliesCH

/-!
## Section 4: Kunen's Equivalence Theorem (`◇ ↔ ◇⁻`)
-/

section KunenEquivalence

private theorem diamond_iff_diamondMinus : Diamond ↔ DiamondMinus := by
  constructor
  · rintro ⟨A, hAsub, hAguess⟩
    refine ⟨fun α _ => A α, fun α hα _ => hAsub α hα, fun X hX C hC => ?_⟩
    rcases hAguess X hX C hC with ⟨α, hαC, hαlt, hαeq⟩
    exact ⟨α, hαC, hαlt, 0, hαeq⟩
  · rintro ⟨B, _, hBguess⟩
    -- Construct a bijection `π : Set.Iio omega1 × ULift ℕ ≃ Set.Iio omega1`
    have hmk : Cardinal.mk (Set.Iio omega1 × ULift.{1, 0} ℕ) = Cardinal.mk (Set.Iio omega1) := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_Iio_omega1,
        Cardinal.mk_uLift, Cardinal.mk_nat, ← Cardinal.lift_mul]
      congr 1
      exact Cardinal.mul_eq_left aleph0_le_aleph1 aleph0_le_aleph1 (ne_of_gt Cardinal.aleph0_pos)
    let π0 : Set.Iio omega1 × ULift.{1, 0} ℕ ≃ Set.Iio omega1 := Classical.choice (Cardinal.eq.mp hmk)
    let π : Set.Iio omega1 × ℕ ≃ Set.Iio omega1 :=
      (Equiv.prodCongr (Equiv.refl _) Equiv.ulift.symm).trans π0
    let pairFn : ℕ → Ordinal.{0} → Ordinal.{0} := fun n ξ =>
      if h : ξ < omega1 then (π (⟨ξ, h⟩, n)).1 else 0
    have hpair_lt : ∀ (n : ℕ) (ξ : Ordinal.{0}), ξ < omega1 → pairFn n ξ < omega1 := by
      intro n ξ hξ
      simp only [pairFn, dif_pos hξ]
      exact (π (⟨ξ, hξ⟩, n)).2
    let Cπ : Set Ordinal.{0} := ⋂ n : ℕ, { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, pairFn n ξ < α }
    have hCπ : IsClub Cπ := club_iInter _ fun n => club_of_closed_under_fn (pairFn n) (hpair_lt n)
    -- Diagonal candidate sequences `A n α := { ξ < α | pairFn n ξ ∈ B α n }`
    let A : ℕ → Ordinal.{0} → Set Ordinal.{0} := fun n α =>
      { ξ : Ordinal.{0} | ξ < α ∧ pairFn n ξ ∈ B α n }
    by_contra hnoD
    have hnot : ∀ n : ℕ, ¬ ∀ X : Set Ordinal.{0}, X ⊆ Set.Iio omega1 →
        IsStationary { α : Ordinal.{0} | α < omega1 ∧ X ∩ Set.Iio α = A n α } := by
      intro n hgood
      exact hnoD ⟨A n, fun α _ _ hξ => hξ.1, hgood⟩
    -- Choose counterexample `(X n, C n)` for each `n : ℕ`
    have hbad : ∀ n : ℕ, ∃ X : Set Ordinal.{0}, X ⊆ Set.Iio omega1 ∧
        ∃ C : Set Ordinal.{0}, IsClub C ∧
          ∀ α ∈ C, α < omega1 → X ∩ Set.Iio α ≠ A n α := by
      intro n
      have h1 := hnot n
      push Not at h1
      rcases h1 with ⟨X, hX, hnotStat⟩
      unfold IsStationary at hnotStat
      push Not at hnotStat
      rcases hnotStat with ⟨C, hC, hdisj⟩
      exact ⟨X, hX, C, hC, fun α hαC hαlt heq => hdisj α hαC ⟨hαlt, heq⟩⟩
    let X : ℕ → Set Ordinal.{0} := fun n => Classical.choose (hbad n)
    have hXsub : ∀ n : ℕ, X n ⊆ Set.Iio omega1 := fun n => (Classical.choose_spec (hbad n)).1
    let C : ℕ → Set Ordinal.{0} := fun n => Classical.choose (Classical.choose_spec (hbad n)).2
    have hCclub : ∀ n : ℕ, IsClub (C n) :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hbad n)).2).1
    have hCmiss : ∀ (n : ℕ) (α : Ordinal.{0}), α ∈ C n → α < omega1 → X n ∩ Set.Iio α ≠ A n α :=
      fun n => (Classical.choose_spec (Classical.choose_spec (hbad n)).2).2
    -- Combine all `X n` into a single `Xall ⊆ Iio omega1` via `π`
    let Xall : Set Ordinal.{0} :=
      { y : Ordinal.{0} | ∃ (n : ℕ) (ξ : Ordinal.{0}), ξ ∈ X n ∧ y = pairFn n ξ }
    have hXall_sub : Xall ⊆ Set.Iio omega1 := by
      rintro y ⟨n, ξ, hξ, rfl⟩
      exact hpair_lt n ξ (hXsub n hξ)
    have hCall : IsClub ((⋂ n : ℕ, C n) ∩ Cπ) := club_inter (club_iInter C hCclub) hCπ
    rcases hBguess Xall hXall_sub _ hCall with ⟨α, ⟨hαC, hαπ⟩, hαlt, m, hαeq⟩
    have hαCm : α ∈ C m := Set.mem_iInter.mp hαC m
    have hαπm : ∀ ξ < α, pairFn m ξ < α := (Set.mem_iInter.mp hαπ m).2
    apply hCmiss m α hαCm hαlt
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_Iio, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hξXm, hξα⟩
      refine ⟨hξα, ?_⟩
      rw [← hαeq]
      exact ⟨⟨m, ξ, hξXm, rfl⟩, hαπm ξ hξα⟩
    · rintro ⟨hξα, hpairB⟩
      rw [← hαeq] at hpairB
      rcases hpairB.1 with ⟨n, ξ', hξ'Xn, hpeq⟩
      have hξlt : ξ < omega1 := lt_trans hξα hαlt
      have hξ'lt : ξ' < omega1 := hXsub n hξ'Xn
      simp only [pairFn, dif_pos hξlt, dif_pos hξ'lt] at hpeq
      have hsub_eq : π (⟨ξ, hξlt⟩, m) = π (⟨ξ', hξ'lt⟩, n) := Subtype.ext hpeq
      have hpair_eq := π.injective hsub_eq
      have hnm : m = n := congrArg Prod.snd hpair_eq
      have hξeq : ξ = ξ' := congrArg (fun p => p.1.1) hpair_eq
      subst hnm; subst hξeq
      exact ⟨hξ'Xn, hξα⟩

end KunenEquivalence

/-!
## Section 5: Function-Guessing Equivalence (`◇ ↔ DiamondFunc`)
-/

section FunctionDiamond

private theorem diamond_iff_diamondFunc : Diamond ↔ DiamondFunc := by
  constructor
  · rintro ⟨A, _, hAguess⟩
    -- Construct a bijection `ρ : Set.Iio omega1 × Set.Iio omega1 ≃ Set.Iio omega1`
    have hmk : Cardinal.mk (Set.Iio omega1 × Set.Iio omega1) = Cardinal.mk (Set.Iio omega1) := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, mk_Iio_omega1, ← Cardinal.lift_mul]
      congr 1
      exact Cardinal.mul_eq_self aleph0_le_aleph1
    let ρ : Set.Iio omega1 × Set.Iio omega1 ≃ Set.Iio omega1 := Classical.choice (Cardinal.eq.mp hmk)
    -- Club of ordinals closed under `ρ` (using `Iio (succ γ)` so `ξ, η ≤ γ` are included)
    let boundρ : Ordinal.{0} → Ordinal.{0} := fun γ =>
      if hγ : γ < omega1 then
        iSup fun p : Set.Iio (Order.succ γ) × Set.Iio (Order.succ γ) =>
          Order.succ (ρ (⟨p.1.1, lt_trans p.1.2 (succ_lt_omega1 hγ)⟩,
            ⟨p.2.1, lt_trans p.2.2 (succ_lt_omega1 hγ)⟩)).1
      else 0
    have hboundρ_lt : ∀ γ < omega1, boundρ γ < omega1 := by
      intro γ hγ
      simp only [boundρ, dif_pos hγ]
      have hsγ : Order.succ γ < omega1 := succ_lt_omega1 hγ
      have hmk_prod : Cardinal.mk (Set.Iio (Order.succ γ) × Set.Iio (Order.succ γ)) <
          Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
        rw [Cardinal.mk_prod, Cardinal.lift_id]
        have hlt1 := mk_Iio_lt_aleph1 hsγ
        rw [Cardinal.mk_Iio_ordinal] at hlt1 ⊢
        rw [← Cardinal.lift_mul, Cardinal.lift_lt]
        exact Cardinal.mul_lt_of_lt aleph0_le_aleph1 (Cardinal.lift_lt.mp hlt1)
          (Cardinal.lift_lt.mp hlt1)
      exact iSup_small_lt_omega1 hmk_prod _ fun p =>
        succ_lt_omega1 (ρ (⟨p.1.1, lt_trans p.1.2 hsγ⟩, ⟨p.2.1, lt_trans p.2.2 hsγ⟩)).2
    let Cρ : Set Ordinal.{0} := { α : Ordinal.{0} | α < omega1 ∧ ∀ γ < α, boundρ γ < α }
    have hCρ : IsClub Cρ := club_of_closed_under_fn boundρ hboundρ_lt
    -- Candidate function-guessing sequence `G α ξ`
    let G : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := fun α ξ =>
      if h : ∃ (hξ : ξ < omega1) (η : Set.Iio omega1), (ρ (⟨ξ, hξ⟩, η)).1 ∈ A α then
        (Classical.choose (Classical.choose_spec h)).1
      else 0
    refine ⟨G, fun f hf C hC => ?_⟩
    let X : Set Ordinal.{0} :=
      { y : Ordinal.{0} | ∃ (ξ : Ordinal.{0}) (hξ : ξ < omega1),
          y = (ρ (⟨ξ, hξ⟩, ⟨f ξ, hf ξ hξ⟩)).1 }
    have hXsub : X ⊆ Set.Iio omega1 := by
      rintro y ⟨ξ, hξ, rfl⟩
      exact (ρ (⟨ξ, hξ⟩, ⟨f ξ, hf ξ hξ⟩)).2
    let Cf : Set Ordinal.{0} := { α : Ordinal.{0} | α < omega1 ∧ ∀ ξ < α, f ξ < α }
    have hCf : IsClub Cf := club_of_closed_under_fn f hf
    have hCall : IsClub (C ∩ (Cf ∩ Cρ)) := club_inter hC (club_inter hCf hCρ)
    rcases hAguess X hXsub _ hCall with ⟨α, ⟨hαC, hαf, hαρ⟩, hαlt, hαeq⟩
    refine ⟨α, hαC, hαlt, fun ξ hξα => ?_⟩
    have hξlt : ξ < omega1 := lt_trans hξα hαlt
    have hfξ_lt_α : f ξ < α := hαf.2 ξ hξα
    have hpair_lt_α : (ρ (⟨ξ, hξlt⟩, ⟨f ξ, hf ξ hξlt⟩)).1 < α := by
      let γ : Ordinal.{0} := max ξ (f ξ)
      have hγα : γ < α := max_lt hξα hfξ_lt_α
      have hγlt : γ < omega1 := lt_trans hγα hαlt
      have hbound : boundρ γ < α := hαρ.2 γ hγα
      simp only [boundρ, dif_pos hγlt] at hbound
      have hξs : ξ < Order.succ γ := lt_of_le_of_lt (le_max_left ξ (f ξ)) (Order.lt_succ γ)
      have hfξs : f ξ < Order.succ γ := lt_of_le_of_lt (le_max_right ξ (f ξ)) (Order.lt_succ γ)
      have hbdd := bddAbove_of_lt_omega1
        (fun p : Set.Iio (Order.succ γ) × Set.Iio (Order.succ γ) =>
          Order.succ (ρ (⟨p.1.1, lt_trans p.1.2 (succ_lt_omega1 hγlt)⟩,
            ⟨p.2.1, lt_trans p.2.2 (succ_lt_omega1 hγlt)⟩)).1)
        (fun p => succ_lt_omega1 (ρ (⟨p.1.1, lt_trans p.1.2 (succ_lt_omega1 hγlt)⟩,
          ⟨p.2.1, lt_trans p.2.2 (succ_lt_omega1 hγlt)⟩)).2)
      have hle_sup := le_ciSup hbdd (⟨ξ, hξs⟩, ⟨f ξ, hfξs⟩)
      exact lt_of_lt_of_le (Order.lt_succ _) (le_trans hle_sup (le_of_lt hbound))
    have hmemA : (ρ (⟨ξ, hξlt⟩, ⟨f ξ, hf ξ hξlt⟩)).1 ∈ A α := by
      rw [← hαeq]
      exact ⟨⟨ξ, hξlt, rfl⟩, hpair_lt_α⟩
    have hex : ∃ (hξ' : ξ < omega1) (η : Set.Iio omega1), (ρ (⟨ξ, hξ'⟩, η)).1 ∈ A α :=
      ⟨hξlt, ⟨f ξ, hf ξ hξlt⟩, hmemA⟩
    simp only [G, dif_pos hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hmemX : (ρ (⟨ξ, Classical.choose hex⟩, Classical.choose (Classical.choose_spec hex))).1 ∈ X :=
      ((Set.ext_iff.mp hαeq _).mpr hspec).1
    rcases hmemX with ⟨ξ', hξ'lt, hpeq⟩
    have hsub_eq := Subtype.ext hpeq
    have hpair_eq := ρ.injective hsub_eq
    have hξeq : ξ = ξ' := congrArg (fun p => p.1.1) hpair_eq
    have hηeq : (Classical.choose (Classical.choose_spec hex)).1 = f ξ' :=
      congrArg (fun p => p.2.1) hpair_eq
    rw [hηeq, hξeq]
  · rintro ⟨G, hGguess⟩
    let A : Ordinal.{0} → Set Ordinal.{0} := fun α =>
      { ξ : Ordinal.{0} | ξ < α ∧ G α ξ = 1 }
    refine ⟨A, fun α _ _ hξ => hξ.1, fun X _ C hC => ?_⟩
    let f : Ordinal.{0} → Ordinal.{0} := fun ξ => if ξ ∈ X then 1 else 0
    have h1lt : (1 : Ordinal.{0}) < omega1 :=
      lt_trans (by simp : (1 : Ordinal.{0}) < Ordinal.omega0) omega0_lt_omega1
    have hf : ∀ ξ < omega1, f ξ < omega1 := by
      intro ξ _
      by_cases hξ : ξ ∈ X
      · simp only [f, if_pos hξ]; exact h1lt
      · simp only [f, if_neg hξ]; exact lt_trans zero_lt_one h1lt
    rcases hGguess f hf C hC with ⟨α, hαC, hαlt, hαeq⟩
    refine ⟨α, hαC, hαlt, ?_⟩
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_Iio, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hξX, hξα⟩
      refine ⟨hξα, ?_⟩
      rw [← hαeq ξ hξα]
      simp only [f, if_pos hξX]
    · rintro ⟨hξα, hG1⟩
      refine ⟨?_, hξα⟩
      rw [← hαeq ξ hξα] at hG1
      by_contra hnotX
      simp only [f, if_neg hnotX] at hG1
      exact zero_ne_one hG1

end FunctionDiamond

end MO353331Proof

/-- Main solution theorem matching `OMA.S_mo_353331.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_353331.main :=
  ⟨MO353331Proof.tail_isClub,
   MO353331Proof.club_iInter,
   MO353331Proof.diamond_implies_CH,
   MO353331Proof.diamond_iff_diamondMinus,
   MO353331Proof.diamond_iff_diamondFunc⟩
