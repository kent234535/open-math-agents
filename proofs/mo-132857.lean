import OMAStatements.S_mo_132857

namespace OMA.P_mo_132857

open OMA.S_mo_132857

/-! ### Section 0: Lightweight Finset Sum Helpers -/

private theorem sum_comm_fin {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β → ℤ) :
    ∑ a ∈ s, ∑ b ∈ t, f a b = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.sum_const_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

private theorem sum_fin_one {M : Type*} [AddCommMonoid M] (f : Fin 1 → M) :
    ∑ j : Fin 1, f j = f 0 := by
  rw [Finset.sum_eq_single (0 : Fin 1)]
  · intro j _ hj
    exact absurd (Fin.ext (Nat.lt_one_iff.mp j.isLt)) hj
  · intro hmem; exact absurd (Finset.mem_univ 0) hmem

private theorem sum_fin_two {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ j : Fin 2, f j = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

/-! ### Section 1: Part 1 — Correspondence Composition Associativity & Diagonal Identity -/

private theorem corrComp_assoc {d₁ d₂ d₃ d₄ : ℕ} {s₁ s₂ s₃ : ℤ}
    (γ : Corr d₃ d₄ s₃) (β : Corr d₂ d₃ s₂) (α : Corr d₁ d₂ s₁)
    (i : Fin (d₁ + 1)) (m : Fin (d₄ + 1)) :
    (corrComp (corrComp γ β) α).coeff i m = (corrComp γ (corrComp β α)).coeff i m := by
  simp only [corrComp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sum_comm_fin Finset.univ Finset.univ
    (fun j k => α.coeff i j * (β.coeff j.rev k * γ.coeff k.rev m))

private theorem corrComp_diag_left {d₁ d₂ : ℕ} {s : ℤ} (α : Corr d₁ d₂ s)
    (i : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    (corrComp (diagCorr d₂) α).coeff i l = α.coeff i l := by
  change ∑ j : Fin (d₂ + 1), α.coeff i j * (diagCorr d₂).coeff j.rev l = α.coeff i l
  rw [Finset.sum_eq_single l]
  · simp only [diagCorr, Fin.val_rev]
    have hl : (d₂ + 1 - ((l : ℕ) + 1)) + (l : ℕ) = d₂ := by omega
    simp only [hl, ↓reduceIte, mul_one]
  · intro j _ hjl
    have hne : (j.rev : ℕ) + (l : ℕ) ≠ d₂ := by
      intro heq
      apply hjl
      ext
      simp only [Fin.val_rev] at heq
      omega
    simp only [diagCorr, hne, ↓reduceIte, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

private theorem corrComp_diag_right {d₁ d₂ : ℕ} {s : ℤ} (α : Corr d₁ d₂ s)
    (i : Fin (d₁ + 1)) (l : Fin (d₂ + 1)) :
    (corrComp α (diagCorr d₁)).coeff i l = α.coeff i l := by
  change ∑ j : Fin (d₁ + 1), (diagCorr d₁).coeff i j * α.coeff j.rev l = α.coeff i l
  rw [Finset.sum_eq_single i.rev]
  · simp only [diagCorr, Fin.rev_rev, Fin.val_rev]
    have hi : (i : ℕ) + (d₁ + 1 - ((i : ℕ) + 1)) = d₁ := by omega
    simp only [hi, ↓reduceIte, one_mul]
  · intro j _ hji
    have hne : (i : ℕ) + (j : ℕ) ≠ d₁ := by
      intro heq
      apply hji
      ext
      simp only [Fin.val_rev]
      omega
    simp only [diagCorr, hne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ i.rev) hmem

/-! ### Section 2: Part 2 — Chow–Künneth Orthogonal Idempotent Decomposition -/

private theorem projCorr_orth (d : ℕ) (r s : Fin (d + 1)) (hrs : r ≠ s) :
    (corrComp (projCorr d r) (projCorr d s)).coeff = (zeroCorr d d 0).coeff := by
  funext i l
  change ∑ j : Fin (d + 1), (projCorr d s).coeff i j * (projCorr d r).coeff j.rev l = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hjs : j = s.rev
  · subst hjs
    have hne : ¬ (s.rev.rev = r ∧ l = r.rev) := by
      rintro ⟨h1, _⟩
      rw [Fin.rev_rev] at h1
      exact hrs h1.symm
    simp only [projCorr, hne, ↓reduceIte, mul_zero]
  · simp only [projCorr, hjs, and_false, ↓reduceIte, zero_mul]

private theorem projCorr_sum (d : ℕ) (i j : Fin (d + 1)) :
    ∑ r : Fin (d + 1), (projCorr d r).coeff i j = (diagCorr d).coeff i j := by
  rw [Finset.sum_eq_single i]
  · simp only [projCorr, diagCorr, true_and]
    by_cases hj : j = i.rev
    · subst hj
      have hij : (i : ℕ) + (i.rev : ℕ) = d := by simp only [Fin.val_rev]; omega
      simp only [hij, ↓reduceIte]
    · have hij : (i : ℕ) + (j : ℕ) ≠ d := by
        intro heq
        apply hj
        ext
        simp only [Fin.val_rev]
        omega
      simp only [hj, hij, ↓reduceIte]
  · intro r _ hri
    have hne : i ≠ r := hri.symm
    simp only [projCorr, hne, false_and, ↓reduceIte]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private theorem projCorr_P1_sum (i j : Fin 2) :
    (addCorr (projCorr 1 ⟨1, by omega⟩) (projCorr 1 ⟨0, by omega⟩)).coeff i j =
      (diagCorr 1).coeff i j := by
  have h := projCorr_sum 1 i j
  rw [sum_fin_two, add_comm] at h
  exact h

/-! ### Section 3: Part 3 — Explicit Motive Isomorphisms $(\mathbb{P}^d, p_{d,r}, 0) \cong (\mathrm{Spec}(k), \mathrm{id}, -(d-r))$ -/

private def summandToPointCorr (d : ℕ) (r : Fin (d + 1)) :
    Corr d 0 (-((d : ℤ) - (r : ℤ)) - 0) where
  coeff i _ := if i = r then 1 else 0
  support i j hij := by
    have hj : (j : ℕ) = 0 := Nat.lt_one_iff.mp j.isLt
    have hne : i ≠ r := by
      intro heq
      subst heq
      apply hij
      omega
    simp only [hne, ↓reduceIte]

private def pointToSummandCorr (d : ℕ) (r : Fin (d + 1)) :
    Corr 0 d (0 - -((d : ℤ) - (r : ℤ))) where
  coeff _ j := if j = r.rev then 1 else 0
  support i j hij := by
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
    have hne : j ≠ r.rev := by
      intro heq
      subst heq
      apply hij
      have hrev : (r.rev : ℕ) = d - (r : ℕ) := by simp only [Fin.val_rev]; omega
      omega
    simp only [hne, ↓reduceIte]

private theorem summand_iso_point (d : ℕ) (r : Fin (d + 1)) :
    Nonempty (MotiveIso (summandMotive d r) (pointMotive (-((d : ℤ) - (r : ℤ))))) := by
  refine ⟨{
    hom := {
      cor := summandToPointCorr d r
      comp_left := by
        funext i l
        exact corrComp_diag_left (summandToPointCorr d r) i l
      comp_right := by
        funext i l
        change ∑ j : Fin (d + 1), (projCorr d r).coeff i j * (summandToPointCorr d r).coeff j.rev l =
          (summandToPointCorr d r).coeff i l
        rw [Finset.sum_eq_single r.rev]
        · dsimp only [summandMotive] at i
          simp only [projCorr, summandToPointCorr, Fin.rev_rev, ↓reduceIte, mul_one]
          by_cases hi : i = r <;> simp [hi]
        · intro j _ hjr
          simp only [projCorr, hjr, and_false, ↓reduceIte, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ r.rev) hmem
    }
    inv := {
      cor := pointToSummandCorr d r
      comp_left := by
        funext i l
        change ∑ j : Fin (d + 1), (pointToSummandCorr d r).coeff i j * (projCorr d r).coeff j.rev l =
          (pointToSummandCorr d r).coeff i l
        rw [Finset.sum_eq_single r.rev]
        · dsimp only [summandMotive] at l
          simp only [pointToSummandCorr, projCorr, Fin.rev_rev, ↓reduceIte, one_mul]
          by_cases hl : l = r.rev <;> simp [hl]
        · intro j _ hjr
          simp only [pointToSummandCorr, hjr, ↓reduceIte, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ r.rev) hmem
      comp_right := by
        funext i l
        exact corrComp_diag_right (pointToSummandCorr d r) i l
    }
    hom_inv := by
      funext i l
      have hi : i = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      have hl : l = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp l.isLt)
      subst hi; subst hl
      change ∑ j : Fin (d + 1), (pointToSummandCorr d r).coeff 0 j *
        (summandToPointCorr d r).coeff j.rev 0 = (diagCorr 0).coeff 0 0
      rw [Finset.sum_eq_single r.rev]
      · simp only [pointToSummandCorr, summandToPointCorr, diagCorr, Fin.rev_rev, Fin.val_zero,
          add_zero, ↓reduceIte, mul_one]
      · intro j _ hjr
        simp only [pointToSummandCorr, hjr, ↓reduceIte, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ r.rev) hmem
    inv_hom := by
      funext i l
      change ∑ j : Fin 1, (summandToPointCorr d r).coeff i j *
        (pointToSummandCorr d r).coeff j.rev l = (projCorr d r).coeff i l
      rw [sum_fin_one]
      dsimp only [summandMotive] at i l
      simp only [summandToPointCorr, pointToSummandCorr, projCorr]
      by_cases hi : i = r <;> by_cases hl : l = r.rev <;> simp [hi, hl]
  }⟩

/-! ### Section 4: Part 4 — Virtual Lefschetz Motive & $K_0$ Motivic Realization -/

private theorem virtual_lefschetz_realization {K_var K_mot : Type}
    [CommRing K_var] [CommRing K_mot]
    (cl : ProjChowMotive → K_mot)
    (hiso : ∀ {M N : ProjChowMotive}, Nonempty (MotiveIso M N) → cl M = cl N)
    (hdecomp : ∀ d : ℕ, cl (projSpaceMotive d) = ∑ r : Fin (d + 1), cl (summandMotive d r))
    (htwist_zero : cl (pointMotive 0) = 1)
    (htwist_add : ∀ m n : ℤ, cl (pointMotive (m + n)) = cl (pointMotive m) * cl (pointMotive n))
    (χ : K_var →+* K_mot) (L P₁ : K_var)
    (hcut : P₁ = 1 + L)
    (hP1_map : χ P₁ = cl (projSpaceMotive 1)) :
    χ L = cl (pointMotive (-1)) ∧
    (∀ d : ℕ, χ (L ^ d) = cl (pointMotive (-(d : ℤ))) ∧
      cl (projSpaceMotive d) = ∑ r : Fin (d + 1), (χ L) ^ (r : ℕ)) ∧
    χ L * cl (pointMotive 1) = 1 := by
  have hP1 : cl (projSpaceMotive 1) = 1 + cl (pointMotive (-1)) := by
    rw [hdecomp 1, sum_fin_two]
    have h0 : cl (summandMotive 1 0) = cl (pointMotive (-1)) := by
      have := hiso (summand_iso_point 1 0)
      simpa only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero] using this
    have h1 : cl (summandMotive 1 1) = 1 := by
      have := hiso (summand_iso_point 1 1)
      have hval : ((1 : Fin 2) : ℕ) = 1 := rfl
      rw [hval, Nat.cast_one, sub_self, neg_zero, htwist_zero] at this
      exact this
    rw [h0, h1, add_comm]
  have hL : χ L = cl (pointMotive (-1)) := by
    have h1 : 1 + χ L = 1 + cl (pointMotive (-1)) := by
      calc 1 + χ L
          = χ 1 + χ L := by rw [map_one]
        _ = χ (1 + L) := (map_add χ 1 L).symm
        _ = χ P₁ := by rw [← hcut]
        _ = cl (projSpaceMotive 1) := hP1_map
        _ = 1 + cl (pointMotive (-1)) := hP1
    exact add_left_cancel h1
  have hpow : ∀ n : ℕ, χ (L ^ n) = cl (pointMotive (-(n : ℤ))) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, map_one, Nat.cast_zero, neg_zero, htwist_zero]
    | succ k ih =>
      rw [pow_succ, map_mul, ih, hL, ← htwist_add]
      have harg : -(k : ℤ) + -1 = -((k + 1 : ℕ) : ℤ) := by rw [Nat.cast_succ]; omega
      rw [harg]
  have hPd : ∀ d : ℕ, cl (projSpaceMotive d) = ∑ r : Fin (d + 1), (χ L) ^ (r : ℕ) := by
    intro d
    rw [hdecomp d]
    have hsum1 : ∑ r : Fin (d + 1), cl (summandMotive d r) =
        ∑ r : Fin (d + 1), (χ L) ^ (r.rev : ℕ) := by
      apply Finset.sum_congr rfl
      intro r _
      have hr := hiso (summand_iso_point d r)
      have hrev : -((d : ℤ) - (r : ℤ)) = -((r.rev : ℕ) : ℤ) := by
        have hnat : (r.rev : ℕ) = d - (r : ℕ) := by
          have := r.isLt
          simp only [Fin.val_rev]
          omega
        have hle : (r : ℕ) ≤ d := Nat.lt_succ_iff.mp r.isLt
        rw [hnat, Nat.cast_sub hle]
      rw [hr, hrev, ← hpow (r.rev : ℕ), map_pow]
    rw [hsum1]
    exact Fintype.sum_equiv Fin.revPerm (fun r : Fin (d + 1) => (χ L) ^ (r.rev : ℕ))
      (fun r : Fin (d + 1) => (χ L) ^ (r : ℕ)) (fun _ => rfl)
  have hinv : χ L * cl (pointMotive 1) = 1 := by
    rw [hL, ← htwist_add]
    have hzero : (-1 : ℤ) + 1 = 0 := by omega
    rw [hzero, htwist_zero]
  exact ⟨hL, fun d => ⟨hpow d, hPd d⟩, hinv⟩

end OMA.P_mo_132857

open OMA.S_mo_132857 in
theorem OMA.solution : type_of% @OMA.S_mo_132857.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ d₃ d₄ s₁ s₂ s₃ γ β α i m
    exact OMA.P_mo_132857.corrComp_assoc γ β α i m
  · intro d₁ d₂ s α i l
    exact ⟨OMA.P_mo_132857.corrComp_diag_left α i l, OMA.P_mo_132857.corrComp_diag_right α i l⟩
  · intro d r s hrs
    exact OMA.P_mo_132857.projCorr_orth d r s hrs
  · intro d i j
    exact OMA.P_mo_132857.projCorr_sum d i j
  · intro i j
    exact OMA.P_mo_132857.projCorr_P1_sum i j
  · intro d r
    exact OMA.P_mo_132857.summand_iso_point d r
  · intro K_var K_mot _ _ cl hiso hdecomp htwist_zero htwist_add χ L P₁ hcut hP1_map
    exact OMA.P_mo_132857.virtual_lefschetz_realization cl hiso hdecomp htwist_zero htwist_add
      χ L P₁ hcut hP1_map
