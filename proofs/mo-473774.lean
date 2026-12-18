import OMAStatements.S_mo_473774
import Mathlib.Tactic.Ring

/-!
# Proof of MathOverflow 473774: The Discriminant of a Holomorphic Vector Bundle

Complete first-principles proof of all four parts of `OMA.S_mo_473774.main`.
-/

namespace OMA.S_mo_473774

/-! ## Part 1: Splitting-Principle and Endomorphism Chern Class Identities -/

private theorem two_mul_chern2 {R : Type} [CommRing R] :
    ∀ {r : ℕ} (x : Fin r → R), 2 * chern2 x = (chern1 x) ^ 2 - powerSum2 x := by
  intro r
  induction r with
  | zero =>
    intro x
    simp [chern2, chern1, powerSum2]
  | succ r ih =>
    intro x
    let x' : Fin r → R := fun i => x i.castSucc
    have hc1 : chern1 x = chern1 x' + x (Fin.last r) := by
      simp [chern1, Fin.sum_univ_castSucc, x']
    have hp2 : powerSum2 x = powerSum2 x' + x (Fin.last r) ^ 2 := by
      simp [powerSum2, Fin.sum_univ_castSucc, x']
    have hc2 : chern2 x = chern2 x' + chern1 x' * x (Fin.last r) := by
      unfold chern2
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (r + 1), if Fin.last r < j then x (Fin.last r) * x j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hnot : ¬ Fin.last r < j := not_lt.mpr (Fin.le_last j)
        simp [hnot]
      rw [hlast, add_zero]
      have hinner : ∀ i : Fin r,
          (∑ j : Fin (r + 1), if i.castSucc < j then x i.castSucc * x j else 0) =
            (∑ j : Fin r, if i < j then x' i * x' j else 0) + x' i * x (Fin.last r) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        have hlt : i.castSucc < Fin.last r := Fin.castSucc_lt_last i
        simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff, x']
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      rfl
    rw [hc2, hc1, hp2]
    have h := ih x'
    calc 2 * (chern2 x' + chern1 x' * x (Fin.last r))
        = 2 * chern2 x' + 2 * chern1 x' * x (Fin.last r) := by ring
      _ = ((chern1 x') ^ 2 - powerSum2 x') + 2 * chern1 x' * x (Fin.last r) := by rw [h]
      _ = (chern1 x' + x (Fin.last r)) ^ 2 - (powerSum2 x' + x (Fin.last r) ^ 2) := by ring

private theorem bogomolovDisc_eq_chern1_sq_sub_powerSum2 {R : Type} [CommRing R] {r : ℕ}
    (x : Fin r → R) :
    bogomolovDisc r (chern1 x) (chern2 x) = (chern1 x) ^ 2 - (r : R) * powerSum2 x := by
  unfold bogomolovDisc
  have h := two_mul_chern2 x
  calc 2 * (r : R) * chern2 x - ((r : R) - 1) * (chern1 x) ^ 2
      = (r : R) * (2 * chern2 x) - ((r : R) - 1) * (chern1 x) ^ 2 := by ring
    _ = (r : R) * ((chern1 x) ^ 2 - powerSum2 x) - ((r : R) - 1) * (chern1 x) ^ 2 := by rw [h]
    _ = (chern1 x) ^ 2 - (r : R) * powerSum2 x := by ring

private theorem sum_lt_sq_diff {R : Type} [CommRing R] :
    ∀ {r : ℕ} (x : Fin r → R),
      (∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) =
        (r : R) * powerSum2 x - (chern1 x) ^ 2 := by
  intro r
  induction r with
  | zero =>
    intro x
    simp [powerSum2, chern1]
  | succ r ih =>
    intro x
    let x' : Fin r → R := fun i => x i.castSucc
    have hc1 : chern1 x = chern1 x' + x (Fin.last r) := by
      simp [chern1, Fin.sum_univ_castSucc, x']
    have hp2 : powerSum2 x = powerSum2 x' + x (Fin.last r) ^ 2 := by
      simp [powerSum2, Fin.sum_univ_castSucc, x']
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (r + 1), if Fin.last r < j then (x (Fin.last r) - x j) ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hnot : ¬ Fin.last r < j := not_lt.mpr (Fin.le_last j)
      simp [hnot]
    rw [hlast, add_zero]
    have hinner : ∀ i : Fin r,
        (∑ j : Fin (r + 1), if i.castSucc < j then (x i.castSucc - x j) ^ 2 else 0) =
          (∑ j : Fin r, if i < j then (x' i - x' j) ^ 2 else 0) + (x' i - x (Fin.last r)) ^ 2 := by
      intro i
      rw [Fin.sum_univ_castSucc]
      have hlt : i.castSucc < Fin.last r := Fin.castSucc_lt_last i
      simp only [hlt, ↓reduceIte, Fin.castSucc_lt_castSucc_iff, x']
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, ih x']
    have hexp : (∑ i : Fin r, (x' i - x (Fin.last r)) ^ 2) =
        powerSum2 x' - 2 * chern1 x' * x (Fin.last r) + (r : R) * x (Fin.last r) ^ 2 := by
      have h1 : ∀ i : Fin r, (x' i - x (Fin.last r)) ^ 2 =
          x' i ^ 2 + (-(2 * x (Fin.last r)) * x' i + x (Fin.last r) ^ 2) := fun i => by ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold powerSum2 chern1
      ring
    rw [hexp, hc1, hp2, Nat.cast_succ]
    ring

private theorem endChern1_eq_zero {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    endChern1 x = 0 := by
  unfold endChern1 endRoots
  rw [Fintype.sum_prod_type]
  have h1 : (∑ i : Fin r, ∑ j : Fin r, (x i - x j)) =
      (∑ i : Fin r, ((r : R) * x i - ∑ j : Fin r, x j)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private def lexLt {r : ℕ} (p q : Fin r × Fin r) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private instance {r : ℕ} (p q : Fin r × Fin r) : Decidable (lexLt p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

private theorem lexLt_trichotomy {r : ℕ} (p q : Fin r × Fin r) (hne : p ≠ q) :
    (lexLt p q ∧ ¬ lexLt q p) ∨ (¬ lexLt p q ∧ lexLt q p) := by
  unfold lexLt
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
  · left
    refine ⟨Or.inl h1, ?_⟩
    rintro (h2 | ⟨h2, _⟩)
    · exact lt_asymm h1 h2
    · exact ne_of_lt h1 h2.symm
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · left
      refine ⟨Or.inr ⟨h1, h2⟩, ?_⟩
      rintro (h3 | ⟨_, h3⟩)
      · exact lt_irrefl _ (h1 ▸ h3)
      · exact lt_asymm h2 h3
    · exact False.elim (hne (Prod.ext h1 h2))
    · right
      refine ⟨?_, Or.inr ⟨h1.symm, h2⟩⟩
      rintro (h3 | ⟨_, h3⟩)
      · exact lt_irrefl _ (h1.symm ▸ h3)
      · exact lt_asymm h2 h3
  · right
    refine ⟨?_, Or.inl h1⟩
    rintro (h2 | ⟨h2, _⟩)
    · exact lt_asymm h1 h2
    · exact ne_of_lt h1 h2.symm

private theorem lexLt_irrefl {r : ℕ} (p : Fin r × Fin r) : ¬ lexLt p p := by
  unfold lexLt
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem endChern2_eq_neg_sum_sq_diff {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    endChern2 x = -(∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) := by
  let e : Fin r × Fin r → R := endRoots x
  let sw : Fin r × Fin r → Fin r × Fin r := fun p => (p.2, p.1)
  have he_diag : ∀ p : Fin r × Fin r, p.1 = p.2 → e p = 0 := fun p h => by
    simp [e, endRoots, h]
  have he_sw : ∀ p : Fin r × Fin r, e (sw p) = -e p := fun p => by
    simp [e, sw, endRoots]
  -- Split endChern2 into q = sw p and q ≠ sw p
  have hsplit : endChern2 x =
      (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
        if lexLt p q ∧ q = sw p then e p * e q else 0) +
      (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
        if lexLt p q ∧ q ≠ sw p then e p * e q else 0) := by
    unfold endChern2
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h1 : lexLt p q <;> by_cases h2 : q = sw p <;> simp [lexLt, h2, e]
  -- Part A: q = sw p gives -∑_{i < j} (x i - x j)^2
  have hpartA : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
      if lexLt p q ∧ q = sw p then e p * e q else 0) =
      -(∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) := by
    have hinner : ∀ p : Fin r × Fin r,
        (∑ q : Fin r × Fin r, if lexLt p q ∧ q = sw p then e p * e q else 0) =
          if p.1 < p.2 then -((x p.1 - x p.2) ^ 2) else 0 := by
      intro p
      have hcongr : (∑ q : Fin r × Fin r, if lexLt p q ∧ q = sw p then e p * e q else 0) =
          ∑ q : Fin r × Fin r, if q = sw p then (if lexLt p (sw p) then e p * e (sw p) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : q = sw p
        · subst hq; simp
        · simp [hq]
      rw [hcongr, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hlex : lexLt p (sw p) ↔ p.1 < p.2 := by
        unfold lexLt
        simp only [sw]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact h
          · exact False.elim (lt_irrefl _ (h1 ▸ h2))
        · intro h; exact Or.inl h
      by_cases hlt : p.1 < p.2
      · rw [if_pos (hlex.mpr hlt), if_pos hlt]
        simp only [e, sw, endRoots]
        ring
      · rw [if_neg (mt hlex.mp hlt), if_neg hlt]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  -- Part B: q ≠ sw p cancels to 0 by pairing {a, sw a} × {b, sw b}
  have hpartB : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
      if lexLt p q ∧ q ≠ sw p then e p * e q else 0) = 0 := by
    -- Helper: split any sum over Fin r × Fin r into p.1 < p.2 and p.2 < p.1 via swap
    have hsplit_sw : ∀ (f : Fin r × Fin r → R), (∀ p, p.1 = p.2 → f p = 0) →
        (∑ p : Fin r × Fin r, f p) =
          ∑ p : Fin r × Fin r, if p.1 < p.2 then f p + f (sw p) else 0 := by
      intro f hf
      have h1 : (∑ p : Fin r × Fin r, f p) =
          (∑ p : Fin r × Fin r, if p.1 < p.2 then f p else 0) +
          (∑ p : Fin r × Fin r, if p.2 < p.1 then f p else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · rw [if_pos h, if_neg (lt_asymm h), add_zero]
        · rw [if_neg (lt_irrefl _ ∘ (h ▸ ·)), if_neg (lt_irrefl _ ∘ (h ▸ ·)), add_zero, hf p h]
        · rw [if_neg (lt_asymm h), if_pos h, zero_add]
      have h2 : (∑ p : Fin r × Fin r, if p.2 < p.1 then f p else 0) =
          ∑ p : Fin r × Fin r, if p.1 < p.2 then f (sw p) else 0 := by
        refine Fintype.sum_equiv (Equiv.prodComm (Fin r) (Fin r)) _ _ ?_
        intro p
        rfl
      rw [h1, h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp
    let g : Fin r × Fin r → Fin r × Fin r → R :=
      fun p q => if lexLt p q ∧ q ≠ sw p then e p * e q else 0
    have hg_diag_l : ∀ p, p.1 = p.2 → (∑ q : Fin r × Fin r, g p q) = 0 := by
      intro p hp
      apply Finset.sum_eq_zero
      intro q _
      simp [g, he_diag p hp]
    have hg_diag_r : ∀ p q, q.1 = q.2 → g p q = 0 := by
      intro p q hq
      simp [g, he_diag q hq]
    rw [hsplit_sw (fun p => ∑ q, g p q) hg_diag_l]
    have hinner : ∀ p : Fin r × Fin r, p.1 < p.2 →
        (∑ q : Fin r × Fin r, g p q) + (∑ q : Fin r × Fin r, g (sw p) q) =
          ∑ q : Fin r × Fin r, if q.1 < q.2 then
            (g p q + g p (sw q)) + (g (sw p) q + g (sw p) (sw q)) else 0 := by
      intro p _
      rw [hsplit_sw (g p) (hg_diag_r p), hsplit_sw (g (sw p)) (hg_diag_r (sw p)),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> simp
    have hrew : (∑ p : Fin r × Fin r, if p.1 < p.2 then
        (∑ q, g p q) + (∑ q, g (sw p) q) else 0) =
        ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r,
          if p.1 < p.2 ∧ q.1 < q.2 then
            (g p q + g p (sw q)) + (g (sw p) q + g (sw p) (sw q)) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 < p.2
      · rw [if_pos hp, hinner p hp]
        apply Finset.sum_congr rfl
        intro q _
        by_cases hq : q.1 < q.2 <;> simp [hp, hq]
      · rw [if_neg hp]
        symm
        apply Finset.sum_eq_zero
        intro q _
        simp [hp]
    rw [hrew]
    -- Symmetrize over (p, q) and (q, p): for each p ≠ q with p.1 < p.2 and q.1 < q.2,
    -- the sum of the 4 terms from (p, q) and the 4 terms from (q, p) is 0!
    let H : Fin r × Fin r → Fin r × Fin r → R :=
      fun p q => if p.1 < p.2 ∧ q.1 < q.2 then
        (g p q + g p (sw q)) + (g (sw p) q + g (sw p) (sw q)) else 0
    have hH_diag : ∀ p : Fin r × Fin r, H p p = 0 := by
      intro p
      by_cases hp : p.1 < p.2
      · have hsw_sw : sw (sw p) = p := rfl
        simp [H, hp, g, lexLt_irrefl, hsw_sw]
      · simp [H, hp]
    have hpair_zero : ∀ p q : Fin r × Fin r, p.1 < p.2 → q.1 < q.2 → p ≠ q →
        H p q + H q p = 0 := by
      intro p q hp hq hpq
      have hne_sw1 : q ≠ sw p := by
        intro h
        have h1 : q.1 = p.2 := congrArg Prod.fst h
        have h2 : q.2 = p.1 := congrArg Prod.snd h
        exact lt_asymm hp (h1 ▸ h2 ▸ hq)
      have hne_sw2 : p ≠ sw q := fun h => hne_sw1 (by cases h; rfl)
      have hne_sw3 : sw q ≠ sw p := fun h => hpq (by
        have h1 : q.2 = p.2 := congrArg Prod.fst h
        have h2 : q.1 = p.1 := congrArg Prod.snd h
        exact Prod.ext h2.symm h1.symm)
      have hsum_pair : ∀ u v : Fin r × Fin r, u ≠ v → v ≠ sw u → u ≠ sw v →
          g u v + g v u = e u * e v := by
        intro u v huv hvsu husv
        rcases lexLt_trichotomy u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [g, h1, h2, hvsu, husv, and_self, false_and, ↓reduceIte, ne_eq,
            not_false_eq_true, add_zero]
        · simp only [g, h1, h2, hvsu, husv, and_self, false_and, ↓reduceIte, ne_eq,
            not_false_eq_true, zero_add]
          ring
      have h1 : g p q + g q p = e p * e q := hsum_pair p q hpq hne_sw1 hne_sw2
      have h2 : g p (sw q) + g (sw q) p = -(e p * e q) := by
        rw [hsum_pair p (sw q) hne_sw2 hne_sw3 (fun h => hpq (by exact h)), he_sw q]
        ring
      have h3 : g (sw p) q + g q (sw p) = -(e p * e q) := by
        rw [hsum_pair (sw p) q (Ne.symm hne_sw1) (fun h => hpq (by exact h.symm))
          (Ne.symm hne_sw3), he_sw p]
        ring
      have h4 : g (sw p) (sw q) + g (sw q) (sw p) = e p * e q := by
        have ha : sw q ≠ sw (sw p) := fun h => hne_sw2 (by exact h.symm)
        have hb : sw p ≠ sw (sw q) := fun h => hne_sw1 (by exact h.symm)
        rw [hsum_pair (sw p) (sw q) (Ne.symm hne_sw3) ha hb, he_sw p, he_sw q]
        ring
      simp only [H, hp, hq, and_self, ↓reduceIte]
      calc ((g p q + g p (sw q)) + (g (sw p) q + g (sw p) (sw q))) +
            ((g q p + g q (sw p)) + (g (sw q) p + g (sw q) (sw p)))
          = (g p q + g q p) + (g p (sw q) + g (sw q) p) +
            (g (sw p) q + g q (sw p)) + (g (sw p) (sw q) + g (sw q) (sw p)) := by ring
        _ = e p * e q + -(e p * e q) + -(e p * e q) + e p * e q := by rw [h1, h2, h3, h4]
        _ = 0 := by ring
    -- Split ∑ p, ∑ q, H p q into lexLt p q and lexLt q p
    have hsplit_lex : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, H p q) =
        ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, if lexLt p q then H p q + H q p else 0 := by
      have h1 : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, H p q) =
          (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, if lexLt p q then H p q else 0) +
          (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, if lexLt q p then H p q else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro q _
        by_cases hpq : p = q
        · subst hpq
          simp [lexLt_irrefl, hH_diag]
        · rcases lexLt_trichotomy p q hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · simp [h1, h2]
      have h2 : (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, if lexLt q p then H p q else 0) =
          ∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, if lexLt p q then H q p else 0 := by
        rw [Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> simp
    change (∑ p : Fin r × Fin r, ∑ q : Fin r × Fin r, H p q) = 0
    rw [hsplit_lex]
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro q _
    by_cases hlex : lexLt p q
    · rw [if_pos hlex]
      by_cases hp : p.1 < p.2
      · by_cases hq : q.1 < q.2
        · have hpq : p ≠ q := fun h => lexLt_irrefl p (h ▸ hlex)
          exact hpair_zero p q hp hq hpq
        · simp [H, hq]
      · simp [H, hp]
    · rw [if_neg hlex]
  rw [hsplit, hpartA, hpartB, add_zero]

/-! ## Part 2: Twist Invariance, Dual Invariance, and Uniqueness -/

private theorem chern1_twist {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) :
    chern1 (twistRoots x ℓ) = chern1 x + (r : R) * ℓ := by
  unfold chern1 twistRoots
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem powerSum2_twist {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) :
    powerSum2 (twistRoots x ℓ) = powerSum2 x + 2 * chern1 x * ℓ + (r : R) * ℓ ^ 2 := by
  unfold powerSum2 twistRoots chern1
  have h1 : ∀ i : Fin r, (x i + ℓ) ^ 2 = x i ^ 2 + (2 * ℓ * x i + ℓ ^ 2) := fun i => by ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem two_mul_chern2_twist {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) :
    2 * chern2 (twistRoots x ℓ) =
      2 * chern2 x + 2 * ((r : R) - 1) * chern1 x * ℓ + (r : R) * ((r : R) - 1) * ℓ ^ 2 := by
  rw [two_mul_chern2, chern1_twist, powerSum2_twist]
  have h := two_mul_chern2 x
  calc (chern1 x + (r : R) * ℓ) ^ 2 - (powerSum2 x + 2 * chern1 x * ℓ + (r : R) * ℓ ^ 2)
      = ((chern1 x) ^ 2 - powerSum2 x) + 2 * ((r : R) - 1) * chern1 x * ℓ +
          (r : R) * ((r : R) - 1) * ℓ ^ 2 := by ring
    _ = 2 * chern2 x + 2 * ((r : R) - 1) * chern1 x * ℓ +
          (r : R) * ((r : R) - 1) * ℓ ^ 2 := by rw [h]

private theorem bogomolovDisc_twist {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) (ℓ : R) :
    bogomolovDisc r (chern1 (twistRoots x ℓ)) (chern2 (twistRoots x ℓ)) =
      bogomolovDisc r (chern1 x) (chern2 x) := by
  rw [bogomolovDisc_eq_chern1_sq_sub_powerSum2, bogomolovDisc_eq_chern1_sq_sub_powerSum2,
    chern1_twist, powerSum2_twist]
  ring

private theorem bogomolovDisc_dual {R : Type} [CommRing R] {r : ℕ} (x : Fin r → R) :
    bogomolovDisc r (chern1 (dualRoots x)) (chern2 (dualRoots x)) =
      bogomolovDisc r (chern1 x) (chern2 x) := by
  rw [bogomolovDisc_eq_chern1_sq_sub_powerSum2, bogomolovDisc_eq_chern1_sq_sub_powerSum2]
  have hc1 : chern1 (dualRoots x) = -chern1 x := by
    simp [chern1, dualRoots, Finset.sum_neg_distrib]
  have hp2 : powerSum2 (dualRoots x) = powerSum2 x := by
    simp [powerSum2, dualRoots]
  rw [hc1, hp2]
  ring

private theorem bogomolovDisc_unique {R : Type} [CommRing R] {r : ℕ} (hr : 2 ≤ r) (A B : R)
    (hinv : ∀ (x : Fin r → R) (ℓ : R),
      A * chern2 (twistRoots x ℓ) + B * (chern1 (twistRoots x ℓ)) ^ 2 =
        A * chern2 x + B * (chern1 x) ^ 2) :
    2 * (r : R) * B + ((r : R) - 1) * A = 0 ∧
    ∀ x : Fin r → R,
      2 * (r : R) * (A * chern2 x + B * (chern1 x) ^ 2) =
        A * bogomolovDisc r (chern1 x) (chern2 x) := by
  have hr0 : 0 < r := by omega
  let z0 : Fin r := ⟨0, hr0⟩
  let x₀ : Fin r → R := fun _ => 0
  let x₁ : Fin r → R := fun i => if i = z0 then 1 else 0
  have hc1_x0 : chern1 x₀ = 0 := by simp [chern1, x₀]
  have hc2_x0 : chern2 x₀ = 0 := by simp [chern2, x₀]
  have hc1_x1 : chern1 x₁ = 1 := by
    unfold chern1
    simp [x₁]
  have hc2_x1 : chern2 x₁ = 0 := by
    unfold chern2
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i < j
    · rw [if_pos hij]
      have hjne : j ≠ z0 := by
        intro h
        subst h
        exact Nat.not_lt_zero i.val hij
      simp [x₁, hjne]
    · rw [if_neg hij]
  have hdiff_c2 : chern2 (twistRoots x₁ 1) - chern2 (twistRoots x₀ 1) = (r : R) - 1 := by
    unfold chern2 twistRoots
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i : Fin r,
        ((∑ j : Fin r, if i < j then (x₁ i + 1) * (x₁ j + 1) else 0) -
         (∑ j : Fin r, if i < j then (x₀ i + 1) * (x₀ j + 1) else 0)) =
          if i = z0 then (r : R) - 1 else 0 := by
      intro i
      rw [← Finset.sum_sub_distrib]
      by_cases hi : i = z0
      · subst hi
        rw [if_pos rfl]
        have hterm : ∀ j : Fin r,
            ((if z0 < j then (x₁ z0 + 1) * (x₁ j + 1) else 0) -
             (if z0 < j then (x₀ z0 + 1) * (x₀ j + 1) else 0)) =
              if j = z0 then 0 else (1 : R) := by
          intro j
          by_cases hj : j = z0
          · subst hj; simp
          · have hlt : z0 < j := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
            simp [hlt, x₁, x₀, hj]
        simp_rw [hterm]
        have hsum : (∑ j : Fin r, if j = z0 then (0 : R) else 1) + 1 = (r : R) := by
          have hadd : (∑ j : Fin r, if j = z0 then (0 : R) else 1) +
              (∑ j : Fin r, if j = z0 then (1 : R) else 0) = (r : R) := by
            rw [← Finset.sum_add_distrib]
            have h1 : ∀ j : Fin r, (if j = z0 then (0 : R) else 1) +
                (if j = z0 then (1 : R) else 0) = 1 := fun j => by split_ifs <;> ring
            simp_rw [h1]
            simp
          simpa using hadd
        calc (∑ j : Fin r, if j = z0 then (0 : R) else 1)
            = ((∑ j : Fin r, if j = z0 then (0 : R) else 1) + 1) - 1 := by ring
          _ = (r : R) - 1 := by rw [hsum]
      · rw [if_neg hi]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hij : i < j
        · have hj : j ≠ z0 := by
            intro h; subst h; exact Nat.not_lt_zero i.val hij
          simp [hij, x₁, x₀, hi, hj]
        · simp [hij]
    simp_rw [hinner]
    simp
  have h0 := hinv x₀ 1
  have h1 := hinv x₁ 1
  rw [chern1_twist, hc1_x0, hc2_x0, zero_add, mul_one] at h0
  rw [chern1_twist, hc1_x1, hc2_x1, mul_one] at h1
  have hrel : 2 * (r : R) * B + ((r : R) - 1) * A = 0 := by
    calc 2 * (r : R) * B + ((r : R) - 1) * A
        = (A * (chern2 (twistRoots x₁ 1) - chern2 (twistRoots x₀ 1))) +
          B * ((1 + (r : R)) ^ 2 - 1 ^ 2 - (r : R) ^ 2) := by
            rw [hdiff_c2]; ring
      _ = (A * chern2 (twistRoots x₁ 1) + B * (1 + (r : R)) ^ 2 - (A * 0 + B * 1 ^ 2)) -
          (A * chern2 (twistRoots x₀ 1) + B * (r : R) ^ 2 - (A * 0 + B * 0 ^ 2)) := by ring
      _ = 0 := by rw [h1, h0]; ring
  refine ⟨hrel, fun x => ?_⟩
  unfold bogomolovDisc
  calc 2 * (r : R) * (A * chern2 x + B * (chern1 x) ^ 2)
      = A * (2 * (r : R) * chern2 x - ((r : R) - 1) * (chern1 x) ^ 2) +
          (2 * (r : R) * B + ((r : R) - 1) * A) * (chern1 x) ^ 2 := by ring
    _ = A * (2 * (r : R) * chern2 x - ((r : R) - 1) * (chern1 x) ^ 2) := by rw [hrel]; ring

/-! ## Part 3: Direct-Sum Slope Defect and Tensor-Product Additivity -/

private theorem bogomolovDisc_sum {R : Type} [CommRing R] {r₁ r₂ : ℕ}
    (x : Fin r₁ → R) (y : Fin r₂ → R) :
    (r₁ : R) * (r₂ : R) *
        bogomolovDisc (r₁ + r₂) (chern1 (sumRoots x y)) (chern2 (sumRoots x y)) =
      (r₂ : R) * ((r₁ : R) + (r₂ : R)) * bogomolovDisc r₁ (chern1 x) (chern2 x) +
      (r₁ : R) * ((r₁ : R) + (r₂ : R)) * bogomolovDisc r₂ (chern1 y) (chern2 y) -
      ((r₂ : R) * chern1 x - (r₁ : R) * chern1 y) ^ 2 := by
  have hc1 : chern1 (sumRoots x y) = chern1 x + chern1 y := by
    unfold chern1 sumRoots
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hp2 : powerSum2 (sumRoots x y) = powerSum2 x + powerSum2 y := by
    unfold powerSum2 sumRoots
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [bogomolovDisc_eq_chern1_sq_sub_powerSum2, bogomolovDisc_eq_chern1_sq_sub_powerSum2,
    bogomolovDisc_eq_chern1_sq_sub_powerSum2, hc1, hp2, Nat.cast_add]
  ring

private theorem sum_fin_mul_equiv {R : Type} [CommRing R] {r₁ m : ℕ}
    (f : Fin r₁ → Fin (m + 1) → R) :
    (∑ k : Fin (r₁ * (m + 1)),
      f ⟨k.val / (m + 1), Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ (m + 1)))⟩
        ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩) =
      ∑ i : Fin r₁, ∑ j : Fin (m + 1), f i j := by
  rw [← Fintype.sum_prod_type (f := fun p : Fin r₁ × Fin (m + 1) => f p.1 p.2)]
  symm
  let e : Fin r₁ × Fin (m + 1) ≃ Fin (r₁ * (m + 1)) :=
    { toFun := fun p =>
        ⟨p.1.val * (m + 1) + p.2.val, by
          calc
            p.1.val * (m + 1) + p.2.val < p.1.val * (m + 1) + (m + 1) :=
              Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * (m + 1) := by rw [Nat.succ_mul]
            _ ≤ r₁ * (m + 1) := Nat.mul_le_mul_right _ p.1.isLt⟩
      invFun := fun k =>
        (⟨k.val / (m + 1),
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (Nat.mul_comm r₁ (m + 1)))⟩,
         ⟨k.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)
      left_inv := fun p => by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp
          rw [mul_comm, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt p.2.isLt, add_zero]
        · dsimp
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
      right_inv := fun k => by
        refine Fin.ext ?_
        dsimp
        rw [mul_comm, Nat.div_add_mod] }
  refine Fintype.sum_equiv e _ _ ?_
  intro p
  have h1 : (e.symm (e p)).1 = p.1 := congrArg Prod.fst (e.left_inv p)
  have h2 : (e.symm (e p)).2 = p.2 := congrArg Prod.snd (e.left_inv p)
  exact congrArg₂ f h1.symm h2.symm

private theorem bogomolovDisc_tensor {R : Type} [CommRing R] {r₁ r₂ : ℕ}
    (x : Fin r₁ → R) (y : Fin r₂ → R) :
    bogomolovDisc (r₁ * r₂) (chern1 (tensorRoots x y)) (chern2 (tensorRoots x y)) =
      (r₂ : R) ^ 2 * bogomolovDisc r₁ (chern1 x) (chern2 x) +
      (r₁ : R) ^ 2 * bogomolovDisc r₂ (chern1 y) (chern2 y) := by
  cases r₂ with
  | zero =>
    simp [bogomolovDisc, chern1, chern2]
  | succ m =>
    have hc1 : chern1 (tensorRoots x y) = ((m + 1 : ℕ) : R) * chern1 x + (r₁ : R) * chern1 y := by
      unfold chern1 tensorRoots
      rw [sum_fin_mul_equiv (fun i j => x i + y j)]
      have h1 : ∀ i : Fin r₁, (∑ j : Fin (m + 1), (x i + y j)) =
          ((m + 1 : ℕ) : R) * x i + chern1 y := by
        intro i
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rfl
      simp_rw [h1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl
    have hp2 : powerSum2 (tensorRoots x y) =
        ((m + 1 : ℕ) : R) * powerSum2 x + 2 * chern1 x * chern1 y + (r₁ : R) * powerSum2 y := by
      unfold powerSum2 tensorRoots
      rw [sum_fin_mul_equiv (fun i j => (x i + y j) ^ 2)]
      have h1 : ∀ i : Fin r₁, (∑ j : Fin (m + 1), (x i + y j) ^ 2) =
          ((m + 1 : ℕ) : R) * x i ^ 2 + 2 * x i * chern1 y + powerSum2 y := by
        intro i
        have hsq : ∀ j : Fin (m + 1), (x i + y j) ^ 2 = x i ^ 2 + (2 * x i * y j + y j ^ 2) :=
          fun j => by ring
        simp_rw [hsq]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        unfold chern1 powerSum2
        ring
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : (∑ i : Fin r₁, 2 * x i * chern1 y) = 2 * chern1 x * chern1 y := by
        have : ∀ i : Fin r₁, 2 * x i * chern1 y = (2 * chern1 y) * x i := fun i => by ring
        simp_rw [this]
        rw [← Finset.mul_sum]
        unfold chern1
        ring
      rw [hmid]
      rfl
    rw [bogomolovDisc_eq_chern1_sq_sub_powerSum2, bogomolovDisc_eq_chern1_sq_sub_powerSum2,
      bogomolovDisc_eq_chern1_sq_sub_powerSum2, hc1, hp2, Nat.cast_mul]
    ring

/-! ## Part 4: Chern-Weil Trace-Free Curvature & Bogomolov-Lübke Positivity -/

private theorem matTrace_traceFreeScaled {R : Type} [CommRing R] {r : ℕ}
    (A : Fin r → Fin r → R) :
    matTrace (traceFreeScaled A) = 0 := by
  unfold matTrace traceFreeScaled
  simp only [↓reduceIte]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (r : R) * matTrace A - (r : R) * matTrace A = 0
  ring

private theorem matSqTrace_traceFreeScaled {R : Type} [CommRing R] {r : ℕ}
    (A : Fin r → Fin r → R) :
    matSqTrace (traceFreeScaled A) =
      (r : R) * ((r : R) * matSqTrace A - (matTrace A) ^ 2) := by
  unfold matSqTrace traceFreeScaled
  set T : R := matTrace A
  have hexp : ∀ i j : Fin r,
      ((r : R) * A i j - if i = j then T else 0) * ((r : R) * A j i - if j = i then T else 0) =
        (r : R) ^ 2 * (A i j * A j i) +
        ((-(2 * (r : R) * T) * (if i = j then A i i else 0)) +
         (if i = j then T ^ 2 else 0)) := by
    intro i j
    by_cases h : i = j
    · subst h; simp; ring
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']; ring
  simp_rw [hexp]
  have h1 : (∑ i : Fin r, ∑ j : Fin r,
      ((r : R) ^ 2 * (A i j * A j i) +
       (-(2 * (r : R) * T) * (if i = j then A i i else 0) + (if i = j then T ^ 2 else 0)))) =
      (r : R) ^ 2 * (∑ i : Fin r, ∑ j : Fin r, A i j * A j i) +
      (-(2 * (r : R) * T) * (∑ i : Fin r, A i i) + (r : R) * T ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
    have ha : (∑ i : Fin r, ∑ j : Fin r, (r : R) ^ 2 * (A i j * A j i)) =
        (r : R) ^ 2 * ∑ i : Fin r, ∑ j : Fin r, A i j * A j i := by
      simp_rw [← Finset.mul_sum]
    have hb : (∑ i : Fin r, ∑ j : Fin r, -(2 * (r : R) * T) * (if i = j then A i i else 0)) =
        -(2 * (r : R) * T) * ∑ i : Fin r, A i i := by
      simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hc : (∑ i : Fin r, ∑ j : Fin r, if i = j then T ^ 2 else 0) = (r : R) * T ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [ha, hb, hc]
  rw [h1]
  have hT : (∑ i : Fin r, A i i) = T := rfl
  rw [hT]
  ring

private theorem matSqTrace_traceFreeScaled_diag {R : Type} [CommRing R] {r : ℕ}
    (x : Fin r → R) :
    matSqTrace (traceFreeScaled (fun i j => if i = j then x i else 0)) =
      -(r : R) * bogomolovDisc r (chern1 x) (chern2 x) := by
  rw [matSqTrace_traceFreeScaled, bogomolovDisc_eq_chern1_sq_sub_powerSum2]
  have htr : matTrace (fun i j => if i = j then x i else 0) = chern1 x := by
    simp [matTrace, chern1]
  have hsq : matSqTrace (fun i j => if i = j then x i else 0) = powerSum2 x := by
    unfold matSqTrace powerSum2
    apply Finset.sum_congr rfl
    intro i _
    have hinner : ∀ j : Fin r,
        (if i = j then x i else 0) * (if j = i then x j else 0) =
          if i = j then x i ^ 2 else 0 := by
      intro j
      by_cases h : i = j
      · subst h; simp [sq]
      · simp [h, Ne.symm h]
    simp_rw [hinner]
    simp
  rw [htr, hsq]
  ring

private theorem fin_sum_nonneg {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∀ {r : ℕ} {f : Fin r → R}, (∀ i, 0 ≤ f i) → 0 ≤ ∑ i : Fin r, f i := by
  intro r
  induction r with
  | zero => intro _ _; simp
  | succ r ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc]
    exact add_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last r))

private theorem fin_sum_eq_zero_of_nonneg {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∀ {r : ℕ} {f : Fin r → R}, (∀ i, 0 ≤ f i) → (∑ i : Fin r, f i) = 0 → ∀ i, f i = 0 := by
  intro r
  induction r with
  | zero => intro _ _ _ i; exact Fin.elim0 i
  | succ r ih =>
    intro f hf hsum i
    rw [Fin.sum_univ_castSucc] at hsum
    have h1 : 0 ≤ ∑ j : Fin r, f j.castSucc := fin_sum_nonneg (fun j => hf j.castSucc)
    have h2 : 0 ≤ f (Fin.last r) := hf (Fin.last r)
    have h1_zero : (∑ j : Fin r, f j.castSucc) = 0 :=
      le_antisymm (by rw [← hsum]; exact le_add_of_nonneg_right h2) h1
    have h2_zero : f (Fin.last r) = 0 := by
      rw [h1_zero, zero_add] at hsum
      exact hsum
    refine Fin.lastCases h2_zero ?_ i
    intro j
    exact ih (fun k => hf k.castSucc) h1_zero j

private theorem matSqTrace_traceFreeScaled_symm {R : Type} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {r : ℕ} (A : Fin r → Fin r → R)
    (hsym : ∀ i j, A i j = A j i) :
    0 ≤ matSqTrace (traceFreeScaled A) ∧
    (matSqTrace (traceFreeScaled A) = 0 ↔
      ∀ i j, (r : R) * A i j = if i = j then matTrace A else 0) := by
  have hBsym : ∀ i j, traceFreeScaled A j i = traceFreeScaled A i j := by
    intro i j
    unfold traceFreeScaled
    rw [hsym j i]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hsq : matSqTrace (traceFreeScaled A) =
      ∑ i : Fin r, ∑ j : Fin r, (traceFreeScaled A i j) ^ 2 := by
    unfold matSqTrace
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hBsym i j, sq]
  rw [hsq]
  have hnonneg_inner : ∀ i : Fin r, 0 ≤ ∑ j : Fin r, (traceFreeScaled A i j) ^ 2 :=
    fun i => fin_sum_nonneg (fun j => sq_nonneg _)
  refine ⟨fin_sum_nonneg hnonneg_inner, ?_⟩
  constructor
  · intro hzero i j
    have hi : (∑ j : Fin r, (traceFreeScaled A i j) ^ 2) = 0 :=
      fin_sum_eq_zero_of_nonneg hnonneg_inner hzero i
    have hij : (traceFreeScaled A i j) ^ 2 = 0 :=
      fin_sum_eq_zero_of_nonneg (fun k => sq_nonneg _) hi j
    have hB0 : traceFreeScaled A i j = 0 := sq_eq_zero_iff.mp hij
    exact sub_eq_zero.mp hB0
  · intro hflat
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hB0 : traceFreeScaled A i j = 0 := sub_eq_zero.mpr (hflat i j)
    rw [hB0, zero_pow (by decide)]

end OMA.S_mo_473774

theorem OMA.solution : type_of% @OMA.S_mo_473774.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ r x
    have hdisc := OMA.S_mo_473774.bogomolovDisc_eq_chern1_sq_sub_powerSum2 x
    have hdiff := OMA.S_mo_473774.sum_lt_sq_diff x
    have hend2 := OMA.S_mo_473774.endChern2_eq_neg_sum_sq_diff x
    have hneg : OMA.S_mo_473774.bogomolovDisc r (OMA.S_mo_473774.chern1 x) (OMA.S_mo_473774.chern2 x) =
        -(∑ i : Fin r, ∑ j : Fin r, if i < j then (x i - x j) ^ 2 else 0) := by
      rw [hdisc, hdiff]; ring
    exact ⟨OMA.S_mo_473774.endChern1_eq_zero x, hend2.trans hneg.symm, hneg, hdisc⟩
  · intro R _ r
    refine ⟨fun x ℓ =>
      ⟨OMA.S_mo_473774.chern1_twist x ℓ,
       OMA.S_mo_473774.two_mul_chern2_twist x ℓ,
       OMA.S_mo_473774.bogomolovDisc_twist x ℓ,
       OMA.S_mo_473774.bogomolovDisc_dual x⟩,
      fun hr A B hinv => OMA.S_mo_473774.bogomolovDisc_unique hr A B hinv⟩
  · intro R _ r₁ r₂ x y
    exact ⟨OMA.S_mo_473774.bogomolovDisc_sum x y, OMA.S_mo_473774.bogomolovDisc_tensor x y⟩
  · refine ⟨fun R _ r A =>
      ⟨OMA.S_mo_473774.matTrace_traceFreeScaled A,
       OMA.S_mo_473774.matSqTrace_traceFreeScaled A⟩,
      fun R _ r x => OMA.S_mo_473774.matSqTrace_traceFreeScaled_diag x,
      fun R _ _ _ r A hsym => OMA.S_mo_473774.matSqTrace_traceFreeScaled_symm A hsym⟩
