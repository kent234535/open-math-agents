import OMAStatements.S_mo_446567

namespace OMA.P_mo_446567

open OMA.S_mo_446567 TensorProduct

/-! ### Helper lemmas: matrix sums & Koszul signs -/

private lemma matrix_sum_apply {m n α ι : Type*} [AddCommMonoid α]
    (s : Finset ι) (f : ι → Matrix m n α) (i : m) (j : n) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ksign_add (a b : ℤ) : ksign (a + b) = ksign a * ksign b := by
  unfold ksign
  by_cases ha : Even a <;> by_cases hb : Even b
  · have hab : Even (a + b) := ha.add hb
    simp [ha, hb, hab]
  · have hab : ¬ Even (a + b) := by
      rw [Int.even_add]; simp [ha, hb]
    simp [ha, hb, hab]
  · have hab : ¬ Even (a + b) := by
      rw [Int.even_add]; simp [ha, hb]
    simp [ha, hb, hab]
  · have hab : Even (a + b) := by
      rw [Int.even_add]; simp [ha, hb]
    simp [ha, hb, hab]

private lemma ksign_mul_self (a : ℤ) : ksign a * ksign a = 1 := by
  unfold ksign
  split_ifs <;> norm_num

private lemma ksign_add_one (a : ℤ) : ksign (a + 1) = -ksign a := by
  rw [ksign_add]
  have h1 : ksign 1 = -1 := by decide
  rw [h1]
  ring

private lemma ksign_smul_smul {M : Type*} [AddCommGroup M] (a b : ℤ) (x : M) :
    ksign a • (ksign b • x) = ksign (a + b) • x := by
  rw [smul_smul, ksign_add]

private lemma ksign_smul_cancel {M : Type*} [AddCommGroup M] (a : ℤ) (x : M) :
    ksign a • (ksign a • x) = x := by
  rw [smul_smul, ksign_mul_self, one_zsmul]

/-! ### Part 1: Cochain complex axioms (`d² = 0`) for `dBox` and `dgHomDiff` -/

private lemma part1_dBox :
    ∀ (k R S : Type) [CommRing k] [CommRing R] [CommRing S]
      [Algebra k R] [Algebra k S]
      (N M : ℕ) (r : Fin N → ℕ) (s : Fin M → ℕ)
      (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
      (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S),
    IsCochainComplex (fun i : Fin N => i.1) dF →
    IsCochainComplex (fun j : Fin M => j.1) dG →
      IsCochainComplex (fun p : Fin N × Fin M => p.1.1 + p.2.1) (dBox k R S dF dG) := by
  intro k R S _ _ _ _ _ N M r s dF dG hF hG
  refine ⟨?_, ?_⟩
  · intro p p' hdeg
    dsimp only at hdeg
    ext u v
    simp only [dBox, Matrix.of_apply, Matrix.zero_apply]
    have h1 : (if p.2 = p'.2 ∧ u.2.1 = v.2.1 then dF p.1 p'.1 u.1 v.1 ⊗ₜ[k] (1 : S) else 0) = 0 := by
      split_ifs with h
      · have hne : p'.1.1 ≠ p.1.1 + 1 := by
          have hp2 : p.2.1 = p'.2.1 := congrArg Fin.val h.1
          omega
        rw [hF.1 p.1 p'.1 hne, Matrix.zero_apply, zero_tmul]
      · rfl
    have h2 : (if p.1 = p'.1 ∧ u.1.1 = v.1.1 then
        ksign (p.1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG p.2 p'.2 u.2 v.2) else 0) = 0 := by
      split_ifs with h
      · have hne : p'.2.1 ≠ p.2.1 + 1 := by
          have hp1 : p.1.1 = p'.1.1 := congrArg Fin.val h.1
          omega
        rw [hG.1 p.2 p'.2 hne, Matrix.zero_apply, tmul_zero, smul_zero]
      · rfl
    rw [h1, h2, add_zero]
  · rintro ⟨p1, p2⟩ ⟨l1, l2⟩
    ext u v
    rw [matrix_sum_apply, Matrix.zero_apply]
    simp only [Matrix.mul_apply, dBox, Matrix.of_apply, add_mul, mul_add, Finset.sum_add_distrib]
    have hHH : ∑ q : Fin N × Fin M, ∑ w : Fin (r q.1) × Fin (s q.2),
        (if q.2 = l2 ∧ u.2.1 = w.2.1 then dF q.1 l1 u.1 w.1 ⊗ₜ[k] (1 : S) else 0) *
        (if p2 = q.2 ∧ w.2.1 = v.2.1 then dF p1 q.1 w.1 v.1 ⊗ₜ[k] (1 : S) else 0) = 0 := by
      rw [Fintype.sum_prod_type]
      trans ∑ i₁ : Fin N,
          if p2 = l2 ∧ u.2.1 = v.2.1 then
            ((dF i₁ l1 * dF p1 i₁) u.1 v.1) ⊗ₜ[k] (1 : S)
          else 0
      · apply Finset.sum_congr rfl; intro i₁ _
        dsimp only
        rw [Finset.sum_eq_single l2]
        · by_cases hp2 : p2 = l2
          · subst hp2
            rw [Fintype.sum_prod_type]
            trans ∑ x : Fin (r i₁),
                if u.2.1 = v.2.1 then
                  (dF i₁ l1 u.1 x * dF p1 i₁ x v.1) ⊗ₜ[k] (1 : S)
                else 0
            · apply Finset.sum_congr rfl; intro x _
              dsimp only
              rw [Finset.sum_eq_single u.2]
              · by_cases huv : u.2.1 = v.2.1
                · simp [huv, Algebra.TensorProduct.tmul_mul_tmul]
                · simp [huv]
              · intro y _ hy
                have hne : u.2.1 ≠ y.1 := fun h => hy (Fin.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · by_cases huv : u.2.1 = v.2.1
              · simp only [huv, and_self, ↓reduceIte, ← TensorProduct.sum_tmul, Matrix.mul_apply]
              · simp [huv]
          · simp only [hp2, false_and, ↓reduceIte]
            apply Finset.sum_eq_zero; intro w _; simp
        · intro j₁ _ hj₁
          apply Finset.sum_eq_zero; intro w _; simp [hj₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hpl : p2 = l2 ∧ u.2.1 = v.2.1
        · simp only [hpl, and_self, ↓reduceIte, ← TensorProduct.sum_tmul]
          have hF0 : ∑ i₁ : Fin N, (dF i₁ l1 * dF p1 i₁) u.1 v.1 = 0 := by
            have := congrFun (congrFun (hF.2 p1 l1) u.1) v.1
            rw [matrix_sum_apply, Matrix.zero_apply] at this
            exact this
          rw [hF0, zero_tmul]
        · simp [hpl]
    have hVV : ∑ q : Fin N × Fin M, ∑ w : Fin (r q.1) × Fin (s q.2),
        (if q.1 = l1 ∧ u.1.1 = w.1.1 then
          ksign (q.1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG q.2 l2 u.2 w.2) else 0) *
        (if p1 = q.1 ∧ w.1.1 = v.1.1 then
          ksign (p1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG p2 q.2 w.2 v.2) else 0) = 0 := by
      rw [Fintype.sum_prod_type_right]
      trans ∑ j₁ : Fin M,
          if p1 = l1 ∧ u.1.1 = v.1.1 then
            (1 : R) ⊗ₜ[k] ((dG j₁ l2 * dG p2 j₁) u.2 v.2)
          else 0
      · apply Finset.sum_congr rfl; intro j₁ _
        dsimp only
        rw [Finset.sum_eq_single l1]
        · by_cases hp1 : p1 = l1
          · subst hp1
            rw [Fintype.sum_prod_type_right]
            trans ∑ y : Fin (s j₁),
                if u.1.1 = v.1.1 then
                  (1 : R) ⊗ₜ[k] (dG j₁ l2 u.2 y * dG p2 j₁ y v.2)
                else 0
            · apply Finset.sum_congr rfl; intro y _
              dsimp only
              rw [Finset.sum_eq_single u.1]
              · by_cases huv : u.1.1 = v.1.1
                · simp only [huv, and_self, ↓reduceIte, smul_mul_assoc, mul_smul_comm,
                    ksign_smul_cancel, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
                · simp [huv]
              · intro x _ hx
                have hne : u.1.1 ≠ x.1 := fun h => hx (Fin.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · by_cases huv : u.1.1 = v.1.1
              · simp only [huv, and_self, ↓reduceIte, ← TensorProduct.tmul_sum, Matrix.mul_apply]
              · simp [huv]
          · simp only [hp1, false_and, ↓reduceIte]
            apply Finset.sum_eq_zero; intro w _; simp
        · intro i₁ _ hi₁
          apply Finset.sum_eq_zero; intro w _; simp [hi₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hpl : p1 = l1 ∧ u.1.1 = v.1.1
        · simp only [hpl, and_self, ↓reduceIte, ← TensorProduct.tmul_sum]
          have hG0 : ∑ j₁ : Fin M, (dG j₁ l2 * dG p2 j₁) u.2 v.2 = 0 := by
            have := congrFun (congrFun (hG.2 p2 l2) u.2) v.2
            rw [matrix_sum_apply, Matrix.zero_apply] at this
            exact this
          rw [hG0, tmul_zero]
        · simp [hpl]
    have hHV : ∑ q : Fin N × Fin M, ∑ w : Fin (r q.1) × Fin (s q.2),
        (if q.2 = l2 ∧ u.2.1 = w.2.1 then dF q.1 l1 u.1 w.1 ⊗ₜ[k] (1 : S) else 0) *
        (if p1 = q.1 ∧ w.1.1 = v.1.1 then
          ksign (p1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG p2 q.2 w.2 v.2) else 0) =
        ksign (p1.1 : ℤ) • (dF p1 l1 u.1 v.1 ⊗ₜ[k] dG p2 l2 u.2 v.2) := by
      rw [Finset.sum_eq_single (p1, l2)]
      · rw [Finset.sum_eq_single (v.1, u.2)]
        · simp only [and_self, ↓reduceIte, mul_smul_comm,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        · intro w _ hw
          by_cases h1 : u.2.1 = w.2.1 ∧ w.1.1 = v.1.1
          · exact absurd (Prod.ext (Fin.ext h1.2) (Fin.ext h1.1.symm)) hw
          · by_cases h2 : u.2.1 = w.2.1
            · have h3 : w.1.1 ≠ v.1.1 := fun h => h1 ⟨h2, h⟩
              simp [h3]
            · simp [h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q _ hq
        apply Finset.sum_eq_zero; intro w _
        by_cases hq2 : q.2 = l2
        · have hq1 : p1 ≠ q.1 := fun h => hq (Prod.ext h.symm hq2)
          simp [hq1]
        · simp [hq2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hVH : ∑ q : Fin N × Fin M, ∑ w : Fin (r q.1) × Fin (s q.2),
        (if q.1 = l1 ∧ u.1.1 = w.1.1 then
          ksign (q.1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG q.2 l2 u.2 w.2) else 0) *
        (if p2 = q.2 ∧ w.2.1 = v.2.1 then dF p1 q.1 w.1 v.1 ⊗ₜ[k] (1 : S) else 0) =
        ksign (l1.1 : ℤ) • (dF p1 l1 u.1 v.1 ⊗ₜ[k] dG p2 l2 u.2 v.2) := by
      rw [Finset.sum_eq_single (l1, p2)]
      · rw [Finset.sum_eq_single (u.1, v.2)]
        · simp only [and_self, ↓reduceIte, smul_mul_assoc,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        · intro w _ hw
          by_cases h1 : u.1.1 = w.1.1 ∧ w.2.1 = v.2.1
          · exact absurd (Prod.ext (Fin.ext h1.1.symm) (Fin.ext h1.2)) hw
          · by_cases h2 : u.1.1 = w.1.1
            · have h3 : w.2.1 ≠ v.2.1 := fun h => h1 ⟨h2, h⟩
              simp [h3]
            · simp [h2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q _ hq
        apply Finset.sum_eq_zero; intro w _
        by_cases hq1 : q.1 = l1
        · have hq2 : p2 ≠ q.2 := fun h => hq (Prod.ext hq1 h.symm)
          simp [hq2]
        · simp [hq1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hHH, hVV, hHV, hVH, zero_add, add_zero, ← add_zsmul]
    by_cases hdeg : l1.1 = p1.1 + 1
    · rw [hdeg, Nat.cast_add, Nat.cast_one, ksign_add_one]; simp
    · rw [hF.1 p1 l1 (by exact hdeg), Matrix.zero_apply, zero_tmul, smul_zero]

private lemma part1_dgHomDiff_sq :
    ∀ (T : Type) [CommRing T] (I : Type) [Fintype I]
      (deg : I → ℕ) (α β : I → Type)
      [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
      (d₁ : ∀ i j : I, Matrix (α j) (α i) T)
      (d₂ : ∀ i j : I, Matrix (β j) (β i) T),
    IsCochainComplex deg d₁ →
    IsCochainComplex deg d₂ →
      ∀ φ : ∀ i i' : I, Matrix (β i') (α i) T,
        dgHomDiff deg d₁ d₂ (dgHomDiff deg d₁ d₂ φ) = 0 := by
  intro T _ I _ deg α β _ _ d₁ d₂ h₁ h₂ φ
  funext i i'
  simp only [dgHomDiff, Pi.zero_apply]
  have hA : ∑ j : I, d₂ j i' * ((∑ l : I, d₂ l j * φ i l) -
      ksign ((deg j : ℤ) - (deg i : ℤ) - 1) • (∑ l : I, φ l j * d₁ i l)) =
      ksign ((deg i' : ℤ) - (deg i : ℤ) - 1) •
        ∑ j : I, ∑ l : I, d₂ j i' * (φ l j * d₁ i l) := by
    simp only [Matrix.mul_sub, Finset.sum_sub_distrib]
    have hD2 : ∑ j : I, d₂ j i' * ∑ l : I, d₂ l j * φ i l = 0 := by
      simp_rw [Matrix.mul_sum, ← Matrix.mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro l _
      rw [← Matrix.sum_mul, h₂.2 l i', Matrix.zero_mul]
    rw [hD2, zero_sub, ← Finset.sum_neg_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    by_cases hdeg : deg i' = deg j + 1
    · rw [Matrix.mul_smul, ← neg_smul, Finset.smul_sum, Matrix.mul_sum, Finset.smul_sum]
      have hs : -ksign ((deg j : ℤ) - (deg i : ℤ) - 1) =
          ksign ((deg i' : ℤ) - (deg i : ℤ) - 1) := by
        have hcast : (deg i' : ℤ) - (deg i : ℤ) - 1 =
            ((deg j : ℤ) - (deg i : ℤ) - 1) + 1 := by omega
        rw [hcast, ksign_add_one]
      rw [hs]
    · rw [h₂.1 j i' hdeg, Matrix.zero_mul, neg_zero]
      simp [Matrix.zero_mul]
  have hB : ∑ j : I, ((∑ l : I, d₂ l i' * φ j l) -
      ksign ((deg i' : ℤ) - (deg j : ℤ) - 1) • (∑ l : I, φ l i' * d₁ j l)) * d₁ i j =
      ∑ j : I, ∑ l : I, d₂ l i' * (φ j l * d₁ i j) := by
    simp only [Matrix.sub_mul, Finset.sum_sub_distrib]
    have hD1 : ∑ j : I, (ksign ((deg i' : ℤ) - (deg j : ℤ) - 1) •
        ∑ l : I, φ l i' * d₁ j l) * d₁ i j = 0 := by
      have hterm : ∀ j : I, (ksign ((deg i' : ℤ) - (deg j : ℤ) - 1) •
          ∑ l : I, φ l i' * d₁ j l) * d₁ i j =
          ksign ((deg i' : ℤ) - (deg i : ℤ) - 2) •
            ((∑ l : I, φ l i' * d₁ j l) * d₁ i j) := by
        intro j
        by_cases hdeg : deg j = deg i + 1
        · rw [Matrix.smul_mul]
          congr 2
          omega
        · rw [h₁.1 i j hdeg, Matrix.mul_zero, Matrix.mul_zero, smul_zero]
      simp_rw [hterm, ← Finset.smul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rw [Finset.sum_comm]
      have h0 : ∑ l : I, ∑ j : I, φ l i' * (d₁ j l * d₁ i j) = 0 := by
        apply Finset.sum_eq_zero; intro l _
        rw [← Matrix.mul_sum, h₁.2 i l, Matrix.mul_zero]
      rw [h0, smul_zero]
    rw [hD1, sub_zero]
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro l _
    rw [Matrix.mul_assoc]
  rw [hA, hB]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j l => d₂ l i' * (φ j l * d₁ i j))]
  exact sub_self _

/-! ### Part 2a: Explicit two-sided inverse of `dgKunneth` -/

private def unitR {R : Type*} [CommRing R] {N : ℕ} {r r' : Fin N → ℕ}
    (i₀ i₀' : Fin N) (x' : Fin (r' i₀')) (x : Fin (r i₀)) (a : R) :
    ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R :=
  fun i i' => Matrix.of fun u v =>
    if i = i₀ ∧ i' = i₀' ∧ u.1 = x'.1 ∧ v.1 = x.1 then a else 0

private def unitS {S : Type*} [CommRing S] {M : ℕ} {s s' : Fin M → ℕ}
    (j₀ j₀' : Fin M) (y' : Fin (s' j₀')) (y : Fin (s j₀)) (b : S) :
    ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S :=
  fun j j' => Matrix.of fun u v =>
    if j = j₀ ∧ j' = j₀' ∧ u.1 = y'.1 ∧ v.1 = y.1 then b else 0

private lemma unitR_add {R : Type*} [CommRing R] {N : ℕ} {r r' : Fin N → ℕ}
    (i₀ i₀' : Fin N) (x' : Fin (r' i₀')) (x : Fin (r i₀)) (a₁ a₂ : R) :
    unitR (r := r) (r' := r') i₀ i₀' x' x (a₁ + a₂) =
    unitR (r := r) (r' := r') i₀ i₀' x' x a₁ + unitR (r := r) (r' := r') i₀ i₀' x' x a₂ := by
  funext i i'; ext u v
  simp only [unitR, Pi.add_apply, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma unitR_smul {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {N : ℕ} {r r' : Fin N → ℕ}
    (i₀ i₀' : Fin N) (x' : Fin (r' i₀')) (x : Fin (r i₀)) (c : k) (a : R) :
    unitR (r := r) (r' := r') i₀ i₀' x' x (c • a) =
    c • unitR (r := r) (r' := r') i₀ i₀' x' x a := by
  funext i i'; ext u v
  simp only [unitR, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma unitS_add {S : Type*} [CommRing S] {M : ℕ} {s s' : Fin M → ℕ}
    (j₀ j₀' : Fin M) (y' : Fin (s' j₀')) (y : Fin (s j₀)) (b₁ b₂ : S) :
    unitS (s := s) (s' := s') j₀ j₀' y' y (b₁ + b₂) =
    unitS (s := s) (s' := s') j₀ j₀' y' y b₁ + unitS (s := s) (s' := s') j₀ j₀' y' y b₂ := by
  funext j j'; ext u v
  simp only [unitS, Pi.add_apply, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma unitS_smul {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {M : ℕ} {s s' : Fin M → ℕ}
    (j₀ j₀' : Fin M) (y' : Fin (s' j₀')) (y : Fin (s j₀)) (c : k) (b : S) :
    unitS (s := s) (s' := s') j₀ j₀' y' y (c • b) =
    c • unitS (s := s) (s' := s') j₀ j₀' y' y b := by
  funext j j'; ext u v
  simp only [unitS, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply]
  split_ifs <;> simp

private lemma decomp_R {R : Type*} [CommRing R] {N : ℕ} {r r' : Fin N → ℕ}
    (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) :
    φ = ∑ i₀ : Fin N, ∑ i₀' : Fin N, ∑ x' : Fin (r' i₀'), ∑ x : Fin (r i₀),
      unitR (r := r) (r' := r') i₀ i₀' x' x (φ i₀ i₀' x' x) := by
  funext i i'; ext u v
  simp only [Finset.sum_apply, matrix_sum_apply, unitR, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro x _ hx
          have hne : v.1 ≠ x.1 := fun h => hx (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hx'
        apply Finset.sum_eq_zero; intro x _
        have hne : u.1 ≠ x'.1 := fun h => hx' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i₀' _ hi'
      apply Finset.sum_eq_zero; intro x' _
      apply Finset.sum_eq_zero; intro x _
      simp [Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i₀ _ hi
    apply Finset.sum_eq_zero; intro i₀' _
    apply Finset.sum_eq_zero; intro x' _
    apply Finset.sum_eq_zero; intro x _
    simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma decomp_S {S : Type*} [CommRing S] {M : ℕ} {s s' : Fin M → ℕ}
    (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S) :
    ψ = ∑ j₀ : Fin M, ∑ j₀' : Fin M, ∑ y' : Fin (s' j₀'), ∑ y : Fin (s j₀),
      unitS (s := s) (s' := s') j₀ j₀' y' y (ψ j₀ j₀' y' y) := by
  funext j j'; ext u v
  simp only [Finset.sum_apply, matrix_sum_apply, unitS, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro y _ hy
          have hne : v.1 ≠ y.1 := fun h => hy (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y' _ hy'
        apply Finset.sum_eq_zero; intro y _
        have hne : u.1 ≠ y'.1 := fun h => hy' (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j₀' _ hj'
      apply Finset.sum_eq_zero; intro y' _
      apply Finset.sum_eq_zero; intro y _
      simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j₀ _ hj
    apply Finset.sum_eq_zero; intro j₀' _
    apply Finset.sum_eq_zero; intro y' _
    apply Finset.sum_eq_zero; intro y _
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def embedCell (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ}
    (i₀ i₀' : Fin N) (j₀ j₀' : Fin M)
    (x' : Fin (r' i₀')) (x : Fin (r i₀))
    (y' : Fin (s' j₀')) (y : Fin (s j₀)) :
    (R ⊗[k] S) →ₗ[k]
      ((∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) ⊗[k]
       (∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            unitR (r := r) (r' := r') i₀ i₀' x' x a ⊗ₜ[k]
            unitS (s := s) (s' := s') j₀ j₀' y' y b
          map_add' := fun b₁ b₂ => by rw [unitS_add, tmul_add]
          map_smul' := fun c b => by rw [unitS_smul, RingHom.id_apply, tmul_smul] }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b
        exact (by rw [unitR_add, add_tmul] :
          unitR i₀ i₀' x' x (a₁ + a₂) ⊗ₜ[k] unitS j₀ j₀' y' y b =
          unitR i₀ i₀' x' x a₁ ⊗ₜ[k] unitS j₀ j₀' y' y b +
          unitR i₀ i₀' x' x a₂ ⊗ₜ[k] unitS j₀ j₀' y' y b)
      map_smul' := fun c a => by
        apply LinearMap.ext; intro b
        exact (by rw [unitR_smul, smul_tmul'] :
          unitR i₀ i₀' x' x (c • a) ⊗ₜ[k] unitS j₀ j₀' y' y b =
          c • (unitR i₀ i₀' x' x a ⊗ₜ[k] unitS j₀ j₀' y' y b)) }

private noncomputable def dgKunnethInv (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ}
    (Φ : ∀ p p' : Fin N × Fin M,
      Matrix (Fin (r' p'.1) × Fin (s' p'.2)) (Fin (r p.1) × Fin (s p.2)) (R ⊗[k] S)) :
    ((∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) ⊗[k]
     (∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)) :=
  ∑ p : Fin N × Fin M, ∑ p' : Fin N × Fin M,
    ∑ u : Fin (r' p'.1) × Fin (s' p'.2), ∑ v : Fin (r p.1) × Fin (s p.2),
      ksign (((p'.2.1 : ℤ) - (p.2.1 : ℤ)) * (p.1.1 : ℤ)) •
        embedCell k R S p.1 p'.1 p.2 p'.2 u.1 v.1 u.2 v.2 (Φ p p' u v)

private lemma dgKunneth_embedCell (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ}
    (i₀ i₀' : Fin N) (j₀ j₀' : Fin M)
    (x' : Fin (r' i₀')) (x : Fin (r i₀))
    (y' : Fin (s' j₀')) (y : Fin (s j₀)) (t : R ⊗[k] S)
    (p p' : Fin N × Fin M)
    (u : Fin (r' p'.1) × Fin (s' p'.2)) (v : Fin (r p.1) × Fin (s p.2)) :
    dgKunneth k R S (embedCell k R S i₀ i₀' j₀ j₀' x' x y' y t) p p' u v =
      if p.1 = i₀ ∧ p'.1 = i₀' ∧ p.2 = j₀ ∧ p'.2 = j₀' ∧
         u.1.1 = x'.1 ∧ v.1.1 = x.1 ∧ u.2.1 = y'.1 ∧ v.2.1 = y.1 then
        ksign (((p'.2.1 : ℤ) - (p.2.1 : ℤ)) * (p.1.1 : ℤ)) • t
      else 0 := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Pi.zero_apply, Matrix.zero_apply, smul_zero, ite_self]
  | tmul a b =>
    simp only [embedCell, dgKunneth, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_apply, kronMat, Matrix.of_apply, unitR, unitS]
    by_cases h : p.1 = i₀ ∧ p'.1 = i₀' ∧ p.2 = j₀ ∧ p'.2 = j₀' ∧
        u.1.1 = x'.1 ∧ v.1.1 = x.1 ∧ u.2.1 = y'.1 ∧ v.2.1 = y.1
    · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    · simp only [h, ↓reduceIte]
      by_cases hL : p.1 = i₀ ∧ p'.1 = i₀' ∧ u.1.1 = x'.1 ∧ v.1.1 = x.1
      · have hR : ¬ (p.2 = j₀ ∧ p'.2 = j₀' ∧ u.2.1 = y'.1 ∧ v.2.1 = y.1) := by
          intro hR
          exact h ⟨hL.1, hL.2.1, hR.1, hR.2.1, hL.2.2.1, hL.2.2.2, hR.2.2.1, hR.2.2.2⟩
        simp [hL, hR]
      · simp [hL]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, Pi.add_apply, Matrix.add_apply, ih₁, ih₂]
    split_ifs <;> simp [smul_add]

private lemma dgKunneth_bijective (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S]
    {N M : ℕ} {r r' : Fin N → ℕ} {s s' : Fin M → ℕ} :
    Function.Bijective (dgKunneth k R S (r := r) (r' := r') (s := s) (s' := s')) := by
  refine ⟨?_, ?_⟩
  · -- Injectivity via left inverse dgKunnethInv
    have hLeft : ∀ z : ((∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R) ⊗[k]
        (∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)),
        dgKunnethInv k R S (dgKunneth k R S z) = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero =>
        simp [dgKunnethInv]
      | add z₁ z₂ ih₁ ih₂ =>
        have hAdd : ∀ Φ₁ Φ₂,
            dgKunnethInv k R S (r := r) (r' := r') (s := s) (s' := s') (Φ₁ + Φ₂) =
            dgKunnethInv k R S Φ₁ + dgKunnethInv k R S Φ₂ := by
          intro Φ₁ Φ₂
          simp only [dgKunnethInv, Pi.add_apply, Matrix.add_apply, map_add, smul_add,
            Finset.sum_add_distrib]
        rw [map_add, hAdd, ih₁, ih₂]
      | tmul φ ψ =>
        unfold dgKunnethInv
        have hstep : ∀ (p p' : Fin N × Fin M)
            (u : Fin (r' p'.1) × Fin (s' p'.2)) (v : Fin (r p.1) × Fin (s p.2)),
            ksign (((p'.2.1 : ℤ) - (p.2.1 : ℤ)) * (p.1.1 : ℤ)) •
              embedCell k R S p.1 p'.1 p.2 p'.2 u.1 v.1 u.2 v.2
                (dgKunneth k R S (φ ⊗ₜ[k] ψ) p p' u v) =
            unitR (r := r) (r' := r') p.1 p'.1 u.1 v.1 (φ p.1 p'.1 u.1 v.1) ⊗ₜ[k]
            unitS (s := s) (s' := s') p.2 p'.2 u.2 v.2 (ψ p.2 p'.2 u.2 v.2) := by
          intro p p' u v
          simp only [dgKunneth, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.smul_apply, kronMat, Matrix.of_apply, map_zsmul, ksign_smul_cancel,
            embedCell]
        simp_rw [hstep]
        conv_rhs => rw [decomp_R φ, decomp_S ψ]
        simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro i _
        simp_rw [Fintype.sum_prod_type]
        calc
          ∑ j_1 : Fin M, ∑ i' : Fin N, ∑ j' : Fin M,
              ∑ x' : Fin (r' i'), ∑ y' : Fin (s' j'),
              ∑ x : Fin (r i), ∑ y : Fin (s j_1),
                unitR i i' x' x (φ i i' x' x) ⊗ₜ[k] unitS j_1 j' y' y (ψ j_1 j' y' y)
            = ∑ i' : Fin N, ∑ j_1 : Fin M, ∑ j' : Fin M,
              ∑ x' : Fin (r' i'), ∑ y' : Fin (s' j'),
              ∑ x : Fin (r i), ∑ y : Fin (s j_1),
                unitR i i' x' x (φ i i' x' x) ⊗ₜ[k] unitS j_1 j' y' y (ψ j_1 j' y' y) := by
              rw [Finset.sum_comm]
          _ = ∑ i' : Fin N, ∑ x' : Fin (r' i'), ∑ x : Fin (r i),
              ∑ j_1 : Fin M, ∑ j' : Fin M, ∑ y' : Fin (s' j'), ∑ y : Fin (s j_1),
                unitR i i' x' x (φ i i' x' x) ⊗ₜ[k] unitS j_1 j' y' y (ψ j_1 j' y' y) := by
              apply Finset.sum_congr rfl; intro i' _
              trans ∑ j_1 : Fin M, ∑ x' : Fin (r' i'), ∑ x : Fin (r i),
                ∑ j' : Fin M, ∑ y' : Fin (s' j'), ∑ y : Fin (s j_1),
                  unitR i i' x' x (φ i i' x' x) ⊗ₜ[k] unitS j_1 j' y' y (ψ j_1 j' y' y)
              · apply Finset.sum_congr rfl; intro j_1 _
                trans ∑ j' : Fin M, ∑ x' : Fin (r' i'), ∑ x : Fin (r i),
                  ∑ y' : Fin (s' j'), ∑ y : Fin (s j_1),
                    unitR i i' x' x (φ i i' x' x) ⊗ₜ[k] unitS j_1 j' y' y (ψ j_1 j' y' y)
                · apply Finset.sum_congr rfl; intro j' _
                  apply Finset.sum_congr rfl; intro x' _
                  rw [Finset.sum_comm]
                · rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro x' _
                  rw [Finset.sum_comm]
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro x' _
                rw [Finset.sum_comm]
    exact Function.LeftInverse.injective hLeft
  · -- Surjectivity via right inverse dgKunnethInv
    intro Φ
    refine ⟨dgKunnethInv k R S Φ, ?_⟩
    funext p p'; ext u v
    simp only [dgKunnethInv, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
      matrix_sum_apply, Matrix.smul_apply, dgKunneth_embedCell]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single p']
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp only [and_self, ↓reduceIte, ksign_smul_cancel]
          · intro v₀ _ hv₀
            by_cases h : v.1.1 = v₀.1.1 ∧ v.2.1 = v₀.2.1
            · exact absurd (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)) hv₀
            · by_cases h1 : v.1.1 = v₀.1.1
              · have h2 : v.2.1 ≠ v₀.2.1 := fun h2 => h ⟨h1, h2⟩
                simp [h2]
              · simp [h1]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u₀ _ hu₀
          apply Finset.sum_eq_zero; intro v₀ _
          by_cases h : u.1.1 = u₀.1.1 ∧ u.2.1 = u₀.2.1
          · exact absurd (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)) hu₀
          · by_cases h1 : u.1.1 = u₀.1.1
            · have h2 : u.2.1 ≠ u₀.2.1 := fun h2 => h ⟨h1, h2⟩
              simp [h2]
            · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro p₀' _ hp₀'
        apply Finset.sum_eq_zero; intro u₀ _
        apply Finset.sum_eq_zero; intro v₀ _
        by_cases h1 : p'.1 = p₀'.1
        · have h2 : p'.2 ≠ p₀'.2 := fun h2 => hp₀' (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p₀ _ hp₀
      apply Finset.sum_eq_zero; intro p₀' _
      apply Finset.sum_eq_zero; intro u₀ _
      apply Finset.sum_eq_zero; intro v₀ _
      by_cases h1 : p.1 = p₀.1
      · have h2 : p.2 ≠ p₀.2 := fun h2 => hp₀ (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2b: Grading preservation and differential commutation -/

private lemma part2_dgKunneth :
    ∀ (k R S : Type) [CommRing k] [CommRing R] [CommRing S]
      [Algebra k R] [Algebra k S]
      (N M : ℕ) (r r' : Fin N → ℕ) (s s' : Fin M → ℕ)
      (dF : ∀ i i' : Fin N, Matrix (Fin (r i')) (Fin (r i)) R)
      (dF' : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r' i)) R)
      (dG : ∀ j j' : Fin M, Matrix (Fin (s j')) (Fin (s j)) S)
      (dG' : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s' j)) S),
    IsCochainComplex (fun i : Fin N => i.1) dF →
    IsCochainComplex (fun i : Fin N => i.1) dF' →
    IsCochainComplex (fun j : Fin M => j.1) dG →
    IsCochainComplex (fun j : Fin M => j.1) dG' →
      Function.Bijective (dgKunneth k R S (r := r) (r' := r') (s := s) (s' := s')) ∧
      (∀ (φ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
         (ψ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
         (p q : ℤ),
        IsHomog (fun i : Fin N => i.1) φ p →
        IsHomog (fun j : Fin M => j.1) ψ q →
          IsHomog (fun u : Fin N × Fin M => u.1.1 + u.2.1)
            (dgKunneth k R S (φ ⊗ₜ[k] ψ)) (p + q) ∧
          dgHomDiff (fun u : Fin N × Fin M => u.1.1 + u.2.1)
            (dBox k R S dF dG) (dBox k R S dF' dG')
            (dgKunneth k R S (φ ⊗ₜ[k] ψ)) =
          dgKunneth k R S
            ((dgHomDiff (fun i : Fin N => i.1) dF dF' φ) ⊗ₜ[k] ψ +
             ksign p • (φ ⊗ₜ[k] (dgHomDiff (fun j : Fin M => j.1) dG dG' ψ)))) := by
  intro k R S _ _ _ _ _ N M r r' s s' dF dF' dG dG' hF hF' hG hG'
  refine ⟨dgKunneth_bijective k R S, ?_⟩
  intro φ ψ p q hφ hψ
  refine ⟨?_, ?_⟩
  · -- Grading preservation
    intro u u' hdeg
    ext x y
    simp only [dgKunneth, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.smul_apply, kronMat, Matrix.of_apply, Matrix.zero_apply]
    by_cases h1 : (u'.1.1 : ℤ) = (u.1.1 : ℤ) + p
    · have h2 : (u'.2.1 : ℤ) ≠ (u.2.1 : ℤ) + q := by
        intro h2; apply hdeg; push_cast; omega
      rw [hψ u.2 u'.2 h2, Matrix.zero_apply, tmul_zero, smul_zero]
    · rw [hφ u.1 u'.1 h1, Matrix.zero_apply, zero_tmul, smul_zero]
  · -- Strict commutation with dg-differentials
    funext a b; ext x y
    simp only [dgHomDiff, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, matrix_sum_apply,
      Matrix.mul_apply, dgKunneth, TensorProduct.lift.tmul, LinearMap.coe_mk,
      AddHom.coe_mk, kronMat, Matrix.of_apply, dBox]
    -- Split LHS first sum (dBox' * κ) into horizontal (dF') and vertical (dG')
    have hL1 : ∑ c : Fin N × Fin M, ∑ w : Fin (r' c.1) × Fin (s' c.2),
        ((if c.2 = b.2 ∧ x.2.1 = w.2.1 then dF' c.1 b.1 x.1 w.1 ⊗ₜ[k] (1 : S) else 0) +
         (if c.1 = b.1 ∧ x.1.1 = w.1.1 then
           ksign (c.1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG' c.2 b.2 x.2 w.2) else 0)) *
        (ksign (((c.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
          (φ a.1 c.1 w.1 y.1 ⊗ₜ[k] ψ a.2 c.2 w.2 y.2)) =
        ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
          ((∑ i₁ : Fin N, ∑ u₁ : Fin (r' i₁), dF' i₁ b.1 x.1 u₁ * φ a.1 i₁ u₁ y.1) ⊗ₜ[k]
            ψ a.2 b.2 x.2 y.2) +
        ksign p • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
          (φ a.1 b.1 x.1 y.1 ⊗ₜ[k]
            (∑ j₁ : Fin M, ∑ v₁ : Fin (s' j₁), dG' j₁ b.2 x.2 v₁ * ψ a.2 j₁ v₁ y.2))) := by
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · -- Horizontal dF' term
        rw [Fintype.sum_prod_type]
        trans ∑ i₁ : Fin N,
          ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
            ((∑ u₁ : Fin (r' i₁), dF' i₁ b.1 x.1 u₁ * φ a.1 i₁ u₁ y.1) ⊗ₜ[k]
              ψ a.2 b.2 x.2 y.2)
        · apply Finset.sum_congr rfl; intro i₁ _
          dsimp only
          rw [Finset.sum_eq_single b.2]
          · rw [Fintype.sum_prod_type]
            trans ∑ u₁ : Fin (r' i₁),
              ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
                ((dF' i₁ b.1 x.1 u₁ * φ a.1 i₁ u₁ y.1) ⊗ₜ[k] ψ a.2 b.2 x.2 y.2)
            · apply Finset.sum_congr rfl; intro u₁ _
              dsimp only
              rw [Finset.sum_eq_single x.2]
              · simp only [and_self, ↓reduceIte, mul_smul_comm,
                  Algebra.TensorProduct.tmul_mul_tmul, one_mul]
              · intro v₁ _ hv₁
                have hne : x.2.1 ≠ v₁.1 := fun h => hv₁ (Fin.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [← Finset.smul_sum, ← TensorProduct.sum_tmul]
          · intro j₁ _ hj₁
            apply Finset.sum_eq_zero; intro w _; simp [hj₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [← Finset.smul_sum, ← TensorProduct.sum_tmul]
      · -- Vertical dG' term
        rw [Fintype.sum_prod_type_right]
        trans ∑ j₁ : Fin M,
          ksign p • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
            (φ a.1 b.1 x.1 y.1 ⊗ₜ[k]
              (∑ v₁ : Fin (s' j₁), dG' j₁ b.2 x.2 v₁ * ψ a.2 j₁ v₁ y.2)))
        · apply Finset.sum_congr rfl; intro j₁ _
          dsimp only
          rw [Finset.sum_eq_single b.1]
          · rw [Fintype.sum_prod_type_right]
            trans ∑ v₁ : Fin (s' j₁),
              ksign p • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
                (φ a.1 b.1 x.1 y.1 ⊗ₜ[k] (dG' j₁ b.2 x.2 v₁ * ψ a.2 j₁ v₁ y.2)))
            · apply Finset.sum_congr rfl; intro v₁ _
              dsimp only
              rw [Finset.sum_eq_single x.1]
              · simp only [and_self, ↓reduceIte, smul_mul_assoc, mul_smul_comm,
                  Algebra.TensorProduct.tmul_mul_tmul, one_mul, ksign_smul_smul]
                by_cases h1 : (b.1.1 : ℤ) = (a.1.1 : ℤ) + p
                · by_cases h2 : b.2.1 = j₁.1 + 1
                  · congr 2
                    have h2z : (b.2.1 : ℤ) = (j₁.1 : ℤ) + 1 := by exact_mod_cast h2
                    rw [h1, h2z]
                    ring
                  · rw [hG'.1 j₁ b.2 h2, Matrix.zero_apply, zero_mul, tmul_zero,
                      smul_zero, smul_zero]
                · rw [hφ a.1 b.1 h1, Matrix.zero_apply, zero_tmul, smul_zero, smul_zero]
              · intro u₁ _ hu₁
                have hne : x.1.1 ≠ u₁.1 := fun h => hu₁ (Fin.ext h.symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [← Finset.smul_sum, ← TensorProduct.tmul_sum]
          · intro i₁ _ hi₁
            apply Finset.sum_eq_zero; intro w _; simp [hi₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [← Finset.smul_sum, ← TensorProduct.tmul_sum]
    -- Split LHS second sum (κ * dBox) into horizontal (dF) and vertical (dG)
    have hL2 : ksign (((b.1.1 + b.2.1 : ℕ) : ℤ) - ((a.1.1 + a.2.1 : ℕ) : ℤ) - 1) •
        ∑ c : Fin N × Fin M, ∑ w : Fin (r c.1) × Fin (s c.2),
          (ksign (((b.2.1 : ℤ) - (c.2.1 : ℤ)) * (c.1.1 : ℤ)) •
            (φ c.1 b.1 x.1 w.1 ⊗ₜ[k] ψ c.2 b.2 x.2 w.2)) *
          ((if a.2 = c.2 ∧ w.2.1 = y.2.1 then dF a.1 c.1 w.1 y.1 ⊗ₜ[k] (1 : S) else 0) +
           (if a.1 = c.1 ∧ w.1.1 = y.1.1 then
             ksign (a.1.1 : ℤ) • ((1 : R) ⊗ₜ[k] dG a.2 c.2 w.2 y.2) else 0)) =
        ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
          ((ksign ((b.1.1 : ℤ) - (a.1.1 : ℤ) - 1) •
            ∑ i₁ : Fin N, ∑ u₁ : Fin (r i₁), φ i₁ b.1 x.1 u₁ * dF a.1 i₁ u₁ y.1) ⊗ₜ[k]
            ψ a.2 b.2 x.2 y.2) +
        ksign p • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
          (φ a.1 b.1 x.1 y.1 ⊗ₜ[k] (ksign ((b.2.1 : ℤ) - (a.2.1 : ℤ) - 1) •
            ∑ j₁ : Fin M, ∑ v₁ : Fin (s j₁), ψ j₁ b.2 x.2 v₁ * dG a.2 j₁ v₁ y.2))) := by
      simp only [mul_add, Finset.sum_add_distrib, smul_add]
      congr 1
      · -- Horizontal dF term
        rw [Fintype.sum_prod_type, Finset.smul_sum]
        trans ∑ i₁ : Fin N,
          ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
            (ksign ((b.1.1 : ℤ) - (a.1.1 : ℤ) - 1) •
              ((∑ u₁ : Fin (r i₁), φ i₁ b.1 x.1 u₁ * dF a.1 i₁ u₁ y.1) ⊗ₜ[k]
                ψ a.2 b.2 x.2 y.2))
        · apply Finset.sum_congr rfl; intro i₁ _
          dsimp only
          rw [Finset.sum_eq_single a.2]
          · rw [Fintype.sum_prod_type, Finset.smul_sum]
            trans ∑ u₁ : Fin (r i₁),
              ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
                (ksign ((b.1.1 : ℤ) - (a.1.1 : ℤ) - 1) •
                  ((φ i₁ b.1 x.1 u₁ * dF a.1 i₁ u₁ y.1) ⊗ₜ[k] ψ a.2 b.2 x.2 y.2))
            · apply Finset.sum_congr rfl; intro u₁ _
              dsimp only
              rw [Finset.sum_eq_single y.2]
              · simp only [and_self, ↓reduceIte, smul_mul_assoc,
                  Algebra.TensorProduct.tmul_mul_tmul, mul_one, ksign_smul_smul]
                by_cases h1 : i₁.1 = a.1.1 + 1
                · have h1z : (i₁.1 : ℤ) = (a.1.1 : ℤ) + 1 := by exact_mod_cast h1
                  congr 1
                  push_cast
                  rw [h1z]
                  have hev : ∀ n m : ℤ, ksign (n + 2 * m) = ksign n := by
                    intro n m
                    rw [ksign_add]
                    have hm : ksign (2 * m) = 1 := by
                      unfold ksign; simp
                    rw [hm, mul_one]
                  have hexp : ((b.1.1 : ℤ) + (b.2.1 : ℤ) - ((a.1.1 : ℤ) + (a.2.1 : ℤ)) - 1 +
                      ((b.2.1 : ℤ) - (a.2.1 : ℤ)) * ((a.1.1 : ℤ) + 1)) =
                      (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ) +
                        ((b.1.1 : ℤ) - (a.1.1 : ℤ) - 1)) + 2 * ((b.2.1 : ℤ) - (a.2.1 : ℤ)) := by
                    ring
                  rw [hexp, hev]
                · rw [hF.1 a.1 i₁ h1, Matrix.zero_apply, mul_zero, zero_tmul,
                    smul_zero, smul_zero]
              · intro v₁ _ hv₁
                have hne : v₁.1 ≠ y.2.1 := fun h => hv₁ (Fin.ext h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [← Finset.smul_sum, ← TensorProduct.sum_tmul]
          · intro j₁ _ hj₁
            apply Finset.sum_eq_zero; intro w _
            simp [Ne.symm hj₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [← Finset.smul_sum, ← TensorProduct.sum_tmul, smul_tmul']
      · -- Vertical dG term
        rw [Fintype.sum_prod_type_right, Finset.smul_sum]
        trans ∑ j₁ : Fin M,
          ksign p • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
            (ksign ((b.2.1 : ℤ) - (a.2.1 : ℤ) - 1) •
              (φ a.1 b.1 x.1 y.1 ⊗ₜ[k]
                (∑ v₁ : Fin (s j₁), ψ j₁ b.2 x.2 v₁ * dG a.2 j₁ v₁ y.2))))
        · apply Finset.sum_congr rfl; intro j₁ _
          dsimp only
          rw [Finset.sum_eq_single a.1]
          · rw [Fintype.sum_prod_type_right, Finset.smul_sum]
            trans ∑ v₁ : Fin (s j₁),
              ksign p • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
                (ksign ((b.2.1 : ℤ) - (a.2.1 : ℤ) - 1) •
                  (φ a.1 b.1 x.1 y.1 ⊗ₜ[k] (ψ j₁ b.2 x.2 v₁ * dG a.2 j₁ v₁ y.2))))
            · apply Finset.sum_congr rfl; intro v₁ _
              dsimp only
              rw [Finset.sum_eq_single y.1]
              · simp only [and_self, ↓reduceIte, smul_mul_assoc, mul_smul_comm,
                  Algebra.TensorProduct.tmul_mul_tmul, mul_one, ksign_smul_smul]
                by_cases h1 : (b.1.1 : ℤ) = (a.1.1 : ℤ) + p
                · by_cases h2 : j₁.1 = a.2.1 + 1
                  · have h2z : (j₁.1 : ℤ) = (a.2.1 : ℤ) + 1 := by exact_mod_cast h2
                    congr 2
                    push_cast
                    rw [h1, h2z]
                    ring
                  · rw [hG.1 a.2 j₁ h2, Matrix.zero_apply, mul_zero, tmul_zero,
                      smul_zero, smul_zero]
                · rw [hφ a.1 b.1 h1, Matrix.zero_apply, zero_tmul, smul_zero, smul_zero]
              · intro u₁ _ hu₁
                have hne : u₁.1 ≠ y.1.1 := fun h => hu₁ (Fin.ext h)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [← Finset.smul_sum, ← TensorProduct.tmul_sum]
          · intro i₁ _ hi₁
            apply Finset.sum_eq_zero; intro w _
            simp [Ne.symm hi₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [← Finset.smul_sum, ← TensorProduct.tmul_sum, tmul_smul]
    rw [hL1, hL2]
    simp only [sub_tmul, tmul_sub, smul_sub]
    abel

/-! ### Part 3: dg-functoriality (Koszul-signed graded composition law) -/

private lemma part3_composition :
    ∀ (k R S : Type) [CommRing k] [CommRing R] [CommRing S]
      [Algebra k R] [Algebra k S]
      (N M : ℕ) (r r' r'' : Fin N → ℕ) (s s' s'' : Fin M → ℕ)
      (φ₁ : ∀ i i' : Fin N, Matrix (Fin (r'' i')) (Fin (r' i)) R)
      (φ₂ : ∀ i i' : Fin N, Matrix (Fin (r' i')) (Fin (r i)) R)
      (ψ₁ : ∀ j j' : Fin M, Matrix (Fin (s'' j')) (Fin (s' j)) S)
      (ψ₂ : ∀ j j' : Fin M, Matrix (Fin (s' j')) (Fin (s j)) S)
      (p₂ q₁ : ℤ),
    IsHomog (fun i : Fin N => i.1) φ₂ p₂ →
    IsHomog (fun j : Fin M => j.1) ψ₁ q₁ →
      dgHomComp (dgKunneth k R S (φ₁ ⊗ₜ[k] ψ₁)) (dgKunneth k R S (φ₂ ⊗ₜ[k] ψ₂)) =
      ksign (q₁ * p₂) • dgKunneth k R S ((dgHomComp φ₁ φ₂) ⊗ₜ[k] (dgHomComp ψ₁ ψ₂)) := by
  intro k R S _ _ _ _ _ N M r r' r'' s s' s'' φ₁ φ₂ ψ₁ ψ₂ p₂ q₁ hφ₂ hψ₁
  funext a b; ext x y
  simp only [dgHomComp, Pi.smul_apply, Matrix.smul_apply, matrix_sum_apply,
    dgKunneth, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (i₁ : Fin N) (j₁ : Fin M),
      ((ksign (((b.2.1 : ℤ) - (j₁.1 : ℤ)) * (i₁.1 : ℤ)) •
          kronMat k R S (φ₁ i₁ b.1) (ψ₁ j₁ b.2)) *
        (ksign (((j₁.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
          kronMat k R S (φ₂ a.1 i₁) (ψ₂ a.2 j₁))) x y =
      ksign (q₁ * p₂) • (ksign (((b.2.1 : ℤ) - (a.2.1 : ℤ)) * (a.1.1 : ℤ)) •
        (((φ₁ i₁ b.1 * φ₂ a.1 i₁) x.1 y.1) ⊗ₜ[k] ((ψ₁ j₁ b.2 * ψ₂ a.2 j₁) x.2 y.2))) := by
    intro i₁ j₁
    simp only [Matrix.mul_apply, Matrix.smul_apply, kronMat, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      ksign_smul_smul, ← Finset.smul_sum]
    have hfactor : ∑ u₁ : Fin (r' i₁), ∑ v₁ : Fin (s' j₁),
        (φ₁ i₁ b.1 x.1 u₁ * φ₂ a.1 i₁ u₁ y.1) ⊗ₜ[k]
        (ψ₁ j₁ b.2 x.2 v₁ * ψ₂ a.2 j₁ v₁ y.2) =
        ((φ₁ i₁ b.1 * φ₂ a.1 i₁) x.1 y.1) ⊗ₜ[k] ((ψ₁ j₁ b.2 * ψ₂ a.2 j₁) x.2 y.2) := by
      simp_rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, Matrix.mul_apply]
    rw [hfactor]
    by_cases h1 : (i₁.1 : ℤ) = (a.1.1 : ℤ) + p₂
    · by_cases h2 : (b.2.1 : ℤ) = (j₁.1 : ℤ) + q₁
      · congr 2
        have h2' : (b.2.1 : ℤ) - (j₁.1 : ℤ) = q₁ := by omega
        rw [h1, h2']
        have h3 : (b.2.1 : ℤ) - (a.2.1 : ℤ) = q₁ + ((j₁.1 : ℤ) - (a.2.1 : ℤ)) := by omega
        rw [h3]
        ring
      · simp [hψ₁ j₁ b.2 h2]
    · simp [hφ₂ a.1 i₁ h1]
  simp_rw [hterm, ← Finset.smul_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
  simp only [kronMat, Matrix.of_apply, matrix_sum_apply]

/-! ### Part 4: Necessity of perfectness (non-surjectivity on `ℕ →₀ k`) -/

private lemma nonPerfectKunneth_bounded (k : Type*) [CommRing k]
    (z : ((ℕ →₀ k) →ₗ[k] k) ⊗[k] (ℕ →₀ k)) :
    ∃ N : ℕ, ∀ (w : ℕ →₀ k) (n : ℕ), N ≤ n → nonPerfectKunneth k z w n = 0 := by
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, fun _ _ _ => by simp⟩
  | tmul f v =>
    refine ⟨v.support.sup id + 1, fun w n hn => ?_⟩
    simp only [nonPerfectKunneth, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hnot : n ∉ v.support := by
      intro hmem
      have hle : n ≤ v.support.sup id := Finset.le_sup (f := id) hmem
      omega
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, hN₁⟩
    rcases ih₂ with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun w n hn => ?_⟩
    rw [map_add, LinearMap.add_apply, Finsupp.coe_add, Pi.add_apply,
      hN₁ w n (le_trans (le_max_left _ _) hn),
      hN₂ w n (le_trans (le_max_right _ _) hn), add_zero]

private lemma part4_nonperfect :
    ∀ (k : Type) [CommRing k] [Nontrivial k],
      ¬ Function.Surjective (nonPerfectKunneth k) := by
  intro k _ _ hSurj
  obtain ⟨z, hz⟩ := hSurj LinearMap.id
  obtain ⟨N, hN⟩ := nonPerfectKunneth_bounded k z
  have h0 : nonPerfectKunneth k z (Finsupp.single N (1 : k)) N = 0 :=
    hN (Finsupp.single N 1) N le_rfl
  rw [hz, LinearMap.id_apply, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

end OMA.P_mo_446567

theorem OMA.solution : type_of% @OMA.S_mo_446567.main :=
  ⟨OMA.P_mo_446567.part1_dBox,
   OMA.P_mo_446567.part1_dgHomDiff_sq,
   OMA.P_mo_446567.part2_dgKunneth,
   OMA.P_mo_446567.part3_composition,
   OMA.P_mo_446567.part4_nonperfect⟩
