import OMAStatements.S_mo_315892

namespace OMA.P_mo_315892

open OMA.S_mo_315892
open scoped BigOperators

private lemma zmod_mul_inv_cancel {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {x : ZMod ℓ} (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  have hp : Nat.Prime ℓ := Fact.out
  have hval_ne : x.val ≠ 0 := by
    intro h0
    apply hx
    rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
  have hlt : x.val < ℓ := ZMod.val_lt x
  have hcop : Nat.Coprime x.val ℓ :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd =>
      Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne) hdvd) hlt).symm
  rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]

private lemma zmod_inv_mul_cancel {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {x : ZMod ℓ} (hx : x ≠ 0) :
    x⁻¹ * x = 1 := by
  rw [mul_comm, zmod_mul_inv_cancel hx]

private def stdVec {n ℓ : ℕ} (i : Fin n) : Fin n → ZMod ℓ :=
  fun j => if j = i then 1 else 0

private lemma exists_ne_zero {n ℓ : ℕ} {v : Fin n → ZMod ℓ} (hv : v ≠ 0) :
    ∃ i : Fin n, v i ≠ 0 := by
  by_contra h
  apply hv
  funext i
  by_contra hi
  exact h ⟨i, hi⟩

private lemma stdWeil_stdVec_zero_one {ℓ g : ℕ} (hg : 1 ≤ g) :
    stdWeil g ℓ (stdVec ⟨0, by omega⟩) (stdVec ⟨1, by omega⟩) = 1 := by
  unfold stdWeil
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [stdVec]
  · intro k _ hk
    have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
    have h1 : (⟨2 * k.1, by omega⟩ : Fin (2 * g)) ≠ ⟨0, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ≠ ⟨0, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp [stdVec, h1, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma stdWeil_exists_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ)
    (P : Fin (2 * g) → ZMod ℓ) (hP : P ≠ 0) :
    ∃ Q, stdWeil g ℓ P Q = 1 := by
  rcases exists_ne_zero hP with ⟨i, hi⟩
  let k : Fin g := ⟨i.1 / 2, by omega⟩
  by_cases heven : i.1 % 2 = 0
  · have hi_eq : (⟨2 * k.1, by omega⟩ : Fin (2 * g)) = i := Fin.ext (by dsimp [k]; omega)
    refine ⟨vSmul (P i)⁻¹ (stdVec ⟨2 * k.1 + 1, by omega⟩), ?_⟩
    unfold stdWeil
    rw [Finset.sum_eq_single k]
    · have hne : i ≠ ⟨2 * k.1 + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only [k] at hv; omega
      simp only [vSmul, stdVec, hi_eq, ↓reduceIte, hne, mul_zero, sub_zero, mul_one]
      exact zmod_mul_inv_cancel hi
    · intro m _ hm
      have hne1 : (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * g)) ≠ ⟨2 * k.1 + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; exact hm (Fin.ext (by omega))
      have hne2 : (⟨2 * m.1, by omega⟩ : Fin (2 * g)) ≠ ⟨2 * k.1 + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [vSmul, stdVec, hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hi_eq : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) = i := Fin.ext (by dsimp [k]; omega)
    refine ⟨vSmul (-(P i)⁻¹) (stdVec ⟨2 * k.1, by omega⟩), ?_⟩
    unfold stdWeil
    rw [Finset.sum_eq_single k]
    · have hne : i ≠ ⟨2 * k.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only [k] at hv; omega
      simp only [vSmul, stdVec, hi_eq, ↓reduceIte, hne, mul_zero, zero_sub, mul_one,
        mul_neg, neg_neg]
      exact zmod_mul_inv_cancel hi
    · intro m _ hm
      have hne1 : (⟨2 * m.1 + 1, by omega⟩ : Fin (2 * g)) ≠ ⟨2 * k.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hne2 : (⟨2 * m.1, by omega⟩ : Fin (2 * g)) ≠ ⟨2 * k.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; exact hm (Fin.ext (by omega))
      simp [vSmul, stdVec, hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma zmod_mul_sum {ι : Type} [DecidableEq ι] {ℓ : ℕ} (s : Finset ι) (c : ZMod ℓ)
    (f : ι → ZMod ℓ) : c * ∑ k ∈ s, f k = ∑ k ∈ s, c * f k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

private lemma stdWeil_isWeilPairing (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) :
    IsWeilPairing g ℓ (stdWeil g ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ v
    unfold stdWeil vAdd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_mul, add_mul, sub_add_sub_comm]
  · intro c u v
    unfold stdWeil vSmul
    rw [zmod_mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, mul_assoc, mul_assoc]
  · intro u v₁ v₂
    unfold stdWeil vAdd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_add, sub_add_sub_comm]
  · intro c u v
    unfold stdWeil vSmul
    rw [zmod_mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_sub, mul_left_comm (u _) c, mul_left_comm (u _) c]
  · intro u
    unfold stdWeil
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [mul_comm (u ⟨2 * k.1 + 1, by omega⟩), sub_self]
  · intro u hu
    rcases stdWeil_exists_one ℓ g u hu with ⟨v, hv⟩
    exact ⟨v, by rw [hv]; exact one_ne_zero⟩

private lemma weil_skew {g ℓ : ℕ}
    {ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ}
    (hω : IsWeilPairing g ℓ ω) (u v : Fin (2 * g) → ZMod ℓ) :
    ω v u = -ω u v := by
  have h := hω.2.2.2.2.1 (vAdd u v)
  rw [hω.1, hω.2.2.1, hω.2.2.1, hω.2.2.2.2.1 u, hω.2.2.2.2.1 v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma weil_span2_formula {g ℓ : ℕ}
    {ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ}
    (hω : IsWeilPairing g ℓ ω) (P Q : Fin (2 * g) → ZMod ℓ) (a₁ b₁ a₂ b₂ : ZMod ℓ) :
    ω (vAdd (vSmul a₁ P) (vSmul b₁ Q)) (vAdd (vSmul a₂ P) (vSmul b₂ Q)) =
      (a₁ * b₂ - b₁ * a₂) * ω P Q := by
  rw [hω.1, hω.2.2.1, hω.2.2.1,
    hω.2.1, hω.2.2.2.1, hω.2.1, hω.2.2.2.1,
    hω.2.1, hω.2.2.2.1, hω.2.1, hω.2.2.2.1,
    hω.2.2.2.2.1 P, hω.2.2.2.2.1 Q, weil_skew hω P Q]
  simp only [mul_zero, zero_add, add_zero, mul_neg, sub_mul, mul_assoc]
  rw [sub_eq_add_neg]

private lemma part2_span2_criterion (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ)
    (ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ)
    (hω : IsWeilPairing g ℓ ω) (P Q : Fin (2 * g) → ZMod ℓ) (hli : LinIndep2 P Q) :
    (∀ a₁ b₁ a₂ b₂ : ZMod ℓ,
      vAdd (vSmul a₁ P) (vSmul b₁ Q) = vAdd (vSmul a₂ P) (vSmul b₂ Q) →
      a₁ = a₂ ∧ b₁ = b₂) ∧
    ((∃ u ∈ span2 P Q, ∃ v ∈ span2 P Q, ω u v ≠ 0) ↔ ω P Q ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro a₁ b₁ a₂ b₂ heq
    have hzero : vAdd (vSmul (a₁ - a₂) P) (vSmul (b₁ - b₂) Q) = 0 := by
      funext i
      have hi := congrFun heq i
      simp only [vAdd, vSmul, Pi.zero_apply] at hi ⊢
      rw [sub_mul, sub_mul, sub_add_sub_comm, hi, sub_self]
    have hab := hli (a₁ - a₂) (b₁ - b₂) hzero
    exact ⟨sub_eq_zero.mp hab.1, sub_eq_zero.mp hab.2⟩
  · constructor
    · rintro ⟨u, ⟨a₁, b₁, rfl⟩, v, ⟨a₂, b₂, rfl⟩, hne⟩ h0
      apply hne
      rw [weil_span2_formula hω P Q a₁ b₁ a₂ b₂, h0, mul_zero]
    · intro hne
      have hP : P ∈ span2 P Q := ⟨1, 0, by funext i; simp [vAdd, vSmul]⟩
      have hQ : Q ∈ span2 P Q := ⟨0, 1, by funext i; simp [vAdd, vSmul]⟩
      exact ⟨P, hP, Q, hQ, hne⟩

private lemma part3_genus_one (ℓ : ℕ) [Fact (Nat.Prime ℓ)]
    (ω : (Fin (2 * 1) → ZMod ℓ) → (Fin (2 * 1) → ZMod ℓ) → ZMod ℓ)
    (hω : IsWeilPairing 1 ℓ ω) (P Q : Fin (2 * 1) → ZMod ℓ) (hli : LinIndep2 P Q) :
    ω P Q ≠ 0 := by
  let i0 : Fin (2 * 1) := ⟨0, by omega⟩
  let i1 : Fin (2 * 1) := ⟨1, by omega⟩
  have hdet : P i0 * Q i1 - P i1 * Q i0 ≠ 0 := by
    intro h0
    have hmul : P i0 * Q i1 = P i1 * Q i0 := sub_eq_zero.mp h0
    by_cases hp0 : P i0 = 0
    · by_cases hp1 : P i1 = 0
      · have hP0 : vAdd (vSmul 1 P) (vSmul 0 Q) = 0 := by
          funext i
          have : i = i0 ∨ i = i1 := by
            rcases i with ⟨v, hv⟩
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · left; rfl
            · right; rfl
          rcases this with rfl | rfl <;> simp [vAdd, vSmul, hp0, hp1]
        exact one_ne_zero (hli 1 0 hP0).1
      · have hlin : vAdd (vSmul (Q i1) P) (vSmul (-P i1) Q) = 0 := by
          funext i
          have : i = i0 ∨ i = i1 := by
            rcases i with ⟨v, hv⟩
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · left; rfl
            · right; rfl
          rcases this with rfl | rfl
          · simp only [vAdd, vSmul, Pi.zero_apply, hp0, mul_zero, zero_add, neg_mul]
            rw [hp0, zero_mul] at hmul
            rw [← hmul, neg_zero]
          · simp only [vAdd, vSmul, Pi.zero_apply, neg_mul]
            rw [mul_comm (Q i1) (P i1), add_neg_cancel]
        have hneg := (hli (Q i1) (-P i1) hlin).2
        exact hp1 (neg_eq_zero.mp hneg)
    · have hlin : vAdd (vSmul (Q i0) P) (vSmul (-P i0) Q) = 0 := by
        funext i
        have : i = i0 ∨ i = i1 := by
          rcases i with ⟨v, hv⟩
          have : v = 0 ∨ v = 1 := by omega
          rcases this with rfl | rfl
          · left; rfl
          · right; rfl
        rcases this with rfl | rfl
        · simp only [vAdd, vSmul, Pi.zero_apply, neg_mul]
          rw [mul_comm (Q i0) (P i0), add_neg_cancel]
        · simp only [vAdd, vSmul, Pi.zero_apply, neg_mul]
          rw [mul_comm (Q i0) (P i1), ← hmul, add_neg_cancel]
      have hneg := (hli (Q i0) (-P i0) hlin).2
      exact hp0 (neg_eq_zero.mp hneg)
  have hPne : P ≠ 0 := by
    intro hP0
    have h1 : vAdd (vSmul 1 P) (vSmul 0 Q) = 0 := by
      funext i; simp [vAdd, vSmul, hP0]
    exact one_ne_zero (hli 1 0 h1).1
  rcases hω.2.2.2.2.2 P hPne with ⟨v, hv⟩
  let d := P i0 * Q i1 - P i1 * Q i0
  let a := d⁻¹ * (v i0 * Q i1 - v i1 * Q i0)
  let b := d⁻¹ * (P i0 * v i1 - P i1 * v i0)
  have hv_mem : v ∈ span2 P Q := by
    refine ⟨a, b, ?_⟩
    funext i
    have : i = i0 ∨ i = i1 := by
      rcases i with ⟨k, hk⟩
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · left; rfl
      · right; rfl
    rcases this with rfl | rfl
    · simp only [vAdd, vSmul, a, b]
      have hnum : (v i0 * Q i1 - v i1 * Q i0) * P i0 + (P i0 * v i1 - P i1 * v i0) * Q i0 =
          d * v i0 := by
        dsimp only [d]
        rw [sub_mul, sub_mul, sub_mul]
        have h1 : v i0 * Q i1 * P i0 = P i0 * Q i1 * v i0 := by
          rw [mul_comm (v i0), mul_assoc, mul_comm (v i0), ← mul_assoc, mul_comm (Q i1)]
        have h2 : v i1 * Q i0 * P i0 = P i0 * v i1 * Q i0 := by
          rw [mul_comm (v i1), mul_assoc, mul_comm (v i1), ← mul_assoc, mul_comm (Q i0),
            mul_assoc, mul_comm (Q i0), ← mul_assoc]
        have h3 : P i1 * v i0 * Q i0 = P i1 * Q i0 * v i0 := by
          rw [mul_assoc, mul_comm (v i0), ← mul_assoc]
        rw [h1, h2, h3, sub_add_sub_cancel]
      rw [mul_assoc, mul_assoc, ← mul_add, hnum, ← mul_assoc, zmod_inv_mul_cancel hdet, one_mul]
    · simp only [vAdd, vSmul, a, b]
      have hnum : (v i0 * Q i1 - v i1 * Q i0) * P i1 + (P i0 * v i1 - P i1 * v i0) * Q i1 =
          d * v i1 := by
        dsimp only [d]
        rw [sub_mul, sub_mul, sub_mul]
        have h1 : v i0 * Q i1 * P i1 = P i1 * v i0 * Q i1 := by
          rw [mul_comm (v i0 * Q i1), ← mul_assoc]
        have h2 : v i1 * Q i0 * P i1 = P i1 * Q i0 * v i1 := by
          rw [mul_comm (v i1 * Q i0), ← mul_assoc, mul_assoc (P i1), mul_comm (v i1), ← mul_assoc]
        have h3 : P i0 * v i1 * Q i1 = P i0 * Q i1 * v i1 := by
          rw [mul_assoc, mul_comm (v i1), ← mul_assoc]
        rw [h1, h2, h3, add_comm (P i1 * v i0 * Q i1 - P i1 * Q i0 * v i1),
          sub_add_sub_cancel]
      rw [mul_assoc, mul_assoc, ← mul_add, hnum, ← mul_assoc, zmod_inv_mul_cancel hdet, one_mul]
  have hP_mem : P ∈ span2 P Q := ⟨1, 0, by funext i; simp [vAdd, vSmul]⟩
  exact (part2_span2_criterion ℓ 1 ω hω P Q hli).2.mp ⟨P, hP_mem, v, hv_mem, hv⟩

private lemma part4_isotropic_higher_genus (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) (hg : 2 ≤ g) :
    ∃ P Q : Fin (2 * g) → ZMod ℓ,
      LinIndep2 P Q ∧
      ∀ m : ZMod ℓ, ∀ u ∈ span2 P Q, ∀ v ∈ span2 P Q, m * stdWeil g ℓ u v = 0 := by
  let P : Fin (2 * g) → ZMod ℓ := stdVec ⟨0, by omega⟩
  let Q : Fin (2 * g) → ZMod ℓ := stdVec ⟨2, by omega⟩
  refine ⟨P, Q, ?_, ?_⟩
  · intro a b h0
    have h0' := congrFun h0 ⟨0, by omega⟩
    have h2' := congrFun h0 ⟨2, by omega⟩
    have hne02 : (⟨0, by omega⟩ : Fin (2 * g)) ≠ ⟨2, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne20 : (⟨2, by omega⟩ : Fin (2 * g)) ≠ ⟨0, by omega⟩ := hne02.symm
    simp only [vAdd, vSmul, P, Q, stdVec, Pi.zero_apply, ↓reduceIte, hne02, hne20,
      mul_one, mul_zero, add_zero, zero_add] at h0' h2'
    exact ⟨h0', h2'⟩
  · intro m u hu v hv
    rcases hu with ⟨a₁, b₁, rfl⟩
    rcases hv with ⟨a₂, b₂, rfl⟩
    rw [weil_span2_formula (stdWeil_isWeilPairing ℓ g) P Q a₁ b₁ a₂ b₂]
    have hPQ : stdWeil g ℓ P Q = 0 := by
      unfold stdWeil
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ≠ ⟨0, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * g)) ≠ ⟨2, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp [P, Q, stdVec, h1, h2]
    rw [hPQ, mul_zero, mul_zero]

private def swapIdx {n : ℕ} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

private lemma swapIdx_invol {n : ℕ} (i j k : Fin n) : swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; simp
    · simp [Ne.symm hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

private def swapVec {n ℓ : ℕ} (i j : Fin n) (v : Fin n → ZMod ℓ) : Fin n → ZMod ℓ :=
  fun k => v (swapIdx i j k)

private lemma swapVec_add {n ℓ : ℕ} (i j : Fin n) (u v : Fin n → ZMod ℓ) :
    swapVec i j (vAdd u v) = vAdd (swapVec i j u) (swapVec i j v) := rfl

private lemma swapVec_smul {n ℓ : ℕ} (i j : Fin n) (c : ZMod ℓ) (u : Fin n → ZMod ℓ) :
    swapVec i j (vSmul c u) = vSmul c (swapVec i j u) := rfl

private lemma swapVec_invol {n ℓ : ℕ} (i j : Fin n) (v : Fin n → ZMod ℓ) :
    swapVec i j (swapVec i j v) = v := by
  funext k; unfold swapVec; rw [swapIdx_invol]

private def pivotMap {n ℓ : ℕ} (p : Fin n) (w v : Fin n → ZMod ℓ) : Fin n → ZMod ℓ :=
  fun k => if k = p then (w p)⁻¹ * v p else v k - (w p)⁻¹ * w k * v p

private def pivotInv {n ℓ : ℕ} (p : Fin n) (w v : Fin n → ZMod ℓ) : Fin n → ZMod ℓ :=
  fun k => if k = p then w p * v p else v k + w k * v p

private lemma pivotMap_add {n ℓ : ℕ} (p : Fin n) (w u v : Fin n → ZMod ℓ) :
    pivotMap p w (vAdd u v) = vAdd (pivotMap p w u) (pivotMap p w v) := by
  funext k
  unfold pivotMap vAdd
  dsimp only
  split_ifs
  · rw [mul_add]
  · rw [mul_add, sub_add_sub_comm]

private lemma pivotMap_smul {n ℓ : ℕ} (p : Fin n) (w : Fin n → ZMod ℓ) (c : ZMod ℓ)
    (u : Fin n → ZMod ℓ) :
    pivotMap p w (vSmul c u) = vSmul c (pivotMap p w u) := by
  funext k
  unfold pivotMap vSmul
  dsimp only
  split_ifs
  · rw [mul_left_comm]
  · rw [mul_sub, mul_left_comm ((w p)⁻¹ * w k) c]

private lemma pivotMap_left_inv {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (p : Fin n)
    {w : Fin n → ZMod ℓ} (hw : w p ≠ 0) (v : Fin n → ZMod ℓ) :
    pivotInv p w (pivotMap p w v) = v := by
  funext k
  unfold pivotInv pivotMap
  by_cases hk : k = p
  · subst hk
    simp only [↓reduceIte, ← mul_assoc, zmod_mul_inv_cancel hw, one_mul]
  · simp only [hk, ↓reduceIte]
    have h1 : w k * ((w p)⁻¹ * v p) = (w p)⁻¹ * w k * v p := by
      rw [← mul_assoc, mul_comm (w k)]
    rw [h1, sub_add_cancel]

private lemma pivotMap_right_inv {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (p : Fin n)
    {w : Fin n → ZMod ℓ} (hw : w p ≠ 0) (v : Fin n → ZMod ℓ) :
    pivotMap p w (pivotInv p w v) = v := by
  funext k
  unfold pivotMap pivotInv
  by_cases hk : k = p
  · subst hk
    simp only [↓reduceIte, ← mul_assoc, zmod_inv_mul_cancel hw, one_mul]
  · simp only [hk, ↓reduceIte]
    have h1 : (w p)⁻¹ * w k * (w p * v p) = w k * v p := by
      rw [mul_assoc ((w p)⁻¹), mul_comm (w k), ← mul_assoc ((w p)⁻¹),
        ← mul_assoc ((w p)⁻¹), zmod_inv_mul_cancel hw, one_mul, mul_comm]
    rw [h1, add_sub_cancel_right]

private lemma pivotMap_self {n ℓ : ℕ} [Fact (Nat.Prime ℓ)] (p : Fin n)
    {w : Fin n → ZMod ℓ} (hw : w p ≠ 0) :
    pivotMap p w w = stdVec p := by
  funext k
  unfold pivotMap stdVec
  by_cases hk : k = p
  · subst hk
    simp only [↓reduceIte, zmod_inv_mul_cancel hw]
  · simp only [hk, ↓reduceIte]
    have h1 : (w p)⁻¹ * w k * w p = w k := by
      rw [mul_assoc, mul_comm (w k), ← mul_assoc, zmod_inv_mul_cancel hw, one_mul]
    rw [h1, sub_self]

private lemma pivotMap_stdVec_ne {n ℓ : ℕ} (p q : Fin n) (hpq : q ≠ p) (w : Fin n → ZMod ℓ) :
    pivotMap p w (stdVec q) = stdVec q := by
  funext k
  unfold pivotMap stdVec
  have hqp : p ≠ q := hpq.symm
  by_cases hk : k = p
  · subst hk; simp [hqp]
  · simp [hk, hqp]

private lemma pullback_isWeilPairing (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ)
    (T TInv : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ))
    (hadd : ∀ u v, T (vAdd u v) = vAdd (T u) (T v))
    (hsmul : ∀ c u, T (vSmul c u) = vSmul c (T u))
    (hleft : ∀ u, TInv (T u) = u)
    (hright : ∀ u, T (TInv u) = u) :
    IsWeilPairing g ℓ (fun u v => stdWeil g ℓ (T u) (T v)) := by
  have hstd := stdWeil_isWeilPairing ℓ g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ v; dsimp only; rw [hadd, hstd.1]
  · intro c u v; dsimp only; rw [hsmul, hstd.2.1]
  · intro u v₁ v₂; dsimp only; rw [hadd, hstd.2.2.1]
  · intro c u v; dsimp only; rw [hsmul, hstd.2.2.2.1]
  · intro u; exact hstd.2.2.2.2.1 (T u)
  · intro u hu
    have hTu : T u ≠ 0 := by
      intro h0
      have hT0 : T 0 = 0 := by
        have h := hsmul 0 0
        have h0s : vSmul (0 : ZMod ℓ) (0 : Fin (2 * g) → ZMod ℓ) = 0 := by
          funext i; simp [vSmul]
        rw [h0s] at h
        funext i
        have hi := congrFun h i
        simpa [vSmul] using hi
      apply hu
      have := congrArg TInv (h0.trans hT0.symm)
      rwa [hleft, hleft] at this
    rcases hstd.2.2.2.2.2 (T u) hTu with ⟨w, hw⟩
    exact ⟨TInv w, by dsimp only; rwa [hright]⟩

private lemma part5_exists_weil_pairing (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) (hg : 1 ≤ g)
    (P Q : Fin (2 * g) → ZMod ℓ) (hli : LinIndep2 P Q) :
    ∃ ω : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) → ZMod ℓ,
      IsWeilPairing g ℓ ω ∧ ω P Q = 1 := by
  let e0 : Fin (2 * g) := ⟨0, by omega⟩
  let e1 : Fin (2 * g) := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by intro h; have hv := congrArg Fin.val h; dsimp only [e0, e1] at hv; omega
  have hPne : P ≠ 0 := by
    intro hP0
    have h1 : vAdd (vSmul 1 P) (vSmul 0 Q) = 0 := by funext i; simp [vAdd, vSmul, hP0]
    exact one_ne_zero (hli 1 0 h1).1
  rcases exists_ne_zero hPne with ⟨i₀, hi₀⟩
  let P₁ := swapVec i₀ e0 P
  have hP₁0 : P₁ e0 ≠ 0 := by
    change P (swapIdx i₀ e0 e0) ≠ 0
    unfold swapIdx
    by_cases h : e0 = i₀
    · rw [if_pos h, h]; exact hi₀
    · simp [h, hi₀]
  let f₁ : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) :=
    fun v => pivotMap e0 P₁ (swapVec i₀ e0 v)
  let g₁ : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) :=
    fun v => swapVec i₀ e0 (pivotInv e0 P₁ v)
  have hf₁_add : ∀ u v, f₁ (vAdd u v) = vAdd (f₁ u) (f₁ v) := fun u v => by
    dsimp only [f₁]; rw [swapVec_add, pivotMap_add]
  have hf₁_smul : ∀ c u, f₁ (vSmul c u) = vSmul c (f₁ u) := fun c u => by
    dsimp only [f₁]; rw [swapVec_smul, pivotMap_smul]
  have hf₁_left : ∀ u, g₁ (f₁ u) = u := fun u => by
    dsimp only [f₁, g₁]; rw [pivotMap_left_inv e0 hP₁0, swapVec_invol]
  have hf₁_right : ∀ u, f₁ (g₁ u) = u := fun u => by
    dsimp only [f₁, g₁]; rw [swapVec_invol, pivotMap_right_inv e0 hP₁0]
  have hf₁P : f₁ P = stdVec e0 := pivotMap_self e0 hP₁0
  let Q₁ := f₁ Q
  have hQ₁_ne : ∃ i₁ : Fin (2 * g), i₁ ≠ e0 ∧ Q₁ i₁ ≠ 0 := by
    by_contra hall
    have hQ₁_eq : Q₁ = vSmul (Q₁ e0) (stdVec e0) := by
      funext k
      by_cases hk : k = e0
      · subst hk; simp [vSmul, stdVec]
      · simp only [vSmul, stdVec, hk, ↓reduceIte, mul_zero]
        by_contra hne
        exact hall ⟨k, hk, hne⟩
    have hlin : vAdd (vSmul (Q₁ e0) P) (vSmul (-1) Q) = 0 := by
      have hf0 : f₁ (vAdd (vSmul (Q₁ e0) P) (vSmul (-1) Q)) = 0 := by
        rw [hf₁_add, hf₁_smul, hf₁_smul, hf₁P]
        change vAdd (vSmul (Q₁ e0) (stdVec e0)) (vSmul (-1) Q₁) = 0
        rw [← hQ₁_eq]
        funext k; simp [vAdd, vSmul]
      have hfzero : f₁ 0 = 0 := by
        have h := hf₁_smul 0 0
        have h0s : vSmul (0 : ZMod ℓ) (0 : Fin (2 * g) → ZMod ℓ) = 0 := by
          funext k; simp [vSmul]
        rw [h0s] at h
        funext k
        have hk := congrFun h k
        simpa [vSmul] using hk
      have := congrArg g₁ (hf0.trans hfzero.symm)
      rwa [hf₁_left, hf₁_left] at this
    have hneg := (hli (Q₁ e0) (-1) hlin).2
    exact one_ne_zero (neg_eq_zero.mp hneg)
  rcases hQ₁_ne with ⟨i₁, hi₁0, hi₁⟩
  let Q₂ := swapVec i₁ e1 Q₁
  have hQ₂1 : Q₂ e1 ≠ 0 := by
    change Q₁ (swapIdx i₁ e1 e1) ≠ 0
    unfold swapIdx
    by_cases h : e1 = i₁
    · rw [if_pos h, h]; exact hi₁
    · simp [h, hi₁]
  let f₂ : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) :=
    fun v => pivotMap e1 Q₂ (swapVec i₁ e1 v)
  let g₂ : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) :=
    fun v => swapVec i₁ e1 (pivotInv e1 Q₂ v)
  have hf₂_add : ∀ u v, f₂ (vAdd u v) = vAdd (f₂ u) (f₂ v) := fun u v => by
    dsimp only [f₂]; rw [swapVec_add, pivotMap_add]
  have hf₂_smul : ∀ c u, f₂ (vSmul c u) = vSmul c (f₂ u) := fun c u => by
    dsimp only [f₂]; rw [swapVec_smul, pivotMap_smul]
  have hf₂_left : ∀ u, g₂ (f₂ u) = u := fun u => by
    dsimp only [f₂, g₂]; rw [pivotMap_left_inv e1 hQ₂1, swapVec_invol]
  have hf₂_right : ∀ u, f₂ (g₂ u) = u := fun u => by
    dsimp only [f₂, g₂]; rw [swapVec_invol, pivotMap_right_inv e1 hQ₂1]
  have hswap_e0 : swapVec i₁ e1 (stdVec (ℓ := ℓ) e0) = stdVec (ℓ := ℓ) e0 := by
    funext k
    unfold swapVec stdVec swapIdx
    by_cases h1 : k = i₁
    · subst h1; simp [hi₁0, he01.symm]
    · by_cases h2 : k = e1
      · subst h2; simp [h1, hi₁0, he01.symm]
      · simp [h1, h2]
  have hf₂_e0 : f₂ (stdVec e0) = stdVec e0 := by
    dsimp only [f₂]
    rw [hswap_e0, pivotMap_stdVec_ne e1 e0 he01 Q₂]
  have hf₂Q₁ : f₂ Q₁ = stdVec e1 := pivotMap_self e1 hQ₂1
  let T : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) := fun v => f₂ (f₁ v)
  let TInv : (Fin (2 * g) → ZMod ℓ) → (Fin (2 * g) → ZMod ℓ) := fun v => g₁ (g₂ v)
  refine ⟨fun u v => stdWeil g ℓ (T u) (T v), ?_, ?_⟩
  · exact pullback_isWeilPairing ℓ g T TInv
      (fun u v => by dsimp only [T]; rw [hf₁_add, hf₂_add])
      (fun c u => by dsimp only [T]; rw [hf₁_smul, hf₂_smul])
      (fun u => by dsimp only [T, TInv]; rw [hf₂_left, hf₁_left])
      (fun u => by dsimp only [T, TInv]; rw [hf₁_right, hf₂_right])
  · dsimp only [T]
    rw [hf₁P, hf₂_e0]
    change stdWeil g ℓ (stdVec e0) (f₂ Q₁) = 1
    rw [hf₂Q₁]
    exact stdWeil_stdVec_zero_one hg

end OMA.P_mo_315892

theorem OMA.solution : type_of% @OMA.S_mo_315892.main :=
  ⟨fun ℓ _ g =>
      ⟨OMA.P_mo_315892.stdWeil_isWeilPairing ℓ g,
       OMA.P_mo_315892.stdWeil_exists_one ℓ g⟩,
   fun ℓ _ g ω hω P Q hli =>
      OMA.P_mo_315892.part2_span2_criterion ℓ g ω hω P Q hli,
   fun ℓ _ ω hω P Q hli =>
      OMA.P_mo_315892.part3_genus_one ℓ ω hω P Q hli,
   fun ℓ _ g hg =>
      OMA.P_mo_315892.part4_isotropic_higher_genus ℓ g hg,
   fun ℓ _ g hg P Q hli =>
      OMA.P_mo_315892.part5_exists_weil_pairing ℓ g hg P Q hli⟩
