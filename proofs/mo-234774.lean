import OMAStatements.S_mo_234774
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_234774

namespace OMA.P_mo_234774

/-!
Proof of `OMA.S_mo_234774.main`:
Given a chain map `f : A → B` between based free chain complexes over a ring `R`
with `A` of finite support, if `Cone(f)` is simple homotopy equivalent to `0`, then
`A` and `B` are simple homotopy equivalent via the chain of simple equivalences:
`A ≃_s A ⊕ 0 ≃_s A ⊕ Cone(f) ≅_s Cyl(f) ≅_s B ⊕ Cone(-id_A) ≃_s B ⊕ 0 ≃_s B`.
-/

section Helpers

variable {R : Type*}

private lemma sigma_eq_of_rank_eq {r₁ r₂ : ℕ → ℕ} (hr : ∀ n, r₁ n = r₂ n)
    (d₁ : ∀ n, Matrix (Fin (r₁ n)) (Fin (r₁ (n + 1))) R)
    (d₂ : ∀ n, Matrix (Fin (r₂ n)) (Fin (r₂ (n + 1))) R)
    (hd : ∀ n (i : Fin (r₁ n)) (j : Fin (r₁ (n + 1))),
      d₁ n i j = d₂ n ⟨i.1, (hr n) ▸ i.2⟩ ⟨j.1, (hr (n + 1)) ▸ j.2⟩) :
    (⟨r₁, d₁⟩ : Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) = ⟨r₂, d₂⟩ := by
  obtain rfl : r₁ = r₂ := funext hr
  congr 1
  funext n
  ext i j
  exact hd n i j

variable [Ring R]

private lemma sum_fin_cast {m n : ℕ} (h : m = n) (f : Fin m → R) :
    ∑ i : Fin m, f i = ∑ j : Fin n, f ⟨j.1, h ▸ j.2⟩ := by
  subst h
  rfl

private lemma sum_fin_add_eq {m a b : ℕ} (h : m = a + b) (f : Fin m → R) :
    ∑ i : Fin m, f i =
      (∑ k : Fin a, f ⟨(Fin.castAdd b k).1, h ▸ (Fin.castAdd b k).2⟩) +
      (∑ k : Fin b, f ⟨(Fin.natAdd a k).1, h ▸ (Fin.natAdd a k).2⟩) := by
  subst h
  exact Fin.sum_univ_add f

private lemma transvection_mem {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : R) :
    1 + Matrix.single i j c ∈ simpleMatrices m R :=
  Submonoid.subset_closure (Or.inl (Or.inl ⟨i, j, hij, c, rfl⟩))

private lemma signFlip_mem {m : ℕ} (i : Fin m) :
    Matrix.diagonal (fun k : Fin m => if k = i then (-1 : R) else 1) ∈ simpleMatrices m R :=
  Submonoid.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))

private def permMat {m : ℕ} (σ : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => if σ j = i then (1 : R) else 0

private lemma permMat_mem {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permMat (R := R) σ ∈ simpleMatrices m R :=
  Submonoid.subset_closure (Or.inr ⟨σ, rfl⟩)

private lemma permMat_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    permMat (R := R) σ * permMat (R := R) τ = permMat (R := R) (σ * τ) := by
  ext i k
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ k)]
  · simp only [↓reduceIte, mul_one, Equiv.Perm.mul_apply]
    by_cases h : σ (τ k) = i <;> simp [h]
  · intro j _ hjk
    have : τ k ≠ j := Ne.symm hjk
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma permMat_one {m : ℕ} :
    permMat (R := R) (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i j
  simp [permMat, Matrix.one_apply, eq_comm]

private lemma permMat_mul_apply {m p : ℕ} (τ : Equiv.Perm (Fin m)) (A : Matrix (Fin m) (Fin p) R)
    (i : Fin m) (j : Fin p) : (permMat (R := R) τ * A) i j = A (τ⁻¹ i) j := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ⁻¹ i)]
  · simp
  · intro k _ hk
    have : τ k ≠ i := fun h => hk (by rw [← h]; exact (τ.symm_apply_apply k).symm)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma mul_permMat_apply {m p : ℕ} (M : Matrix (Fin m) (Fin p) R) (τ : Equiv.Perm (Fin p))
    (a : Fin m) (b : Fin p) : (M * permMat (R := R) τ) a b = M a (τ b) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ b)]
  · simp
  · intro k _ hk
    have : τ b ≠ k := Ne.symm hk
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma single_mul_single_zero {m : ℕ} (i j k l : Fin m) (hjk : j ≠ k) (c d : R) :
    Matrix.single i j c * Matrix.single k l d = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x = j
  · subst hx
    have : k ≠ x := hjk.symm
    simp [this]
  · have : j ≠ x := Ne.symm hx
    simp [this]

private lemma transvection_mul_neg {m : ℕ} (i j : Fin m) (hij : i ≠ j) (c : R) :
    (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c)) = 1 := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
    single_mul_single_zero i j i j hij.symm c (-c), add_zero, add_assoc]
  have h0 : Matrix.single i j c + Matrix.single i j (-c) = 0 := by
    ext a b
    simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> simp
  rw [h0, add_zero]

private lemma exists_inv_of_mem_simpleMatrices {m : ℕ} {M : Matrix (Fin m) (Fin m) R}
    (hM : M ∈ simpleMatrices m R) :
    ∃ N ∈ simpleMatrices m R, M * N = 1 ∧ N * M = 1 := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with (⟨i, j, hij, c, rfl⟩ | ⟨i, rfl⟩) | ⟨σ, rfl⟩
    · refine ⟨1 + Matrix.single i j (-c), transvection_mem i j hij (-c),
        transvection_mul_neg i j hij c, ?_⟩
      simpa using transvection_mul_neg i j hij (-c)
    · refine ⟨Matrix.diagonal (fun k : Fin m => if k = i then (-1 : R) else 1),
        signFlip_mem i, ?_, ?_⟩
      · ext a b
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          by_cases hai : a = i <;> simp [hai]
        · simp [hab]
      · ext a b
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          by_cases hai : a = i <;> simp [hai]
        · simp [hab]
    · refine ⟨permMat (R := R) σ⁻¹, permMat_mem σ⁻¹, ?_, ?_⟩
      · exact (permMat_mul σ σ⁻¹).trans (by simp [permMat_one])
      · exact (permMat_mul σ⁻¹ σ).trans (by simp [permMat_one])
  | one =>
    exact ⟨1, Submonoid.one_mem _, mul_one 1, one_mul 1⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨x', hx', hxx', hx'x⟩
    rcases ihy with ⟨y', hy', hyy', hy'y⟩
    refine ⟨y' * x', Submonoid.mul_mem _ hy' hx', ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc y y' x', hyy', Matrix.one_mul, hxx']
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc x' x y, hx'x, Matrix.one_mul, hy'y]

/-- Block diagonal matrix `diag(I_a, U)` of size `(a + m) × (a + m)`. -/
private def blockDiagLeftId (a : ℕ) {m : ℕ} (U : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (a + m)) (Fin (a + m)) R :=
  Matrix.of fun i j =>
    if hi : i.1 < a then
      if i.1 = j.1 then 1 else 0
    else if hj : j.1 < a then 0
    else U ⟨i.1 - a, by omega⟩ ⟨j.1 - a, by omega⟩

private lemma blockDiagLeftId_one (a m : ℕ) :
    blockDiagLeftId a (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  simp only [blockDiagLeftId, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < a
  · simp [hi, Fin.ext_iff]
  · by_cases hj : j.1 < a
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hij]
    · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
      have hiff : (i.1 - a = j.1 - a) ↔ (i.1 = j.1) := by omega
      simp [hiff]

private lemma blockDiagLeftId_mul (a : ℕ) {m : ℕ} (U V : Matrix (Fin m) (Fin m) R) :
    blockDiagLeftId a (U * V) = blockDiagLeftId a U * blockDiagLeftId a V := by
  ext i j
  simp only [blockDiagLeftId, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : i.1 < a
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki
      have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < a
    · simp only [hj, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.1 < a <;> simp [hk]
    · simp only [hj, ↓reduceDIte]
      symm
      rw [Fin.sum_univ_add]
      have hleft : ∑ k : Fin a,
          (if hk : (Fin.castAdd m k).1 < a then (0 : R)
           else U ⟨i.1 - a, by omega⟩ ⟨(Fin.castAdd m k).1 - a, by omega⟩) *
          (if hk : (Fin.castAdd m k).1 < a then (if (Fin.castAdd m k).1 = j.1 then 1 else 0)
           else V ⟨(Fin.castAdd m k).1 - a, by omega⟩ ⟨j.1 - a, by omega⟩) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [k.2]
      have hright : ∑ k : Fin m,
          (if hk : (Fin.natAdd a k).1 < a then (0 : R)
           else U ⟨i.1 - a, by omega⟩ ⟨(Fin.natAdd a k).1 - a, by omega⟩) *
          (if hk : (Fin.natAdd a k).1 < a then (if (Fin.natAdd a k).1 = j.1 then 1 else 0)
           else V ⟨(Fin.natAdd a k).1 - a, by omega⟩ ⟨j.1 - a, by omega⟩) =
          ∑ k : Fin m, U ⟨i.1 - a, by omega⟩ k * V k ⟨j.1 - a, by omega⟩ := by
        apply Finset.sum_congr rfl
        intro k _
        simp
      rw [hleft, zero_add, hright]

private lemma blockDiagLeftId_mem (a : ℕ) {m : ℕ} {U : Matrix (Fin m) (Fin m) R}
    (hU : U ∈ simpleMatrices m R) :
    blockDiagLeftId a U ∈ simpleMatrices (a + m) R := by
  induction hU using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with (⟨i, j, hij, c, rfl⟩ | ⟨i, rfl⟩) | ⟨σ, rfl⟩
    · have hne : (Fin.natAdd a i : Fin (a + m)) ≠ Fin.natAdd a j := by
        intro h
        exact hij (Fin.ext (by simpa [Fin.ext_iff] using h))
      have heq : blockDiagLeftId a (1 + Matrix.single i j c : Matrix (Fin m) (Fin m) R) =
          1 + Matrix.single (Fin.natAdd a i) (Fin.natAdd a j) c := by
        ext p q
        simp only [blockDiagLeftId, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
          Matrix.single]
        by_cases hp : p.1 < a
        · have hp' : Fin.natAdd a i ≠ p := fun h => by
            have : a + i.1 = p.1 := by simpa [Fin.ext_iff] using h
            omega
          simp [hp, hp', Fin.ext_iff]
        · by_cases hq : q.1 < a
          · have hpq : p ≠ q := fun h => hp (h ▸ hq)
            have hq' : Fin.natAdd a j ≠ q := fun h => by
              have : a + j.1 = q.1 := by simpa [Fin.ext_iff] using h
              omega
            simp [hp, hq, hpq, hq']
          · simp only [hp, hq, ↓reduceDIte, Fin.ext_iff, Fin.val_natAdd]
            have h1 : (p.1 - a = q.1 - a) ↔ (p.1 = q.1) := by omega
            have h2 : (i.1 = p.1 - a ∧ j.1 = q.1 - a) ↔ (a + i.1 = p.1 ∧ a + j.1 = q.1) := by
              omega
            simp [h1, h2]
      rw [heq]
      exact transvection_mem _ _ hne c
    · have heq : blockDiagLeftId a
          (Matrix.diagonal (fun k : Fin m => if k = i then (-1 : R) else 1)) =
          Matrix.diagonal (fun k : Fin (a + m) =>
            if k = Fin.natAdd a i then (-1 : R) else 1) := by
        ext p q
        simp only [blockDiagLeftId, Matrix.of_apply, Matrix.diagonal_apply]
        by_cases hp : p.1 < a
        · have hp' : p ≠ Fin.natAdd a i := fun h => by simp [h] at hp
          by_cases hpq : p = q
          · subst hpq; simp [hp, hp']
          · have : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
            simp [hp, hpq, this]
        · by_cases hq : q.1 < a
          · have hpq : p ≠ q := fun h => hp (h ▸ hq)
            simp [hp, hq, hpq]
          · simp only [hp, hq, ↓reduceDIte, Fin.ext_iff, Fin.val_natAdd]
            have h1 : (p.1 - a = q.1 - a) ↔ (p.1 = q.1) := by omega
            have h2 : (p.1 - a = i.1) ↔ (p.1 = a + i.1) := by omega
            simp [h1, h2]
      rw [heq]
      exact signFlip_mem (Fin.natAdd a i)
    · let τ : Equiv.Perm (Fin (a + m)) :=
        { toFun := fun p =>
            if hp : p.1 < a then p else Fin.natAdd a (σ ⟨p.1 - a, by omega⟩)
          invFun := fun p =>
            if hp : p.1 < a then p else Fin.natAdd a (σ⁻¹ ⟨p.1 - a, by omega⟩)
          left_inv := fun p => by
            by_cases hp : p.1 < a
            · simp [hp]
            · simp only [hp, ↓reduceDIte]
              have h1 : ¬(Fin.natAdd a (σ ⟨p.1 - a, by omega⟩)).1 < a := by simp
              simp only [h1, ↓reduceDIte]
              have hval : (⟨(Fin.natAdd a (σ ⟨p.1 - a, by omega⟩)).1 - a, by
                  have := (Fin.natAdd a (σ ⟨p.1 - a, by omega⟩)).2; omega⟩ : Fin m) =
                  σ ⟨p.1 - a, by omega⟩ := by ext; simp
              rw [hval]
              have hsymm : σ⁻¹ (σ ⟨p.1 - a, by omega⟩) = ⟨p.1 - a, by omega⟩ :=
                σ.symm_apply_apply _
              rw [hsymm]
              ext
              simp only [Fin.val_natAdd]
              omega
          right_inv := fun p => by
            by_cases hp : p.1 < a
            · simp [hp]
            · simp only [hp, ↓reduceDIte]
              have h1 : ¬(Fin.natAdd a (σ⁻¹ ⟨p.1 - a, by omega⟩)).1 < a := by simp
              simp only [h1, ↓reduceDIte]
              have hval : (⟨(Fin.natAdd a (σ⁻¹ ⟨p.1 - a, by omega⟩)).1 - a, by
                  have := (Fin.natAdd a (σ⁻¹ ⟨p.1 - a, by omega⟩)).2; omega⟩ : Fin m) =
                  σ⁻¹ ⟨p.1 - a, by omega⟩ := by ext; simp
              rw [hval]
              have hsymm : σ (σ⁻¹ ⟨p.1 - a, by omega⟩) = ⟨p.1 - a, by omega⟩ :=
                σ.apply_symm_apply _
              rw [hsymm]
              ext
              simp only [Fin.val_natAdd]
              omega }
      have heq : blockDiagLeftId a
          (Matrix.of fun i j : Fin m => if σ j = i then (1 : R) else 0) =
          permMat (R := R) τ := by
        ext p q
        simp only [blockDiagLeftId, permMat, Matrix.of_apply]
        by_cases hp : p.1 < a
        · by_cases hq : q.1 < a
          · simp [hp, hq, τ, Fin.ext_iff, eq_comm]
          · have hne : τ q ≠ p := by
              intro h
              have h1 : (τ q).1 < a := h ▸ hp
              simp [τ, hq] at h1
            have hne' : p.1 ≠ q.1 := by omega
            simp [hp, hne, hne']
        · by_cases hq : q.1 < a
          · have hne : τ q ≠ p := by
              intro h
              have h1 : (τ q).1 = q.1 := by simp [τ, hq]
              have : p.1 = q.1 := by rw [← h, h1]
              omega
            simp [hp, hq, hne]
          · simp only [hp, hq, ↓reduceDIte, τ, Equiv.coe_fn_mk, Fin.ext_iff, Fin.val_natAdd]
            have h1 : ((σ ⟨q.1 - a, by omega⟩).1 = p.1 - a) ↔
                (a + (σ ⟨q.1 - a, by omega⟩).1 = p.1) := by omega
            simp [h1]
      rw [heq]
      exact permMat_mem τ
  | one =>
    rw [blockDiagLeftId_one]
    exact Submonoid.one_mem _
  | mul x y _ _ ihx ihy =>
    rw [blockDiagLeftId_mul]
    exact Submonoid.mul_mem _ ihx ihy

/-- Upper block-unitriangular matrix `[[I_a, M], [0, I_b]]`. -/
private def upperBlockUnitri {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
    if hi : i.1 < a then
      if hj : j.1 < a then 0 else M ⟨i.1, hi⟩ ⟨j.1 - a, by omega⟩
    else 0

private lemma upperBlockUnitri_mem {a b : ℕ} (M : Matrix (Fin a) (Fin b) R) :
    upperBlockUnitri M ∈ simpleMatrices (a + b) R := by
  have hsum : ∀ S : Finset (Fin a × Fin b),
      (1 + ∑ p ∈ S, Matrix.single (Fin.castAdd b p.1) (Fin.natAdd a p.2) (M p.1 p.2)) ∈
        simpleMatrices (a + b) R := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      exact Submonoid.one_mem _
    | @insert q s hq ih =>
      have hne : (Fin.castAdd b q.1 : Fin (a + b)) ≠ Fin.natAdd a q.2 := by
        intro h
        have h1 : q.1.1 = a + q.2.1 := by simpa [Fin.ext_iff] using h
        omega
      have hmul : (1 + Matrix.single (Fin.castAdd b q.1) (Fin.natAdd a q.2) (M q.1 q.2)) *
          (1 + ∑ p ∈ s, Matrix.single (Fin.castAdd b p.1) (Fin.natAdd a p.2) (M p.1 p.2)) =
          1 + ∑ p ∈ insert q s,
            Matrix.single (Fin.castAdd b p.1) (Fin.natAdd a p.2) (M p.1 p.2) := by
        rw [Finset.sum_insert hq, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul]
        have hzero : Matrix.single (Fin.castAdd b q.1) (Fin.natAdd a q.2) (M q.1 q.2) *
            ∑ p ∈ s, Matrix.single (Fin.castAdd b p.1) (Fin.natAdd a p.2) (M p.1 p.2) = 0 := by
          rw [Matrix.mul_sum]
          apply Finset.sum_eq_zero
          intro p _
          refine single_mul_single_zero _ _ _ _ ?_ _ _
          intro h
          have h1 : a + q.2.1 = p.1.1 := by simpa [Fin.ext_iff] using h
          omega
        rw [hzero, add_zero, add_assoc]
      rw [← hmul]
      exact Submonoid.mul_mem _ (transvection_mem _ _ hne _) ih
  have heq : upperBlockUnitri M =
      1 + ∑ p ∈ (Finset.univ : Finset (Fin a × Fin b)),
        Matrix.single (Fin.castAdd b p.1) (Fin.natAdd a p.2) (M p.1 p.2) := by
    ext i j
    simp only [upperBlockUnitri, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.single]
    congr 1
    by_cases hi : i.1 < a
    · by_cases hj : j.1 < a
      · simp only [hi, hj, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero
        intro p _
        have hne : Fin.natAdd a p.2 ≠ j := fun h => by
          have : a + p.2.1 = j.1 := by simpa [Fin.ext_iff] using h
          omega
        simp [hne]
      · simp only [hi, hj, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_single (⟨⟨i.1, hi⟩, ⟨j.1 - a, by omega⟩⟩ : Fin a × Fin b)]
        · have h1 : Fin.castAdd b (⟨i.1, hi⟩ : Fin a) = i := Fin.ext rfl
          have h2 : Fin.natAdd a (⟨j.1 - a, by omega⟩ : Fin b) = j := Fin.ext (by simp; omega)
          simp [h1, h2]
        · intro p _ hp
          have hne : ¬(Fin.castAdd b p.1 = i ∧ Fin.natAdd a p.2 = j) := by
            rintro ⟨h1, h2⟩
            apply hp
            apply Prod.ext
            · apply Fin.ext; simpa [Fin.ext_iff] using h1
            · apply Fin.ext
              have h2' : a + p.2.1 = j.1 := by simpa [Fin.ext_iff] using h2
              dsimp only; omega
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro p _
      have hne : Fin.castAdd b p.1 ≠ i := fun h => by
        have : p.1.1 = i.1 := by simpa [Fin.ext_iff] using h
        omega
      simp [hne]
  rw [heq]
  exact hsum Finset.univ

/-- Lower block-unitriangular matrix `[[I_a, 0], [M, I_b]]`. -/
private def lowerBlockUnitri {a b : ℕ} (M : Matrix (Fin b) (Fin a) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
    if hi : i.1 < a then 0
    else if hj : j.1 < a then M ⟨i.1 - a, by omega⟩ ⟨j.1, hj⟩ else 0

private lemma lowerBlockUnitri_mem {a b : ℕ} (M : Matrix (Fin b) (Fin a) R) :
    lowerBlockUnitri M ∈ simpleMatrices (a + b) R := by
  have hsum : ∀ S : Finset (Fin b × Fin a),
      (1 + ∑ p ∈ S, Matrix.single (Fin.natAdd a p.1) (Fin.castAdd b p.2) (M p.1 p.2)) ∈
        simpleMatrices (a + b) R := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      exact Submonoid.one_mem _
    | @insert q s hq ih =>
      have hne : (Fin.natAdd a q.1 : Fin (a + b)) ≠ Fin.castAdd b q.2 := by
        intro h
        have h1 : a + q.1.1 = q.2.1 := by simpa [Fin.ext_iff] using h
        omega
      have hmul : (1 + Matrix.single (Fin.natAdd a q.1) (Fin.castAdd b q.2) (M q.1 q.2)) *
          (1 + ∑ p ∈ s, Matrix.single (Fin.natAdd a p.1) (Fin.castAdd b p.2) (M p.1 p.2)) =
          1 + ∑ p ∈ insert q s,
            Matrix.single (Fin.natAdd a p.1) (Fin.castAdd b p.2) (M p.1 p.2) := by
        rw [Finset.sum_insert hq, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul]
        have hzero : Matrix.single (Fin.natAdd a q.1) (Fin.castAdd b q.2) (M q.1 q.2) *
            ∑ p ∈ s, Matrix.single (Fin.natAdd a p.1) (Fin.castAdd b p.2) (M p.1 p.2) = 0 := by
          rw [Matrix.mul_sum]
          apply Finset.sum_eq_zero
          intro p _
          refine single_mul_single_zero _ _ _ _ ?_ _ _
          intro h
          have h1 : q.2.1 = a + p.1.1 := by simpa [Fin.ext_iff] using h
          omega
        rw [hzero, add_zero, add_assoc]
      rw [← hmul]
      exact Submonoid.mul_mem _ (transvection_mem _ _ hne _) ih
  have heq : lowerBlockUnitri M =
      1 + ∑ p ∈ (Finset.univ : Finset (Fin b × Fin a)),
        Matrix.single (Fin.natAdd a p.1) (Fin.castAdd b p.2) (M p.1 p.2) := by
    ext i j
    simp only [lowerBlockUnitri, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.single]
    congr 1
    by_cases hi : i.1 < a
    · simp only [hi, ↓reduceDIte]
      symm
      apply Finset.sum_eq_zero
      intro p _
      have hne : Fin.natAdd a p.1 ≠ i := fun h => by
        have : a + p.1.1 = i.1 := by simpa [Fin.ext_iff] using h
        omega
      simp [hne]
    · by_cases hj : j.1 < a
      · simp only [hi, hj, ↓reduceDIte]
        symm
        rw [Finset.sum_eq_single (⟨⟨i.1 - a, by omega⟩, ⟨j.1, hj⟩⟩ : Fin b × Fin a)]
        · have h1 : Fin.natAdd a (⟨i.1 - a, by omega⟩ : Fin b) = i := Fin.ext (by simp; omega)
          have h2 : Fin.castAdd b (⟨j.1, hj⟩ : Fin a) = j := Fin.ext rfl
          simp [h1, h2]
        · intro p _ hp
          have hne : ¬(Fin.natAdd a p.1 = i ∧ Fin.castAdd b p.2 = j) := by
            rintro ⟨h1, h2⟩
            apply hp
            apply Prod.ext
            · apply Fin.ext
              have h1' : a + p.1.1 = i.1 := by simpa [Fin.ext_iff] using h1
              dsimp only; omega
            · apply Fin.ext; simpa [Fin.ext_iff] using h2
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · simp only [hi, hj, ↓reduceDIte]
        symm
        apply Finset.sum_eq_zero
        intro p _
        have hne : Fin.castAdd b p.2 ≠ j := fun h => by
          have : p.2.1 = j.1 := by simpa [Fin.ext_iff] using h
          omega
        simp [hne]
  rw [heq]
  exact hsum Finset.univ

/-- Diagonal sign matrix `diag(I_a, -I_b)` in `simpleMatrices (a + b) R`. -/
private def blockDiagNegRight (a b : ℕ) : Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.diagonal fun k : Fin (a + b) => if k.1 < a then (1 : R) else -1

private lemma blockDiagNegRight_mem (a b : ℕ) :
    blockDiagNegRight (R := R) a b ∈ simpleMatrices (a + b) R := by
  have haux : ∀ n (hn : n ≤ b),
      Matrix.diagonal (fun k : Fin (a + b) => if a ≤ k.1 ∧ k.1 < a + n then (-1 : R) else 1) ∈
        simpleMatrices (a + b) R := by
    intro n
    induction n with
    | zero =>
      intro _
      have : Matrix.diagonal (fun k : Fin (a + b) =>
          if a ≤ k.1 ∧ k.1 < a + 0 then (-1 : R) else 1) = 1 := by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      rw [this]
      exact Submonoid.one_mem _
    | succ n ih =>
      intro hn
      have hprev := ih (Nat.le_of_succ_le hn)
      have hflip := signFlip_mem (R := R) (⟨a + n, by omega⟩ : Fin (a + b))
      have hmul :
          Matrix.diagonal (fun k : Fin (a + b) => if a ≤ k.1 ∧ k.1 < a + n then (-1 : R) else 1) *
          Matrix.diagonal (fun k : Fin (a + b) =>
            if k = ⟨a + n, by omega⟩ then (-1 : R) else 1) =
          Matrix.diagonal (fun k : Fin (a + b) =>
            if a ≤ k.1 ∧ k.1 < a + (n + 1) then (-1 : R) else 1) := by
        ext i j
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Fin.ext_iff]
          by_cases h1 : a ≤ i.1 ∧ i.1 < a + n
          · have h2 : i.1 ≠ a + n := by omega
            have h3 : a ≤ i.1 ∧ i.1 < a + (n + 1) := by omega
            simp [h1, h2, h3]
          · by_cases h2 : i.1 = a + n
            · simp [h2]
            · have h3 : ¬(a ≤ i.1 ∧ i.1 < a + (n + 1)) := by omega
              simp [h1, h2, h3]
        · simp [hij]
      rw [← hmul]
      exact Submonoid.mul_mem _ hprev hflip
  have heq : blockDiagNegRight (R := R) a b =
      Matrix.diagonal (fun k : Fin (a + b) => if a ≤ k.1 ∧ k.1 < a + b then (-1 : R) else 1) := by
    ext i j
    simp only [blockDiagNegRight, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : i.1 < a
      · have : ¬(a ≤ i.1 ∧ i.1 < a + b) := by omega
        simp [hi]
      · have : a ≤ i.1 ∧ i.1 < a + b := ⟨by omega, i.2⟩
        simp [hi]
    · simp [hij]
  rw [heq]
  exact haux b le_rfl

end Helpers

section DirectSum

variable {R : Type*} [Ring R]

private def sumDiff {r₁ r₂ : ℕ → ℕ}
    (d₁ : ∀ n, Matrix (Fin (r₁ n)) (Fin (r₁ (n + 1))) R)
    (d₂ : ∀ n, Matrix (Fin (r₂ n)) (Fin (r₂ (n + 1))) R) (n : ℕ) :
    Matrix (Fin (r₁ n + r₂ n)) (Fin (r₁ (n + 1) + r₂ (n + 1))) R :=
  Matrix.of fun i j =>
    if hi : i.1 < r₁ n then
      if hj : j.1 < r₁ (n + 1) then d₁ n ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if hj : j.1 < r₁ (n + 1) then 0
    else d₂ n ⟨i.1 - r₁ n, by omega⟩ ⟨j.1 - r₁ (n + 1), by omega⟩

private lemma simpleStep_sum_left (rZ : ℕ → ℕ)
    (dZ : ∀ n, Matrix (Fin (rZ n)) (Fin (rZ (n + 1))) R)
    {X Y : Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R}
    (h : SimpleStep R X Y) :
    SimpleStep R ⟨fun n => rZ n + X.1 n, sumDiff dZ X.2⟩
      ⟨fun n => rZ n + Y.1 n, sumDiff dZ Y.2⟩ := by
  cases h with
  | @iso r d₁ d₂ U hU hcomm =>
    refine SimpleStep.iso (sumDiff dZ d₁) (sumDiff dZ d₂)
      (fun n => blockDiagLeftId (rZ n) (U n))
      (fun n => blockDiagLeftId_mem (rZ n) (hU n)) ?_
    intro n
    ext i j
    simp only [Matrix.mul_apply, blockDiagLeftId, sumDiff, Matrix.of_apply]
    by_cases hi : i.1 < rZ n
    · rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceDIte, ↓reduceIte, one_mul]
        by_cases hj : j.1 < rZ (n + 1)
        · symm
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hkj
            by_cases hk : k.1 < rZ (n + 1)
            · have : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
              simp [hk, this]
            · simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · symm
          simp only [hj, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.1 < rZ (n + 1)
          · have : k.1 ≠ j.1 := by omega
            simp [hk, this]
          · simp [hk]
      · intro k _ hki
        have : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm
        simp [hi, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hj : j.1 < rZ (n + 1)
      · have hlhs : ∑ k : Fin (rZ n + r n),
            (if hi : i.1 < rZ n then (if i.1 = k.1 then (1 : R) else 0)
             else if hk : k.1 < rZ n then 0
             else U n ⟨i.1 - rZ n, by omega⟩ ⟨k.1 - rZ n, by omega⟩) *
            (if hk : k.1 < rZ n then
              if hj : j.1 < rZ (n + 1) then dZ n ⟨k.1, hk⟩ ⟨j.1, hj⟩ else 0
             else if hj : j.1 < rZ (n + 1) then 0
             else d₁ n ⟨k.1 - rZ n, by omega⟩ ⟨j.1 - rZ (n + 1), by omega⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.1 < rZ n <;> simp [hi, hk, hj]
        have hrhs : ∑ k : Fin (rZ (n + 1) + r (n + 1)),
            (if hi : i.1 < rZ n then
              if hk : k.1 < rZ (n + 1) then dZ n ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0
             else if hk : k.1 < rZ (n + 1) then 0
             else d₂ n ⟨i.1 - rZ n, by omega⟩ ⟨k.1 - rZ (n + 1), by omega⟩) *
            (if hk : k.1 < rZ (n + 1) then (if k.1 = j.1 then (1 : R) else 0)
             else if hj : j.1 < rZ (n + 1) then 0
             else U (n + 1) ⟨k.1 - rZ (n + 1), by omega⟩ ⟨j.1 - rZ (n + 1), by omega⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.1 < rZ (n + 1) <;> simp [hi, hk, hj]
        exact hlhs.trans hrhs.symm
      · have hcomm_ij := congrFun (congrFun (hcomm n) ⟨i.1 - rZ n, by omega⟩)
          ⟨j.1 - rZ (n + 1), by omega⟩
        simp only [Matrix.mul_apply] at hcomm_ij
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        have hl0 : ∑ k : Fin (rZ n),
            (if hi : i.1 < rZ n then (if i.1 = (Fin.castAdd (r n) k).1 then (1 : R) else 0)
             else if hk : (Fin.castAdd (r n) k).1 < rZ n then 0
             else U n ⟨i.1 - rZ n, by omega⟩ ⟨(Fin.castAdd (r n) k).1 - rZ n, by exfalso; exact hk k.2⟩) *
            (if hk : (Fin.castAdd (r n) k).1 < rZ n then
              if hj : j.1 < rZ (n + 1) then dZ n ⟨(Fin.castAdd (r n) k).1, hk⟩ ⟨j.1, hj⟩ else 0
             else if hj : j.1 < rZ (n + 1) then 0
             else d₁ n ⟨(Fin.castAdd (r n) k).1 - rZ n, by exfalso; exact hk k.2⟩
               ⟨j.1 - rZ (n + 1), by omega⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          simp [hi, k.2]
        have hr0 : ∑ k : Fin (rZ (n + 1)),
            (if hi : i.1 < rZ n then
              if hk : (Fin.castAdd (r (n + 1)) k).1 < rZ (n + 1) then dZ n ⟨i.1, hi⟩ ⟨(Fin.castAdd (r (n + 1)) k).1, hk⟩ else 0
             else if hk : (Fin.castAdd (r (n + 1)) k).1 < rZ (n + 1) then 0
             else d₂ n ⟨i.1 - rZ n, by omega⟩ ⟨(Fin.castAdd (r (n + 1)) k).1 - rZ (n + 1), by exfalso; exact hk k.2⟩) *
            (if hk : (Fin.castAdd (r (n + 1)) k).1 < rZ (n + 1) then (if (Fin.castAdd (r (n + 1)) k).1 = j.1 then (1 : R) else 0)
             else if hj : j.1 < rZ (n + 1) then 0
             else U (n + 1) ⟨(Fin.castAdd (r (n + 1)) k).1 - rZ (n + 1), by exfalso; exact hk k.2⟩ ⟨j.1 - rZ (n + 1), by omega⟩) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          simp [hi, k.2]
        rw [hl0, hr0, zero_add, zero_add]
        have hl1 : ∑ k : Fin (r n),
            (if hi : i.1 < rZ n then (if i.1 = (Fin.natAdd (rZ n) k).1 then (1 : R) else 0)
             else if hk : (Fin.natAdd (rZ n) k).1 < rZ n then 0
             else U n ⟨i.1 - rZ n, by omega⟩ ⟨(Fin.natAdd (rZ n) k).1 - rZ n, by omega⟩) *
            (if hk : (Fin.natAdd (rZ n) k).1 < rZ n then
              if hj : j.1 < rZ (n + 1) then dZ n ⟨(Fin.natAdd (rZ n) k).1, hk⟩ ⟨j.1, hj⟩ else 0
             else if hj : j.1 < rZ (n + 1) then 0
             else d₁ n ⟨(Fin.natAdd (rZ n) k).1 - rZ n, by omega⟩
               ⟨j.1 - rZ (n + 1), by omega⟩) =
            ∑ k : Fin (r n), U n ⟨i.1 - rZ n, by omega⟩ k * d₁ n k ⟨j.1 - rZ (n + 1), by omega⟩ := by
          apply Finset.sum_congr rfl
          intro k _
          have hk : ¬(Fin.natAdd (rZ n) k).1 < rZ n := by simp
          simp [hi,hj]
        have hr1 : ∑ k : Fin (r (n + 1)),
            (if hi : i.1 < rZ n then
              if hk : (Fin.natAdd (rZ (n + 1)) k).1 < rZ (n + 1) then
                dZ n ⟨i.1, hi⟩ ⟨(Fin.natAdd (rZ (n + 1)) k).1, hk⟩ else 0
             else if hk : (Fin.natAdd (rZ (n + 1)) k).1 < rZ (n + 1) then 0
             else d₂ n ⟨i.1 - rZ n, by omega⟩ ⟨(Fin.natAdd (rZ (n + 1)) k).1 - rZ (n + 1), by omega⟩) *
            (if hk : (Fin.natAdd (rZ (n + 1)) k).1 < rZ (n + 1) then
              (if (Fin.natAdd (rZ (n + 1)) k).1 = j.1 then (1 : R) else 0)
             else if hj : j.1 < rZ (n + 1) then 0
             else U (n + 1) ⟨(Fin.natAdd (rZ (n + 1)) k).1 - rZ (n + 1), by omega⟩
               ⟨j.1 - rZ (n + 1), by omega⟩) =
            ∑ k : Fin (r (n + 1)), d₂ n ⟨i.1 - rZ n, by omega⟩ k * U (n + 1) k ⟨j.1 - rZ (n + 1), by omega⟩ := by
          apply Finset.sum_congr rfl
          intro k _
          have hk : ¬(Fin.natAdd (rZ (n + 1)) k).1 < rZ (n + 1) := by simp
          simp [hi,hj]
        rw [hl1, hr1, hcomm_ij]
  | @expand r d k =>
    have hrank_exp : ∀ n, rZ n + expandRank r k n = expandRank (fun n => rZ n + r n) k n := fun n => by
      by_cases h : n = k ∨ n = k + 1
      · simp [expandRank, h]; omega
      · simp [expandRank, h]
    have heq : (⟨fun n => rZ n + expandRank r k n, sumDiff dZ (expandDiff d k)⟩ :
        Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) =
        ⟨expandRank (fun n => rZ n + r n) k, expandDiff (sumDiff dZ d) k⟩ := by
      refine sigma_eq_of_rank_eq hrank_exp _ _ (fun n i j => ?_)
      simp only [sumDiff, expandDiff, Matrix.of_apply]
      by_cases hi1 : i.1 < rZ n
      · have hi2 : i.1 < rZ n + r n := by omega
        by_cases hj1 : j.1 < rZ (n + 1)
        · have hj2 : j.1 < rZ (n + 1) + r (n + 1) := by omega
          simp [hi1, hi2, hj1, hj2]
        · by_cases hj2 : j.1 < rZ (n + 1) + r (n + 1) <;> simp [hi1, hi2, hj1, hj2]
      · by_cases hi2 : i.1 < rZ n + r n
        · have hi3 : i.1 - rZ n < r n := by omega
          by_cases hj1 : j.1 < rZ (n + 1)
          · have hj2 : j.1 < rZ (n + 1) + r (n + 1) := by omega
            simp [hi1, hi2, hj1, hj2]
          · by_cases hj2 : j.1 < rZ (n + 1) + r (n + 1)
            · have hj3 : j.1 - rZ (n + 1) < r (n + 1) := by omega
              simp [hi1, hi2, hi3, hj1, hj2, hj3]
            · have hj3 : ¬(j.1 - rZ (n + 1) < r (n + 1)) := by omega
              simp [hi1, hi2, hi3, hj1, hj2, hj3]
        · have hi3 : ¬(i.1 - rZ n < r n) := by omega
          by_cases hj1 : j.1 < rZ (n + 1)
          · have hne : j.1 ≠ rZ (n + 1) + r (n + 1) := by omega
            simp [hi1, hi2,hj1, hne]
          · simp only [hi1, hi2, hi3, hj1, ↓reduceDIte]
            have hiff : (n = k ∧ j.1 - rZ (n + 1) = r (n + 1)) ↔
                (n = k ∧ j.1 = rZ (n + 1) + r (n + 1)) := by
              constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, by omega⟩
            simp [hiff]
    rw [heq]
    exact SimpleStep.expand (sumDiff dZ d) k

private lemma simpleEquiv_sum_left (rZ : ℕ → ℕ)
    (dZ : ∀ n, Matrix (Fin (rZ n)) (Fin (rZ (n + 1))) R)
    {X Y : Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R}
    (h : SimpleHomotopyEquiv R X Y) :
    SimpleHomotopyEquiv R ⟨fun n => rZ n + X.1 n, sumDiff dZ X.2⟩
      ⟨fun n => rZ n + Y.1 n, sumDiff dZ Y.2⟩ := by
  induction h with
  | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (simpleStep_sum_left rZ dZ hstep)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private lemma sum_zero_right_eq (r : ℕ → ℕ)
    (d : ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) :
    (⟨fun n => r n + 0, sumDiff d (fun _ => 0)⟩ :
      Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) = ⟨r, d⟩ := by
  apply sigma_eq_of_rank_eq (fun _ => Nat.add_zero _)
  intro n i j
  have hi : i.1 < r n := by omega
  have hj : j.1 < r (n + 1) := by omega
  simp [sumDiff]

end DirectSum

section Contractibility

variable {R : Type*} [Ring R]

private def IsContractible
    (X : Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) : Prop :=
  ∃ s : ∀ n, Matrix (Fin (X.1 (n + 1))) (Fin (X.1 n)) R,
    X.2 0 * s 0 = 1 ∧
    ∀ n, X.2 (n + 1) * s (n + 1) + s n * X.2 n = 1

private lemma isContractible_zero :
    IsContractible (R := R) ⟨fun _ => 0, fun _ => 0⟩ := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · ext i; exact i.elim0
  · intro n; ext i; exact i.elim0

private lemma isContractible_iff_of_simpleStep
    {X Y : Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R}
    (h : SimpleStep R X Y) : IsContractible X ↔ IsContractible Y := by
  cases h with
  | iso d₁ d₂ U hU hcomm =>
    have hinv : ∀ n, ∃ V ∈ simpleMatrices _ R, U n * V = 1 ∧ V * U n = 1 :=
      fun n => exists_inv_of_mem_simpleMatrices (hU n)
    choose V _ hUV hVU using hinv
    constructor
    · rintro ⟨s, hs0, hsn⟩
      refine ⟨fun n => U (n + 1) * s n * V n, ?_, ?_⟩
      · calc d₂ 0 * (U 1 * s 0 * V 0)
            = (d₂ 0 * U 1) * s 0 * V 0 := by simp [Matrix.mul_assoc]
          _ = (U 0 * d₁ 0) * s 0 * V 0 := by rw [← hcomm 0]
          _ = U 0 * (d₁ 0 * s 0) * V 0 := by simp [Matrix.mul_assoc]
          _ = U 0 * 1 * V 0 := by rw [hs0]
          _ = 1 := by rw [Matrix.mul_one, hUV 0]
      · intro n
        calc d₂ (n + 1) * (U (n + 2) * s (n + 1) * V (n + 1)) +
              U (n + 1) * s n * V n * d₂ n
            = (d₂ (n + 1) * U (n + 2)) * s (n + 1) * V (n + 1) +
              U (n + 1) * s n * (V n * d₂ n * U (n + 1)) * V (n + 1) := by
                simp only [Matrix.mul_assoc, hUV (n + 1), Matrix.mul_one]
          _ = U (n + 1) * d₁ (n + 1) * s (n + 1) * V (n + 1) +
              U (n + 1) * s n * d₁ n * V (n + 1) := by
                rw [← hcomm (n + 1)]
                have hVd : V n * d₂ n * U (n + 1) = d₁ n := by
                  rw [Matrix.mul_assoc, ← hcomm n, ← Matrix.mul_assoc, hVU n, Matrix.one_mul]
                rw [hVd]
          _ = U (n + 1) * (d₁ (n + 1) * s (n + 1) + s n * d₁ n) * V (n + 1) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hsn n, Matrix.mul_one, hUV (n + 1)]
    · rintro ⟨s, hs0, hsn⟩
      refine ⟨fun n => V (n + 1) * s n * U n, ?_, ?_⟩
      · calc d₁ 0 * (V 1 * s 0 * U 0)
            = V 0 * (U 0 * d₁ 0) * V 1 * s 0 * U 0 := by
                simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V 0) (U 0), hVU 0, Matrix.one_mul]
          _ = V 0 * (d₂ 0 * U 1) * V 1 * s 0 * U 0 := by rw [hcomm 0]
          _ = V 0 * d₂ 0 * (U 1 * V 1) * s 0 * U 0 := by simp [Matrix.mul_assoc]
          _ = V 0 * (d₂ 0 * s 0) * U 0 := by rw [hUV 1, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = 1 := by rw [hs0, Matrix.mul_one, hVU 0]
      · intro n
        have hVd : ∀ m, V m * d₂ m = d₁ m * V (m + 1) := fun m => by
          calc V m * d₂ m = V m * d₂ m * (U (m + 1) * V (m + 1)) := by rw [hUV (m + 1), Matrix.mul_one]
            _ = V m * (d₂ m * U (m + 1)) * V (m + 1) := by simp [Matrix.mul_assoc]
            _ = V m * (U m * d₁ m) * V (m + 1) := by rw [hcomm m]
            _ = (V m * U m) * d₁ m * V (m + 1) := by simp [Matrix.mul_assoc]
            _ = d₁ m * V (m + 1) := by rw [hVU m, Matrix.one_mul]
        calc d₁ (n + 1) * (V (n + 2) * s (n + 1) * U (n + 1)) +
              V (n + 1) * s n * U n * d₁ n
            = (d₁ (n + 1) * V (n + 2)) * s (n + 1) * U (n + 1) +
              V (n + 1) * s n * (U n * d₁ n) := by simp [Matrix.mul_assoc]
          _ = V (n + 1) * d₂ (n + 1) * s (n + 1) * U (n + 1) +
              V (n + 1) * s n * (d₂ n * U (n + 1)) := by rw [← hVd (n + 1), hcomm n]
          _ = V (n + 1) * (d₂ (n + 1) * s (n + 1) + s n * d₂ n) * U (n + 1) := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hsn n, Matrix.mul_one, hVU (n + 1)]
  | @expand r d k =>
    constructor
    · rintro ⟨s, hs0, hsn⟩
      let s' : ∀ n, Matrix (Fin (expandRank r k (n + 1))) (Fin (expandRank r k n)) R :=
        fun n => Matrix.of fun i j =>
          if hi : i.1 < r (n + 1) then
            if hj : j.1 < r n then s n ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
          else
            if n = k ∧ j.1 = r n then 1 else 0
      refine ⟨s', ?_, ?_⟩
      · ext i j
        simp only [Matrix.mul_apply, expandDiff, s', Matrix.of_apply, Matrix.one_apply]
        by_cases hi : i.1 < r 0
        · by_cases hj : j.1 < r 0
          · have h0 := congrFun (congrFun hs0 ⟨i.1, hi⟩) ⟨j.1, hj⟩
            simp only [Matrix.mul_apply, Matrix.one_apply] at h0
            have hsum : ∑ l : Fin (expandRank r k 1),
                (if hi : i.1 < r 0 then
                  if hl : l.1 < r 1 then d 0 ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if 0 = k ∧ l.1 = r 1 then 1 else 0) *
                (if hl : l.1 < r 1 then
                  if hj : j.1 < r 0 then s 0 ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if 0 = k ∧ j.1 = r 0 then 1 else 0) =
                ∑ l : Fin (r 1), d 0 ⟨i.1, hi⟩ l * s 0 l ⟨j.1, hj⟩ := by
              by_cases h1 : 1 = k ∨ 1 = k + 1
              · have hrank : expandRank r k 1 = r 1 + 1 := by dsimp [expandRank]; split_ifs; omega
                rw [sum_fin_cast hrank, Fin.sum_univ_castSucc]
                simp [hi, hj]
              · have hrank : expandRank r k 1 = r 1 := by dsimp [expandRank]; split_ifs; omega
                rw [sum_fin_cast hrank]
                simp [hi, hj]
            rw [hsum, h0]
            simp [Fin.ext_iff]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp only [hij, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro l _
            by_cases hl : l.1 < r 1 <;> simp [hi, hj, hl]
        · have hk0 : k = 0 := by
            have hlt : i.1 < expandRank r k 0 := i.2
            dsimp [expandRank] at hlt
            by_cases hk0' : k = 0
            · exact hk0'
            · have hnot : ¬(0 = k ∨ 0 = k + 1) := by omega
              simp only [hnot, ↓reduceIte] at hlt
              omega
          subst hk0
          have hi_eq : i.1 = r 0 := by
            have hlt : i.1 < expandRank r 0 0 := i.2
            have h1 : expandRank r 0 0 = r 0 + 1 := by simp [expandRank]
            omega
          by_cases hj : j.1 < r 0
          · have hij : i ≠ j := fun h => hi (h ▸ hj)
            simp only [hij, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro l _
            by_cases hl : l.1 < r 1
            · have : l.1 ≠ r 1 := by omega
              simp [hi, hl, this]
            · have : j.1 ≠ r 0 := by omega
              simp [hi, hl, this]
          · have hj_eq : j.1 = r 0 := by
              have hlt : j.1 < expandRank r 0 0 := j.2
              have h1 : expandRank r 0 0 = r 0 + 1 := by simp [expandRank]
              omega
            have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
            simp only [hij, ↓reduceIte]
            rw [Finset.sum_eq_single (⟨r 1, by simp [expandRank]⟩ : Fin (expandRank r 0 1))]
            · simp [hj_eq]
            · intro l _ hl
              have : l.1 ≠ r 1 := fun h => hl (Fin.ext h)
              simp [hj, this]
            · intro h; exact absurd (Finset.mem_univ _) h
      · intro n
        ext i j
        simp only [Matrix.add_apply, Matrix.mul_apply, expandDiff, s', Matrix.of_apply,
          Matrix.one_apply]
        by_cases hi : i.1 < r (n + 1)
        · by_cases hj : j.1 < r (n + 1)
          · have hn := congrFun (congrFun (hsn n) ⟨i.1, hi⟩) ⟨j.1, hj⟩
            simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at hn
            have hsum1 : ∑ l : Fin (expandRank r k (n + 2)),
                (if hi : i.1 < r (n + 1) then
                  if hl : l.1 < r (n + 2) then d (n + 1) ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if n + 1 = k ∧ l.1 = r (n + 2) then 1 else 0) *
                (if hl : l.1 < r (n + 2) then
                  if hj : j.1 < r (n + 1) then s (n + 1) ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if n + 1 = k ∧ j.1 = r (n + 1) then 1 else 0) =
                ∑ l : Fin (r (n + 2)), d (n + 1) ⟨i.1, hi⟩ l * s (n + 1) l ⟨j.1, hj⟩ := by
              by_cases h2 : n + 2 = k ∨ n + 2 = k + 1
              · have hrank : expandRank r k (n + 2) = r (n + 2) + 1 := by
                  dsimp [expandRank]; split_ifs; omega
                rw [sum_fin_cast hrank, Fin.sum_univ_castSucc]
                simp [hi, hj]
              · have hrank : expandRank r k (n + 2) = r (n + 2) := by
                  dsimp [expandRank]; split_ifs; omega
                rw [sum_fin_cast hrank]
                simp [hi, hj]
            have hsum2 : ∑ l : Fin (expandRank r k n),
                (if hi : i.1 < r (n + 1) then
                  if hl : l.1 < r n then s n ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if n = k ∧ l.1 = r n then 1 else 0) *
                (if hl : l.1 < r n then
                  if hj : j.1 < r (n + 1) then d n ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if n = k ∧ j.1 = r (n + 1) then 1 else 0) =
                ∑ l : Fin (r n), s n ⟨i.1, hi⟩ l * d n l ⟨j.1, hj⟩ := by
              by_cases h0 : n = k ∨ n = k + 1
              · have hrank : expandRank r k n = r n + 1 := by
                  dsimp [expandRank]; split_ifs; omega
                rw [sum_fin_cast hrank, Fin.sum_univ_castSucc]
                simp [hi, hj]
              · have hrank : expandRank r k n = r n := by
                  dsimp [expandRank]; split_ifs; omega
                rw [sum_fin_cast hrank]
                simp [hi, hj]
            rw [hsum1, hsum2, hn]
            simp [Fin.ext_iff]
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            simp only [hij, ↓reduceIte]
            have h1 : ∑ l : Fin (expandRank r k (n + 2)),
                (if hi : i.1 < r (n + 1) then
                  if hl : l.1 < r (n + 2) then d (n + 1) ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if n + 1 = k ∧ l.1 = r (n + 2) then 1 else 0) *
                (if hl : l.1 < r (n + 2) then
                  if hj : j.1 < r (n + 1) then s (n + 1) ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if n + 1 = k ∧ j.1 = r (n + 1) then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro l _
              by_cases hl : l.1 < r (n + 2) <;> simp [hi, hj, hl]
            have h2 : ∑ l : Fin (expandRank r k n),
                (if hi : i.1 < r (n + 1) then
                  if hl : l.1 < r n then s n ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if n = k ∧ l.1 = r n then 1 else 0) *
                (if hl : l.1 < r n then
                  if hj : j.1 < r (n + 1) then d n ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if n = k ∧ j.1 = r (n + 1) then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro l _
              by_cases hl : l.1 < r n <;> simp [hi, hj, hl]
            rw [h1, h2, add_zero]
        · have hnk : n + 1 = k ∨ n = k := by
            have hlt : i.1 < expandRank r k (n + 1) := i.2
            dsimp [expandRank] at hlt; split_ifs at hlt <;> omega
          have hi_eq : i.1 = r (n + 1) := by
            have hlt : i.1 < expandRank r k (n + 1) := i.2
            dsimp [expandRank] at hlt; split_ifs at hlt <;> omega
          rcases hnk with hnk | hnk
          · subst hnk
            have h2 : ∑ l : Fin (expandRank r (n + 1) n),
                (if hi : i.1 < r (n + 1) then
                  if hl : l.1 < r n then s n ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if n = n + 1 ∧ l.1 = r n then 1 else 0) *
                (if hl : l.1 < r n then
                  if hj : j.1 < r (n + 1) then d n ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if n = n + 1 ∧ j.1 = r (n + 1) then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro l _
              simp [hi]
            rw [h2, add_zero]
            by_cases hj : j.1 < r (n + 1)
            · have hij : i ≠ j := fun h => hi (h ▸ hj)
              simp only [hij, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro l _
              by_cases hl : l.1 < r (n + 2)
              · have : l.1 ≠ r (n + 2) := by omega
                simp [hi, hl, this]
              · have : j.1 ≠ r (n + 1) := by omega
                simp [hi, hl, this]
            · have hj_eq : j.1 = r (n + 1) := by
                have hlt : j.1 < expandRank r (n + 1) (n + 1) := j.2
                simp only [expandRank, true_or, ↓reduceIte] at hlt; omega
              have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
              simp only [hij, ↓reduceIte]
              rw [Finset.sum_eq_single
                (⟨r (n + 2), by simp [expandRank]⟩ : Fin (expandRank r (n + 1) (n + 2)))]
              · simp [hj_eq]
              · intro l _ hl
                have : l.1 ≠ r (n + 2) := fun h => hl (Fin.ext h)
                simp [hj, this]
              · intro h; exact absurd (Finset.mem_univ _) h
          · subst hnk
            have h1 : ∑ l : Fin (expandRank r n (n + 2)),
                (if hi : i.1 < r (n + 1) then
                  if hl : l.1 < r (n + 2) then d (n + 1) ⟨i.1, hi⟩ ⟨l.1, hl⟩ else 0
                 else if n + 1 = n ∧ l.1 = r (n + 2) then 1 else 0) *
                (if hl : l.1 < r (n + 2) then
                  if hj : j.1 < r (n + 1) then s (n + 1) ⟨l.1, hl⟩ ⟨j.1, hj⟩ else 0
                 else if n + 1 = n ∧ j.1 = r (n + 1) then 1 else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro l _
              simp [hi]
            rw [h1, zero_add]
            by_cases hj : j.1 < r (n + 1)
            · have hij : i ≠ j := fun h => hi (h ▸ hj)
              simp only [hij, ↓reduceIte]
              apply Finset.sum_eq_zero
              intro l _
              by_cases hl : l.1 < r n
              · have : l.1 ≠ r n := by omega
                simp [hi, hl, this]
              · have : j.1 ≠ r (n + 1) := by omega
                simp [hi, hl, this]
            · have hj_eq : j.1 = r (n + 1) := by
                have hlt : j.1 < expandRank r n (n + 1) := j.2
                simp only [expandRank, or_true, ↓reduceIte] at hlt; omega
              have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
              simp only [hij, ↓reduceIte]
              rw [Finset.sum_eq_single
                (⟨r n, by simp [expandRank]⟩ : Fin (expandRank r n n))]
              · simp [hj_eq]
              · intro l _ hl
                have : l.1 ≠ r n := fun h => hl (Fin.ext h)
                simp [hj, this]
              · intro h; exact absurd (Finset.mem_univ _) h
    · rintro ⟨s', hs'0, hs'n⟩
      have hle : ∀ n, r n ≤ expandRank r k n := fun n => by
        dsimp [expandRank]; split_ifs <;> omega
      let s : ∀ n, Matrix (Fin (r (n + 1))) (Fin (r n)) R :=
        fun n => Matrix.of fun i j =>
          s' n ⟨i.1, Nat.lt_of_lt_of_le i.2 (hle (n + 1))⟩
               ⟨j.1, Nat.lt_of_lt_of_le j.2 (hle n)⟩
      refine ⟨s, ?_, ?_⟩
      · ext i j
        have h0 := congrFun (congrFun hs'0
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (hle 0)⟩)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (hle 0)⟩
        simp only [Matrix.mul_apply, expandDiff, Matrix.of_apply, Matrix.one_apply,
          Fin.mk.injEq] at h0
        simp only [Matrix.mul_apply, s, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
        rw [← h0]
        by_cases h1 : 1 = k ∨ 1 = k + 1
        · have hrank : expandRank r k 1 = r 1 + 1 := by dsimp [expandRank]; split_ifs; omega
          symm
          rw [sum_fin_cast hrank, Fin.sum_univ_castSucc]
          simp [i.2]
        · have hrank : expandRank r k 1 = r 1 := by dsimp [expandRank]; split_ifs; omega
          symm
          rw [sum_fin_cast hrank]
          simp [i.2]
      · intro n
        ext i j
        have hn := congrFun (congrFun (hs'n n)
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (hle (n + 1))⟩)
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (hle (n + 1))⟩
        simp only [Matrix.add_apply, Matrix.mul_apply, expandDiff, Matrix.of_apply,
          Matrix.one_apply, Fin.mk.injEq] at hn
        simp only [Matrix.add_apply, Matrix.mul_apply, s, Matrix.of_apply, Matrix.one_apply,
          Fin.ext_iff]
        rw [← hn]
        congr 1
        · by_cases h2 : n + 2 = k ∨ n + 2 = k + 1
          · have hrank : expandRank r k (n + 2) = r (n + 2) + 1 := by
              dsimp [expandRank]; split_ifs; omega
            symm
            rw [sum_fin_cast hrank, Fin.sum_univ_castSucc]
            simp [i.2]
          · have hrank : expandRank r k (n + 2) = r (n + 2) := by
              dsimp [expandRank]; split_ifs; omega
            symm
            rw [sum_fin_cast hrank]
            simp [i.2]
        · by_cases h0 : n = k ∨ n = k + 1
          · have hrank : expandRank r k n = r n + 1 := by
              dsimp [expandRank]; split_ifs; omega
            symm
            rw [sum_fin_cast hrank, Fin.sum_univ_castSucc]
            have hne : j.1 ≠ r (n + 1) := ne_of_lt j.2
            simp [j.2, hne]
          · have hrank : expandRank r k n = r n := by
              dsimp [expandRank]; split_ifs; omega
            symm
            rw [sum_fin_cast hrank]
            simp [j.2]

private lemma isContractible_of_simpleEquiv_zero
    {X : Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R}
    (h : SimpleHomotopyEquiv R X ⟨fun _ => 0, fun _ => 0⟩) :
    IsContractible X := by
  have hiff : ∀ {Y Z}, SimpleHomotopyEquiv R Y Z → (IsContractible Y ↔ IsContractible Z) := by
    intro Y Z hYZ
    induction hYZ with
    | rel _ _ hstep => exact isContractible_iff_of_simpleStep hstep
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hiff h).2 isContractible_zero

end Contractibility

section CylinderAndCone

variable {R : Type*} [Ring R]

/-- Mapping cylinder differential on `fun n => rB n + coneRank rA rA n`:
degree `0`: `B_0 ⊕ A_0`; degree `n + 1`: `B_{n+1} ⊕ (A_{n+1} ⊕ A_n)`. -/
private def cylDiff {rA rB : ℕ → ℕ}
    (dA : ∀ n, Matrix (Fin (rA n)) (Fin (rA (n + 1))) R)
    (dB : ∀ n, Matrix (Fin (rB n)) (Fin (rB (n + 1))) R)
    (f : ∀ n, Matrix (Fin (rB n)) (Fin (rA n)) R) :
    ∀ n, Matrix (Fin (rB n + coneRank rA rA n))
      (Fin (rB (n + 1) + coneRank rA rA (n + 1))) R
  | 0 => Matrix.of fun i j =>
      if hi : i.1 < rB 0 then
        if hj1 : j.1 < rB 1 then dB 0 ⟨i.1, hi⟩ ⟨j.1, hj1⟩
        else if hj2 : j.1 < rB 1 + rA 1 then 0
        else f 0 ⟨i.1, hi⟩ ⟨j.1 - (rB 1 + rA 1), by
          have h := j.2; dsimp [coneRank] at h; omega⟩
      else
        if hj1 : j.1 < rB 1 then 0
        else if hj2 : j.1 < rB 1 + rA 1 then
          dA 0 ⟨i.1 - rB 0, by have h := i.2; dsimp [coneRank] at h; omega⟩
               ⟨j.1 - rB 1, by change j.1 - rB 1 < rA 1; omega⟩
        else if i.1 - rB 0 = j.1 - (rB 1 + rA 1) then -1 else 0
  | n + 1 => Matrix.of fun i j =>
      if hi1 : i.1 < rB (n + 1) then
        if hj1 : j.1 < rB (n + 1 + 1) then dB (n + 1) ⟨i.1, hi1⟩ ⟨j.1, hj1⟩
        else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
        else f (n + 1) ⟨i.1, hi1⟩ ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
          have h := j.2; dsimp [coneRank] at h; omega⟩
      else if hi2 : i.1 < rB (n + 1) + rA (n + 1) then
        if hj1 : j.1 < rB (n + 1 + 1) then 0
        else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then
          dA (n + 1) ⟨i.1 - rB (n + 1), by omega⟩ ⟨j.1 - rB (n + 1 + 1), by omega⟩
        else if i.1 - rB (n + 1) = j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) then -1 else 0
      else
        if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
        else -(dA n ⟨i.1 - (rB (n + 1) + rA (n + 1)), by
          have h := i.2; dsimp [coneRank] at h; omega⟩
          ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
          have h := j.2; dsimp [coneRank] at h; omega⟩)

/-- `Cyl(f)` is simply isomorphic to `B ⊕ Cone(-id_A)`. -/
private lemma cyl_simpleEquiv_sum_coneNegId {rA rB : ℕ → ℕ}
    (dA : ∀ n, Matrix (Fin (rA n)) (Fin (rA (n + 1))) R)
    (dB : ∀ n, Matrix (Fin (rB n)) (Fin (rB (n + 1))) R)
    (f : ∀ n, Matrix (Fin (rB n)) (Fin (rA n)) R)
    (hf : ∀ n, dB n * f (n + 1) = f n * dA n) :
    SimpleHomotopyEquiv R
      ⟨fun n => rB n + coneRank rA rA n, cylDiff dA dB f⟩
      ⟨fun n => rB n + coneRank rA rA n,
        sumDiff dB (coneDiff dA dA (fun n => -(1 : Matrix (Fin (rA n)) (Fin (rA n)) R)))⟩ := by
  let M : ∀ n, Matrix (Fin (rB n)) (Fin (coneRank rA rA n)) R := fun n =>
    match n with
    | 0 => f 0
    | k + 1 => Matrix.of fun i j =>
        if hj : j.1 < rA (k + 1) then f (k + 1) i ⟨j.1, hj⟩ else 0
  refine Relation.EqvGen.rel _ _ (SimpleStep.iso _ _
    (fun n => upperBlockUnitri (M n))
    (fun n => upperBlockUnitri_mem (M n)) ?_)
  intro n
  cases n with
  | zero =>
    ext i j
    simp only [Matrix.mul_apply, upperBlockUnitri, M, cylDiff, sumDiff, coneDiff,
      Matrix.of_apply]
    by_cases hi : i.1 < rB 0
    · rw [Fin.sum_univ_add, Fin.sum_univ_add]
      have hl1 : ∑ k : Fin (rB 0),
          ((if i = Fin.castAdd (coneRank rA rA 0) k then (1 : R) else 0) +
           if hi : i.1 < rB 0 then if hk : (Fin.castAdd (coneRank rA rA 0) k).1 < rB 0 then 0
             else f 0 ⟨i.1, hi⟩ ⟨(Fin.castAdd (coneRank rA rA 0) k).1 - rB 0, by exfalso; exact hk k.2⟩
           else 0) *
          (if hk : (Fin.castAdd (coneRank rA rA 0) k).1 < rB 0 then
            if hj1 : j.1 < rB 1 then dB 0 ⟨(Fin.castAdd (coneRank rA rA 0) k).1, hk⟩ ⟨j.1, hj1⟩
            else if hj2 : j.1 < rB 1 + rA 1 then 0
            else f 0 ⟨(Fin.castAdd (coneRank rA rA 0) k).1, hk⟩ ⟨j.1 - (rB 1 + rA 1), by
              have h := j.2; dsimp [coneRank] at h; omega⟩
           else
            if hj1 : j.1 < rB 1 then 0
            else if hj2 : j.1 < rB 1 + rA 1 then
              dA 0 ⟨(Fin.castAdd (coneRank rA rA 0) k).1 - rB 0, by exfalso; exact hk k.2⟩
                ⟨j.1 - rB 1, by change j.1 - rB 1 < rA 1; omega⟩
            else if (Fin.castAdd (coneRank rA rA 0) k).1 - rB 0 = j.1 - (rB 1 + rA 1) then -1 else 0) =
          if hj1 : j.1 < rB 1 then dB 0 ⟨i.1, hi⟩ ⟨j.1, hj1⟩
          else if hj2 : j.1 < rB 1 + rA 1 then 0
          else f 0 ⟨i.1, hi⟩ ⟨j.1 - (rB 1 + rA 1), by
            have h := j.2; dsimp [coneRank] at h; omega⟩ := by
        rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin (rB 0))]
        · rw [if_pos (Fin.ext rfl : i = Fin.castAdd (coneRank rA rA 0) ⟨i.1, hi⟩)]
          simp [hi]
        · intro k _ hk
          have hne : i ≠ Fin.castAdd (coneRank rA rA 0) k := fun h =>
            hk (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
          simp [hne, hi, k.2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl2 : ∑ k : Fin (coneRank rA rA 0),
          ((if i = Fin.natAdd (rB 0) k then (1 : R) else 0) +
           if hi : i.1 < rB 0 then if hk : (Fin.natAdd (rB 0) k).1 < rB 0 then 0
             else f 0 ⟨i.1, hi⟩ ⟨(Fin.natAdd (rB 0) k).1 - rB 0, by have h := k.2; dsimp [coneRank] at h; simp; omega⟩
           else 0) *
          (if hk : (Fin.natAdd (rB 0) k).1 < rB 0 then
            if hj1 : j.1 < rB 1 then dB 0 ⟨(Fin.natAdd (rB 0) k).1, hk⟩ ⟨j.1, hj1⟩
            else if hj2 : j.1 < rB 1 + rA 1 then 0
            else f 0 ⟨(Fin.natAdd (rB 0) k).1, hk⟩ ⟨j.1 - (rB 1 + rA 1), by
              have h := j.2; dsimp [coneRank] at h; omega⟩
           else
            if hj1 : j.1 < rB 1 then 0
            else if hj2 : j.1 < rB 1 + rA 1 then
              dA 0 ⟨(Fin.natAdd (rB 0) k).1 - rB 0, by
                have h := k.2; dsimp [coneRank] at h; simp; omega⟩
                ⟨j.1 - rB 1, by change j.1 - rB 1 < rA 1; omega⟩
            else if (Fin.natAdd (rB 0) k).1 - rB 0 = j.1 - (rB 1 + rA 1) then -1 else 0) =
          if hj1 : j.1 < rB 1 then 0
          else if hj2 : j.1 < rB 1 + rA 1 then
            (f 0 * dA 0) ⟨i.1, hi⟩ ⟨j.1 - rB 1, by change j.1 - rB 1 < rA 1; omega⟩
          else -(f 0 ⟨i.1, hi⟩ ⟨j.1 - (rB 1 + rA 1), by
            have h := j.2; dsimp [coneRank] at h; omega⟩) := by
        by_cases hj1 : j.1 < rB 1
        · simp only [hj1, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro k _
          simp
        · by_cases hj2 : j.1 < rB 1 + rA 1
          · simp only [hj1, hj2, ↓reduceDIte, Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro k _
            have hk : ¬(Fin.natAdd (rB 0) k).1 < rB 0 := by simp
            have hne : i ≠ Fin.natAdd (rB 0) k := fun h => by
              have : i.1 = rB 0 + k.1 := by simpa [Fin.ext_iff] using h
              omega
            simp [hne, hi]; rfl
          · simp only [hj1, hj2, ↓reduceDIte]
            have hjlt : j.1 - (rB 1 + rA 1) < coneRank rA rA 0 := by
              have h := j.2; change j.1 < rB 1 + (rA 1 + rA 0) at h; dsimp [coneRank]; omega
            rw [Finset.sum_eq_single (⟨j.1 - (rB 1 + rA 1), hjlt⟩ : Fin (coneRank rA rA 0))]
            · have hne : i ≠ Fin.natAdd (rB 0) ⟨j.1 - (rB 1 + rA 1), hjlt⟩ := fun h => by
                have : i.1 = rB 0 + (j.1 - (rB 1 + rA 1)) := by simpa [Fin.ext_iff] using h
                omega
              simp [hi]
              intro h; exfalso; have : i.1 = rB 0 + (j.1 - (rB 1 + rA 1)) := by simpa [Fin.ext_iff] using h
              omega
            · intro k _ hk
              have hk' : ¬(Fin.natAdd (rB 0) k).1 < rB 0 := by simp
              have hne : k.1 ≠ j.1 - (rB 1 + rA 1) := fun h => hk (Fin.ext h)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      have hr2 : ∑ k : Fin (coneRank rA rA 1),
          (if hi : i.1 < rB 0 then
            if hk : (Fin.natAdd (rB 1) k).1 < rB 1 then
              dB 0 ⟨i.1, hi⟩ ⟨(Fin.natAdd (rB 1) k).1, hk⟩ else 0
           else if hk : (Fin.natAdd (rB 1) k).1 < rB 1 then 0
           else if hk2 : (Fin.natAdd (rB 1) k).1 - rB 1 < rA 1 then
             dA 0 ⟨i.1 - rB 0, by omega⟩ ⟨(Fin.natAdd (rB 1) k).1 - rB 1, hk2⟩
           else -(1 : Matrix (Fin (rA 0)) (Fin (rA 0)) R) ⟨i.1 - rB 0, by omega⟩
             ⟨(Fin.natAdd (rB 1) k).1 - rB 1 - rA 1, by
               have h := k.2; dsimp [coneRank] at h; omega⟩) *
          ((if Fin.natAdd (rB 1) k = j then (1 : R) else 0) +
           if hk : (Fin.natAdd (rB 1) k).1 < rB 1 then
             if hj : j.1 < rB 1 then 0
             else if hj2 : j.1 - rB 1 < rA 1 then f 1 ⟨(Fin.natAdd (rB 1) k).1, hk⟩ ⟨j.1 - rB 1, hj2⟩
             else 0
           else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hk : ¬(Fin.natAdd (rB 1) k).1 < rB 1 := by simp
        simp [hi]
      erw [hl1, hl2, hr2]
      rw [add_zero]
      by_cases hj1 : j.1 < rB 1
      · simp only [hj1, ↓reduceDIte, add_zero]
        symm
        rw [Finset.sum_eq_single (⟨j.1, hj1⟩ : Fin (rB 1))]
        · have heq : Fin.castAdd (coneRank rA rA 1) ⟨j.1, hj1⟩ = j := Fin.ext rfl
          simp [hi, hj1, heq]
        · intro k _ hk
          have hne : Fin.castAdd (coneRank rA rA 1) k ≠ j := fun h =>
            hk (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [hi,hne, k.2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hj2 : j.1 < rB 1 + rA 1
        · simp only [hj1, hj2, ↓reduceDIte, zero_add]
          rw [← hf 0]
          simp only [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          have hne : Fin.castAdd (coneRank rA rA 1) k ≠ j := fun h => by
            have : k.1 = j.1 := by simpa [Fin.ext_iff] using h
            have hk2 : k.1 < rB 1 := k.2
            omega
          have hj2' : j.1 - rB 1 < rA 1 := by omega
          simp [hi,hj2', hne, k.2]
        · simp only [hj1, hj2, ↓reduceDIte, add_neg_cancel]
          symm
          apply Finset.sum_eq_zero
          intro k _
          have hne : Fin.castAdd (coneRank rA rA 1) k ≠ j := fun h => by
            have : k.1 = j.1 := by simpa [Fin.ext_iff] using h
            have hk2 : k.1 < rB 1 := k.2
            omega
          have hj2' : ¬(j.1 - rB 1 < rA 1) := by omega
          simp [hi,hj2', hne, k.2]
    · rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceDIte, ↓reduceIte, add_zero, one_mul]
        by_cases hj1 : j.1 < rB 1
        · simp only [hj1, ↓reduceDIte]
          symm
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.1 < rB 1
          · simp [hk]
          · have hne : k ≠ j := fun h => hk (h ▸ hj1)
            simp [hk, hne]
        · simp only [hj1, ↓reduceDIte]
          symm
          rw [Finset.sum_eq_single j]
          · simp only [hj1, ↓reduceDIte, ↓reduceIte, add_zero, mul_one]
            by_cases hj2 : j.1 < rB 1 + rA 1
            · have hj2' : j.1 - rB 1 < rA 1 := by omega
              simp only [hj2, hj2', ↓reduceDIte]
              rfl
            · have hj2' : ¬(j.1 - rB 1 < rA 1) := by omega
              simp only [hj2, hj2', ↓reduceDIte]
              have hi_lt : i.1 < rB 0 + rA 0 := i.2
              have hj_lt : j.1 < rB 1 + (rA 1 + rA 0) := j.2
              by_cases heq : i.1 - rB 0 = j.1 - (rB 1 + rA 1)
              · rw [if_pos heq]
                change (-(1 : Matrix (Fin (rA 0)) (Fin (rA 0)) R))
                  ⟨i.1 - rB 0, by omega⟩ ⟨j.1 - rB 1 - rA 1, by omega⟩ = -1
                simp only [Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff]
                rw [if_pos (by omega)]
              · rw [if_neg heq]
                change (-(1 : Matrix (Fin (rA 0)) (Fin (rA 0)) R))
                  ⟨i.1 - rB 0, by omega⟩ ⟨j.1 - rB 1 - rA 1, by omega⟩ = 0
                simp only [Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff]
                rw [if_neg (by omega), neg_zero]
          · intro k _ hkj
            by_cases hk : k.1 < rB 1
            · simp [hk]
            · simp [hk, hkj]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hki
        have : i ≠ k := Ne.symm hki
        simp [hi, this]
      · intro h; exact absurd (Finset.mem_univ _) h
  | succ n =>
    ext i j
    simp only [Matrix.mul_apply, upperBlockUnitri, M, cylDiff, sumDiff, coneDiff,
      Matrix.of_apply]
    by_cases hi1 : i.1 < rB (n + 1)
    · rw [Fin.sum_univ_add, Fin.sum_univ_add]
      have hl1 : ∑ k : Fin (rB (n + 1)),
          ((if i = Fin.castAdd (coneRank rA rA (n + 1)) k then (1 : R) else 0) +
           if hi : i.1 < rB (n + 1) then
             if hk : (Fin.castAdd (coneRank rA rA (n + 1)) k).1 < rB (n + 1) then 0
             else if hk2 : (Fin.castAdd (coneRank rA rA (n + 1)) k).1 - rB (n + 1) < rA (n + 1) then
               f (n + 1) ⟨i.1, hi⟩ ⟨(Fin.castAdd _ k).1 - rB (n + 1), hk2⟩
             else 0
           else 0) *
          (if hk1 : (Fin.castAdd (coneRank rA rA (n + 1)) k).1 < rB (n + 1) then
            if hj1 : j.1 < rB (n + 1 + 1) then dB (n + 1) ⟨(Fin.castAdd _ k).1, hk1⟩ ⟨j.1, hj1⟩
            else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
            else f (n + 1) ⟨(Fin.castAdd _ k).1, hk1⟩ ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
              have h := j.2; dsimp [coneRank] at h; omega⟩
           else if hk2 : (Fin.castAdd (coneRank rA rA (n + 1)) k).1 < rB (n + 1) + rA (n + 1) then
            if hj1 : j.1 < rB (n + 1 + 1) then 0
            else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then
              dA (n + 1) ⟨(Fin.castAdd (coneRank rA rA (n + 1)) k).1 - rB (n + 1), by exfalso; exact hk1 k.2⟩ ⟨j.1 - rB (n + 1 + 1), by omega⟩
            else if (Fin.castAdd (coneRank rA rA (n + 1)) k).1 - rB (n + 1) = j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) then -1 else 0
           else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
           else -(dA n ⟨(Fin.castAdd (coneRank rA rA (n + 1)) k).1 - (rB (n + 1) + rA (n + 1)), by
              exfalso; exact hk1 k.2⟩
             ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
              have h := j.2; dsimp [coneRank] at h; omega⟩)) =
          if hj1 : j.1 < rB (n + 1 + 1) then dB (n + 1) ⟨i.1, hi1⟩ ⟨j.1, hj1⟩
          else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
          else f (n + 1) ⟨i.1, hi1⟩ ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
            have h := j.2; dsimp [coneRank] at h; omega⟩ := by
        rw [Finset.sum_eq_single (⟨i.1, hi1⟩ : Fin (rB (n + 1)))]
        · rw [if_pos (Fin.ext rfl : i = Fin.castAdd (coneRank rA rA (n + 1)) ⟨i.1, hi1⟩)]
          simp [hi1]
        · intro k _ hk
          have hne : i ≠ Fin.castAdd (coneRank rA rA (n + 1)) k := fun h =>
            hk (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
          simp [hne, hi1, k.2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl2 : ∑ k : Fin (coneRank rA rA (n + 1)),
          ((if i = Fin.natAdd (rB (n + 1)) k then (1 : R) else 0) +
           if hi : i.1 < rB (n + 1) then
             if hk : (Fin.natAdd (rB (n + 1)) k).1 < rB (n + 1) then 0
             else if hk2 : (Fin.natAdd (rB (n + 1)) k).1 - rB (n + 1) < rA (n + 1) then
               f (n + 1) ⟨i.1, hi⟩ ⟨(Fin.natAdd (rB (n + 1)) k).1 - rB (n + 1), hk2⟩
             else 0
           else 0) *
          (if hk1 : (Fin.natAdd (rB (n + 1)) k).1 < rB (n + 1) then
            if hj1 : j.1 < rB (n + 1 + 1) then dB (n + 1) ⟨(Fin.natAdd _ k).1, hk1⟩ ⟨j.1, hj1⟩
            else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
            else f (n + 1) ⟨(Fin.natAdd _ k).1, hk1⟩ ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
              have h := j.2; dsimp [coneRank] at h; omega⟩
           else if hk2 : (Fin.natAdd (rB (n + 1)) k).1 < rB (n + 1) + rA (n + 1) then
            if hj1 : j.1 < rB (n + 1 + 1) then 0
            else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then
              dA (n + 1) ⟨(Fin.natAdd (rB (n + 1)) k).1 - rB (n + 1), by simp at hk2 ⊢; omega⟩ ⟨j.1 - rB (n + 1 + 1), by omega⟩
            else if (Fin.natAdd (rB (n + 1)) k).1 - rB (n + 1) = j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) then -1 else 0
           else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
           else -(dA n ⟨(Fin.natAdd (rB (n + 1)) k).1 - (rB (n + 1) + rA (n + 1)), by
              have h := k.2; dsimp [coneRank] at h; simp at hk2 ⊢; omega⟩
             ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
              have h := j.2; dsimp [coneRank] at h; omega⟩)) =
          if hj1 : j.1 < rB (n + 1 + 1) then 0
          else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then
            (f (n + 1) * dA (n + 1)) ⟨i.1, hi1⟩ ⟨j.1 - rB (n + 1 + 1), by omega⟩
          else -(f (n + 1) ⟨i.1, hi1⟩ ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
            have h := j.2; dsimp [coneRank] at h; omega⟩) := by
        rw [sum_fin_add_eq (rfl : coneRank rA rA (n + 1) = rA (n + 1) + rA n)]
        have htail : ∑ k : Fin (rA n),
            ((if i = Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1))) then (1 : R) else 0) +
             if hi : i.1 < rB (n + 1) then
               if hk : (Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                   dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 < rB (n + 1) then 0
               else if hk2 : (Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                   dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 - rB (n + 1) < rA (n + 1) then
                 f (n + 1) ⟨i.1, hi⟩ ⟨_, hk2⟩
               else 0
             else 0) *
            (if hk1 : (Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 < rB (n + 1) then
              if hj1 : j.1 < rB (n + 1 + 1) then dB (n + 1) ⟨_, hk1⟩ ⟨j.1, hj1⟩
              else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
              else f (n + 1) ⟨_, hk1⟩ ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
                have h := j.2; dsimp [coneRank] at h; omega⟩
             else if hk2 : (Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 < rB (n + 1) + rA (n + 1) then
              if hj1 : j.1 < rB (n + 1 + 1) then 0
              else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then
                dA (n + 1) ⟨(Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                    dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 - rB (n + 1),
                    by simp at hk2⟩ ⟨j.1 - rB (n + 1 + 1), by omega⟩
              else if (Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                  dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 - rB (n + 1) =
                  j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) then -1 else 0
             else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
             else -(dA n ⟨(Fin.natAdd (rB (n + 1)) (⟨(Fin.natAdd (rA (n + 1)) k).1, by
                  dsimp [coneRank]; exact Nat.add_lt_add_left k.2 _⟩ : Fin (coneRank rA rA (n + 1)))).1 - (rB (n + 1) + rA (n + 1)),
                  by simp; omega⟩
                ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
                have h := j.2; dsimp [coneRank] at h; omega⟩)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hne : i ≠ ⟨rB (n + 1) + (rA (n + 1) + k.1), by
              dsimp [coneRank]; omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hnot : ¬(rA (n + 1) + k.1 < rA (n + 1)) := by omega
          simp [hne, hi1, hnot]
        erw [htail]
        rw [add_zero]
        by_cases hj1 : j.1 < rB (n + 1 + 1)
        · simp only [hj1, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro k _
          simp [k.2]
        · by_cases hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)
          · simp only [hj1, hj2, ↓reduceDIte, Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro k _
            have hne : i ≠ ⟨rB (n + 1) + k.1, by
                dsimp [coneRank]; omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne, hi1,k.2]
          · simp only [hj1, hj2, ↓reduceDIte]
            have hlt : j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) < rA (n + 1) := by
              have h := j.2; dsimp [coneRank] at h; omega
            rw [Finset.sum_eq_single (⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), hlt⟩ : Fin (rA (n + 1)))]
            · have hne : i ≠ ⟨rB (n + 1) + (j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1))), by
                  dsimp [coneRank]; omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp [hne, hi1,hlt]
            · intro k _ hk
              have hne : k.1 ≠ j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) := fun h => hk (Fin.ext h)
              simp [k.2,hne]
            · intro h; exact absurd (Finset.mem_univ _) h
      erw [hl1, hl2]
      conv_rhs =>
        arg 2
        rw [Finset.sum_eq_zero (fun k _ => by
          have hk : ¬(Fin.natAdd (rB (n + 1 + 1)) k).1 < rB (n + 1 + 1) := by simp
          simp [hi1])]
      rw [add_zero]
      by_cases hj1 : j.1 < rB (n + 1 + 1)
      · simp only [hj1, ↓reduceDIte, add_zero]
        symm
        rw [Finset.sum_eq_single (⟨j.1, hj1⟩ : Fin (rB (n + 1 + 1)))]
        · have heq : Fin.castAdd (coneRank rA rA (n + 1 + 1)) ⟨j.1, hj1⟩ = j := Fin.ext rfl
          simp [hi1, hj1, heq]
        · intro k _ hk
          have hne : Fin.castAdd (coneRank rA rA (n + 1 + 1)) k ≠ j := fun h =>
            hk (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [hi1,hne, k.2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)
        · simp only [hj1, hj2, ↓reduceDIte, zero_add]
          rw [← hf (n + 1)]
          simp only [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          have hne : Fin.castAdd (coneRank rA rA (n + 1 + 1)) k ≠ j := fun h => by
            have : k.1 = j.1 := by simpa [Fin.ext_iff] using h
            omega
          have hj2' : j.1 - rB (n + 1 + 1) < rA (n + 1 + 1) := by omega
          simp [hi1,hj2', hne, k.2]
        · simp only [hj1, hj2, ↓reduceDIte, add_neg_cancel]
          symm
          apply Finset.sum_eq_zero
          intro k _
          have hne : Fin.castAdd (coneRank rA rA (n + 1 + 1)) k ≠ j := fun h => by
            have : k.1 = j.1 := by simpa [Fin.ext_iff] using h
            omega
          have hj2' : ¬(j.1 - rB (n + 1 + 1) < rA (n + 1 + 1)) := by omega
          simp [hi1,hj2', hne, k.2]
    · rw [Finset.sum_eq_single i]
      · simp only [hi1, ↓reduceDIte, ↓reduceIte, add_zero, one_mul]
        by_cases hj1 : j.1 < rB (n + 1 + 1)
        · simp only [hj1, ↓reduceDIte]
          have h1 : (if hi2 : i.1 < rB (n + 1) + rA (n + 1) then (0 : R)
              else if hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) then 0
              else -(dA n ⟨i.1 - (rB (n + 1) + rA (n + 1)), by
                have h := i.2; dsimp [coneRank] at h; omega⟩
                ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
                have h := j.2; dsimp [coneRank] at h; omega⟩)) = 0 := by
            have hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
            split_ifs <;> rfl
          rw [h1]
          symm
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.1 < rB (n + 1 + 1)
          · simp [hk]
          · have hne : k ≠ j := fun h => hk (h ▸ hj1)
            simp [hk, hne]
        · simp only [hj1, ↓reduceDIte]
          symm
          rw [Finset.sum_eq_single j]
          · simp only [hj1, ↓reduceDIte, ↓reduceIte, add_zero, mul_one]
            by_cases hi2 : i.1 < rB (n + 1) + rA (n + 1)
            · have hi2' : i.1 - rB (n + 1) < rA (n + 1) := by omega
              by_cases hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)
              · have hj2' : j.1 - rB (n + 1 + 1) < rA (n + 1 + 1) := by omega
                simp [hi2, hi2', hj2, hj2']
              · have hj2' : ¬(j.1 - rB (n + 1 + 1) < rA (n + 1 + 1)) := by omega
                simp only [hi2, hi2', hj2, hj2', ↓reduceDIte]
                by_cases heq : i.1 - rB (n + 1) = j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1))
                · have heq' : (⟨i.1 - rB (n + 1), by omega⟩ : Fin (rA (n + 1))) =
                      ⟨j.1 - rB (n + 1 + 1) - rA (n + 1 + 1), by
                        have h := j.2; dsimp [coneRank] at h; omega⟩ := by
                    ext; dsimp only; omega
                  rw [if_pos heq, Matrix.neg_apply, Matrix.one_apply, if_pos heq']
                · have heq' : (⟨i.1 - rB (n + 1), by omega⟩ : Fin (rA (n + 1))) ≠
                      ⟨j.1 - rB (n + 1 + 1) - rA (n + 1 + 1), by
                        have h := j.2; dsimp [coneRank] at h; omega⟩ := by
                    intro h; exact heq (by have := congrArg Fin.val h; dsimp only at this; omega)
                  rw [if_neg heq, Matrix.neg_apply, Matrix.one_apply, if_neg heq', neg_zero]
            · have hi2' : ¬(i.1 - rB (n + 1) < rA (n + 1)) := by omega
              by_cases hj2 : j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)
              · have hj2' : j.1 - rB (n + 1 + 1) < rA (n + 1 + 1) := by omega
                simp [hi2, hi2', hj2, hj2']
              · have hj2' : ¬(j.1 - rB (n + 1 + 1) < rA (n + 1 + 1)) := by omega
                simp only [hi2, hi2', hj2, hj2', ↓reduceDIte]
                congr 1
                congr 1
                · ext; dsimp only; omega
                · ext; dsimp only; omega
          · intro k _ hkj
            by_cases hk : k.1 < rB (n + 1 + 1)
            · simp [hk]
            · simp [hk, hkj]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hki
        have : i ≠ k := Ne.symm hki
        simp [hi1, this]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Permutation swapping the first `a` coordinates with the next `b` coordinates,
leaving the remaining `c` coordinates fixed. -/
private def swapPrefixPerm (a b c : ℕ) : Equiv.Perm (Fin (a + (b + c))) where
  toFun p :=
    if hp1 : p.1 < a then ⟨b + p.1, by omega⟩
    else if hp2 : p.1 < a + b then ⟨p.1 - a, by omega⟩
    else p
  invFun p :=
    if hp1 : p.1 < b then ⟨a + p.1, by omega⟩
    else if hp2 : p.1 < b + a then ⟨p.1 - b, by omega⟩
    else p
  left_inv p := by
    by_cases hp1 : p.1 < a
    · have h1 : ¬(b + p.1 < b) := by omega
      have h2 : b + p.1 < b + a := by omega
      ext; simp [hp1, h1, h2]
    · by_cases hp2 : p.1 < a + b
      · have h1 : p.1 - a < b := by omega
        ext; simp [hp1, hp2, h1]; omega
      · have h1 : ¬(p.1 < b) := by omega
        have h2 : ¬(p.1 < b + a) := by omega
        ext; simp [hp1, hp2, h1, h2]
  right_inv p := by
    by_cases hp1 : p.1 < b
    · have h1 : ¬(a + p.1 < a) := by omega
      have h2 : a + p.1 < a + b := by omega
      ext; simp [hp1, h1, h2]
    · by_cases hp2 : p.1 < b + a
      · have h1 : p.1 - b < a := by omega
        ext; simp [hp1, hp2, h1]; omega
      · have h1 : ¬(p.1 < a) := by omega
        have h2 : ¬(p.1 < a + b) := by omega
        ext; simp [hp1, hp2, h1, h2]

@[simp] private lemma swapPrefixPerm_val (a b c : ℕ) (p : Fin (a + (b + c))) :
    (swapPrefixPerm a b c p).1 =
      if p.1 < a then b + p.1 else if p.1 < a + b then p.1 - a else p.1 := by
  dsimp [swapPrefixPerm]; split_ifs <;> rfl

@[simp] private lemma swapPrefixPerm_inv_val (a b c : ℕ) (p : Fin (a + (b + c))) :
    ((swapPrefixPerm a b c)⁻¹ p).1 =
      if p.1 < b then a + p.1 else if p.1 < b + a then p.1 - b else p.1 := by
  change ((swapPrefixPerm a b c).invFun p).1 = _
  dsimp [swapPrefixPerm]; split_ifs <;> rfl

/-- Given a chain contraction `s` of `Cone(f)`, `A ⊕ Cone(f)` is simply isomorphic to `Cyl(f)`. -/
private lemma sum_cone_simpleEquiv_cyl {rA rB : ℕ → ℕ}
    (dA : ∀ n, Matrix (Fin (rA n)) (Fin (rA (n + 1))) R)
    (dB : ∀ n, Matrix (Fin (rB n)) (Fin (rB (n + 1))) R)
    (f : ∀ n, Matrix (Fin (rB n)) (Fin (rA n)) R)
    (hs : IsContractible ⟨coneRank rA rB, coneDiff dA dB f⟩) :
    SimpleHomotopyEquiv R
      ⟨fun n => rA n + coneRank rA rB n, sumDiff dA (coneDiff dA dB f)⟩
      ⟨fun n => rB n + coneRank rA rA n, cylDiff dA dB f⟩ := by
  rcases hs with ⟨s, _, hsn⟩
  have hrank : ∀ n, rA n + coneRank rA rB n = rB n + coneRank rA rA n := fun n => by
    cases n <;> dsimp [coneRank] <;> omega
  let dCyl' : ∀ n, Matrix (Fin (rA n + coneRank rA rB n))
      (Fin (rA (n + 1) + coneRank rA rB (n + 1))) R := fun n =>
    Matrix.of fun i j =>
      cylDiff dA dB f n ⟨i.1, (hrank n) ▸ i.2⟩ ⟨j.1, (hrank (n + 1)) ▸ j.2⟩
  have hCyl_eq : (⟨fun n => rA n + coneRank rA rB n, dCyl'⟩ :
      Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) =
      ⟨fun n => rB n + coneRank rA rA n, cylDiff dA dB f⟩ :=
    sigma_eq_of_rank_eq hrank dCyl' (cylDiff dA dB f) (fun _ _ _ => rfl)
  rw [← hCyl_eq]
  let α : ∀ n, Matrix (Fin (rA n)) (Fin (coneRank rA rB n)) R := fun n =>
    Matrix.of fun i j =>
      -(s n ⟨rB (n + 1) + i.1, by dsimp [coneRank]; omega⟩ j)
  have hα : ∀ n (i : Fin (rA n)) (j : Fin (coneRank rA rB (n + 1))),
      (dA n * α (n + 1)) i j - (α n * coneDiff dA dB f n) i j =
        if j.1 < rB (n + 1) then 0
        else if i.1 = j.1 - rB (n + 1) then 1 else 0 := by
    intro n i j
    have hcontr := congrFun (congrFun (hsn n)
      ⟨rB (n + 1) + i.1, by dsimp [coneRank]; omega⟩) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at hcontr
    have h1 : (∑ k : Fin (coneRank rA rB (n + 2)),
        coneDiff dA dB f (n + 1) ⟨rB (n + 1) + i.1, by dsimp [coneRank]; omega⟩ k *
        s (n + 1) k j) = (dA n * α (n + 1)) i j := by
      rw [sum_fin_add_eq (rfl : coneRank rA rB (n + 2) = rB (n + 2) + rA (n + 1))]
      have hleft : ∑ k : Fin (rB (n + 2)),
          coneDiff dA dB f (n + 1) ⟨rB (n + 1) + i.1, by dsimp [coneRank]; omega⟩
            ⟨(Fin.castAdd (rA (n + 1)) k).1, by have hk := k.2; change (Fin.castAdd (rA (n + 1)) k).1 < rB (n + 2) + rA (n + 1); simp; omega⟩ *
          s (n + 1) ⟨(Fin.castAdd (rA (n + 1)) k).1, by have hk := k.2; change (Fin.castAdd (rA (n + 1)) k).1 < rB (n + 2) + rA (n + 1); simp; omega⟩ j = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hi : ¬(rB (n + 1) + i.1 < rB (n + 1)) := by omega
        have hk : (Fin.castAdd (rA (n + 1)) k).1 < rB (n + 1 + 1) := k.2
        simp [coneDiff, hi]
      rw [hleft, zero_add]
      simp only [Matrix.mul_apply, α, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro k _
      have hi : ¬(rB (n + 1) + i.1 < rB (n + 1)) := by omega
      have hk : ¬(rB (n + 1 + 1) + k.1 < rB (n + 1 + 1)) := by omega
      simp only [coneDiff, Matrix.of_apply, Fin.val_natAdd, hi, hk, ↓reduceDIte,
        Nat.add_sub_cancel_left, neg_mul, mul_neg]
    have h2 : (∑ k : Fin (coneRank rA rB n),
        s n ⟨rB (n + 1) + i.1, by dsimp [coneRank]; omega⟩ k *
        coneDiff dA dB f n k j) = -((α n * coneDiff dA dB f n) i j) := by
      simp only [Matrix.mul_apply, α, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [h1, h2, ← sub_eq_add_neg] at hcontr
    rw [hcontr]
    by_cases hj : j.1 < rB (n + 1)
    · have hne : (⟨rB (n + 1) + i.1, by dsimp [coneRank]; omega⟩ :
          Fin (coneRank rA rB (n + 1))) ≠ j := fun h => by
        have : rB (n + 1) + i.1 = j.1 := by simpa [Fin.ext_iff] using h
        omega
      simp [hj, hne]
    · simp only [hj, ↓reduceIte, Fin.ext_iff]
      have hiff : (rB (n + 1) + i.1 = j.1) ↔ (i.1 = j.1 - rB (n + 1)) := by omega
      simp [hiff]
  let σ : ∀ n, Equiv.Perm (Fin (rA n + coneRank rA rB n)) := fun n =>
    match n with
    | 0 => swapPrefixPerm (rA 0) (rB 0) 0
    | k + 1 => swapPrefixPerm (rA (k + 1)) (rB (k + 1)) (rA k)
  have hσ_val_succ : ∀ k (p : Fin (rA (k + 1) + coneRank rA rB (k + 1))),
      (σ (k + 1) p).1 = if p.1 < rA (k + 1) then rB (k + 1) + p.1
        else if p.1 < rA (k + 1) + rB (k + 1) then p.1 - rA (k + 1) else p.1 :=
    fun k p => swapPrefixPerm_val (rA (k + 1)) (rB (k + 1)) (rA k) p
  have hσ_inv_val_0 : ∀ (p : Fin (rA 0 + coneRank rA rB 0)),
      ((σ 0).symm p).1 = if p.1 < rB 0 then rA 0 + p.1
        else if p.1 < rB 0 + rA 0 then p.1 - rB 0 else p.1 :=
    fun p => swapPrefixPerm_inv_val (rA 0) (rB 0) 0 p
  have hσ_inv_val_succ : ∀ k (p : Fin (rA (k + 1) + coneRank rA rB (k + 1))),
      ((σ (k + 1)).symm p).1 = if p.1 < rB (k + 1) then rA (k + 1) + p.1
        else if p.1 < rB (k + 1) + rA (k + 1) then p.1 - rB (k + 1) else p.1 :=
    fun k p => swapPrefixPerm_inv_val (rA (k + 1)) (rB (k + 1)) (rA k) p
  let U : ∀ n, Matrix (Fin (rA n + coneRank rA rB n))
      (Fin (rA n + coneRank rA rB n)) R :=
    fun n => permMat (R := R) (σ n) * upperBlockUnitri (α n)
  refine Relation.EqvGen.rel _ _ (SimpleStep.iso _ _ U
    (fun n => Submonoid.mul_mem _ (permMat_mem (σ n)) (upperBlockUnitri_mem (α n))) ?_)
  have hU_mul : ∀ n (i : Fin (rA n + coneRank rA rB n))
      (j : Fin (rA (n + 1) + coneRank rA rB (n + 1))),
      (upperBlockUnitri (α n) * sumDiff dA (coneDiff dA dB f) n) i j =
        if hi : i.1 < rA n then
          if hj : j.1 < rA (n + 1) then dA n ⟨i.1, hi⟩ ⟨j.1, hj⟩
          else (α n * coneDiff dA dB f n) ⟨i.1, hi⟩ ⟨j.1 - rA (n + 1), by omega⟩
        else if hj : j.1 < rA (n + 1) then 0
        else coneDiff dA dB f n ⟨i.1 - rA n, by omega⟩ ⟨j.1 - rA (n + 1), by omega⟩ := by
    intro n i j
    simp only [Matrix.mul_apply, upperBlockUnitri, sumDiff, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    by_cases hi : i.1 < rA n
    · have hl : ∑ k : Fin (rA n),
          ((if i = Fin.castAdd (coneRank rA rB n) k then (1 : R) else 0) +
           if hi : i.1 < rA n then
             if hk : (Fin.castAdd (coneRank rA rB n) k).1 < rA n then 0
             else α n ⟨i.1, hi⟩ ⟨(Fin.castAdd (coneRank rA rB n) k).1 - rA n, by exfalso; exact hk k.2⟩
           else 0) *
          (if hk : (Fin.castAdd (coneRank rA rB n) k).1 < rA n then
            if hj : j.1 < rA (n + 1) then dA n ⟨(Fin.castAdd (coneRank rA rB n) k).1, hk⟩ ⟨j.1, hj⟩ else 0
           else if hj : j.1 < rA (n + 1) then 0
           else coneDiff dA dB f n ⟨(Fin.castAdd (coneRank rA rB n) k).1 - rA n, by exfalso; exact hk k.2⟩
             ⟨j.1 - rA (n + 1), by omega⟩) =
          if hj : j.1 < rA (n + 1) then dA n ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 := by
        rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin (rA n))]
        · rw [if_pos (Fin.ext rfl : i = Fin.castAdd (coneRank rA rB n) ⟨i.1, hi⟩)]
          simp [hi]
        · intro k _ hk
          have hne : i ≠ Fin.castAdd (coneRank rA rB n) k := fun h =>
            hk (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
          simp [hne, hi, k.2]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hr : ∑ k : Fin (coneRank rA rB n),
          ((if i = Fin.natAdd (rA n) k then (1 : R) else 0) +
           if hi : i.1 < rA n then
             if hk : (Fin.natAdd (rA n) k).1 < rA n then 0
             else α n ⟨i.1, hi⟩ ⟨(Fin.natAdd (rA n) k).1 - rA n, by omega⟩
           else 0) *
          (if hk : (Fin.natAdd (rA n) k).1 < rA n then
            if hj : j.1 < rA (n + 1) then dA n ⟨(Fin.natAdd (rA n) k).1, hk⟩ ⟨j.1, hj⟩ else 0
           else if hj : j.1 < rA (n + 1) then 0
           else coneDiff dA dB f n ⟨(Fin.natAdd (rA n) k).1 - rA n, by simp⟩
             ⟨j.1 - rA (n + 1), by omega⟩) =
          if hj : j.1 < rA (n + 1) then 0
          else (α n * coneDiff dA dB f n) ⟨i.1, hi⟩ ⟨j.1 - rA (n + 1), by omega⟩ := by
        by_cases hj : j.1 < rA (n + 1)
        · simp only [hj, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro k _
          simp
        · simp only [hj, ↓reduceDIte, Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          have hne : i ≠ Fin.natAdd (rA n) k := fun h => by
            have : i.1 = rA n + k.1 := by simpa [Fin.ext_iff] using h
            omega
          have hk : ¬(Fin.natAdd (rA n) k).1 < rA n := by simp
          simp [hne, hi]
      rw [hl, hr]
      by_cases hj : j.1 < rA (n + 1) <;> simp [hi, hj, Matrix.mul_apply]
    · have hl : ∑ k : Fin (rA n),
          ((if i = Fin.castAdd (coneRank rA rB n) k then (1 : R) else 0) +
           if hi : i.1 < rA n then
             if hk : (Fin.castAdd (coneRank rA rB n) k).1 < rA n then 0
             else α n ⟨i.1, hi⟩ ⟨(Fin.castAdd (coneRank rA rB n) k).1 - rA n, by exfalso; exact hk k.2⟩
           else 0) *
          (if hk : (Fin.castAdd (coneRank rA rB n) k).1 < rA n then
             if hj : j.1 < rA (n + 1) then dA n ⟨(Fin.castAdd (coneRank rA rB n) k).1, hk⟩ ⟨j.1, hj⟩
             else 0
           else if hj : j.1 < rA (n + 1) then 0
           else coneDiff dA dB f n ⟨(Fin.castAdd (coneRank rA rB n) k).1 - rA n, by exfalso; exact hk k.2⟩
             ⟨j.1 - rA (n + 1), by omega⟩) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hne : i ≠ Fin.castAdd (coneRank rA rB n) k := fun h => by
          have : i.1 = k.1 := by simpa [Fin.ext_iff] using h
          omega
        simp [hne, hi]
      erw [hl]
      rw [zero_add]
      rw [Finset.sum_eq_single (⟨i.1 - rA n, by omega⟩ : Fin (coneRank rA rB n))]
      · have heq : i = Fin.natAdd (rA n) ⟨i.1 - rA n, by omega⟩ := Fin.ext (by simp; omega)
        have hk : ¬(Fin.natAdd (rA n) (⟨i.1 - rA n, by omega⟩ : Fin (coneRank rA rB n))).1 < rA n := by
          simp
        rw [if_pos heq]
        simp [hi]
      · intro k _ hk
        have hne : i ≠ Fin.natAdd (rA n) k := fun h => hk (Fin.ext (by
          have : i.1 = rA n + k.1 := by simpa [Fin.ext_iff] using h
          dsimp only; omega))
        simp [hne, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  intro n
  ext i j
  have hLHS : (U n * sumDiff dA (coneDiff dA dB f) n) i j =
      (upperBlockUnitri (α n) * sumDiff dA (coneDiff dA dB f) n) ((σ n).symm i) j := by
    dsimp only [U]
    rw [Matrix.mul_assoc, permMat_mul_apply, Equiv.Perm.inv_def]
  rw [hLHS, hU_mul]
  have hRHS : (dCyl' n * U (n + 1)) i j =
      dCyl' n i (σ (n + 1) j) +
      if hj : j.1 < rA (n + 1) then 0
      else ∑ k : Fin (rA (n + 1)),
        dCyl' n i (σ (n + 1) (Fin.castAdd (coneRank rA rB (n + 1)) k)) *
        α (n + 1) k ⟨j.1 - rA (n + 1), by omega⟩ := by
    dsimp only [U]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [mul_permMat_apply]
    simp only [upperBlockUnitri, Matrix.of_apply]
    have hsplit : ∑ k : Fin (rA (n + 1) + coneRank rA rB (n + 1)),
        dCyl' n i (σ (n + 1) k) *
        ((if k = j then (1 : R) else 0) +
         if hk : k.1 < rA (n + 1) then
           if hj : j.1 < rA (n + 1) then 0
           else α (n + 1) ⟨k.1, hk⟩ ⟨j.1 - rA (n + 1), by omega⟩
         else 0) =
        dCyl' n i (σ (n + 1) j) +
        ∑ k : Fin (rA (n + 1) + coneRank rA rB (n + 1)),
          dCyl' n i (σ (n + 1) k) *
          if hk : k.1 < rA (n + 1) then
            if hj : j.1 < rA (n + 1) then 0
            else α (n + 1) ⟨k.1, hk⟩ ⟨j.1 - rA (n + 1), by omega⟩
          else 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    congr 1
    by_cases hj : j.1 < rA (n + 1)
    · simp only [hj, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k.1 < rA (n + 1) <;> simp [hk]
    · simp only [hj, ↓reduceDIte]
      rw [Fin.sum_univ_add]
      have h2 : (∑ k : Fin (coneRank rA rB (n + 1)),
          dCyl' n i (σ (n + 1) (Fin.natAdd (rA (n + 1)) k)) *
          (if hk : (Fin.natAdd (rA (n + 1)) k).1 < rA (n + 1) then
            α (n + 1) ⟨(Fin.natAdd (rA (n + 1)) k).1, hk⟩ ⟨j.1 - rA (n + 1), by omega⟩
          else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp
      rw [h2, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      simp [k.2]
  rw [hRHS]
  cases n with
  | zero =>
    have hj_lt : j.1 < rA 1 + coneRank rA rB 1 := j.2
    by_cases hi : i.1 < rB 0
    · have hσi_val : ((σ 0).symm i).1 = rA 0 + i.1 := by
        rw [hσ_inv_val_0]; simp [hi]
      have hσi_not : ¬((σ 0).symm i).1 < rA 0 := by omega
      by_cases hj : j.1 < rA 1
      · have hσj_val : (σ 1 j).1 = rB 1 + j.1 := by rw [hσ_val_succ]; simp [hj]
        have h1 : ¬(rB 1 + j.1 < rB 1) := by omega
        have h2 : rB 1 + j.1 < rB 1 + rA 1 := by omega
        simp [hσi_not, hj, dCyl', cylDiff, hi, hσj_val, h1, h2]
      · have hsum0 : ∑ k : Fin (rA 1),
            dCyl' 0 i (σ 1 (Fin.castAdd (coneRank rA rB 1) k)) *
            α 1 k ⟨j.1 - rA 1, by omega⟩ = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hval : (σ 1 (Fin.castAdd (coneRank rA rB 1) k)).1 = rB 1 + k.1 := by
            rw [hσ_val_succ]; simp [k.2]
          have h1 : ¬(rB 1 + k.1 < rB 1) := by omega
          have h2 : rB 1 + k.1 < rB 1 + rA 1 := by omega
          simp [dCyl', cylDiff, hi, hval, h1, h2]
        simp only [hσi_not, hj, ↓reduceDIte, hsum0, add_zero]
        by_cases hj2 : j.1 < rA 1 + rB 1
        · have hσj_val : (σ 1 j).1 = j.1 - rA 1 := by
            rw [hσ_val_succ]; simp [hj, hj2]
          have h1 : j.1 - rA 1 < rB 1 := by omega
          simp [coneDiff, dCyl', cylDiff, hi, hσi_val, hσj_val, h1]; rfl
        · have hσj_val : (σ 1 j).1 = j.1 := by rw [hσ_val_succ]; simp [hj, hj2]
          have h1 : ¬(j.1 - rA 1 < rB 1) := by omega
          have h2 : ¬(j.1 < rB 1) := by omega
          have h3 : ¬(j.1 < rB 1 + rA 1) := by omega
          simp only [coneDiff, dCyl', cylDiff, Matrix.of_apply, hi, hσi_val, hσj_val,
            h1, h2, h3, ↓reduceDIte]
          congr 1
          · ext; dsimp only; omega
          · ext; dsimp only; simp only [Nat.zero_add] at *; omega
    · have hi2 : i.1 < rB 0 + rA 0 := by have h := i.2; dsimp [coneRank] at h; omega
      have hσi_val : ((σ 0).symm i).1 = i.1 - rB 0 := by rw [hσ_inv_val_0]; simp [hi, hi2]
      have hσi_lt : ((σ 0).symm i).1 < rA 0 := by omega
      by_cases hj : j.1 < rA 1
      · have hσj_val : (σ 1 j).1 = rB 1 + j.1 := by rw [hσ_val_succ]; simp [hj]
        have h1 : ¬(rB 1 + j.1 < rB 1) := by omega
        have h2 : rB 1 + j.1 < rB 1 + rA 1 := by omega
        simp only [hσi_lt, hj, ↓reduceDIte, dCyl', cylDiff, Matrix.of_apply, hi, hσj_val,
          h1, h2, add_zero]
        congr 1
        · ext; dsimp only; rw [hσi_val]
        · ext; dsimp only; omega
      · simp only [hσi_lt, hj, ↓reduceDIte]
        have hsum_eq : ∑ k : Fin (rA 1),
            dCyl' 0 i (σ 1 (Fin.castAdd (coneRank rA rB 1) k)) *
            α 1 k ⟨j.1 - rA 1, by omega⟩ =
            (dA 0 * α 1) ⟨i.1 - rB 0, by omega⟩ ⟨j.1 - rA 1, by omega⟩ := by
          simp only [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          have hval : (σ 1 (Fin.castAdd (coneRank rA rB 1) k)).1 = rB 1 + k.1 := by
            rw [hσ_val_succ]; simp [k.2]
          have h1 : ¬(rB 1 + k.1 < rB 1) := by omega
          have h2 : rB 1 + k.1 < rB 1 + rA 1 := by omega
          simp [dCyl', cylDiff, hi, hval, h1, h2]
        rw [hsum_eq]
        have hj_sub : j.1 - rA 1 < coneRank rA rB 1 := by omega
        have hα0 := hα 0 ⟨i.1 - rB 0, by omega⟩ ⟨j.1 - rA 1, hj_sub⟩
        have heq_idx : (⟨((σ 0).symm i).1, hσi_lt⟩ : Fin (rA 0)) = ⟨i.1 - rB 0, by omega⟩ :=
          Fin.ext hσi_val
        simp only [heq_idx]
        by_cases hj2 : j.1 < rA 1 + rB 1
        · have hσj_val : (σ 1 j).1 = j.1 - rA 1 := by rw [hσ_val_succ]; simp [hj, hj2]
          have h1 : j.1 - rA 1 < rB 1 := by omega
          have hcyl : dCyl' 0 i (σ 1 j) = 0 := by simp [dCyl', cylDiff, hi, hσj_val, h1]
          rw [hcyl, zero_add ((dA 0 * α 1) _ _)]
          simp only [h1, ↓reduceIte] at hα0
          exact (sub_eq_zero.mp hα0).symm
        · have hσj_val : (σ 1 j).1 = j.1 := by rw [hσ_val_succ]; simp [hj, hj2]
          have h1 : ¬(j.1 - rA 1 < rB 1) := by omega
          have h2 : ¬(j.1 < rB 1) := by omega
          have h3 : ¬(j.1 < rB 1 + rA 1) := by omega
          have hcyl : dCyl' 0 i (σ 1 j) =
              if i.1 - rB 0 = j.1 - (rB 1 + rA 1) then -1 else 0 := by
            simp [dCyl', cylDiff, hi, hσj_val, h2, h3]
          rw [hcyl]
          simp only [h1, ↓reduceIte] at hα0
          by_cases heq : i.1 - rB 0 = j.1 - rA 1 - rB 1
          · have heq' : i.1 - rB 0 = j.1 - (rB 1 + rA 1) := by omega
            rw [if_pos heq] at hα0
            rw [if_pos heq']
            rw [← hα0, neg_sub, sub_add_cancel]
          · have heq' : i.1 - rB 0 ≠ j.1 - (rB 1 + rA 1) := by omega
            rw [if_neg heq] at hα0
            rw [if_neg heq', zero_add ((dA 0 * α 1) _ _)]
            exact (sub_eq_zero.mp hα0).symm
  | succ n =>
    by_cases hi1 : i.1 < rB (n + 1)
    · have hσi_val : ((σ (n + 1)).symm i).1 = rA (n + 1) + i.1 := by
        rw [hσ_inv_val_succ]; simp [hi1]
      have hσi_not : ¬((σ (n + 1)).symm i).1 < rA (n + 1) := by omega
      by_cases hj : j.1 < rA (n + 1 + 1)
      · have hσj_val : (σ (n + 1 + 1) j).1 = rB (n + 1 + 1) + j.1 := by
          rw [hσ_val_succ]; simp [hj]
        have h1 : ¬(rB (n + 1 + 1) + j.1 < rB (n + 1 + 1)) := by omega
        have h2 : rB (n + 1 + 1) + j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
        simp [hσi_not, hj, dCyl', cylDiff, hi1, hσj_val, h1, h2]
      · have hsum0 : ∑ k : Fin (rA (n + 1 + 1)),
            dCyl' (n + 1) i (σ (n + 1 + 1) (Fin.castAdd (coneRank rA rB (n + 1 + 1)) k)) *
            α (n + 1 + 1) k ⟨j.1 - rA (n + 1 + 1), by omega⟩ = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hval : (σ (n + 1 + 1) (Fin.castAdd (coneRank rA rB (n + 1 + 1)) k)).1 =
              rB (n + 1 + 1) + k.1 := by rw [hσ_val_succ]; simp [k.2]
          have h1 : ¬(rB (n + 1 + 1) + k.1 < rB (n + 1 + 1)) := by omega
          have h2 : rB (n + 1 + 1) + k.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
          simp [dCyl', cylDiff, hi1, hval, h1, h2]
        simp only [hσi_not, hj, ↓reduceDIte, hsum0, add_zero]
        by_cases hj2 : j.1 < rA (n + 1 + 1) + rB (n + 1 + 1)
        · have hσj_val : (σ (n + 1 + 1) j).1 = j.1 - rA (n + 1 + 1) := by
            rw [hσ_val_succ]; simp [hj, hj2]
          have h1 : j.1 - rA (n + 1 + 1) < rB (n + 1 + 1) := by omega
          simp [coneDiff, dCyl', cylDiff, hi1, hσi_val, hσj_val, h1]
        · have hσj_val : (σ (n + 1 + 1) j).1 = j.1 := by rw [hσ_val_succ]; simp [hj, hj2]
          have h1 : ¬(j.1 - rA (n + 1 + 1) < rB (n + 1 + 1)) := by omega
          have h2 : ¬(j.1 < rB (n + 1 + 1)) := by omega
          have h3 : ¬(j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)) := by omega
          simp only [coneDiff, dCyl', cylDiff, Matrix.of_apply, hi1, hσi_val, hσj_val,
            h1, h2, h3, ↓reduceDIte]
          have hi_eq : (⟨rA (n + 1) + i.1 - rA (n + 1), by omega⟩ : Fin (rB (n + 1))) = ⟨i.1, hi1⟩ := by
            ext; dsimp only; omega
          have hj_eq : (⟨j.1 - rA (n + 1 + 1) - rB (n + 1 + 1), by
              have h := j.2; dsimp [coneRank] at h; omega⟩ : Fin (rA (n + 1))) =
              ⟨j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)), by
                have h := j.2; dsimp [coneRank] at h; omega⟩ := by
            ext; dsimp only; omega
          simp [hi1,hj_eq]
    · by_cases hi2 : i.1 < rB (n + 1) + rA (n + 1)
      · have hσi_val : ((σ (n + 1)).symm i).1 = i.1 - rB (n + 1) := by
          rw [hσ_inv_val_succ]; simp [ hi1, hi2]
        have hσi_lt : ((σ (n + 1)).symm i).1 < rA (n + 1) := by omega
        by_cases hj : j.1 < rA (n + 1 + 1)
        · have hσj_val : (σ (n + 1 + 1) j).1 = rB (n + 1 + 1) + j.1 := by
            rw [hσ_val_succ]; simp [ hj]
          have h1 : ¬(rB (n + 1 + 1) + j.1 < rB (n + 1 + 1)) := by omega
          have h2 : rB (n + 1 + 1) + j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
          simp only [hσi_lt, hj, ↓reduceDIte, dCyl', cylDiff, Matrix.of_apply, hi1, hi2, hσj_val,
            h1, h2, add_zero]
          congr 1
          · ext; dsimp only; omega
          · ext; dsimp only; omega
        · simp only [hσi_lt, hj, ↓reduceDIte]
          have hsum_eq : ∑ k : Fin (rA (n + 1 + 1)),
              dCyl' (n + 1) i (σ (n + 1 + 1) (Fin.castAdd (coneRank rA rB (n + 1 + 1)) k)) *
              α (n + 1 + 1) k ⟨j.1 - rA (n + 1 + 1), by omega⟩ =
              (dA (n + 1) * α (n + 1 + 1)) ⟨i.1 - rB (n + 1), by omega⟩
                ⟨j.1 - rA (n + 1 + 1), by omega⟩ := by
            simp only [Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro k _
            have hval : (σ (n + 1 + 1) (Fin.castAdd (coneRank rA rB (n + 1 + 1)) k)).1 =
                rB (n + 1 + 1) + k.1 := by rw [hσ_val_succ]; simp [ k.2]
            have h1 : ¬(rB (n + 1 + 1) + k.1 < rB (n + 1 + 1)) := by omega
            have h2 : rB (n + 1 + 1) + k.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
            simp [dCyl', cylDiff, hi1, hi2, hval, h1, h2]
          rw [hsum_eq]
          have hαn := hα (n + 1) ⟨i.1 - rB (n + 1), by omega⟩ ⟨j.1 - rA (n + 1 + 1), by omega⟩
          have heq_idx : (⟨((σ (n + 1)).symm i).1, hσi_lt⟩ : Fin (rA (n + 1))) =
              ⟨i.1 - rB (n + 1), by omega⟩ := Fin.ext hσi_val
          rw [heq_idx]
          by_cases hj2 : j.1 < rA (n + 1 + 1) + rB (n + 1 + 1)
          · have hσj_val : (σ (n + 1 + 1) j).1 = j.1 - rA (n + 1 + 1) := by
              rw [hσ_val_succ]; simp [ hj, hj2]
            have h1 : j.1 - rA (n + 1 + 1) < rB (n + 1 + 1) := by omega
            have hcyl : dCyl' (n + 1) i (σ (n + 1 + 1) j) = 0 := by
              simp [dCyl', cylDiff, hi1, hi2, hσj_val, h1]
            rw [hcyl, zero_add]
            simp only [h1, ↓reduceIte] at hαn
            exact (sub_eq_zero.mp hαn).symm
          · have hσj_val : (σ (n + 1 + 1) j).1 = j.1 := by rw [hσ_val_succ]; simp [ hj, hj2]
            have h1 : ¬(j.1 - rA (n + 1 + 1) < rB (n + 1 + 1)) := by omega
            have h2 : ¬(j.1 < rB (n + 1 + 1)) := by omega
            have h3 : ¬(j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)) := by omega
            have hcyl : dCyl' (n + 1) i (σ (n + 1 + 1) j) =
                if i.1 - rB (n + 1) = j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) then -1 else 0 := by
              simp [dCyl', cylDiff, hi1, hi2, hσj_val, h2, h3]
            rw [hcyl]
            simp only [h1, ↓reduceIte] at hαn
            by_cases heq : i.1 - rB (n + 1) = j.1 - rA (n + 1 + 1) - rB (n + 1 + 1)
            · have heq' : i.1 - rB (n + 1) = j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) := by omega
              rw [if_pos heq] at hαn
              rw [if_pos heq']
              rw [← hαn, neg_sub, sub_add_cancel]
            · have heq' : i.1 - rB (n + 1) ≠ j.1 - (rB (n + 1 + 1) + rA (n + 1 + 1)) := by omega
              rw [if_neg heq] at hαn
              rw [if_neg heq', zero_add]
              exact (sub_eq_zero.mp hαn).symm
      · have hσi_val : ((σ (n + 1)).symm i).1 = i.1 := by rw [hσ_inv_val_succ]; simp [hi1, hi2]
        have hσi_not : ¬((σ (n + 1)).symm i).1 < rA (n + 1) := by omega
        by_cases hj : j.1 < rA (n + 1 + 1)
        · have hσj_val : (σ (n + 1 + 1) j).1 = rB (n + 1 + 1) + j.1 := by
            rw [hσ_val_succ]; simp [hj]
          have h2 : rB (n + 1 + 1) + j.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
          simp [hσi_not, hj, dCyl', cylDiff, hi1, hi2, hσj_val, h2]
        · have hsum0 : ∑ k : Fin (rA (n + 1 + 1)),
              dCyl' (n + 1) i (σ (n + 1 + 1) (Fin.castAdd (coneRank rA rB (n + 1 + 1)) k)) *
              α (n + 1 + 1) k ⟨j.1 - rA (n + 1 + 1), by omega⟩ = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            have hval : (σ (n + 1 + 1) (Fin.castAdd (coneRank rA rB (n + 1 + 1)) k)).1 =
                rB (n + 1 + 1) + k.1 := by rw [hσ_val_succ]; simp [k.2]
            have h2 : rB (n + 1 + 1) + k.1 < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
            simp [dCyl', cylDiff, hi1, hi2, hval, h2]
          simp only [hσi_not, hj, ↓reduceDIte, hsum0, add_zero]
          have hi3 : ¬(i.1 - rA (n + 1) < rB (n + 1)) := by omega
          by_cases hj2 : j.1 < rA (n + 1 + 1) + rB (n + 1 + 1)
          · have hσj_val : (σ (n + 1 + 1) j).1 = j.1 - rA (n + 1 + 1) := by
              rw [hσ_val_succ]; simp [hj, hj2]
            have h1 : j.1 - rA (n + 1 + 1) < rB (n + 1 + 1) := by omega
            have h2 : j.1 - rA (n + 1 + 1) < rB (n + 1 + 1) + rA (n + 1 + 1) := by omega
            simp [coneDiff, dCyl', cylDiff, hi1, hi2, hi3, hσi_val, hσj_val, h1, h2]
          · have hσj_val : (σ (n + 1 + 1) j).1 = j.1 := by rw [hσ_val_succ]; simp [hj, hj2]
            have h1 : ¬(j.1 - rA (n + 1 + 1) < rB (n + 1 + 1)) := by omega
            have h2 : ¬(j.1 < rB (n + 1 + 1) + rA (n + 1 + 1)) := by omega
            simp only [coneDiff, dCyl', cylDiff, Matrix.of_apply, hi1, hi2, hi3, hσi_val,
              hσj_val, h1, h2, ↓reduceDIte]
            congr 1
            congr 1
            · ext; dsimp only; omega
            · ext; dsimp only; omega

/-- Elementary trivial-pair differential on `coneRank r r`: maps the `r n` block in
degree `n + 1` identically to the `r n` block in degree `n`, and `0` elsewhere. -/
private def trivPairDiff (r : ℕ → ℕ) :
    ∀ n, Matrix (Fin (coneRank r r n)) (Fin (coneRank r r (n + 1))) R
  | 0 => Matrix.of fun i j =>
      if j.1 < r 1 then 0 else if i.1 = j.1 - r 1 then 1 else 0
  | n + 1 => Matrix.of fun i j =>
      if i.1 < r (n + 1) then
        if j.1 < r (n + 1 + 1) then 0 else if i.1 = j.1 - r (n + 1 + 1) then 1 else 0
      else 0

/-- `Cone(-id_A)` is simply isomorphic to the elementary trivial-pair complex `trivPairDiff rA`. -/
private lemma coneNegId_simpleEquiv_trivPair {rA : ℕ → ℕ}
    (dA : ∀ n, Matrix (Fin (rA n)) (Fin (rA (n + 1))) R)
    (hdA : ∀ n, dA n * dA (n + 1) = 0) :
    SimpleHomotopyEquiv R
      ⟨coneRank rA rA, coneDiff dA dA (fun n => -(1 : Matrix (Fin (rA n)) (Fin (rA n)) R))⟩
      ⟨coneRank rA rA, trivPairDiff rA⟩ := by
  let Ψ : ∀ n, Matrix (Fin (coneRank rA rA n)) (Fin (coneRank rA rA n)) R := fun n =>
    match n with
    | 0 => 1
    | k + 1 => blockDiagNegRight (rA (k + 1)) (rA k) * lowerBlockUnitri (-dA k)
  refine Relation.EqvGen.rel _ _ (SimpleStep.iso _ _ Ψ ?_ ?_)
  · intro n
    cases n with
    | zero => exact Submonoid.one_mem _
    | succ k => exact Submonoid.mul_mem _ (blockDiagNegRight_mem _ _) (lowerBlockUnitri_mem _)
  · intro n
    cases n with
    | zero =>
      ext i j
      have hBM : ∀ (k : Fin (coneRank rA rA 1)),
          Ψ 1 k j = (if k.1 < rA (0 + 1) then (1 : R) else -1) *
            ((if k = j then (1 : R) else 0) +
             if hk : k.1 < rA (0 + 1) then 0
             else if hj : j.1 < rA (0 + 1) then
               (-dA 0) ⟨k.1 - rA (0 + 1), by have h := k.2; change k.1 < rA (0 + 1) + rA 0 at h; omega⟩ ⟨j.1, hj⟩
             else 0) :=
        fun k => by rw [show Ψ 1 k j = _ from Matrix.diagonal_mul _ _ k j]; rfl
      have hΨ0 : Ψ 0 = 1 := rfl
      rw [hΨ0, Matrix.one_mul]
      simp only [coneDiff, trivPairDiff, Matrix.mul_apply]
      simp_rw [hBM]
      simp only [Matrix.of_apply]
      rw [sum_fin_add_eq (rfl : coneRank rA rA 1 = rA 1 + rA 0)]
      have h1 : (∑ k : Fin (rA 1),
          (if (Fin.castAdd (rA 0) k).1 < rA 1 then (0 : R)
           else if i.1 = (Fin.castAdd (rA 0) k).1 - rA 1 then 1 else 0) *
          ((if (Fin.castAdd (rA 0) k).1 < rA (0 + 1) then (1 : R) else -1) *
           ((if (⟨(Fin.castAdd (rA 0) k).1, by dsimp [coneRank]; omega⟩ : Fin (coneRank rA rA 1)) = j then 1 else 0) +
            if hk : (Fin.castAdd (rA 0) k).1 < rA (0 + 1) then 0
            else if hj : j.1 < rA (0 + 1) then (-dA 0) ⟨(Fin.castAdd (rA 0) k).1 - rA (0 + 1), by exfalso; exact hk k.2⟩ ⟨j.1, hj⟩
            else 0))) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        simp [k.2]
      rw [h1, zero_add (∑ k : Fin (rA 0), _)]
      rw [Finset.sum_eq_single (⟨i.1, i.2⟩ : Fin (rA 0))]
      · have hi_lt : i.1 < rA 0 := i.2
        have hi : ¬(rA 1 + i.1 < rA 1) := by omega
        by_cases hj : j.1 < rA 1
        · have hne : (⟨rA 1 + i.1, by dsimp [coneRank]; omega⟩ :
              Fin (coneRank rA rA 1)) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hi, hj, hne]; rfl
        · have hiff : ((⟨rA 1 + i.1, by dsimp [coneRank]; omega⟩ :
              Fin (coneRank rA rA 1)) = j) ↔ (i.1 = j.1 - rA 1) := by
            simp only [Fin.ext_iff]; omega
          simp only [hj, ↓reduceDIte]
          change (-(1 : Matrix (Fin (rA 0)) (Fin (rA 0)) R)) ⟨i.1, i.2⟩
            ⟨j.1 - rA 1, by have h := j.2; change j.1 < rA 1 + rA 0 at h; omega⟩ = _
          simp only [Fin.val_natAdd, hi,↓reduceDIte, ↓reduceIte,
            Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff, hiff]
          by_cases heq : i.1 = j.1 - rA 1 <;> simp [heq]
      · intro k _ hki
        have hk : ¬(Fin.natAdd (rA 1) k).1 < rA 1 := by simp
        have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ n =>
      ext i j
      have hBM1 : ∀ (k : Fin (coneRank rA rA (n + 1))),
          Ψ (n + 1) i k = (if i.1 < rA (n + 1) then (1 : R) else -1) *
            ((if i = k then (1 : R) else 0) +
             if hi : i.1 < rA (n + 1) then 0
             else if hk : k.1 < rA (n + 1) then
               (-dA n) ⟨i.1 - rA (n + 1), by have h := i.2; dsimp [coneRank] at h; omega⟩ ⟨k.1, hk⟩
             else 0) :=
        fun k => by rw [show Ψ (n + 1) i k = _ from Matrix.diagonal_mul _ _ i k]; rfl
      have hBM2 : ∀ (k : Fin (coneRank rA rA (n + 1 + 1))),
          Ψ (n + 1 + 1) k j =
            (if k.1 < rA (n + 1 + 1) then (1 : R) else -1) *
            ((if k = j then (1 : R) else 0) +
             if hk : k.1 < rA (n + 1 + 1) then 0
             else if hj : j.1 < rA (n + 1 + 1) then
               (-dA (n + 1)) ⟨k.1 - rA (n + 1 + 1), by have h := k.2; dsimp [coneRank] at h; omega⟩ ⟨j.1, hj⟩
             else 0) :=
        fun k => by rw [show Ψ (n + 1 + 1) k j = _ from Matrix.diagonal_mul _ _ k j]; rfl
      simp only [coneDiff, trivPairDiff, Matrix.mul_apply]
      simp_rw [hBM1, hBM2]
      simp only [Matrix.of_apply]
      have hRHS : (∑ k : Fin (coneRank rA rA (n + 1 + 1)),
          (if i.1 < rA (n + 1) then
            if k.1 < rA (n + 1 + 1) then (0 : R)
            else if i.1 = k.1 - rA (n + 1 + 1) then 1 else 0
           else 0) *
          ((if k.1 < rA (n + 1 + 1) then (1 : R) else -1) *
           ((if k = j then 1 else 0) +
            if hk : k.1 < rA (n + 1 + 1) then 0
            else if hj : j.1 < rA (n + 1 + 1) then
              (-dA (n + 1)) ⟨k.1 - rA (n + 1 + 1), by
                have h := k.2; dsimp [coneRank] at h; omega⟩ ⟨j.1, hj⟩
            else 0))) =
          if hi : i.1 < rA (n + 1) then
            if hj : j.1 < rA (n + 1 + 1) then dA (n + 1) ⟨i.1, hi⟩ ⟨j.1, hj⟩
            else if i.1 = j.1 - rA (n + 1 + 1) then -1 else 0
          else 0 := by
        by_cases hi : i.1 < rA (n + 1)
        · simp only [hi, ↓reduceIte, ↓reduceDIte]
          rw [sum_fin_add_eq (rfl : coneRank rA rA (n + 1 + 1) = rA (n + 1 + 1) + rA (n + 1))]
          conv_lhs =>
            arg 1
            rw [Finset.sum_eq_zero (fun k _ => by simp [k.2])]
          rw [zero_add]
          rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin (rA (n + 1)))]
          · have hk : ¬(rA (n + 1 + 1) + i.1 < rA (n + 1 + 1)) := by omega
            by_cases hj : j.1 < rA (n + 1 + 1)
            · have hne : (⟨rA (n + 1 + 1) + i.1, by
                  dsimp [coneRank]; omega⟩ : Fin (coneRank rA rA (n + 1 + 1))) ≠ j := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              simp [hk, hj, hne]
            · have hiff : ((⟨rA (n + 1 + 1) + i.1, by
                  dsimp [coneRank]; omega⟩ : Fin (coneRank rA rA (n + 1 + 1))) = j) ↔
                  (i.1 = j.1 - rA (n + 1 + 1)) := by
                simp only [Fin.ext_iff]; omega
              simp only [Fin.val_natAdd, hk, hj, ↓reduceIte, ↓reduceDIte,hiff]
              by_cases heq : i.1 = j.1 - rA (n + 1 + 1) <;> simp [heq]
          · intro k _ hki
            have hk : ¬(Fin.natAdd (rA (n + 1 + 1)) k).1 < rA (n + 1 + 1) := by simp
            have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h).symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi, ↓reduceIte, ↓reduceDIte]
          apply Finset.sum_eq_zero; intro k _; simp
      rw [hRHS]
      by_cases hi : i.1 < rA (n + 1)
      · rw [Finset.sum_eq_single i]
        · simp only [hi, ↓reduceIte, ↓reduceDIte, one_mul, add_zero]
          by_cases hj : j.1 < rA (n + 1 + 1)
          · simp [hj]
          · simp only [hj, ↓reduceDIte, Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff]
            split_ifs <;> simp
        · intro k _ hki
          have : i ≠ k := Ne.symm hki
          simp [hi, this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi, ↓reduceDIte]
        rw [sum_fin_add_eq (rfl : coneRank rA rA (n + 1) = rA (n + 1) + rA n)]
        have h1 : ∑ k : Fin (rA (n + 1)),
            ((if i.1 < rA (n + 1) then (1 : R) else -1) *
             ((if i = ⟨(Fin.castAdd (rA n) k).1, by dsimp [coneRank]; omega⟩ then 1 else 0) +
              if hi : i.1 < rA (n + 1) then 0
              else if hk : (Fin.castAdd (rA n) k).1 < rA (n + 1) then
                (-dA n) ⟨i.1 - rA (n + 1), by have h := i.2; dsimp [coneRank] at h; omega⟩
                  ⟨(Fin.castAdd (rA n) k).1, hk⟩
              else 0)) *
            (if hk : (Fin.castAdd (rA n) k).1 < rA (n + 1) then
              if hj : j.1 < rA (n + 1 + 1) then
                dA (n + 1) ⟨(Fin.castAdd (rA n) k).1, hk⟩ ⟨j.1, hj⟩
              else -(1 : Matrix (Fin (rA (n + 1))) (Fin (rA (n + 1))) R)
                ⟨(Fin.castAdd (rA n) k).1, hk⟩ ⟨j.1 - rA (n + 1 + 1), by
                  have h := j.2; dsimp [coneRank] at h; omega⟩
             else if hj : j.1 < rA (n + 1 + 1) then 0
             else -(dA n ⟨(Fin.castAdd (rA n) k).1 - rA (n + 1), by omega⟩
               ⟨j.1 - rA (n + 1 + 1), by have h := j.2; dsimp [coneRank] at h; omega⟩)) =
            if hj : j.1 < rA (n + 1 + 1) then
              (dA n * dA (n + 1)) ⟨i.1 - rA (n + 1), by
                have h := i.2; dsimp [coneRank] at h; omega⟩ ⟨j.1, hj⟩
            else -(dA n ⟨i.1 - rA (n + 1), by have h := i.2; dsimp [coneRank] at h; omega⟩
              ⟨j.1 - rA (n + 1 + 1), by have h := j.2; dsimp [coneRank] at h; omega⟩) := by
          by_cases hj : j.1 < rA (n + 1 + 1)
          · simp only [hj, ↓reduceDIte, Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro k _
            have hne : i ≠ ⟨k.1, by dsimp [coneRank]; omega⟩ := fun h => by
              have : i.1 = k.1 := by simpa [Fin.ext_iff] using h
              omega
            simp [hi, hne, k.2]
          · simp only [hj, ↓reduceDIte]
            have hlt : j.1 - rA (n + 1 + 1) < rA (n + 1) := by
              have h2 := j.2; dsimp [coneRank] at h2; omega
            rw [Finset.sum_eq_single (⟨j.1 - rA (n + 1 + 1), hlt⟩ : Fin (rA (n + 1)))]
            · have hne : i ≠ ⟨j.1 - rA (n + 1 + 1), by dsimp [coneRank]; omega⟩ := fun h => by
                have : i.1 = j.1 - rA (n + 1 + 1) := by simpa [Fin.ext_iff] using h
                omega
              simp [hi, hne,hlt, Matrix.neg_apply, Matrix.one_apply]
            · intro k _ hk
              have hne : k.1 ≠ j.1 - rA (n + 1 + 1) := fun h => hk (Fin.ext h)
              simp [hi, k.2,Fin.ext_iff, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ k : Fin (rA n),
            ((if i.1 < rA (n + 1) then (1 : R) else -1) *
             ((if i = ⟨(Fin.natAdd (rA (n + 1)) k).1, by dsimp [coneRank]; omega⟩ then 1 else 0) +
              if hi : i.1 < rA (n + 1) then 0
              else if hk : (Fin.natAdd (rA (n + 1)) k).1 < rA (n + 1) then
                (-dA n) ⟨i.1 - rA (n + 1), by have h := i.2; dsimp [coneRank] at h; omega⟩
                  ⟨(Fin.natAdd (rA (n + 1)) k).1, hk⟩
              else 0)) *
            (if hk : (Fin.natAdd (rA (n + 1)) k).1 < rA (n + 1) then
              if hj : j.1 < rA (n + 1 + 1) then
                dA (n + 1) ⟨(Fin.natAdd (rA (n + 1)) k).1, hk⟩ ⟨j.1, hj⟩
              else -(1 : Matrix (Fin (rA (n + 1))) (Fin (rA (n + 1))) R)
                ⟨(Fin.natAdd (rA (n + 1)) k).1, hk⟩ ⟨j.1 - rA (n + 1 + 1), by
                  have h := j.2; dsimp [coneRank] at h; omega⟩
             else if hj : j.1 < rA (n + 1 + 1) then 0
             else -(dA n ⟨(Fin.natAdd (rA (n + 1)) k).1 - rA (n + 1), by omega⟩
               ⟨j.1 - rA (n + 1 + 1), by have h := j.2; dsimp [coneRank] at h; omega⟩)) =
            if hj : j.1 < rA (n + 1 + 1) then 0
            else dA n ⟨i.1 - rA (n + 1), by have h := i.2; dsimp [coneRank] at h; omega⟩
              ⟨j.1 - rA (n + 1 + 1), by have h := j.2; dsimp [coneRank] at h; omega⟩ := by
          have hi_sub : i.1 - rA (n + 1) < rA n := by
            have h := i.2; dsimp [coneRank] at h; omega
          rw [Finset.sum_eq_single (⟨i.1 - rA (n + 1), hi_sub⟩ : Fin (rA n))]
          · have heq : i = ⟨(Fin.natAdd (rA (n + 1)) (⟨i.1 - rA (n + 1), hi_sub⟩ : Fin (rA n))).1, by
                dsimp [coneRank]; omega⟩ := Fin.ext (by simp; omega)
            have hk : ¬(Fin.natAdd (rA (n + 1)) (⟨i.1 - rA (n + 1), hi_sub⟩ : Fin (rA n))).1 <
                rA (n + 1) := by simp
            rw [if_pos heq]
            by_cases hj : j.1 < rA (n + 1 + 1) <;> simp [hi,hj]
          · intro k _ hk
            have hne : i ≠ ⟨rA (n + 1) + k.1, by dsimp [coneRank]; omega⟩ := fun h =>
              hk (Fin.ext (by
                have := congrArg Fin.val h; dsimp only at this ⊢; omega))
            have hk' : ¬(Fin.natAdd (rA (n + 1)) k).1 < rA (n + 1) := by simp
            simp [hne, hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [hi, ↓reduceIte, ↓reduceDIte] at h1 h2 ⊢
        erw [h1, h2]
        by_cases hj : j.1 < rA (n + 1 + 1)
        · simp [hj, hdA n]
        · simp [hj]

/-- Permutation moving index `m` to the end `m + c` in `Fin ((m + 1) + c)`. -/
private def moveToEndPerm (m c : ℕ) : Equiv.Perm (Fin ((m + 1) + c)) where
  toFun p :=
    if hp : p.1 < m then ⟨p.1, by omega⟩
    else if hp2 : p.1 = m then ⟨m + c, by omega⟩
    else ⟨p.1 - 1, by omega⟩
  invFun p :=
    if hp : p.1 < m then ⟨p.1, by omega⟩
    else if hp2 : p.1 = m + c then ⟨m, by omega⟩
    else ⟨p.1 + 1, by omega⟩
  left_inv p := by
    by_cases hp : p.1 < m
    · ext; simp [hp]
    · by_cases hp2 : p.1 = m
      · have h1 : ¬(m + c < m) := by omega
        ext; simp [hp2, h1]
      · have h1 : ¬(p.1 - 1 < m) := by omega
        have h2 : p.1 - 1 ≠ m + c := by omega
        ext; simp [hp, hp2, h1, h2]; omega
  right_inv p := by
    by_cases hp : p.1 < m
    · ext; simp [hp]
    · by_cases hp2 : p.1 = m + c
      · ext; simp [hp2]
      · have h1 : ¬(p.1 + 1 < m) := by omega
        have h2 : p.1 + 1 ≠ m := by omega
        ext; simp [hp, hp2, h1, h2]

@[simp] private lemma moveToEndPerm_val (m c : ℕ) (p : Fin ((m + 1) + c)) :
    (moveToEndPerm m c p).1 =
      if p.1 < m then p.1 else if p.1 = m then m + c else p.1 - 1 := by
  dsimp [moveToEndPerm]; split_ifs <;> rfl

@[simp] private lemma moveToEndPerm_symm_val (m c : ℕ) (p : Fin ((m + 1) + c)) :
    ((moveToEndPerm m c).symm p).1 =
      if p.1 < m then p.1 else if p.1 = m + c then m else p.1 + 1 := by
  dsimp [moveToEndPerm]; split_ifs <;> rfl

/-- Single elementary expansion step for `trivPairDiff`: incrementing `r N` by `1`
when `r (N + 1) = 0`. -/
private lemma trivPair_simpleEquiv_inc (r : ℕ → ℕ) (N : ℕ) (hN : r (N + 1) = 0) :
    SimpleHomotopyEquiv R
      ⟨coneRank r r, trivPairDiff r⟩
      ⟨coneRank (Function.update r N (r N + 1)) (Function.update r N (r N + 1)),
        trivPairDiff (Function.update r N (r N + 1))⟩ := by
  let r' := Function.update r N (r N + 1)
  have hrank : ∀ n, coneRank r' r' n = expandRank (coneRank r r) N n := fun n => by
    cases n with
    | zero =>
      by_cases h0 : N = 0
      · subst h0; simp [r', coneRank, expandRank]
      · simp [r', coneRank, expandRank, Ne.symm h0]
    | succ k =>
      by_cases h1 : k + 1 = N
      · subst h1
        have hne : k ≠ k + 1 := by omega
        simp [r', coneRank, expandRank]; omega
      · by_cases h2 : k = N
        · subst h2
          simp [r', coneRank, expandRank]; omega
        · simp [r', coneRank, expandRank, h1, h2]
  let dExp' : ∀ n, Matrix (Fin (coneRank r' r' n)) (Fin (coneRank r' r' (n + 1))) R :=
    fun n => Matrix.of fun i j =>
      expandDiff (trivPairDiff (R := R) r) N n ⟨i.1, (hrank n) ▸ i.2⟩
        ⟨j.1, (hrank (n + 1)) ▸ j.2⟩
  have hExp_eq : (⟨coneRank r' r', dExp'⟩ :
      Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) =
      ⟨expandRank (coneRank r r) N, expandDiff (trivPairDiff r) N⟩ :=
    sigma_eq_of_rank_eq hrank dExp' (expandDiff (trivPairDiff r) N) (fun _ _ _ => rfl)
  refine Relation.EqvGen.trans _ ⟨expandRank (coneRank r r) N, expandDiff (trivPairDiff r) N⟩ _
    (Relation.EqvGen.rel _ _ (SimpleStep.expand (trivPairDiff r) N)) ?_
  rw [← hExp_eq]
  let U : ∀ n, Matrix (Fin (coneRank r' r' n)) (Fin (coneRank r' r' n)) R :=
    match hN_eq : N with
    | 0 => fun _ => 1
    | k + 1 => fun m =>
      if hm : m = k + 1 then
        let e : Fin (coneRank r' r' m) ≃ Fin ((r (k + 1) + 1) + r k) :=
          finCongr (by
            subst hm
            have hne : k ≠ k + 1 := by omega
            simp [r', hN_eq, coneRank])
        permMat (R := R) (e.trans ((moveToEndPerm (r (k + 1)) (r k)).trans e.symm))
      else 1
  have hU_mem : ∀ n, U n ∈ simpleMatrices (coneRank r' r' n) R := fun n => by
    cases N with
    | zero => exact Submonoid.one_mem _
    | succ k =>
      dsimp only [U]
      split_ifs
      · exact permMat_mem _
      · exact Submonoid.one_mem _
  refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (SimpleStep.iso _ _ U hU_mem ?_))
  intro n
  by_cases hnN : n = N
  · subst hnN
    cases n with
    | zero =>
      have hU0 : U 0 = 1 := by simp [U]
      have hU1 : U 1 = 1 := by simp [U]
      rw [hU0, hU1, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [trivPairDiff, dExp', expandDiff, Matrix.of_apply]
      have hr1 : r' 1 = 0 := by simp [r', hN]
      have hr0 : r' 0 = r 0 + 1 := by simp [r']
      by_cases hi : i.1 < r 0
      · by_cases hj : j.1 < r 0
        · simp [hi, hj, coneRank, hN]
        · have hj_eq : j.1 = r 0 := by
            have h := j.2; change j.1 < r' 1 + r' 0 at h; omega
          have hne : i.1 ≠ r 0 := by omega
          simp [hi,hj_eq, hne, coneRank, hN]
      · have hi_eq : i.1 = r 0 := by
          have h := i.2; change i.1 < r' 0 at h; omega
        by_cases hj : j.1 < r 0
        · have hne : r 0 ≠ j.1 := by omega
          simp [hi_eq, hne, hne.symm, coneRank, hN]
        · have hj_eq : j.1 = r 0 := by
            have h := j.2; change j.1 < r' 1 + r' 0 at h; omega
          simp [hi_eq, hj_eq, coneRank, hN]
    | succ k =>
      have hU2 : U (k + 2) = 1 := by simp [U]
      rw [hU2, Matrix.mul_one]
      ext i j
      let e : Fin (coneRank r' r' (k + 1)) ≃ Fin ((r (k + 1) + 1) + r k) :=
        finCongr (by have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k); simp [r', coneRank])
      have hUk : U (k + 1) =
          permMat (R := R) (e.trans ((moveToEndPerm (r (k + 1)) (r k)).trans e.symm)) := by
        dsimp only [U]
        rw [dif_pos rfl]
      rw [hUk, permMat_mul_apply]
      simp only [trivPairDiff, dExp', expandDiff, Matrix.of_apply]
      have hr2 : r' (k + 1 + 1) = 0 := by
        have hne : k + 1 + 1 ≠ k + 1 := by omega
        simp [r',hN]
      have hr1 : r' (k + 1) = r (k + 1) + 1 := by simp [r']
      have hcr1 : coneRank r r (k + 1) = r (k + 1) + r k := rfl
      have hcr2 : coneRank r r (k + 2) = r (k + 1) := by simp [coneRank, hN]
      by_cases hi1 : i.1 < r (k + 1)
      · have hinv : (e.trans ((moveToEndPerm (r (k + 1)) (r k)).trans e.symm))⁻¹ i = i := by
          ext; simp [e, Equiv.Perm.inv_def, hi1]
        rw [hinv]
        have hi_lt1 : i.1 < r (k + 1) + 1 := by omega
        have hi_lt2 : i.1 < coneRank r r (k + 1) := by omega
        by_cases hj : j.1 < r (k + 1)
        · have hj_lt2 : j.1 < coneRank r r (k + 2) := by omega
          simp [hi1, hi_lt1, hi_lt2,hj_lt2,hN]
        · have hj_not2 : ¬(j.1 < coneRank r r (k + 2)) := by omega
          have hne : i.1 ≠ j.1 := by omega
          simp [hi_lt1, hi_lt2, hj_not2, hN, hne]
      · by_cases hi2 : i.1 = r (k + 1) + r k
        · have hinv_val : ((e.trans ((moveToEndPerm (r (k + 1)) (r k)).trans e.symm))⁻¹ i).1 =
              r (k + 1) := by
            simp [e, Equiv.Perm.inv_def,hi2]
          have hinv_lt : r (k + 1) < r (k + 1) + 1 := by omega
          have hi_not2 : ¬(i.1 < coneRank r r (k + 1)) := by omega
          rw [hinv_val]
          by_cases hj : j.1 < r (k + 1)
          · have hne : j.1 ≠ coneRank r r (k + 2) := by omega
            have hne2 : r (k + 1) ≠ j.1 := by omega
            have hj_lt2 : j.1 < coneRank r r (k + 2) := by omega
            simp [hinv_lt, hi_not2,hN, hne, hne2]
          · have hj_eq : j.1 = r (k + 1) := by
              have h := j.2; dsimp [coneRank] at h
              simp [hN] at h; omega
            have hi_eq2 : i.1 = coneRank r r (k + 1) := by omega
            have hcr2' : r (k + 1) = coneRank r r (k + 1 + 1) := by simp [coneRank, hN]
            simp [hi_eq2, hN, hj_eq, hcr2']
        · have hinv_val : ((e.trans ((moveToEndPerm (r (k + 1)) (r k)).trans e.symm))⁻¹ i).1 =
              i.1 + 1 := by
            simp [e, Equiv.Perm.inv_def, hi1, hi2]
          have hinv_not : ¬(i.1 + 1 < r (k + 1) + 1) := by omega
          have hi_lt2 : i.1 < coneRank r r (k + 1) := by
            have h := i.2; dsimp [coneRank] at h
            simp at h; omega
          rw [hinv_val]
          by_cases hj : j.1 < coneRank r r (k + 2)
          · simp [hinv_not, hi_lt2, hi1, hj]
          · simp [hinv_not, hi_lt2, hj]
  · by_cases hn1 : n + 1 = N
    · subst hn1
      have hUn : U n = 1 := by
        have hne : n ≠ n + 1 := by omega
        simp [U]
      rw [hUn, Matrix.one_mul]
      let e : Fin (coneRank r' r' (n + 1)) ≃ Fin ((r (n + 1) + 1) + r n) :=
        finCongr (by have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n); simp [r', coneRank])
      have hUn1 : U (n + 1) =
          permMat (R := R) (e.trans ((moveToEndPerm (r (n + 1)) (r n)).trans e.symm)) := by
        dsimp only [U]
        rw [dif_pos rfl]
      rw [hUn1]
      ext i j
      rw [mul_permMat_apply]
      simp only [trivPairDiff, dExp', expandDiff, Matrix.of_apply]
      have hr1 : r' (n + 1) = r (n + 1) + 1 := by simp [r']
      have hrn : r' n = r n := by
        have hne : n ≠ n + 1 := by omega
        simp [r']
      have hcrn : coneRank r' r' n = coneRank r r n := by
        cases n with
        | zero => simp [coneRank, hrn]
        | succ m =>
          have hne : m ≠ m + 1 + 1 := by omega
          simp [r', coneRank,hne]
      have hi_lt : i.1 < coneRank r r n := by rw [← hcrn]; exact i.2
      by_cases hj1 : j.1 < r (n + 1)
      · have hσj : (e.trans ((moveToEndPerm (r (n + 1)) (r n)).trans e.symm) j).1 = j.1 := by
          simp [e, hj1]
        have hj_lt1 : j.1 < r (n + 1) + 1 := by omega
        have hj_lt2 : j.1 < coneRank r r (n + 1) := by dsimp [coneRank]; omega
        rw [hσj]
        cases n with
        | zero => simp [hi_lt, hj1, hj_lt1, hj_lt2]
        | succ m => simp [hi_lt, hj1, hj_lt1, hj_lt2]
      · by_cases hj2 : j.1 = r (n + 1)
        · have hσj : (e.trans ((moveToEndPerm (r (n + 1)) (r n)).trans e.symm) j).1 =
              r (n + 1) + r n := by simp [e,hj2]
          have hj_lt1 : j.1 < r (n + 1) + 1 := by omega
          have hj_not2 : ¬(r (n + 1) + r n < coneRank r r (n + 1)) := by dsimp [coneRank]; omega
          rw [hσj]
          cases n with
          | zero => simp [hi_lt, hj_lt1, hj_not2]
          | succ m => simp [hi_lt, hj_lt1, hj_not2]
        · have hσj : (e.trans ((moveToEndPerm (r (n + 1)) (r n)).trans e.symm) j).1 =
              j.1 - 1 := by simp [e, hj1, hj2]
          have hj_not1 : ¬(j.1 < r (n + 1) + 1) := by omega
          have hj_lt2 : j.1 - 1 < coneRank r r (n + 1) := by
            have h := j.2; dsimp [coneRank] at h ⊢
            simp at h; omega
          have hj_not3 : ¬(j.1 - 1 < r (n + 1)) := by omega
          have hsub : j.1 - (r (n + 1) + 1) = j.1 - 1 - r (n + 1) := by omega
          rw [hσj]
          cases n with
          | zero => simp [hi_lt, hj_not1, hj_lt2, hj_not3,hsub]
          | succ m => simp [hi_lt, hj_not1, hj_lt2, hj_not3,hsub]
    · have hUn : U n = 1 := by cases N with | zero => rfl | succ k => dsimp only [U]; rw [dif_neg hnN]
      have hUn1 : U (n + 1) = 1 := by cases N with | zero => rfl | succ k => dsimp only [U]; rw [dif_neg hn1]
      rw [hUn, hUn1, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [trivPairDiff, dExp', expandDiff, Matrix.of_apply]
      have hrn : r' n = r n := by simp [r', hnN]
      have hrn1 : r' (n + 1) = r (n + 1) := by simp [r', hn1]
      cases n with
      | zero =>
        have hi : i.1 < coneRank r r 0 := by
          have h := i.2; change i.1 < r' 0 at h; dsimp [coneRank]; omega
        have hj : j.1 < coneRank r r 1 := by
          have h := j.2; change j.1 < r' 1 + r' 0 at h; change r' 1 = r 1 at hrn1; dsimp [coneRank]; omega
        have hne1 : (1 : ℕ) ≠ N := hn1
        simp [hi, hj, r', hne1]
      | succ m =>
        by_cases hmN : m = N
        · subst hmN
          have hr1_0 : r (m + 1) = 0 := hN
          have hr1'_0 : r' (m + 1) = 0 := by omega
          by_cases hi : i.1 < coneRank r r (m + 1)
          · have hi_not : ¬(i.1 < 0) := by omega
            have hj : j.1 < coneRank r r (m + 2) := by
              have h := j.2; dsimp [coneRank] at h ⊢
              have hne2 : m + 2 ≠ m := by omega
              simp [hne2] at h
              omega
            simp [hi, hj, hr1_0]
          · have hi_not : ¬(i.1 < 0) := by omega
            simp [hi, hr1_0]
        · have hne2 : m + 2 ≠ N := by omega
          have hi : i.1 < coneRank r r (m + 1) := by
            have h := i.2; dsimp [coneRank] at h ⊢
            simp [hnN, hmN] at h; omega
          have hj : j.1 < coneRank r r (m + 2) := by
            have h := j.2; dsimp [coneRank] at h ⊢
            simp [hne2, hnN] at h; omega
          simp [hi, hj, r', hnN, hn1]

/-- For any finitely supported rank sequence `r`, `trivPairDiff r` is simple homotopy
equivalent to the zero complex. -/
private lemma trivPair_simpleEquiv_zero (r : ℕ → ℕ) (hfin : (Function.support r).Finite) :
    SimpleHomotopyEquiv R ⟨coneRank r r, trivPairDiff r⟩ ⟨fun _ => 0, fun _ => 0⟩ := by
  have hbdd : ∃ N, ∀ n ≥ N, r n = 0 := by
    by_cases hne : (Function.support r).Nonempty
    · obtain ⟨M, hM⟩ := hfin.bddAbove
      refine ⟨M + 1, fun n hn => ?_⟩
      by_contra h
      have hle : n ≤ M := hM (Function.mem_support.mpr h)
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun n _ => ?_⟩
      by_contra h
      have : n ∈ (∅ : Set ℕ) := hne ▸ Function.mem_support.mpr h
      exact this
  rcases hbdd with ⟨N, hN⟩
  clear hfin
  induction N generalizing r with
  | zero =>
    have hr0 : ∀ n, r n = 0 := fun n => hN n (Nat.zero_le n)
    have hrk : ∀ n, coneRank r r n = 0 := fun n => by cases n <;> simp [coneRank, hr0]
    have heq : (⟨coneRank r r, trivPairDiff r⟩ :
        Σ r : ℕ → ℕ, ∀ n, Matrix (Fin (r n)) (Fin (r (n + 1))) R) =
        ⟨fun _ => 0, fun _ => 0⟩ :=
      sigma_eq_of_rank_eq hrk _ _ (fun n i _ => by exfalso; have h := i.2; have h0 := hrk n; omega)
    rw [heq]
    exact Relation.EqvGen.refl _
  | succ N ih =>
    have hstep : ∀ (m : ℕ) (r₀ : ℕ → ℕ),
        (∀ n ≥ N + 1, r₀ n = 0) → r₀ N = m →
        SimpleHomotopyEquiv R
          ⟨coneRank (Function.update r₀ N 0) (Function.update r₀ N 0),
            trivPairDiff (Function.update r₀ N 0)⟩
          ⟨coneRank r₀ r₀, trivPairDiff r₀⟩ := by
      intro m
      induction m with
      | zero =>
        intro r₀ _ hm
        have heq : Function.update r₀ N 0 = r₀ := by
          ext n; by_cases h : n = N <;> simp [h, hm]
        rw [heq]
        exact Relation.EqvGen.refl _
      | succ m ihm =>
        intro r₀ h0 hm
        let r₁ := Function.update r₀ N m
        have h1 : ∀ n ≥ N + 1, r₁ n = 0 := fun n hn => by
          have hne : n ≠ N := by omega
          simp [r₁, hne, h0 n hn]
        have hr₁N : r₁ N = m := by simp [r₁]
        have hprev := ihm r₁ h1 hr₁N
        have hupd : Function.update r₁ N 0 = Function.update r₀ N 0 := by
          ext n; by_cases h : n = N <;> simp [r₁, h]
        rw [hupd] at hprev
        have hinc := trivPair_simpleEquiv_inc (R := R) r₁ N (h1 (N + 1) le_rfl)
        have hupd2 : Function.update r₁ N (r₁ N + 1) = r₀ := by
          ext n; by_cases h : n = N <;> simp [r₁, h, hm]
        rw [hupd2] at hinc
        exact Relation.EqvGen.trans _ _ _ hprev hinc
    have hlow := ih (Function.update r N 0) (fun n hn => by
      by_cases h : n = N
      · simp [h]
      · have : n ≥ N + 1 := by omega
        simp [h, hN n this])
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hstep (r N) r hN rfl)) hlow

end CylinderAndCone

end OMA.P_mo_234774

theorem OMA.solution : type_of% @OMA.S_mo_234774.main := by
  intro R _ rA rB dA dB f hfinA hdA hf hcone
  open OMA.P_mo_234774 in
  have h1 : SimpleHomotopyEquiv R ⟨rA, dA⟩
      ⟨fun n => rA n + coneRank rA rB n, sumDiff dA (coneDiff dA dB f)⟩ := by
    rw [← sum_zero_right_eq rA dA]
    exact simpleEquiv_sum_left rA dA (Relation.EqvGen.symm _ _ hcone)
  have h2 : SimpleHomotopyEquiv R
      ⟨fun n => rA n + coneRank rA rB n, sumDiff dA (coneDiff dA dB f)⟩
      ⟨fun n => rB n + coneRank rA rA n, cylDiff dA dB f⟩ :=
    sum_cone_simpleEquiv_cyl dA dB f (isContractible_of_simpleEquiv_zero hcone)
  have h3 : SimpleHomotopyEquiv R
      ⟨fun n => rB n + coneRank rA rA n, cylDiff dA dB f⟩
      ⟨fun n => rB n + coneRank rA rA n,
        sumDiff dB (coneDiff dA dA (fun n => -(1 : Matrix (Fin (rA n)) (Fin (rA n)) R)))⟩ :=
    cyl_simpleEquiv_sum_coneNegId dA dB f hf
  have h4 : SimpleHomotopyEquiv R
      ⟨fun n => rB n + coneRank rA rA n,
        sumDiff dB (coneDiff dA dA (fun n => -(1 : Matrix (Fin (rA n)) (Fin (rA n)) R)))⟩
      ⟨rB, dB⟩ := by
    rw [← sum_zero_right_eq rB dB]
    exact simpleEquiv_sum_left rB dB
      (Relation.EqvGen.trans _ _ _
        (coneNegId_simpleEquiv_trivPair dA hdA)
        (trivPair_simpleEquiv_zero rA hfinA))
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2
      (Relation.EqvGen.trans _ _ _ h3 h4))
