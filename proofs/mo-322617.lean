import OMAStatements.S_mo_322617

/-!
# MathOverflow 322617 — Torsor Descriptions of `Bun_G`

Complete proof of `OMA.S_mo_322617.main`.
-/

namespace OMA.P_mo_322617

open Matrix OMA.S_mo_322617

def diagGL {n : ℕ} {R : Type*} [CommRing R] (u : Fin n → Rˣ) : GL (Fin n) R where
  val := diagonal (fun i => (u i : R))
  inv := diagonal (fun i => (((u i)⁻¹ : Rˣ) : R))
  val_inv := by
    rw [diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [diagonal_mul_diagonal]
    simp

lemma det_diagGL_update {n : ℕ} {R : Type*} [CommRing R] (i0 : Fin n) (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (diagGL (Function.update (1 : Fin n → Rˣ) i0 u)) = u := by
  apply Units.ext
  change (diagonal (fun i => (Function.update (1 : Fin n → Rˣ) i0 u i : R))).det = (u : R)
  rw [Matrix.det_diagonal, Finset.prod_eq_single i0]
  · simp
  · intro i _ hi
    simp [Function.update_of_ne hi]
  · intro h
    exact (h (Finset.mem_univ i0)).elim

lemma det_surjective_of_pos {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n) :
    Function.Surjective (Matrix.GeneralLinearGroup.det : GL (Fin n) R →* Rˣ) := by
  intro u
  exact ⟨diagGL (Function.update (1 : Fin n → Rˣ) ⟨0, hn⟩ u), det_diagGL_update ⟨0, hn⟩ u⟩

lemma scalar_mem_slSubgroup_iff {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) :
    (g ∈ slSubgroup n R ∧ ∃ c : Rˣ, g.1 = (c : R) • 1) ↔
      ∃ c : Rˣ, c ^ n = 1 ∧ g.1 = (c : R) • 1 := by
  constructor
  · rintro ⟨hsl, c, hc⟩
    refine ⟨c, ?_, hc⟩
    apply Units.ext
    have hdet : g.1.det = 1 := congrArg Units.val hsl
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    simpa using hdet
  · rintro ⟨c, hcn, hc⟩
    refine ⟨?_, c, hc⟩
    rw [slSubgroup, MonoidHom.mem_ker]
    apply Units.ext
    change g.1.det = 1
    rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    have hval := congrArg Units.val hcn
    simpa using hval

lemma det_fin1_sum_fin1 {R : Type*} [CommRing R]
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    A.det = A (Sum.inl 0) (Sum.inl 0) * A (Sum.inr 0) (Sum.inr 0) -
      A (Sum.inl 0) (Sum.inr 0) * A (Sum.inr 0) (Sum.inl 0) := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have h1 : A.det = (Matrix.reindex e e A).det := (Matrix.det_reindex_self e A).symm
  rw [h1, Matrix.det_fin_two]
  have h0 : e.symm 0 = Sum.inl 0 := by decide
  have h1' : e.symm 1 = Sum.inr 0 := by decide
  simp [Matrix.reindex_apply, h0, h1']

lemma mul_J_mul_transpose_fin1 {R : Type*} [CommRing R]
    (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    A * Matrix.J (Fin 1) R * Aᵀ = A.det • Matrix.J (Fin 1) R := by
  ext x y
  rcases x with i | i <;> rcases y with j | j
  · have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, det_fin1_sum_fin1]
    ring
  · have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, det_fin1_sum_fin1]
    ring
  · have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, det_fin1_sum_fin1]
    ring
  · have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi; subst hj
    simp [Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, det_fin1_sum_fin1]
    ring

lemma spSubgroup_one_eq_det_ker (R : Type*) [CommRing R] :
    spSubgroup 1 R = (Matrix.GeneralLinearGroup.det : GL (Fin 1 ⊕ Fin 1) R →* Rˣ).ker := by
  ext g
  constructor
  · intro hg
    rw [MonoidHom.mem_ker]
    apply Units.ext
    have hmul : g.1 * Matrix.J (Fin 1) R * g.1ᵀ = Matrix.J (Fin 1) R := hg
    rw [mul_J_mul_transpose_fin1] at hmul
    have hent := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R =>
      M (Sum.inr 0) (Sum.inl 0)) hmul
    simpa [Matrix.J] using hent
  · intro hg
    rw [MonoidHom.mem_ker] at hg
    have hdet : g.1.det = 1 := congrArg Units.val hg
    change g.1 * Matrix.J (Fin 1) R * g.1ᵀ = Matrix.J (Fin 1) R
    rw [mul_J_mul_transpose_fin1, hdet, one_smul]

lemma single_mul_single_ne {n : ℕ} {R : Type*} [CommRing R]
    {i j l k : Fin n} (hjl : j ≠ l) (r s : R) :
    single i j r * single l k s = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  by_cases h1 : j = t
  · subst h1
    simp [hjl.symm]
  · simp [h1]

lemma spSubgroup_not_normal {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ¬ (spSubgroup n R).Normal := by
  intro hN
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let B : Matrix (Fin n) (Fin n) R := single i0 i0 (1 : R)
  let E : Matrix (Fin n) (Fin n) R := single i1 i0 (1 : R)
  have hEE : E * E = 0 := single_mul_single_ne h01 (1 : R) (1 : R)
  have hEB : E * B = E := by
    simp [E, B]
  let S : GL (Fin n ⊕ Fin n) R :=
    { val := fromBlocks 1 B 0 1
      inv := fromBlocks 1 (-B) 0 1
      val_inv := by
        rw [fromBlocks_multiply]
        simp [fromBlocks_one]
      inv_val := by
        rw [fromBlocks_multiply]
        simp [fromBlocks_one] }
  let T : GL (Fin n ⊕ Fin n) R :=
    { val := fromBlocks (1 + E) 0 0 1
      inv := fromBlocks (1 - E) 0 0 1
      val_inv := by
        rw [fromBlocks_multiply]
        have h1 : (1 + E) * (1 - E) = 1 := by
          rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hEE]
          abel
        simp [h1, fromBlocks_one]
      inv_val := by
        rw [fromBlocks_multiply]
        have h1 : (1 - E) * (1 + E) = 1 := by
          rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, hEE]
          abel
        simp [h1, fromBlocks_one] }
  have hBT : Bᵀ = B := by
    ext a b
    by_cases ha : i0 = a <;> by_cases hb : i0 = b <;> simp [B, Matrix.single_apply, ha, hb]
  have hS : S ∈ spSubgroup n R := by
    change S.1 * Matrix.J (Fin n) R * S.1ᵀ = Matrix.J (Fin n) R
    simp only [S, Matrix.J, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      hBT, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero, add_zero, zero_add]
    have h0 : B + -B = 0 := add_neg_cancel B
    rw [h0]
  have hconj : T * S * T⁻¹ ∈ spSubgroup n R := hN.conj_mem S hS T
  have hM : (T * S * T⁻¹).1 = fromBlocks 1 (B + E) 0 1 := by
    change fromBlocks (1 + E) 0 0 1 * fromBlocks 1 B 0 1 * fromBlocks (1 - E) 0 0 1 =
      fromBlocks 1 (B + E) 0 1
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add]
    have h11 : (1 + E) * (1 - E) = 1 := by
      rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hEE]
      abel
    have h12 : (1 + E) * B = B + E := by
      rw [add_mul, one_mul, hEB]
    rw [h11, h12]
  have hJ : (T * S * T⁻¹).1 * Matrix.J (Fin n) R * (T * S * T⁻¹).1ᵀ = Matrix.J (Fin n) R := hconj
  rw [hM] at hJ
  have hcalc : fromBlocks 1 (B + E) 0 1 * Matrix.J (Fin n) R * (fromBlocks 1 (B + E) 0 1)ᵀ =
      fromBlocks ((B + E) + -(B + E)ᵀ) (-1) 1 0 := by
    simp only [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero, add_zero, zero_add]
  rw [hcalc] at hJ
  have hent := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R =>
    M (Sum.inl i1) (Sum.inl i0)) hJ
  simp [Matrix.J, B, E, h01, h01.symm] at hent

lemma smul_J_inj {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n) {u v : Rˣ}
    (h : (u : R) • Matrix.J (Fin n) R = (v : R) • Matrix.J (Fin n) R) : u = v := by
  apply Units.ext
  let i0 : Fin n := ⟨0, hn⟩
  have hent := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R =>
    M (Sum.inr i0) (Sum.inl i0)) h
  simpa [Matrix.J] using hent

noncomputable def gspSimilitude {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n) :
    gspSubgroup n R →* Rˣ where
  toFun g := Classical.choose g.2
  map_one' := by
    apply smul_J_inj hn
    have hspec := Classical.choose_spec (1 : gspSubgroup n R).2
    simpa using hspec.symm
  map_mul' a b := by
    apply smul_J_inj hn
    let μa : Rˣ := Classical.choose a.2
    let μb : Rˣ := Classical.choose b.2
    have hab := Classical.choose_spec (a * b).2
    have ha : a.1.1 * Matrix.J (Fin n) R * a.1.1ᵀ = (μa : R) • Matrix.J (Fin n) R :=
      Classical.choose_spec a.2
    have hb : b.1.1 * Matrix.J (Fin n) R * b.1.1ᵀ = (μb : R) • Matrix.J (Fin n) R :=
      Classical.choose_spec b.2
    have hmul : (a * b).1.1 * Matrix.J (Fin n) R * (a * b).1.1ᵀ =
        ((μa * μb : Rˣ) : R) • Matrix.J (Fin n) R := by
      calc
        (a * b).1.1 * Matrix.J (Fin n) R * (a * b).1.1ᵀ
            = a.1.1 * (b.1.1 * Matrix.J (Fin n) R * b.1.1ᵀ) * a.1.1ᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = a.1.1 * ((μb : R) • Matrix.J (Fin n) R) * a.1.1ᵀ := by rw [hb]
        _ = (μb : R) • (a.1.1 * Matrix.J (Fin n) R * a.1.1ᵀ) := by simp
        _ = (μb : R) • ((μa : R) • Matrix.J (Fin n) R) := by rw [ha]
        _ = ((μa * μb : Rˣ) : R) • Matrix.J (Fin n) R := by
              rw [smul_smul, Units.val_mul, mul_comm]
    exact hab.symm.trans hmul

def scaleBlocksGL (n : ℕ) {R : Type*} [CommRing R] (u : Rˣ) : GL (Fin n ⊕ Fin n) R where
  val := fromBlocks ((u : R) • 1) 0 0 1
  inv := fromBlocks (((u⁻¹ : Rˣ) : R) • 1) 0 0 1
  val_inv := by
    rw [fromBlocks_multiply]
    simp [smul_smul, fromBlocks_one]
  inv_val := by
    rw [fromBlocks_multiply]
    simp [smul_smul, fromBlocks_one]

lemma gspSimilitude_surjective {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n) :
    Function.Surjective (gspSimilitude (R := R) hn) := by
  intro u
  have hmem : scaleBlocksGL n u ∈ gspSubgroup n R := by
    refine ⟨u, ?_⟩
    change fromBlocks ((u : R) • 1) 0 0 1 * Matrix.J (Fin n) R *
        (fromBlocks ((u : R) • 1) 0 0 1)ᵀ = (u : R) • Matrix.J (Fin n) R
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
  refine ⟨⟨scaleBlocksGL n u, hmem⟩, ?_⟩
  apply smul_J_inj hn
  have hspec := Classical.choose_spec hmem
  have hval : (scaleBlocksGL n u).1 * Matrix.J (Fin n) R * (scaleBlocksGL n u).1ᵀ =
      (u : R) • Matrix.J (Fin n) R := by
    change fromBlocks ((u : R) • 1) 0 0 1 * Matrix.J (Fin n) R *
        (fromBlocks ((u : R) • 1) 0 0 1)ᵀ = (u : R) • Matrix.J (Fin n) R
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
  exact hspec.symm.trans hval

lemma orthSubgroup_not_normal {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ¬ (orthSubgroup n R).Normal := by
  intro hN
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  let Pmat : Matrix (Fin n) (Fin n) R := Matrix.of fun a b => if σ a = b then 1 else 0
  have hσ_inv : ∀ a : Fin n, σ (σ a) = a := fun a => Equiv.swap_apply_self i0 i1 a
  have hPT : Pmatᵀ = Pmat := by
    ext a b
    have hiff : σ b = a ↔ σ a = b := by
      constructor <;> intro h
      · rw [← h, hσ_inv]
      · rw [← h, hσ_inv]
    simp [Pmat, hiff]
  have hPsq : Pmat * Pmat = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
    · simp [Pmat, hσ_inv, Matrix.one_apply]
    · intro t _ ht
      simp [Pmat, Ne.symm ht]
    · intro h
      exact (h (Finset.mem_univ (σ a))).elim
  let P : GL (Fin n) R :=
    { val := Pmat
      inv := Pmat
      val_inv := hPsq
      inv_val := hPsq }
  have hP : P ∈ orthSubgroup n R := by
    change Pmat * Pmatᵀ = 1
    rw [hPT, hPsq]
  let E : Matrix (Fin n) (Fin n) R := single i0 i1 (1 : R)
  have hEE : E * E = 0 := single_mul_single_ne h01.symm (1 : R) (1 : R)
  let T : GL (Fin n) R :=
    { val := 1 + E
      inv := 1 - E
      val_inv := by
        rw [mul_sub, add_mul, add_mul, mul_one, mul_one, one_mul, hEE]
        abel
      inv_val := by
        rw [mul_add, sub_mul, sub_mul, mul_one, mul_one, one_mul, hEE]
        abel }
  have hconj : T * P * T⁻¹ ∈ orthSubgroup n R := hN.conj_mem P hP T
  have hM : (T * P * T⁻¹).1 * (T * P * T⁻¹).1ᵀ = 1 := hconj
  have hEP : ∀ a t : Fin n, ((1 + E) * Pmat) a t =
      Pmat a t + if a = i0 then Pmat i1 t else 0 := by
    intro a t
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single i1]
    · by_cases ha : a = i0
      · subst ha; simp [E]
      · simp [E, ha, Ne.symm ha]
    · intro c _ hc
      simp [E, Ne.symm hc]
    · intro h; exact (h (Finset.mem_univ i1)).elim
  have hTP0 : ∀ t : Fin n, ((1 + E) * Pmat) i0 t =
      (if i1 = t then 1 else 0) + (if i0 = t then 1 else 0) := by
    intro t
    rw [hEP]
    simp [Pmat, σ]
  have hTP1 : ∀ t : Fin n, ((1 + E) * Pmat) i1 t = if i0 = t then 1 else 0 := by
    intro t
    rw [hEP]
    simp [Pmat, σ, h01.symm]
  have hmulE : ∀ (A : Matrix (Fin n) (Fin n) R) (a b : Fin n),
      (A * (1 - E)) a b = A a b - if b = i1 then A a i0 else 0 := by
    intro A a b
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single i0]
    · by_cases hb : b = i1
      · subst hb; simp [E]
      · simp [E, hb, Ne.symm hb]
    · intro c _ hc
      simp [E, Ne.symm hc]
    · intro h; exact (h (Finset.mem_univ i0)).elim
  have hrow0 : ∀ b : Fin n, (T * P * T⁻¹).1 i0 b = if i0 = b then 1 else 0 := by
    intro b
    change ((1 + E) * Pmat * (1 - E)) i0 b = if i0 = b then 1 else 0
    rw [hmulE, hTP0 b, hTP0 i0]
    by_cases hb1 : b = i1
    · subst hb1; simp [h01, h01.symm]
    · by_cases hb0 : i0 = b
      · subst hb0; simp [h01, h01.symm]
      · simp [hb0, hb1, Ne.symm hb1]
  have hrow1 : (T * P * T⁻¹).1 i1 i0 = 1 := by
    change ((1 + E) * Pmat * (1 - E)) i1 i0 = 1
    rw [hmulE, hTP1 i0]
    simp [h01]
  have hent := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i0 i1) hM
  rw [Matrix.mul_apply, Finset.sum_eq_single i0] at hent
  · have h1 : (T * P * T⁻¹).1 i0 i0 * (T * P * T⁻¹).1 i1 i0 = 0 := by
      simpa [h01] using hent
    rw [hrow0 i0, hrow1] at h1
    simp at h1
  · intro t _ ht
    simp [hrow0 t, Ne.symm ht]
  · intro h
    exact (h (Finset.mem_univ i0)).elim

def orthDetHom (n : ℕ) (R : Type*) [CommRing R] : orthSubgroup n R →* mu2Subgroup R where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.det g.1, by
      change (Matrix.GeneralLinearGroup.det g.1) ^ 2 = 1
      apply Units.ext
      have hg : g.1.1 * g.1.1ᵀ = 1 := g.2
      have hdet := congrArg Matrix.det hg
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
      simpa [sq] using hdet⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

lemma orthDetHom_surjective {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n) :
    Function.Surjective (orthDetHom n R) := by
  intro u
  let i0 : Fin n := ⟨0, hn⟩
  let g : GL (Fin n) R := diagGL (Function.update (1 : Fin n → Rˣ) i0 u.1)
  have hg : g ∈ orthSubgroup n R := by
    change g.1 * g.1ᵀ = 1
    have hdiag : g.1 = diagonal (fun i => (Function.update (1 : Fin n → Rˣ) i0 u.1 i : R)) := rfl
    rw [hdiag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = i0
      · subst ha
        have hu2 : (u.1 : R) * (u.1 : R) = 1 := by
          have h := congrArg Units.val u.2
          simpa [sq] using h
        simp [diagonal, hu2]
      · simp [diagonal, Function.update_of_ne ha]
    · simp [diagonal, hab]
  refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
  exact det_diagGL_update i0 u.1

lemma scalar_mem_orthSubgroup_iff {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (g : GL (Fin n) R) :
    (g ∈ orthSubgroup n R ∧ ∃ c : Rˣ, g.1 = (c : R) • 1) ↔
      ∃ c : Rˣ, c ∈ mu2Subgroup R ∧ g.1 = (c : R) • 1 := by
  constructor
  · rintro ⟨horth, c, hc⟩
    refine ⟨c, ?_, hc⟩
    change c ^ 2 = 1
    apply Units.ext
    have h1 : g.1 * g.1ᵀ = 1 := horth
    rw [hc, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul] at h1
    let i0 : Fin n := ⟨0, hn⟩
    have hent := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i0 i0) h1
    simpa [sq] using hent
  · rintro ⟨c, hc2, hc⟩
    refine ⟨?_, c, hc⟩
    change g.1 * g.1ᵀ = 1
    rw [hc, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    have hval : (c : R) * (c : R) = 1 := by
      have h := congrArg Units.val hc2
      simpa [sq] using h
    rw [hval, one_smul]

lemma smul_splitForm_inj {m : ℕ} {R : Type*} [CommRing R] (hm : 0 < m) {u v : Rˣ}
    (h : (u : R) • splitForm m R = (v : R) • splitForm m R) : u = v := by
  apply Units.ext
  let i0 : Fin m := ⟨0, hm⟩
  have hent := congrArg (fun M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R =>
    M (Sum.inr i0) (Sum.inl i0)) h
  simpa [splitForm] using hent

noncomputable def splitOrthSimilitude {m : ℕ} {R : Type*} [CommRing R] (hm : 0 < m) :
    splitOrthSimSubgroup m R →* Rˣ where
  toFun g := Classical.choose g.2
  map_one' := by
    apply smul_splitForm_inj hm
    have hspec := Classical.choose_spec (1 : splitOrthSimSubgroup m R).2
    simpa using hspec.symm
  map_mul' a b := by
    apply smul_splitForm_inj hm
    let μa : Rˣ := Classical.choose a.2
    let μb : Rˣ := Classical.choose b.2
    have hab := Classical.choose_spec (a * b).2
    have ha : a.1.1 * splitForm m R * a.1.1ᵀ = (μa : R) • splitForm m R :=
      Classical.choose_spec a.2
    have hb : b.1.1 * splitForm m R * b.1.1ᵀ = (μb : R) • splitForm m R :=
      Classical.choose_spec b.2
    have hmul : (a * b).1.1 * splitForm m R * (a * b).1.1ᵀ =
        ((μa * μb : Rˣ) : R) • splitForm m R := by
      calc
        (a * b).1.1 * splitForm m R * (a * b).1.1ᵀ
            = a.1.1 * (b.1.1 * splitForm m R * b.1.1ᵀ) * a.1.1ᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = a.1.1 * ((μb : R) • splitForm m R) * a.1.1ᵀ := by rw [hb]
        _ = (μb : R) • (a.1.1 * splitForm m R * a.1.1ᵀ) := by simp
        _ = (μb : R) • ((μa : R) • splitForm m R) := by rw [ha]
        _ = ((μa * μb : Rˣ) : R) • splitForm m R := by
              rw [smul_smul, Units.val_mul, mul_comm]
    exact hab.symm.trans hmul

lemma splitOrthSimilitude_surjective {m : ℕ} {R : Type*} [CommRing R] (hm : 0 < m) :
    Function.Surjective (splitOrthSimilitude (R := R) hm) := by
  intro u
  have hmem : scaleBlocksGL m u ∈ splitOrthSimSubgroup m R := by
    refine ⟨u, ?_⟩
    change fromBlocks ((u : R) • 1) 0 0 1 * splitForm m R *
        (fromBlocks ((u : R) • 1) 0 0 1)ᵀ = (u : R) • splitForm m R
    simp [splitForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
  refine ⟨⟨scaleBlocksGL m u, hmem⟩, ?_⟩
  apply smul_splitForm_inj hm
  have hspec := Classical.choose_spec hmem
  have hval : (scaleBlocksGL m u).1 * splitForm m R * (scaleBlocksGL m u).1ᵀ =
      (u : R) • splitForm m R := by
    change fromBlocks ((u : R) • 1) 0 0 1 * splitForm m R *
        (fromBlocks ((u : R) • 1) 0 0 1)ᵀ = (u : R) • splitForm m R
    simp [splitForm, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
  exact hspec.symm.trans hval

end OMA.P_mo_322617

open Matrix OMA.S_mo_322617 OMA.P_mo_322617 in
theorem OMA.solution : type_of% @OMA.S_mo_322617.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: SL_n ◁ GL_n as a 𝔾_m-torsor with μ_n central stabilizer
    intro R _ n hn
    refine ⟨inferInstance,
      ⟨QuotientGroup.quotientKerEquivOfSurjective
        (Matrix.GeneralLinearGroup.det : GL (Fin n) R →* Rˣ)
        (det_surjective_of_pos hn)⟩,
      scalar_mem_slSubgroup_iff⟩
  · -- Part 2: Sp_{2n} dichotomy and GSp_{2n} 𝔾_m-torsor
    refine ⟨spSubgroup_one_eq_det_ker, fun R _ _ n hn => spSubgroup_not_normal hn, ?_⟩
    intro R _ n hn
    refine ⟨gspSimilitude hn, fun g => Classical.choose_spec g.2, ?_,
      ⟨QuotientGroup.quotientKerEquivOfSurjective (gspSimilitude hn)
        (gspSimilitude_surjective hn)⟩⟩
    intro g
    constructor
    · intro hker
      have h1 : gspSimilitude hn g = 1 := hker
      have hspec := Classical.choose_spec g.2
      change g.1.1 * Matrix.J (Fin n) R * g.1.1ᵀ = Matrix.J (Fin n) R
      rw [hspec]
      change (gspSimilitude hn g : R) • Matrix.J (Fin n) R = Matrix.J (Fin n) R
      rw [h1, Units.val_one, one_smul]
    · intro hsp
      change gspSimilitude hn g = 1
      apply smul_J_inj hn
      have hspec := Classical.choose_spec g.2
      have hg : g.1.1 * Matrix.J (Fin n) R * g.1.1ᵀ = Matrix.J (Fin n) R := hsp
      simpa [gspSimilitude] using hspec.symm.trans hg
  · -- Part 3: O_n non-normality in GL_n, μ_2-torsor O_n / SO_n ≃* μ_2, and μ_2-gerbe center
    refine ⟨fun R _ _ n hn => orthSubgroup_not_normal hn, ?_⟩
    intro R _ n hn
    refine ⟨⟨orthDetHom n R, fun _ => rfl, ?_,
      ⟨QuotientGroup.quotientKerEquivOfSurjective (orthDetHom n R)
        (orthDetHom_surjective hn)⟩⟩,
      scalar_mem_orthSubgroup_iff hn⟩
    intro g
    constructor
    · intro hker
      rw [slSubgroup, MonoidHom.mem_ker]
      exact congrArg Subtype.val hker
    · intro hsl
      rw [MonoidHom.mem_ker]
      exact Subtype.ext hsl
  · -- Part 4: Split orthogonal similitude 𝔾_m-torsor GO(H_{2m}) / O(H_{2m}) ≃* Rˣ
    intro R _ m hm
    refine ⟨splitOrthSimilitude hm, fun g => Classical.choose_spec g.2, ?_,
      ⟨QuotientGroup.quotientKerEquivOfSurjective (splitOrthSimilitude hm)
        (splitOrthSimilitude_surjective hm)⟩⟩
    intro g
    constructor
    · intro hker
      have h1 : splitOrthSimilitude hm g = 1 := hker
      have hspec := Classical.choose_spec g.2
      change g.1.1 * splitForm m R * g.1.1ᵀ = splitForm m R
      rw [hspec]
      change (splitOrthSimilitude hm g : R) • splitForm m R = splitForm m R
      rw [h1, Units.val_one, one_smul]
    · intro horth
      change splitOrthSimilitude hm g = 1
      apply smul_splitForm_inj hm
      have hspec := Classical.choose_spec g.2
      have hg : g.1.1 * splitForm m R * g.1.1ᵀ = splitForm m R := horth
      simpa [splitOrthSimilitude] using hspec.symm.trans hg
