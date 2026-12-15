import OMAStatements.S_mo_53174

/-!
# Proof of MathOverflow 53174

We prove the Double Centralizer characterization of multiplicity-free commuting actions
`(A, B)` on a finite-dimensional vector space over an algebraically closed field, together
with the algebraic Peter–Weyl theorem for finite groups `G × G` acting on `G → F`.
-/

namespace OMA.P_mo_53174

section BlockMatrixCentralizer

private abbrev BlockSpace (F : Type*) {r : ℕ} (d m : Fin r → ℕ) :=
  Π i : Fin r, Matrix (Fin (d i)) (Fin (m i)) F

private def leftAct {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F) :
    Module.End F (BlockSpace F d m) where
  toFun M i := X i * M i
  map_add' _ _ := by ext i j l; simp [Matrix.mul_add]
  map_smul' c _ := by ext i j l; simp [Matrix.mul_smul]

private def rightAct {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F) :
    Module.End F (BlockSpace F d m) where
  toFun M i := M i * Y i
  map_add' _ _ := by ext i j l; simp [Matrix.add_mul]
  map_smul' c _ := by ext i j l; simp [Matrix.smul_mul]

private lemma leftAct_apply {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F) (M : BlockSpace F d m) (i : Fin r) :
    leftAct X M i = X i * M i := rfl

private lemma rightAct_apply {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F) (M : BlockSpace F d m) (i : Fin r) :
    rightAct Y M i = M i * Y i := rfl

private lemma leftAct_comm_rightAct {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F)
    (Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F) :
    leftAct (m := m) X * rightAct (d := d) Y = rightAct (d := d) Y * leftAct (m := m) X := by
  ext M i j l
  simp [Module.End.mul_apply, leftAct_apply, rightAct_apply, Matrix.mul_assoc]

private lemma blockSpace_decomp {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (M : BlockSpace F d m) :
    M = ∑ i : Fin r, ∑ j : Fin (d i), ∑ l : Fin (m i),
      M i j l • Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i
        (Matrix.single j l (1 : F)) := by
  classical
  ext i₀ j₀ l₀
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single l₀]
      · simp
      · intro l _ hl; simp [Matrix.single, hl]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj
      refine Finset.sum_eq_zero (fun l _ => ?_)
      simp [Matrix.single, hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun l _ => ?_))
    simp [Pi.single_eq_of_ne hi.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma centralizer_leftAct {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (hd : ∀ i, 0 < d i) (S : Module.End F (BlockSpace F d m)) :
    (∀ X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F,
      S * leftAct X = leftAct X * S) ↔
    ∃ Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F, S = rightAct Y := by
  classical
  constructor
  · intro hcomm
    let Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F := fun i l₁ l₂ =>
      S (Pi.single i (Matrix.single ⟨0, hd i⟩ l₁ (1 : F))) i ⟨0, hd i⟩ l₂
    refine ⟨Y, ?_⟩
    apply LinearMap.ext; intro M; ext i₀ j₀ l₀
    conv_lhs => rw [blockSpace_decomp M]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, rightAct_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · refine Finset.sum_congr rfl (fun l₁ _ => ?_)
        congr 1
        let X₀ : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F :=
          Pi.single i₀ (Matrix.single j₀ ⟨0, hd i₀⟩ (1 : F))
        have hsing : Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i₀
            (Matrix.single j₀ l₁ (1 : F)) =
            leftAct X₀ (Pi.single i₀ (Matrix.single ⟨0, hd i₀⟩ l₁ (1 : F))) := by
          ext i j l
          by_cases hi : i = i₀
          · subst hi
            simp only [leftAct_apply, X₀, Pi.single_eq_same, Matrix.mul_apply]
            rw [Finset.sum_eq_single (⟨0, hd i⟩ : Fin (d i))]
            · by_cases hj : j₀ = j <;> by_cases hl : l₁ = l <;> simp [hj, hl]
            · intro k _ hk; simp [hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [leftAct_apply, X₀, Pi.single_eq_of_ne hi]
        rw [hsing]
        have hc := LinearMap.congr_fun (hcomm X₀)
          (Pi.single i₀ (Matrix.single ⟨0, hd i₀⟩ l₁ (1 : F)))
        simp only [Module.End.mul_apply] at hc
        rw [hc]
        simp only [leftAct_apply, X₀, Pi.single_eq_same, Matrix.mul_apply, Y]
        rw [Finset.sum_eq_single (⟨0, hd i₀⟩ : Fin (d i₀))]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj
        refine Finset.sum_eq_zero (fun l₁ _ => ?_)
        let X₀ : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F :=
          Pi.single i₀ (Matrix.single j ⟨0, hd i₀⟩ (1 : F))
        have hsing : Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i₀
            (Matrix.single j l₁ (1 : F)) =
            leftAct X₀ (Pi.single i₀ (Matrix.single ⟨0, hd i₀⟩ l₁ (1 : F))) := by
          ext i j' l
          by_cases hi : i = i₀
          · subst hi
            simp only [leftAct_apply, X₀, Pi.single_eq_same, Matrix.mul_apply]
            rw [Finset.sum_eq_single (⟨0, hd i⟩ : Fin (d i))]
            · by_cases hj' : j = j' <;> by_cases hl : l₁ = l <;> simp [hj', hl]
            · intro k _ hk; simp [hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [leftAct_apply, X₀, Pi.single_eq_of_ne hi]
        rw [hsing]
        have hc := LinearMap.congr_fun (hcomm X₀)
          (Pi.single i₀ (Matrix.single ⟨0, hd i₀⟩ l₁ (1 : F)))
        simp only [Module.End.mul_apply] at hc
        rw [hc]
        simp only [leftAct_apply, X₀, Pi.single_eq_same, Matrix.mul_apply]
        have hzero : ∑ k : Fin (d i₀), Matrix.single j ⟨0, hd i₀⟩ (1 : F) j₀ k *
            S (Pi.single i₀ (Matrix.single ⟨0, hd i₀⟩ l₁ (1 : F))) i₀ k l₀ = 0 := by
          refine Finset.sum_eq_zero (fun k _ => ?_)
          simp [hj]
        rw [hzero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun l₁ _ => ?_))
      let X₀ : Π k : Fin r, Matrix (Fin (d k)) (Fin (d k)) F :=
        Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) F)
      have hsing : Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i
          (Matrix.single j l₁ (1 : F)) =
          leftAct X₀ (Pi.single i (Matrix.single j l₁ (1 : F))) := by
        ext k j' l
        by_cases hk : k = i
        · subst hk; simp [leftAct_apply, X₀]
        · simp [leftAct_apply, X₀, Pi.single_eq_of_ne hk]
      rw [hsing]
      have hc := LinearMap.congr_fun (hcomm X₀) (Pi.single i (Matrix.single j l₁ (1 : F)))
      simp only [Module.End.mul_apply] at hc
      rw [hc]
      simp [leftAct_apply, X₀, Pi.single_eq_of_ne hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rintro ⟨Y, rfl⟩ X
    exact (leftAct_comm_rightAct X Y).symm

private lemma centralizer_rightAct {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (hm : ∀ i, 0 < m i) (S : Module.End F (BlockSpace F d m)) :
    (∀ Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F,
      S * rightAct Y = rightAct Y * S) ↔
    ∃ X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F, S = leftAct X := by
  classical
  constructor
  · intro hcomm
    let X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F := fun i j₁ j₂ =>
      S (Pi.single i (Matrix.single j₂ ⟨0, hm i⟩ (1 : F))) i j₁ ⟨0, hm i⟩
    refine ⟨X, ?_⟩
    apply LinearMap.ext; intro M; ext i₀ j₀ l₀
    conv_lhs => rw [blockSpace_decomp M]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, leftAct_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single l₀]
      · refine Finset.sum_congr rfl (fun j₂ _ => ?_)
        rw [mul_comm]
        congr 1
        let Y₀ : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F :=
          Pi.single i₀ (Matrix.single ⟨0, hm i₀⟩ l₀ (1 : F))
        have hsing : Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i₀
            (Matrix.single j₂ l₀ (1 : F)) =
            rightAct Y₀ (Pi.single i₀ (Matrix.single j₂ ⟨0, hm i₀⟩ (1 : F))) := by
          ext i j l
          by_cases hi : i = i₀
          · subst hi
            simp only [rightAct_apply, Y₀, Pi.single_eq_same, Matrix.mul_apply]
            rw [Finset.sum_eq_single (⟨0, hm i⟩ : Fin (m i))]
            · by_cases hj : j₂ = j <;> by_cases hl : l₀ = l <;> simp [hj, hl]
            · intro k _ hk; simp [hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [rightAct_apply, Y₀, Pi.single_eq_of_ne hi]
        rw [hsing]
        have hc := LinearMap.congr_fun (hcomm Y₀)
          (Pi.single i₀ (Matrix.single j₂ ⟨0, hm i₀⟩ (1 : F)))
        simp only [Module.End.mul_apply] at hc
        rw [hc]
        simp only [rightAct_apply, Y₀, Pi.single_eq_same, Matrix.mul_apply, X]
        rw [Finset.sum_eq_single (⟨0, hm i₀⟩ : Fin (m i₀))]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro l _ hl
        refine Finset.sum_eq_zero (fun j₂ _ => ?_)
        let Y₀ : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F :=
          Pi.single i₀ (Matrix.single ⟨0, hm i₀⟩ l (1 : F))
        have hsing : Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i₀
            (Matrix.single j₂ l (1 : F)) =
            rightAct Y₀ (Pi.single i₀ (Matrix.single j₂ ⟨0, hm i₀⟩ (1 : F))) := by
          ext i j l'
          by_cases hi : i = i₀
          · subst hi
            simp only [rightAct_apply, Y₀, Pi.single_eq_same, Matrix.mul_apply]
            rw [Finset.sum_eq_single (⟨0, hm i⟩ : Fin (m i))]
            · by_cases hj : j₂ = j <;> by_cases hl' : l = l' <;> simp [hj, hl']
            · intro k _ hk; simp [hk.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [rightAct_apply, Y₀, Pi.single_eq_of_ne hi]
        rw [hsing]
        have hc := LinearMap.congr_fun (hcomm Y₀)
          (Pi.single i₀ (Matrix.single j₂ ⟨0, hm i₀⟩ (1 : F)))
        simp only [Module.End.mul_apply] at hc
        rw [hc]
        simp only [rightAct_apply, Y₀, Pi.single_eq_same, Matrix.mul_apply]
        have hzero : ∑ k : Fin (m i₀),
            S (Pi.single i₀ (Matrix.single j₂ ⟨0, hm i₀⟩ (1 : F))) i₀ j₀ k *
            Matrix.single ⟨0, hm i₀⟩ l (1 : F) k l₀ = 0 := by
          refine Finset.sum_eq_zero (fun k _ => ?_)
          simp [hl]
        rw [hzero, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun l _ => ?_))
      let Y₀ : Π k : Fin r, Matrix (Fin (m k)) (Fin (m k)) F :=
        Pi.single i (1 : Matrix (Fin (m i)) (Fin (m i)) F)
      have hsing : Pi.single (M := fun k => Matrix (Fin (d k)) (Fin (m k)) F) i
          (Matrix.single j l (1 : F)) =
          rightAct Y₀ (Pi.single i (Matrix.single j l (1 : F))) := by
        ext k j' l'
        by_cases hk : k = i
        · subst hk; simp [rightAct_apply, Y₀]
        · simp [rightAct_apply, Y₀, Pi.single_eq_of_ne hk]
      rw [hsing]
      have hc := LinearMap.congr_fun (hcomm Y₀) (Pi.single i (Matrix.single j l (1 : F)))
      simp only [Module.End.mul_apply] at hc
      rw [hc]
      simp [rightAct_apply, Y₀, Pi.single_eq_of_ne hi.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rintro ⟨X, rfl⟩ Y
    exact leftAct_comm_rightAct X Y

private lemma leftAct_eq_rightAct_scalar {F : Type*} [Field F] {r : ℕ} {d m : Fin r → ℕ}
    (hm : ∀ i, 0 < m i)
    {X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F}
    {Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F}
    (h : leftAct (m := m) X = rightAct (d := d) Y) :
    ∃ c : Fin r → F, ∀ i, X i = c i • (1 : Matrix (Fin (d i)) (Fin (d i)) F) := by
  classical
  refine ⟨fun i => Y i ⟨0, hm i⟩ ⟨0, hm i⟩, fun i => ?_⟩
  ext j₁ j₂
  have hev := congrFun (congrFun (congrFun (LinearMap.congr_fun h
    (Pi.single i (Matrix.single j₂ ⟨0, hm i⟩ (1 : F)))) i) j₁) ⟨0, hm i⟩
  simp only [leftAct_apply, rightAct_apply, Pi.single_eq_same, Matrix.mul_apply] at hev
  have hlhs : ∑ k : Fin (d i), X i j₁ k * Matrix.single j₂ (⟨0, hm i⟩ : Fin (m i)) (1 : F) k (⟨0, hm i⟩ : Fin (m i)) =
      X i j₁ j₂ := by
    rw [Finset.sum_eq_single j₂]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  have hrhs : ∑ k : Fin (m i), Matrix.single j₂ (⟨0, hm i⟩ : Fin (m i)) (1 : F) j₁ k * Y i k (⟨0, hm i⟩ : Fin (m i)) =
      if j₁ = j₂ then Y i ⟨0, hm i⟩ ⟨0, hm i⟩ else 0 := by
    rw [Finset.sum_eq_single (⟨0, hm i⟩ : Fin (m i))]
    · by_cases hj : j₁ = j₂
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · intro k _ hk; simp [hk.symm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  rw [hlhs, hrhs] at hev
  rw [hev]
  by_cases hj : j₁ = j₂ <;> simp [hj]

private lemma multFree_mutual_centralizers {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A B : Subalgebra F (Module.End F V)}
    (h : OMA.S_mo_53174.IsMultiplicityFreePair A B) :
    OMA.S_mo_53174.centralizerSubalg A = B ∧ OMA.S_mo_53174.centralizerSubalg B = A := by
  rcases h with ⟨r, d, m, hd, hm, Φ, hA, hB⟩
  let conj : Module.End F V → Module.End F (BlockSpace F d m) :=
    fun T => (Φ.toLinearMap.comp T).comp Φ.symm.toLinearMap
  have hconj_mul : ∀ T₁ T₂, conj (T₁ * T₂) = conj T₁ * conj T₂ := fun T₁ T₂ => by
    apply LinearMap.ext; intro M
    simp [conj, Module.End.mul_apply]
  have hconj_inj : Function.Injective conj := fun T₁ T₂ h => by
    ext v
    have hv := LinearMap.congr_fun h (Φ v)
    simp only [conj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hv
    exact Φ.injective hv
  have hconj_A : ∀ T, T ∈ A ↔ ∃ X, conj T = leftAct X := fun T => by
    rw [hA]
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨X, ?_⟩
      apply LinearMap.ext; intro M; funext i
      simpa [conj, leftAct_apply] using hX (Φ.symm M) i
    · rintro ⟨X, hX⟩
      refine ⟨X, fun v i => ?_⟩
      have hv := congrFun (LinearMap.congr_fun hX (Φ v)) i
      simpa [conj, leftAct_apply] using hv
  have hconj_B : ∀ T, T ∈ B ↔ ∃ Y, conj T = rightAct Y := fun T => by
    rw [hB]
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨Y, ?_⟩
      apply LinearMap.ext; intro M; funext i
      simpa [conj, rightAct_apply] using hY (Φ.symm M) i
    · rintro ⟨Y, hY⟩
      refine ⟨Y, fun v i => ?_⟩
      have hv := congrFun (LinearMap.congr_fun hY (Φ v)) i
      simpa [conj, rightAct_apply] using hv
  have hsurj_A : ∀ X, ∃ T ∈ A, conj T = leftAct X := fun X => by
    let T : Module.End F V := (Φ.symm.toLinearMap.comp (leftAct X)).comp Φ.toLinearMap
    have hT : conj T = leftAct X := by
      apply LinearMap.ext; intro M
      simp [conj, T]
    exact ⟨T, (hconj_A T).mpr ⟨X, hT⟩, hT⟩
  have hsurj_B : ∀ Y, ∃ T ∈ B, conj T = rightAct Y := fun Y => by
    let T : Module.End F V := (Φ.symm.toLinearMap.comp (rightAct Y)).comp Φ.toLinearMap
    have hT : conj T = rightAct Y := by
      apply LinearMap.ext; intro M
      simp [conj, T]
    exact ⟨T, (hconj_B T).mpr ⟨Y, hT⟩, hT⟩
  constructor
  · ext T
    rw [OMA.S_mo_53174.centralizerSubalg, Subalgebra.mem_centralizer_iff, hconj_B]
    rw [← centralizer_leftAct hd (conj T)]
    constructor
    · intro hT X
      rcases hsurj_A X with ⟨S, hSA, hSX⟩
      have hcomm := hT S hSA
      have := congrArg conj hcomm
      rw [hconj_mul, hconj_mul, hSX] at this
      exact this.symm
    · intro hT S hSA
      rcases (hconj_A S).mp hSA with ⟨X, hSX⟩
      apply hconj_inj
      rw [hconj_mul, hconj_mul, hSX]
      exact (hT X).symm
  · ext T
    rw [OMA.S_mo_53174.centralizerSubalg, Subalgebra.mem_centralizer_iff, hconj_A]
    rw [← centralizer_rightAct hm (conj T)]
    constructor
    · intro hT Y
      rcases hsurj_B Y with ⟨S, hSB, hSY⟩
      have hcomm := hT S hSB
      have := congrArg conj hcomm
      rw [hconj_mul, hconj_mul, hSY] at this
      exact this.symm
    · intro hT S hSB
      rcases (hconj_B S).mp hSB with ⟨Y, hSY⟩
      apply hconj_inj
      rw [hconj_mul, hconj_mul, hSY]
      exact (hT Y).symm

private lemma multFree_joint_centralizer {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A B : Subalgebra F (Module.End F V)}
    (h : OMA.S_mo_53174.IsMultiplicityFreePair A B) :
    OMA.S_mo_53174.centralizerSubalg (A ⊔ B) = A ⊓ B ∧
    ∀ T₁ T₂ : Module.End F V, T₁ ∈ A ⊓ B → T₂ ∈ A ⊓ B → T₁ * T₂ = T₂ * T₁ := by
  have hmut := multFree_mutual_centralizers h
  have hjoint : OMA.S_mo_53174.centralizerSubalg (A ⊔ B) = A ⊓ B := by
    ext T
    simp only [OMA.S_mo_53174.centralizerSubalg, Subalgebra.mem_centralizer_iff]
    constructor
    · intro hT
      have h1 : T ∈ OMA.S_mo_53174.centralizerSubalg A := fun S hS =>
        hT S (Algebra.mem_sup_left hS)
      have h2 : T ∈ OMA.S_mo_53174.centralizerSubalg B := fun S hS =>
        hT S (Algebra.mem_sup_right hS)
      rw [hmut.1] at h1
      rw [hmut.2] at h2
      exact ⟨h2, h1⟩
    · rintro ⟨hTA, hTB⟩ S hS
      have hTB' : T ∈ OMA.S_mo_53174.centralizerSubalg A := by rw [hmut.1]; exact hTB
      have hTA' : T ∈ OMA.S_mo_53174.centralizerSubalg B := by rw [hmut.2]; exact hTA
      have hsub : A ⊔ B ≤ Subalgebra.centralizer F ({T} : Set (Module.End F V)) := by
        refine sup_le ?_ ?_
        · intro a ha _ hEq
          rw [Set.mem_singleton_iff] at hEq
          subst hEq
          exact (hTB' a ha).symm
        · intro b hb _ hEq
          rw [Set.mem_singleton_iff] at hEq
          subst hEq
          exact (hTA' b hb).symm
      exact (hsub hS T rfl).symm
  refine ⟨hjoint, fun T₁ T₂ h₁ h₂ => ?_⟩
  rcases h with ⟨r, d, m, hd, hm, Φ, hA, hB⟩
  rcases (hA T₁).mp h₁.1 with ⟨X₁, hX₁⟩
  rcases (hB T₁).mp h₁.2 with ⟨Y₁, hY₁⟩
  rcases (hA T₂).mp h₂.1 with ⟨X₂, hX₂⟩
  rcases (hB T₂).mp h₂.2 with ⟨Y₂, hY₂⟩
  have h1eq : leftAct (m := m) X₁ = rightAct (d := d) Y₁ := by
    apply LinearMap.ext; intro M; funext i
    have h1 := hX₁ (Φ.symm M) i; have h2 := hY₁ (Φ.symm M) i
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    rw [leftAct_apply, rightAct_apply, ← h1, ← h2]
  have h2eq : leftAct (m := m) X₂ = rightAct (d := d) Y₂ := by
    apply LinearMap.ext; intro M; funext i
    have h1 := hX₂ (Φ.symm M) i; have h2 := hY₂ (Φ.symm M) i
    simp only [LinearEquiv.apply_symm_apply] at h1 h2
    rw [leftAct_apply, rightAct_apply, ← h1, ← h2]
  rcases leftAct_eq_rightAct_scalar hm h1eq with ⟨c₁, hc₁⟩
  rcases leftAct_eq_rightAct_scalar hm h2eq with ⟨c₂, hc₂⟩
  ext v
  apply Φ.injective
  ext i j l
  have h12 : Φ ((T₁ * T₂) v) i = (X₁ i * X₂ i) * Φ v i := by
    rw [Module.End.mul_apply, hX₁, hX₂, Matrix.mul_assoc]
  have h21 : Φ ((T₂ * T₁) v) i = (X₂ i * X₁ i) * Φ v i := by
    rw [Module.End.mul_apply, hX₂, hX₁, Matrix.mul_assoc]
  rw [h12, h21, hc₁ i, hc₂ i]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.smul_apply, smul_eq_mul]; ring

end BlockMatrixCentralizer

section DoubleCentralizer

private lemma isSemisimpleRing_of_isSemisimpleModule_subalg {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (A : Subalgebra F (Module.End F V)) (hss : IsSemisimpleModule A V) :
    IsSemisimpleRing A := by
  let b := Module.finBasis F V
  let ι : A →ₗ[A] (Fin (Module.finrank F V) → V) :=
    { toFun := fun a k => a.1 (b k)
      map_add' := fun a₁ a₂ => by ext k; rfl
      map_smul' := fun r a => by ext k; rfl }
  have hinj : Function.Injective ι := by
    intro a₁ a₂ h
    apply Subtype.ext
    apply b.ext
    intro k
    exact congrFun h k
  have hss_pi : IsSemisimpleModule A (Fin (Module.finrank F V) → V) := inferInstance
  have hss_range : IsSemisimpleModule A (LinearMap.range ι) := inferInstance
  let e : A ≃ₗ[A] LinearMap.range ι := LinearEquiv.ofInjective ι hinj
  exact e.isSemisimpleModule_iff.mpr hss_range

private lemma double_centralizer_main {F V : Type}
    [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (A : Subalgebra F (Module.End F V)) (hss : IsSemisimpleModule A V) :
    OMA.S_mo_53174.IsMultiplicityFreePair A (OMA.S_mo_53174.centralizerSubalg A) ∧
    OMA.S_mo_53174.centralizerSubalg (OMA.S_mo_53174.centralizerSubalg A) = A := by
  classical
  have hss_ring : IsSemisimpleRing A := isSemisimpleRing_of_isSemisimpleModule_subalg A hss
  have hfin_A : FiniteDimensional F A := inferInstance
  obtain ⟨r, d, hd_nz, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  have hd : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd_nz i).out
  let E : ∀ (i : Fin r), Fin (d i) → Fin (d i) → A :=
    fun i j k => e.symm (Pi.single i (Matrix.single j k (1 : F)))
  have hE_mul : ∀ (i₁ i₂ : Fin r) (j₁ k₁ : Fin (d i₁)) (j₂ k₂ : Fin (d i₂)),
      E i₁ j₁ k₁ * E i₂ j₂ k₂ =
        if hi : i₁ = i₂ then
          if k₁ = hi ▸ j₂ then E i₁ j₁ (hi ▸ k₂) else 0
        else 0 := by
    intro i₁ i₂ j₁ k₁ j₂ k₂
    apply e.injective
    simp only [map_mul, E, AlgEquiv.apply_symm_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [dif_pos]
      by_cases hk : k₁ = j₂
      · subst hk
        ext i j k
        by_cases h : i = i₁
        · subst h
          simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, if_pos,
            AlgEquiv.apply_symm_apply]
          rw [Finset.sum_eq_single k₁]
          · by_cases hj : j₁ = j <;> by_cases hk2 : k₂ = k <;> simp [hj, hk2]
          · intro x _ hx; simp [hx.symm]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · simp [Pi.single_eq_of_ne h]
      · simp only [hk, if_false, map_zero]
        ext i j k
        by_cases h : i = i₁
        · subst h
          simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Pi.zero_apply,
            Matrix.zero_apply]
          refine Finset.sum_eq_zero (fun x _ => ?_)
          by_cases hx : x = k₁
          · subst hx; simp only [Matrix.single_apply, Ne.symm hk, false_and, ↓reduceIte, mul_zero]
          · simp only [Matrix.single_apply, Ne.symm hx, and_false, ↓reduceIte, zero_mul]
        · simp [Pi.single_eq_of_ne h]
    · simp only [hi, dite_false, map_zero]
      ext i j k
      by_cases h1 : i = i₁
      · subst h1; simp [Pi.single_eq_of_ne hi]
      · simp [Pi.single_eq_of_ne h1]
  have hE_sum : ∑ i : Fin r, ∑ j : Fin (d i), E i j j = 1 := by
    apply e.injective
    simp only [map_sum, map_one, E, AlgEquiv.apply_symm_apply]
    ext i₀ j₀ k₀
    simp only [Finset.sum_apply, Matrix.sum_apply, Pi.one_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · by_cases hjk : j₀ = k₀ <;> simp [hjk]
      · intro j _ hj; simp [hj]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro i _ hi
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [Pi.single_eq_of_ne hi.symm]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  let W : Fin r → Submodule F V := fun i => LinearMap.range (E i ⟨0, hd i⟩ ⟨0, hd i⟩).1
  let m : Fin r → ℕ := fun i => Module.finrank F (W i)
  have hm : ∀ i, 0 < m i := by
    intro i
    by_contra h0
    have hm0 : m i = 0 := Nat.eq_zero_of_not_pos h0
    have hsub : Subsingleton (W i) := Module.finrank_zero_iff.mp hm0
    have hE0 : E i ⟨0, hd i⟩ ⟨0, hd i⟩ = 0 := by
      apply Subtype.ext
      ext v
      have hv : (⟨(E i ⟨0, hd i⟩ ⟨0, hd i⟩).1 v, ⟨v, rfl⟩⟩ : W i) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val hv
    have he0 : e (E i ⟨0, hd i⟩ ⟨0, hd i⟩) = 0 := by rw [hE0, map_zero]
    have h1 : (e (E i ⟨0, hd i⟩ ⟨0, hd i⟩)) i ⟨0, hd i⟩ ⟨0, hd i⟩ = (1 : F) := by
      simp [E, Matrix.single]
    rw [he0] at h1
    exact zero_ne_one h1
  let ψ : ∀ i : Fin r, W i ≃ₗ[F] (Fin (m i) → F) := fun i => (Module.finBasis F (W i)).equivFun
  have hmemW : ∀ (i : Fin r) (j : Fin (d i)) (v : V), (E i ⟨0, hd i⟩ j).1 v ∈ W i := by
    intro i j v
    refine ⟨(E i ⟨0, hd i⟩ j).1 v, ?_⟩
    have hmul : (E i ⟨0, hd i⟩ ⟨0, hd i⟩ * E i ⟨0, hd i⟩ j) = E i ⟨0, hd i⟩ j := by
      simpa using hE_mul i i ⟨0, hd i⟩ ⟨0, hd i⟩ ⟨0, hd i⟩ j
    have h1 := LinearMap.congr_fun (congrArg Subtype.val hmul) v
    simpa [Module.End.mul_apply] using h1
  let Φ_to : V →ₗ[F] BlockSpace F d m :=
    { toFun := fun v i j l => ψ i ⟨(E i ⟨0, hd i⟩ j).1 v, hmemW i j v⟩ l
      map_add' := fun v₁ v₂ => by
        ext i j l
        have hadd : (⟨(E i ⟨0, hd i⟩ j).1 (v₁ + v₂), hmemW i j (v₁ + v₂)⟩ : W i) =
            ⟨(E i ⟨0, hd i⟩ j).1 v₁, hmemW i j v₁⟩ + ⟨(E i ⟨0, hd i⟩ j).1 v₂, hmemW i j v₂⟩ := by
          ext; exact map_add _ v₁ v₂
        rw [hadd, map_add]; rfl
      map_smul' := fun c v => by
        ext i j l
        have hsmul : (⟨(E i ⟨0, hd i⟩ j).1 (c • v), hmemW i j (c • v)⟩ : W i) =
            c • ⟨(E i ⟨0, hd i⟩ j).1 v, hmemW i j v⟩ := by
          ext; exact map_smul _ c v
        rw [hsmul, map_smul]; rfl }
  let Φ_inv : BlockSpace F d m →ₗ[F] V :=
    { toFun := fun M => ∑ i : Fin r, ∑ j : Fin (d i), (E i j ⟨0, hd i⟩).1 ((ψ i).symm (M i j)).1
      map_add' := fun M₁ M₂ => by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        have hrow : (M₁ + M₂) i j = M₁ i j + M₂ i j := rfl
        rw [hrow, map_add, Submodule.coe_add, map_add]
      map_smul' := fun c M => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        have hrow : (c • M) i j = c • M i j := rfl
        rw [hrow, map_smul, Submodule.coe_smul, map_smul] }
  have hleft : Function.LeftInverse Φ_inv Φ_to := by
    intro v
    have h1 : ∀ i j, ((ψ i).symm (Φ_to v i j)).1 = (E i ⟨0, hd i⟩ j).1 v := fun i j => by
      have : Φ_to v i j = ψ i ⟨(E i ⟨0, hd i⟩ j).1 v, hmemW i j v⟩ := rfl
      rw [this, LinearEquiv.symm_apply_apply]
    simp only [Φ_inv, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ i : Fin r, ∑ j : Fin (d i), (E i j ⟨0, hd i⟩).1 ((ψ i).symm (Φ_to v i j)).1
        = ∑ i : Fin r, ∑ j : Fin (d i), (E i j ⟨0, hd i⟩ * E i ⟨0, hd i⟩ j).1 v := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [h1 i j]; rfl
      _ = ∑ i : Fin r, ∑ j : Fin (d i), (E i j j).1 v := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          have hmul : E i j ⟨0, hd i⟩ * E i ⟨0, hd i⟩ j = E i j j := by
            simpa using hE_mul i i j ⟨0, hd i⟩ ⟨0, hd i⟩ j
          rw [hmul]
      _ = (∑ i : Fin r, ∑ j : Fin (d i), E i j j).1 v := by
          simp [LinearMap.sum_apply]
      _ = v := by rw [hE_sum]; rfl
  have hright : Function.RightInverse Φ_inv Φ_to := by
    intro M
    ext i₀ j₀ l₀
    have harg : (E i₀ ⟨0, hd i₀⟩ j₀).1 (Φ_inv M) = ((ψ i₀).symm (M i₀ j₀)).1 := by
      simp only [Φ_inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · have hmul : E i₀ ⟨0, hd i₀⟩ j₀ * E i₀ j₀ ⟨0, hd i₀⟩ = E i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ := by
            simpa using hE_mul i₀ i₀ ⟨0, hd i₀⟩ j₀ j₀ ⟨0, hd i₀⟩
          change (E i₀ ⟨0, hd i₀⟩ j₀ * E i₀ j₀ ⟨0, hd i₀⟩).1 ((ψ i₀).symm (M i₀ j₀)).1 = _
          rw [hmul]
          rcases ((ψ i₀).symm (M i₀ j₀)).2 with ⟨u, hu⟩
          rw [← hu]
          have hidem : E i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ * E i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ =
              E i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ := by
            simpa using hE_mul i₀ i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩
          change (E i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩ * E i₀ ⟨0, hd i₀⟩ ⟨0, hd i₀⟩).1 u = _
          rw [hidem]
        · intro j _ hj
          have hmul : E i₀ ⟨0, hd i₀⟩ j₀ * E i₀ j ⟨0, hd i₀⟩ = 0 := by
            have := hE_mul i₀ i₀ ⟨0, hd i₀⟩ j₀ j ⟨0, hd i₀⟩
            simpa [hj.symm] using this
          change (E i₀ ⟨0, hd i₀⟩ j₀ * E i₀ j ⟨0, hd i₀⟩).1 _ = 0
          rw [hmul]; rfl
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have hmul : E i₀ ⟨0, hd i₀⟩ j₀ * E i j ⟨0, hd i⟩ = 0 := by
          have := hE_mul i₀ i ⟨0, hd i₀⟩ j₀ j ⟨0, hd i⟩
          simpa [hi.symm] using this
        change (E i₀ ⟨0, hd i₀⟩ j₀ * E i j ⟨0, hd i⟩).1 _ = 0
        rw [hmul]; rfl
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hsub : (⟨(E i₀ ⟨0, hd i₀⟩ j₀).1 (Φ_inv M), hmemW i₀ j₀ (Φ_inv M)⟩ : W i₀) =
        (ψ i₀).symm (M i₀ j₀) := Subtype.ext harg
    change ψ i₀ ⟨(E i₀ ⟨0, hd i₀⟩ j₀).1 (Φ_inv M), hmemW i₀ j₀ (Φ_inv M)⟩ l₀ = M i₀ j₀ l₀
    rw [hsub, LinearEquiv.apply_symm_apply]
  let Φ : V ≃ₗ[F] BlockSpace F d m := LinearEquiv.ofLinearMap Φ_to Φ_inv
    (LinearMap.ext hright) (LinearMap.ext hleft)
  have hact_A : ∀ (a : A) (v : V) (i : Fin r), Φ (a.1 v) i = e a i * Φ v i := by
    intro a v i
    ext j l
    have hEa : E i ⟨0, hd i⟩ j * a = ∑ k : Fin (d i), (e a i j k) • E i ⟨0, hd i⟩ k := by
      apply e.injective
      simp only [map_mul, map_sum, map_smul, E, AlgEquiv.apply_symm_apply]
      ext i' j' k'
      by_cases hi : i' = i
      · subst hi
        simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply, Finset.sum_apply,
          Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k']
          · by_cases hj' : (0 : Fin (d i')) = j' <;> simp [hj']
          · intro k _ hk; simp [hk]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro k _ hk; simp [hk.symm]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · simp [Pi.single_eq_of_ne hi]
    have hval : (⟨(E i ⟨0, hd i⟩ j).1 (a.1 v), hmemW i j (a.1 v)⟩ : W i) =
        ∑ k : Fin (d i), (e a i j k) • (⟨(E i ⟨0, hd i⟩ k).1 v, hmemW i k v⟩ : W i) := by
      apply Subtype.ext
      change (E i ⟨0, hd i⟩ j * a).1 v = _
      rw [hEa]
      simp [LinearMap.sum_apply]
    change ψ i ⟨(E i ⟨0, hd i⟩ j).1 (a.1 v), hmemW i j (a.1 v)⟩ l = (e a i * Φ v i) j l
    rw [hval, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rfl
  have hA_iff : ∀ T : Module.End F V, T ∈ A ↔
      ∃ X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F, ∀ v i, Φ (T v) i = X i * Φ v i := by
    intro T
    constructor
    · intro hT
      exact ⟨e ⟨T, hT⟩, fun v i => hact_A ⟨T, hT⟩ v i⟩
    · rintro ⟨X, hX⟩
      have hTeq : T = (e.symm X).1 := by
        ext v
        apply Φ.injective
        ext i j l
        have h1 := hX v i
        have h2 := hact_A (e.symm X) v i
        simp only [AlgEquiv.apply_symm_apply] at h2
        rw [h1, h2]
      rw [hTeq]
      exact (e.symm X).2
  have hB_iff : ∀ T : Module.End F V, T ∈ OMA.S_mo_53174.centralizerSubalg A ↔
      ∃ Y : Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F, ∀ v i, Φ (T v) i = Φ v i * Y i := by
    intro T
    let conj : Module.End F V → Module.End F (BlockSpace F d m) :=
      fun S => (Φ.toLinearMap.comp S).comp Φ.symm.toLinearMap
    have hconj_mul : ∀ T₁ T₂, conj (T₁ * T₂) = conj T₁ * conj T₂ := fun T₁ T₂ => by
      apply LinearMap.ext; intro M; simp [conj, Module.End.mul_apply]
    have hconj_inj : Function.Injective conj := fun T₁ T₂ h => by
      ext v
      have hv := LinearMap.congr_fun h (Φ v)
      simp only [conj, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hv
      exact Φ.injective hv
    rw [OMA.S_mo_53174.centralizerSubalg, Subalgebra.mem_centralizer_iff]
    have hiff1 : (∀ a ∈ A, a * T = T * a) ↔
        ∀ X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F,
          conj T * leftAct X = leftAct X * conj T := by
      constructor
      · intro hT X
        have h1 := hT (e.symm X).1 (e.symm X).2
        have h2 := congrArg conj h1
        rw [hconj_mul, hconj_mul] at h2
        have hconjX : conj (e.symm X).1 = leftAct X := by
          apply LinearMap.ext; intro M; funext i
          simpa [conj, leftAct_apply, AlgEquiv.apply_symm_apply] using hact_A (e.symm X) (Φ.symm M) i
        rw [hconjX] at h2
        exact h2.symm
      · intro hT a ha
        have hconjA : conj a = leftAct (e ⟨a, ha⟩) := by
          apply LinearMap.ext; intro M; funext i
          simpa [conj, leftAct_apply] using hact_A ⟨a, ha⟩ (Φ.symm M) i
        apply hconj_inj
        rw [hconj_mul, hconj_mul, hconjA]
        exact (hT (e ⟨a, ha⟩)).symm
    simp only [SetLike.mem_coe]
    rw [hiff1, centralizer_leftAct hd (conj T)]
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨Y, fun v i => ?_⟩
      have hv := congrFun (LinearMap.congr_fun hY (Φ v)) i
      simpa [conj, rightAct_apply] using hv
    · rintro ⟨Y, hY⟩
      refine ⟨Y, ?_⟩
      apply LinearMap.ext; intro M; funext i
      simpa [conj, rightAct_apply] using hY (Φ.symm M) i
  have hmf : OMA.S_mo_53174.IsMultiplicityFreePair A (OMA.S_mo_53174.centralizerSubalg A) :=
    ⟨r, d, m, hd, hm, Φ, hA_iff, hB_iff⟩
  exact ⟨hmf, (multFree_mutual_centralizers hmf).2⟩

end DoubleCentralizer

section PeterWeyl

private lemma leftTrans_apply {F G : Type*} [Field F] [Group G] (g : G) (f : G → F) (x : G) :
    OMA.S_mo_53174.leftTrans (F := F) g f x = f (g⁻¹ * x) := rfl

private lemma rightTrans_apply {F G : Type*} [Field F] [Group G] (g : G) (f : G → F) (x : G) :
    OMA.S_mo_53174.rightTrans (F := F) g f x = f (x * g) := rfl

private lemma leftTrans_one {F G : Type*} [Field F] [Group G] :
    OMA.S_mo_53174.leftTrans (F := F) (1 : G) = 1 := by
  apply LinearMap.ext; intro f; ext x; simp [OMA.S_mo_53174.leftTrans]

private lemma leftTrans_mul {F G : Type*} [Field F] [Group G] (g h : G) :
    OMA.S_mo_53174.leftTrans (F := F) (g * h) =
      OMA.S_mo_53174.leftTrans (F := F) g * OMA.S_mo_53174.leftTrans (F := F) h := by
  apply LinearMap.ext; intro f; ext x
  simp [OMA.S_mo_53174.leftTrans, Module.End.mul_apply, mul_assoc]

private lemma rightTrans_one {F G : Type*} [Field F] [Group G] :
    OMA.S_mo_53174.rightTrans (F := F) (1 : G) = 1 := by
  apply LinearMap.ext; intro f; ext x; simp [OMA.S_mo_53174.rightTrans]

private lemma leftTrans_comm_rightTrans {F G : Type*} [Field F] [Group G] (g h : G) :
    OMA.S_mo_53174.leftTrans (F := F) g * OMA.S_mo_53174.rightTrans (F := F) h =
      OMA.S_mo_53174.rightTrans (F := F) h * OMA.S_mo_53174.leftTrans (F := F) g := by
  apply LinearMap.ext; intro f; ext x
  simp [OMA.S_mo_53174.leftTrans, OMA.S_mo_53174.rightTrans, Module.End.mul_apply, mul_assoc]

private lemma centralizer_leftRegSubalg {F G : Type*} [Field F] [Group G] [Fintype G] :
    OMA.S_mo_53174.centralizerSubalg (OMA.S_mo_53174.leftRegSubalg F G) =
      OMA.S_mo_53174.rightRegSubalg F G := by
  classical
  apply le_antisymm
  · intro T hT
    rw [OMA.S_mo_53174.centralizerSubalg, Subalgebra.mem_centralizer_iff] at hT
    let δ : G → (G → F) := fun g x => if x = g then 1 else 0
    have hTeq : T = ∑ z : G, (T (δ z) 1) • OMA.S_mo_53174.rightTrans (F := F) z := by
      apply LinearMap.ext; intro f; ext x
      have hcomm : OMA.S_mo_53174.leftTrans (F := F) x⁻¹ * T =
          T * OMA.S_mo_53174.leftTrans (F := F) x⁻¹ :=
        hT _ (Algebra.subset_adjoin ⟨x⁻¹, rfl⟩)
      have hfx : T f x = T (OMA.S_mo_53174.leftTrans (F := F) x⁻¹ f) 1 := by
        have h1 := congrFun (LinearMap.congr_fun hcomm f) 1
        simpa [Module.End.mul_apply, OMA.S_mo_53174.leftTrans] using h1
      have hdecomp : OMA.S_mo_53174.leftTrans (F := F) x⁻¹ f = ∑ z : G, f (x * z) • δ z := by
        ext y
        simp only [OMA.S_mo_53174.leftTrans, inv_inv, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, δ]
        rw [Finset.sum_eq_single y]
        · simp
        · intro z _ hz; simp [hz.symm]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      rw [hfx, hdecomp, map_sum]
      simp [LinearMap.sum_apply, rightTrans_apply, mul_comm]
    rw [hTeq]
    refine Subalgebra.sum_mem _ (fun z _ => Subalgebra.smul_mem _ ?_ _)
    exact Algebra.subset_adjoin ⟨z, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, OMA.S_mo_53174.centralizerSubalg, Subalgebra.mem_centralizer_iff]
    intro a ha
    have hsub : OMA.S_mo_53174.leftRegSubalg F G ≤
        Subalgebra.centralizer F ({OMA.S_mo_53174.rightTrans (F := F) h} : Set (Module.End F (G → F))) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩ _ hEq
      rw [Set.mem_singleton_iff] at hEq
      subst hEq
      exact (leftTrans_comm_rightTrans g h).symm
    exact (hsub ha (OMA.S_mo_53174.rightTrans h) rfl).symm

private lemma leftRegSubalg_finrank {F G : Type*} [Field F] [Group G] [Fintype G] :
    Module.finrank F (OMA.S_mo_53174.leftRegSubalg F G) = Fintype.card G := by
  classical
  let φ : (G → F) →ₗ[F] OMA.S_mo_53174.leftRegSubalg F G :=
    { toFun := fun c => ⟨∑ g : G, c g • OMA.S_mo_53174.leftTrans (F := F) g,
        Subalgebra.sum_mem _ (fun g _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (show OMA.S_mo_53174.leftTrans (F := F) g ∈ Set.range (OMA.S_mo_53174.leftTrans (F := F)) from ⟨g, rfl⟩)) _)⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; apply LinearMap.ext; intro f; ext x
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c => by
        apply Subtype.ext; apply LinearMap.ext; intro f; ext x
        simp [Finset.smul_sum, smul_smul] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      have h' : (φ c₁).1 = (φ c₂).1 := congrArg Subtype.val h
      let δ₁ : G → F := fun x => if x = 1 then 1 else 0
      ext g
      have hg := congrFun (LinearMap.congr_fun h' δ₁) g
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, OMA.S_mo_53174.leftTrans, δ₁] at hg
      have hlhs : ∑ x : G, c₁ x * (if x⁻¹ * g = 1 then (1 : F) else 0) = c₁ g := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hx
          have hne : x⁻¹ * g ≠ 1 := fun h1 => hx (by rw [← inv_mul_eq_one.mp h1])
          simp [hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hrhs : ∑ x : G, c₂ x * (if x⁻¹ * g = 1 then (1 : F) else 0) = c₂ g := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hx
          have hne : x⁻¹ * g ≠ 1 := fun h1 => hx (by rw [← inv_mul_eq_one.mp h1])
          simp [hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [hlhs, hrhs] at hg
      exact hg
    · intro ⟨T, hT⟩
      let S : Subalgebra F (Module.End F (G → F)) :=
        { carrier := {T | ∃ c : G → F, T = ∑ g : G, c g • OMA.S_mo_53174.leftTrans (F := F) g}
          mul_mem' := by
            rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
            refine ⟨fun k => ∑ g : G, c₁ g * c₂ (g⁻¹ * k), ?_⟩
            apply LinearMap.ext; intro f; ext x
            simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, leftTrans_apply,
              Finset.sum_mul, Finset.mul_sum]
            conv_lhs => rw [Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
            simp [mul_assoc]
          one_mem' := by
            refine ⟨fun g => if g = 1 then 1 else 0, ?_⟩
            rw [Finset.sum_eq_single 1]
            · simp [leftTrans_one]
            · intro g _ hg; simp [hg]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          add_mem' := by
            rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
            refine ⟨c₁ + c₂, ?_⟩
            simp [Finset.sum_add_distrib, add_smul]
          zero_mem' := ⟨0, by simp⟩
          algebraMap_mem' := fun r => by
            refine ⟨fun g => if g = 1 then r else 0, ?_⟩
            rw [Finset.sum_eq_single 1]
            · simp [leftTrans_one, Algebra.algebraMap_eq_smul_one]
            · intro g _ hg; simp [hg]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim }
      have hle : OMA.S_mo_53174.leftRegSubalg F G ≤ S := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨g, rfl⟩
        refine ⟨fun x => if x = g then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hx; simp [hx]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rcases hle hT with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc.symm⟩
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [← heq, Module.finrank_fintype_fun_eq_card]

private lemma rightRegSubalg_finrank {F G : Type*} [Field F] [Group G] [Fintype G] :
    Module.finrank F (OMA.S_mo_53174.rightRegSubalg F G) = Fintype.card G := by
  classical
  let φ : (G → F) →ₗ[F] OMA.S_mo_53174.rightRegSubalg F G :=
    { toFun := fun c => ⟨∑ g : G, c g • OMA.S_mo_53174.rightTrans (F := F) g,
        Subalgebra.sum_mem _ (fun g _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (show OMA.S_mo_53174.rightTrans (F := F) g ∈ Set.range (OMA.S_mo_53174.rightTrans (F := F)) from ⟨g, rfl⟩)) _)⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; apply LinearMap.ext; intro f; ext x
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c => by
        apply Subtype.ext; apply LinearMap.ext; intro f; ext x
        simp [Finset.smul_sum, smul_smul] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro c₁ c₂ h
      have h' : (φ c₁).1 = (φ c₂).1 := congrArg Subtype.val h
      let δ₁ : G → F := fun x => if x = 1 then 1 else 0
      ext g
      have hg := congrFun (LinearMap.congr_fun h' δ₁) g⁻¹
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, OMA.S_mo_53174.rightTrans, δ₁] at hg
      have hlhs : ∑ x : G, c₁ x * (if g⁻¹ * x = 1 then (1 : F) else 0) = c₁ g := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hx
          have hne : g⁻¹ * x ≠ 1 := fun h1 => hx (inv_mul_eq_one.mp h1).symm
          simp [hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hrhs : ∑ x : G, c₂ x * (if g⁻¹ * x = 1 then (1 : F) else 0) = c₂ g := by
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hx
          have hne : g⁻¹ * x ≠ 1 := fun h1 => hx (inv_mul_eq_one.mp h1).symm
          simp [hne]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rw [hlhs, hrhs] at hg
      exact hg
    · intro ⟨T, hT⟩
      let S : Subalgebra F (Module.End F (G → F)) :=
        { carrier := {T | ∃ c : G → F, T = ∑ g : G, c g • OMA.S_mo_53174.rightTrans (F := F) g}
          mul_mem' := by
            rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
            refine ⟨fun k => ∑ g : G, c₁ g * c₂ (g⁻¹ * k), ?_⟩
            apply LinearMap.ext; intro f; ext x
            simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rightTrans_apply,
              Finset.sum_mul, Finset.mul_sum]
            conv_lhs => rw [Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
            simp [mul_assoc]
          one_mem' := by
            refine ⟨fun g => if g = 1 then 1 else 0, ?_⟩
            rw [Finset.sum_eq_single 1]
            · simp [rightTrans_one]
            · intro g _ hg; simp [hg]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          add_mem' := by
            rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
            refine ⟨c₁ + c₂, ?_⟩
            simp [Finset.sum_add_distrib, add_smul]
          zero_mem' := ⟨0, by simp⟩
          algebraMap_mem' := fun r => by
            refine ⟨fun g => if g = 1 then r else 0, ?_⟩
            rw [Finset.sum_eq_single 1]
            · simp [rightTrans_one, Algebra.algebraMap_eq_smul_one]
            · intro g _ hg; simp [hg]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim }
      have hle : OMA.S_mo_53174.rightRegSubalg F G ≤ S := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨g, rfl⟩
        refine ⟨fun x => if x = g then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single g]
        · simp
        · intro x _ hx; simp [hx]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      rcases hle hT with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc.symm⟩
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [← heq, Module.finrank_fintype_fun_eq_card]

private lemma isSemisimpleModule_transfer {F G : Type}
    [Field F] [Group G] [Fintype G] [NeZero (Nat.card G : F)]
    [Module (MonoidAlgebra F G) (G → F)]
    (ρ : MonoidAlgebra F G →ₐ[F] Module.End F (G → F))
    (hsmul : ∀ (r : MonoidAlgebra F G) (v : G → F), r • v = (ρ r) v)
    (hrange : ∀ a : OMA.S_mo_53174.leftRegSubalg F G, ∃ r : MonoidAlgebra F G, ρ r = a.1)
    (hmem : ∀ r : MonoidAlgebra F G, ρ r ∈ OMA.S_mo_53174.leftRegSubalg F G) :
    IsSemisimpleModule (OMA.S_mo_53174.leftRegSubalg F G) (G → F) := by
  have hss_ma : IsSemisimpleModule (MonoidAlgebra F G) (G → F) := inferInstance
  rw [isSemisimpleModule_iff] at hss_ma ⊢
  constructor
  intro N
  let N' : Submodule (MonoidAlgebra F G) (G → F) :=
    { carrier := N
      add_mem' := N.add_mem'
      zero_mem' := N.zero_mem'
      smul_mem' := fun r v hv => by
        rw [hsmul]
        exact N.smul_mem ⟨ρ r, hmem r⟩ hv }
  obtain ⟨M', hcompl⟩ := hss_ma.exists_isCompl N'
  let M : Submodule (OMA.S_mo_53174.leftRegSubalg F G) (G → F) :=
    { carrier := M'
      add_mem' := M'.add_mem'
      zero_mem' := M'.zero_mem'
      smul_mem' := fun a v hv => by
        rcases hrange a with ⟨r, hr⟩
        have := M'.smul_mem r hv
        rw [hsmul, hr] at this
        exact this }
  refine ⟨M, ?_⟩
  rw [isCompl_iff] at hcompl ⊢
  constructor
  · rw [disjoint_iff] at hcompl ⊢
    ext v
    have h1 := SetLike.ext_iff.mp hcompl.1 v
    simpa [N', M] using h1
  · rw [codisjoint_iff] at hcompl ⊢
    ext v
    have h2 := SetLike.ext_iff.mp hcompl.2 v
    simpa [N', M, Submodule.mem_sup] using h2

private lemma leftRegSubalg_isSemisimpleModule {F G : Type}
    [Field F] [Group G] [Fintype G] [Invertible (Fintype.card G : F)] :
    IsSemisimpleModule (OMA.S_mo_53174.leftRegSubalg F G) (G → F) := by
  classical
  let ρ : MonoidAlgebra F G →ₐ[F] Module.End F (G → F) :=
    MonoidAlgebra.lift F (Module.End F (G → F)) G
      { toFun := OMA.S_mo_53174.leftTrans (F := F)
        map_one' := leftTrans_one
        map_mul' := leftTrans_mul }
  have hrange : ∀ a : OMA.S_mo_53174.leftRegSubalg F G, ∃ r : MonoidAlgebra F G, ρ r = a.1 := by
    intro ⟨T, hT⟩
    have hle : OMA.S_mo_53174.leftRegSubalg F G ≤ ρ.range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨MonoidAlgebra.of F G g, by simp [ρ]⟩
    exact hle hT
  have hmem : ∀ r : MonoidAlgebra F G, ρ r ∈ OMA.S_mo_53174.leftRegSubalg F G := by
    intro r
    refine MonoidAlgebra.induction_linear r ?_ ?_ ?_
    · rw [map_zero]; exact Subalgebra.zero_mem _
    · intro f g hf hg; rw [map_add]; exact Subalgebra.add_mem _ hf hg
    · intro g c
      have h1 : ρ (MonoidAlgebra.single g c) = c • OMA.S_mo_53174.leftTrans (F := F) g := by
        rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.of F G g by
          simp [MonoidAlgebra.of_apply]]
        simp [ρ]
      rw [h1]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (show OMA.S_mo_53174.leftTrans (F := F) g ∈ Set.range (OMA.S_mo_53174.leftTrans (F := F)) from ⟨g, rfl⟩)) _
  have hnz : NeZero (Nat.card G : F) := by
    rw [Nat.card_eq_fintype_card]
    exact ⟨Invertible.ne_zero _⟩
  exact @isSemisimpleModule_transfer F G _ _ _ hnz (Module.compHom (G → F) ρ.toRingHom)
    ρ (fun _ _ => rfl) hrange hmem

private lemma peter_weyl_main {F G : Type}
    [Field F] [IsAlgClosed F] [Group G] [Fintype G] [Invertible (Fintype.card G : F)] :
    OMA.S_mo_53174.centralizerSubalg (OMA.S_mo_53174.leftRegSubalg F G) =
      OMA.S_mo_53174.rightRegSubalg F G ∧
    OMA.S_mo_53174.centralizerSubalg (OMA.S_mo_53174.rightRegSubalg F G) =
      OMA.S_mo_53174.leftRegSubalg F G ∧
    ∃ (r : ℕ) (d : Fin r → ℕ),
      (∀ i, 0 < d i) ∧
      (∑ i : Fin r, d i ^ 2 = Fintype.card G) ∧
      ∃ Φ : (G → F) ≃ₗ[F] (Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F),
        (∀ T : Module.End F (G → F), T ∈ OMA.S_mo_53174.leftRegSubalg F G ↔
          ∃ X : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F,
            ∀ f i, Φ (T f) i = X i * Φ f i) ∧
        (∀ T : Module.End F (G → F), T ∈ OMA.S_mo_53174.rightRegSubalg F G ↔
          ∃ Y : Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F,
            ∀ f i, Φ (T f) i = Φ f i * Y i) := by
  classical
  have hcentL : OMA.S_mo_53174.centralizerSubalg (OMA.S_mo_53174.leftRegSubalg F G) =
      OMA.S_mo_53174.rightRegSubalg F G := centralizer_leftRegSubalg
  have hss : IsSemisimpleModule (OMA.S_mo_53174.leftRegSubalg F G) (G → F) :=
    leftRegSubalg_isSemisimpleModule
  obtain ⟨hmf, hdd⟩ := double_centralizer_main (OMA.S_mo_53174.leftRegSubalg F G) hss
  have hcentR : OMA.S_mo_53174.centralizerSubalg (OMA.S_mo_53174.rightRegSubalg F G) =
      OMA.S_mo_53174.leftRegSubalg F G := by
    rw [← hcentL]; exact hdd
  rw [hcentL] at hmf
  rcases hmf with ⟨r, d, m, hd, hm, Φ, hA, hB⟩
  -- Dimension counts: ∑ d_i m_i = |G|, ∑ d_i^2 = |G|, ∑ m_i^2 = |G|
  have hdimV : ∑ i : Fin r, d i * m i = Fintype.card G := by
    have h1 := Φ.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [h1, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  have hdimL : ∑ i : Fin r, d i ^ 2 = Fintype.card G := by
    let eL : (Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F) →ₗ[F]
        OMA.S_mo_53174.leftRegSubalg F G :=
      { toFun := fun X =>
          ⟨(Φ.symm.toLinearMap.comp (leftAct X)).comp Φ.toLinearMap,
            (hA _).mpr ⟨X, fun f i => by simp [leftAct]⟩⟩
        map_add' := fun X₁ X₂ => by
          apply Subtype.ext; apply LinearMap.ext; intro f
          apply Φ.injective; ext i j l
          simp [leftAct_apply, Matrix.add_mul]
        map_smul' := fun c X => by
          apply Subtype.ext; apply LinearMap.ext; intro f
          apply Φ.injective; ext i j l
          simp [leftAct_apply, Matrix.smul_mul] }
    have hbijL : Function.Bijective eL := by
      constructor
      · intro X₁ X₂ h
        have h' := congrArg Subtype.val h
        ext i j₁ j₂
        have hv := congrFun (congrFun (congrFun (congrArg Φ (LinearMap.congr_fun h'
          (Φ.symm (Pi.single i (Matrix.single j₂ ⟨0, hm i⟩ (1 : F)))))) i) j₁) ⟨0, hm i⟩
        simp only [eL, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, leftAct_apply, Pi.single_eq_same,
          Matrix.mul_apply] at hv
        have hs : ∀ X : Matrix (Fin (d i)) (Fin (d i)) F,
            ∑ k : Fin (d i), X j₁ k * Matrix.single j₂ (⟨0, hm i⟩ : Fin (m i)) (1 : F) k (⟨0, hm i⟩ : Fin (m i)) = X j₁ j₂ := by
          intro X
          rw [Finset.sum_eq_single j₂]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hs, hs] at hv
        exact hv
      · intro ⟨T, hT⟩
        rcases (hA T).mp hT with ⟨X, hX⟩
        refine ⟨X, Subtype.ext ?_⟩
        apply LinearMap.ext; intro f
        apply Φ.injective
        ext i j l
        simp [eL, leftAct_apply, hX f i]
    have hfr := (LinearEquiv.ofBijective eL hbijL).finrank_eq
    rw [leftRegSubalg_finrank, Module.finrank_pi_fintype] at hfr
    rw [← hfr]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hdimR : ∑ i : Fin r, m i ^ 2 = Fintype.card G := by
    let eR : (Π i : Fin r, Matrix (Fin (m i)) (Fin (m i)) F) →ₗ[F]
        OMA.S_mo_53174.rightRegSubalg F G :=
      { toFun := fun Y =>
          ⟨(Φ.symm.toLinearMap.comp (rightAct Y)).comp Φ.toLinearMap,
            (hB _).mpr ⟨Y, fun f i => by simp [rightAct]⟩⟩
        map_add' := fun Y₁ Y₂ => by
          apply Subtype.ext; apply LinearMap.ext; intro f
          apply Φ.injective; ext i j l
          simp [rightAct_apply, Matrix.mul_add]
        map_smul' := fun c Y => by
          apply Subtype.ext; apply LinearMap.ext; intro f
          apply Φ.injective; ext i j l
          simp [rightAct_apply, Matrix.mul_smul] }
    have hbijR : Function.Bijective eR := by
      constructor
      · intro Y₁ Y₂ h
        have h' := congrArg Subtype.val h
        ext i l₁ l₂
        have hv := congrFun (congrFun (congrFun (congrArg Φ (LinearMap.congr_fun h'
          (Φ.symm (Pi.single i (Matrix.single ⟨0, hd i⟩ l₁ (1 : F)))))) i) ⟨0, hd i⟩) l₂
        simp only [eR, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, rightAct_apply, Pi.single_eq_same,
          Matrix.mul_apply] at hv
        have hs : ∀ Y : Matrix (Fin (m i)) (Fin (m i)) F,
            ∑ k : Fin (m i), Matrix.single (⟨0, hd i⟩ : Fin (d i)) l₁ (1 : F) (⟨0, hd i⟩ : Fin (d i)) k * Y k l₂ = Y l₁ l₂ := by
          intro Y
          rw [Finset.sum_eq_single l₁]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        rw [hs, hs] at hv
        exact hv
      · intro ⟨T, hT⟩
        rcases (hB T).mp hT with ⟨Y, hY⟩
        refine ⟨Y, Subtype.ext ?_⟩
        apply LinearMap.ext; intro f
        apply Φ.injective
        ext i j l
        simp [eR, rightAct_apply, hY f i]
    have hfr := (LinearEquiv.ofBijective eR hbijR).finrank_eq
    rw [rightRegSubalg_finrank, Module.finrank_pi_fintype] at hfr
    rw [← hfr]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  -- Deduce d i = m i for all i from ∑ (d_i - m_i)^2 = 0
  have hdm : ∀ i : Fin r, d i = m i := by
    have hsum0 : ∑ i : Fin r, ((d i : ℤ) - (m i : ℤ)) ^ 2 = 0 := by
      have h1 : ∑ i : Fin r, ((d i : ℤ) - (m i : ℤ)) ^ 2 =
          (∑ i : Fin r, (d i : ℤ) ^ 2) - 2 * (∑ i : Fin r, (d i : ℤ) * (m i : ℤ)) +
            (∑ i : Fin r, (m i : ℤ) ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
          mul_assoc]
      rw [h1]
      have hdZ : (∑ i : Fin r, (d i : ℤ) ^ 2) = (Fintype.card G : ℤ) := by exact_mod_cast hdimL
      have hmZ : (∑ i : Fin r, (m i : ℤ) ^ 2) = (Fintype.card G : ℤ) := by exact_mod_cast hdimR
      have hdmZ : (∑ i : Fin r, (d i : ℤ) * (m i : ℤ)) = (Fintype.card G : ℤ) := by
        exact_mod_cast hdimV
      rw [hdZ, hmZ, hdmZ]
      ring
    intro i
    have hsq0 : ((d i : ℤ) - (m i : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    have hsub0 : (d i : ℤ) - (m i : ℤ) = 0 := sq_eq_zero_iff.mp hsq0
    omega
  -- Transport Φ along finCongr (hdm i).symm
  let reidx : BlockSpace F d m ≃ₗ[F] (Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F) :=
    LinearEquiv.piCongrRight (fun i =>
      Matrix.reindexLinearEquiv F F (Equiv.refl (Fin (d i))) (finCongr (hdm i).symm))
  let Φ' : (G → F) ≃ₗ[F] (Π i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F) := Φ.trans reidx
  refine ⟨hcentL, hcentR, r, d, hd, hdimL, Φ', ?_, ?_⟩
  · intro T
    rw [hA]
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨X, fun f i => ?_⟩
      change Matrix.reindex (Equiv.refl _) (finCongr (hdm i).symm) (Φ (T f) i) =
        X i * Matrix.reindex (Equiv.refl _) (finCongr (hdm i).symm) (Φ f i)
      rw [hX f i]
      ext j l
      simp [Matrix.mul_apply]
    · rintro ⟨X, hX⟩
      refine ⟨X, fun f i => ?_⟩
      ext j l
      have h1 := congrFun (congrFun (hX f i) j) (finCongr (hdm i).symm l)
      simpa [Φ', reidx, Matrix.mul_apply] using h1
  · intro T
    rw [hB]
    constructor
    · rintro ⟨Y, hY⟩
      refine ⟨fun i => Matrix.reindex (finCongr (hdm i).symm) (finCongr (hdm i).symm) (Y i),
        fun f i => ?_⟩
      change Matrix.reindex (Equiv.refl _) (finCongr (hdm i).symm) (Φ (T f) i) =
        Matrix.reindex (Equiv.refl _) (finCongr (hdm i).symm) (Φ f i) *
          Matrix.reindex (finCongr (hdm i).symm) (finCongr (hdm i).symm) (Y i)
      rw [hY f i]
      ext j l
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        Matrix.mul_apply]
      refine Fintype.sum_equiv (finCongr (hdm i).symm) _ _ (fun k => ?_)
      simp
    · rintro ⟨Y, hY⟩
      refine ⟨fun i => Matrix.reindex (finCongr (hdm i)) (finCongr (hdm i)) (Y i),
        fun f i => ?_⟩
      ext j l
      have h1 := congrFun (congrFun (hY f i) j) (finCongr (hdm i).symm l)
      simp only [Φ', reidx, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
        Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Matrix.mul_apply] at h1 ⊢
      rw [h1]
      refine (Fintype.sum_equiv (finCongr (hdm i).symm) _ _ (fun k => ?_)).symm
      simp

end PeterWeyl

end OMA.P_mo_53174

open OMA.P_mo_53174 OMA.S_mo_53174 in
theorem OMA.solution : type_of% @OMA.S_mo_53174.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F V _ _ _ _ _ A hss
    exact double_centralizer_main A hss
  · intro F V _ _ _ A B h
    exact multFree_mutual_centralizers h
  · intro F V _ _ _ A B h
    exact multFree_joint_centralizer h
  · intro F G _ _ _ _ _
    exact peter_weyl_main
