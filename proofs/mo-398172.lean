import OMAStatements.S_mo_398172

namespace OMA.S_mo_398172.Proof

open OMA.S_mo_398172
open scoped nonZeroDivisors

/-! ## Section 1: Basic FractionalIdeal and Matrix (Fin 2) helpers -/

private lemma spanSingleton_le_one {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (r : R) :
    FractionalIdeal.spanSingleton R⁰ (algebraMap R K r) ≤ (1 : FractionalIdeal R⁰ K) := by
  intro x hx
  rw [FractionalIdeal.mem_spanSingleton] at hx
  rcases hx with ⟨a, rfl⟩
  rw [FractionalIdeal.mem_one_iff]
  exact ⟨a * r, by simp [Algebra.smul_def]⟩

private lemma mul_mem_one_right {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ I) (hy : y ∈ (1 : FractionalIdeal R⁰ K)) :
    x * y ∈ I := by
  have h := FractionalIdeal.mul_mem_mul hx hy
  rwa [mul_one] at h

private lemma mul_mem_one_left {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal R⁰ K} {x y : K} (hx : x ∈ (1 : FractionalIdeal R⁰ K)) (hy : y ∈ I) :
    x * y ∈ I := by
  have h := FractionalIdeal.mul_mem_mul hx hy
  rwa [one_mul] at h

private lemma inv_mul_mem_one {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x y : K} (hx : x ∈ I⁻¹) (hy : y ∈ I) :
    x * y ∈ (1 : FractionalIdeal R⁰ K) := by
  have h := FractionalIdeal.mul_mem_mul hx hy
  rwa [inv_mul_cancel₀ hI] at h

private lemma mul_inv_mem_one {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x y : K} (hx : x ∈ I) (hy : y ∈ I⁻¹) :
    x * y ∈ (1 : FractionalIdeal R⁰ K) := by
  rw [mul_comm]; exact inv_mul_mem_one hI hy hx

private lemma mem_spanSingleton_mul_iff {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {a : K} (ha : a ≠ 0) {I : FractionalIdeal R⁰ K} {x : K} :
    x ∈ FractionalIdeal.spanSingleton R⁰ a * I ↔ a⁻¹ * x ∈ I := by
  constructor
  · intro hx
    have h1 : a⁻¹ ∈ FractionalIdeal.spanSingleton R⁰ a⁻¹ :=
      FractionalIdeal.mem_spanSingleton_self R⁰ a⁻¹
    have h2 := FractionalIdeal.mul_mem_mul h1 hx
    rw [← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha,
      FractionalIdeal.spanSingleton_one, one_mul] at h2
    exact h2
  · intro hx
    have h1 : a ∈ FractionalIdeal.spanSingleton R⁰ a :=
      FractionalIdeal.mem_spanSingleton_self R⁰ a
    have h2 := FractionalIdeal.mul_mem_mul h1 hx
    rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at h2

private lemma spanSingleton_inv_mul_self {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {a : K} (ha : a ≠ 0) :
    FractionalIdeal.spanSingleton R⁰ a⁻¹ * FractionalIdeal.spanSingleton R⁰ a = 1 := by
  rw [FractionalIdeal.spanSingleton_mul_spanSingleton, inv_mul_cancel₀ ha,
    FractionalIdeal.spanSingleton_one]

private def diagGL2 {K : Type*} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) : GL (Fin 2) K where
  val := !![u, 0; 0, v]
  inv := !![u⁻¹, 0; 0, v⁻¹]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu, hv]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

private lemma diagGL2_val {K : Type*} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    (diagGL2 u v hu hv : Matrix (Fin 2) (Fin 2) K) = !![u, 0; 0, v] := rfl

private lemma diagGL2_inv_val {K : Type*} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    (((diagGL2 u v hu hv)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![u⁻¹, 0; 0, v⁻¹] := rfl

private lemma diagGL2_conj {K : Type*} [Field K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) K) :
    (diagGL2 u v hu hv : Matrix (Fin 2) (Fin 2) K) * M *
        (((diagGL2 u v hu hv)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      !![M 0 0, u * v⁻¹ * M 0 1; v * u⁻¹ * M 1 0, M 1 1] := by
  rw [diagGL2_val, diagGL2_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · field_simp [hu]; ring
  · ring
  · ring
  · field_simp [hv]; ring

private def gl2OfDetOne {K : Type*} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    GL (Fin 2) K where
  val := !![a, b; c, d]
  inv := !![d, -b; -c, a]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
    · linear_combination h
    · ring
    · ring
    · linear_combination h
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
    · linear_combination h
    · ring
    · ring
    · linear_combination h

private lemma gl2OfDetOne_inv_val {K : Type*} [Field K] (a b c d : K) (h : a * d - b * c = 1) :
    (((gl2OfDetOne a b c d h)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![d, -b; -c, a] := rfl

private lemma isConjugateOrder_trans {K : Type*} [Field K]
    {O₁ O₂ O₃ : Set (Matrix (Fin 2) (Fin 2) K)}
    (h12 : IsConjugateOrder O₁ O₂) (h23 : IsConjugateOrder O₂ O₃) :
    IsConjugateOrder O₁ O₃ := by
  rcases h12 with ⟨g₁, hg₁⟩
  rcases h23 with ⟨g₂, hg₂⟩
  refine ⟨g₂ * g₁, fun M => ?_⟩
  rw [hg₁ M, hg₂]
  simp only [Units.val_mul, mul_inv_rev, Matrix.mul_assoc]

/-! ## Section 2: Part 1 — Subring and Lattice Intersection Characterization -/

private theorem part1_order_and_lattice {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (N : R) (I : FractionalIdeal R⁰ K) (_hN : N ≠ 0) (hI : I ≠ 0) :
    (∃ S : Subring (Matrix (Fin 2) (Fin 2) K),
      (S : Set (Matrix (Fin 2) (Fin 2) K)) = eichlerOrderSet N I) ∧
    eichlerOrderSet N I =
      latticeEndSet (idealLattice R K I) ∩
      latticeEndSet (idealLattice R K
        (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I)) := by
  have hN_le : FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) ≤ 1 := spanSingleton_le_one N
  have hNI_le : FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I ≤ I := by
    calc FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I
        ≤ 1 * I := mul_le_mul_of_nonneg_right hN_le (bot_le : (0 : FractionalIdeal R⁰ K) ≤ I)
      _ = I := one_mul I
  have hInv_NI : I⁻¹ * (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I) ≤ 1 := by
    rw [mul_left_comm, inv_mul_cancel₀ hI, mul_one]
    exact hN_le
  have hNI_Inv : (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I) * I⁻¹ ≤ 1 := by
    rw [mul_assoc, mul_inv_cancel₀ hI, mul_one]
    exact hN_le
  constructor
  · refine ⟨{
      carrier := eichlerOrderSet N I
      one_mem' := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [FractionalIdeal.mem_one_iff]
        · simp; exact Submodule.zero_mem _
        · simp; exact Submodule.zero_mem _
        · simp [FractionalIdeal.mem_one_iff]
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
      add_mem' := fun {A B} hA hB =>
        ⟨Submodule.add_mem _ hA.1 hB.1, Submodule.add_mem _ hA.2.1 hB.2.1,
         Submodule.add_mem _ hA.2.2.1 hB.2.2.1, Submodule.add_mem _ hA.2.2.2 hB.2.2.2⟩
      neg_mem' := fun {A} hA =>
        ⟨Submodule.neg_mem _ hA.1, Submodule.neg_mem _ hA.2.1,
         Submodule.neg_mem _ hA.2.2.1, Submodule.neg_mem _ hA.2.2.2⟩
      mul_mem' := fun {A B} hA hB => by
        simp only [eichlerOrderSet, Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact Submodule.add_mem _ (mul_mem_one_left hA.1 hB.1)
            (hInv_NI (FractionalIdeal.mul_mem_mul hA.2.1 hB.2.2.1))
        · exact Submodule.add_mem _ (mul_mem_one_left hA.1 hB.2.1)
            (mul_mem_one_right hA.2.1 hB.2.2.2)
        · exact Submodule.add_mem _ (mul_mem_one_right hA.2.2.1 hB.1)
            (mul_mem_one_left hA.2.2.2 hB.2.2.1)
        · exact Submodule.add_mem _ (hNI_Inv (FractionalIdeal.mul_mem_mul hA.2.2.1 hB.2.1))
            (mul_mem_one_left hA.2.2.2 hB.2.2.2)
    }, rfl⟩
  · ext M
    constructor
    · intro hM
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · simp only [idealLattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv ⊢
        refine ⟨Submodule.add_mem _ (mul_mem_one_left hM.1 hv.1) (inv_mul_mem_one hI hM.2.1 hv.2),
                Submodule.add_mem _ (hNI_le (mul_mem_one_right hM.2.2.1 hv.1))
                  (mul_mem_one_left hM.2.2.2 hv.2)⟩
      · simp only [idealLattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hv ⊢
        refine ⟨Submodule.add_mem _ (mul_mem_one_left hM.1 hv.1)
                  (hInv_NI (FractionalIdeal.mul_mem_mul hM.2.1 hv.2)),
                Submodule.add_mem _ (mul_mem_one_right hM.2.2.1 hv.1)
                  (mul_mem_one_left hM.2.2.2 hv.2)⟩
    · rintro ⟨hL1, hL2⟩
      have h10_L2 : (![(1 : K), 0] : Fin 2 → K) ∈
          idealLattice R K (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I) := by
        exact ⟨by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩, Submodule.zero_mem _⟩
      have hv10 := hL2 ![1, 0] h10_L2
      simp only [idealLattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        add_zero] at hv10
      have h01 : M 0 1 ∈ I⁻¹ := by
        rw [FractionalIdeal.mem_inv_iff hI]
        intro y hy
        have h0y : (![(0 : K), y] : Fin 2 → K) ∈ idealLattice R K I :=
          ⟨Submodule.zero_mem _, hy⟩
        have hres := (hL1 ![0, y] h0y).1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hres
      have h11 : M 1 1 ∈ (1 : FractionalIdeal R⁰ K) := by
        have hle : FractionalIdeal.spanSingleton R⁰ (M 1 1) * I ≤ I := by
          rw [FractionalIdeal.mul_le]
          intro x hx y hy
          rw [FractionalIdeal.mem_spanSingleton] at hx
          rcases hx with ⟨r, rfl⟩
          have h0y : (![(0 : K), y] : Fin 2 → K) ∈ idealLattice R K I :=
            ⟨Submodule.zero_mem _, hy⟩
          have hres : M 1 1 * y ∈ I := by
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (hL1 ![0, y] h0y).2
          rw [Algebra.smul_def, mul_assoc]
          exact mul_mem_one_left (by rw [FractionalIdeal.mem_one_iff]; exact ⟨r, rfl⟩) hres
        have hle1 : FractionalIdeal.spanSingleton R⁰ (M 1 1) ≤ (1 : FractionalIdeal R⁰ K) := by
          calc FractionalIdeal.spanSingleton R⁰ (M 1 1)
              = FractionalIdeal.spanSingleton R⁰ (M 1 1) * (I * I⁻¹) := by rw [mul_inv_cancel₀ hI, mul_one]
            _ = (FractionalIdeal.spanSingleton R⁰ (M 1 1) * I) * I⁻¹ := by rw [mul_assoc]
            _ ≤ I * I⁻¹ := mul_le_mul_of_nonneg_right hle (bot_le : (0 : FractionalIdeal R⁰ K) ≤ I⁻¹)
            _ = 1 := mul_inv_cancel₀ hI
        exact hle1 (FractionalIdeal.mem_spanSingleton_self R⁰ (M 1 1))
      exact ⟨hv10.1, h01, hv10.2, h11⟩

/-! ## Section 3: Part 2a — Global Conjugacy over PIDs -/

private theorem pid_fractionalIdeal_principal {R K : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ I = FractionalIdeal.spanSingleton R⁰ c := by
  obtain ⟨a, J, ha, hIJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (K := K) I
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot, mul_zero] at hIJ
    exact hI hIJ
  have hgen := Submodule.IsPrincipal.span_singleton_generator J
  set b : R := Submodule.IsPrincipal.generator J
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, Submodule.span_zero_singleton] at hgen
    exact hJ_ne hgen.symm
  have haK : algebraMap R K a ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hb
  refine ⟨(algebraMap R K a)⁻¹ * algebraMap R K b, mul_ne_zero (inv_ne_zero haK) hbK, ?_⟩
  rw [hIJ, ← hgen, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton]

private theorem part2a_pid_conjugate {R K : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (N : R) (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    IsConjugateOrder (eichlerOrderSet N (1 : FractionalIdeal R⁰ K)) (eichlerOrderSet N I) := by
  obtain ⟨c, hc, rfl⟩ := pid_fractionalIdeal_principal I hI
  refine ⟨diagGL2 1 c one_ne_zero hc, fun M => ?_⟩
  rw [diagGL2_conj 1 c one_ne_zero hc M]
  simp only [eichlerOrderSet, Set.mem_ofPred_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, inv_one, mul_one]
  rw [FractionalIdeal.spanSingleton_inv]
  constructor
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨h00, ?_, ?_, h11⟩
    · have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ c⁻¹) h01
      rwa [mul_one] at h
    · have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ c) h10
      rwa [mul_comm (FractionalIdeal.spanSingleton R⁰ c)] at h
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨h00, ?_, ?_, h11⟩
    · have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ c) h01
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul,
        FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hc,
        FractionalIdeal.spanSingleton_one] at h
      exact h
    · rw [mul_comm (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N))] at h10
      have h := (mem_spanSingleton_mul_iff hc).mp h10
      simpa [hc] using h

/-! ## Section 4: Part 2b — Cyclic Rank-2 Lattices over ℤ/ℚ -/

private lemma int_mem_one_rat (x : ℚ) :
    x ∈ (1 : FractionalIdeal (ℤ⁰) ℚ) ↔ ∃ n : ℤ, (n : ℚ) = x := by
  rw [FractionalIdeal.mem_one_iff]
  rfl

private lemma int_mem_span_N_rat (N : ℕ) (x : ℚ) :
    x ∈ FractionalIdeal.spanSingleton (ℤ⁰) (algebraMap ℤ ℚ (N : ℤ)) *
        (1 : FractionalIdeal (ℤ⁰) ℚ) ↔
      ∃ n : ℤ, ((N : ℤ) * n : ℚ) = x := by
  rw [mul_one, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp [Algebra.smul_def, mul_comm]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp [Algebra.smul_def, mul_comm]⟩

private lemma exists_sl2_basis_for_surj_zmod {N : ℕ} (hN : 0 < N)
    (ψ : (Fin 2 → ℤ) →+ ZMod N) (hsurj : Function.Surjective ψ) :
    ∃ (u₀ u₁ : Fin 2 → ℤ),
      u₀ 0 * u₁ 1 - u₁ 0 * u₀ 1 = 1 ∧
      (∀ (a b : ℤ), ψ (a • u₀ + b • u₁) = 0 ↔ (N : ℤ) ∣ b) := by
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨![1, 0], ![0, 1], by norm_num, fun a b => ?_⟩
    simp [Subsingleton.elim (ψ _) 0]
  · have hNgt : 1 < N := by omega
    have : NeZero N := ⟨by omega⟩
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN1
    obtain ⟨w, hw⟩ := hsurj 1
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hw
      exact zero_ne_one hw
    set d : ℕ := Int.gcd (w 0) (w 1)
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hpos
      · exfalso
        have h00 : w 0 = 0 ∧ w 1 = 0 := by
          have := Int.gcd_eq_zero_iff.mp hd0
          exact this
        apply hw_ne
        ext i; fin_cases i <;> simp [h00.1, h00.2]
      · exact hpos
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
    have hd0 : (d : ℤ) ∣ w 0 := Int.gcd_dvd_left (w 0) (w 1)
    have hd1 : (d : ℤ) ∣ w 1 := Int.gcd_dvd_right (w 0) (w 1)
    obtain ⟨p, hp⟩ := hd0
    obtain ⟨q, hq⟩ := hd1
    have hcop : Int.gcd p q = 1 := by
      have hmul : Int.gcd ((d : ℤ) * p) ((d : ℤ) * q) = d * Int.gcd p q := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      have hLHS : Int.gcd ((d : ℤ) * p) ((d : ℤ) * q) = d := by rw [← hp, ← hq]
      rw [hLHS] at hmul
      have : d * 1 = d * Int.gcd p q := by simpa using hmul
      exact (Nat.mul_left_cancel hd_pos this).symm
    have hbez : (1 : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := by
      have := Int.gcd_eq_gcd_ab p q
      rwa [hcop, Nat.cast_one] at this
    set r : ℤ := -Int.gcdB p q
    set s : ℤ := Int.gcdA p q
    have hdet1 : p * s - q * r = 1 := by
      dsimp only [r, s]; linarith
    set v₁ : Fin 2 → ℤ := ![p, q]
    set v₀ : Fin 2 → ℤ := ![-r, -s]
    have hw_eq : w = (d : ℤ) • v₁ := by
      ext i; fin_cases i <;> simp [v₁, hp, hq]
    have hdv1 : (d : ZMod N) * ψ v₁ = 1 := by
      have h1 : ψ ((d : ℤ) • v₁) = 1 := by rwa [← hw_eq]
      rwa [map_zsmul, zsmul_eq_mul, Int.cast_natCast] at h1
    set c : ℤ := (d : ℤ) * ((ψ v₀).val : ℤ)
    set u₀ : Fin 2 → ℤ := v₀ - c • v₁
    set u₁ : Fin 2 → ℤ := v₁
    have hdet : u₀ 0 * u₁ 1 - u₁ 0 * u₀ 1 = 1 := by
      simp only [u₀, u₁, v₀, v₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hdet1
    have hu0 : ψ u₀ = 0 := by
      dsimp only [u₀]
      rw [map_sub, map_zsmul, zsmul_eq_mul]
      simp only [c, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [mul_assoc, mul_comm (ψ v₀), ← mul_assoc, hdv1, one_mul, sub_self]
    refine ⟨u₀, u₁, hdet, fun a b => ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hu0, smul_zero, zero_add, zsmul_eq_mul]
    constructor
    · intro h
      have hmul : (d : ZMod N) * ((b : ZMod N) * ψ u₁) = 0 := by rw [h, mul_zero]
      rw [mul_left_comm, hdv1, mul_one] at hmul
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd b N).mp hmul
    · intro hdvd
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd b N).mpr hdvd, zero_mul]

private theorem part2b_rat_cyclic_lattice (N : ℕ) (hN : 0 < N)
    (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ))
    (L₂ : Submodule ℤ (Fin 2 → ℚ))
    (_hsub : L₂ ≤ Submodule.span ℤ (Set.range b))
    (φ : Submodule.span ℤ (Set.range b) →+ ZMod N)
    (hsurj : Function.Surjective φ)
    (hker : ∀ x : Submodule.span ℤ (Set.range b), φ x = 0 ↔ (x : Fin 2 → ℚ) ∈ L₂) :
    IsConjugateOrder
      (eichlerOrderSet (N : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ))
      (latticeEndSet (Submodule.span ℤ (Set.range b)) ∩ latticeEndSet L₂) := by
  -- Basis-to-standard matrix B : GL₂(ℚ) with columns b 0, b 1
  set Bmat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of (fun i j => b j i)
  have hB_det : IsUnit Bmat.det := by
    have hlin : LinearIndependent ℚ (fun j : Fin 2 => b j) := b.linearIndependent
    have hrow : LinearIndependent ℚ (fun j : Fin 2 => Bmat.transpose j) := hlin
    have hunit_t : IsUnit Bmat.transpose :=
      (Matrix.linearIndependent_rows_iff_isUnit (A := Bmat.transpose)).mp hrow
    have hdet_t : IsUnit Bmat.transpose.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit_t
    rwa [Matrix.det_transpose] at hdet_t
  set B : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero Bmat hB_det.ne_zero
  -- Map ℤ² →+ span ℤ (range b) sending z ↦ z 0 • b 0 + z 1 • b 1
  let ι : (Fin 2 → ℤ) →+ Submodule.span ℤ (Set.range b) :=
    { toFun := fun z =>
        ⟨z 0 • b 0 + z 1 • b 1,
         Submodule.add_mem _
           (Submodule.smul_mem _ (z 0) (Submodule.subset_span ⟨0, rfl⟩))
           (Submodule.smul_mem _ (z 1) (Submodule.subset_span ⟨1, rfl⟩))⟩
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp [add_smul]; ring }
  have hι_surj : Function.Surjective ι := by
    rintro ⟨v, hv⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext i
    simp [ι, Fin.sum_univ_two]
  have hι_val : ∀ z : Fin 2 → ℤ, (ι z : Fin 2 → ℚ) = Bmat.mulVec (fun j => (z j : ℚ)) := by
    intro z
    ext i
    simp [ι, Bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, zsmul_eq_mul, mul_comm]
  -- Pull φ back to ψ : (Fin 2 → ℤ) →+ ZMod N
  let ψ : (Fin 2 → ℤ) →+ ZMod N := φ.comp ι
  have hψ_surj : Function.Surjective ψ := hsurj.comp hι_surj
  obtain ⟨u₀, u₁, hdet, hψ_ker⟩ := exists_sl2_basis_for_surj_zmod hN ψ hψ_surj
  set U : GL (Fin 2) ℚ :=
    gl2OfDetOne (u₀ 0 : ℚ) (u₁ 0 : ℚ) (u₀ 1 : ℚ) (u₁ 1 : ℚ) (by exact_mod_cast hdet)
  set g : GL (Fin 2) ℚ := B * U
  -- Characterize g.mulVec on idealLattice ℤ ℚ 1 and idealLattice ℤ ℚ (N * 1)
  have hB_val : (B : Matrix (Fin 2) (Fin 2) ℚ) = Bmat := rfl
  have hg_mulVec : ∀ x : Fin 2 → ℚ,
      (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec x =
        Bmat.mulVec (fun i => x 0 * (u₀ i : ℚ) + x 1 * (u₁ i : ℚ)) := by
    intro x
    change (Bmat * (U : Matrix (Fin 2) (Fin 2) ℚ)).mulVec x = _
    rw [← Matrix.mulVec_mulVec]
    congr 1
    rw [show (U : Matrix (Fin 2) (Fin 2) ℚ) = !![(u₀ 0 : ℚ), (u₁ 0 : ℚ); (u₀ 1 : ℚ), (u₁ 1 : ℚ)] from rfl]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hB_inj : Function.Injective Bmat.mulVec := by
    intro x y hxy
    have h1 := congr_arg ((B⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec hxy
    have hBB : ((B⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * Bmat = 1 := by
      rw [← hB_val]; exact B.inv_mul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hg_L1 : ∀ v : Fin 2 → ℚ,
      v ∈ idealLattice ℤ ℚ (1 : FractionalIdeal (ℤ⁰) ℚ) ↔
        (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v ∈ Submodule.span ℤ (Set.range b) := by
    intro v
    constructor
    · intro hv
      obtain ⟨a, ha⟩ := (int_mem_one_rat (v 0)).mp hv.1
      obtain ⟨c, hc⟩ := (int_mem_one_rat (v 1)).mp hv.2
      rw [hg_mulVec]
      have hvec : (fun i => v 0 * (u₀ i : ℚ) + v 1 * (u₁ i : ℚ)) =
          fun i => ((a • u₀ + c • u₁) i : ℚ) := by
        ext i; simp [← ha, ← hc]
      rw [hvec, ← hι_val]
      exact (ι (a • u₀ + c • u₁)).2
    · intro hv
      obtain ⟨z, hz⟩ := hι_surj ⟨(g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v, hv⟩
      have hval : (ι z : Fin 2 → ℚ) = (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v :=
        congr_arg Subtype.val hz
      rw [hι_val, hg_mulVec] at hval
      have hz_eq := hB_inj hval
      have hU_inv : ((U⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec (fun i => (z i : ℚ)) = v := by
        have hUx : (U : Matrix (Fin 2) (Fin 2) ℚ).mulVec v = fun i => (z i : ℚ) := by
          rw [show (U : Matrix (Fin 2) (Fin 2) ℚ) = !![(u₀ 0 : ℚ), (u₁ 0 : ℚ); (u₀ 1 : ℚ), (u₁ 1 : ℚ)] from rfl]
          ext i
          have hi := congr_fun hz_eq i
          fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;>
            linarith
        have hUU : ((U⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * (U : Matrix (Fin 2) (Fin 2) ℚ) = 1 :=
          U.inv_mul
        rw [← hUx, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have hUinv_eq : ((U⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
          !![(u₁ 1 : ℚ), -(u₁ 0 : ℚ); -(u₀ 1 : ℚ), (u₀ 0 : ℚ)] := rfl
      have hv0 : v 0 = ((u₁ 1 * z 0 - u₁ 0 * z 1 : ℤ) : ℚ) := by
        have h0 := congr_fun hU_inv 0
        rw [hUinv_eq] at h0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
        push_cast; linarith
      have hv1 : v 1 = ((-u₀ 1 * z 0 + u₀ 0 * z 1 : ℤ) : ℚ) := by
        have h1 := congr_fun hU_inv 1
        rw [hUinv_eq] at h1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
        push_cast; linarith
      exact ⟨(int_mem_one_rat _).mpr ⟨_, hv0.symm⟩, (int_mem_one_rat _).mpr ⟨_, hv1.symm⟩⟩
  have hg_L2 : ∀ v : Fin 2 → ℚ,
      v ∈ idealLattice ℤ ℚ (FractionalIdeal.spanSingleton (ℤ⁰) (algebraMap ℤ ℚ (N : ℤ)) *
          (1 : FractionalIdeal (ℤ⁰) ℚ)) ↔
        (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v ∈ L₂ := by
    intro v
    constructor
    · intro hv
      obtain ⟨a, ha⟩ := (int_mem_one_rat (v 0)).mp hv.1
      obtain ⟨c, hc⟩ := (int_mem_span_N_rat N (v 1)).mp hv.2
      rw [hg_mulVec]
      have hvec : (fun i => v 0 * (u₀ i : ℚ) + v 1 * (u₁ i : ℚ)) =
          fun i => ((a • u₀ + ((N : ℤ) * c) • u₁) i : ℚ) := by
        ext i; simp [← ha, ← hc]
      rw [hvec, ← hι_val]
      rw [← hker]
      exact (hψ_ker a ((N : ℤ) * c)).mpr (dvd_mul_right (N : ℤ) c)
    · intro hv
      have hv1 : (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v ∈ Submodule.span ℤ (Set.range b) :=
        _hsub hv
      have hv_L1 := (hg_L1 v).mpr hv1
      obtain ⟨a, ha⟩ := (int_mem_one_rat (v 0)).mp hv_L1.1
      obtain ⟨c, hc⟩ := (int_mem_one_rat (v 1)).mp hv_L1.2
      have hvec : (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v = (ι (a • u₀ + c • u₁) : Fin 2 → ℚ) := by
        rw [hg_mulVec, hι_val]
        congr 1; ext i; simp [← ha, ← hc]
      have hmem : (ι (a • u₀ + c • u₁) : Fin 2 → ℚ) ∈ L₂ := by rwa [← hvec]
      have hzero : ψ (a • u₀ + c • u₁) = 0 := (hker _).mpr hmem
      obtain ⟨k, hk⟩ := (hψ_ker a c).mp hzero
      refine ⟨hv_L1.1, (int_mem_span_N_rat N (v 1)).mpr ⟨k, ?_⟩⟩
      rw [← hc, hk]; push_cast; rfl
  -- Now transfer latticeEndSet across g
  have h1_ne : (1 : FractionalIdeal (ℤ⁰) ℚ) ≠ 0 := by
    rw [← FractionalIdeal.spanSingleton_one]
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr one_ne_zero
  have h1 := (part1_order_and_lattice (R := ℤ) (K := ℚ) (N : ℤ) 1
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hN)) h1_ne).2
  have hg_mul_inv : (g : Matrix (Fin 2) (Fin 2) ℚ) *
      ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := g.mul_inv
  have hg_inv_mul : ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
      (g : Matrix (Fin 2) (Fin 2) ℚ) = 1 := g.inv_mul
  refine ⟨g, fun M => ?_⟩
  rw [h1]
  constructor
  · rintro ⟨hM1, hM2⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · set v := ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec w
      have hgv : (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v = w := by
        rw [Matrix.mulVec_mulVec, hg_mul_inv, Matrix.one_mulVec]
      have hv : v ∈ idealLattice ℤ ℚ 1 := (hg_L1 v).mpr (by rwa [hgv])
      have hMv := hM1 v hv
      have hres := (hg_L1 (M.mulVec v)).mp hMv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hres
      exact hres
    · set v := ((g⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ).mulVec w
      have hgv : (g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v = w := by
        rw [Matrix.mulVec_mulVec, hg_mul_inv, Matrix.one_mulVec]
      have hv : v ∈ idealLattice ℤ ℚ
          (FractionalIdeal.spanSingleton (ℤ⁰) (algebraMap ℤ ℚ (N : ℤ)) * 1) :=
        (hg_L2 v).mpr (by rwa [hgv])
      have hMv := hM2 v hv
      have hres := (hg_L2 (M.mulVec v)).mp hMv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hres
      exact hres
  · rintro ⟨hM1, hM2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have hw := hM1 ((g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) ((hg_L1 v).mp hv)
      rw [hg_L1]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hg_inv_mul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec] at hw
      exact hw
    · have hw := hM2 ((g : Matrix (Fin 2) (Fin 2) ℚ).mulVec v) ((hg_L2 v).mp hv)
      rw [hg_L2]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hg_inv_mul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec] at hw
      exact hw

/-! ## Section 5: Part 2c — Non-Uniqueness of Level-p Eichler Orders Inside M₂(ℤ) -/

private def levelPConj (p : ℕ) (i : Fin (p + 1)) : GL (Fin 2) ℚ :=
  Fin.cases (1 : GL (Fin 2) ℚ)
    (fun a : Fin p => gl2OfDetOne (a.1 : ℚ) (-1) 1 0 (by norm_num)) i

private theorem part2c_non_uniqueness (p : ℕ) (hp : Nat.Prime p) :
    ∃ O : Fin (p + 1) → Set (Matrix (Fin 2) (Fin 2) ℚ),
      Function.Injective O ∧
      (∀ i, O i ⊆ eichlerOrderSet (1 : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) ∧
      (∀ i, IsConjugateOrder (eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) (O i)) := by
  let O : Fin (p + 1) → Set (Matrix (Fin 2) (Fin 2) ℚ) :=
    fun i => { A | ((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) * A * (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ) ∈
      eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ) }
  have hconj : ∀ i, IsConjugateOrder (eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)) (O i) := by
    intro i
    refine ⟨levelPConj p i, fun M => ?_⟩
    simp only [O, Set.mem_ofPred_eq, ← Matrix.mul_assoc]
    have hL : (((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
        (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by simp
    have hR : (((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
        (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ) = 1 := hL
    rw [hL, Matrix.one_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hsub : ∀ i, O i ⊆ eichlerOrderSet (1 : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ) := by
    intro i A hA
    have hT_int : ∀ r c : Fin 2, (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ) r c ∈
        (1 : FractionalIdeal (ℤ⁰) ℚ) := by
      refine Fin.cases ?_ ?_ i
      · intro r c
        have h1 : (levelPConj p 0 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := rfl
        rw [h1, int_mem_one_rat]
        fin_cases r <;> fin_cases c <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
      · intro a r c
        have h2 : (levelPConj p a.succ : Matrix (Fin 2) (Fin 2) ℚ) = !![(a.1 : ℚ), -1; 1, 0] := rfl
        rw [h2, int_mem_one_rat]
        fin_cases r <;> fin_cases c <;>
          [exact ⟨(a.1 : ℤ), by simp⟩; exact ⟨-1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
    have hTinv_int : ∀ r c : Fin 2, (((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) r c ∈
        (1 : FractionalIdeal (ℤ⁰) ℚ) := by
      refine Fin.cases ?_ ?_ i
      · intro r c
        have h1 : (((levelPConj p 0)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := rfl
        rw [h1, int_mem_one_rat]
        fin_cases r <;> fin_cases c <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
      · intro a r c
        have h2 : (((levelPConj p a.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
            !![0, 1; -1, (a.1 : ℚ)] := rfl
        rw [h2, int_mem_one_rat]
        fin_cases r <;> fin_cases c <;>
          [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨-1, by simp⟩; exact ⟨(a.1 : ℤ), by simp⟩]
    have hM_int : ∀ r c : Fin 2,
        ((((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * A *
          (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ)) r c ∈ (1 : FractionalIdeal (ℤ⁰) ℚ) := by
      intro r c
      fin_cases r <;> fin_cases c
      · exact hA.1
      · simpa using hA.2.1
      · have hle := spanSingleton_le_one (R := ℤ) (K := ℚ) (p : ℤ)
        have := hA.2.2.1
        rw [mul_one] at this
        exact hle this
      · exact hA.2.2.2
    set M0 : Matrix (Fin 2) (Fin 2) ℚ :=
      (((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * A *
        (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ)
    have hA_eq : A = (levelPConj p i : Matrix (Fin 2) (Fin 2) ℚ) * M0 *
        (((levelPConj p i)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
      simp [M0, Matrix.mul_assoc]
    have hentry : ∀ r c : Fin 2, A r c ∈ (1 : FractionalIdeal (ℤ⁰) ℚ) := by
      intro r c
      rw [hA_eq]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      refine Submodule.add_mem _ ?_ ?_ <;>
        refine mul_mem_one_right ?_ (hTinv_int _ _) <;>
        exact Submodule.add_mem _ (mul_mem_one_left (hT_int _ _) (hM_int _ _))
          (mul_mem_one_left (hT_int _ _) (hM_int _ _))
    refine ⟨hentry 0 0, ?_, ?_, hentry 1 1⟩
    · simpa using hentry 0 1
    · simpa [FractionalIdeal.spanSingleton_one] using hentry 1 0
  have hinj : Function.Injective O := by
    intro i j
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro _; rfl
    · intro b h0b
      exfalso
      have he12 : !![(0 : ℚ), 1; 0, 0] ∈ O 0 := by
        change (1 : Matrix (Fin 2) (Fin 2) ℚ) * !![(0 : ℚ), 1; 0, 0] * 1 ∈
          eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)
        rw [Matrix.one_mul, Matrix.mul_one]
        simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, int_mem_one_rat, int_mem_span_N_rat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, by simp⟩, ⟨0, rfl⟩⟩
      rw [h0b] at he12
      have h10 := (int_mem_span_N_rat p _).mp he12.2.2.1
      rcases h10 with ⟨n, hn⟩
      have hcalc : ((((levelPConj p b.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
          !![(0 : ℚ), 1; 0, 0] *
          (levelPConj p b.succ : Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = -1 := by
        change (!![0, 1; -1, (b.1 : ℚ)] * !![(0 : ℚ), 1; 0, 0] * !![(b.1 : ℚ), -1; 1, 0]) 1 0 = -1
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcalc] at hn
      have hz : (p : ℤ) * n = -1 := by exact_mod_cast hn
      have hdvd : (p : ℤ) ∣ 1 := ⟨-n, by linarith⟩
      have hdvd_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      exact hp.not_dvd_one hdvd_nat
    · intro a ha0
      exfalso
      have he12 : !![(0 : ℚ), 1; 0, 0] ∈ O 0 := by
        change (1 : Matrix (Fin 2) (Fin 2) ℚ) * !![(0 : ℚ), 1; 0, 0] * 1 ∈
          eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ)
        rw [Matrix.one_mul, Matrix.mul_one]
        simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, int_mem_one_rat, int_mem_span_N_rat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, by simp⟩, ⟨0, rfl⟩⟩
      rw [← ha0] at he12
      have h10 := (int_mem_span_N_rat p _).mp he12.2.2.1
      rcases h10 with ⟨n, hn⟩
      have hcalc : ((((levelPConj p a.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
          !![(0 : ℚ), 1; 0, 0] *
          (levelPConj p a.succ : Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = -1 := by
        change (!![0, 1; -1, (a.1 : ℚ)] * !![(0 : ℚ), 1; 0, 0] * !![(a.1 : ℚ), -1; 1, 0]) 1 0 = -1
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcalc] at hn
      have hz : (p : ℤ) * n = -1 := by exact_mod_cast hn
      have hdvd : (p : ℤ) ∣ 1 := ⟨-n, by linarith⟩
      have hdvd_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
      exact hp.not_dvd_one hdvd_nat
    · intro a b hab
      congr 1
      by_contra hne
      have he11_mem : !![(1 : ℚ), 0; 0, 0] ∈ eichlerOrderSet (p : ℤ) (1 : FractionalIdeal (ℤ⁰) ℚ) := by
        simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, int_mem_one_rat, int_mem_span_N_rat,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨⟨1, rfl⟩, ⟨0, rfl⟩, ⟨0, by simp⟩, ⟨0, rfl⟩⟩
      have hA_mem : (levelPConj p a.succ : Matrix (Fin 2) (Fin 2) ℚ) * !![(1 : ℚ), 0; 0, 0] *
          (((levelPConj p a.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) ∈ O a.succ := by
        simp only [O, Set.mem_ofPred_eq]
        have hL : (((levelPConj p a.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
            (levelPConj p a.succ : Matrix (Fin 2) (Fin 2) ℚ) = 1 := (levelPConj p a.succ).inv_mul
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_assoc, hL,
          Matrix.mul_one]
        exact he11_mem
      rw [← hab] at hA_mem
      have h10 := (int_mem_span_N_rat p _).mp hA_mem.2.2.1
      rcases h10 with ⟨n, hn⟩
      have hcalc : ((((levelPConj p b.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
          ((levelPConj p a.succ : Matrix (Fin 2) (Fin 2) ℚ) * !![(1 : ℚ), 0; 0, 0] *
            (((levelPConj p a.succ)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) *
          (levelPConj p b.succ : Matrix (Fin 2) (Fin 2) ℚ)) 1 0 = (b.1 : ℚ) - (a.1 : ℚ) := by
        change (!![0, 1; -1, (b.1 : ℚ)] *
          (!![(a.1 : ℚ), -1; 1, 0] * !![(1 : ℚ), 0; 0, 0] * !![0, 1; -1, (a.1 : ℚ)]) *
          !![(b.1 : ℚ), -1; 1, 0]) 1 0 = (b.1 : ℚ) - (a.1 : ℚ)
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [hcalc] at hn
      have hz : (p : ℤ) * n = (b.1 : ℤ) - (a.1 : ℤ) := by exact_mod_cast hn
      have hlt_a := a.2
      have hlt_b := b.2
      have hne_val : a.1 ≠ b.1 := fun h => hne (Fin.ext h.symm)
      have hcases : n = 0 := by
        by_contra hn0
        rcases lt_or_gt_of_ne hn0 with hneg | hpos
        · have : (p : ℤ) * n ≤ -(p : ℤ) := by nlinarith
          omega
        · have : (p : ℤ) * n ≥ (p : ℤ) := by nlinarith
          omega
      rw [hcases, mul_zero] at hz
      omega
  exact ⟨O, hinj, hsub, hconj⟩

/-! ## Section 6: Part 3a — Local Conjugacy at Every Height-1 Prime -/

private theorem part3a_local_conjugate {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) (N : R) (I : FractionalIdeal R⁰ K) :
    IsConjugateOrder (eichlerOrderLocal v N (1 : FractionalIdeal R⁰ K))
      (eichlerOrderLocal v N I) := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have hπ_val : v.valuation K (algebraMap R K π) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hπ]
  have hπ_ne : algebraMap R K π ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hπ_val
    exact WithZero.zero_ne_coe hπ_val
  set k : ℤ := FractionalIdeal.count K v I
  set u : K := (algebraMap R K π) ^ k
  have hu_ne : u ≠ 0 := zpow_ne_zero k hπ_ne
  have hu_val : v.valuation K u = WithZero.exp (-k) := by
    simp only [u, map_zpow₀, hπ_val, ← WithZero.exp_zsmul, smul_eq_mul]
    congr 1; ring
  have huinv_val : v.valuation K u⁻¹ = WithZero.exp k := by
    rw [map_inv₀, hu_val, ← WithZero.exp_neg, neg_neg]
  refine ⟨diagGL2 1 u one_ne_zero hu_ne, fun M => ?_⟩
  rw [diagGL2_conj 1 u one_ne_zero hu_ne M]
  simp only [eichlerOrderLocal, Set.mem_ofPred_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, inv_one, mul_one, FractionalIdeal.count_one, neg_zero,
    WithZero.exp_zero, map_mul, huinv_val, hu_val]
  have hexp_pos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp k := WithZero.zero_lt_coe _
  have hexp_neg : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-k) := WithZero.zero_lt_coe _
  constructor
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨h00, ?_, ?_, h11⟩
    · calc WithZero.exp k * v.valuation K (M 0 1)
          ≤ WithZero.exp k * 1 := mul_le_mul_of_nonneg_left h01 (le_of_lt (lt_of_le_of_lt zero_le hexp_pos))
        _ = WithZero.exp k := mul_one _
    · calc WithZero.exp (-k) * v.valuation K (M 1 0)
          ≤ WithZero.exp (-k) * v.valuation K (algebraMap R K N) :=
            mul_le_mul_of_nonneg_left h10 zero_le
        _ = v.valuation K (algebraMap R K N) * WithZero.exp (-k) := mul_comm _ _
  · rintro ⟨h00, h01, h10, h11⟩
    refine ⟨h00, ?_, ?_, h11⟩
    · have h := mul_le_mul_of_nonneg_left h01 (zero_le : (0 : _) ≤ WithZero.exp (-k))
      rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul] at h
      exact h
    · have h := mul_le_mul_of_nonneg_left h10 (zero_le : (0 : _) ≤ WithZero.exp k)
      rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul,
        mul_left_comm, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one] at h
      exact h

/-! ## Section 7: Part 3b — Exact Maximal-Order Global Conjugacy Criterion ([I] ∈ Cl(R)²) -/

private lemma span_pair_sq {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (c d : K) :
    (FractionalIdeal.spanSingleton R⁰ c + FractionalIdeal.spanSingleton R⁰ d) ^ 2 =
      FractionalIdeal.spanSingleton R⁰ (c * c) +
      FractionalIdeal.spanSingleton R⁰ (c * d) +
      FractionalIdeal.spanSingleton R⁰ (d * d) := by
  rw [sq, add_mul, mul_add, mul_add,
    FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton,
    mul_comm d c]
  have hdup : FractionalIdeal.spanSingleton R⁰ (c * d) +
      FractionalIdeal.spanSingleton R⁰ (c * d) =
      FractionalIdeal.spanSingleton R⁰ (c * d) := sup_idem _
  simp only [← add_assoc]
  rw [add_assoc (FractionalIdeal.spanSingleton R⁰ (c * c)), hdup]

private lemma fractionalIdeal_two_gen {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (J : FractionalIdeal R⁰ K) (hJ : J ≠ 0) :
    ∃ x y : K, J = FractionalIdeal.spanSingleton R⁰ x + FractionalIdeal.spanSingleton R⁰ y := by
  obtain ⟨a, I₀, ha, hJ_eq⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (K := K) J
  have hI0_ne : I₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot, mul_zero] at hJ_eq
    exact hJ hJ_eq
  obtain ⟨x₀, hx₀I, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0_ne
  obtain ⟨y₀, hI0_span⟩ := IsDedekindDomain.exists_eq_span_pair hx₀I hx₀_ne
  refine ⟨(algebraMap R K a)⁻¹ * algebraMap R K x₀, (algebraMap R K a)⁻¹ * algebraMap R K y₀, ?_⟩
  have hpair : (I₀ : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K x₀) +
      FractionalIdeal.spanSingleton R⁰ (algebraMap R K y₀) := by
    rw [hI0_span, ← Set.union_singleton, Ideal.span_union, FractionalIdeal.coeIdeal_sup,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
    exact add_comm _ _
  rw [hJ_eq, hpair, mul_add, FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.spanSingleton_mul_spanSingleton]

private theorem part3b_maximal_order_iff {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal R⁰ K) (hI : I ≠ 0) :
    IsConjugateOrder (eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K))
      (eichlerOrderSet (1 : R) I) ↔
    ∃ (J : FractionalIdeal R⁰ K) (c : Kˣ),
      J ≠ 0 ∧ I = FractionalIdeal.spanSingleton R⁰ (c : K) * J ^ 2 := by
  constructor
  · rintro ⟨g, hg⟩
    set a : K := (g : Matrix (Fin 2) (Fin 2) K) 0 0
    set b : K := (g : Matrix (Fin 2) (Fin 2) K) 0 1
    set c : K := (g : Matrix (Fin 2) (Fin 2) K) 1 0
    set d : K := (g : Matrix (Fin 2) (Fin 2) K) 1 1
    set Δ : K := a * d - b * c
    have hΔ_eq : Δ = (g : Matrix (Fin 2) (Fin 2) K).det := by
      simp [Δ, a, b, c, d, Matrix.det_fin_two]
    have hΔ_ne : Δ ≠ 0 := by
      rw [hΔ_eq]
      exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero
    have hginv : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
        Δ⁻¹ • !![d, -b; -c, a] := by
      have hmul : (g : Matrix (Fin 2) (Fin 2) K) * (Δ⁻¹ • !![d, -b; -c, a]) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]
        · field_simp [hΔ_ne]; simp [Δ, a, b, c, d]; ring
        · ring
        · ring
        · field_simp [hΔ_ne]; simp [Δ, a, b, c, d]; ring
      have h := congr_arg (fun X => ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X) hmul
      simpa [Matrix.mul_assoc] using h.symm
    have he12_mem : !![(0 : K), 1; 0, 0] ∈
        eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K) := by
      simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, map_one,
        FractionalIdeal.spanSingleton_one, one_mul]
      exact ⟨Submodule.zero_mem _, by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩,
        Submodule.zero_mem _, Submodule.zero_mem _⟩
    have he21_mem : !![(0 : K), 0; 1, 0] ∈
        eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K) := by
      simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, map_one,
        FractionalIdeal.spanSingleton_one, one_mul]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _,
        by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩, Submodule.zero_mem _⟩
    have he11_mem : !![(1 : K), 0; 0, 0] ∈
        eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K) := by
      simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, map_one,
        FractionalIdeal.spanSingleton_one, one_mul]
      exact ⟨by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩,
        Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
    have h12 := (hg _).mp he12_mem
    have h21 := (hg _).mp he21_mem
    have h11 := (hg _).mp he11_mem
    rw [hginv] at h12 h21 h11
    have ha2 : Δ⁻¹ * (a * a) ∈ I⁻¹ := by
      have h := h12.2.1
      simpa [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm, mul_assoc] using h
    have hc2 : Δ⁻¹ * (c * c) ∈ I := by
      have h := h12.2.2.1
      simp only [map_one, FractionalIdeal.spanSingleton_one, one_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h
      have h' : -(Δ⁻¹ * (c * c)) ∈ I := by
        convert h using 1; simp [a, b, c, d]; ring
      simpa using Submodule.neg_mem _ h'
    have hb2 : Δ⁻¹ * (b * b) ∈ I⁻¹ := by
      have h := h21.2.1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h
      have h' : -(Δ⁻¹ * (b * b)) ∈ I⁻¹ := by
        convert h using 1; simp [a, b, c, d]; ring
      simpa using Submodule.neg_mem _ h'
    have hd2 : Δ⁻¹ * (d * d) ∈ I := by
      have h := h21.2.2.1
      simp only [map_one, FractionalIdeal.spanSingleton_one, one_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h
      convert h using 1; simp [a, b, c, d]; ring
    have hab : Δ⁻¹ * (a * b) ∈ I⁻¹ := by
      have h := h11.2.1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h
      have h' : -(Δ⁻¹ * (a * b)) ∈ I⁻¹ := by
        convert h using 1; simp [a, b, c, d]; ring
      simpa using Submodule.neg_mem _ h'
    have hcd : Δ⁻¹ * (c * d) ∈ I := by
      have h := h11.2.2.1
      simp only [map_one, FractionalIdeal.spanSingleton_one, one_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul] at h
      convert h using 1; simp [a, b, c, d]; ring
    set J : FractionalIdeal R⁰ K :=
      FractionalIdeal.spanSingleton R⁰ c + FractionalIdeal.spanSingleton R⁰ d
    have hJ_ne : J ≠ 0 := by
      intro h0
      have hc0 : c = 0 := by
        have hmem : c ∈ (0 : FractionalIdeal R⁰ K) := h0 ▸ Submodule.mem_sup_left
          (FractionalIdeal.mem_spanSingleton_self R⁰ c)
        simpa using hmem
      have hd0 : d = 0 := by
        have hmem : d ∈ (0 : FractionalIdeal R⁰ K) := h0 ▸ Submodule.mem_sup_right
          (FractionalIdeal.mem_spanSingleton_self R⁰ d)
        simpa using hmem
      apply hΔ_ne
      simp [Δ, hc0, hd0]
    have hJ2 : J ^ 2 = FractionalIdeal.spanSingleton R⁰ Δ * I := by
      apply le_antisymm
      · rw [span_pair_sq]
        refine sup_le (sup_le ?_ ?_) ?_
        · intro x hx
          rw [FractionalIdeal.mem_spanSingleton] at hx; rcases hx with ⟨r, rfl⟩
          rw [mem_spanSingleton_mul_iff hΔ_ne, Algebra.smul_def]
          have : Δ⁻¹ * (algebraMap R K r * (c * c)) = algebraMap R K r * (Δ⁻¹ * (c * c)) := by ring
          rw [this]; exact mul_mem_one_left (by rw [FractionalIdeal.mem_one_iff]; exact ⟨r, rfl⟩) hc2
        · intro x hx
          rw [FractionalIdeal.mem_spanSingleton] at hx; rcases hx with ⟨r, rfl⟩
          rw [mem_spanSingleton_mul_iff hΔ_ne, Algebra.smul_def]
          have : Δ⁻¹ * (algebraMap R K r * (c * d)) = algebraMap R K r * (Δ⁻¹ * (c * d)) := by ring
          rw [this]; exact mul_mem_one_left (by rw [FractionalIdeal.mem_one_iff]; exact ⟨r, rfl⟩) hcd
        · intro x hx
          rw [FractionalIdeal.mem_spanSingleton] at hx; rcases hx with ⟨r, rfl⟩
          rw [mem_spanSingleton_mul_iff hΔ_ne, Algebra.smul_def]
          have : Δ⁻¹ * (algebraMap R K r * (d * d)) = algebraMap R K r * (Δ⁻¹ * (d * d)) := by ring
          rw [this]; exact mul_mem_one_left (by rw [FractionalIdeal.mem_one_iff]; exact ⟨r, rfl⟩) hd2
      · intro x hx
        rw [mem_spanSingleton_mul_iff hΔ_ne] at hx
        set y := Δ⁻¹ * x
        have hx_eq : x = Δ * y := by simp [y, hΔ_ne]
        have hr1 : Δ⁻¹ * (a * a) * y ∈ (1 : FractionalIdeal R⁰ K) := inv_mul_mem_one hI ha2 hx
        have hr2 : Δ⁻¹ * (a * b) * y ∈ (1 : FractionalIdeal R⁰ K) := inv_mul_mem_one hI hab hx
        have hr3 : Δ⁻¹ * (b * b) * y ∈ (1 : FractionalIdeal R⁰ K) := inv_mul_mem_one hI hb2 hx
        have hident : x = (Δ⁻¹ * (a * a) * y) * (d * d) -
            (2 : K) * ((Δ⁻¹ * (a * b) * y) * (c * d)) +
            (Δ⁻¹ * (b * b) * y) * (c * c) := by
          rw [hx_eq]
          have hΔ2 : Δ * Δ = a * a * (d * d) - 2 * (a * b * (c * d)) + b * b * (c * c) := by
            simp only [Δ]; ring
          field_simp [hΔ_ne]
          linear_combination y * hΔ2
        rw [span_pair_sq, hident]
        have hm_cc : (Δ⁻¹ * (b * b) * y) * (c * c) ∈ FractionalIdeal.spanSingleton R⁰ (c * c) :=
          mul_mem_one_left hr3 (FractionalIdeal.mem_spanSingleton_self R⁰ (c * c))
        have hm_cd : (2 : K) * ((Δ⁻¹ * (a * b) * y) * (c * d)) ∈
            FractionalIdeal.spanSingleton R⁰ (c * d) := by
          have h2 : (2 : K) ∈ (1 : FractionalIdeal R⁰ K) := by
            rw [FractionalIdeal.mem_one_iff]; exact ⟨2, map_ofNat _ 2⟩
          exact mul_mem_one_left h2
            (mul_mem_one_left hr2 (FractionalIdeal.mem_spanSingleton_self R⁰ (c * d)))
        have hm_dd : (Δ⁻¹ * (a * a) * y) * (d * d) ∈ FractionalIdeal.spanSingleton R⁰ (d * d) :=
          mul_mem_one_left hr1 (FractionalIdeal.mem_spanSingleton_self R⁰ (d * d))
        exact Submodule.add_mem _
          (Submodule.sub_mem _
            (Submodule.mem_sup_right hm_dd)
            (Submodule.mem_sup_left (Submodule.mem_sup_right hm_cd)))
          (Submodule.mem_sup_left (Submodule.mem_sup_left hm_cc))
    refine ⟨J, Units.mk0 Δ⁻¹ (inv_ne_zero hΔ_ne), hJ_ne, ?_⟩
    rw [Units.val_mk0, hJ2, ← mul_assoc, spanSingleton_inv_mul_self hΔ_ne, one_mul]
  · rintro ⟨J, c, hJ_ne, rfl⟩
    -- Step 1: Conjugate eichlerOrderSet 1 1 onto eichlerOrderSet 1 (J ^ 2)
    have hstep1 : IsConjugateOrder (eichlerOrderSet (1 : R) (1 : FractionalIdeal R⁰ K))
        (eichlerOrderSet (1 : R) (J ^ 2)) := by
      obtain ⟨x, y, hJ_eq⟩ := fractionalIdeal_two_gen J hJ_ne
      have hxJ : x ∈ J := hJ_eq ▸ Submodule.mem_sup_left (FractionalIdeal.mem_spanSingleton_self R⁰ x)
      have hyJ : y ∈ J := hJ_eq ▸ Submodule.mem_sup_right (FractionalIdeal.mem_spanSingleton_self R⁰ y)
      have h1_mem : (1 : K) ∈
          FractionalIdeal.spanSingleton R⁰ x * J⁻¹ + FractionalIdeal.spanSingleton R⁰ y * J⁻¹ := by
        rw [← add_mul, ← hJ_eq, mul_inv_cancel₀ hJ_ne, FractionalIdeal.mem_one_iff]
        exact ⟨1, map_one _⟩
      rcases Submodule.mem_sup.mp h1_mem with ⟨u, hu, v, hv, huv⟩
      -- Write u = a * x and v = b * y with a, b ∈ J⁻¹
      have hex_a : ∃ a ∈ J⁻¹, a * x = u := by
        by_cases hx0 : x = 0
        · rw [hx0, FractionalIdeal.spanSingleton_zero, zero_mul] at hu
          have hu0 : u = 0 := by simpa using hu
          exact ⟨0, Submodule.zero_mem _, by simp [hx0, hu0]⟩
        · exact ⟨x⁻¹ * u, (mem_spanSingleton_mul_iff hx0).mp hu, by field_simp [hx0]⟩
      have hex_b : ∃ b ∈ J⁻¹, b * y = v := by
        by_cases hy0 : y = 0
        · rw [hy0, FractionalIdeal.spanSingleton_zero, zero_mul] at hv
          have hv0 : v = 0 := by simpa using hv
          exact ⟨0, Submodule.zero_mem _, by simp [hy0, hv0]⟩
        · exact ⟨y⁻¹ * v, (mem_spanSingleton_mul_iff hy0).mp hv, by field_simp [hy0]⟩
      rcases hex_a with ⟨a, ha, hau⟩
      rcases hex_b with ⟨b, hb, hbv⟩
      have hdet : a * x - b * (-y) = 1 := by rw [mul_neg, sub_neg_eq_add, hau, hbv, huv]
      set g₁ : GL (Fin 2) K := gl2OfDetOne a b (-y) x hdet
      have hg1_val : (g₁ : Matrix (Fin 2) (Fin 2) K) = !![a, b; -y, x] := rfl
      have hg1_inv : ((g₁⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![x, -b; y, a] := by
        simpa [g₁] using gl2OfDetOne_inv_val a b (-y) x hdet
      have hJ2_sq : J ^ 2 = J * J := sq J
      refine ⟨g₁, fun M => ?_⟩
      constructor
      · rintro ⟨h00, h01, h10, h11⟩
        simp only [inv_one, map_one, FractionalIdeal.spanSingleton_one, one_mul] at h01 h10
        rw [hg1_val, hg1_inv]
        simp only [eichlerOrderSet, Set.mem_ofPred_eq, map_one, FractionalIdeal.spanSingleton_one,
          one_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, hJ2_sq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact Submodule.add_mem _
            (mul_mem_one_left (Submodule.add_mem _ (inv_mul_mem_one hJ_ne ha (mul_mem_one_left h00 hxJ))
              (inv_mul_mem_one hJ_ne hb (mul_mem_one_left h10 hxJ)))
              (by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩) |> fun _ =>
              Submodule.add_mem _ (mul_mem_one_right (inv_mul_mem_one hJ_ne (mul_mem_one_right ha h00) hxJ)
                (by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩))
                (inv_mul_mem_one hJ_ne (mul_mem_one_right hb h10) hxJ) |> fun h => by
                convert h using 1; ring)
            (Submodule.add_mem _ (inv_mul_mem_one hJ_ne (mul_mem_one_right ha h01) hyJ)
              (inv_mul_mem_one hJ_ne (mul_mem_one_right hb h11) hyJ) |> fun h => by
              convert h using 1; ring)
        · rw [mul_inv]
          exact Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.neg_mem _ (FractionalIdeal.mul_mem_mul (mul_mem_one_right ha h00) hb))
              (Submodule.neg_mem _ (FractionalIdeal.mul_mem_mul (mul_mem_one_right hb h10) hb)) |> fun h => by
              convert h using 1; ring)
            (Submodule.add_mem _
              (FractionalIdeal.mul_mem_mul (mul_mem_one_right ha h01) ha)
              (FractionalIdeal.mul_mem_mul (mul_mem_one_right hb h11) ha) |> fun h => by
              convert h using 1; ring)
        · exact Submodule.add_mem _
            (Submodule.add_mem _
              (Submodule.neg_mem _ (FractionalIdeal.mul_mem_mul (mul_mem_one_right hyJ h00) hxJ))
              (FractionalIdeal.mul_mem_mul (mul_mem_one_right hxJ h10) hxJ) |> fun h => by
              convert h using 1; ring)
            (Submodule.add_mem _
              (Submodule.neg_mem _ (FractionalIdeal.mul_mem_mul (mul_mem_one_right hyJ h01) hyJ))
              (FractionalIdeal.mul_mem_mul (mul_mem_one_right hxJ h11) hyJ) |> fun h => by
              convert h using 1; ring)
        · exact Submodule.add_mem _
            (Submodule.add_mem _
              (mul_inv_mem_one hJ_ne (mul_mem_one_right hyJ h00) hb)
              (Submodule.neg_mem _ (mul_inv_mem_one hJ_ne (mul_mem_one_right hxJ h10) hb)) |> fun h => by
              convert h using 1; ring)
            (Submodule.add_mem _
              (Submodule.neg_mem _ (mul_inv_mem_one hJ_ne (mul_mem_one_right hyJ h01) ha))
              (mul_inv_mem_one hJ_ne (mul_mem_one_right hxJ h11) ha) |> fun h => by
              convert h using 1; ring)
      · intro hN
        set N := (g₁ : Matrix (Fin 2) (Fin 2) K) * M * ((g₁⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
        have hM_eq : M = ((g₁⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * N *
            (g₁ : Matrix (Fin 2) (Fin 2) K) := by
          simp [N, Matrix.mul_assoc]
        rcases hN with ⟨h00, h01, h10, h11⟩
        simp only [map_one, FractionalIdeal.spanSingleton_one, one_mul] at h10
        have hN01_J : ∀ z ∈ J, N 0 1 * z ∈ J⁻¹ := by
          intro z hz
          have h := FractionalIdeal.mul_mem_mul h01 hz
          rwa [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hJ_ne, mul_one] at h
        have hN10_Jinv : ∀ z ∈ J⁻¹, N 1 0 * z ∈ J := by
          intro z hz
          have h := FractionalIdeal.mul_mem_mul h10 hz
          rwa [sq, mul_assoc, mul_inv_cancel₀ hJ_ne, mul_one] at h
        have h_entry : ∀ (r₁ r₂ : Fin 2) (p₁ : K) (p₂ : K) (q₁ q₂ : K),
            p₁ ∈ J → p₂ ∈ J⁻¹ → q₁ ∈ J⁻¹ → q₂ ∈ J →
            (p₁ * N 0 0 + p₂ * N 1 0) * q₁ + (p₁ * N 0 1 + p₂ * N 1 1) * q₂ ∈
              (1 : FractionalIdeal R⁰ K) := by
          intro _ _ p₁ p₂ q₁ q₂ hp1 hp2 hq1 hq2
          have t1 : p₁ * N 0 0 * q₁ ∈ (1 : FractionalIdeal R⁰ K) :=
            mul_inv_mem_one hJ_ne (mul_mem_one_right hp1 h00) hq1
          have t2 : p₂ * N 1 0 * q₁ ∈ (1 : FractionalIdeal R⁰ K) := by
            have := mul_inv_mem_one hJ_ne (hN10_Jinv p₂ hp2) hq1
            convert this using 1; ring
          have t3 : p₁ * N 0 1 * q₂ ∈ (1 : FractionalIdeal R⁰ K) := by
            have := inv_mul_mem_one hJ_ne (hN01_J p₁ hp1) hq2
            convert this using 1; ring
          have t4 : p₂ * N 1 1 * q₂ ∈ (1 : FractionalIdeal R⁰ K) :=
            inv_mul_mem_one hJ_ne (mul_mem_one_right hp2 h11) hq2
          have hsum : (p₁ * N 0 0 * q₁ + p₂ * N 1 0 * q₁) + (p₁ * N 0 1 * q₂ + p₂ * N 1 1 * q₂) ∈
              (1 : FractionalIdeal R⁰ K) :=
            Submodule.add_mem _ (Submodule.add_mem _ t1 t2) (Submodule.add_mem _ t3 t4)
          convert hsum using 1; ring
        have hM_all : ∀ r c : Fin 2, M r c ∈ (1 : FractionalIdeal R⁰ K) := by
          intro r c
          rw [hM_eq, hg1_val, hg1_inv]
          fin_cases r <;> fin_cases c <;>
            simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          · convert h_entry 0 0 x (-b) a (-y) hxJ (Submodule.neg_mem _ hb) ha
              (Submodule.neg_mem _ hyJ) using 1
          · convert h_entry 0 1 x (-b) b x hxJ (Submodule.neg_mem _ hb) hb hxJ using 1
          · convert h_entry 1 0 y a a (-y) hyJ ha ha (Submodule.neg_mem _ hyJ) using 1
          · convert h_entry 1 1 y a b x hyJ ha hb hxJ using 1
        refine ⟨hM_all 0 0, ?_, ?_, hM_all 1 1⟩
        · simpa using hM_all 0 1
        · simpa [FractionalIdeal.spanSingleton_one] using hM_all 1 0
    -- Step 2: Conjugate eichlerOrderSet 1 (J ^ 2) onto eichlerOrderSet 1 (spanSingleton c * J ^ 2)
    have hstep2 : IsConjugateOrder (eichlerOrderSet (1 : R) (J ^ 2))
        (eichlerOrderSet (1 : R) (FractionalIdeal.spanSingleton R⁰ (c : K) * J ^ 2)) := by
      refine ⟨diagGL2 1 (c : K) one_ne_zero c.ne_zero, fun M => ?_⟩
      rw [diagGL2_conj 1 (c : K) one_ne_zero c.ne_zero M]
      simp only [eichlerOrderSet, Set.mem_ofPred_eq, one_mul, inv_one, mul_one, map_one,
        FractionalIdeal.spanSingleton_one, mul_inv, FractionalIdeal.spanSingleton_inv]
      constructor
      · rintro ⟨h00, h01, h10, h11⟩
        refine ⟨h00, ?_, ?_, h11⟩
        · exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (c : K)⁻¹) h01
        · exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (c : K)) h10
      · rintro ⟨h00, h01, h10, h11⟩
        refine ⟨h00, ?_, ?_, h11⟩
        · have h := (mem_spanSingleton_mul_iff (inv_ne_zero c.ne_zero)).mp h01
          simpa using h
        · have h := (mem_spanSingleton_mul_iff c.ne_zero).mp h10
          simpa using h
    exact isConjugateOrder_trans hstep1 hstep2

/-! ## Section 8: Part 3c — Level-N Global Conjugacy Valuation Obstruction -/

private lemma count_le_of_le {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R)
    {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0) (hle : I ≤ J) :
    FractionalIdeal.count K v J ≤ FractionalIdeal.count K v I := by
  have hQ_le : I * J⁻¹ ≤ (1 : FractionalIdeal R⁰ K) := by
    calc I * J⁻¹ ≤ J * J⁻¹ := mul_le_mul_of_nonneg_right hle (bot_le : (0 : FractionalIdeal R⁰ K) ≤ J⁻¹)
      _ = 1 := mul_inv_cancel₀ hJ
  have hQ_ne : I * J⁻¹ ≠ 0 := mul_ne_zero hI (inv_ne_zero hJ)
  obtain ⟨L, hL⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hQ_le
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hL
    exact hQ_ne hL.symm
  have hcount_L : 0 ≤ FractionalIdeal.count K v (L : FractionalIdeal R⁰ K) := by
    rw [FractionalIdeal.count_well_defined K v (by rwa [hL]) (a := (1 : R)) (J := L) (by simp)]
    simp only [Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.mk_one,
      Associates.factors_one, Associates.count_zero (Associates.irreducible_mk.mpr v.irreducible),
      Nat.cast_zero, sub_zero, Nat.cast_nonneg]
  have hmul : FractionalIdeal.count K v (I * J⁻¹) =
      FractionalIdeal.count K v I - FractionalIdeal.count K v J := by
    rw [FractionalIdeal.count_mul K v hI (inv_ne_zero hJ), FractionalIdeal.count_inv]
    ring
  rw [hL] at hcount_L
  linarith

private lemma count_le_of_mem {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R)
    {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x : K} (hx : x ∈ I) (hx_ne : x ≠ 0) :
    FractionalIdeal.count K v I ≤
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
  apply count_le_of_le v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx_ne) hI
  intro y hy
  rw [FractionalIdeal.mem_spanSingleton] at hy
  rcases hy with ⟨r, rfl⟩
  exact Submodule.smul_mem _ r hx

private lemma valuation_eq_exp_neg_count {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x)) := by
  obtain ⟨r, s, hs_mem, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hr : r ≠ 0 := by
    intro hr0; apply hx; simp [hr0]
  have hs : s ≠ 0 := nonZeroDivisors.ne_zero hs_mem
  have hval : v.valuation K (algebraMap R K r / algebraMap R K s) =
      v.intValuation r / v.intValuation s := by
    rw [map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  rw [hval, v.intValuation_if_neg hr, v.intValuation_if_neg hs]
  have hcount : FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton R⁰ (algebraMap R K r / algebraMap R K s)) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) -
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {s})).factors : ℤ) := by
    rw [FractionalIdeal.count_well_defined K v
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx) (a := s) (J := Ideal.span {r})]
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton,
      div_eq_mul_inv, mul_comm (algebraMap R K r)]
  rw [hcount, ← WithZero.exp_sub]
  congr 1; ring

private theorem part3c_level_N_obstruction {R K : Type} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (N : R) (I : FractionalIdeal R⁰ K) (g : GL (Fin 2) K)
    (hN : N ≠ 0) (hI : I ≠ 0)
    (hg : ∀ M : Matrix (Fin 2) (Fin 2) K,
      M ∈ eichlerOrderSet N (1 : FractionalIdeal R⁰ K) ↔
      (g : Matrix (Fin 2) (Fin 2) K) * M * ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) ∈
        eichlerOrderSet N I)
    (v : IsDedekindDomain.HeightOneSpectrum R)
    (hNeven : Even (FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N)))) :
    Even (FractionalIdeal.count K v I -
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (g.det : K))) := by
  set a : K := (g : Matrix (Fin 2) (Fin 2) K) 0 0
  set b : K := (g : Matrix (Fin 2) (Fin 2) K) 0 1
  set c : K := (g : Matrix (Fin 2) (Fin 2) K) 1 0
  set d : K := (g : Matrix (Fin 2) (Fin 2) K) 1 1
  set Δ : K := a * d - b * c
  have hΔ_eq : Δ = (g.det : K) := by
    simp [Δ, a, b, c, d, Matrix.det_fin_two]
  have hΔ_ne : Δ ≠ 0 := by
    rw [hΔ_eq]; exact g.det.ne_zero
  have hNK : algebraMap R K N ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hN
  have hginv : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Δ⁻¹ • !![d, -b; -c, a] := by
    have hmul : (g : Matrix (Fin 2) (Fin 2) K) * (Δ⁻¹ • !![d, -b; -c, a]) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hΔ_ne]; simp [Δ, a, b, c, d]; ring
      · ring
      · ring
      · field_simp [hΔ_ne]; simp [Δ, a, b, c, d]; ring
    have h := congr_arg (fun X => ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X) hmul
    simpa [Matrix.mul_assoc] using h.symm
  -- Test matrices in eichlerOrderSet N 1
  have he12_mem : !![(0 : K), 1; 0, 0] ∈
      eichlerOrderSet N (1 : FractionalIdeal R⁰ K) := by
    simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one]
    exact ⟨Submodule.zero_mem _, by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩,
      Submodule.zero_mem _, Submodule.zero_mem _⟩
  have he21_mem : !![(0 : K), 0; algebraMap R K N, 0] ∈
      eichlerOrderSet N (1 : FractionalIdeal R⁰ K) := by
    simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one, mul_one]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _,
      FractionalIdeal.mem_spanSingleton_self R⁰ (algebraMap R K N), Submodule.zero_mem _⟩
  have he11_mem : !![(1 : K), 0; 0, 0] ∈
      eichlerOrderSet N (1 : FractionalIdeal R⁰ K) := by
    simp only [eichlerOrderSet, Set.mem_ofPred_eq, inv_one]
    exact ⟨by rw [FractionalIdeal.mem_one_iff]; exact ⟨1, map_one _⟩,
      Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
  have h12 := (hg _).mp he12_mem
  have h21 := (hg _).mp he21_mem
  have h11 := (hg _).mp he11_mem
  rw [hginv] at h12 h21 h11
  -- Extract entry memberships
  have ha2 : Δ⁻¹ * (a * a) ∈ I⁻¹ := by
    convert h12.2.1 using 1
    simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hc2 : Δ⁻¹ * (c * c) ∈ FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I := by
    have h' : -(Δ⁻¹ * (c * c)) ∈ FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I := by
      convert h12.2.2.1 using 1
      simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h'' := (FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I).1.neg_mem h'
    rwa [neg_neg] at h''
  have hNb2 : Δ⁻¹ * (algebraMap R K N * (b * b)) ∈ I⁻¹ := by
    have h' : -(Δ⁻¹ * (algebraMap R K N * (b * b))) ∈ I⁻¹ := by
      convert h21.2.1 using 1
      simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]; ring
    simpa using Submodule.neg_mem _ h'
  have hd2 : Δ⁻¹ * (d * d) ∈ I := by
    have hNd2 : Δ⁻¹ * (algebraMap R K N * (d * d)) ∈
        FractionalIdeal.spanSingleton R⁰ (algebraMap R K N) * I := by
      convert h21.2.2.1 using 1
      simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h := (mem_spanSingleton_mul_iff hNK).mp hNd2
    convert h using 1; field_simp [hNK]
  have had : Δ⁻¹ * (a * d) ∈ (1 : FractionalIdeal R⁰ K) := by
    convert h11.1 using 1
    simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hbc : Δ⁻¹ * (b * c) ∈ (1 : FractionalIdeal R⁰ K) := by
    have h' : -(Δ⁻¹ * (b * c)) ∈ (1 : FractionalIdeal R⁰ K) := by
      convert h11.2.2.2 using 1
      simp [a, b, c, d, Matrix.mul_apply, Fin.sum_univ_two]; ring
    simpa using Submodule.neg_mem _ h'
  -- Helper for count of a product of nonzero scalars
  have hcount_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 →
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ (x * y)) =
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) +
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ y) := by
    intro x y hx hy
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
        (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy)]
  have hcount_inv : ∀ x : K, x ≠ 0 →
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x⁻¹) =
        -FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ x) := by
    intro x hx
    rw [← FractionalIdeal.spanSingleton_inv, FractionalIdeal.count_inv]
  -- Ultrametric: v(Δ) ≤ max(v(a*d), v(b*c)), while v(a*d) ≤ v(Δ) and v(b*c) ≤ v(Δ)
  have hmax : v.valuation K Δ ≤ max (v.valuation K (a * d)) (v.valuation K (b * c)) := by
    simpa [Δ] using (v.valuation K).map_sub (a * d) (b * c)
  have h1_ne : (1 : FractionalIdeal R⁰ K) ≠ 0 := by
    rw [← FractionalIdeal.spanSingleton_one]
    exact FractionalIdeal.spanSingleton_ne_zero_iff.mpr one_ne_zero
  have had_le : v.valuation K (a * d) ≤ v.valuation K Δ := by
    by_cases h0 : a * d = 0
    · simp [h0]
    · have hc := count_le_of_mem v h1_ne had (mul_ne_zero (inv_ne_zero hΔ_ne) h0)
      rw [FractionalIdeal.count_one, hcount_mul _ _ (inv_ne_zero hΔ_ne) h0, hcount_inv Δ hΔ_ne] at hc
      rw [valuation_eq_exp_neg_count v h0, valuation_eq_exp_neg_count v hΔ_ne]
      exact WithZero.exp_le_exp.mpr (by linarith)
  have hbc_le : v.valuation K (b * c) ≤ v.valuation K Δ := by
    by_cases h0 : b * c = 0
    · simp [h0]
    · have hc := count_le_of_mem v h1_ne hbc (mul_ne_zero (inv_ne_zero hΔ_ne) h0)
      rw [FractionalIdeal.count_one, hcount_mul _ _ (inv_ne_zero hΔ_ne) h0, hcount_inv Δ hΔ_ne] at hc
      rw [valuation_eq_exp_neg_count v h0, valuation_eq_exp_neg_count v hΔ_ne]
      exact WithZero.exp_le_exp.mpr (by linarith)
  rw [← hΔ_eq]
  rcases le_max_iff.mp hmax with hcaseA | hcaseB
  · -- Case A: v(a * d) = v(Δ)
    have heq_ad : v.valuation K (a * d) = v.valuation K Δ := le_antisymm had_le hcaseA
    have had_ne : a * d ≠ 0 := by
      intro h0
      rw [h0, map_zero] at heq_ad
      exact ((v.valuation K).ne_zero_iff.mpr hΔ_ne) heq_ad.symm
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul had_ne
    have hd_ne : d ≠ 0 := right_ne_zero_of_mul had_ne
    have hsum_ad :
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ a) +
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ d) =
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ Δ) := by
      rw [valuation_eq_exp_neg_count v had_ne, valuation_eq_exp_neg_count v hΔ_ne] at heq_ad
      have hinj := WithZero.exp_injective heq_ad
      rw [hcount_mul a d ha_ne hd_ne] at hinj
      linarith
    have hca2 := count_le_of_mem v (inv_ne_zero hI) ha2
      (mul_ne_zero (inv_ne_zero hΔ_ne) (mul_ne_zero ha_ne ha_ne))
    rw [FractionalIdeal.count_inv, hcount_mul _ _ (inv_ne_zero hΔ_ne) (mul_ne_zero ha_ne ha_ne),
      hcount_inv Δ hΔ_ne, hcount_mul a a ha_ne ha_ne] at hca2
    have hcd2 := count_le_of_mem v hI hd2
      (mul_ne_zero (inv_ne_zero hΔ_ne) (mul_ne_zero hd_ne hd_ne))
    rw [hcount_mul _ _ (inv_ne_zero hΔ_ne) (mul_ne_zero hd_ne hd_ne),
      hcount_inv Δ hΔ_ne, hcount_mul d d hd_ne hd_ne] at hcd2
    have h2d : FractionalIdeal.count K v I +
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ Δ) =
        2 * FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ d) := by
      linarith
    refine ⟨FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ d) -
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ Δ), ?_⟩
    linarith
  · -- Case B: v(b * c) = v(Δ)
    have heq_bc : v.valuation K (b * c) = v.valuation K Δ := le_antisymm hbc_le hcaseB
    have hbc_ne : b * c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at heq_bc
      exact ((v.valuation K).ne_zero_iff.mpr hΔ_ne) heq_bc.symm
    have hb_ne : b ≠ 0 := left_ne_zero_of_mul hbc_ne
    have hc_ne : c ≠ 0 := right_ne_zero_of_mul hbc_ne
    have hsum_bc :
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ b) +
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ c) =
        FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ Δ) := by
      rw [valuation_eq_exp_neg_count v hbc_ne, valuation_eq_exp_neg_count v hΔ_ne] at heq_bc
      have hinj := WithZero.exp_injective heq_bc
      rw [hcount_mul b c hb_ne hc_ne] at hinj
      linarith
    have hcNb2 := count_le_of_mem v (inv_ne_zero hI) hNb2
      (mul_ne_zero (inv_ne_zero hΔ_ne) (mul_ne_zero hNK (mul_ne_zero hb_ne hb_ne)))
    rw [FractionalIdeal.count_inv,
      hcount_mul _ _ (inv_ne_zero hΔ_ne) (mul_ne_zero hNK (mul_ne_zero hb_ne hb_ne)),
      hcount_inv Δ hΔ_ne, hcount_mul _ _ hNK (mul_ne_zero hb_ne hb_ne),
      hcount_mul b b hb_ne hb_ne] at hcNb2
    have hcc2 := count_le_of_mem v
      (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hNK) hI) hc2
      (mul_ne_zero (inv_ne_zero hΔ_ne) (mul_ne_zero hc_ne hc_ne))
    rw [FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hNK) hI,
      hcount_mul _ _ (inv_ne_zero hΔ_ne) (mul_ne_zero hc_ne hc_ne),
      hcount_inv Δ hΔ_ne, hcount_mul c c hc_ne hc_ne] at hcc2
    rcases hNeven with ⟨m, hm⟩
    refine ⟨FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ c) -
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton R⁰ Δ) - m, ?_⟩
    linarith

end OMA.S_mo_398172.Proof

theorem OMA.solution : type_of% @OMA.S_mo_398172.main :=
  ⟨fun N I hN hI => OMA.S_mo_398172.Proof.part1_order_and_lattice N I hN hI,
   fun N I hI => OMA.S_mo_398172.Proof.part2a_pid_conjugate N I hI,
   fun N hN b L₂ hsub φ hsurj hker =>
     OMA.S_mo_398172.Proof.part2b_rat_cyclic_lattice N hN b L₂ hsub φ hsurj hker,
   fun p hp => OMA.S_mo_398172.Proof.part2c_non_uniqueness p hp,
   fun v N I => OMA.S_mo_398172.Proof.part3a_local_conjugate v N I,
   fun I hI => OMA.S_mo_398172.Proof.part3b_maximal_order_iff I hI,
   fun N I g hN hI hg v hNeven =>
     OMA.S_mo_398172.Proof.part3c_level_N_obstruction N I g hN hI hg v hNeven⟩
