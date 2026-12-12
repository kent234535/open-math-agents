import OMAStatements.S_mo_209737

namespace OMA.P_mo_209737

open OMA.S_mo_209737

section GeneralPairing

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private lemma pair_zero_right (E : EllipticPairing F V) (u : V) : E.pair u 0 = 0 := by
  rw [← zero_smul F (0 : V), E.pair_smul_right, zero_mul]

private lemma pair_sub_left (E : EllipticPairing F V) (u₁ u₂ v : V) :
    E.pair (u₁ - u₂) v = E.pair u₁ v - E.pair u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul F u₂, E.pair_add_left, E.pair_smul_left]
  ring

private lemma L_one_eq_zero (E : EllipticPairing F V) : E.L E.one = 0 :=
  (E.ker_L E.one).mpr ⟨1, (one_smul F E.one).symm⟩

private lemma pairing_necessity (E : EllipticPairing F V) (ρ : V)
    (hρ_ker : E.LStar ρ = 0) (f : V) (hf : ∃ u, E.L u = f) :
    E.pair f ρ = 0 := by
  rcases hf with ⟨u, rfl⟩
  rw [E.adjoint, hρ_ker, pair_zero_right]

private lemma pairing_unique_mod_const (E : EllipticPairing F V) (u₁ u₂ : V) :
    E.L u₁ = E.L u₂ ↔ ∃ c : F, u₁ = u₂ + c • E.one := by
  constructor
  · intro h
    have h0 : E.L (u₁ - u₂) = 0 := by
      rw [map_sub, h, sub_self]
    rcases (E.ker_L (u₁ - u₂)).mp h0 with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc, add_sub_cancel]
  · rintro ⟨c, rfl⟩
    rw [map_add, map_smul, L_one_eq_zero, smul_zero, add_zero]

private lemma pairing_unique_centered (E : EllipticPairing F V) (ρ : V)
    (hρ_norm : E.pair E.one ρ = 1) (f : V) (hf : ∃ u, E.L u = f) :
    ∃! u₀, E.L u₀ = f ∧ E.pair u₀ ρ = 0 := by
  rcases hf with ⟨u, hu⟩
  refine ⟨u - E.pair u ρ • E.one, ⟨?_, ?_⟩, ?_⟩
  · rw [map_sub, map_smul, L_one_eq_zero, smul_zero, sub_zero, hu]
  · rw [pair_sub_left, E.pair_smul_left, hρ_norm, mul_one, sub_self]
  · rintro v ⟨hv, hvρ⟩
    have hdiff : E.L (v - (u - E.pair u ρ • E.one)) = 0 := by
      rw [map_sub, hv, map_sub, map_smul, L_one_eq_zero, smul_zero, sub_zero, hu, sub_self]
    rcases (E.ker_L _).mp hdiff with ⟨c, hc⟩
    have hc0 : c = 0 := by
      have hp : E.pair (v - (u - E.pair u ρ • E.one)) ρ = 0 := by
        rw [pair_sub_left, hvρ, pair_sub_left, E.pair_smul_left, hρ_norm, mul_one, sub_self,
          sub_zero]
      rw [hc, E.pair_smul_left, hρ_norm, mul_one] at hp
      exact hp
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc

private lemma pairing_divergence_case (E : EllipticPairing F V)
    (h1 : E.LStar E.one = 0) (f : V) (hf : ∃ u, E.L u = f) :
    E.pair f E.one = 0 :=
  pairing_necessity E E.one h1 f hf

end GeneralPairing

section MatrixFredholm

variable {F : Type} [Field F]

private lemma nonempty_fin_of_sum_eq_one {n : ℕ} {ρ : Fin n → F}
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) : Nonempty (Fin n) := by
  by_contra hne
  have hemp : IsEmpty (Fin n) := not_nonempty_iff.mp hne
  have h0 : (∑ i : Fin n, ρ i) = 0 := Finset.sum_eq_zero (fun i _ => hemp.elim i)
  rw [h0] at hρ_sum
  exact zero_ne_one hρ_sum

private lemma oneVec_ne_zero {n : ℕ} {ρ : Fin n → F}
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) : (fun _ : Fin n => (1 : F)) ≠ 0 := by
  rcases nonempty_fin_of_sum_eq_one hρ_sum with ⟨i₀⟩
  intro h
  have h1 : (1 : F) = 0 := congrFun h i₀
  exact one_ne_zero h1

private lemma rho_ne_zero {n : ℕ} {ρ : Fin n → F}
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) : ρ ≠ 0 := by
  intro h
  rw [h] at hρ_sum
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hρ_sum
  exact zero_ne_one hρ_sum

private lemma ker_mulVecLin_eq_span {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c) :
    LinearMap.ker A.mulVecLin = Submodule.span F {fun _ : Fin n => (1 : F)} := by
  ext u
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext i; simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by ext i; simp⟩

private lemma finrank_ker_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n → F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) :
    Module.finrank F (LinearMap.ker A.mulVecLin) = 1 := by
  rw [ker_mulVecLin_eq_span hker, finrank_span_singleton (oneVec_ne_zero hρ_sum)]

private lemma finrank_range_add_one {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n → F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) :
    Module.finrank F (LinearMap.range A.mulVecLin) + 1 = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [finrank_ker_eq_one hker hρ_sum, Module.finrank_fin_fun] at h
  exact h

private lemma finrank_ker_transpose_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n → F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) :
    Module.finrank F (LinearMap.ker A.transpose.mulVecLin) = 1 := by
  have h1 : Module.finrank F (LinearMap.range A.mulVecLin) + 1 = n :=
    finrank_range_add_one hker hρ_sum
  have h2 := LinearMap.finrank_range_add_finrank_ker A.transpose.mulVecLin
  rw [Module.finrank_fin_fun] at h2
  have htr : Module.finrank F (LinearMap.range A.transpose.mulVecLin) =
      Module.finrank F (LinearMap.range A.mulVecLin) :=
    Matrix.rank_transpose A
  rw [htr] at h2
  omega

private lemma ker_transpose_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n → F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ_ker : A.transpose.mulVec ρ = 0)
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) :
    ∀ ψ, A.transpose.mulVec ψ = 0 ↔ ∃ c : F, ψ = c • ρ := by
  have hle : Submodule.span F {ρ} ≤ LinearMap.ker A.transpose.mulVecLin := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hρ_ker
  have hfr : Module.finrank F (Submodule.span F {ρ}) =
      Module.finrank F (LinearMap.ker A.transpose.mulVecLin) := by
    rw [finrank_span_singleton (rho_ne_zero hρ_sum), finrank_ker_transpose_eq_one hker hρ_sum]
  have heq : Submodule.span F {ρ} = LinearMap.ker A.transpose.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hfr
  intro ψ
  have hmem : ψ ∈ LinearMap.ker A.transpose.mulVecLin ↔ ψ ∈ Submodule.span F {ρ} := by
    rw [heq]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton] at hmem
  constructor
  · intro h
    rcases hmem.mp h with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact hmem.mpr ⟨c, rfl⟩

private lemma fredholm_solvability_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n → F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ_ker : A.transpose.mulVec ρ = 0)
    (hρ_sum : (∑ i : Fin n, ρ i) = 1) :
    ∀ f : Fin n → F, (∃ u, A.mulVec u = f) ↔ (∑ i : Fin n, f i * ρ i) = 0 := by
  let φ : (Fin n → F) →ₗ[F] F :=
    { toFun := fun f => ∑ i : Fin n, f i * ρ i
      map_add' := fun f g => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
    rintro f ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change (∑ i : Fin n, (A.mulVec u) i * ρ i) = 0
    have hcalc : (∑ i : Fin n, (A.mulVec u) i * ρ i) =
        ∑ j : Fin n, u j * (A.transpose.mulVec ρ) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcalc, hρ_ker]
    simp
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine ⟨fun _ => x, ?_⟩
    change (∑ i : Fin n, x * ρ i) = x
    rw [← Finset.mul_sum, hρ_sum, mul_one]
  have hfr_ker_φ : Module.finrank F (LinearMap.ker φ) + 1 = n := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  have hfr_eq : Module.finrank F (LinearMap.range A.mulVecLin) =
      Module.finrank F (LinearMap.ker φ) := by
    have h := finrank_range_add_one hker hρ_sum
    omega
  have heq : LinearMap.range A.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle hfr_eq
  intro f
  have hmem : f ∈ LinearMap.range A.mulVecLin ↔ f ∈ LinearMap.ker φ := by
    rw [heq]
  exact hmem

private lemma fredholm_unique_centered {n : ℕ} {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n → F}
    (hker : ∀ u, A.mulVec u = 0 ↔ ∃ c : F, u = fun _ => c)
    (hρ_ker : A.transpose.mulVec ρ = 0)
    (hρ_sum : (∑ i : Fin n, ρ i) = 1)
    (f : Fin n → F) (hf : (∑ i : Fin n, f i * ρ i) = 0) :
    ∃! u, A.mulVec u = f ∧ (∑ i : Fin n, u i * ρ i) = 0 := by
  rcases (fredholm_solvability_iff hker hρ_ker hρ_sum f).mpr hf with ⟨u, hu⟩
  let c₀ : F := ∑ i : Fin n, u i * ρ i
  let u₀ : Fin n → F := fun i => u i - c₀
  have hA1 : A.mulVec (fun _ : Fin n => c₀) = 0 := (hker _).mpr ⟨c₀, rfl⟩
  have hu₀_eq : A.mulVec u₀ = f := by
    have hsub : u₀ = u - (fun _ : Fin n => c₀) := rfl
    rw [hsub, Matrix.mulVec_sub, hu, hA1, sub_zero]
  have hu₀_sum : (∑ i : Fin n, u₀ i * ρ i) = 0 := by
    have h : (∑ i : Fin n, (u i - c₀) * ρ i) =
        (∑ i : Fin n, u i * ρ i) - c₀ * (∑ i : Fin n, ρ i) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ i : Fin n, (u i - c₀) * ρ i) = 0
    rw [h, hρ_sum, mul_one]
    exact sub_self c₀
  refine ⟨u₀, ⟨hu₀_eq, hu₀_sum⟩, ?_⟩
  rintro v ⟨hv, hv_sum⟩
  have hdiff : A.mulVec (v - u₀) = 0 := by
    rw [Matrix.mulVec_sub, hv, hu₀_eq, sub_self]
  rcases (hker (v - u₀)).mp hdiff with ⟨c, hc⟩
  have hc0 : c = 0 := by
    have hsum : (∑ i : Fin n, (v - u₀) i * ρ i) = 0 := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hv_sum, hu₀_sum, sub_self]
    rw [hc] at hsum
    rw [← Finset.mul_sum, hρ_sum, mul_one] at hsum
    exact hsum
  rw [hc0] at hc
  ext i
  have hi : v i - u₀ i = 0 := congrFun hc i
  exact sub_eq_zero.mp hi

end MatrixFredholm

section NonDivWitness

private lemma nonDivMatrix_ker (u : Fin 3 → ℚ) :
    nonDivMatrix.mulVec u = 0 ↔ ∃ c : ℚ, u = fun _ => c := by
  constructor
  · intro h
    have h0 : -2 * u 0 + 1 * u 1 + 1 * u 2 = 0 := by
      have := congrFun h 0
      simpa [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have h1 : 1 * u 0 + -2 * u 1 + 1 * u 2 = 0 := by
      have := congrFun h 1
      simpa [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    have hu1 : u 1 = u 0 := by linarith
    have hu2 : u 2 = u 0 := by linarith
    refine ⟨u 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hu1
    · exact hu2
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;>
      simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma nonDivMatrix_transpose_rho :
    nonDivMatrix.transpose.mulVec nonDivDensity = 0 := by
  ext i
  fin_cases i <;>
    simp [nonDivMatrix, nonDivDensity, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma nonDivDensity_pos : ∀ i : Fin 3, 0 < nonDivDensity i := by
  intro i
  fin_cases i <;> norm_num [nonDivDensity]

private lemma nonDivDensity_sum : (∑ i : Fin 3, nonDivDensity i) = 1 := by
  simp [nonDivDensity, Fin.sum_univ_three]
  norm_num

private lemma nonDiv_zero_sum_unsolvable :
    ∃ f₁ : Fin 3 → ℚ, (∑ i : Fin 3, f₁ i) = 0 ∧ ¬ ∃ u, nonDivMatrix.mulVec u = f₁ := by
  refine ⟨![1, 1, -2], ?_, ?_⟩
  · simp [Fin.sum_univ_three]
    norm_num
  · intro hsol
    have horth : (∑ i : Fin 3, (![1, 1, -2] : Fin 3 → ℚ) i * nonDivDensity i) = 0 :=
      (fredholm_solvability_iff nonDivMatrix_ker nonDivMatrix_transpose_rho nonDivDensity_sum
        ![1, 1, -2]).mp hsol
    simp [nonDivDensity, Fin.sum_univ_three] at horth
    norm_num at horth

private lemma nonDiv_nonzero_sum_solvable :
    ∃ f₂ : Fin 3 → ℚ, (∑ i : Fin 3, f₂ i) ≠ 0 ∧ ∃ u, nonDivMatrix.mulVec u = f₂ := by
  refine ⟨![1, 1, -1], ?_, ⟨![0, 0, 1], ?_⟩⟩
  · simp [Fin.sum_univ_three]
  · ext i
    fin_cases i <;>
      simp [nonDivMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end NonDivWitness

end OMA.P_mo_209737

theorem OMA.solution : type_of% @OMA.S_mo_209737.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V _ _ _ E ρ hρ_ker hρ_norm
    exact ⟨OMA.P_mo_209737.pairing_necessity E ρ hρ_ker,
           OMA.P_mo_209737.pairing_unique_mod_const E,
           OMA.P_mo_209737.pairing_unique_centered E ρ hρ_norm,
           OMA.P_mo_209737.pairing_divergence_case E⟩
  · intro F _ n A ρ hker hρ_ker hρ_sum
    exact ⟨OMA.P_mo_209737.ker_transpose_iff hker hρ_ker hρ_sum,
           OMA.P_mo_209737.fredholm_solvability_iff hker hρ_ker hρ_sum,
           OMA.P_mo_209737.fredholm_unique_centered hker hρ_ker hρ_sum⟩
  · exact ⟨OMA.P_mo_209737.nonDivMatrix_ker,
           OMA.P_mo_209737.nonDivMatrix_transpose_rho,
           OMA.P_mo_209737.nonDivDensity_pos,
           OMA.P_mo_209737.nonDivDensity_sum,
           OMA.P_mo_209737.nonDiv_zero_sum_unsolvable,
           OMA.P_mo_209737.nonDiv_nonzero_sum_solvable⟩
