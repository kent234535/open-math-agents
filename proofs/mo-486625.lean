import OMAStatements.S_mo_486625

/-!
# Proof for MathOverflow 486625

Suppose `l ≥ 3` and `H ≤ SO(2^l)` is a maximal proper closed subgroup with identity
component `G = tensorSO2Set l`.

1. Every element of `SO(2)` has the form `rotMat θ`, so `G` is the image of `[-π, π]^l`
   under the continuous Kronecker homomorphism `kronHom l`, hence compact and closed.
2. Conjugation by `h ∈ H` maps `connectedComponentIn H 1 = G` to itself, so `H ≤ G.normalizer`;
   `G.normalizer` is closed (intersection of preimages of `G`) and proper (the `π/2`-rotation on
   the 2-plane `Span(e_{000...}, e_{110...})` fails to normalize `J ⊗ I ⊗ ... ⊗ I`).
   Maximality forces `H = G.normalizer`.
3. Define `J_k` (`J` in tensor factor `k`) and `P = ∏_{k=1}^{l-1} (1 + J_0 J_k) / 2`.
   Then `P` and `Q = P * J_0` commute with all of `G`, giving a continuous 1-parameter subgroup
   `C(t) = (1 - P) + cos t • P + sin t • Q` inside `G.normalizer = H` with `C(0) = 1`.
4. Thus `C(π) = 1 - 2•P ∈ connectedComponentIn H 1 = G` satisfies `(C(π))^2 = 1` and
   `trace(C(π)) = 2^l - 4`. Yet any `M = ⊗_k A_k ∈ G` with `M^2 = 1` satisfies
   `∏_k trace(A_k^2) = 2^l` with `|trace(A_k^2)| ≤ 2`, forcing `trace(A_k) ∈ {-2, 0, 2}` and
   hence `trace(M) = 0` or `|trace(M)| = 2^l`, contradicting `l ≥ 3`.
-/

namespace OMA.S_mo_486625_Proof

open Matrix
open OMA.S_mo_486625 (tensorSO2Set)

private abbrev SO (n : Type*) [Fintype n] [DecidableEq n] :=
  Matrix.specialOrthogonalGroup n ℝ

private noncomputable def rotMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private lemma rotMat_zero : rotMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat]

private lemma rotMat_transpose_mul (t : ℝ) : (rotMat t).transpose * rotMat t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply]
  · linarith [Real.cos_sq_add_sin_sq t]
  · ring
  · ring
  · linarith [Real.cos_sq_add_sin_sq t]

private lemma rotMat_mul_transpose (t : ℝ) : rotMat t * (rotMat t).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply]
  · linarith [Real.cos_sq_add_sin_sq t]
  · ring
  · ring
  · linarith [Real.cos_sq_add_sin_sq t]

private lemma rotMat_det (t : ℝ) : (rotMat t).det = 1 := by
  simp [rotMat, Matrix.det_fin_two]
  linarith [Real.cos_sq_add_sin_sq t]

private lemma mem_SO {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (h1 : M * M.transpose = 1) (h2 : M.transpose * M = 1) (hdet : M.det = 1) :
    M ∈ SO n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using h2
  · simpa [Matrix.star_eq_conjTranspose] using h1
  · exact hdet

private lemma orth_mul_self_of_transpose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hmul : M.transpose * M = 1) : M * M.transpose = 1 := by
  have hsq : M.det ^ 2 = 1 := by
    calc
      M.det ^ 2 = M.transpose.det * M.det := by rw [sq, Matrix.det_transpose]
      _ = (M.transpose * M).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hmul, Matrix.det_one]
  have hu : IsUnit M.det :=
    (sq_eq_one_iff.mp hsq).elim (fun h => h.symm ▸ isUnit_one)
      (fun h => by rw [h]; exact isUnit_one.neg)
  have hir : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  calc
    M * M.transpose = M * (M.transpose * (M * M⁻¹)) := by rw [hir, Matrix.mul_one]
    _ = M * ((M.transpose * M) * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hmul, Matrix.one_mul, hir]

private lemma SO_mul_inv {n : Type*} [Fintype n] [DecidableEq n] (M : SO n) :
    (M : Matrix n n ℝ) * ((M⁻¹ : SO n) : Matrix n n ℝ) = 1 :=
  congrArg Subtype.val (mul_inv_cancel M)

private lemma SO_inv_mul {n : Type*} [Fintype n] [DecidableEq n] (M : SO n) :
    ((M⁻¹ : SO n) : Matrix n n ℝ) * (M : Matrix n n ℝ) = 1 :=
  congrArg Subtype.val (inv_mul_cancel M)

private noncomputable def rotSO2 (t : ℝ) : SO (Fin 2) :=
  ⟨rotMat t, mem_SO (rotMat_mul_transpose t) (rotMat_transpose_mul t) (rotMat_det t)⟩

private lemma continuous_rotMat : Continuous rotMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact Real.continuous_sin
  · exact Real.continuous_cos

private lemma continuous_rotSO2 : Continuous rotSO2 :=
  Continuous.subtype_mk continuous_rotMat _

private lemma so2_entries (A : SO (Fin 2)) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := A
    M 1 1 = M 0 0 ∧ M 0 1 = -M 1 0 ∧ M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
  intro M
  have horth : M.transpose * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using A.2.1.1
  have hdet : M.det = 1 := A.2.2
  have h00 : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 0) horth
    simpa [Matrix.mul_apply, sq] using this
  have h11 : M 0 1 ^ 2 + M 1 1 ^ 2 = 1 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 1 1) horth
    simpa [Matrix.mul_apply, sq] using this
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hsum : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 0 := by
    nlinarith
  have h1 : M 0 0 - M 1 1 = 0 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  have h2 : M 0 1 + M 1 0 = 0 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  exact ⟨by linarith, by linarith, h00⟩

private lemma so2_eq_rotMat (A : SO (Fin 2)) :
    ∃ t ∈ Set.Icc (-Real.pi) Real.pi, (A : Matrix (Fin 2) (Fin 2) ℝ) = rotMat t := by
  obtain ⟨h11, h01, hnorm⟩ := so2_entries A
  let a : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let c : ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg c]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg c]
  let θ : ℝ := if 0 ≤ c then Real.arccos a else -Real.arccos a
  have hθ_mem : θ ∈ Set.Icc (-Real.pi) Real.pi := by
    have h0 := Real.arccos_nonneg a
    have hpi := Real.arccos_le_pi a
    by_cases hc : 0 ≤ c
    · simp only [θ, hc, ↓reduceIte]
      exact ⟨by linarith [Real.pi_pos], hpi⟩
    · simp only [θ, hc, ↓reduceIte]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcos : Real.cos θ = a := by
    by_cases hc : 0 ≤ c <;> simp [θ, hc, Real.cos_arccos ha1 ha2]
  have hsin_abs : Real.sin (Real.arccos a) = |c| := by
    rw [Real.sin_arccos]
    have hsub : 1 - a ^ 2 = c ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq_eq_abs]
  have hsin : Real.sin θ = c := by
    by_cases hc : 0 ≤ c
    · simp only [θ, hc, ↓reduceIte, hsin_abs, abs_of_nonneg hc]
    · simp only [θ, hc, ↓reduceIte, Real.sin_neg, hsin_abs, abs_of_neg (not_le.mp hc), neg_neg]
  refine ⟨θ, hθ_mem, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, h11, h01, hcos, hsin, a, c]

private lemma orth_path_det_one {n : Type*} [Fintype n] [DecidableEq n]
    (γ : ℝ → Matrix n n ℝ) (hγ_cont : Continuous γ)
    (hγ_orth : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).transpose * γ s = 1)
    (hγ0 : (γ 0).det = 1) :
    (γ 1).det = 1 := by
  let f : ℝ → ℝ := fun s => (γ s).det
  have hf_cont : Continuous f := hγ_cont.matrix_det
  have hf_sq : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ^ 2 = 1 := by
    intro s hs
    calc
      f s ^ 2 = (γ s).det * (γ s).det := sq _
      _ = (γ s).transpose.det * (γ s).det := by rw [Matrix.det_transpose]
      _ = ((γ s).transpose * γ s).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix n n ℝ).det := by rw [hγ_orth s hs]
      _ = 1 := Matrix.det_one
  by_contra hne
  have h1 : f 1 = -1 := by
    have hsq := hf_sq 1 ⟨zero_le_one, le_rfl⟩
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h hne
    · exact h
  have hivt : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
    rw [h1]
    change (0 : ℝ) ∈ Set.Icc (-1) ((γ 0).det)
    rw [hγ0]
    norm_num
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hivt
  have hsq := hf_sq s hs
  rw [hs0] at hsq
  norm_num at hsq

private def kronMat {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  Matrix.of fun i j => ∏ k : Fin l, A k (i k) (j k)

private lemma kronMat_one {l : ℕ} : kronMat (fun _ : Fin l => (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [kronMat]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    simp only [kronMat, Matrix.of_apply, Matrix.one_apply, hij, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma kronMat_mul {l : ℕ} (A B : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    kronMat (fun k => A k * B k) = kronMat A * kronMat B := by
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.mul_apply]
  have h1 : (∏ k : Fin l, ∑ m : Fin 2, A k (i k) m * B k m (j k)) =
      ∑ p : Fin l → Fin 2, ∏ k : Fin l, (A k (i k) (p k) * B k (p k) (j k)) :=
    Fintype.prod_sum fun k m => A k (i k) m * B k m (j k)
  rw [h1]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma kronMat_transpose {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (kronMat A).transpose = kronMat (fun k => (A k).transpose) := by
  ext i j
  simp [kronMat]

private lemma kronMat_trace {l : ℕ} (A : Fin l → Matrix (Fin 2) (Fin 2) ℝ) :
    (kronMat A).trace = ∏ k : Fin l, (A k).trace := by
  simp only [Matrix.trace, Matrix.diag, kronMat, Matrix.of_apply]
  exact (Fintype.prod_sum fun k m => A k m m).symm

private lemma continuous_kronMat {l : ℕ} :
    Continuous (kronMat : (Fin l → Matrix (Fin 2) (Fin 2) ℝ) →
      Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun A : Fin l → Matrix (Fin 2) (Fin 2) ℝ => ∏ k : Fin l, A k (i k) (j k)
  refine continuous_finsetProd _ fun k _ => ?_
  exact ((continuous_apply (j k)).comp ((continuous_apply (i k)).comp (continuous_apply k)))

private lemma kronMat_mem_SO {l : ℕ} (A : Fin l → SO (Fin 2)) :
    kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) ∈ SO (Fin l → Fin 2) := by
  have horth :
      kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) *
        (kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ))).transpose = 1 := by
    rw [kronMat_transpose, ← kronMat_mul]
    convert kronMat_one (l := l) using 2
    ext k i j
    have hk : (A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ).transpose = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (A k).2.1.2
    exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N i j) hk
  have horth' :
      (kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ))).transpose *
        kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    rw [kronMat_transpose, ← kronMat_mul]
    convert kronMat_one (l := l) using 2
    ext k i j
    have hk : (A k : Matrix (Fin 2) (Fin 2) ℝ).transpose * (A k : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (A k).2.1.1
    exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N i j) hk
  choose θ _ hθ using fun k => so2_eq_rotMat (A k)
  let γ : ℝ → Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
    fun s => kronMat (fun k => rotMat (s * θ k))
  have hγ_cont : Continuous γ := by
    refine continuous_kronMat.comp ?_
    refine continuous_pi fun k => continuous_rotMat.comp (continuous_id.mul continuous_const)
  have hγ_orth : ∀ s ∈ Set.Icc (0 : ℝ) 1, (γ s).transpose * γ s = 1 := by
    intro s _
    dsimp [γ]
    rw [kronMat_transpose, ← kronMat_mul]
    convert kronMat_one (l := l) using 2
    ext k i j
    exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N i j) (rotMat_transpose_mul (s * θ k))
  have hγ0 : (γ 0).det = 1 := by
    dsimp [γ]
    have h0 : (fun k : Fin l => rotMat (0 * θ k)) = fun _ => 1 := by
      ext k i j
      rw [zero_mul, rotMat_zero]
    rw [h0, kronMat_one, Matrix.det_one]
  have hγ1 : (γ 1).det = 1 := orth_path_det_one γ hγ_cont hγ_orth hγ0
  have hA1 : kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) = γ 1 := by
    dsimp [γ]
    congr 1
    ext k i j
    rw [one_mul, ← hθ k]
  refine mem_SO horth horth' ?_
  rw [hA1, hγ1]

private noncomputable def kronHom (l : ℕ) : (Fin l → SO (Fin 2)) →* SO (Fin l → Fin 2) where
  toFun A := ⟨kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)), kronMat_mem_SO A⟩
  map_one' := by
    apply Subtype.ext
    exact kronMat_one
  map_mul' A B := by
    apply Subtype.ext
    exact kronMat_mul _ _

private lemma kronHom_range (l : ℕ) :
    ((kronHom l).range : Set (SO (Fin l → Fin 2))) = tensorSO2Set l := by
  ext M
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A, rfl⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, Subtype.ext hA.symm⟩

private lemma tensorSO2Set_isClosed (l : ℕ) :
    IsClosed (tensorSO2Set l) := by
  let box : Set (Fin l → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  let φ : (Fin l → ℝ) → SO (Fin l → Fin 2) := fun θ => kronHom l (fun k => rotSO2 (θ k))
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_kronMat.comp ?_) _
    refine continuous_pi fun k => continuous_rotMat.comp (continuous_apply k)
  have himg : φ '' box = tensorSO2Set l := by
    ext M
    constructor
    · rintro ⟨θ, _, rfl⟩
      exact ⟨fun k => rotSO2 (θ k), rfl⟩
    · rintro ⟨A, hA⟩
      choose θ hθ_mem hθ_eq using fun k => so2_eq_rotMat (A k)
      refine ⟨θ, fun k _ => hθ_mem k, Subtype.ext ?_⟩
      change kronMat (fun k => rotMat (θ k)) = (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ)
      rw [hA]
      congr 1
      ext k i j
      exact congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N i j) (hθ_eq k).symm
  rw [← himg]
  exact (hbox.image hφ_cont).isClosed

private lemma normalizer_isClosed (l : ℕ) :
    IsClosed ((Subgroup.normalizer ((kronHom l).range : Set (SO (Fin l → Fin 2))) :
      Subgroup (SO (Fin l → Fin 2))) : Set (SO (Fin l → Fin 2))) := by
  have heq : ((Subgroup.normalizer ((kronHom l).range : Set (SO (Fin l → Fin 2))) :
      Subgroup (SO (Fin l → Fin 2))) : Set (SO (Fin l → Fin 2))) =
      ⋂ g ∈ tensorSO2Set l,
        { M : SO (Fin l → Fin 2) | M * g * M⁻¹ ∈ tensorSO2Set l } ∩
        { M : SO (Fin l → Fin 2) | M⁻¹ * g * M ∈ tensorSO2Set l } := by
    ext M
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, ← kronHom_range l,
      SetLike.mem_coe]
    constructor
    · intro h g hg
      refine ⟨(h g).mp hg, ?_⟩
      have : M * (M⁻¹ * g * M) * M⁻¹ = g := by group
      exact (h (M⁻¹ * g * M)).mpr (by simpa [this] using hg)
    · intro h g
      constructor
      · intro hg
        exact (h g hg).1
      · intro hMg
        have h1 := (h (M * g * M⁻¹) hMg).2
        have h2 : M⁻¹ * (M * g * M⁻¹) * M = g := by group
        simpa [h2] using h1
  have hinv_cont : Continuous (fun M : SO (Fin l → Fin 2) => M⁻¹) := by
    rw [continuous_induced_rng]
    have heq_t : (fun M : SO (Fin l → Fin 2) => ((M⁻¹ : SO (Fin l → Fin 2)) :
        Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ)) =
        fun M : SO (Fin l → Fin 2) =>
          (Subtype.val M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ).transpose := by
      funext M
      have hleft : (Subtype.val M).transpose * (Subtype.val M) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using M.2.1.1
      have hmul : (Subtype.val M) * Subtype.val M⁻¹ = 1 := SO_mul_inv M
      calc
        ((M⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ)
            = ((Subtype.val M).transpose * (Subtype.val M)) *
                ((M⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) := by
              rw [hleft, Matrix.one_mul]
        _ = (Subtype.val M).transpose * ((Subtype.val M) *
              ((M⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ)) := Matrix.mul_assoc _ _ _
        _ = (Subtype.val M).transpose := by rw [hmul, Matrix.mul_one]
    change Continuous (fun M : SO (Fin l → Fin 2) => ((M⁻¹ : SO (Fin l → Fin 2)) :
      Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ))
    rw [heq_t]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  rw [heq]
  refine isClosed_biInter fun g _ => ?_
  have hclosed := tensorSO2Set_isClosed l
  refine IsClosed.inter ?_ ?_
  · exact hclosed.preimage ((continuous_id.mul continuous_const).mul hinv_cont)
  · exact hclosed.preimage ((hinv_cont.mul continuous_const).mul continuous_id)

private noncomputable def jMat : Matrix (Fin 2) (Fin 2) ℝ := rotMat (Real.pi / 2)

private lemma jMat_eq : jMat = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jMat, rotMat]

private noncomputable def jSO2 : SO (Fin 2) := rotSO2 (Real.pi / 2)

private lemma planeRot_mem_SO {l : ℕ} (u₀ u₁ : Fin l → Fin 2) (hne : u₀ ≠ u₁) :
    let E : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
      Matrix.of fun i j =>
        if i = u₀ ∧ j = u₀ then 0
        else if i = u₀ ∧ j = u₁ then -1
        else if i = u₁ ∧ j = u₀ then 1
        else if i = u₁ ∧ j = u₁ then 0
        else if i = j then 1 else 0
    E ∈ SO (Fin l → Fin 2) := by
  intro E
  let E_t : ℝ → Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ := fun t =>
    Matrix.of fun i j =>
      if i = u₀ ∧ j = u₀ then Real.cos t
      else if i = u₀ ∧ j = u₁ then -Real.sin t
      else if i = u₁ ∧ j = u₀ then Real.sin t
      else if i = u₁ ∧ j = u₁ then Real.cos t
      else if i = j then 1 else 0
  have hE_orth : ∀ t : ℝ, (E_t t).transpose * E_t t = 1 := by
    intro t
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, E_t, Matrix.of_apply]
    have hsum2 : ∀ f : (Fin l → Fin 2) → ℝ,
        (∀ k, k ≠ u₀ → k ≠ u₁ → f k = 0) → ∑ k, f k = f u₀ + f u₁ := by
      intro f hf
      rw [Finset.sum_eq_add u₀ u₁ hne]
      · intro k _ hk01
        exact hf k hk01.1 hk01.2
      · intro h; exact absurd (Finset.mem_univ u₀) h
      · intro h; exact absurd (Finset.mem_univ u₁) h
    by_cases hi0 : i = u₀
    · rw [hsum2 _ (fun k hk0 hk1 => by simp [hi0, hk0, hk1])]
      by_cases hj0 : j = u₀
      · simp [hi0, hj0, hne, hne.symm]; linarith [Real.cos_sq_add_sin_sq t]
      · by_cases hj1 : j = u₁
        · simp [hi0, hj1, hne, hne.symm]; ring
        · simp [hi0, hj0, hj1, hne, hne.symm, ne_comm.mp hj0, ne_comm.mp hj1]
    · by_cases hi1 : i = u₁
      · rw [hsum2 _ (fun k hk0 hk1 => by simp [hi1, hk0, hk1])]
        by_cases hj0 : j = u₀
        · simp [hi1, hj0, hne, hne.symm]; ring
        · by_cases hj1 : j = u₁
          · simp [hi1, hj1, hne.symm]; linarith [Real.cos_sq_add_sin_sq t]
          · simp [hi1, hj0, hj1, hne, hne.symm, ne_comm.mp hj0, ne_comm.mp hj1]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · rw [← hij]; simp [hi0, hi1]
          · simp [hi0, hi1, hij]
        · intro k _ hki
          by_cases hk0 : k = u₀ <;> by_cases hk1 : k = u₁ <;>
            simp [hi0, hi1, hk0, hk1, hki, ne_comm.mp hi0, ne_comm.mp hi1]
        · intro hmi; exact absurd (Finset.mem_univ i) hmi
  have hE_eq1 : E = E_t (Real.pi / 2) := by
    ext i j
    simp [E, E_t]
  have hE_mul : E.transpose * E = 1 := by
    rw [hE_eq1]
    exact hE_orth (Real.pi / 2)
  have hE_orth_mul : E * E.transpose = 1 := orth_mul_self_of_transpose_mul hE_mul
  have hcont : Continuous (fun s : ℝ => E_t (s * (Real.pi / 2))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    dsimp [E_t]
    split_ifs <;> fun_prop
  have hdet0 : (E_t (0 * (Real.pi / 2))).det = 1 := by
    have h0 : E_t (0 * (Real.pi / 2)) = 1 := by
      ext i j
      simp only [E_t, Matrix.of_apply, zero_mul, Real.cos_zero, Real.sin_zero, neg_zero,
        Matrix.one_apply]
      by_cases hi0 : i = u₀ <;> by_cases hi1 : i = u₁ <;>
        by_cases hj0 : j = u₀ <;> by_cases hj1 : j = u₁ <;>
        simp_all [hne.symm]
    rw [h0, Matrix.det_one]
  have hdet1 : (E_t (1 * (Real.pi / 2))).det = 1 :=
    orth_path_det_one (fun s => E_t (s * (Real.pi / 2))) hcont
      (fun s _ => hE_orth (s * (Real.pi / 2))) hdet0
  have hE_eq : E = E_t (1 * (Real.pi / 2)) := by
    ext i j
    simp [E, E_t]
  refine mem_SO hE_orth_mul hE_mul ?_
  rw [hE_eq, hdet1]

private lemma normalizer_ne_top {l : ℕ} (hl : 3 ≤ l) :
    Subgroup.normalizer ((kronHom l).range : Set (SO (Fin l → Fin 2))) ≠ ⊤ := by
  let k₀ : Fin l := ⟨0, by omega⟩
  let k₁ : Fin l := ⟨1, by omega⟩
  let k₂ : Fin l := ⟨2, by omega⟩
  let u₀ : Fin l → Fin 2 := fun _ => 0
  let u₁ : Fin l → Fin 2 := fun k => if k.val < 2 then 1 else 0
  have hu_ne : u₀ ≠ u₁ := by
    intro h
    have := congrFun h k₀
    simp [u₀, u₁, k₀] at this
  let E_mat : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
    Matrix.of fun i j =>
      if i = u₀ ∧ j = u₀ then 0
      else if i = u₀ ∧ j = u₁ then -1
      else if i = u₁ ∧ j = u₀ then 1
      else if i = u₁ ∧ j = u₁ then 0
      else if i = j then 1 else 0
  let E : SO (Fin l → Fin 2) := ⟨E_mat, planeRot_mem_SO u₀ u₁ hu_ne⟩
  intro htop
  have hE_mem : E ∈ Subgroup.normalizer ((kronHom l).range : Set (SO (Fin l → Fin 2))) :=
    htop ▸ Subgroup.mem_top E
  let g₀ : SO (Fin l → Fin 2) := kronHom l (fun k => if k = k₀ then jSO2 else 1)
  have hg₀_mem : g₀ ∈ ((kronHom l).range : Set (SO (Fin l → Fin 2))) := ⟨_, rfl⟩
  have hconj : E * g₀ * E⁻¹ ∈ ((kronHom l).range : Set (SO (Fin l → Fin 2))) :=
    (Subgroup.mem_normalizer_iff.mp hE_mem g₀).mp hg₀_mem
  rw [kronHom_range l] at hconj
  rcases hconj with ⟨A, hA⟩
  have hEinv : ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
      E_mat.transpose := by
    have hmul : E_mat * ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) = 1 := SO_mul_inv E
    have hleft : E_mat.transpose * E_mat = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using E.2.1.1
    calc
      ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ)
          = (E_mat.transpose * E_mat) * ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) := by
            rw [hleft, Matrix.one_mul]
      _ = E_mat.transpose * (E_mat * ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ)) := by
            rw [Matrix.mul_assoc]
      _ = E_mat.transpose := by rw [hmul, Matrix.mul_one]
  let a : Fin l → Fin 2 := fun k => if k = k₀ then 1 else 0
  let b : Fin l → Fin 2 := fun k => if k = k₂ then 1 else 0
  let c : Fin l → Fin 2 := fun k => if k = k₀ ∨ k = k₂ then 1 else 0
  have ha0 : a ≠ u₀ := fun h => by have := congrFun h k₀; simp [a, u₀] at this
  have ha1 : a ≠ u₁ := fun h => by
    have := congrFun h k₁
    have h10 : k₁ ≠ k₀ := fun hk => by have := congrArg Fin.val hk; simp [k₀, k₁] at this
    simp [a, u₁, k₁, h10] at this
  have hb0 : b ≠ u₀ := fun h => by have := congrFun h k₂; simp [b, u₀] at this
  have hb1 : b ≠ u₁ := fun h => by have := congrFun h k₂; simp [b, u₁, k₂] at this
  have hc0 : c ≠ u₀ := fun h => by have := congrFun h k₂; simp [c, u₀] at this
  have hc1 : c ≠ u₁ := fun h => by have := congrFun h k₂; simp [c, u₁, k₂] at this
  have hg₀_mat : (g₀ : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
      Matrix.of fun i j => ∏ k : Fin l,
        (if k = k₀ then jMat (i k) (j k) else (1 : Matrix (Fin 2) (Fin 2) ℝ) (i k) (j k)) := by
    change kronMat _ = _
    ext i j
    simp only [kronMat, Matrix.of_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> rfl
  have hM_u1_a : ((E * g₀ * E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) u₁ a = -1 := by
    have hmat : ((E * g₀ * E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) =
        E_mat * (g₀ : Matrix _ _ ℝ) * E_mat.transpose := by
      change E_mat * (g₀ : Matrix _ _ ℝ) * ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) = _
      rw [hEinv]
    rw [hmat]
    simp only [Matrix.mul_apply]
    have hcol_a : ∀ j : Fin l → Fin 2, E_mat.transpose j a = if j = a then 1 else 0 := by
      intro j
      simp [E_mat, Matrix.transpose_apply, ha0, ha1, eq_comm]
    have hrow_u1 : ∀ i : Fin l → Fin 2, E_mat u₁ i = if i = u₀ then 1 else 0 := by
      intro i
      by_cases hi0 : i = u₀
      · simp [E_mat, hi0, hu_ne.symm]
      · by_cases hi1 : i = u₁
        · simp [E_mat, hi1, hu_ne.symm]
        · simp [E_mat, hi0, hi1, ne_comm.mp hi1]
    simp_rw [hcol_a, hrow_u1]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hg₀_mat]
    simp only [Matrix.of_apply]
    rw [Finset.prod_eq_single k₀]
    · simp [u₀, a, jMat_eq]
    · intro k _ hk
      rw [if_neg hk]
      simp [u₀, a, hk, Matrix.one_apply]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  have hM_c_b : ((E * g₀ * E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) c b = 1 := by
    have hmat : ((E * g₀ * E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) =
        E_mat * (g₀ : Matrix _ _ ℝ) * E_mat.transpose := by
      change E_mat * (g₀ : Matrix _ _ ℝ) * ((E⁻¹ : SO (Fin l → Fin 2)) : Matrix _ _ ℝ) = _
      rw [hEinv]
    rw [hmat]
    simp only [Matrix.mul_apply]
    have hcol_b : ∀ j : Fin l → Fin 2, E_mat.transpose j b = if j = b then 1 else 0 := by
      intro j
      simp [E_mat, Matrix.transpose_apply, hb0, hb1, eq_comm]
    have hrow_c : ∀ i : Fin l → Fin 2, E_mat c i = if i = c then 1 else 0 := by
      intro i
      simp [E_mat, hc0, hc1, eq_comm]
    simp_rw [hcol_b, hrow_c]
    simp only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hg₀_mat]
    simp only [Matrix.of_apply]
    have h02 : k₀ ≠ k₂ := fun h => by have := congrArg Fin.val h; simp [k₀, k₂] at this
    rw [Finset.prod_eq_single k₀]
    · simp [c, b, jMat_eq, h02]
    · intro k _ hk
      rw [if_neg hk]
      by_cases hk2 : k = k₂ <;> simp [hk, hk2, c, b, Matrix.one_apply]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  have hA_bound : ∀ k : Fin l, ∀ x y : Fin 2,
      |(A k : Matrix (Fin 2) (Fin 2) ℝ) x y| ≤ 1 := by
    intro k x y
    obtain ⟨h11, h01, hnorm⟩ := so2_entries (A k)
    have hle : ((A k : Matrix (Fin 2) (Fin 2) ℝ) x y) ^ 2 ≤ 1 ^ 2 := by
      fin_cases x <;> fin_cases y <;> dsimp
      · nlinarith [sq_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
      · rw [h01, neg_sq]; nlinarith [sq_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
      · nlinarith [sq_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
      · rw [h11]; nlinarith [sq_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hle (by norm_num))
  have h11_abs : |(A k₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 1| = 1 := by
    have hprod_eq := congrArg (fun N : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ => N u₁ a) hA
    rw [hM_u1_a] at hprod_eq
    simp only [Matrix.of_apply] at hprod_eq
    have hprod_abs : ∏ k : Fin l, |(A k : Matrix (Fin 2) (Fin 2) ℝ) (u₁ k) (a k)| = 1 := by
      rw [← Finset.abs_prod, ← hprod_eq]
      norm_num
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)] at hprod_abs
    have hrest_le : ∏ k ∈ Finset.univ.erase k₀,
        |(A k : Matrix (Fin 2) (Fin 2) ℝ) (u₁ k) (a k)| ≤ 1 := by
      refine Finset.prod_le_one (fun k _ => abs_nonneg _) (fun k _ => hA_bound k _ _)
    have hk0_le := hA_bound k₀ (u₁ k₀) (a k₀)
    have hk0_ge : 1 ≤ |(A k₀ : Matrix (Fin 2) (Fin 2) ℝ) (u₁ k₀) (a k₀)| := by
      nlinarith [abs_nonneg ((A k₀ : Matrix (Fin 2) (Fin 2) ℝ) (u₁ k₀) (a k₀)),
        Finset.prod_nonneg (fun k (_ : k ∈ Finset.univ.erase k₀) =>
          abs_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) (u₁ k) (a k)))]
    have heq1 : |(A k₀ : Matrix (Fin 2) (Fin 2) ℝ) (u₁ k₀) (a k₀)| = 1 := le_antisymm hk0_le hk0_ge
    simpa [u₁, a, k₀] using heq1
  have h10_zero : (A k₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
    obtain ⟨h11, _, hnorm⟩ := so2_entries (A k₀)
    have hsq1 : ((A k₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 = 1 := by
      rw [← sq_abs, h11_abs, one_pow]
    rw [h11] at hsq1
    nlinarith [sq_nonneg ((A k₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
  have h10_ne : (A k₀ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ≠ 0 := by
    have hprod_eq := congrArg (fun N : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ => N c b) hA
    rw [hM_c_b] at hprod_eq
    simp only [Matrix.of_apply] at hprod_eq
    have hne0 := Finset.prod_ne_zero_iff.mp (by rw [← hprod_eq]; norm_num) k₀ (Finset.mem_univ k₀)
    have hc0' : c k₀ = 1 := by simp [c]
    have hb0' : b k₀ = 0 := by
      have h02 : k₀ ≠ k₂ := fun h => by have := congrArg Fin.val h; simp [k₀, k₂] at this
      simp [b, h02]
    simpa [hc0', hb0'] using hne0
  exact h10_ne h10_zero

private noncomputable def jLift {l : ℕ} (k : Fin l) :
    Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  kronMat (fun m => if m = k then jMat else 1)

private lemma jLift_sq {l : ℕ} (k : Fin l) : jLift k * jLift k = -1 := by
  dsimp [jLift]
  rw [← kronMat_mul]
  have hsq : jMat * jMat = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jMat_eq, Matrix.mul_apply]
  have hmat : (fun m : Fin l => (if m = k then jMat else 1) * (if m = k then jMat else 1)) =
      fun m => if m = k then -1 else 1 := by
    ext m i j
    by_cases hm : m = k <;> simp [hm, hsq]
  rw [hmat]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [kronMat, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply, ↓reduceIte]
    rw [Finset.prod_eq_single k]
    · simp
    · intro m _ hm; simp [hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · obtain ⟨m, hm⟩ := Function.ne_iff.mp hij
    simp only [kronMat, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply, hij, ↓reduceIte,
      neg_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    by_cases hmk : m = k
    · have hm' : i k ≠ j k := hmk ▸ hm
      simp [hmk, hm']
    · simp [hmk, hm]

private lemma jLift_transpose {l : ℕ} (k : Fin l) : (jLift k).transpose = -jLift k := by
  dsimp [jLift]
  rw [kronMat_transpose]
  have hjt : jMat.transpose = -jMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jMat_eq]
  ext i j
  simp only [kronMat, Matrix.of_apply, Matrix.neg_apply]
  rw [← neg_eq_iff_eq_neg]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [↓reduceIte, hjt, Matrix.neg_apply, neg_mul, neg_neg]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  have hmk : m ≠ k := Finset.ne_of_mem_erase hm
  simp [hmk, Matrix.one_apply, eq_comm]

private lemma jLift_comm {l : ℕ} (k m : Fin l) : jLift k * jLift m = jLift m * jLift k := by
  dsimp [jLift]
  rw [← kronMat_mul, ← kronMat_mul]
  congr 1
  ext r i j
  by_cases hrk : r = k <;> by_cases hrm : r = m <;> simp [hrk, hrm]

private lemma jLift_comm_kronSO {l : ℕ} (k : Fin l) (A : Fin l → SO (Fin 2)) :
    jLift k * kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) =
      kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * jLift k := by
  dsimp [jLift]
  rw [← kronMat_mul, ← kronMat_mul]
  congr 1
  ext m i j
  by_cases hm : m = k
  · simp only [hm, ↓reduceIte]
    obtain ⟨h11, h01, _⟩ := so2_entries (A k)
    have hjc : jMat * (A k : Matrix (Fin 2) (Fin 2) ℝ) =
        (A k : Matrix (Fin 2) (Fin 2) ℝ) * jMat := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [jMat_eq, Matrix.mul_apply, h11, h01]
    rw [hjc]
  · rw [if_neg hm, Matrix.one_mul, Matrix.mul_one]

private lemma jLift_diag_zero {l : ℕ} (k : Fin l) {i j : Fin l → Fin 2} (h : i k = j k) :
    jLift k i j = 0 := by
  dsimp [jLift, kronMat]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [if_pos rfl, h, jMat_eq]
  have hx : (j k).val = 0 ∨ (j k).val = 1 := by omega
  rcases hx with hx | hx
  · rw [show j k = 0 from Fin.ext hx]; simp
  · rw [show j k = 1 from Fin.ext hx]; simp

private noncomputable def pStep {l : ℕ} (hl : 1 ≤ l) (k : Fin l) :
    Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + jLift ⟨0, hl⟩ * jLift k)

private noncomputable def pPrefix (l : ℕ) (hl : 1 ≤ l) :
    ℕ → Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ
  | 0 => 1
  | r + 1 => if _hr : r + 1 < l then pPrefix l hl r * pStep hl ⟨r + 1, _hr⟩ else pPrefix l hl r

private lemma pStep_props {l : ℕ} (hl : 1 ≤ l) (k : Fin l) :
    (pStep hl k).transpose = pStep hl k ∧
    pStep hl k * pStep hl k = pStep hl k ∧
    (∀ m : Fin l, pStep hl k * jLift m = jLift m * pStep hl k) ∧
    (∀ A : Fin l → SO (Fin 2),
      pStep hl k * kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) =
        kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * pStep hl k) := by
  let j0 := jLift ⟨0, hl⟩
  have hsq : (j0 * jLift k) * (j0 * jLift k) = 1 := by
    calc
      (j0 * jLift k) * (j0 * jLift k)
          = j0 * (jLift k * j0) * jLift k := by simp only [Matrix.mul_assoc]
      _ = j0 * (j0 * jLift k) * jLift k := by
            congr 2
            exact jLift_comm k ⟨0, hl⟩
      _ = (j0 * j0) * (jLift k * jLift k) := by simp only [Matrix.mul_assoc]
      _ = (-1) * (-1) := by rw [jLift_sq, jLift_sq]
      _ = 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsymm : (jLift ⟨0, hl⟩ * jLift k).transpose = jLift ⟨0, hl⟩ * jLift k := by
      rw [Matrix.transpose_mul, jLift_transpose, jLift_transpose, neg_mul_neg, jLift_comm]
    ext i j
    simp only [pStep, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul, eq_comm]
    rw [← Matrix.transpose_apply (jLift ⟨0, hl⟩ * jLift k) i j, hsymm]
  · dsimp [pStep]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hsq]
    ext i j
    simp
    ring
  · intro m
    dsimp [pStep]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    congr 2
    calc
      (j0 * jLift k) * jLift m = j0 * (jLift k * jLift m) := Matrix.mul_assoc _ _ _
      _ = j0 * (jLift m * jLift k) := by rw [jLift_comm]
      _ = (j0 * jLift m) * jLift k := (Matrix.mul_assoc _ _ _).symm
      _ = (jLift m * j0) * jLift k := by rw [jLift_comm]
      _ = jLift m * (j0 * jLift k) := Matrix.mul_assoc _ _ _
  · intro A
    dsimp [pStep]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    congr 2
    calc
      (j0 * jLift k) * kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ))
          = j0 * (jLift k * kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ))) :=
            Matrix.mul_assoc _ _ _
      _ = j0 * (kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * jLift k) := by
            rw [jLift_comm_kronSO]
      _ = (j0 * kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ))) * jLift k :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * j0) * jLift k := by
            rw [jLift_comm_kronSO]
      _ = kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * (j0 * jLift k) :=
            Matrix.mul_assoc _ _ _

private lemma pPrefix_props (l : ℕ) (hl : 1 ≤ l) : ∀ r : ℕ,
    (pPrefix l hl r).transpose = pPrefix l hl r ∧
    pPrefix l hl r * pPrefix l hl r = pPrefix l hl r ∧
    (∀ m : Fin l, pPrefix l hl r * jLift m = jLift m * pPrefix l hl r) ∧
    (∀ A : Fin l → SO (Fin 2),
      pPrefix l hl r * kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) =
        kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * pPrefix l hl r) := by
  intro r
  induction r with
  | zero =>
      simp [pPrefix]
  | succ r ih =>
      rcases ih with ⟨ht, hsq, hj, hk⟩
      by_cases hr : r + 1 < l
      · simp only [pPrefix, hr, ↓reduceDIte]
        obtain ⟨hst, hssq, hsj, hsk⟩ := pStep_props hl ⟨r + 1, hr⟩
        have hp_comm : pPrefix l hl r * pStep hl ⟨r + 1, hr⟩ =
            pStep hl ⟨r + 1, hr⟩ * pPrefix l hl r := by
          dsimp [pStep]
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            Matrix.one_mul]
          congr 2
          calc
            pPrefix l hl r * (jLift ⟨0, hl⟩ * jLift ⟨r + 1, hr⟩)
                = (pPrefix l hl r * jLift ⟨0, hl⟩) * jLift ⟨r + 1, hr⟩ := (Matrix.mul_assoc _ _ _).symm
            _ = (jLift ⟨0, hl⟩ * pPrefix l hl r) * jLift ⟨r + 1, hr⟩ := by rw [hj]
            _ = jLift ⟨0, hl⟩ * (pPrefix l hl r * jLift ⟨r + 1, hr⟩) := Matrix.mul_assoc _ _ _
            _ = jLift ⟨0, hl⟩ * (jLift ⟨r + 1, hr⟩ * pPrefix l hl r) := by rw [hj]
            _ = (jLift ⟨0, hl⟩ * jLift ⟨r + 1, hr⟩) * pPrefix l hl r := (Matrix.mul_assoc _ _ _).symm
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Matrix.transpose_mul, hst, ht, hp_comm]
        · calc
            (pPrefix l hl r * pStep hl ⟨r + 1, hr⟩) * (pPrefix l hl r * pStep hl ⟨r + 1, hr⟩)
                = pPrefix l hl r * (pStep hl ⟨r + 1, hr⟩ * pPrefix l hl r) * pStep hl ⟨r + 1, hr⟩ := by
                  simp only [Matrix.mul_assoc]
            _ = (pPrefix l hl r * pPrefix l hl r) * (pStep hl ⟨r + 1, hr⟩ * pStep hl ⟨r + 1, hr⟩) := by
                  rw [← hp_comm]
                  simp only [Matrix.mul_assoc]
            _ = pPrefix l hl r * pStep hl ⟨r + 1, hr⟩ := by rw [hsq, hssq]
        · intro m
          rw [Matrix.mul_assoc, hsj m, ← Matrix.mul_assoc, hj m, Matrix.mul_assoc]
        · intro A
          rw [Matrix.mul_assoc, hsk A, ← Matrix.mul_assoc, hk A, Matrix.mul_assoc]
      · simp only [pPrefix, hr, ↓reduceDIte]
        exact ⟨ht, hsq, hj, hk⟩

private lemma pPrefix_off_diag (l : ℕ) (hl : 1 ≤ l) : ∀ (r : ℕ) {i j : Fin l → Fin 2} {m : Fin l},
    r < m.val → i m ≠ j m → pPrefix l hl r i j = 0 := by
  intro r
  induction r with
  | zero =>
      intro i j m _ hij
      have hne : i ≠ j := fun h => hij (congrFun h m)
      simp [pPrefix, hne]
  | succ r ih =>
      intro i j m hm hij
      by_cases hr : r + 1 < l
      · simp only [pPrefix, hr, ↓reduceDIte]
        have hm' : r < m.val := by omega
        have hmk : m ≠ ⟨r + 1, hr⟩ := fun h => by
          have hv := congrArg Fin.val h
          simp only at hv
          omega
        have hm0 : m ≠ ⟨0, hl⟩ := fun h => by
          have hv := congrArg Fin.val h
          simp only at hv
          omega
        dsimp [pStep]
        rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply]
        have h1 : pPrefix l hl r i j = 0 := ih hm' hij
        have h2 : (pPrefix l hl r * (jLift ⟨0, hl⟩ * jLift ⟨r + 1, hr⟩)) i j = 0 := by
          rw [← Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hkm : k m = j m
          · have hik : i m ≠ k m := by rw [hkm]; exact hij
            have h0 : (pPrefix l hl r * jLift ⟨0, hl⟩) i k = 0 := by
              rw [Matrix.mul_apply]
              refine Finset.sum_eq_zero fun b _ => ?_
              by_cases hbm : b m = k m
              · have hib : i m ≠ b m := by rw [hbm]; exact hik
                rw [ih hm' hib, zero_mul]
              · have hb' : jLift ⟨0, hl⟩ b k = 0 := by
                  dsimp [jLift, kronMat]
                  refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
                  rw [if_neg hm0, Matrix.one_apply_ne hbm]
                rw [hb', mul_zero]
            rw [h0, zero_mul]
          · have hk' : jLift ⟨r + 1, hr⟩ k j = 0 := by
              dsimp [jLift, kronMat]
              refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
              rw [if_neg hmk, Matrix.one_apply_ne hkm]
            rw [hk', mul_zero]
        rw [h1, h2, add_zero, smul_zero]
      · simp only [pPrefix, hr, ↓reduceDIte]
        exact ih (by omega) hij

private lemma pPrefix_diag_eq (l : ℕ) (hl : 1 ≤ l) : ∀ (r : ℕ), r < l → ∀ (i : Fin l → Fin 2),
    pPrefix l hl r i i = (1 / 2 : ℝ) ^ r := by
  intro r
  induction r with
  | zero =>
      intro _ i
      simp [pPrefix]
  | succ r ih =>
      intro hr i
      simp only [pPrefix, hr, ↓reduceDIte]
      have hprev := ih (by omega) i
      dsimp [pStep]
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply, hprev]
      let m : Fin l := ⟨r + 1, hr⟩
      have hm0 : m ≠ ⟨0, hl⟩ := fun h => by
        have hv := congrArg Fin.val h
        simp only [m] at hv
        omega
      have hterm : (pPrefix l hl r * (jLift ⟨0, hl⟩ * jLift m)) i i = 0 := by
        rw [← Matrix.mul_assoc, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k m = i m
        · have hz : jLift m k i = 0 := jLift_diag_zero m hki
          rw [hz, mul_zero]
        · have h0 : (pPrefix l hl r * jLift ⟨0, hl⟩) i k = 0 := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases hbm : b m = k m
            · have hib : i m ≠ b m := by rw [hbm]; exact fun h => hki h.symm
              rw [pPrefix_off_diag l hl r (by dsimp [m]; omega) hib, zero_mul]
            · have hb' : jLift ⟨0, hl⟩ b k = 0 := by
                dsimp [jLift, kronMat]
                refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
                rw [if_neg hm0, Matrix.one_apply_ne hbm]
              rw [hb', mul_zero]
          rw [h0, zero_mul]
      rw [hterm, add_zero, smul_eq_mul, pow_succ']

private lemma pPrefix_trace {l : ℕ} (hl : 1 ≤ l) :
    (pPrefix l hl (l - 1)).trace = 2 := by
  simp only [Matrix.trace, Matrix.diag]
  have hdiag : ∀ i : Fin l → Fin 2, pPrefix l hl (l - 1) i i = (1 / 2 : ℝ) ^ (l - 1) :=
    pPrefix_diag_eq l hl (l - 1) (by omega)
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ (l - 1)
        = (2 : ℝ) ^ (1 + (l - 1)) * (1 / 2 : ℝ) ^ (l - 1) := by
          congr 2; omega
    _ = 2 * ((2 : ℝ) ^ (l - 1) * (1 / 2 : ℝ) ^ (l - 1)) := by
          rw [pow_add, pow_one, mul_assoc]
    _ = 2 := by
          rw [← mul_pow]
          norm_num

private lemma kronSO_involution_trace {l : ℕ} (hl : 3 ≤ l) (M : SO (Fin l → Fin 2))
    (hM_mem : M ∈ tensorSO2Set l)
    (hM_sq : (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) *
      (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) = 1)
    (hM_tr : (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ).trace = (2 : ℝ) ^ l - 4) :
    False := by
  rcases hM_mem with ⟨A, hA⟩
  have hsq_tr : ∏ k : Fin l, ((A k : Matrix (Fin 2) (Fin 2) ℝ) *
      (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace = (2 : ℝ) ^ l := by
    have hA' : (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) =
        kronMat (fun k => (A k : Matrix (Fin 2) (Fin 2) ℝ)) := hA
    rw [← kronMat_trace, kronMat_mul, ← hA', hM_sq]
    simp [Matrix.trace, Matrix.diag, Fintype.card_fin]
  have htr_le : ∀ k : Fin l,
      |((A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace| ≤ 2 := by
    intro k
    obtain ⟨h11, h01, hnorm⟩ := so2_entries (A k)
    have htr : ((A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace =
        2 * ((A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 -
          (A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, h11, h01]
      ring
    rw [htr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hbd : |(A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 -
        (A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        sq_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
    linarith
  have htr_abs_eq : ∀ k : Fin l,
      |((A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace| = 2 := by
    intro k
    by_contra hne
    have hlt : |((A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace| < 2 :=
      lt_of_le_of_ne (htr_le k) hne
    have hprod_lt : ∏ m : Fin l,
        |((A m : Matrix (Fin 2) (Fin 2) ℝ) * (A m : Matrix (Fin 2) (Fin 2) ℝ)).trace| <
        (2 : ℝ) ^ l := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hrest : ∏ m ∈ Finset.univ.erase k,
          |((A m : Matrix (Fin 2) (Fin 2) ℝ) * (A m : Matrix (Fin 2) (Fin 2) ℝ)).trace| ≤
          (2 : ℝ) ^ (l - 1) := by
        calc
          ∏ m ∈ Finset.univ.erase k,
              |((A m : Matrix (Fin 2) (Fin 2) ℝ) * (A m : Matrix (Fin 2) (Fin 2) ℝ)).trace|
              ≤ ∏ _m ∈ Finset.univ.erase k, (2 : ℝ) :=
                Finset.prod_le_prod (fun m _ => abs_nonneg _) (fun m _ => htr_le m)
          _ = (2 : ℝ) ^ (l - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
                  Finset.card_univ, Fintype.card_fin]
      calc
        |((A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace| *
            ∏ m ∈ Finset.univ.erase k,
              |((A m : Matrix (Fin 2) (Fin 2) ℝ) * (A m : Matrix (Fin 2) (Fin 2) ℝ)).trace|
            < 2 * (2 : ℝ) ^ (l - 1) := by
              nlinarith [abs_nonneg ((A k : Matrix (Fin 2) (Fin 2) ℝ) *
                (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace,
                Finset.prod_nonneg (fun m (_ : m ∈ Finset.univ.erase k) =>
                  abs_nonneg ((A m : Matrix (Fin 2) (Fin 2) ℝ) *
                    (A m : Matrix (Fin 2) (Fin 2) ℝ)).trace),
                pow_pos (by norm_num : (0 : ℝ) < 2) (l - 1)]
        _ = (2 : ℝ) ^ l := by
              rw [← pow_succ']
              congr 1; omega
    have hprod_eq : ∏ m : Fin l,
        |((A m : Matrix (Fin 2) (Fin 2) ℝ) * (A m : Matrix (Fin 2) (Fin 2) ℝ)).trace| =
        (2 : ℝ) ^ l := by
      rw [← Finset.abs_prod, hsq_tr, abs_of_nonneg (by positivity)]
    linarith
  have htr_cases : ∀ k : Fin l,
      (A k : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∨
        |(A k : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 := by
    intro k
    obtain ⟨h11, h01, hnorm⟩ := so2_entries (A k)
    have htr2 : |2 * ((A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 -
        (A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2)| = 2 := by
      have heq : ((A k : Matrix (Fin 2) (Fin 2) ℝ) * (A k : Matrix (Fin 2) (Fin 2) ℝ)).trace =
          2 * ((A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 -
            (A k : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2) := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, h11, h01]
        ring
      rw [← heq]
      exact htr_abs_eq k
    have htr_single : (A k : Matrix (Fin 2) (Fin 2) ℝ).trace =
        2 * (A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      simp [Matrix.trace, Matrix.diag, h11]
      ring
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp htr2 with hpos | hneg
    · right
      have hc : (A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 = 1 := by nlinarith
      rw [htr_single, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_sq_eq_abs, hc,
        Real.sqrt_one, mul_one]
    · left
      have hc : (A k : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by nlinarith
      rw [htr_single, hc, mul_zero]
  have hM_tr_prod : (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ).trace =
      ∏ k : Fin l, (A k : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [hA]
    exact kronMat_trace _
  have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ l := by
    calc
      (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ l := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hl
  by_cases hzero : ∃ k : Fin l, (A k : Matrix (Fin 2) (Fin 2) ℝ).trace = 0
  · obtain ⟨k, hk⟩ := hzero
    have : (M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ).trace = 0 := by
      rw [hM_tr_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk
    linarith
  · push Not at hzero
    have hall2 : ∀ k : Fin l, |(A k : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 :=
      fun k => (htr_cases k).resolve_left (hzero k)
    have habs : |(M : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ).trace| = (2 : ℝ) ^ l := by
      rw [hM_tr_prod, Finset.abs_prod]
      simp_rw [hall2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hM_tr, abs_of_nonneg (by linarith)] at habs
    linarith

end OMA.S_mo_486625_Proof

theorem OMA.solution : type_of% @OMA.S_mo_486625.main := by
  intro l hl ⟨H, hH_closed, hH_top, hH_max, hH_conn⟩
  have hl1 : 1 ≤ l := by omega
  have hH_norm : H ≤ Subgroup.normalizer ((OMA.S_mo_486625_Proof.kronHom l).range :
      Set (OMA.S_mo_486625_Proof.SO (Fin l → Fin 2))) := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro g
    have hconj : ∀ u : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2), u ∈ H →
        ∀ x ∈ OMA.S_mo_486625.tensorSO2Set l, u * x * u⁻¹ ∈ OMA.S_mo_486625.tensorSO2Set l := by
      intro u hu x hx
      rw [← hH_conn] at hx ⊢
      let φ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2) →
          OMA.S_mo_486625_Proof.SO (Fin l → Fin 2) := fun y => u * y * u⁻¹
      have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
      have hsub : φ '' connectedComponentIn (H : Set _) 1 ⊆ (H : Set _) := by
        rintro _ ⟨y, hy, rfl⟩
        exact H.mul_mem (H.mul_mem hu (connectedComponentIn_subset _ _ hy)) (H.inv_mem hu)
      have hconn : IsPreconnected (φ '' connectedComponentIn (H : Set _) 1) :=
        isPreconnected_connectedComponentIn.image φ hφ_cont.continuousOn
      have h1 : (1 : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) ∈
          φ '' connectedComponentIn (H : Set _) 1 :=
        ⟨1, mem_connectedComponentIn H.one_mem, by simp [φ]⟩
      exact hconn.subset_connectedComponentIn h1 hsub (Set.mem_image_of_mem φ hx)
    simp only [← SetLike.mem_coe, OMA.S_mo_486625_Proof.kronHom_range l]
    constructor
    · intro hgx
      exact hconj h hh g hgx
    · intro hconj_g
      have h2 := hconj h⁻¹ (H.inv_mem hh) (h * g * h⁻¹) hconj_g
      have heq : h⁻¹ * (h * g * h⁻¹) * (h⁻¹)⁻¹ = g := by group
      rwa [heq] at h2
  have hH_eq : H = Subgroup.normalizer ((OMA.S_mo_486625_Proof.kronHom l).range :
      Set (OMA.S_mo_486625_Proof.SO (Fin l → Fin 2))) :=
    ((hH_max _ (OMA.S_mo_486625_Proof.normalizer_isClosed l) hH_norm).resolve_right
      (OMA.S_mo_486625_Proof.normalizer_ne_top hl)).symm
  let P := OMA.S_mo_486625_Proof.pPrefix l hl1 (l - 1)
  let j0 := OMA.S_mo_486625_Proof.jLift (⟨0, hl1⟩ : Fin l)
  let Q := P * j0
  obtain ⟨hP_t, hP_sq, hP_j, hP_k⟩ := OMA.S_mo_486625_Proof.pPrefix_props l hl1 (l - 1)
  have hj0_sq : j0 * j0 = -1 := OMA.S_mo_486625_Proof.jLift_sq _
  have hj0_t : j0.transpose = -j0 := OMA.S_mo_486625_Proof.jLift_transpose _
  have hPj0 : P * j0 = j0 * P := hP_j ⟨0, hl1⟩
  have hQ_t : Q.transpose = -Q := by
    dsimp [Q]
    rw [Matrix.transpose_mul, hP_t, hj0_t, neg_mul, hPj0]
  have hQ_sq : Q * Q = -P := by
    calc
      Q * Q = (P * j0) * (P * j0) := rfl
      _ = P * (j0 * P) * j0 := by simp only [Matrix.mul_assoc]
      _ = P * (P * j0) * j0 := by rw [← hPj0]
      _ = (P * P) * (j0 * j0) := by simp only [Matrix.mul_assoc]
      _ = P * (-1) := by rw [hP_sq, hj0_sq]
      _ = -P := by simp
  have hPQ : P * Q = Q := by
    dsimp [Q]
    rw [← Matrix.mul_assoc, hP_sq]
  have hQP : Q * P = Q := by
    dsimp [Q]
    rw [Matrix.mul_assoc, ← hPj0, ← Matrix.mul_assoc, hP_sq]
  let C_mat : ℝ → Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ :=
    fun t => (1 - P) + Real.cos t • P + Real.sin t • Q
  have hC_orth : ∀ t : ℝ, (C_mat t).transpose * C_mat t = 1 := by
    intro t
    have hCt : (C_mat t).transpose = (1 - P) + Real.cos t • P - Real.sin t • Q := by
      dsimp [C_mat]
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
        hP_t, Matrix.transpose_smul, Matrix.transpose_smul, hP_t, hQ_t, smul_neg, ← sub_eq_add_neg]
    rw [hCt]
    have h1P_sq : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_sq, sub_self, sub_zero]
    have h1P_P : (1 - P) * P = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hP_sq, sub_self]
    have hP_1P : P * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hP_sq, sub_self]
    have h1P_Q : (1 - P) * Q = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_self]
    have hQ_1P : Q * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hQP, sub_self]
    calc
      ((1 - P) + Real.cos t • P - Real.sin t • Q) * ((1 - P) + Real.cos t • P + Real.sin t • Q)
          = (1 - P) * (1 - P) + Real.cos t • ((1 - P) * P) + Real.sin t • ((1 - P) * Q) +
            (Real.cos t • (P * (1 - P)) + (Real.cos t * Real.cos t) • (P * P) +
              (Real.cos t * Real.sin t) • (P * Q)) -
            (Real.sin t • (Q * (1 - P)) + (Real.sin t * Real.cos t) • (Q * P) +
              (Real.sin t * Real.sin t) • (Q * Q)) := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
              Matrix.mul_smul]
            ext i j; dsimp [P]; simp; ring
      _ = (1 - P) + (Real.cos t ^ 2 + Real.sin t ^ 2) • P := by
            rw [h1P_sq, h1P_P, hP_1P, h1P_Q, hQ_1P, hP_sq, hPQ, hQP, hQ_sq]
            ext i j; dsimp [P]
            simp
            have hcs : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
              simpa [sq] using Real.cos_sq_add_sin_sq t
            linear_combination (OMA.S_mo_486625_Proof.pPrefix l hl1 (l - 1) i j) * hcs
      _ = 1 := by
            rw [Real.cos_sq_add_sin_sq, one_smul]
            exact sub_add_cancel 1 P
  have hC_orth_mul : ∀ t : ℝ, C_mat t * (C_mat t).transpose = 1 :=
    fun t => OMA.S_mo_486625_Proof.orth_mul_self_of_transpose_mul (hC_orth t)
  have hC_cont : Continuous C_mat := by
    dsimp [C_mat]
    fun_prop
  have hC_det : ∀ t : ℝ, (C_mat t).det = 1 := by
    intro t
    have hγ0 : (C_mat (0 * t)).det = 1 := by
      have h0 : C_mat (0 * t) = 1 := by
        dsimp [C_mat]
        simp
      rw [h0, Matrix.det_one]
    simpa only [one_mul] using OMA.S_mo_486625_Proof.orth_path_det_one (fun s => C_mat (s * t))
      (hC_cont.comp (continuous_id.mul continuous_const))
      (fun s _ => hC_orth (s * t)) hγ0
  let C : ℝ → OMA.S_mo_486625_Proof.SO (Fin l → Fin 2) :=
    fun t => ⟨C_mat t, OMA.S_mo_486625_Proof.mem_SO (hC_orth_mul t) (hC_orth t) (hC_det t)⟩
  have hC_mem_H : ∀ t : ℝ, C t ∈ H := by
    intro t
    rw [hH_eq, Subgroup.mem_normalizer_iff]
    intro g
    have hcomm_kron : ∀ A : Fin l → OMA.S_mo_486625_Proof.SO (Fin 2),
        C_mat t * OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) =
          OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * C_mat t := by
      intro A
      have hQj : Q * OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) =
          OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) * Q := by
        dsimp [Q]
        rw [Matrix.mul_assoc, OMA.S_mo_486625_Proof.jLift_comm_kronSO, ← Matrix.mul_assoc,
          hP_k A, Matrix.mul_assoc]
      dsimp [C_mat]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hQj]
      rw [hP_k A]
    have hmul_inv : Subtype.val (C t) * Subtype.val (C t)⁻¹ = 1 :=
      OMA.S_mo_486625_Proof.SO_mul_inv (C t)
    have hinv_mul : Subtype.val (C t)⁻¹ * (C_mat t) = 1 :=
      OMA.S_mo_486625_Proof.SO_inv_mul (C t)
    constructor
    · rintro ⟨A, rfl⟩
      refine ⟨A, (Subtype.ext ?_).symm⟩
      change C_mat t * OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) *
          (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) =
        OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ))
      rw [hcomm_kron A, Matrix.mul_assoc, hmul_inv, Matrix.mul_one]
    · rintro ⟨A, hAg⟩
      refine ⟨A, Subtype.ext ?_⟩
      have hAg' : C_mat t * (g : Matrix _ _ ℝ) *
          (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) =
        OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) :=
        (congrArg Subtype.val hAg).symm
      calc
        OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ))
            = (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) * C_mat t *
                OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) := by
              rw [hinv_mul, Matrix.one_mul]
        _ = (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) *
              (C_mat t * OMA.S_mo_486625_Proof.kronMat
                (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ))) := Matrix.mul_assoc _ _ _
        _ = (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) *
              (OMA.S_mo_486625_Proof.kronMat (fun m => (A m : Matrix (Fin 2) (Fin 2) ℝ)) *
                C_mat t) := by rw [hcomm_kron A]
        _ = (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) *
              (C_mat t * (g : Matrix _ _ ℝ) *
                (((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) *
                C_mat t) := by rw [hAg']
        _ = ((((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) * C_mat t) *
              (g : Matrix _ _ ℝ) *
              ((((C t)⁻¹ : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) : Matrix _ _ ℝ) * C_mat t) := by
              simp only [Matrix.mul_assoc]
        _ = (g : Matrix _ _ ℝ) := by rw [hinv_mul, Matrix.one_mul, Matrix.mul_one]
  have hC_so_cont : Continuous C := Continuous.subtype_mk hC_cont _
  have hC_pi_mem : C Real.pi ∈ OMA.S_mo_486625.tensorSO2Set l := by
    rw [← hH_conn]
    have hrange_sub : Set.range C ⊆ (H : Set _) := by
      rintro _ ⟨t, rfl⟩
      exact hC_mem_H t
    have h1_mem : (1 : OMA.S_mo_486625_Proof.SO (Fin l → Fin 2)) ∈ Set.range C := by
      refine ⟨0, Subtype.ext ?_⟩
      change C_mat 0 = 1
      dsimp [C_mat]
      simp
    exact (isPreconnected_range hC_so_cont).subset_connectedComponentIn h1_mem hrange_sub
      ⟨Real.pi, rfl⟩
  have hC_pi_mat : (C Real.pi : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) = 1 - (2 : ℝ) • P := by
    change C_mat Real.pi = 1 - (2 : ℝ) • P
    dsimp [C_mat]
    simp only [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_smul, one_smul]
    ext i j
    simp
    ring
  have hM_sq : (C Real.pi : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) *
      (C Real.pi : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ) = 1 := by
    rw [hC_pi_mat]
    calc
      (1 - (2 : ℝ) • P) * (1 - (2 : ℝ) • P)
          = 1 - (4 : ℝ) • P + (4 : ℝ) • (P * P) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul]
            ext i j; simp; ring
      _ = 1 := by rw [hP_sq]; ext i j; simp; ring
  have hM_tr : (C Real.pi : Matrix (Fin l → Fin 2) (Fin l → Fin 2) ℝ).trace = (2 : ℝ) ^ l - 4 := by
    rw [hC_pi_mat, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      OMA.S_mo_486625_Proof.pPrefix_trace hl1]
    simp [Matrix.trace, Matrix.diag, Fintype.card_fin]
    ring
  exact OMA.S_mo_486625_Proof.kronSO_involution_trace hl (C Real.pi) hC_pi_mem hM_sq hM_tr
