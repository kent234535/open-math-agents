import OMAStatements.S_mo_402953

/-!
# Proof of `mo-402953`: Categorical Dimension and Formal Codegrees

This file proves `OMA.S_mo_402953.main` from first principles using only `OMAStatements.S_mo_402953`:
1. **Casimir Centrality**: `fMul` is associative and `fTrace` is symmetric (`fTrace (x * y) = fTrace (y * x)`),
   with dual basis relation `fTrace (x * b_{k*}) = x k`. Rewriting `fTrace ((x * Ω) * z)` via the
   dual basis expansion yields `fTrace ((Ω * x) * z)` for all `z`, hence `x * Ω = Ω * x`.
2. **1D Formal Codegree & Complex Pivotal Case**: Expanding `e_χ` in the dual basis and applying
   `x * e_χ = χ(x) • e_χ` gives `e_χ k = χ(k*) * τ(e_χ)`, so `1 = χ(e_χ) = τ(e_χ) * ∑ k, χ(k) χ(k*)`.
   When `K = ℂ` and `χ(k*) = star (χ k)`, this equals `∑ k, Complex.normSq (χ k) > 0`.
3. **Higher-Dimensional Simple Block**: Expanding the section `σ(E_{v w})` in the basis via
   `trace_formula` and taking the `(u, w)`-entry summed over `w : Fin d` yields
   `ρ(Ω) = (d * f_E) • 1`.
4. **Group Algebra Specialization**: Direct computation for `groupFusionDatum G` and
   `trivialGroupSummand G K`.
-/

namespace OMA.P_mo_402953

open OMA.S_mo_402953

section AlgebraHelpers

variable {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
variable {K : Type*} [Field K]

private lemma fMul_assoc (x y z : I → K) :
    fMul F (fMul F x y) z = fMul F x (fMul F y z) := by
  ext m
  simp only [fMul]
  calc
    ∑ r : I, ∑ k : I, (∑ i : I, ∑ j : I, x i * y j * (F.coeff i j r : K)) * z k * (F.coeff r k m : K)
      = ∑ r : I, ∑ k : I, ∑ i : I, ∑ j : I,
          x i * y j * z k * ((F.coeff i j r * F.coeff r k m : ℕ) : K) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    _ = ∑ i : I, ∑ j : I, ∑ k : I,
          x i * y j * z k * ((∑ r : I, F.coeff i j r * F.coeff r k m : ℕ) : K) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, k]
          rw [Finset.sum_comm]
          enter [2, i]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, i]
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        push_cast
        rw [Finset.mul_sum]
    _ = ∑ i : I, ∑ j : I, ∑ k : I,
          x i * y j * z k * ((∑ r : I, F.coeff j k r * F.coeff i r m : ℕ) : K) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [F.assoc i j k m]
    _ = ∑ i : I, ∑ r : I, x i * (∑ j : I, ∑ k : I, y j * z k * (F.coeff j k r : K)) *
          (F.coeff i r m : K) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∀ j k : I,
            x i * y j * z k * ((∑ r : I, F.coeff j k r * F.coeff i r m : ℕ) : K) =
            ∑ r : I, x i * (y j * z k * (F.coeff j k r : K)) * (F.coeff i r m : K) := by
          intro j k
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        simp_rw [h1]
        conv_lhs =>
          enter [2, j]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private lemma fMul_sum_left {α : Type*} [Fintype α] (f : α → I → K) (y : I → K) :
    fMul F (fun k => ∑ a : α, f a k) y = fun k => ∑ a : α, fMul F (f a) y k := by
  ext k
  simp only [fMul]
  calc
    ∑ i : I, ∑ j : I, (∑ a : α, f a i) * y j * (F.coeff i j k : K)
      = ∑ i : I, ∑ a : α, ∑ j : I, f a i * y j * (F.coeff i j k : K) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ a : α, ∑ i : I, ∑ j : I, f a i * y j * (F.coeff i j k : K) := Finset.sum_comm

private lemma fMul_sum_right {α : Type*} [Fintype α] (x : I → K) (f : α → I → K) :
    fMul F x (fun k => ∑ a : α, f a k) = fun k => ∑ a : α, fMul F x (f a) k := by
  ext k
  simp only [fMul]
  calc
    ∑ i : I, ∑ j : I, x i * (∑ a : α, f a j) * (F.coeff i j k : K)
      = ∑ i : I, ∑ a : α, ∑ j : I, x i * f a j * (F.coeff i j k : K) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ a : α, ∑ i : I, ∑ j : I, x i * f a j * (F.coeff i j k : K) := Finset.sum_comm

private lemma fTrace_sum {α : Type*} [Fintype α] (f : α → I → K) :
    fTrace F (fun k => ∑ a : α, f a k) = ∑ a : α, fTrace F (f a) := rfl

private lemma fTrace_smul (c : K) (x : I → K) :
    fTrace F (fSmul c x) = c * fTrace F x := rfl

private lemma fTrace_fMul (x y : I → K) :
    fTrace F (fMul F x y) = ∑ i : I, x i * y (F.dual i) := by
  simp only [fTrace, fMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j : I, x i * y j * (F.coeff i j F.unit : K) =
      if j = F.dual i then x i * y (F.dual i) else 0 := by
    intro j
    rw [F.frobenius_unit i j]
    by_cases hij : j = F.dual i
    · subst hij
      simp [F.dual_dual]
    · have hij' : i ≠ F.dual j := fun h => hij (by rw [h, F.dual_dual])
      simp [hij, hij']
  simp_rw [h]
  simp

private lemma fTrace_comm (x y : I → K) :
    fTrace F (fMul F x y) = fTrace F (fMul F y x) := by
  rw [fTrace_fMul, fTrace_fMul]
  have h1 : ∑ i : I, x i * y (F.dual i) = ∑ i : I, y (F.dual i) * x i :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1]
  refine Fintype.sum_equiv ⟨F.dual, F.dual, F.dual_dual, F.dual_dual⟩ _ _ (fun i => ?_)
  simp [F.dual_dual]

private lemma fTrace_basis_right (x : I → K) (k : I) :
    fTrace F (fMul F x (fBasis (F.dual k))) = x k := by
  rw [fTrace_fMul]
  simp only [fBasis]
  have h : ∀ i : I, x i * (if F.dual i = F.dual k then (1 : K) else 0) =
      if i = k then x k else 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp
    · have hd : F.dual i ≠ F.dual k := fun h => hik (by
        have := congrArg F.dual h
        simpa [F.dual_dual] using this)
      simp [hik, hd]
  simp_rw [h]
  simp

private lemma fTrace_basis_left (k : I) (y : I → K) :
    fTrace F (fMul F (fBasis (F.dual k)) y) = y k := by
  rw [fTrace_comm, fTrace_basis_right]

private lemma fTrace_sum_basis (u v : I → K) :
    fTrace F (fMul F u v) =
      ∑ i : I, fTrace F (fMul F u (fBasis i)) * fTrace F (fMul F (fBasis (F.dual i)) v) := by
  have h1 : ∀ i : I, fTrace F (fMul F u (fBasis i)) * fTrace F (fMul F (fBasis (F.dual i)) v) =
      u (F.dual i) * v i := by
    intro i
    rw [fTrace_basis_left]
    have hu : fTrace F (fMul F u (fBasis i)) = u (F.dual i) := by
      have := fTrace_basis_right F u (F.dual i)
      simpa [F.dual_dual] using this
    rw [hu]
  simp_rw [h1]
  rw [fTrace_comm, fTrace_fMul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma charEval_fBasis (χ : FusionChar F (K := K)) (i : I) :
    charEval F χ (fBasis i) = χ.val i := by
  simp [charEval, fBasis]

end AlgebraHelpers

section MainParts

private lemma part1_casimir_central {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (x : I → K) :
    fMul F x (fCasimir F) = fMul F (fCasimir F) x := by
  ext m
  rw [← fTrace_basis_right F (fMul F x (fCasimir F)) m,
      ← fTrace_basis_right F (fMul F (fCasimir F) x) m]
  set z : I → K := fBasis (F.dual m)
  have hcas : (fCasimir F : I → K) = fun k => ∑ i : I, fMul F (fBasis i) (fBasis (F.dual i)) k := rfl
  calc
    fTrace F (fMul F (fMul F x (fCasimir F)) z)
      = fTrace F (fMul F (fun k => ∑ i : I, fMul F x (fMul F (fBasis i) (fBasis (F.dual i))) k) z) := by
        rw [hcas, fMul_sum_right F x]
    _ = ∑ i : I, fTrace F (fMul F (fMul F x (fMul F (fBasis i) (fBasis (F.dual i)))) z) := by
        rw [fMul_sum_left, fTrace_sum]
    _ = ∑ i : I, fTrace F (fMul F (fMul F x (fBasis i)) (fMul F (fBasis (F.dual i)) z)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← fMul_assoc F x (fBasis i) (fBasis (F.dual i)),
            fMul_assoc F (fMul F x (fBasis i)) (fBasis (F.dual i)) z]
    _ = ∑ i : I, ∑ r : I,
          fTrace F (fMul F (fMul F x (fBasis i)) (fBasis r)) *
          fTrace F (fMul F (fBasis (F.dual r)) (fMul F (fBasis (F.dual i)) z)) := by
        refine Finset.sum_congr rfl fun i _ => fTrace_sum_basis F _ _
    _ = ∑ r : I, ∑ i : I,
          fTrace F (fMul F (fMul F (fBasis r) x) (fBasis i)) *
          fTrace F (fMul F (fBasis (F.dual i)) (fMul F z (fBasis (F.dual r)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
        have hA : fTrace F (fMul F (fMul F x (fBasis i)) (fBasis r)) =
            fTrace F (fMul F (fMul F (fBasis r) x) (fBasis i)) := by
          rw [fTrace_comm, ← fMul_assoc]
        have hB : fTrace F (fMul F (fBasis (F.dual r)) (fMul F (fBasis (F.dual i)) z)) =
            fTrace F (fMul F (fBasis (F.dual i)) (fMul F z (fBasis (F.dual r)))) := by
          rw [fTrace_comm, fMul_assoc]
        rw [hA, hB]
    _ = ∑ r : I, fTrace F (fMul F (fMul F (fBasis r) x) (fMul F z (fBasis (F.dual r)))) := by
        refine Finset.sum_congr rfl fun r _ => (fTrace_sum_basis F _ _).symm
    _ = ∑ r : I, fTrace F (fMul F (fMul F (fMul F (fBasis (F.dual r)) (fBasis r)) x) z) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [fTrace_comm, fMul_assoc F z (fBasis (F.dual r)) (fMul F (fBasis r) x),
            ← fMul_assoc F (fBasis (F.dual r)) (fBasis r) x, fTrace_comm]
    _ = ∑ i : I, fTrace F (fMul F (fMul F (fMul F (fBasis i) (fBasis (F.dual i))) x) z) := by
        refine Fintype.sum_equiv ⟨F.dual, F.dual, F.dual_dual, F.dual_dual⟩ _ _ (fun i => ?_)
        simp [F.dual_dual]
    _ = fTrace F (fMul F (fMul F (fCasimir F) x) z) := by
        rw [hcas, fMul_sum_left, fMul_sum_left, fTrace_sum]

private lemma part2_formalCodegree1 {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] (χ : FusionChar F (K := K)) (E : Summand1D F χ) :
    formalCodegree1 F E = ∑ i : I, χ.val i * χ.val (F.dual i) := by
  have he : ∀ k : I, E.idem k = χ.val (F.dual k) * fTrace F E.idem := by
    intro k
    rw [← fTrace_basis_right F E.idem k, fTrace_comm, E.absorb_left, fTrace_smul, charEval_fBasis]
  have hsum : (1 : K) = fTrace F E.idem * ∑ i : I, χ.val i * χ.val (F.dual i) := by
    calc
      (1 : K) = charEval F χ E.idem := E.eval_eq_one.symm
      _ = ∑ i : I, (χ.val (F.dual i) * fTrace F E.idem) * χ.val i := by
        simp only [charEval]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [he i]
      _ = fTrace F E.idem * ∑ i : I, χ.val i * χ.val (F.dual i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  unfold formalCodegree1
  have hne : fTrace F E.idem ≠ 0 := E.trace_ne_zero
  calc
    (fTrace F E.idem)⁻¹ = (fTrace F E.idem)⁻¹ * 1 := (mul_one _).symm
    _ = (fTrace F E.idem)⁻¹ * (fTrace F E.idem * ∑ i : I, χ.val i * χ.val (F.dual i)) := by
      rw [← hsum]
    _ = ∑ i : I, χ.val i * χ.val (F.dual i) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma part3_pivotal_complex {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    (χ : FusionChar F (K := ℂ)) (E : Summand1D F χ)
    (hpiv : ∀ i, χ.val (F.dual i) = star (χ.val i)) :
    0 < (∑ i : I, Complex.normSq (χ.val i)) ∧
    ((∑ i : I, Complex.normSq (χ.val i) : ℝ) : ℂ) = formalCodegree1 F E := by
  have hpos : 0 < ∑ i : I, Complex.normSq (χ.val i) := by
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ Complex.normSq (χ.val i) :=
      fun i _ => Complex.normSq_nonneg _
    have hunit : 0 < Complex.normSq (χ.val F.unit) := by
      rw [χ.unit_eq, Complex.normSq_one]
      norm_num
    exact Finset.sum_pos' hnonneg ⟨F.unit, Finset.mem_univ _, hunit⟩
  have heq : ((∑ i : I, Complex.normSq (χ.val i) : ℝ) : ℂ) = formalCodegree1 F E := by
    rw [part2_formalCodegree1 F χ E]
    change (Complex.ofRealHom (∑ i : I, Complex.normSq (χ.val i))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpiv i]
    exact (Complex.mul_conj (χ.val i)).symm
  exact ⟨hpos, heq⟩

private lemma part4_matrixBlock_casimir {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
    {K : Type*} [Field K] {d : ℕ} (B : MatrixBlock F d (K := K)) :
    B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K) := by
  let E_mat : Fin d → Fin d → Matrix (Fin d) (Fin d) K :=
    fun r s => Matrix.of (fun a b => if a = r ∧ b = s then 1 else 0)
  have htrace_E : ∀ (M : Matrix (Fin d) (Fin d) K) (r s : Fin d),
      Matrix.trace (M * E_mat r s) = M s r := by
    intro M r s
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E_mat, Matrix.of_apply]
    have hrow : ∀ x : Fin d,
        (∑ y : Fin d, M x y * (if y = r ∧ x = s then (1 : K) else 0)) =
          if x = s then M x r else 0 := by
      intro x
      by_cases hxs : x = s
      · subst hxs
        simp
      · simp [hxs]
    simp_rw [hrow]
    simp
  have hcoord : ∀ (v w : Fin d) (k : I),
      B.sigma (E_mat v w) k = B.codegree⁻¹ * (B.rho (fBasis (F.dual k)) w v) := by
    intro v w k
    calc
      B.sigma (E_mat v w) k
        = fTrace F (fMul F (B.sigma (E_mat v w)) (fBasis (F.dual k))) :=
          (fTrace_basis_right F _ k).symm
      _ = fTrace F (fMul F (fMul F (B.sigma (E_mat v w)) B.idem) (fBasis (F.dual k))) := by
          rw [B.sigma_idem]
      _ = fTrace F (fMul F (fMul F (fBasis (F.dual k)) (B.sigma (E_mat v w))) B.idem) := by
          rw [fTrace_comm, ← fMul_assoc, fTrace_comm, ← fMul_assoc]
      _ = B.codegree⁻¹ * Matrix.trace (B.rho (fMul F (fBasis (F.dual k)) (B.sigma (E_mat v w)))) := by
          rw [← B.trace_formula, ← mul_assoc, inv_mul_cancel₀ B.codegree_ne_zero, one_mul]
      _ = B.codegree⁻¹ * (B.rho (fBasis (F.dual k)) w v) := by
          rw [B.rho_mul, B.rho_sigma, htrace_E]
  have hsigma_expand : ∀ (v w : Fin d),
      B.sigma (E_mat v w) = fun i => ∑ k : I, fSmul (B.codegree⁻¹ * B.rho (fBasis (F.dual k)) w v) (fBasis k) i := by
    intro v w
    ext i
    simp only [fSmul, fBasis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hcoord v w i
  have hrho_sum : ∀ (f : I → I → K),
      B.rho (fun i => ∑ a : I, f a i) = ∑ a : I, B.rho (f a) := by
    intro f
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty =>
      have hz : (fun _ : I => (0 : K)) = fSmul (0 : K) (fun _ => 0) := by
        ext i; simp [fSmul]
      have h0 : B.rho (fun _ : I => (0 : K)) = 0 := by
        rw [hz, B.rho_smul, zero_smul]
      simpa using h0
    | @insert a s has ih =>
      have hfun : (fun i => ∑ b ∈ insert a s, f b i) =
          fun i => f a i + ∑ b ∈ s, f b i := by
        ext i; exact Finset.sum_insert has
      rw [Finset.sum_insert has, ← ih, hfun, B.rho_add]
  have hE_eq : ∀ (v w : Fin d),
      E_mat v w = ∑ k : I, (B.codegree⁻¹ * B.rho (fBasis (F.dual k)) w v) • B.rho (fBasis k) := by
    intro v w
    calc
      E_mat v w = B.rho (B.sigma (E_mat v w)) := (B.rho_sigma _).symm
      _ = B.rho (fun i => ∑ k : I, fSmul (B.codegree⁻¹ * B.rho (fBasis (F.dual k)) w v) (fBasis k) i) := by
        rw [hsigma_expand v w]
      _ = ∑ k : I, B.rho (fSmul (B.codegree⁻¹ * B.rho (fBasis (F.dual k)) w v) (fBasis k)) :=
        hrho_sum _
      _ = ∑ k : I, (B.codegree⁻¹ * B.rho (fBasis (F.dual k)) w v) • B.rho (fBasis k) := by
        refine Finset.sum_congr rfl fun k _ => B.rho_smul _ _
  have hcas_expand : B.rho (fCasimir F) = ∑ k : I, B.rho (fBasis k) * B.rho (fBasis (F.dual k)) := by
    calc
      B.rho (fCasimir F) = ∑ k : I, B.rho (fMul F (fBasis k) (fBasis (F.dual k))) :=
        hrho_sum (fun k i => fMul F (fBasis k) (fBasis (F.dual k)) i)
      _ = ∑ k : I, B.rho (fBasis k) * B.rho (fBasis (F.dual k)) := by
        refine Finset.sum_congr rfl fun k _ => B.rho_mul _ _
  ext u v
  have hEntry : ∀ w : Fin d,
      (if u = v then (1 : K) else 0) =
        B.codegree⁻¹ * ∑ k : I, B.rho (fBasis k) u w * B.rho (fBasis (F.dual k)) w v := by
    intro w
    have hM := congrArg (fun M : Matrix (Fin d) (Fin d) K => M u w) (hE_eq v w)
    simp only [E_mat, Matrix.of_apply, and_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hM
    rw [hM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hSumW : (d : K) * (if u = v then (1 : K) else 0) =
      B.codegree⁻¹ * (B.rho (fCasimir F) u v) := by
    calc
      (d : K) * (if u = v then (1 : K) else 0)
        = ∑ _w : Fin d, (if u = v then (1 : K) else 0) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ w : Fin d, B.codegree⁻¹ * ∑ k : I, B.rho (fBasis k) u w * B.rho (fBasis (F.dual k)) w v := by
          refine Finset.sum_congr rfl fun w _ => hEntry w
      _ = B.codegree⁻¹ * ∑ k : I, ∑ w : Fin d, B.rho (fBasis k) u w * B.rho (fBasis (F.dual k)) w v := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = B.codegree⁻¹ * (B.rho (fCasimir F) u v) := by
          rw [hcas_expand]
          simp [Matrix.sum_apply, Matrix.mul_apply]
  have hFinal : B.rho (fCasimir F) u v = (d : K) * B.codegree * (if u = v then (1 : K) else 0) := by
    calc
      B.rho (fCasimir F) u v
        = B.codegree * (B.codegree⁻¹ * (B.rho (fCasimir F) u v)) := by
          rw [← mul_assoc, mul_inv_cancel₀ B.codegree_ne_zero, one_mul]
      _ = B.codegree * ((d : K) * (if u = v then (1 : K) else 0)) := by
          rw [← hSumW]
      _ = (d : K) * B.codegree * (if u = v then (1 : K) else 0) := by ring
  simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using hFinal

private lemma part5_group_example (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (K : Type*) [Field K] [NeZero (Fintype.card G : K)] :
    fCasimir (groupFusionDatum G) = fSmul (Fintype.card G : K) (fBasis (1 : G)) ∧
    formalCodegree1 (groupFusionDatum G) (trivialGroupSummand G K) = (Fintype.card G : K) := by
  constructor
  · ext k
    dsimp only [fCasimir, fMul, fBasis, fSmul, groupFusionDatum]
    have hterm : ∀ g : G,
        (∑ a : G, ∑ b : G, (if a = g then (1 : K) else 0) * (if b = g⁻¹ then 1 else 0) *
          ((if a * b = k then 1 else 0 : ℕ) : K)) = if k = 1 then 1 else 0 := by
      intro g
      rw [Finset.sum_eq_single g]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single g⁻¹]
        · simp [eq_comm]
        · intro b _ hb; simp [hb]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro a _ ha; simp [ha]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    refine (Finset.sum_congr rfl fun g _ => hterm g).trans ?_
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simp [formalCodegree1, fTrace, trivialGroupSummand]

end MainParts

end OMA.P_mo_402953

theorem OMA.solution : type_of% @OMA.S_mo_402953.main :=
  ⟨fun F _ _ x => OMA.P_mo_402953.part1_casimir_central F x,
   fun F _ _ χ E => OMA.P_mo_402953.part2_formalCodegree1 F χ E,
   fun F χ E hpiv => OMA.P_mo_402953.part3_pivotal_complex F χ E hpiv,
   fun F _ _ _ B => OMA.P_mo_402953.part4_matrixBlock_casimir F B,
   fun G _ _ _ K _ => OMA.P_mo_402953.part5_group_example G K⟩
