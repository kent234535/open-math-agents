import OMAStatements.S_mo_293890

universe u

namespace OMA.S_mo_293890

section Proofs

/-- Embed `u : dom` into the graph Hilbert space `graphSubmodule dom op`. -/
private def mkGraph {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) : graphSubmodule dom op :=
  ⟨WithLp.toLp 2 ((u : H), op u), ⟨u, rfl⟩⟩

private theorem graphFstCLM_mkGraph {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphFstCLM dom op (mkGraph dom op u) = (u : H) := rfl

private theorem graphSndCLM_mkGraph {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) :
    graphSndCLM dom op (mkGraph dom op u) = op u := rfl

private theorem inner_mkGraph {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (u : dom) (x : graphSubmodule dom op) :
    inner ℂ (mkGraph dom op u) x =
      inner ℂ (u : H) (graphFstCLM dom op x) + inner ℂ (op u) (graphSndCLM dom op x) := by
  change inner ℂ (WithLp.toLp 2 ((u : H), op u)) x.1 = _
  rw [WithLp.prod_inner_apply]
  rfl

private theorem graph_exists_dom {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H) (x : graphSubmodule dom op) :
    ∃ u : dom, mkGraph dom op u = x := by
  rcases x.2 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  exact hu

private theorem graph_eq_of_inner_mkGraph {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    {x y : graphSubmodule dom op}
    (h : ∀ u : dom, inner ℂ (mkGraph dom op u) x = inner ℂ (mkGraph dom op u) y) :
    x = y := by
  apply ext_inner_left ℂ
  intro z
  rcases graph_exists_dom dom op z with ⟨u, rfl⟩
  exact h u

/-- Part 1: Unconditional boundedness and exact adjoint characterization for any closed operator. -/
private theorem part1 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H)))) :
    let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
    let J := graphFstCLM dom op
    let D := graphSndCLM dom op
    let Jstar := ContinuousLinearMap.adjoint J
    let Dstar := ContinuousLinearMap.adjoint D
    ‖J‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧
    (∀ t : H,
      IsAdjointPair dom op (D (Jstar t)) (t - J (Jstar t)) ∧
      ∀ v : dom, IsAdjointPair dom op (op v) (t - (v : H)) → (v : H) = J (Jstar t)) ∧
    (∀ t : H, IsAdjointPair dom op (t - D (Dstar t)) (J (Dstar t))) ∧
    (∀ t z : H, IsAdjointPair dom op t z → Dstar t = Jstar z) := by
  let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
  let J := graphFstCLM dom op
  let D := graphSndCLM dom op
  let Jstar := ContinuousLinearMap.adjoint J
  let Dstar := ContinuousLinearMap.adjoint D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  · intro t
    refine ⟨?_, ?_⟩
    · intro u
      have h1 : inner ℂ (mkGraph dom op u) (Jstar t) = inner ℂ (u : H) t := by
        rw [ContinuousLinearMap.adjoint_inner_right, graphFstCLM_mkGraph]
      rw [inner_mkGraph] at h1
      rw [inner_sub_right]
      exact eq_sub_of_add_eq' h1
    · intro v hv
      have hEq : mkGraph dom op v = Jstar t := by
        apply graph_eq_of_inner_mkGraph
        intro u
        rw [inner_mkGraph, graphFstCLM_mkGraph, graphSndCLM_mkGraph, hv u, inner_sub_right,
          add_sub_cancel]
        rw [ContinuousLinearMap.adjoint_inner_right, graphFstCLM_mkGraph]
      have hJ := congrArg J hEq
      simpa [J, graphFstCLM_mkGraph] using hJ
  · intro t u
    have h1 : inner ℂ (mkGraph dom op u) (Dstar t) = inner ℂ (op u) t := by
      rw [ContinuousLinearMap.adjoint_inner_right, graphSndCLM_mkGraph]
    rw [inner_mkGraph] at h1
    rw [inner_sub_right]
    exact (eq_sub_of_add_eq h1).symm
  · intro t z htz
    apply graph_eq_of_inner_mkGraph
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      graphSndCLM_mkGraph, graphFstCLM_mkGraph]
    exact htz u

/-- Part 2: For a closed self-adjoint operator, `I + D^2` is bijective with inverse `J^*`
and `D^* = D (D^2 + I)^{-1}`. -/
private theorem part2 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H))))
    (hsa : IsSelfAdjointOp dom op) :
    let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
    let J := graphFstCLM dom op
    let D := graphSndCLM dom op
    let Jstar := ContinuousLinearMap.adjoint J
    let Dstar := ContinuousLinearMap.adjoint D
    ∀ t : H,
      (∃ (v : dom) (hv : op v ∈ dom),
        (v : H) = J (Jstar t) ∧ (v : H) + op ⟨op v, hv⟩ = t ∧
        ∀ (w : dom) (hw : op w ∈ dom), (w : H) + op ⟨op w, hw⟩ = t → w = v) ∧
      J (Dstar t) = D (Jstar t) := by
  dsimp only
  let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
  let J := graphFstCLM dom op
  let D := graphSndCLM dom op
  let Jstar := ContinuousLinearMap.adjoint J
  let Dstar := ContinuousLinearMap.adjoint D
  have hp1 := part1 dom op hclosed
  intro t
  rcases graph_exists_dom dom op (Jstar t) with ⟨v, hv_eq⟩
  have hJv : (v : H) = J (Jstar t) := by
    rw [← hv_eq, graphFstCLM_mkGraph]
  have hDv : op v = D (Jstar t) := by
    rw [← hv_eq, graphSndCLM_mkGraph]
  have hadj : IsAdjointPair dom op (op v) (t - (v : H)) := by
    rw [hJv, hDv]
    exact (hp1.2.2.1 t).1
  rcases hsa.2 (op v) (t - (v : H)) hadj with ⟨hv_dom, hv_op⟩
  have hsum : (v : H) + op ⟨op v, hv_dom⟩ = t := by
    rw [hv_op, add_sub_cancel]
  refine ⟨⟨v, hv_dom, hJv, hsum, ?_⟩, ?_⟩
  · intro w hw hwt
    have hwadj : IsAdjointPair dom op (op w) (t - (w : H)) := by
      intro u
      rw [hsa.1 u ⟨op w, hw⟩]
      have hsub : op ⟨op w, hw⟩ = t - (w : H) := eq_sub_of_add_eq' hwt
      rw [hsub]
    have hJw : (w : H) = J (Jstar t) := (hp1.2.2.1 t).2 w hwadj
    apply Subtype.ext
    rw [hJw, hJv]
  · have hDstar : Dstar t = mkGraph dom op ⟨op v, hv_dom⟩ := by
      apply graph_eq_of_inner_mkGraph
      intro u
      rw [ContinuousLinearMap.adjoint_inner_right, graphSndCLM_mkGraph,
        inner_mkGraph, graphFstCLM_mkGraph, graphSndCLM_mkGraph]
      change inner ℂ (op u) t = inner ℂ (u : H) (op v) + inner ℂ (op u) (op ⟨op v, hv_dom⟩)
      rw [← hsa.1 u v, ← inner_add_right, hsum]
    rw [hDstar, graphFstCLM_mkGraph]
    exact hDv

/-- Part 3: For a closed symmetric operator, self-adjointness is equivalent to
surjectivity of `I + D^2 : dom(D^2) -> H`. -/
private theorem part3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)
    (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (H × H))))
    (hsym : IsSymmetricOp dom op) :
    IsSelfAdjointOp dom op ↔
      ∀ t : H, ∃ (v : dom) (hv : op v ∈ dom), (v : H) + op ⟨op v, hv⟩ = t := by
  constructor
  · intro hsa t
    rcases (part2 dom op hclosed hsa t).1 with ⟨v, hv, _, hsum, _⟩
    exact ⟨v, hv, hsum⟩
  · intro hsurj
    refine ⟨hsym, ?_⟩
    have hsurj_minus : ∀ x : H, ∃ u : dom, op u - Complex.I • (u : H) = x := by
      intro x
      rcases hsurj x with ⟨v, hv, hsum⟩
      refine ⟨⟨op v, hv⟩ + Complex.I • v, ?_⟩
      simp only [map_add, map_smul, Submodule.coe_add, SetLike.val_smul, smul_add, smul_smul,
        Complex.I_mul_I, neg_one_smul]
      rw [← hsum]
      abel
    have hsurj_plus : ∀ x : H, ∃ u : dom, op u + Complex.I • (u : H) = x := by
      intro x
      rcases hsurj x with ⟨v, hv, hsum⟩
      refine ⟨⟨op v, hv⟩ - Complex.I • v, ?_⟩
      simp only [map_sub, map_smul, Submodule.coe_sub, SetLike.val_smul, smul_sub, smul_smul,
        Complex.I_mul_I, neg_one_smul]
      rw [← hsum]
      abel
    intro y z hyz
    rcases hsurj_minus (z - Complex.I • y) with ⟨u, hu⟩
    let w : H := y - (u : H)
    have hzw : z - op u = Complex.I • w := by
      have h1 : z - Complex.I • y = op u - Complex.I • (u : H) := hu.symm
      calc
        z - op u = (z - Complex.I • y) - op u + Complex.I • y := by abel
        _ = (op u - Complex.I • (u : H)) - op u + Complex.I • y := by rw [h1]
        _ = Complex.I • (y - (u : H)) := by rw [smul_sub]; abel
    have horth : ∀ a : dom, inner ℂ (op a + Complex.I • (a : H)) w = 0 := by
      intro a
      rw [inner_add_left, inner_smul_left, Complex.conj_I]
      have h1 : inner ℂ (op a) w = Complex.I * inner ℂ (a : H) w := by
        calc
          inner ℂ (op a) w = inner ℂ (op a) y - inner ℂ (op a) (u : H) := by
            rw [inner_sub_right]
          _ = inner ℂ (a : H) z - inner ℂ (a : H) (op u) := by
            rw [hyz a, hsym a u]
          _ = inner ℂ (a : H) (z - op u) := by rw [inner_sub_right]
          _ = inner ℂ (a : H) (Complex.I • w) := by rw [hzw]
          _ = Complex.I * inner ℂ (a : H) w := by rw [inner_smul_right]
      rw [h1]
      ring
    rcases hsurj_plus w with ⟨a, ha⟩
    have hww : inner ℂ w w = 0 := by
      calc
        inner ℂ w w = inner ℂ (op a + Complex.I • (a : H)) w := by rw [ha]
        _ = 0 := horth a
    have hw0 : w = 0 := inner_self_eq_zero.mp hww
    have hyu : y = (u : H) := sub_eq_zero.mp hw0
    have hzu : z = op u := by
      have h1 : z - op u = 0 := by
        rw [hzw, hw0, smul_zero]
      exact sub_eq_zero.mp h1
    refine ⟨hyu ▸ u.2, ?_⟩
    have heq : (⟨y, hyu ▸ u.2⟩ : dom) = u := Subtype.ext hyu
    rw [heq, hzu]

/-- Concrete Hilbert space `l^2(N)`. -/
private abbrev L2Seq : Type := lp (fun _ : ℕ => ℂ) 2

/-- Unilateral right shift on `l^2(N)` as a `LinearIsometry`. -/
private noncomputable def shiftIso : L2Seq →ₗᵢ[ℂ] L2Seq := by
  have hmem : ∀ x : L2Seq, Memℓp (fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k) 2 := by
    intro x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
    rw [← summable_nat_add_iff 1]
    exact hx
  refine
    { toFun := fun x => ⟨fun n => match n with | 0 => 0 | k + 1 => x k, hmem x⟩
      map_add' := fun x y => by
        ext n
        cases n
        · exact (add_zero (0 : ℂ)).symm
        · rfl
      map_smul' := fun c x => by
        ext n
        cases n <;> simp [Pi.smul_apply]
      norm_map' := fun x => by
        have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
        congr 1
        have hx := (memℓp_gen_iff hpos).mp x.2
        have hs : Summable (fun n : ℕ =>
            ‖(match n with | 0 => (0 : ℂ) | k + 1 => x k)‖ ^ (2 : ENNReal).toReal) := by
          rw [← summable_nat_add_iff 1]
          exact hx
        change (∑' n : ℕ, ‖(match n with | 0 => (0 : ℂ) | k + 1 => x k)‖ ^ (2 : ENNReal).toReal) =
          ∑' i : ℕ, ‖x i‖ ^ (2 : ENNReal).toReal
        rw [hs.tsum_eq_zero_add]
        simp }

private theorem shiftIso_apply_zero (x : L2Seq) : (shiftIso x : ℕ → ℂ) 0 = 0 := rfl

private theorem shiftIso_apply_succ (x : L2Seq) (n : ℕ) : (shiftIso x : ℕ → ℂ) (n + 1) = x n := rfl

/-- Standard basis vector `e_n` in `l^2(N)`. -/
private noncomputable def basisVec (n : ℕ) : L2Seq :=
  lp.single 2 n (1 : ℂ)

private theorem inner_basisVec_left (n : ℕ) (y : L2Seq) :
    inner ℂ (basisVec n) y = y n := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single n]
  · simp [basisVec, lp.single_apply]
  · intro k hk
    simp [basisVec, lp.single_apply, hk]

private theorem shiftIso_basisVec (n : ℕ) : shiftIso (basisVec n) = basisVec (n + 1) := by
  ext k
  cases k with
  | zero =>
    simp [shiftIso_apply_zero, basisVec, lp.single_apply]
  | succ m =>
    simp only [shiftIso_apply_succ, basisVec, lp.single_apply]
    by_cases h : m = n <;> simp [h]

/-- Part 4: Explicit separation on `l^2(N)` via the Cayley transform of the unilateral shift. -/
private theorem part4 :
    ∃ (dom : Submodule ℂ L2Seq)
      (op : dom →ₗ[ℂ] L2Seq)
      (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (L2Seq × L2Seq)))),
      let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
      Dense (dom : Set L2Seq) ∧
      IsSymmetricOp dom op ∧
      ¬ IsSelfAdjointOp dom op ∧
      (∃ t : L2Seq,
        ∀ (v : dom) (hv : op v ∈ dom), (v : L2Seq) + op ⟨op v, hv⟩ ≠ t) ∧
      ∃ T : L2Seq →L[ℂ] graphSubmodule dom op,
        ∀ (s : graphSubmodule dom op) (t : L2Seq),
          inner ℂ (graphSndCLM dom op s) t = inner ℂ s (T t) := by
  let A : L2Seq →ₗ[ℂ] L2Seq := LinearMap.id - shiftIso.toLinearMap
  let B : L2Seq →ₗ[ℂ] L2Seq := Complex.I • (LinearMap.id + shiftIso.toLinearMap)
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hEq : x = shiftIso x := sub_eq_zero.mp hx
    have hcoord : ∀ n : ℕ, x n = 0 := by
      intro n
      induction n with
      | zero =>
        calc
          x 0 = (shiftIso x : ℕ → ℂ) 0 := congrArg (fun z : L2Seq => z 0) hEq
          _ = 0 := shiftIso_apply_zero x
      | succ k ih =>
        calc
          x (k + 1) = (shiftIso x : ℕ → ℂ) (k + 1) := congrArg (fun z : L2Seq => z (k + 1)) hEq
          _ = x k := shiftIso_apply_succ x k
          _ = 0 := ih
    ext n
    exact hcoord n
  let dom : Submodule ℂ L2Seq := LinearMap.range A
  let eA : L2Seq ≃ₗ[ℂ] dom := LinearEquiv.ofInjective A hA_inj
  let op : dom →ₗ[ℂ] L2Seq := B.comp eA.symm.toLinearMap
  have hop_apply : ∀ x : L2Seq, op ⟨A x, ⟨x, rfl⟩⟩ = B x := by
    intro x
    have h1 : eA.symm ⟨A x, ⟨x, rfl⟩⟩ = x := eA.symm_apply_apply x
    change B (eA.symm ⟨A x, ⟨x, rfl⟩⟩) = B x
    rw [h1]
  -- Closedness via the scaled linear isometry x ↦ (1/2) (A x, B x)
  have hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (L2Seq × L2Seq))) := by
    let Ψ : L2Seq →ₗᵢ[ℂ] WithLp 2 (L2Seq × L2Seq) :=
      { toFun := fun x => (2⁻¹ : ℂ) • WithLp.toLp 2 (A x, B x)
        map_add' := fun x y => by
          apply WithLp.ofLp_injective
          simp [map_add, smul_add]
        map_smul' := fun c x => by
          apply WithLp.ofLp_injective
          simp [map_smul, smul_comm c]
        norm_map' := fun x => by
          have hnorm : ‖WithLp.toLp 2 (A x, B x)‖ = 2 * ‖x‖ := by
            have hsq : ‖WithLp.toLp 2 (A x, B x)‖ ^ 2 = (2 * ‖x‖) ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2]
              change ‖x - shiftIso x‖ ^ 2 + ‖Complex.I • (x + shiftIso x)‖ ^ 2 = (2 * ‖x‖) ^ 2
              rw [norm_smul, Complex.norm_I, one_mul]
              have hpara := parallelogram_law_with_norm ℂ x (shiftIso x)
              have hshift : ‖shiftIso x‖ = ‖x‖ := shiftIso.norm_map x
              rw [hshift] at hpara
              nlinarith
            nlinarith [norm_nonneg (WithLp.toLp 2 (A x, B x)), norm_nonneg x]
          change ‖(2⁻¹ : ℂ) • WithLp.toLp 2 (A x, B x)‖ = ‖x‖
          rw [norm_smul, norm_inv, Complex.norm_ofNat, hnorm]
          ring }
    have hrange : (graphSubmodule dom op : Set (WithLp 2 (L2Seq × L2Seq))) = Set.range Ψ := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        rcases u.2 with ⟨x, hx⟩
        refine ⟨(2 : ℂ) • x, ?_⟩
        apply WithLp.ofLp_injective
        have hu : u = ⟨A x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
        change (Ψ ((2 : ℂ) • x)).ofLp = ((u : L2Seq), op u)
        rw [hu, hop_apply]
        simp [Ψ, map_smul, smul_smul]
      · rintro ⟨x, rfl⟩
        refine ⟨⟨A ((2⁻¹ : ℂ) • x), ⟨(2⁻¹ : ℂ) • x, rfl⟩⟩, ?_⟩
        apply WithLp.ofLp_injective
        change (A ((2⁻¹ : ℂ) • x), op ⟨A ((2⁻¹ : ℂ) • x), ⟨(2⁻¹ : ℂ) • x, rfl⟩⟩) = (Ψ x).ofLp
        rw [hop_apply]
        simp [Ψ, map_smul]
    rw [hrange]
    exact Ψ.isometry.isUniformInducing.isComplete_range.isClosed
  let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
  -- Density of dom = range(I - S)
  have hdense : Dense (dom : Set L2Seq) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    rw [← Submodule.orthogonal_eq_bot_iff]
    rw [Submodule.eq_bot_iff]
    intro y hy
    have horth : ∀ x : L2Seq, inner ℂ (A x) y = 0 := fun x =>
      (Submodule.mem_orthogonal _ y).mp hy (A x) (Submodule.le_topologicalClosure dom ⟨x, rfl⟩)
    have hconst : ∀ n : ℕ, y n = y 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        have hk := horth (basisVec k)
        change inner ℂ (basisVec k - shiftIso (basisVec k)) y = 0 at hk
        rw [shiftIso_basisVec, inner_sub_left, inner_basisVec_left, inner_basisVec_left] at hk
        have hstep : y (k + 1) = y k := (sub_eq_zero.mp hk).symm
        rw [hstep, ih]
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hsum := (memℓp_gen_iff hpos).mp y.2
    have htend : Filter.Tendsto (fun n : ℕ => ‖y n‖ ^ (2 : ENNReal).toReal)
        Filter.atTop (nhds 0) := hsum.tendsto_atTop_zero
    have hconst_fn : (fun n : ℕ => ‖y n‖ ^ (2 : ENNReal).toReal) =
        fun _ : ℕ => ‖y 0‖ ^ (2 : ENNReal).toReal := by
      ext n
      rw [hconst n]
    rw [hconst_fn] at htend
    have h0 : ‖y 0‖ ^ (2 : ENNReal).toReal = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    have hy0 : y 0 = 0 := by
      have hsq : ‖y 0‖ ^ (2 : ℝ) = 0 := by simpa using h0
      have hn0 : ‖y 0‖ = 0 := by
        by_contra hne
        have hposn : 0 < ‖y 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        linarith [Real.rpow_pos_of_pos hposn 2]
      exact norm_eq_zero.mp hn0
    ext n
    rw [hconst n, hy0]
    rfl
  -- Symmetry of op
  have hsym : IsSymmetricOp dom op := by
    intro u v
    rcases u.2 with ⟨x, hx⟩
    rcases v.2 with ⟨y, hy⟩
    have hu : u = ⟨A x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    have hv : v = ⟨A y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
    rw [hu, hv, hop_apply, hop_apply]
    change inner ℂ (Complex.I • (x + shiftIso x)) (y - shiftIso y) =
      inner ℂ (x - shiftIso x) (Complex.I • (y + shiftIso y))
    rw [inner_smul_left, inner_smul_right, Complex.conj_I,
      inner_add_left, inner_sub_right, inner_sub_right,
      inner_sub_left, inner_add_right, inner_add_right,
      shiftIso.inner_map_map x y]
    ring
  -- Non-surjectivity of I + D^2: e_0 is never in the range
  have hnot_surj : ∃ t : L2Seq,
      ∀ (v : dom) (hv : op v ∈ dom), (v : L2Seq) + op ⟨op v, hv⟩ ≠ t := by
    refine ⟨basisVec 0, ?_⟩
    intro v hv heq
    let u : dom := ⟨op v, hv⟩ + Complex.I • v
    rcases u.2 with ⟨z, hz⟩
    have hu_eq : u = ⟨A z, ⟨z, rfl⟩⟩ := Subtype.ext hz.symm
    have hcalc : (v : L2Seq) + op ⟨op v, hv⟩ = (2 * Complex.I) • shiftIso z := by
      have h1 : op u - Complex.I • (u : L2Seq) = (v : L2Seq) + op ⟨op v, hv⟩ := by
        simp only [u, map_add, map_smul, Submodule.coe_add, SetLike.val_smul, smul_add, smul_smul,
          Complex.I_mul_I, neg_one_smul]
        abel
      rw [← h1, hu_eq, hop_apply]
      change Complex.I • (z + shiftIso z) - Complex.I • (z - shiftIso z) =
        (2 * Complex.I) • shiftIso z
      rw [smul_add, smul_sub, mul_smul, two_smul]
      abel
    have hcoord0 := congrArg (fun w : L2Seq => w 0) (hcalc.symm.trans heq)
    have hlhs : ((2 * Complex.I) • shiftIso z : L2Seq) 0 = 0 := by
      change (2 * Complex.I) * (shiftIso z : ℕ → ℂ) 0 = 0
      rw [shiftIso_apply_zero, mul_zero]
    have hrhs : (basisVec 0 : L2Seq) 0 = 1 := by
      simp [basisVec, lp.single_apply]
    rw [hlhs, hrhs] at hcoord0
    exact zero_ne_one hcoord0
  have hnot_sa : ¬ IsSelfAdjointOp dom op := by
    rw [part3 dom op hclosed hsym]
    push Not
    exact hnot_surj
  refine ⟨dom, op, hclosed, hdense, hsym, hnot_sa, hnot_surj,
    ContinuousLinearMap.adjoint (graphSndCLM dom op), fun s t => ?_⟩
  exact (ContinuousLinearMap.adjoint_inner_right (graphSndCLM dom op) s t).symm

end Proofs

end OMA.S_mo_293890

theorem OMA.solution : type_of% @OMA.S_mo_293890.main := by
  open OMA.S_mo_293890 in
  exact ⟨fun H _ _ _ dom op hclosed => part1 dom op hclosed,
    fun H _ _ _ dom op hclosed hsa => part2 dom op hclosed hsa,
    fun H _ _ _ dom op hclosed hsym => part3 dom op hclosed hsym,
    part4⟩
