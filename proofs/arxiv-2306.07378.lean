import OMAStatements.S_arxiv_2306_07378

open OMA.S_arxiv_2306_07378

namespace OMA.P_arxiv_2306_07378

-- ============================================================================
-- Section 1: Part 1 — Explicit SL₂(ℂ) Geometric-to-Oper Gauge Transformation
-- ============================================================================

private theorem part1_oper_gauge (a β c : ℂ → ℂ) (z : ℂ)
    (hβ : β z ≠ 0)
    (ha_d : DifferentiableAt ℂ a z)
    (hβ_d : DifferentiableAt ℂ β z)
    (hβ_dd : DifferentiableAt ℂ (deriv β) z) :
    matDet (operGauge a β z) = 1 ∧
    matAdd (matMul (matMul (operGauge a β z) (sl2 (a z) (β z ^ 2) (c z)))
        (matAdj (operGauge a β z)))
      (matMul (matDeriv (operGauge a β) z) (matAdj (operGauge a β z))) =
      operMat (operPotential a β c z) := by
  constructor
  · simp only [matDet, operGauge]
    field_simp [hβ]
    ring
  · have h1 : deriv (fun w => (operGauge a β w).1) z = -(deriv β z) / (β z) ^ 2 := by
      have hd : HasDerivAt (fun w => (β w)⁻¹) (-(deriv β z) / (β z) ^ 2) z :=
        hβ_d.hasDerivAt.inv hβ
      simpa [operGauge] using hd.deriv
    have h2 : deriv (fun w => (operGauge a β w).2.1) z = 0 := by
      simp [operGauge]
    have h3 : deriv (fun w => (operGauge a β w).2.2.1) z =
        ((deriv a z - (deriv (deriv β) z * β z - deriv β z * deriv β z) / β z ^ 2) * β z -
          (a z - deriv β z / β z) * deriv β z) / β z ^ 2 := by
      have hdiv1 : HasDerivAt (fun w => deriv β w / β w)
          ((deriv (deriv β) z * β z - deriv β z * deriv β z) / β z ^ 2) z :=
        hβ_dd.hasDerivAt.fun_div hβ_d.hasDerivAt hβ
      have hnum : HasDerivAt (fun w => a w - deriv β w / β w)
          (deriv a z - (deriv (deriv β) z * β z - deriv β z * deriv β z) / β z ^ 2) z :=
        ha_d.hasDerivAt.fun_sub hdiv1
      have htot := hnum.fun_div hβ_d.hasDerivAt hβ
      simpa [operGauge] using htot.deriv
    have h4 : deriv (fun w => (operGauge a β w).2.2.2) z = deriv β z := by
      simp [operGauge]
    simp only [matAdd, matMul, matDeriv, matAdj, sl2, operMat, operPotential, h1, h2, h3, h4]
    simp only [operGauge]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      · field_simp [hβ]
        ring

-- ============================================================================
-- Section 2: Part 2 — Zero-Curvature Gauge Covariance & Isospectral Lax Flow
-- ============================================================================

private theorem matMul_assoc (A B C : Mat2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  simp only [matMul]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

private theorem matMul_one_left (A : Mat2) : matMul matOne A = A := by
  rcases A with ⟨a1, a2, a3, a4⟩
  simp only [matMul, matOne]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

private theorem matMul_adj_left (G : Mat2) (hG : matDet G = 1) :
    matMul (matAdj G) G = matOne := by
  rcases G with ⟨g1, g2, g3, g4⟩
  simp only [matDet] at hG
  simp only [matMul, matAdj, matOne]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · linear_combination hG
  · ring
  · ring
  · linear_combination hG

private theorem part2a_zero_curvature (G Gz Gt Gzt L Lt M Mz : Mat2) (hG : matDet G = 1) :
    let Ginv := matAdj G
    let Ltilde := matAdd (matMul (matMul G L) Ginv) (matMul Gz Ginv)
    let Mtilde := matAdd (matMul (matMul G M) Ginv) (matMul Gt Ginv)
    let dGinv_t := matSmul (-1) (matMul (matMul Ginv Gt) Ginv)
    let dGinv_z := matSmul (-1) (matMul (matMul Ginv Gz) Ginv)
    let Ltilde_t := matAdd
      (matAdd (matAdd (matMul (matMul Gt L) Ginv) (matMul (matMul G Lt) Ginv))
        (matMul (matMul G L) dGinv_t))
      (matAdd (matMul Gzt Ginv) (matMul Gz dGinv_t))
    let Mtilde_z := matAdd
      (matAdd (matAdd (matMul (matMul Gz M) Ginv) (matMul (matMul G Mz) Ginv))
        (matMul (matMul G M) dGinv_z))
      (matAdd (matMul Gzt Ginv) (matMul Gt dGinv_z))
    matAdd (matSub Ltilde_t Mtilde_z) (matComm Ltilde Mtilde) =
      matMul (matMul G (matAdd (matSub Lt Mz) (matComm L M))) Ginv := by
  dsimp only
  set Ginv := matAdj G
  have hGGinv : matMul Ginv G = matOne := matMul_adj_left G hG
  set A := matMul (matMul G L) Ginv
  set B := matMul Gz Ginv
  set C := matMul (matMul G M) Ginv
  set D := matMul Gt Ginv
  set E := matMul Gzt Ginv
  set P := matMul (matMul G Lt) Ginv
  set Q := matMul (matMul G Mz) Ginv
  -- Express every composite product in terms of A, B, C, D, E, P, Q
  have hGtL : matMul (matMul Gt L) Ginv = matMul D A := by
    simp only [D, A, matMul_assoc]
    rw [← matMul_assoc Ginv G, hGGinv, matMul_one_left]
  have hGzM : matMul (matMul Gz M) Ginv = matMul B C := by
    simp only [B, C, matMul_assoc]
    rw [← matMul_assoc Ginv G, hGGinv, matMul_one_left]
  have hGLd : matMul (matMul G L) (matSmul (-1) (matMul (matMul Ginv Gt) Ginv)) =
      matSmul (-1) (matMul A D) := by
    have hsmul : ∀ (s : ℂ) (X Y : Mat2), matMul X (matSmul s Y) = matSmul s (matMul X Y) := by
      intro s ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
      simp only [matMul, matSmul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    rw [hsmul]
    congr 1
    simp only [A, D, matMul_assoc]
  have hGzd : matMul Gz (matSmul (-1) (matMul (matMul Ginv Gt) Ginv)) =
      matSmul (-1) (matMul B D) := by
    have hsmul : ∀ (s : ℂ) (X Y : Mat2), matMul X (matSmul s Y) = matSmul s (matMul X Y) := by
      intro s ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
      simp only [matMul, matSmul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    rw [hsmul]
    congr 1
    simp only [B, D, matMul_assoc]
  have hGMd : matMul (matMul G M) (matSmul (-1) (matMul (matMul Ginv Gz) Ginv)) =
      matSmul (-1) (matMul C B) := by
    have hsmul : ∀ (s : ℂ) (X Y : Mat2), matMul X (matSmul s Y) = matSmul s (matMul X Y) := by
      intro s ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
      simp only [matMul, matSmul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    rw [hsmul]
    congr 1
    simp only [C, B, matMul_assoc]
  have hGtd : matMul Gt (matSmul (-1) (matMul (matMul Ginv Gz) Ginv)) =
      matSmul (-1) (matMul D B) := by
    have hsmul : ∀ (s : ℂ) (X Y : Mat2), matMul X (matSmul s Y) = matSmul s (matMul X Y) := by
      intro s ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩
      simp only [matMul, matSmul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    rw [hsmul]
    congr 1
    simp only [D, B, matMul_assoc]
  have hAC : matMul (matMul G (matMul L M)) Ginv = matMul A C := by
    simp only [A, C, matMul_assoc]
    rw [← matMul_assoc Ginv G, hGGinv, matMul_one_left]
  have hCA : matMul (matMul G (matMul M L)) Ginv = matMul C A := by
    simp only [A, C, matMul_assoc]
    rw [← matMul_assoc Ginv G, hGGinv, matMul_one_left]
  have hrhs : matMul (matMul G (matAdd (matSub Lt Mz) (matComm L M))) Ginv =
      matAdd (matSub P Q) (matSub (matMul A C) (matMul C A)) := by
    rw [← hAC, ← hCA]
    simp only [P, Q, matComm]
    rcases G with ⟨g1, g2, g3, g4⟩
    rcases Ginv with ⟨i1, i2, i3, i4⟩
    rcases Lt with ⟨lt1, lt2, lt3, lt4⟩
    rcases Mz with ⟨mz1, mz2, mz3, mz4⟩
    rcases matMul L M with ⟨lm1, lm2, lm3, lm4⟩
    rcases matMul M L with ⟨ml1, ml2, ml3, ml4⟩
    simp only [matAdd, matSub, matMul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  rw [hGtL, hGzM, hGLd, hGzd, hGMd, hGtd, hrhs]
  -- Now everything is a pure Mat2 identity in A, B, C, D, E, P, Q!
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  rcases C with ⟨c1, c2, c3, c4⟩
  rcases D with ⟨d1, d2, d3, d4⟩
  rcases E with ⟨e1, e2, e3, e4⟩
  rcases P with ⟨p1, p2, p3, p4⟩
  rcases Q with ⟨q1, q2, q3, q4⟩
  simp only [matAdd, matSub, matSmul, matMul, matComm]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

private theorem part2b_isospectral (a b c m₁ m₂ m₃ : ℂ → ℂ) (t : ℂ)
    (ha : DifferentiableAt ℂ a t) (hb : DifferentiableAt ℂ b t) (hc : DifferentiableAt ℂ c t)
    (hlax : matDeriv (fun s => sl2 (a s) (b s) (c s)) t =
      matComm (sl2 (m₁ t) (m₂ t) (m₃ t)) (sl2 (a t) (b t) (c t))) :
    deriv (fun s => -matDet (sl2 (a s) (b s) (c s))) t = 0 := by
  simp only [matDeriv, matComm, matSub, matMul, sl2] at hlax
  have hda : deriv a t = m₂ t * c t - b t * m₃ t := by
    have h := congrArg Prod.fst hlax
    dsimp only at h
    linear_combination h
  have hdb : deriv b t = 2 * (m₁ t * b t - a t * m₂ t) := by
    have h := congrArg (fun x => x.2.1) hlax
    dsimp only at h
    linear_combination h
  have hdc : deriv c t = 2 * (m₃ t * a t - c t * m₁ t) := by
    have h := congrArg (fun x => x.2.2.1) hlax
    dsimp only at h
    linear_combination h
  have hdet_eq : (fun s => -matDet (sl2 (a s) (b s) (c s))) = (fun s => a s ^ 2 + b s * c s) := by
    ext s
    simp only [matDet, sl2]
    ring
  rw [hdet_eq]
  have hd_sq : HasDerivAt (fun s => a s ^ 2) (2 * a t * deriv a t) t := by
    have h := ha.hasDerivAt.fun_pow 2
    simp only [Nat.cast_ofNat] at h
    exact h.congr_deriv (by ring)
  have hd_bc : HasDerivAt (fun s => b s * c s) (deriv b t * c t + b t * deriv c t) t :=
    hb.hasDerivAt.fun_mul hc.hasDerivAt
  rw [(hd_sq.fun_add hd_bc).deriv, hda, hdb, hdc]
  ring

-- ============================================================================
-- Section 3: Part 3 — Kirillov–Kostant–Souriau Lie–Poisson Bracket
-- ============================================================================

private theorem part3_kks_darboux (H q p : ℂ) (hq : q ≠ 0) :
    let af : ℂ → ℂ → ℂ := fun x y => -x * y
    let bf : ℂ → ℂ → ℂ := fun x _ => x
    let cf : ℂ → ℂ → ℂ := fun x y => (H - x ^ 2 * y ^ 2) / x
    poissonBracket af bf q p = bf q p ∧
    poissonBracket af cf q p = -cf q p ∧
    poissonBracket bf cf q p = 2 * af q p ∧
    af q p ^ 2 + bf q p * cf q p = H := by
  dsimp only
  have ha_q : deriv (fun x : ℂ => -x * p) q = -p := by
    have h : HasDerivAt (fun x : ℂ => -x * p) ((-1) * p) q :=
      (hasDerivAt_id q).neg.mul_const p
    simpa only [neg_mul, one_mul] using h.deriv
  have ha_p : deriv (fun y : ℂ => -q * y) p = -q := by
    have h : HasDerivAt (fun y : ℂ => -q * y) ((-q) * 1) p :=
      (hasDerivAt_id p).const_mul (-q)
    simpa only [mul_one] using h.deriv
  have hb_q : deriv (fun x : ℂ => x) q = 1 := (hasDerivAt_id q).deriv
  have hb_p : deriv (fun _ : ℂ => q) p = 0 := (hasDerivAt_const p q).deriv
  have hc_q : deriv (fun x : ℂ => (H - x ^ 2 * p ^ 2) / x) q =
      ((-2 * q * p ^ 2) * q - (H - q ^ 2 * p ^ 2) * 1) / q ^ 2 := by
    have hsq : HasDerivAt (fun x : ℂ => x ^ 2) (2 * q) q := by
      have h := (hasDerivAt_id q).fun_pow 2
      simp only [Nat.cast_ofNat, id_eq] at h
      exact h.congr_deriv (by ring)
    have hnum : HasDerivAt (fun x : ℂ => H - x ^ 2 * p ^ 2) (-2 * q * p ^ 2) q := by
      have h := (hasDerivAt_const q H).fun_sub (hsq.mul_const (p ^ 2))
      exact h.congr_deriv (by ring)
    exact (hnum.fun_div (hasDerivAt_id q) hq).deriv
  have hc_p : deriv (fun y : ℂ => (H - q ^ 2 * y ^ 2) / q) p = -2 * q * p := by
    have hsq : HasDerivAt (fun y : ℂ => y ^ 2) (2 * p) p := by
      have h := (hasDerivAt_id p).fun_pow 2
      simp only [Nat.cast_ofNat, id_eq] at h
      exact h.congr_deriv (by ring)
    have hnum : HasDerivAt (fun y : ℂ => H - q ^ 2 * y ^ 2) (-(q ^ 2 * (2 * p))) p := by
      have h := (hasDerivAt_const p H).fun_sub (hsq.const_mul (q ^ 2))
      exact h.congr_deriv (by ring)
    have htot := hnum.div_const q
    rw [htot.deriv]
    field_simp [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [poissonBracket, ha_q, ha_p, hb_q, hb_p]
    ring
  · simp only [poissonBracket, ha_q, ha_p, hc_q, hc_p]
    field_simp [hq]
    ring
  · simp only [poissonBracket, hb_q, hb_p, hc_q, hc_p]
    ring
  · field_simp [hq]
    ring

-- ============================================================================
-- Section 4: Part 4 — Spectral Curve & Canonical Transformation to Isospectral Flow
-- ============================================================================

private theorem part4a_cayley_hamilton (a b c : ℂ) :
    matMul (sl2 a b c) (sl2 a b c) = matSmul (-matDet (sl2 a b c)) matOne := by
  simp only [matMul, sl2, matSmul, matDet, matOne]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring

private theorem part4b_isospectral_bridge (α : ℂ) (q p : ℂ → ℂ) (t : ℂ)
    (hα : α ≠ 0) (hq : DifferentiableAt ℂ q t) (hp : DifferentiableAt ℂ p t) :
    let Qf : ℂ → ℂ → ℂ := fun _ y => -y / α
    let Pf : ℂ → ℂ → ℂ := fun x y => y ^ 2 + α * x
    poissonBracket Qf Pf (q t) (p t) = 1 ∧
    -matDet (sl2 (p t) 1 (α * q t)) = Pf (q t) (p t) ∧
    ((deriv q t = 2 * p t ∧ deriv p t = -α) ↔
      (deriv (fun s => Qf (q s) (p s)) t = 1 ∧
       deriv (fun s => Pf (q s) (p s)) t = 0)) := by
  dsimp only
  have hQ_q : deriv (fun _ : ℂ => -p t / α) (q t) = 0 := (hasDerivAt_const (q t) _).deriv
  have hQ_p : deriv (fun y : ℂ => -y / α) (p t) = -1 / α := by
    have h := (hasDerivAt_id (p t)).neg.div_const α
    exact h.deriv
  have hP_q : deriv (fun x : ℂ => p t ^ 2 + α * x) (q t) = α := by
    have h := (hasDerivAt_const (q t) (p t ^ 2)).fun_add ((hasDerivAt_id (q t)).const_mul α)
    simpa only [zero_add, mul_one, id_eq] using h.deriv
  have hP_p : deriv (fun y : ℂ => y ^ 2 + α * q t) (p t) = 2 * p t := by
    have hsq : HasDerivAt (fun y : ℂ => y ^ 2) (2 * p t) (p t) := by
      have h := (hasDerivAt_id (p t)).fun_pow 2
      simp only [Nat.cast_ofNat, id_eq] at h
      exact h.congr_deriv (by ring)
    have h := hsq.fun_add (hasDerivAt_const (p t) (α * q t))
    simpa only [add_zero] using h.deriv
  have hdQ : deriv (fun s => -p s / α) t = -deriv p t / α :=
    (hp.hasDerivAt.neg.div_const α).deriv
  have hdP : deriv (fun s => p s ^ 2 + α * q s) t = 2 * p t * deriv p t + α * deriv q t := by
    have hsq : HasDerivAt (fun s => p s ^ 2) (2 * p t * deriv p t) t := by
      have h := hp.hasDerivAt.fun_pow 2
      simp only [Nat.cast_ofNat] at h
      exact h.congr_deriv (by ring)
    have h := hsq.fun_add (hq.hasDerivAt.const_mul α)
    exact h.deriv
  refine ⟨?_, ?_, ?_⟩
  · simp only [poissonBracket, hQ_q, hQ_p, hP_q, hP_p]
    field_simp [hα]
    ring
  · simp only [matDet, sl2]
    ring
  · rw [hdQ, hdP]
    constructor
    · rintro ⟨hdq, hdp⟩
      rw [hdq, hdp]
      constructor
      · field_simp [hα]
      · ring
    · rintro ⟨h1, h2⟩
      have hdp : deriv p t = -α := by
        have h1' : -deriv p t = α := by
          have := (div_eq_iff hα).mp h1
          simpa using this
        linear_combination -h1'
      have hdq : deriv q t = 2 * p t := by
        rw [hdp] at h2
        have h2' : α * (deriv q t - 2 * p t) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h2' with hα0 | hsub
        · exact absurd hα0 hα
        · linear_combination hsub
      exact ⟨hdq, hdp⟩

end OMA.P_arxiv_2306_07378

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07378.main :=
  ⟨OMA.P_arxiv_2306_07378.part1_oper_gauge,
   OMA.P_arxiv_2306_07378.part2a_zero_curvature,
   OMA.P_arxiv_2306_07378.part2b_isospectral,
   OMA.P_arxiv_2306_07378.part3_kks_darboux,
   OMA.P_arxiv_2306_07378.part4a_cayley_hamilton,
   OMA.P_arxiv_2306_07378.part4b_isospectral_bridge⟩
