import OMAStatements.S_mo_61707

/-!
# Proof for MathOverflow 61707: On homology of toric varieties

Complete proof of `OMA.S_mo_61707.main`:
1. Cox–Little–Schenck Proposition 6.3.15: for every complete toric fan $F$,
   `NumEquivDiv F = ⊥` and `picToN1Upper F : PicQ F →ₗ[ℚ] N1Upper F` is bijective.
2. Perfect duality: `n1LowerToPicDual F : N1Lower F →ₗ[ℚ] Module.Dual ℚ (PicQ F)` is bijective,
   proved by elementary induction on the number of walls without extra Mathlib dimension imports.
3. Exact quotient criterion: for $R \le \operatorname{NumEquivCurve}(F)$,
   `curveQuotToN1Lower F R hR` is bijective iff $R = \operatorname{NumEquivCurve}(F)$.
4. Concrete non-vacuity: explicit $2$-dimensional complete fan of $\mathbb{P}^1 \times \mathbb{P}^1$
   with $\operatorname{Pic}_\mathbb{Q} \simeq N^1_\mathbb{Q} \simeq N_1_\mathbb{Q} \simeq \mathbb{Q}^2$.
-/

namespace OMA.P_mo_61707

open OMA.S_mo_61707

/-! ## Section 1: Basic properties of `dotQ` and indicator curves -/

private lemma dotQ_sub_left {n : Nat} (u v w : Fin n → ℚ) :
    dotQ (u - v) w = dotQ u w - dotQ v w := by
  unfold dotQ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact sub_mul (u i) (v i) (w i)

private def wallBasis {n : Nat} (F : CompleteToricFan n) (τ : Fin F.numWalls) : CurveSpace F :=
  fun τ' => if τ' = τ then 1 else 0

private lemma interPair_wallBasis {n : Nat} (F : CompleteToricFan n)
    (m : CartierData F) (τ : Fin F.numWalls) :
    interPair F m (wallBasis F τ) =
      dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ) := by
  change ∑ τ' : Fin F.numWalls, (if τ' = τ then (1 : ℚ) else 0) *
      dotQ (m.1 (F.wallLeft τ') - m.1 (F.wallRight τ')) (F.wallStep τ') = _
  rw [Finset.sum_eq_single τ]
  · simp only [ite_true, one_mul]
  · intro τ' _ hne
    simp only [hne, ite_false, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ τ))

private lemma curveSpace_decomp {n : Nat} (F : CompleteToricFan n) (C : CurveSpace F) :
    C = ∑ τ : Fin F.numWalls, C τ • wallBasis F τ := by
  funext τ₀
  rw [Finset.sum_apply, Finset.sum_eq_single τ₀]
  · change C τ₀ = C τ₀ * (if τ₀ = τ₀ then (1 : ℚ) else 0)
    simp only [ite_true, mul_one]
  · intro τ' _ hne
    change C τ' * (if τ₀ = τ' then (1 : ℚ) else 0) = 0
    have hne' : τ₀ ≠ τ' := Ne.symm hne
    simp only [hne', ite_false, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ τ₀))

/-! ## Section 2: Part 1 (Cox–Little–Schenck Proposition 6.3.15) -/

private lemma wall_eq_of_interPair_zero {n : Nat} (F : CompleteToricFan n)
    (m : CartierData F) (hm : interPair F m = 0) (τ : Fin F.numWalls) :
    m.1 (F.wallLeft τ) = m.1 (F.wallRight τ) := by
  have hstep : dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ) = 0 := by
    have h0 : interPair F m (wallBasis F τ) = 0 := by
      rw [hm]
      rfl
    rw [interPair_wallBasis] at h0
    exact h0
  have hwall : ∀ ρ : Fin F.numRays, F.wallHasRay τ ρ = true →
      dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.rayGen ρ) = 0 := by
    intro ρ hρ
    have hsub := F.wall_subset τ ρ hρ
    rw [dotQ_sub_left, m.2 (F.wallLeft τ) (F.wallRight τ) ρ hsub.1 hsub.2, sub_self]
  have hdiff : m.1 (F.wallLeft τ) - m.1 (F.wallRight τ) = 0 :=
    F.wall_span τ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) hwall hstep
  exact sub_eq_zero.mp hdiff

private lemma wallReach_eq {n : Nat} (F : CompleteToricFan n)
    (m : CartierData F) (hm : interPair F m = 0)
    {σ₁ σ₂ : Fin F.numMaxCones}
    (hr : WallReach F.wallLeft F.wallRight σ₁ σ₂) :
    m.1 σ₁ = m.1 σ₂ := by
  induction hr with
  | refl _ => rfl
  | step τ h _ ih =>
    have hτ := wall_eq_of_interPair_zero F m hm τ
    rcases h with ⟨hl, hr'⟩ | ⟨hl, hr'⟩
    · rw [← hl, hτ, hr']
      exact ih
    · rw [← hr', ← hτ, hl]
      exact ih

private lemma numEquivDiv_eq_bot {n : Nat} (F : CompleteToricFan n) :
    NumEquivDiv F = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  refine Submodule.Quotient.induction_on (PrincipalData F) q (fun m hm => ?_) hq
  rw [NumEquivDiv, LinearMap.mem_ker] at hm
  have hinter : interPair F m = 0 := hm
  rw [Submodule.Quotient.mk_eq_zero]
  let σ₀ : Fin F.numMaxCones := ⟨0, F.maxCones_nonempty⟩
  refine ⟨m.1 σ₀, fun σ => ?_⟩
  exact (wallReach_eq F m hinter (F.wall_connected σ₀ σ)).symm

private lemma part1 {n : Nat} (F : CompleteToricFan n) :
    NumEquivDiv F = ⊥ ∧ Function.Bijective (picToN1Upper F) := by
  have hbot := numEquivDiv_eq_bot F
  refine ⟨hbot, ?_, Submodule.mkQ_surjective (NumEquivDiv F)⟩
  rw [← LinearMap.ker_eq_bot]
  change LinearMap.ker (NumEquivDiv F).mkQ = ⊥
  rw [Submodule.ker_mkQ]
  exact hbot

/-! ## Section 3: Part 2 (Perfect Duality $N_1 \simeq \operatorname{Pic}_\mathbb{Q}^\vee$) -/

private lemma dual_surj_of_inj_fin :
    ∀ {k : Nat} {V : Type} [AddCommGroup V] [Module ℚ V]
      (T : V →ₗ[ℚ] (Fin k → ℚ)), Function.Injective T →
      ∀ φ : V →ₗ[ℚ] ℚ, ∃ c : Fin k → ℚ, ∀ v : V, ∑ j : Fin k, c j * T v j = φ v
  | 0, V, _, _, T, hT, φ => by
    refine ⟨fun j => Fin.elim0 j, fun v => ?_⟩
    have hv : v = 0 := hT (by funext j; exact Fin.elim0 j)
    rw [hv, map_zero φ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | k + 1, V, _, _, T, hT, φ => by
    let T' : V →ₗ[ℚ] (Fin k → ℚ) :=
      { toFun := fun v j => T v j.castSucc
        map_add' := fun u v => by funext j; exact congrFun (map_add T u v) j.castSucc
        map_smul' := fun r v => by funext j; exact congrFun (map_smul T r v) j.castSucc }
    let L : V →ₗ[ℚ] ℚ :=
      { toFun := fun v => T v (Fin.last k)
        map_add' := fun u v => congrFun (map_add T u v) (Fin.last k)
        map_smul' := fun r v => congrFun (map_smul T r v) (Fin.last k) }
    by_cases hker : LinearMap.ker T' = ⊥
    · have hT' : Function.Injective T' := LinearMap.ker_eq_bot.mp hker
      obtain ⟨c', hc'⟩ := dual_surj_of_inj_fin T' hT' φ
      refine ⟨Fin.snoc c' 0, fun v => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact hc' v
    · have hne : ∃ v₀ : V, v₀ ∈ LinearMap.ker T' ∧ v₀ ≠ 0 := by
        by_contra hall
        apply hker
        rw [Submodule.eq_bot_iff]
        intro v hv
        by_contra hv0
        exact hall ⟨v, hv, hv0⟩
      obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := hne
      have hLv₀ : L v₀ ≠ 0 := by
        intro hL0
        apply hv₀_ne
        apply hT
        rw [map_zero]
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · exact hL0
        · exact congrFun hv₀_ker i
      let α : ℚ := φ v₀ * (L v₀)⁻¹
      let ψ : V →ₗ[ℚ] ℚ := φ - α • L
      have hψ_ker : LinearMap.ker T' ≤ LinearMap.ker ψ := by
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        let β : ℚ := L v * (L v₀)⁻¹
        have hw : v - β • v₀ = 0 := by
          apply hT
          rw [map_sub, map_smul, map_zero]
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · change L v - β * L v₀ = 0
            dsimp [β]
            rw [mul_assoc, inv_mul_cancel₀ hLv₀, mul_one, sub_self]
          · change T' v i - β * T' v₀ i = 0
            rw [congrFun hv i, congrFun hv₀_ker i]
            change (0 : ℚ) - β * 0 = 0
            rw [mul_zero, sub_zero]
        have hv_eq : v = β • v₀ := sub_eq_zero.mp hw
        rw [hv_eq, map_smul]
        have hψv₀ : ψ v₀ = 0 := by
          change φ v₀ - α * L v₀ = 0
          dsimp [α]
          rw [mul_assoc, inv_mul_cancel₀ hLv₀, mul_one, sub_self]
        rw [hψv₀, smul_zero]
      let Tq : (V ⧸ LinearMap.ker T') →ₗ[ℚ] (Fin k → ℚ) :=
        Submodule.liftQ (LinearMap.ker T') T' (le_refl _)
      let ψq : (V ⧸ LinearMap.ker T') →ₗ[ℚ] ℚ :=
        Submodule.liftQ (LinearMap.ker T') ψ hψ_ker
      have hTq_inj : Function.Injective Tq := by
        rw [← LinearMap.ker_eq_bot]
        rw [Submodule.eq_bot_iff]
        intro q hq
        refine Submodule.Quotient.induction_on (LinearMap.ker T') q (fun v hv => ?_) hq
        rw [LinearMap.mem_ker] at hv
        rw [Submodule.Quotient.mk_eq_zero]
        exact hv
      obtain ⟨c', hc'⟩ := dual_surj_of_inj_fin Tq hTq_inj ψq
      refine ⟨Fin.snoc c' α, fun v => ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have h1 := hc' (Submodule.Quotient.mk v)
      change ∑ j : Fin k, c' j * T' v j = φ v - α * L v at h1
      change (∑ j : Fin k, c' j * T' v j) + α * L v = φ v
      rw [h1, sub_add_cancel]

private lemma part2 {n : Nat} (F : CompleteToricFan n) :
    Function.Bijective (n1LowerToPicDual F) := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on (NumEquivCurve F) q (fun C hC => ?_) hq
    rw [LinearMap.mem_ker] at hC
    rw [Submodule.Quotient.mk_eq_zero]
    exact hC
  · intro φ
    let T : PicQ F →ₗ[ℚ] (Fin F.numWalls → ℚ) :=
      { toFun := fun q τ => picCurvePair F q (wallBasis F τ)
        map_add' := fun q₁ q₂ => by
          funext τ
          change picCurvePair F (q₁ + q₂) (wallBasis F τ) =
            picCurvePair F q₁ (wallBasis F τ) + picCurvePair F q₂ (wallBasis F τ)
          rw [map_add]
          rfl
        map_smul' := fun r q => by
          funext τ
          change picCurvePair F (r • q) (wallBasis F τ) = r * picCurvePair F q (wallBasis F τ)
          rw [map_smul]
          rfl }
    have hT_inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot]
      rw [Submodule.eq_bot_iff]
      intro q hq
      have hmem : q ∈ NumEquivDiv F := by
        rw [NumEquivDiv, LinearMap.mem_ker]
        apply LinearMap.ext; intro C
        rw [curveSpace_decomp F C, map_sum]
        refine Finset.sum_eq_zero (fun τ _ => ?_)
        rw [map_smul]
        have hτ : picCurvePair F q (wallBasis F τ) = 0 := congrFun hq τ
        rw [hτ, smul_zero]
      rw [numEquivDiv_eq_bot F] at hmem
      exact hmem
    obtain ⟨C, hC⟩ := dual_surj_of_inj_fin T hT_inj φ
    refine ⟨Submodule.Quotient.mk C, ?_⟩
    apply LinearMap.ext; intro q
    change picCurvePair F q C = φ q
    rw [curveSpace_decomp F C, map_sum]
    have hsum : ∑ τ : Fin F.numWalls, picCurvePair F q (C τ • wallBasis F τ) =
        ∑ τ : Fin F.numWalls, C τ * T q τ := by
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [map_smul]
      rfl
    rw [hsum]
    exact hC q

/-! ## Section 4: Part 3 (Quotient Comparison for $H_2 \to N_1$) -/

private lemma part3 {n : Nat} (F : CompleteToricFan n)
    (R : Submodule ℚ (CurveSpace F)) (hR : R ≤ NumEquivCurve F) :
    Function.Bijective (curveQuotToN1Lower F R hR) ↔ R = NumEquivCurve F := by
  constructor
  · intro hbij
    apply le_antisymm hR
    intro C hC
    have h0 : curveQuotToN1Lower F R hR (Submodule.Quotient.mk C) =
        curveQuotToN1Lower F R hR 0 := by
      rw [map_zero]
      change Submodule.Quotient.mk C = (0 : N1Lower F)
      rw [Submodule.Quotient.mk_eq_zero]
      exact hC
    have hmk := hbij.1 h0
    rw [Submodule.Quotient.mk_eq_zero] at hmk
    exact hmk
  · intro heq
    constructor
    · rw [← LinearMap.ker_eq_bot]
      rw [Submodule.eq_bot_iff]
      intro q hq
      refine Submodule.Quotient.induction_on R q (fun C hC => ?_) hq
      rw [LinearMap.mem_ker] at hC
      change Submodule.Quotient.mk C = (0 : N1Lower F) at hC
      rw [Submodule.Quotient.mk_eq_zero] at hC
      rw [Submodule.Quotient.mk_eq_zero, heq]
      exact hC
    · intro q
      refine Submodule.Quotient.induction_on (NumEquivCurve F) q (fun C => ?_)
      exact ⟨Submodule.Quotient.mk C, rfl⟩

/-! ## Section 5: Part 4 (Concrete Complete Fan of $\mathbb{P}^1 \times \mathbb{P}^1$) -/

private def fin2_0 : Fin 2 := ⟨0, by omega⟩
private def fin2_1 : Fin 2 := ⟨1, by omega⟩

private def fin4_0 : Fin 4 := ⟨0, by omega⟩
private def fin4_1 : Fin 4 := ⟨1, by omega⟩
private def fin4_2 : Fin 4 := ⟨2, by omega⟩
private def fin4_3 : Fin 4 := ⟨3, by omega⟩

private def rayP1xP1 : Fin 4 → (Fin 2 → ℚ)
  | ⟨0, _⟩ => fun i => if i.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun i => if i.val = 0 then 0 else 1
  | ⟨2, _⟩ => fun i => if i.val = 0 then -1 else 0
  | ⟨3, _⟩ => fun i => if i.val = 0 then 0 else -1

private def coneRayP1xP1 (σ ρ : Fin 4) : Bool :=
  (ρ.val == σ.val) || (ρ.val == (σ.val + 1) % 4)

private def wallLeftP1xP1 : Fin 4 → Fin 4
  | ⟨0, _⟩ => fin4_3
  | ⟨1, _⟩ => fin4_0
  | ⟨2, _⟩ => fin4_1
  | ⟨3, _⟩ => fin4_2

private def wallRightP1xP1 (τ : Fin 4) : Fin 4 := τ

private def wallRayP1xP1 (τ ρ : Fin 4) : Bool :=
  ρ.val == τ.val

private def wallStepP1xP1 : Fin 4 → (Fin 2 → ℚ)
  | ⟨0, _⟩ => rayP1xP1 fin4_1
  | ⟨1, _⟩ => rayP1xP1 fin4_2
  | ⟨2, _⟩ => rayP1xP1 fin4_3
  | ⟨3, _⟩ => rayP1xP1 fin4_0

private lemma dotQ_fin2 (m v : Fin 2 → ℚ) :
    dotQ m v = m fin2_0 * v fin2_0 + m fin2_1 * v fin2_1 := by
  unfold dotQ
  rw [Fin.sum_univ_two]
  rfl

private def fanP1xP1 : CompleteToricFan 2 where
  numRays := 4
  rayGen := rayP1xP1
  numMaxCones := 4
  maxCones_nonempty := by omega
  coneHasRay := coneRayP1xP1
  numWalls := 4
  wallLeft := wallLeftP1xP1
  wallRight := wallRightP1xP1
  wallHasRay := wallRayP1xP1
  wallStep := wallStepP1xP1
  wall_subset := by
    intro τ ρ hρ
    rcases τ with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
    all_goals
      rcases ρ with ⟨_ | _ | _ | _ | j, hj⟩ <;> try omega
      all_goals
        dsimp [wallRayP1xP1] at hρ
        first | exact False.elim (Bool.noConfusion hρ) | (dsimp [coneRayP1xP1, wallLeftP1xP1, wallRightP1xP1, fin4_0, fin4_1, fin4_2, fin4_3]; exact ⟨rfl, rfl⟩)
  wall_span := by
    intro τ m hwall hstep
    rcases τ with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
    · have h0 := hwall fin4_0 rfl
      rw [dotQ_fin2] at h0 hstep
      dsimp [rayP1xP1, wallStepP1xP1, fin4_0, fin4_1, fin2_0, fin2_1] at h0 hstep
      simp only [mul_one, mul_zero, add_zero, zero_add] at h0 hstep
      funext i; rcases i with ⟨_ | _ | j, hj⟩ <;> first | exact h0 | exact hstep | omega
    · have h0 := hwall fin4_1 rfl
      rw [dotQ_fin2] at h0 hstep
      dsimp [rayP1xP1, wallStepP1xP1, fin4_1, fin4_2, fin2_0, fin2_1] at h0 hstep
      simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_eq_zero] at h0 hstep
      funext i; rcases i with ⟨_ | _ | j, hj⟩ <;> first | exact hstep | exact h0 | omega
    · have h0 := hwall fin4_2 rfl
      rw [dotQ_fin2] at h0 hstep
      dsimp [rayP1xP1, wallStepP1xP1, fin4_2, fin4_3, fin2_0, fin2_1] at h0 hstep
      simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_eq_zero] at h0 hstep
      funext i; rcases i with ⟨_ | _ | j, hj⟩ <;> first | exact h0 | exact hstep | omega
    · have h0 := hwall fin4_3 rfl
      rw [dotQ_fin2] at h0 hstep
      dsimp [rayP1xP1, wallStepP1xP1, fin4_3, fin4_0, fin2_0, fin2_1] at h0 hstep
      simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_eq_zero] at h0 hstep
      funext i; rcases i with ⟨_ | _ | j, hj⟩ <;> first | exact hstep | exact h0 | omega
  wall_connected := by
    have h01 : WallReach wallLeftP1xP1 wallRightP1xP1 fin4_0 fin4_1 :=
      WallReach.step fin4_1 (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _)
    have h12 : WallReach wallLeftP1xP1 wallRightP1xP1 fin4_1 fin4_2 :=
      WallReach.step fin4_2 (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _)
    have h23 : WallReach wallLeftP1xP1 wallRightP1xP1 fin4_2 fin4_3 :=
      WallReach.step fin4_3 (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _)
    have h30 : WallReach wallLeftP1xP1 wallRightP1xP1 fin4_3 fin4_0 :=
      WallReach.step fin4_0 (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _)
    have htrans : ∀ {a b c : Fin 4},
        WallReach wallLeftP1xP1 wallRightP1xP1 a b →
        WallReach wallLeftP1xP1 wallRightP1xP1 b c →
        WallReach wallLeftP1xP1 wallRightP1xP1 a c := by
      intro a b c hab hbc
      induction hab with
      | refl _ => exact hbc
      | step τ h _ ih => exact WallReach.step τ h (ih hbc)
    intro σ₁ σ₂
    rcases σ₁ with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
    all_goals rcases σ₂ with ⟨_ | _ | _ | _ | j, hj⟩ <;> try omega
    · exact WallReach.refl _
    · exact h01
    · exact htrans h01 h12
    · exact htrans h01 (htrans h12 h23)
    · exact htrans h12 (htrans h23 h30)
    · exact WallReach.refl _
    · exact h12
    · exact htrans h12 h23
    · exact htrans h23 h30
    · exact htrans h23 (htrans h30 h01)
    · exact WallReach.refl _
    · exact h23
    · exact h30
    · exact htrans h30 h01
    · exact htrans h30 (htrans h01 h12)
    · exact WallReach.refl _

private lemma cartierP1xP1_coords (m : CartierData fanP1xP1) :
    m.1 fin4_3 fin2_0 = m.1 fin4_0 fin2_0 ∧
    m.1 fin4_0 fin2_1 = m.1 fin4_1 fin2_1 ∧
    m.1 fin4_1 fin2_0 = m.1 fin4_2 fin2_0 ∧
    m.1 fin4_2 fin2_1 = m.1 fin4_3 fin2_1 := by
  have h0 := m.2 fin4_3 fin4_0 fin4_0 rfl rfl
  have h1 := m.2 fin4_0 fin4_1 fin4_1 rfl rfl
  have h2 := m.2 fin4_1 fin4_2 fin4_2 rfl rfl
  have h3 := m.2 fin4_2 fin4_3 fin4_3 rfl rfl
  rw [dotQ_fin2, dotQ_fin2] at h0 h1 h2 h3
  dsimp [fanP1xP1, rayP1xP1, fin4_0, fin4_1, fin4_2, fin4_3, fin2_0, fin2_1] at h0 h1 h2 h3
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_inj] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

private def picP1xP1Eval : CartierData fanP1xP1 →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun m i :=
    if i.val = 0 then m.1 fin4_1 fin2_0 - m.1 fin4_0 fin2_0
    else m.1 fin4_2 fin2_1 - m.1 fin4_0 fin2_1
  map_add' m₁ m₂ := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩ <;> try omega
    · dsimp
      change (m₁.1 fin4_1 fin2_0 + m₂.1 fin4_1 fin2_0) - (m₁.1 fin4_0 fin2_0 + m₂.1 fin4_0 fin2_0) =
        (m₁.1 fin4_1 fin2_0 - m₁.1 fin4_0 fin2_0) + (m₂.1 fin4_1 fin2_0 - m₂.1 fin4_0 fin2_0)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
          ← add_assoc (m₂.1 fin4_1 fin2_0), add_comm (m₂.1 fin4_1 fin2_0), add_assoc, ← add_assoc]
    · dsimp
      change (m₁.1 fin4_2 fin2_1 + m₂.1 fin4_2 fin2_1) - (m₁.1 fin4_0 fin2_1 + m₂.1 fin4_0 fin2_1) =
        (m₁.1 fin4_2 fin2_1 - m₁.1 fin4_0 fin2_1) + (m₂.1 fin4_2 fin2_1 - m₂.1 fin4_0 fin2_1)
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
          ← add_assoc (m₂.1 fin4_2 fin2_1), add_comm (m₂.1 fin4_2 fin2_1), add_assoc, ← add_assoc]
  map_smul' r m := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩ <;> try omega
    · dsimp
      change r * m.1 fin4_1 fin2_0 - r * m.1 fin4_0 fin2_0 =
        r * (m.1 fin4_1 fin2_0 - m.1 fin4_0 fin2_0)
      rw [mul_sub]
    · dsimp
      change r * m.1 fin4_2 fin2_1 - r * m.1 fin4_0 fin2_1 =
        r * (m.1 fin4_2 fin2_1 - m.1 fin4_0 fin2_1)
      rw [mul_sub]

private lemma picP1xP1Eval_ker :
    LinearMap.ker picP1xP1Eval = PrincipalData fanP1xP1 := by
  apply le_antisymm
  · intro m hm
    rw [LinearMap.mem_ker] at hm
    have hx : m.1 fin4_1 fin2_0 = m.1 fin4_0 fin2_0 :=
      sub_eq_zero.mp (congrFun hm fin2_0)
    have hy : m.1 fin4_2 fin2_1 = m.1 fin4_0 fin2_1 :=
      sub_eq_zero.mp (congrFun hm fin2_1)
    obtain ⟨hx30, hy01, hx12, hy23⟩ := cartierP1xP1_coords m
    refine ⟨m.1 fin4_0, fun (σ : Fin 4) => ?_⟩
    funext i
    rcases σ with ⟨_ | _ | _ | _ | k, hk⟩ <;> try omega
    all_goals rcases i with ⟨_ | _ | j, hj⟩ <;> try omega
    · rfl
    · rfl
    · exact hx
    · exact hy01.symm
    · exact hx12.symm.trans hx
    · exact hy
    · exact hx30
    · exact hy23.symm.trans hy
  · rintro m ⟨m₀, hm₀⟩
    rw [LinearMap.mem_ker]
    funext i
    rcases i with ⟨_ | _ | k, hk⟩ <;> try omega
    · change m.1 fin4_1 fin2_0 - m.1 fin4_0 fin2_0 = 0
      rw [hm₀ fin4_1, hm₀ fin4_0, sub_self]
    · change m.1 fin4_2 fin2_1 - m.1 fin4_0 fin2_1 = 0
      rw [hm₀ fin4_2, hm₀ fin4_0, sub_self]

private lemma picP1xP1Eval_surj : Function.Surjective picP1xP1Eval := by
  intro v
  let f : Fin 4 → Fin 2 → ℚ := fun σ i =>
    match σ.val with
    | 0 => 0
    | 1 => if i.val = 0 then v fin2_0 else 0
    | 2 => if i.val = 0 then v fin2_0 else v fin2_1
    | _ => if i.val = 0 then 0 else v fin2_1
  have hf : f ∈ CartierData fanP1xP1 := by
    intro (σ₁ : Fin 4) (σ₂ : Fin 4) (ρ : Fin 4) h1 h2
    rcases σ₁ with ⟨_ | _ | _ | _ | a, ha⟩ <;> try omega
    all_goals rcases σ₂ with ⟨_ | _ | _ | _ | b, hb⟩ <;> try omega
    all_goals rcases ρ with ⟨_ | _ | _ | _ | c, hc⟩ <;> try omega
    all_goals
      dsimp [fanP1xP1, coneRayP1xP1] at h1 h2
      first
        | exact False.elim (Bool.noConfusion h1)
        | exact False.elim (Bool.noConfusion h2)
        | rfl
        | (rw [dotQ_fin2, dotQ_fin2]
           dsimp [f, fanP1xP1, rayP1xP1, fin2_0, fin2_1]
           simp only [mul_one, mul_zero, add_zero, zero_add])
  refine ⟨⟨f, hf⟩, ?_⟩
  funext i
  rcases i with ⟨_ | _ | k, hk⟩ <;> try omega
  · change v fin2_0 - 0 = v fin2_0
    exact sub_zero _
  · change v fin2_1 - 0 = v fin2_1
    exact sub_zero _

private noncomputable def picP1xP1Equiv : PicQ fanP1xP1 ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (PrincipalData fanP1xP1) picP1xP1Eval (le_of_eq picP1xP1Eval_ker.symm))
    (by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        refine Submodule.Quotient.induction_on (PrincipalData fanP1xP1) q (fun m hm => ?_) hq
        rw [LinearMap.mem_ker] at hm
        rw [Submodule.Quotient.mk_eq_zero, ← picP1xP1Eval_ker]
        exact hm
      · intro v
        obtain ⟨m, hm⟩ := picP1xP1Eval_surj v
        exact ⟨Submodule.Quotient.mk m, hm⟩)

private def dualFin2Equiv : Module.Dual ℚ (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun φ i := φ (fun j => if j = i then 1 else 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun := fun w => v fin2_0 * w fin2_0 + v fin2_1 * w fin2_1
      map_add' := fun w₁ w₂ => by
        change v fin2_0 * (w₁ fin2_0 + w₂ fin2_0) + v fin2_1 * (w₁ fin2_1 + w₂ fin2_1) =
          (v fin2_0 * w₁ fin2_0 + v fin2_1 * w₁ fin2_1) +
          (v fin2_0 * w₂ fin2_0 + v fin2_1 * w₂ fin2_1)
        rw [mul_add, mul_add, add_assoc, ← add_assoc (v fin2_0 * w₂ fin2_0),
            add_comm (v fin2_0 * w₂ fin2_0), add_assoc, ← add_assoc]
      map_smul' := fun r w => by
        change v fin2_0 * (r * w fin2_0) + v fin2_1 * (r * w fin2_1) =
          r * (v fin2_0 * w fin2_0 + v fin2_1 * w fin2_1)
        rw [mul_add, ← mul_assoc, mul_comm (v fin2_0) r, mul_assoc,
            ← mul_assoc (v fin2_1), mul_comm (v fin2_1) r, mul_assoc] }
  left_inv φ := by
    apply LinearMap.ext; intro w
    have hw : w = w fin2_0 • (fun j : Fin 2 => if j = fin2_0 then (1 : ℚ) else 0) +
        w fin2_1 • (fun j : Fin 2 => if j = fin2_1 then (1 : ℚ) else 0) := by
      funext j
      rcases j with ⟨_ | _ | k, hk⟩ <;> try omega
      · change w fin2_0 = w fin2_0 * 1 + w fin2_1 * 0
        rw [mul_one, mul_zero, add_zero]
      · change w fin2_1 = w fin2_0 * 0 + w fin2_1 * 1
        rw [mul_zero, mul_one, zero_add]
    conv_rhs => rw [hw]
    rw [map_add, map_smul, map_smul]
    change φ (fun j => if j = fin2_0 then 1 else 0) * w fin2_0 +
        φ (fun j => if j = fin2_1 then 1 else 0) * w fin2_1 =
      w fin2_0 * φ (fun j => if j = fin2_0 then 1 else 0) +
        w fin2_1 * φ (fun j => if j = fin2_1 then 1 else 0)
    rw [mul_comm (w fin2_0), mul_comm (w fin2_1)]
  right_inv v := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩ <;> try omega
    · change v fin2_0 * 1 + v fin2_1 * 0 = v fin2_0
      rw [mul_one, mul_zero, add_zero]
    · change v fin2_0 * 0 + v fin2_1 * 1 = v fin2_1
      rw [mul_zero, mul_one, zero_add]

private lemma part4 :
    ∃ F : CompleteToricFan 2,
      Nonempty (PicQ F ≃ₗ[ℚ] (Fin 2 → ℚ)) ∧
      Nonempty (N1Upper F ≃ₗ[ℚ] (Fin 2 → ℚ)) ∧
      Nonempty (N1Lower F ≃ₗ[ℚ] (Fin 2 → ℚ)) := by
  refine ⟨fanP1xP1, ⟨picP1xP1Equiv⟩, ?_, ?_⟩
  · exact ⟨(LinearEquiv.ofBijective (picToN1Upper fanP1xP1) (part1 fanP1xP1).2).symm.trans picP1xP1Equiv⟩
  · let eDual : Module.Dual ℚ (PicQ fanP1xP1) ≃ₗ[ℚ] Module.Dual ℚ (Fin 2 → ℚ) :=
      { toFun := fun φ => φ.comp picP1xP1Equiv.symm.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ψ => ψ.comp picP1xP1Equiv.toLinearMap
        left_inv := fun φ => by
          apply LinearMap.ext; intro q
          change φ (picP1xP1Equiv.symm (picP1xP1Equiv q)) = φ q
          rw [picP1xP1Equiv.symm_apply_apply]
        right_inv := fun ψ => by
          apply LinearMap.ext; intro v
          change ψ (picP1xP1Equiv (picP1xP1Equiv.symm v)) = ψ v
          rw [picP1xP1Equiv.apply_symm_apply] }
    exact ⟨((LinearEquiv.ofBijective (n1LowerToPicDual fanP1xP1) (part2 fanP1xP1)).trans eDual).trans dualFin2Equiv⟩

end OMA.P_mo_61707

/-! ## Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_61707.main :=
  ⟨OMA.P_mo_61707.part1, OMA.P_mo_61707.part2, OMA.P_mo_61707.part3, OMA.P_mo_61707.part4⟩
