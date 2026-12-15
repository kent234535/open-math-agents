import OMAStatements.S_mo_134744

namespace OMA.P_mo_134744

open OMA.S_mo_134744

private theorem weightedSumSquares_fin2 {K : Type*} [Field K] (w : Fin 2 → Kˣ) (v : Fin 2 → K) :
    QuadraticMap.weightedSumSquares K w v =
      (w 0 : K) * (v 0 * v 0) + (w 1 : K) * (v 1 * v 1) := by
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Units.smul_def, smul_eq_mul]

private theorem weightedSumSquares_fin3 {K : Type*} [Field K] (w : Fin 3 → Kˣ) (v : Fin 3 → K) :
    QuadraticMap.weightedSumSquares K w v =
      (w 0 : K) * (v 0 * v 0) + (w 1 : K) * (v 1 * v 1) + (w 2 : K) * (v 2 * v 2) := by
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, Units.smul_def, smul_eq_mul]

private theorem weightedSumSquares_fin4 {K : Type*} [Field K] (w : Fin 4 → Kˣ) (v : Fin 4 → K) :
    QuadraticMap.weightedSumSquares K w v =
      (w 0 : K) * (v 0 * v 0) + (w 1 : K) * (v 1 * v 1) +
      (w 2 : K) * (v 2 * v 2) + (w 3 : K) * (v 3 * v 3) := by
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, Units.smul_def, smul_eq_mul]

private theorem degenerate_not_anisotropic {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)
    (hdeg : ¬ (QuadraticMap.associated (R := K) Q).SeparatingLeft) :
    ¬ Q.Anisotropic := by
  intro haniso
  apply hdeg
  intro x hx
  apply haniso x
  have hself : QuadraticMap.associated (R := K) Q x x = Q x :=
    QuadraticMap.associated_eq_self_apply K Q x
  rw [← hself]
  exact hx x

private theorem diagonalize_quaternary {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hdim : Module.finrank K V = 4)
    (hnd : (QuadraticMap.associated (R := K) Q).SeparatingLeft) :
    ∃ w : Fin 4 → Kˣ,
      Nonempty (Q.IsometryEquiv (QuadraticMap.weightedSumSquares K w)) ∧
      (¬ Q.Anisotropic ↔ ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic) := by
  obtain ⟨w₀, ⟨e₀⟩⟩ := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hnd
  let eqv : Fin (Module.finrank K V) ≃ Fin 4 := finCongr hdim
  let w : Fin 4 → Kˣ := fun i => w₀ (eqv.symm i)
  let eReindex :
      (QuadraticMap.weightedSumSquares K w₀).IsometryEquiv
        (QuadraticMap.weightedSumSquares K w) :=
    { toLinearEquiv := LinearEquiv.funCongrLeft K K eqv.symm
      map_app' := fun v => by
        simp only [QuadraticMap.weightedSumSquares_apply]
        exact Fintype.sum_equiv eqv.symm
          (fun i : Fin 4 => w i • (v (eqv.symm i) * v (eqv.symm i)))
          (fun j : Fin (Module.finrank K V) => w₀ j • (v j * v j))
          (fun _ => rfl) }
  let e : Q.IsometryEquiv (QuadraticMap.weightedSumSquares K w) := e₀.trans eReindex
  refine ⟨w, ⟨e⟩, ?_⟩
  simp only [QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, hx, hQx⟩
    refine ⟨e x, ?_, ?_⟩
    · intro h0
      exact hx (e.injective (by simpa using h0))
    · rw [e.map_app, hQx]
  · rintro ⟨y, hy, hQy⟩
    refine ⟨e.symm y, ?_, ?_⟩
    · intro h0
      exact hy (e.symm.injective (by simpa using h0))
    · rw [e.symm.map_app, hQy]

private theorem binary_isotropic_iff {K : Type*} [Field K] (w : Fin 2 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ∃ c : K, c ^ 2 = -((w 0 : K) * (w 1 : K)) := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨v, hv, hQ⟩
    rw [weightedSumSquares_fin2] at hQ
    have hv1 : v 1 ≠ 0 := by
      intro h1
      rw [h1, mul_zero, mul_zero, add_zero] at hQ
      have hv0 : v 0 = 0 := by
        rcases mul_eq_zero.mp hQ with hw0 | hv0sq
        · exact absurd hw0 (w 0).ne_zero
        · exact mul_self_eq_zero.mp hv0sq
      apply hv
      funext i
      fin_cases i
      · exact hv0
      · exact h1
    refine ⟨(w 0 : K) * v 0 / v 1, ?_⟩
    have hmul : ((w 0 : K) * v 0) ^ 2 = -((w 0 : K) * (w 1 : K)) * (v 1) ^ 2 := by
      have h0 : (w 0 : K) * ((w 0 : K) * (v 0 * v 0) + (w 1 : K) * (v 1 * v 1)) = 0 := by
        rw [hQ, mul_zero]
      calc ((w 0 : K) * v 0) ^ 2
          = (w 0 : K) * ((w 0 : K) * (v 0 * v 0) + (w 1 : K) * (v 1 * v 1)) -
              (w 0 : K) * (w 1 : K) * (v 1) ^ 2 := by ring
        _ = -((w 0 : K) * (w 1 : K)) * (v 1) ^ 2 := by rw [h0]; ring
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hv1)]
    exact hmul
  · rintro ⟨c, hc⟩
    refine ⟨fun i => match i with | 0 => c | 1 => (w 0 : K), ?_, ?_⟩
    · intro h0
      have h1 : (w 0 : K) = 0 := congrFun h0 1
      exact (w 0).ne_zero h1
    · rw [weightedSumSquares_fin2]
      dsimp only
      calc (w 0 : K) * (c * c) + (w 1 : K) * ((w 0 : K) * (w 0 : K))
          = (w 0 : K) * (c ^ 2 + (w 0 : K) * (w 1 : K)) := by ring
        _ = (w 0 : K) * (-((w 0 : K) * (w 1 : K)) + (w 0 : K) * (w 1 : K)) := by rw [hc]
        _ = 0 := by ring

private theorem glue_ternary_solutions_spec {K : Type*} [Field K] [DecidableEq K]
    (w : Fin 4 → Kˣ) (t : Kˣ) (x y : Fin 3 → K)
    (hxne : x ≠ 0) (hx : QuadraticMap.weightedSumSquares K (ternLeft w t) x = 0)
    (hyne : y ≠ 0) (hy : QuadraticMap.weightedSumSquares K (ternRight w t) y = 0) :
    glueTernarySolutions x y ≠ 0 ∧
    QuadraticMap.weightedSumSquares K w (glueTernarySolutions x y) = 0 := by
  rw [weightedSumSquares_fin3] at hx hy
  simp only [ternLeft, ternRight, Units.val_neg] at hx hy
  unfold glueTernarySolutions
  by_cases hx2 : x 2 = 0
  · rw [if_pos hx2]
    constructor
    · intro h0
      apply hxne
      funext i
      fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact hx2
    · rw [weightedSumSquares_fin4]
      dsimp only
      rw [hx2] at hx
      calc (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) +
            (w 2 : K) * (0 * 0) + (w 3 : K) * (0 * 0)
          = (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + -(t : K) * (0 * 0) := by ring
        _ = 0 := hx
  · rw [if_neg hx2]
    by_cases hy2 : y 2 = 0
    · rw [if_pos hy2]
      constructor
      · intro h0
        apply hyne
        funext i
        fin_cases i
        · exact congrFun h0 2
        · exact congrFun h0 3
        · exact hy2
      · rw [weightedSumSquares_fin4]
        dsimp only
        rw [hy2] at hy
        calc (w 0 : K) * (0 * 0) + (w 1 : K) * (0 * 0) +
              (w 2 : K) * (y 0 * y 0) + (w 3 : K) * (y 1 * y 1)
            = (w 2 : K) * (y 0 * y 0) + (w 3 : K) * (y 1 * y 1) + (t : K) * (0 * 0) := by ring
          _ = 0 := hy
    · rw [if_neg hy2]
      constructor
      · intro h0
        have h00 : y 2 * x 0 = 0 := congrFun h0 0
        have h01 : y 2 * x 1 = 0 := congrFun h0 1
        have hx0 : x 0 = 0 := (mul_eq_zero.mp h00).resolve_left hy2
        have hx1 : x 1 = 0 := (mul_eq_zero.mp h01).resolve_left hy2
        rw [hx0, hx1] at hx
        have ht0 : (t : K) * (x 2 * x 2) = 0 := by
          calc (t : K) * (x 2 * x 2)
              = -((w 0 : K) * (0 * 0) + (w 1 : K) * (0 * 0) + -(t : K) * (x 2 * x 2)) := by ring
            _ = -0 := by rw [hx]
            _ = 0 := by ring
        rcases mul_eq_zero.mp ht0 with ht | hx2sq
        · exact t.ne_zero ht
        · exact hx2 (mul_self_eq_zero.mp hx2sq)
      · rw [weightedSumSquares_fin4]
        dsimp only
        calc (w 0 : K) * (y 2 * x 0 * (y 2 * x 0)) + (w 1 : K) * (y 2 * x 1 * (y 2 * x 1)) +
              (w 2 : K) * (x 2 * y 0 * (x 2 * y 0)) + (w 3 : K) * (x 2 * y 1 * (x 2 * y 1))
            = y 2 ^ 2 * ((w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + -(t : K) * (x 2 * x 2)) +
              x 2 ^ 2 * ((w 2 : K) * (y 0 * y 0) + (w 3 : K) * (y 1 * y 1) + (t : K) * (y 2 * y 2)) := by
                ring
          _ = y 2 ^ 2 * 0 + x 2 ^ 2 * 0 := by rw [hx, hy]
          _ = 0 := by ring

private theorem schicho_pilnikova_split {K : Type*} [Field K] (w : Fin 4 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares K (binLeft w)).Anisotropic ∨
      ¬ (QuadraticMap.weightedSumSquares K (binRight w)).Anisotropic ∨
      ∃ t : Kˣ,
        ¬ (QuadraticMap.weightedSumSquares K (ternLeft w t)).Anisotropic ∧
        ¬ (QuadraticMap.weightedSumSquares K (ternRight w t)).Anisotropic := by
  classical
  simp only [QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨v, hvne, hv⟩
    rw [weightedSumSquares_fin4] at hv
    set s : K := (w 0 : K) * (v 0 * v 0) + (w 1 : K) * (v 1 * v 1) with hs_def
    by_cases hs : s = 0
    · by_cases h01 : v 0 = 0 ∧ v 1 = 0
      · right; left
        refine ⟨fun i => match i with | 0 => v 2 | 1 => v 3, ?_, ?_⟩
        · intro h23
          apply hvne
          funext i
          fin_cases i
          · exact h01.1
          · exact h01.2
          · exact congrFun h23 0
          · exact congrFun h23 1
        · rw [weightedSumSquares_fin2]
          simp only [binRight]
          calc (w 2 : K) * (v 2 * v 2) + (w 3 : K) * (v 3 * v 3)
              = (s + (w 2 : K) * (v 2 * v 2) + (w 3 : K) * (v 3 * v 3)) - s := by ring
            _ = 0 - 0 := by rw [hv, hs]
            _ = 0 := by ring
      · left
        refine ⟨fun i => match i with | 0 => v 0 | 1 => v 1, ?_, ?_⟩
        · intro h01'
          exact h01 ⟨congrFun h01' 0, congrFun h01' 1⟩
        · rw [weightedSumSquares_fin2]
          simp only [binLeft]
          exact hs
    · right; right
      let t : Kˣ := Units.mk0 s hs
      refine ⟨t, ?_, ?_⟩
      · refine ⟨fun i => match i with | 0 => v 0 | 1 => v 1 | 2 => 1, ?_, ?_⟩
        · intro h0
          exact one_ne_zero (congrFun h0 2)
        · rw [weightedSumSquares_fin3]
          simp only [ternLeft, Units.val_neg, t, Units.val_mk0, mul_one]
          rw [hs_def]
          ring
      · refine ⟨fun i => match i with | 0 => v 2 | 1 => v 3 | 2 => 1, ?_, ?_⟩
        · intro h0
          exact one_ne_zero (congrFun h0 2)
        · rw [weightedSumSquares_fin3]
          simp only [ternRight, t, Units.val_mk0, mul_one]
          calc (w 2 : K) * (v 2 * v 2) + (w 3 : K) * (v 3 * v 3) + s
              = s + (w 2 : K) * (v 2 * v 2) + (w 3 : K) * (v 3 * v 3) := by ring
            _ = 0 := hv
  · rintro (⟨u, hune, hu⟩ | ⟨u, hune, hu⟩ | ⟨t, ⟨x, hxne, hx⟩, ⟨y, hyne, hy⟩⟩)
    · refine ⟨fun i => match i with | 0 => u 0 | 1 => u 1 | 2 => 0 | 3 => 0, ?_, ?_⟩
      · intro h0
        apply hune
        funext i
        fin_cases i
        · exact congrFun h0 0
        · exact congrFun h0 1
      · rw [weightedSumSquares_fin4]
        rw [weightedSumSquares_fin2] at hu
        simp only [binLeft] at hu
        dsimp only
        calc (w 0 : K) * (u 0 * u 0) + (w 1 : K) * (u 1 * u 1) +
              (w 2 : K) * (0 * 0) + (w 3 : K) * (0 * 0)
            = (w 0 : K) * (u 0 * u 0) + (w 1 : K) * (u 1 * u 1) := by ring
          _ = 0 := hu
    · refine ⟨fun i => match i with | 0 => 0 | 1 => 0 | 2 => u 0 | 3 => u 1, ?_, ?_⟩
      · intro h0
        apply hune
        funext i
        fin_cases i
        · exact congrFun h0 2
        · exact congrFun h0 3
      · rw [weightedSumSquares_fin4]
        rw [weightedSumSquares_fin2] at hu
        simp only [binRight] at hu
        dsimp only
        calc (w 0 : K) * (0 * 0) + (w 1 : K) * (0 * 0) +
              (w 2 : K) * (u 0 * u 0) + (w 3 : K) * (u 1 * u 1)
            = (w 2 : K) * (u 0 * u 0) + (w 3 : K) * (u 1 * u 1) := by ring
          _ = 0 := hu
    · exact ⟨glueTernarySolutions x y,
        glue_ternary_solutions_spec w t x y hxne hx hyne hy⟩

private theorem square_disc_reduction {K : Type*} [Field K] (w : Fin 4 → Kˣ) (c : Kˣ)
    (hc : (w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K) = (c : K) ^ 2) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares K (ternDrop3 w)).Anisotropic := by
  simp only [QuadraticMap.not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, hxne, hx⟩
    rw [weightedSumSquares_fin4] at hx
    by_cases hx3 : x 3 = 0
    · refine ⟨fun i => match i with | 0 => x 0 | 1 => x 1 | 2 => x 2, ?_, ?_⟩
      · intro h0
        apply hxne
        funext i
        fin_cases i
        · exact congrFun h0 0
        · exact congrFun h0 1
        · exact congrFun h0 2
        · exact hx3
      · rw [weightedSumSquares_fin3]
        simp only [ternDrop3]
        rw [hx3] at hx
        calc (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + (w 2 : K) * (x 2 * x 2)
            = (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) +
                (w 2 : K) * (x 2 * x 2) + (w 3 : K) * (0 * 0) := by ring
          _ = 0 := hx
    · set r : K := (w 2 : K) * (x 2 * x 2) + (w 3 : K) * (x 3 * x 3) with hr_def
      by_cases hr : r = 0
      · refine ⟨fun i => match i with
            | 0 => (c : K) * x 3
            | 1 => (w 0 : K) * (w 2 : K) * x 2
            | 2 => 0, ?_, ?_⟩
        · intro h0
          have h00 : (c : K) * x 3 = 0 := congrFun h0 0
          exact hx3 ((mul_eq_zero.mp h00).resolve_left c.ne_zero)
        · rw [weightedSumSquares_fin3]
          simp only [ternDrop3]
          calc (w 0 : K) * ((c : K) * x 3 * ((c : K) * x 3)) +
                (w 1 : K) * ((w 0 : K) * (w 2 : K) * x 2 * ((w 0 : K) * (w 2 : K) * x 2)) +
                (w 2 : K) * (0 * 0)
              = (w 0 : K) * (c : K) ^ 2 * x 3 ^ 2 +
                (w 0 : K) ^ 2 * (w 1 : K) * (w 2 : K) ^ 2 * x 2 ^ 2 := by ring
            _ = (w 0 : K) * ((w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K)) * x 3 ^ 2 +
                (w 0 : K) ^ 2 * (w 1 : K) * (w 2 : K) ^ 2 * x 2 ^ 2 := by rw [← hc]
            _ = (w 0 : K) ^ 2 * (w 1 : K) * (w 2 : K) * r := by rw [hr_def]; ring
            _ = 0 := by rw [hr, mul_zero]
      · refine ⟨fun i => match i with
            | 0 => (w 1 : K) * ((w 0 : K) * (w 2 : K) * x 0 * x 2 - (c : K) * x 1 * x 3)
            | 1 => (w 0 : K) * ((w 1 : K) * (w 2 : K) * x 1 * x 2 + (c : K) * x 0 * x 3)
            | 2 => (w 0 : K) * (w 1 : K) * r, ?_, ?_⟩
        · intro h0
          have h2 : (w 0 : K) * (w 1 : K) * r = 0 := congrFun h0 2
          rcases mul_eq_zero.mp h2 with h01 | hr0
          · rcases mul_eq_zero.mp h01 with hw0 | hw1
            · exact (w 0).ne_zero hw0
            · exact (w 1).ne_zero hw1
          · exact hr hr0
        · rw [weightedSumSquares_fin3]
          simp only [ternDrop3]
          have hsq : (c : K) ^ 2 = (w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K) := hc.symm
          calc (w 0 : K) * ((w 1 : K) * ((w 0 : K) * (w 2 : K) * x 0 * x 2 - (c : K) * x 1 * x 3) *
                ((w 1 : K) * ((w 0 : K) * (w 2 : K) * x 0 * x 2 - (c : K) * x 1 * x 3))) +
                (w 1 : K) * ((w 0 : K) * ((w 1 : K) * (w 2 : K) * x 1 * x 2 + (c : K) * x 0 * x 3) *
                ((w 0 : K) * ((w 1 : K) * (w 2 : K) * x 1 * x 2 + (c : K) * x 0 * x 3))) +
                (w 2 : K) * ((w 0 : K) * (w 1 : K) * r * ((w 0 : K) * (w 1 : K) * r))
              = (w 0 : K) ^ 2 * (w 1 : K) ^ 2 * (w 2 : K) ^ 2 * x 2 ^ 2 *
                  ((w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1)) +
                (w 0 : K) * (w 1 : K) * x 3 ^ 2 *
                  ((w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1)) * (c : K) ^ 2 +
                (w 0 : K) ^ 2 * (w 1 : K) ^ 2 * (w 2 : K) * r ^ 2 := by ring
            _ = (w 0 : K) ^ 2 * (w 1 : K) ^ 2 * (w 2 : K) * r *
                  ((w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) +
                   (w 2 : K) * (x 2 * x 2) + (w 3 : K) * (x 3 * x 3)) := by
                    rw [hsq, hr_def]; ring
            _ = 0 := by rw [hx, mul_zero]
  · rintro ⟨y, hyne, hy⟩
    refine ⟨fun i => match i with | 0 => y 0 | 1 => y 1 | 2 => y 2 | 3 => 0, ?_, ?_⟩
    · intro h0
      apply hyne
      funext i
      fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 1
      · exact congrFun h0 2
    · rw [weightedSumSquares_fin4]
      rw [weightedSumSquares_fin3] at hy
      simp only [ternDrop3] at hy
      dsimp only
      calc (w 0 : K) * (y 0 * y 0) + (w 1 : K) * (y 1 * y 1) +
            (w 2 : K) * (y 2 * y 2) + (w 3 : K) * (0 * 0)
          = (w 0 : K) * (y 0 * y 0) + (w 1 : K) * (y 1 * y 1) + (w 2 : K) * (y 2 * y 2) := by ring
        _ = 0 := hy

private theorem secant_param_spec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v₀ : V) (hv₀ : Q v₀ = 0) :
    (∀ u : V, Q (secantParam Q v₀ u) = 0) ∧
    (∀ u : V, Q u = 0 → QuadraticMap.polar Q v₀ u ≠ 0 →
      ∃ c : K, c ≠ 0 ∧ secantParam Q v₀ u = c • u) := by
  constructor
  · intro u
    unfold secantParam
    rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q,
      QuadraticMap.map_smul Q, QuadraticMap.map_smul Q, hv₀, smul_zero, zero_add,
      QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
    simp only [smul_eq_mul]
    ring
  · intro u hQu hpol
    refine ⟨-QuadraticMap.polar Q v₀ u, neg_ne_zero.mpr hpol, ?_⟩
    unfold secantParam
    rw [hQu, zero_smul, zero_sub, neg_smul]

private theorem main_proof : type_of% @OMA.S_mo_134744.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ Q hdeg
    exact degenerate_not_anisotropic Q hdeg
  · intro K V _ _ _ _ _ Q hdim hnd
    exact diagonalize_quaternary Q hdim hnd
  · intro K _ w
    exact binary_isotropic_iff w
  · intro K _ w
    exact schicho_pilnikova_split w
  · intro K _ _ w t x y hxne hx hyne hy
    exact glue_ternary_solutions_spec w t x y hxne hx hyne hy
  · intro K _ w c hc
    exact square_disc_reduction w c hc
  · intro K V _ _ _ Q v₀ hv₀
    exact secant_param_spec Q v₀ hv₀

end OMA.P_mo_134744

theorem OMA.solution : type_of% @OMA.S_mo_134744.main :=
  OMA.P_mo_134744.main_proof
