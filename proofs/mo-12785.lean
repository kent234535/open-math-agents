import OMAStatements.S_mo_12785
import Mathlib.Analysis.Real.Sqrt

open OMA.S_mo_12785

namespace OMA.P_mo_12785

private lemma list_prod_map_conj {G : Type*} [Group G] (u : G) (l : List G) :
    (l.map (fun x => u * x * u⁻¹)).prod = u * l.prod * u⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp [mul_assoc]

private noncomputable def diagConj_equiv_freeRep (G : Type) [Group G] (n : ℕ) :
    Quotient (diagConjSetoid G n) ≃ Quotient (freeRepConjSetoid G n) where
  toFun := Quotient.lift (fun g => Quotient.mk (freeRepConjSetoid G n) (FreeGroup.lift g))
    (fun x y ⟨u, hu⟩ => Quotient.sound ⟨u, fun w => by
      refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
      · simp
      · intro i; simpa using hu i
      · intro i _
        simp [← hu i, mul_assoc]
      · intro w₁ w₂ h₁ h₂
        simp [← h₁, ← h₂, mul_assoc]⟩)
  invFun := Quotient.lift
    (fun φ => Quotient.mk (diagConjSetoid G n) (fun i => φ (FreeGroup.of i)))
    (fun φ ψ ⟨u, hu⟩ => Quotient.sound ⟨u, fun i => hu (FreeGroup.of i)⟩)
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun g => ?_)
    apply congrArg (Quotient.mk (diagConjSetoid G n))
    funext i
    simp
  right_inv := by
    intro q
    refine Quotient.inductionOn q (fun φ => ?_)
    apply congrArg (Quotient.mk (freeRepConjSetoid G n))
    apply FreeGroup.ext_hom
    intro i
    simp

private lemma ofFn_snoc_prod {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) (a : G) :
    (List.ofFn (Fin.snoc g a)).prod = (List.ofFn g).prod * a := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.snoc_last]
  simp only [Fin.snoc_castSucc]

private noncomputable def diagConj_equiv_prodOne (G : Type) [Group G] (n : ℕ) :
    Quotient (diagConjSetoid G n) ≃ Quotient (prodOneConjSetoid G n) where
  toFun := Quotient.lift
    (fun g => Quotient.mk (prodOneConjSetoid G n)
      ⟨Fin.snoc g (List.ofFn g).prod⁻¹, by rw [ofFn_snoc_prod, mul_inv_cancel]⟩)
    (fun x y ⟨u, hu⟩ => Quotient.sound ⟨u, fun i => by
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        have hlist : List.ofFn y = (List.ofFn x).map (fun a => u * a * u⁻¹) := by
          rw [← List.ofFn_comp']
          congr 1
          funext j
          exact (hu j).symm
        rw [hlist, list_prod_map_conj]
        simp [mul_assoc]
      · intro j
        simp only [Fin.snoc_castSucc]
        exact hu j⟩)
  invFun := Quotient.lift
    (fun x => Quotient.mk (diagConjSetoid G n) (fun i => x.1 i.castSucc))
    (fun x y ⟨u, hu⟩ => Quotient.sound ⟨u, fun i => hu i.castSucc⟩)
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun g => ?_)
    apply congrArg (Quotient.mk (diagConjSetoid G n))
    funext i
    simp
  right_inv := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    apply congrArg (Quotient.mk (prodOneConjSetoid G n))
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]
      have hx : (List.ofFn (fun j : Fin n => x.1 j.castSucc)).prod * x.1 (Fin.last n) = 1 := by
        have h := x.2
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h
        exact h
      exact (eq_inv_of_mul_eq_one_right hx).symm
    · intro j
      simp only [Fin.snoc_castSucc]

private lemma quat_inv_eq_star {u : Quaternion ℝ} (hu : u.normSq = 1) : u⁻¹ = star u := by
  rw [Quaternion.inv_def, hu, inv_one, one_smul]

private lemma quat_normSq_eq (q : Quaternion ℝ) :
    q.normSq = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [Quaternion.normSq_def', sq]

private lemma quat_conj_re {u q : Quaternion ℝ} (hu : u.normSq = 1) :
    (u * q * u⁻¹).re = q.re := by
  rw [quat_inv_eq_star hu]
  have hu' : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    rw [← quat_normSq_eq u]; exact hu
  have h : (u * q * star u).re = q.re * (u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2) := by
    simp; ring
  rw [h, hu', mul_one]

private lemma quat_re_bounds {q : Quaternion ℝ} (hq : q.normSq = 1) :
    -1 ≤ q.re ∧ q.re ≤ 1 := by
  have h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← quat_normSq_eq q]; exact hq
  have hsq : q.re ^ 2 ≤ 1 := by linarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  constructor <;> nlinarith

private lemma quat_conj_of_re_eq {q₁ q₂ : Quaternion ℝ}
    (h₁ : q₁.normSq = 1) (h₂ : q₂.normSq = 1) (hre : q₁.re = q₂.re) :
    ∃ u : Quaternion ℝ, u.normSq = 1 ∧ u * q₁ * u⁻¹ = q₂ := by
  have h1' : q₁.re ^ 2 + q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 = 1 := by
    rw [← quat_normSq_eq]; exact h₁
  have h2' : q₂.re ^ 2 + q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2 = 1 := by
    rw [← quat_normSq_eq]; exact h₂
  have him : q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 = q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2 := by
    rw [hre] at h1'; linarith
  by_cases hsum : q₁.imI + q₂.imI = 0 ∧ q₁.imJ + q₂.imJ = 0 ∧ q₁.imK + q₂.imK = 0
  · rcases hsum with ⟨hi, hj, hk⟩
    by_cases hij : q₁.imI = 0 ∧ q₁.imJ = 0
    · let u : Quaternion ℝ := ⟨0, 1, 0, 0⟩
      have hu : u.normSq = 1 := by rw [quat_normSq_eq]; dsimp [u]; norm_num
      refine ⟨u, hu, ?_⟩
      rw [quat_inv_eq_star hu]
      ext <;> (simp; dsimp [u]; linarith)
    · let s : ℝ := q₁.imI ^ 2 + q₁.imJ ^ 2
      have hs : 0 < s := by
        by_contra hle
        have hs0 : q₁.imI ^ 2 + q₁.imJ ^ 2 = 0 := by
          linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ]
        have hi0 : q₁.imI = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ])
        have hj0 : q₁.imJ = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ])
        exact hij ⟨hi0, hj0⟩
      let r : ℝ := Real.sqrt s
      have hr : 0 < r := Real.sqrt_pos.mpr hs
      have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
      let u : Quaternion ℝ := ⟨0, -q₁.imJ / r, q₁.imI / r, 0⟩
      have hu : u.normSq = 1 := by
        rw [quat_normSq_eq]
        dsimp [u]
        have hr0 : r ≠ 0 := hr.ne'
        field_simp [hr0]
        rw [hr2]; dsimp [s]; ring
      refine ⟨u, hu, ?_⟩
      rw [quat_inv_eq_star hu]
      have hr0 : r ≠ 0 := hr.ne'
      have hq2i : q₂.imI = -q₁.imI := by linarith
      have hq2j : q₂.imJ = -q₁.imJ := by linarith
      have hq2k : q₂.imK = -q₁.imK := by linarith
      ext
      · simp; dsimp [u]; field_simp [hr0]; rw [hr2, hre]; dsimp [s]; ring
      · simp; dsimp [u]; field_simp [hr0]; rw [hr2, hq2i]; dsimp [s]; ring
      · simp; dsimp [u]; field_simp [hr0]; rw [hr2, hq2j]; dsimp [s]; ring
      · simp; dsimp [u]; field_simp [hr0]; rw [hr2, hq2k]; dsimp [s]; ring
  · let a := q₁.imI + q₂.imI
    let b := q₁.imJ + q₂.imJ
    let c := q₁.imK + q₂.imK
    let s : ℝ := a ^ 2 + b ^ 2 + c ^ 2
    have hs : 0 < s := by
      by_contra hle
      have hs0 : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by
        linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
      have ha : a = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
      have hb : b = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
      have hc : c = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
      exact hsum ⟨ha, hb, hc⟩
    let r : ℝ := Real.sqrt s
    have hr : 0 < r := Real.sqrt_pos.mpr hs
    have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
    let u : Quaternion ℝ := ⟨0, a / r, b / r, c / r⟩
    have hu : u.normSq = 1 := by
      rw [quat_normSq_eq]
      dsimp [u]
      have hr0 : r ≠ 0 := hr.ne'
      field_simp [hr0]
      rw [hr2]; dsimp [s]; ring
    refine ⟨u, hu, ?_⟩
    rw [quat_inv_eq_star hu]
    have hr0 : r ≠ 0 := hr.ne'
    ext
    · simp; dsimp [u]; field_simp [hr0]; rw [hr2, hre]; dsimp [s]; ring
    · have h : (u * q₁ * star u).imI * s =
          q₂.imI * s + a * (q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 -
            (q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2)) := by
        simp; dsimp [u]; field_simp [hr0]; rw [hr2]; dsimp [s, a, b, c]; ring
      rw [him, sub_self, mul_zero, add_zero] at h
      exact mul_right_cancel₀ hs.ne' h
    · have h : (u * q₁ * star u).imJ * s =
          q₂.imJ * s + b * (q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 -
            (q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2)) := by
        simp; dsimp [u]; field_simp [hr0]; rw [hr2]; dsimp [s, a, b, c]; ring
      rw [him, sub_self, mul_zero, add_zero] at h
      exact mul_right_cancel₀ hs.ne' h
    · have h : (u * q₁ * star u).imK * s =
          q₂.imK * s + c * (q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 -
            (q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2)) := by
        simp; dsimp [u]; field_simp [hr0]; rw [hr2]; dsimp [s, a, b, c]; ring
      rw [him, sub_self, mul_zero, add_zero] at h
      exact mul_right_cancel₀ hs.ne' h

private noncomputable def unitQuat_equiv_Icc :
    Quotient unitQuatConjSetoid ≃ {c : ℝ // -1 ≤ c ∧ c ≤ 1} where
  toFun := Quotient.lift (fun x => ⟨x.1.re, quat_re_bounds x.2⟩)
    (fun x y ⟨u, hu, hxy⟩ => Subtype.ext (by change x.1.re = y.1.re; rw [← hxy, quat_conj_re hu]))
  invFun := fun c =>
    let q : Quaternion ℝ := ⟨c.1, Real.sqrt (1 - c.1 ^ 2), 0, 0⟩
    Quotient.mk unitQuatConjSetoid ⟨q, by
      rw [quat_normSq_eq]
      have hnn : 0 ≤ 1 - c.1 ^ 2 := by nlinarith [c.2.1, c.2.2]
      dsimp [q]
      simp [Real.sq_sqrt hnn]⟩
  left_inv := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    let qx : Quaternion ℝ := ⟨x.1.re, Real.sqrt (1 - x.1.re ^ 2), 0, 0⟩
    have hnn : 0 ≤ 1 - x.1.re ^ 2 := by
      have hb := quat_re_bounds x.2
      nlinarith [hb.1, hb.2]
    have hn : qx.normSq = 1 := by
      rw [quat_normSq_eq]; dsimp [qx]; simp [Real.sq_sqrt hnn]
    exact quat_conj_of_re_eq hn x.2 rfl
  right_inv := by
    intro c
    ext
    rfl

private lemma su2_triple_prod_eq_star {q₁ q₂ q₃ : Quaternion ℝ}
    (h₁ : q₁.normSq = 1) (h₂ : q₂.normSq = 1) (hprod : q₁ * q₂ * q₃ = 1) :
    q₃ = star (q₁ * q₂) := by
  have h12 : (q₁ * q₂).normSq = 1 := by simp [h₁, h₂]
  have h12_ne : q₁ * q₂ ≠ 0 := fun h0 => by simp [h0] at h12
  have hinv : q₃ = (q₁ * q₂)⁻¹ := by
    calc q₃ = (q₁ * q₂)⁻¹ * (q₁ * q₂ * q₃) := by
          rw [← mul_assoc, inv_mul_cancel₀ h12_ne, one_mul]
      _ = (q₁ * q₂)⁻¹ := by rw [hprod, mul_one]
  rw [hinv, quat_inv_eq_star h12]

private lemma su2_triple_mem_polytope {q₁ q₂ : Quaternion ℝ}
    (h₁ : q₁.normSq = 1) (h₂ : q₂.normSq = 1) :
    (q₁.re, q₂.re, (q₁ * q₂).re) ∈ su2TriplePolytope := by
  have hb1 := quat_re_bounds h₁
  have hb2 := quat_re_bounds h₂
  have h12 : (q₁ * q₂).normSq = 1 := by simp [h₁, h₂]
  have hb3 := quat_re_bounds h12
  refine ⟨hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, ?_⟩
  have h1' : q₁.re ^ 2 + q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 = 1 := by
    rw [← quat_normSq_eq]; exact h₁
  have h2' : q₂.re ^ 2 + q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2 = 1 := by
    rw [← quat_normSq_eq]; exact h₂
  have hm1 : 1 - q₁.re ^ 2 = q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 := by linarith
  have hm2 : 1 - q₂.re ^ 2 = q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2 := by linarith
  have hmul : (q₁ * q₂).re =
      q₁.re * q₂.re - q₁.imI * q₂.imI - q₁.imJ * q₂.imJ - q₁.imK * q₂.imK := by
    simp
  have hlag : 1 - (q₁.re ^ 2 + q₂.re ^ 2 + (q₁ * q₂).re ^ 2 -
        2 * q₁.re * q₂.re * (q₁ * q₂).re) =
      (q₁.imJ * q₂.imK - q₁.imK * q₂.imJ) ^ 2 +
      (q₁.imK * q₂.imI - q₁.imI * q₂.imK) ^ 2 +
      (q₁.imI * q₂.imJ - q₁.imJ * q₂.imI) ^ 2 := by
    rw [hmul]
    calc 1 - (q₁.re ^ 2 + q₂.re ^ 2 +
          (q₁.re * q₂.re - q₁.imI * q₂.imI - q₁.imJ * q₂.imJ - q₁.imK * q₂.imK) ^ 2 -
          2 * q₁.re * q₂.re *
            (q₁.re * q₂.re - q₁.imI * q₂.imI - q₁.imJ * q₂.imJ - q₁.imK * q₂.imK))
        = (1 - q₁.re ^ 2) * (1 - q₂.re ^ 2) -
          (q₁.imI * q₂.imI + q₁.imJ * q₂.imJ + q₁.imK * q₂.imK) ^ 2 := by ring
      _ = (q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2) * (q₂.imI ^ 2 + q₂.imJ ^ 2 + q₂.imK ^ 2) -
          (q₁.imI * q₂.imI + q₁.imJ * q₂.imJ + q₁.imK * q₂.imK) ^ 2 := by rw [hm1, hm2]
      _ = (q₁.imJ * q₂.imK - q₁.imK * q₂.imJ) ^ 2 +
          (q₁.imK * q₂.imI - q₁.imI * q₂.imK) ^ 2 +
          (q₁.imI * q₂.imJ - q₁.imJ * q₂.imI) ^ 2 := by ring
  linarith [sq_nonneg (q₁.imJ * q₂.imK - q₁.imK * q₂.imJ),
    sq_nonneg (q₁.imK * q₂.imI - q₁.imI * q₂.imK),
    sq_nonneg (q₁.imI * q₂.imJ - q₁.imJ * q₂.imI), hlag]

private lemma su2_triple_realizable (c₁ c₂ c₃ : ℝ) :
    (∃ q₁ q₂ q₃ : Quaternion ℝ,
      q₁.normSq = 1 ∧ q₂.normSq = 1 ∧ q₃.normSq = 1 ∧
      q₁ * q₂ * q₃ = 1 ∧ q₁.re = c₁ ∧ q₂.re = c₂ ∧ q₃.re = c₃) ↔
    (c₁, c₂, c₃) ∈ su2TriplePolytope := by
  constructor
  · rintro ⟨q₁, q₂, q₃, h₁, h₂, _, hprod, rfl, rfl, rfl⟩
    have hq3 := su2_triple_prod_eq_star h₁ h₂ hprod
    have hre3 : q₃.re = (q₁ * q₂).re := by rw [hq3]; simp; ring
    rw [hre3]
    exact su2_triple_mem_polytope h₁ h₂
  · rintro ⟨hc1l, hc1u, hc2l, hc2u, _, _, hpoly⟩
    have h1nn : 0 ≤ 1 - c₁ ^ 2 := by nlinarith
    have h2nn : 0 ≤ 1 - c₂ ^ 2 := by nlinarith
    by_cases h1z : 1 - c₁ ^ 2 = 0
    · have h3eq : c₃ = c₁ * c₂ := by
        have hsq : (c₃ - c₁ * c₂) ^ 2 ≤ 0 := by nlinarith
        nlinarith [sq_nonneg (c₃ - c₁ * c₂)]
      let q₁ : Quaternion ℝ := ⟨c₁, 0, 0, 0⟩
      let q₂ : Quaternion ℝ := ⟨c₂, Real.sqrt (1 - c₂ ^ 2), 0, 0⟩
      let q₃ : Quaternion ℝ := star (q₁ * q₂)
      have hq1 : q₁.normSq = 1 := by rw [quat_normSq_eq]; dsimp [q₁]; linarith
      have hq2 : q₂.normSq = 1 := by
        rw [quat_normSq_eq]; dsimp [q₂]; simp [Real.sq_sqrt h2nn]
      have h12 : (q₁ * q₂).normSq = 1 := by simp [hq1, hq2]
      have h12_ne : q₁ * q₂ ≠ 0 := fun h0 => by simp [h0] at h12
      refine ⟨q₁, q₂, q₃, hq1, hq2, by simp [q₃, hq1, hq2], ?_, rfl, rfl, ?_⟩
      · dsimp [q₃]; rw [← quat_inv_eq_star h12, mul_inv_cancel₀ h12_ne]
      · have hre : q₃.re =
            q₁.re * q₂.re - q₁.imI * q₂.imI - q₁.imJ * q₂.imJ - q₁.imK * q₂.imK := by
          dsimp [q₃]; simp; ring
        rw [hre]; dsimp [q₁, q₂]; linarith
    · have h1pos : 0 < 1 - c₁ ^ 2 := lt_of_le_of_ne h1nn (Ne.symm h1z)
      let r₁ : ℝ := Real.sqrt (1 - c₁ ^ 2)
      have hr1 : 0 < r₁ := Real.sqrt_pos.mpr h1pos
      have hr1sq : r₁ ^ 2 = 1 - c₁ ^ 2 := Real.sq_sqrt h1nn
      let x : ℝ := (c₁ * c₂ - c₃) / r₁
      have hx_le : x ^ 2 ≤ 1 - c₂ ^ 2 := by
        have hnum : (c₁ * c₂ - c₃) ^ 2 ≤ (1 - c₁ ^ 2) * (1 - c₂ ^ 2) := by nlinarith
        dsimp [x]
        rw [div_pow, hr1sq]
        exact (div_le_iff₀ h1pos).mpr (by linarith)
      have hynn : 0 ≤ 1 - c₂ ^ 2 - x ^ 2 := by linarith
      let y : ℝ := Real.sqrt (1 - c₂ ^ 2 - x ^ 2)
      let q₁ : Quaternion ℝ := ⟨c₁, r₁, 0, 0⟩
      let q₂ : Quaternion ℝ := ⟨c₂, x, y, 0⟩
      let q₃ : Quaternion ℝ := star (q₁ * q₂)
      have hq1 : q₁.normSq = 1 := by
        rw [quat_normSq_eq]; dsimp [q₁]; linarith [hr1sq]
      have hq2 : q₂.normSq = 1 := by
        rw [quat_normSq_eq]; dsimp [q₂, y]; rw [Real.sq_sqrt hynn]; ring
      have h12 : (q₁ * q₂).normSq = 1 := by simp [hq1, hq2]
      have h12_ne : q₁ * q₂ ≠ 0 := fun h0 => by simp [h0] at h12
      refine ⟨q₁, q₂, q₃, hq1, hq2, by simp [q₃, hq1, hq2], ?_, rfl, rfl, ?_⟩
      · dsimp [q₃]; rw [← quat_inv_eq_star h12, mul_inv_cancel₀ h12_ne]
      · have hre : q₃.re =
            q₁.re * q₂.re - q₁.imI * q₂.imI - q₁.imJ * q₂.imJ - q₁.imK * q₂.imK := by
          dsimp [q₃]; simp; ring
        rw [hre]
        dsimp [q₁, q₂, x]
        have hr1_ne : r₁ ≠ 0 := hr1.ne'
        field_simp [hr1_ne]
        ring

private lemma quat_conj_ab {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (q : Quaternion ℝ) :
    let u : Quaternion ℝ := ⟨a, b, 0, 0⟩
    u * q * star u =
      ⟨q.re, q.imI, (a ^ 2 - b ^ 2) * q.imJ - (2 * a * b) * q.imK,
        (2 * a * b) * q.imJ + (a ^ 2 - b ^ 2) * q.imK⟩ := by
  intro u
  ext
  · have h : (u * q * star u).re = q.re * (a ^ 2 + b ^ 2) := by simp; dsimp [u]; ring
    rw [h, hab, mul_one]
  · have h : (u * q * star u).imI = q.imI * (a ^ 2 + b ^ 2) := by simp; dsimp [u]; ring
    rw [h, hab, mul_one]
  · simp; dsimp [u]; ring
  · simp; dsimp [u]; ring

private lemma su2_pair_conj_same_first {q₁ q₂ q₂' : Quaternion ℝ}
    (h₁ : q₁.normSq = 1) (h₂ : q₂.normSq = 1) (h₂' : q₂'.normSq = 1)
    (hre2 : q₂.re = q₂'.re) (hre12 : (q₁ * q₂).re = (q₁ * q₂').re) :
    ∃ v : Quaternion ℝ, v.normSq = 1 ∧ v * q₁ * v⁻¹ = q₁ ∧ v * q₂ * v⁻¹ = q₂' := by
  by_cases hcent : q₁.imI = 0 ∧ q₁.imJ = 0 ∧ q₁.imK = 0
  · obtain ⟨v, hv, hv2⟩ := quat_conj_of_re_eq h₂ h₂' hre2
    refine ⟨v, hv, ?_, hv2⟩
    rw [quat_inv_eq_star hv]
    have hv' : v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
      rw [← quat_normSq_eq]; exact hv
    ext <;> simp [hcent.1, hcent.2.1, hcent.2.2]
    · calc v.re * q₁.re * v.re + v.imI * q₁.re * v.imI +
            v.imJ * q₁.re * v.imJ + v.imK * q₁.re * v.imK
          = q₁.re * (v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2) := by ring
        _ = q₁.re := by rw [hv', mul_one]
    · ring
    · ring
    · ring
  · have h1' : q₁.re ^ 2 + q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 = 1 := by
      rw [← quat_normSq_eq]; exact h₁
    have h1pos : 0 < 1 - q₁.re ^ 2 := by
      by_contra hle
      have him0 : q₁.imI ^ 2 + q₁.imJ ^ 2 + q₁.imK ^ 2 = 0 := by
        linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ, sq_nonneg q₁.imK]
      have hi : q₁.imI = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ, sq_nonneg q₁.imK])
      have hj : q₁.imJ = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ, sq_nonneg q₁.imK])
      have hk : q₁.imK = 0 :=
        sq_eq_zero_iff.mp (by linarith [sq_nonneg q₁.imI, sq_nonneg q₁.imJ, sq_nonneg q₁.imK])
      exact hcent ⟨hi, hj, hk⟩
    let r : ℝ := Real.sqrt (1 - q₁.re ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr h1pos
    have hrsq : r ^ 2 = 1 - q₁.re ^ 2 := Real.sq_sqrt h1pos.le
    let p₁ : Quaternion ℝ := ⟨q₁.re, r, 0, 0⟩
    have hp₁ : p₁.normSq = 1 := by rw [quat_normSq_eq]; dsimp [p₁]; linarith
    obtain ⟨w, hw, hw1⟩ := quat_conj_of_re_eq h₁ hp₁ rfl
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    let p₂ : Quaternion ℝ := w * q₂ * w⁻¹
    let p₂' : Quaternion ℝ := w * q₂' * w⁻¹
    have hp₂ : p₂.normSq = 1 := by simp [p₂, hw, h₂]
    have hp₂' : p₂'.normSq = 1 := by simp [p₂', hw, h₂']
    have hpre2 : p₂.re = p₂'.re := by
      rw [quat_conj_re hw, quat_conj_re hw, hre2]
    have hpre12 : (p₁ * p₂).re = (p₁ * p₂').re := by
      have hmul1 : p₁ * p₂ = w * (q₁ * q₂) * w⁻¹ := by
        dsimp [p₂]; rw [← hw1]; simp only [mul_assoc]
        rw [← mul_assoc w⁻¹ w, inv_mul_cancel₀ hw0, one_mul]
      have hmul2 : p₁ * p₂' = w * (q₁ * q₂') * w⁻¹ := by
        dsimp [p₂']; rw [← hw1]; simp only [mul_assoc]
        rw [← mul_assoc w⁻¹ w, inv_mul_cancel₀ hw0, one_mul]
      rw [hmul1, hmul2, quat_conj_re hw, quat_conj_re hw, hre12]
    have hpimI : p₂.imI = p₂'.imI := by
      have hm1 : (p₁ * p₂).re =
          p₁.re * p₂.re - p₁.imI * p₂.imI - p₁.imJ * p₂.imJ - p₁.imK * p₂.imK := by
        simp
      have hm2 : (p₁ * p₂').re =
          p₁.re * p₂'.re - p₁.imI * p₂'.imI - p₁.imJ * p₂'.imJ - p₁.imK * p₂'.imK := by
        simp
      rw [hm1, hm2] at hpre12
      dsimp [p₁] at hpre12
      have hmul_eq : r * p₂.imI = r * p₂'.imI := by
        rw [hpre2] at hpre12; linarith
      exact mul_left_cancel₀ hr.ne' hmul_eq
    have hp2' : p₂.re ^ 2 + p₂.imI ^ 2 + p₂.imJ ^ 2 + p₂.imK ^ 2 = 1 := by
      rw [← quat_normSq_eq]; exact hp₂
    have hp2'' : p₂'.re ^ 2 + p₂'.imI ^ 2 + p₂'.imJ ^ 2 + p₂'.imK ^ 2 = 1 := by
      rw [← quat_normSq_eq]; exact hp₂'
    have hR2eq : p₂.imJ ^ 2 + p₂.imK ^ 2 = p₂'.imJ ^ 2 + p₂'.imK ^ 2 := by
      rw [hpre2, hpimI] at hp2'; linarith
    have hstep : ∃ u₂ : Quaternion ℝ, u₂.normSq = 1 ∧
        u₂ * p₁ * u₂⁻¹ = p₁ ∧ u₂ * p₂ * u₂⁻¹ = p₂' := by
      let R2 : ℝ := p₂.imJ ^ 2 + p₂.imK ^ 2
      by_cases hR2 : R2 = 0
      · have hj1 : p₂.imJ = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg p₂.imJ, sq_nonneg p₂.imK])
        have hk1 : p₂.imK = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg p₂.imJ, sq_nonneg p₂.imK])
        have hj2 : p₂'.imJ = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg p₂'.imJ, sq_nonneg p₂'.imK, hR2eq])
        have hk2 : p₂'.imK = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg p₂'.imJ, sq_nonneg p₂'.imK, hR2eq])
        refine ⟨1, by simp, by simp, ?_⟩
        simp only [one_mul, inv_one, mul_one]
        ext
        · exact hpre2
        · exact hpimI
        · linarith
        · linarith
      · have hR2pos : 0 < R2 := lt_of_le_of_ne
          (by linarith [sq_nonneg p₂.imJ, sq_nonneg p₂.imK]) (Ne.symm hR2)
        let α : ℝ := (p₂.imJ * p₂'.imJ + p₂.imK * p₂'.imK) / R2
        let β : ℝ := (p₂.imJ * p₂'.imK - p₂.imK * p₂'.imJ) / R2
        have hαβ : α ^ 2 + β ^ 2 = 1 := by
          dsimp [α, β, R2]
          have hne : p₂.imJ ^ 2 + p₂.imK ^ 2 ≠ 0 := hR2pos.ne'
          field_simp [hne]
          calc _ = (p₂.imJ * p₂'.imJ + p₂.imK * p₂'.imK) ^ 2 +
                (p₂.imJ * p₂'.imK - p₂.imK * p₂'.imJ) ^ 2 := by ring
            _ = (p₂.imJ ^ 2 + p₂.imK ^ 2) * (p₂'.imJ ^ 2 + p₂'.imK ^ 2) := by ring
            _ = (p₂.imJ ^ 2 + p₂.imK ^ 2) ^ 2 := by rw [← hR2eq]; ring
        have hrotJ : α * p₂.imJ - β * p₂.imK = p₂'.imJ := by
          dsimp [α, β, R2]
          have hne : p₂.imJ ^ 2 + p₂.imK ^ 2 ≠ 0 := hR2pos.ne'
          field_simp [hne]
          ring
        have hrotK : β * p₂.imJ + α * p₂.imK = p₂'.imK := by
          dsimp [α, β, R2]
          have hne : p₂.imJ ^ 2 + p₂.imK ^ 2 ≠ 0 := hR2pos.ne'
          field_simp [hne]
          ring
        by_cases hα : α = -1
        · have hβ : β = 0 := by
            have hb2 : β ^ 2 = 0 := by rw [hα] at hαβ; linarith
            exact sq_eq_zero_iff.mp hb2
          let u₂ : Quaternion ℝ := ⟨0, 1, 0, 0⟩
          have hu₂ : u₂.normSq = 1 := by rw [quat_normSq_eq]; dsimp [u₂]; norm_num
          have hab01 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
          refine ⟨u₂, hu₂, ?_, ?_⟩
          · rw [quat_inv_eq_star hu₂, quat_conj_ab hab01 p₁]
            ext <;> simp [p₁]
          · rw [quat_inv_eq_star hu₂, quat_conj_ab hab01 p₂]
            ext <;> simp
            · exact hpre2
            · exact hpimI
            · rw [hα, hβ] at hrotJ; linarith
            · rw [hα, hβ] at hrotK; linarith
        · have h1α : 0 < (1 + α) / 2 := by
            have hle : -1 ≤ α := by
              have hα2 : α ^ 2 ≤ 1 := by linarith [sq_nonneg β]
              nlinarith only [hα2]
            have hlt : -1 < α := lt_of_le_of_ne hle (Ne.symm hα)
            linarith
          let a : ℝ := Real.sqrt ((1 + α) / 2)
          have ha : 0 < a := Real.sqrt_pos.mpr h1α
          have hasq : a ^ 2 = (1 + α) / 2 := Real.sq_sqrt h1α.le
          let b : ℝ := β / (2 * a)
          have hab_sum : a ^ 2 + b ^ 2 = 1 := by
            dsimp [b]
            have ha0 : a ≠ 0 := ha.ne'
            field_simp [ha0]
            have h4 : 4 * (a ^ 2) ^ 2 + β ^ 2 = 4 * a ^ 2 := by
              rw [hasq]
              have hβ2 : β ^ 2 = 1 - α ^ 2 := by linarith
              rw [hβ2]; ring
            linarith [h4]
          have hab_diff : a ^ 2 - b ^ 2 = α := by linarith [hab_sum, hasq]
          have hab_prod : 2 * a * b = β := by
            dsimp [b]
            have ha0 : a ≠ 0 := ha.ne'
            field_simp [ha0]
          let u₂ : Quaternion ℝ := ⟨a, b, 0, 0⟩
          have hu₂ : u₂.normSq = 1 := by
            rw [quat_normSq_eq]; dsimp [u₂]; linarith [hab_sum]
          refine ⟨u₂, hu₂, ?_, ?_⟩
          · rw [quat_inv_eq_star hu₂, quat_conj_ab hab_sum p₁]
            ext <;> simp [p₁]
          · rw [quat_inv_eq_star hu₂, quat_conj_ab hab_sum p₂]
            ext
            · exact hpre2
            · exact hpimI
            · dsimp only; rw [hab_diff, hab_prod]; exact hrotJ
            · dsimp only; rw [hab_diff, hab_prod]; exact hrotK
    obtain ⟨u₂, hu₂, hu₂1, hu₂2⟩ := hstep
    refine ⟨w⁻¹ * u₂ * w, by simp [hw, hu₂], ?_, ?_⟩
    · rw [mul_inv_rev, mul_inv_rev, inv_inv]
      calc w⁻¹ * u₂ * w * q₁ * (w⁻¹ * (u₂⁻¹ * w))
          = w⁻¹ * (u₂ * (w * q₁ * w⁻¹) * u₂⁻¹) * w := by simp only [mul_assoc]
        _ = w⁻¹ * (w * q₁ * w⁻¹) * w := by rw [hw1, hu₂1, ← hw1]
        _ = q₁ := by
            simp only [mul_assoc]
            rw [← mul_assoc w⁻¹ w, inv_mul_cancel₀ hw0, one_mul, mul_one]
    · rw [mul_inv_rev, mul_inv_rev, inv_inv]
      calc w⁻¹ * u₂ * w * q₂ * (w⁻¹ * (u₂⁻¹ * w))
          = w⁻¹ * (u₂ * p₂ * u₂⁻¹) * w := by dsimp [p₂]; simp only [mul_assoc]
        _ = w⁻¹ * p₂' * w := by rw [hu₂2]
        _ = q₂' := by
            dsimp [p₂']
            simp only [mul_assoc]
            rw [← mul_assoc w⁻¹ w, inv_mul_cancel₀ hw0, one_mul, mul_one]

private lemma su2_pair_conj_iff {q₁ q₂ q₁' q₂' : Quaternion ℝ}
    (h₁ : q₁.normSq = 1) (h₂ : q₂.normSq = 1)
    (h₁' : q₁'.normSq = 1) (h₂' : q₂'.normSq = 1) :
    (∃ u : Quaternion ℝ, u.normSq = 1 ∧
      u * q₁ * u⁻¹ = q₁' ∧ u * q₂ * u⁻¹ = q₂') ↔
    (q₁.re = q₁'.re ∧ q₂.re = q₂'.re ∧ (q₁ * q₂).re = (q₁' * q₂').re) := by
  constructor
  · rintro ⟨u, hu, h1, h2⟩
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
    refine ⟨?_, ?_, ?_⟩
    · rw [← h1, quat_conj_re hu]
    · rw [← h2, quat_conj_re hu]
    · have h12 : u * (q₁ * q₂) * u⁻¹ = q₁' * q₂' := by
        rw [← h1, ← h2]
        simp only [mul_assoc]
        rw [← mul_assoc u⁻¹ u, inv_mul_cancel₀ hu0, one_mul]
      rw [← h12, quat_conj_re hu]
  · rintro ⟨hre1, hre2, hre12⟩
    obtain ⟨u₁, hu₁, hu₁1⟩ := quat_conj_of_re_eq h₁ h₁' hre1
    have hu₁0 : u₁ ≠ 0 := fun h0 => by simp [h0] at hu₁
    let r₂ : Quaternion ℝ := u₁ * q₂ * u₁⁻¹
    have hr₂ : r₂.normSq = 1 := by simp [r₂, hu₁, h₂]
    have hre_r₂ : r₂.re = q₂'.re := by rw [quat_conj_re hu₁, hre2]
    have hre_1r2 : (q₁' * r₂).re = (q₁' * q₂').re := by
      have hmul : q₁' * r₂ = u₁ * (q₁ * q₂) * u₁⁻¹ := by
        dsimp [r₂]; rw [← hu₁1]; simp only [mul_assoc]
        rw [← mul_assoc u₁⁻¹ u₁, inv_mul_cancel₀ hu₁0, one_mul]
      rw [hmul, quat_conj_re hu₁, hre12]
    obtain ⟨v, hv, hv1, hv2⟩ := su2_pair_conj_same_first h₁' hr₂ h₂' hre_r₂ hre_1r2
    refine ⟨v * u₁, by simp [hv, hu₁], ?_, ?_⟩
    · rw [mul_inv_rev]; simp only [mul_assoc]
      calc v * (u₁ * (q₁ * (u₁⁻¹ * v⁻¹)))
          = v * (u₁ * q₁ * u₁⁻¹) * v⁻¹ := by simp only [mul_assoc]
        _ = q₁' := by rw [hu₁1, hv1]
    · rw [mul_inv_rev]; simp only [mul_assoc]
      calc v * (u₁ * (q₂ * (u₁⁻¹ * v⁻¹)))
          = v * r₂ * v⁻¹ := by dsimp [r₂]; simp only [mul_assoc]
        _ = q₂' := hv2

private lemma su2_triple_rigidity (q₁ q₂ q₃ q₁' q₂' q₃' : Quaternion ℝ)
    (h₁ : q₁.normSq = 1) (h₂ : q₂.normSq = 1) (_h₃ : q₃.normSq = 1)
    (h₁' : q₁'.normSq = 1) (h₂' : q₂'.normSq = 1) (_h₃' : q₃'.normSq = 1)
    (hp : q₁ * q₂ * q₃ = 1) (hp' : q₁' * q₂' * q₃' = 1) :
    (∃ u : Quaternion ℝ, u.normSq = 1 ∧
      u * q₁ * u⁻¹ = q₁' ∧ u * q₂ * u⁻¹ = q₂' ∧ u * q₃ * u⁻¹ = q₃') ↔
    q₁.re = q₁'.re ∧ q₂.re = q₂'.re ∧ q₃.re = q₃'.re := by
  have hq3 := su2_triple_prod_eq_star h₁ h₂ hp
  have hq3' := su2_triple_prod_eq_star h₁' h₂' hp'
  have hre3 : q₃.re = (q₁ * q₂).re := by rw [hq3]; simp; ring
  have hre3' : q₃'.re = (q₁' * q₂').re := by rw [hq3']; simp; ring
  constructor
  · rintro ⟨u, hu, c1, c2, c3⟩
    exact ⟨by rw [← c1, quat_conj_re hu],
      by rw [← c2, quat_conj_re hu],
      by rw [← c3, quat_conj_re hu]⟩
  · rintro ⟨r1, r2, r3⟩
    rw [hre3, hre3'] at r3
    obtain ⟨u, hu, c1, c2⟩ := (su2_pair_conj_iff h₁ h₂ h₁' h₂').mpr ⟨r1, r2, r3⟩
    have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
    refine ⟨u, hu, c1, c2, ?_⟩
    have h12' : (q₁' * q₂').normSq = 1 := by simp [h₁', h₂']
    have h12'_ne : q₁' * q₂' ≠ 0 := fun h0 => by simp [h0] at h12'
    have hmul : (q₁' * q₂') * (u * q₃ * u⁻¹) = 1 := by
      rw [← c1, ← c2]
      calc u * q₁ * u⁻¹ * (u * q₂ * u⁻¹) * (u * q₃ * u⁻¹)
          = u * (q₁ * (u⁻¹ * u) * q₂ * (u⁻¹ * u) * q₃) * u⁻¹ := by simp only [mul_assoc]
        _ = u * (q₁ * q₂ * q₃) * u⁻¹ := by rw [inv_mul_cancel₀ hu0, mul_one, mul_one]
        _ = 1 := by rw [hp, mul_one, mul_inv_cancel₀ hu0]
    calc u * q₃ * u⁻¹
        = (q₁' * q₂')⁻¹ * ((q₁' * q₂') * (u * q₃ * u⁻¹)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h12'_ne, one_mul]
      _ = (q₁' * q₂')⁻¹ := by rw [hmul, mul_one]
      _ = q₃' := by rw [quat_inv_eq_star h12', hq3']

private noncomputable def unitQuatPair_equiv_polytope :
    Quotient unitQuatPairConjSetoid ≃ su2TriplePolytope := by
  let f : Quotient unitQuatPairConjSetoid → su2TriplePolytope :=
    Quotient.lift
      (fun x => ⟨(x.1.1.re, x.2.1.re, (x.1.1 * x.2.1).re),
        su2_triple_mem_polytope x.1.2 x.2.2⟩)
      (fun x y ⟨u, hu, h1, h2⟩ => Subtype.ext (by
        have hiff := (su2_pair_conj_iff x.1.2 x.2.2 y.1.2 y.2.2).mp ⟨u, hu, h1, h2⟩
        simp only [Prod.mk.injEq]
        exact hiff))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun x y hxy => ?_) hab
    apply Quotient.sound
    have heq : (x.1.1.re, x.2.1.re, (x.1.1 * x.2.1).re) =
        (y.1.1.re, y.2.1.re, (y.1.1 * y.2.1).re) := congrArg Subtype.val hxy
    simp only [Prod.mk.injEq] at heq
    exact (su2_pair_conj_iff x.1.2 x.2.2 y.1.2 y.2.2).mpr heq
  · rintro ⟨⟨c₁, c₂, c₃⟩, hmem⟩
    obtain ⟨q₁, q₂, q₃, h₁, h₂, _, hprod, rfl, rfl, rfl⟩ :=
      (su2_triple_realizable c₁ c₂ c₃).mpr hmem
    refine ⟨Quotient.mk unitQuatPairConjSetoid (⟨q₁, h₁⟩, ⟨q₂, h₂⟩), ?_⟩
    apply Subtype.ext
    have hq3 := su2_triple_prod_eq_star h₁ h₂ hprod
    have hre3 : q₃.re = (q₁ * q₂).re := by rw [hq3]; simp; ring
    simp [f, hre3]

end OMA.P_mo_12785

open OMA.P_mo_12785 in
theorem OMA.solution : type_of% @OMA.S_mo_12785.main := by
  refine ⟨?_, ⟨?_, ⟨unitQuat_equiv_Icc⟩⟩, ⟨su2_triple_realizable, su2_triple_rigidity,
    ⟨unitQuatPair_equiv_polytope⟩⟩⟩
  · intro G _ n
    exact ⟨⟨diagConj_equiv_freeRep G n⟩, ⟨diagConj_equiv_prodOne G n⟩⟩
  · intro q₁ q₂ h₁ h₂
    exact ⟨fun ⟨u, hu, hxy⟩ => by rw [← hxy, quat_conj_re hu], quat_conj_of_re_eq h₁ h₂⟩
