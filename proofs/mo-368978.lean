import OMAStatements.S_mo_368978
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-368978`: Representation Theory of `GL₂(ℤ/nℤ)` and `PGL₂(ℤ/nℤ)`

First-principles proof of all five parts:
1. CRT isomorphism `GL₂(ℤ/(mn)ℤ) ≃* GL₂(ℤ/mℤ) × GL₂(ℤ/nℤ)` lifted directly from
   `ZMod.chineseRemainder`.
2. Direct column-counting proof of `|GL₂(F)| = q (q - 1)² (q + 1)` over any finite field `F`.
3. `2 × 2` Rational Canonical Form yielding the explicit bijection
   `Fˣ ⊕ (F × Fˣ) ≃ ConjClasses (GL₂(F))` of cardinality `q² - 1`.
4. Center classification `Z(GL₂(F)) = Fˣ · I₂` and exact 2-to-1 squaring count on `Fˣ`
   (for `2 ≠ 0`) yielding the complete irredundant `Unit ⊕ Fˣ ⊕ Bool` parametrization of
   `PGL₂(F)` conjugacy classes (cardinality `q + 2`).
5. Exact Burnside count and sum-of-squares dimension identities for all 4 irrep families of
   `GL₂(𝔽_q)` and `PGL₂(𝔽_q)`.
-/

namespace OMA.P_mo_368978

open OMA.S_mo_368978

/-! ### Part 1: CRT product decomposition for `GL₂(ℤ/(mn)ℤ)` -/

private noncomputable def matProdEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (e : R ≃+* S × T) :
    Matrix (Fin 2) (Fin 2) R ≃+* Matrix (Fin 2) (Fin 2) S × Matrix (Fin 2) (Fin 2) T where
  toFun M := (M.map (fun r => (e r).1), M.map (fun r => (e r).2))
  invFun P := Matrix.of fun i j => e.symm (P.1 i j, P.2 i j)
  left_inv M := by
    ext i j
    simp
  right_inv P := by
    rcases P with ⟨A, B⟩
    ext i j <;> simp
  map_mul' A B := by
    ext i j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  map_add' A B := by
    ext i j <;> simp

private noncomputable def crtGL2 {m n : ℕ} (h : Nat.Coprime m n) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod (m * n)) ≃*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod m) ×
        Matrix.GeneralLinearGroup (Fin 2) (ZMod n) :=
  (Units.mapEquiv (matProdEquiv (ZMod.chineseRemainder h)).toMulEquiv).trans MulEquiv.prodUnits

/-! ### Explicit `2 × 2` determinant, trace, inverse, scalar, and companion helpers -/

private def det2 {F : Type*} [CommRing F] (A : Matrix (Fin 2) (Fin 2) F) : F :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0

private def tr2 {F : Type*} [CommRing F] (A : Matrix (Fin 2) (Fin 2) F) : F :=
  A 0 0 + A 1 1

private lemma det2_mul {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    det2 (A * B) = det2 A * det2 B := by
  simp only [det2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma det2_one {F : Type*} [CommRing F] :
    det2 (1 : Matrix (Fin 2) (Fin 2) F) = 1 := by
  simp [det2]

private lemma tr2_mul_comm {F : Type*} [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F) :
    tr2 (A * B) = tr2 (B * A) := by
  simp only [tr2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma det2_ne_zero_of_gl {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) : det2 (A : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  intro h
  have h1 : det2 (A.1 * (A⁻¹).1) = 1 := by
    rw [Units.mul_inv, det2_one]
  rw [det2_mul, h, zero_mul] at h1
  exact zero_ne_one h1

private def detUnit {F : Type*} [Field F] (A : Matrix.GeneralLinearGroup (Fin 2) F) : Fˣ :=
  Units.mk0 (det2 (A : Matrix (Fin 2) (Fin 2) F)) (det2_ne_zero_of_gl A)

private def mkGL2 {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F) (h : det2 A ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) F :=
  { val := A
    inv := (det2 A)⁻¹ • Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · calc _ = det2 A * (det2 A)⁻¹ := by simp only [det2]; ring
          _ = 1 := mul_inv_cancel₀ h
      · ring
      · ring
      · calc _ = det2 A * (det2 A)⁻¹ := by simp only [det2]; ring
          _ = 1 := mul_inv_cancel₀ h
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · calc _ = det2 A * (det2 A)⁻¹ := by simp only [det2]; ring
          _ = 1 := mul_inv_cancel₀ h
      · ring
      · ring
      · calc _ = det2 A * (det2 A)⁻¹ := by simp only [det2]; ring
          _ = 1 := mul_inv_cancel₀ h }

private def scalarGL {F : Type*} [Field F] (a : Fˣ) : Matrix.GeneralLinearGroup (Fin 2) F :=
  mkGL2 (a.1 • (1 : Matrix (Fin 2) (Fin 2) F)) (by
    simp only [det2, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
    exact mul_ne_zero a.ne_zero a.ne_zero)

private def compMat {F : Type*} [CommRing F] (t d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of ![![0, -d], ![1, t]]

private def compGL {F : Type*} [Field F] (t : F) (d : Fˣ) :
    Matrix.GeneralLinearGroup (Fin 2) F :=
  mkGL2 (compMat t d.1) (by
    simp [det2, compMat, d.ne_zero])

private lemma tr2_compGL {F : Type*} [Field F] (t : F) (d : Fˣ) :
    tr2 (compGL t d).1 = t := by
  simp [tr2, compGL, compMat, mkGL2]

private lemma det2_compGL {F : Type*} [Field F] (t : F) (d : Fˣ) :
    det2 (compGL t d).1 = d.1 := by
  simp [det2, compGL, compMat, mkGL2]

private lemma tr2_conj {F : Type*} [Field F] (P A : Matrix.GeneralLinearGroup (Fin 2) F) :
    tr2 ((P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      tr2 (A : Matrix (Fin 2) (Fin 2) F) := by
  have hm : ((P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      P.1 * A.1 * (P⁻¹).1 := rfl
  rw [hm, tr2_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

private lemma det2_conj {F : Type*} [Field F] (P A : Matrix.GeneralLinearGroup (Fin 2) F) :
    det2 ((P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      det2 (A : Matrix (Fin 2) (Fin 2) F) := by
  have hm : ((P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      P.1 * A.1 * (P⁻¹).1 := rfl
  rw [hm, det2_mul, det2_mul, mul_comm (det2 _ * _), ← mul_assoc]
  have h1 : det2 (P⁻¹).1 * det2 P.1 = 1 := by
    rw [← det2_mul, Units.inv_mul, det2_one]
  rw [h1, one_mul]

/-! ### Part 2: Exact group order `|GL₂(F)| = q (q - 1)² (q + 1)` -/

private lemma card_gl2 {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have e1 : Matrix.GeneralLinearGroup (Fin 2) F ≃
      {A : Matrix (Fin 2) (Fin 2) F // det2 A ≠ 0} :=
    { toFun := fun A => ⟨A.1, det2_ne_zero_of_gl A⟩
      invFun := fun A => mkGL2 A.1 A.2
      left_inv := fun A => Units.ext rfl
      right_inv := fun A => Subtype.ext rfl }
  have e2 : {A : Matrix (Fin 2) (Fin 2) F // det2 A ≠ 0} ≃
      Σ (ac : {p : F × F // p ≠ (0, 0)}),
        {bd : F × F // ac.1.1 * bd.2 - bd.1 * ac.1.2 ≠ 0} :=
    { toFun := fun A =>
        ⟨⟨(A.1 0 0, A.1 1 0), by
          intro h
          have h0 : A.1 0 0 = 0 := congrArg Prod.fst h
          have h1 : A.1 1 0 = 0 := congrArg Prod.snd h
          apply A.2
          simp [det2, h0, h1]⟩,
         ⟨(A.1 0 1, A.1 1 1), A.2⟩⟩
      invFun := fun ⟨ac, bd⟩ =>
        ⟨Matrix.of ![![ac.1.1, bd.1.1], ![ac.1.2, bd.1.2]], bd.2⟩
      left_inv := fun A => by
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨ac, bd⟩ => rfl }
  have hfiber : ∀ ac : {p : F × F // p ≠ (0, 0)},
      Fintype.card {bd : F × F // ac.1.1 * bd.2 - bd.1 * ac.1.2 ≠ 0} = q * (q - 1) := by
    rintro ⟨⟨a, c⟩, hac⟩
    by_cases ha : a ≠ 0
    · have ef : {bd : F × F // a * bd.2 - bd.1 * c ≠ 0} ≃ F × {x : F // x ≠ 0} :=
        { toFun := fun bd => (bd.1.1, ⟨a * bd.1.2 - bd.1.1 * c, bd.2⟩)
          invFun := fun p => ⟨(p.1, a⁻¹ * (p.2.1 + p.1 * c)), by
            have hsimp : a * (a⁻¹ * (p.2.1 + p.1 * c)) - p.1 * c = p.2.1 := by
              rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_sub_cancel_right]
            rw [hsimp]; exact p.2.2⟩
          left_inv := fun ⟨⟨b, d⟩, h⟩ => by
            apply Subtype.ext; ext
            · rfl
            · dsimp
              calc a⁻¹ * (a * d - b * c + b * c) = a⁻¹ * a * d := by ring
                _ = 1 * d := by rw [inv_mul_cancel₀ ha]
                _ = d := one_mul d
          right_inv := fun ⟨b, ⟨x, hx⟩⟩ => by
            ext
            · rfl
            · dsimp
              rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_sub_cancel_right] }
      rw [Fintype.card_congr ef, Fintype.card_prod, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
    · push Not at ha
      have hc : c ≠ 0 := by
        intro hc0; apply hac; ext <;> assumption
      have ef : {bd : F × F // a * bd.2 - bd.1 * c ≠ 0} ≃ F × {x : F // x ≠ 0} :=
        { toFun := fun bd => (bd.1.2, ⟨bd.1.1, by
            intro hb0; apply bd.2; simp [ha, hb0]⟩)
          invFun := fun p => ⟨(p.2.1, p.1), by
            simp [ha, mul_ne_zero p.2.2 hc]⟩
          left_inv := fun ⟨⟨b, d⟩, _⟩ => rfl
          right_inv := fun ⟨d, ⟨b, _⟩⟩ => rfl }
      rw [Fintype.card_congr ef, Fintype.card_prod, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_prod]
  have h1 : 1 ≤ q := by omega
  have h2 : 1 ≤ q * q := by nlinarith
  change (q * q - 1) * (q * (q - 1)) = q * (q - 1) ^ 2 * (q + 1)
  zify [h1, h2]
  ring

/-! ### Part 3: Rational Canonical Form & `Fˣ ⊕ (F × Fˣ) ≃ ConjClasses (GL₂(F))` -/

private lemma conj_companion_of_nonscalar {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hns : ¬ ∃ a : Fˣ, (A : Matrix (Fin 2) (Fin 2) F) = a.1 • 1) :
    IsConj (compGL (tr2 A.1) (detUnit A)) A := by
  set a := A.1 0 0
  set b := A.1 0 1
  set c := A.1 1 0
  set d := A.1 1 1
  have hvec : ∃ v0 v1 : F,
      v0 * (c * v0 + d * v1) - (a * v0 + b * v1) * v1 ≠ 0 := by
    by_cases hc : c ≠ 0
    · exact ⟨1, 0, by simpa using hc⟩
    · push Not at hc
      by_cases hb : b ≠ 0
      · exact ⟨0, 1, by simpa using neg_ne_zero.mpr hb⟩
      · push Not at hb
        have had : d - a ≠ 0 := by
          intro hda
          have heq : a = d := (sub_eq_zero.mp hda).symm
          have ha0 : a ≠ 0 := by
            intro ha0; apply det2_ne_zero_of_gl A
            simp [det2, a, b, ha0, hb]
          apply hns
          refine ⟨Units.mk0 a ha0, ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hb, hc, heq]
        refine ⟨1, 1, ?_⟩
        simpa [hb, hc] using had
  rcases hvec with ⟨v0, v1, hv⟩
  set Pmat : Matrix (Fin 2) (Fin 2) F :=
    Matrix.of ![![v0, a * v0 + b * v1], ![v1, c * v0 + d * v1]]
  have hPdet : det2 Pmat ≠ 0 := by
    simpa [det2, Pmat] using hv
  set P : Matrix.GeneralLinearGroup (Fin 2) F := mkGL2 Pmat hPdet
  rw [isConj_iff]
  refine ⟨P, ?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Units.ext
  change P.1 * (compGL (tr2 A.1) (detUnit A)).1 = A.1 * P.1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P, Pmat, mkGL2, compGL, compMat, tr2, detUnit, det2, a, b, c, d,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def conjParamRep {F : Type*} [Field F] :
    Fˣ ⊕ (F × Fˣ) → Matrix.GeneralLinearGroup (Fin 2) F
  | Sum.inl a => scalarGL a
  | Sum.inr (t, d) => compGL t d

private lemma conj_scalarGL {F : Type*} [Field F]
    (P : Matrix.GeneralLinearGroup (Fin 2) F) (a : Fˣ) :
    P * scalarGL a * P⁻¹ = scalarGL a := by
  apply Units.ext
  change P.1 * (scalarGL a).1 * (P⁻¹).1 = (scalarGL a).1
  have hcomm : P.1 * (scalarGL a).1 = (scalarGL a).1 * P.1 := by
    simp [scalarGL, mkGL2]
  rw [hcomm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private noncomputable def conjClassesEquiv {F : Type*} [Field F] :
    Fˣ ⊕ (F × Fˣ) ≃ ConjClasses (Matrix.GeneralLinearGroup (Fin 2) F) :=
  Equiv.ofBijective
    (fun x => ConjClasses.mk (conjParamRep x))
    (by
      constructor
      · intro x y hxy
        have hconj : IsConj (conjParamRep x) (conjParamRep y) :=
          ConjClasses.mk_eq_mk_iff_isConj.mp hxy
        rcases isConj_iff.mp hconj with ⟨P, hP⟩
        rcases x with a | ⟨t1, d1⟩ <;> rcases y with b | ⟨t2, d2⟩
        · dsimp [conjParamRep] at hP
          rw [conj_scalarGL] at hP
          have h00 := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) F => M.1 0 0) hP
          simp [scalarGL, mkGL2] at h00
          exact congrArg Sum.inl (Units.ext h00)
        · exfalso
          dsimp [conjParamRep] at hP
          rw [conj_scalarGL] at hP
          have h10 := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) F => M.1 1 0) hP
          simp [scalarGL, compGL, compMat, mkGL2] at h10
        · exfalso
          dsimp [conjParamRep] at hP
          have hP' : compGL t1 d1 = scalarGL b := by
            calc compGL t1 d1 = P⁻¹ * (P * compGL t1 d1 * P⁻¹) * P := by group
              _ = P⁻¹ * scalarGL b * P := by rw [hP]
              _ = P⁻¹ * scalarGL b * (P⁻¹)⁻¹ := by simp
              _ = scalarGL b := conj_scalarGL P⁻¹ b
          have h10 := congr_arg (fun M : Matrix.GeneralLinearGroup (Fin 2) F => M.1 1 0) hP'
          simp [scalarGL, compGL, compMat, mkGL2] at h10
        · dsimp [conjParamRep] at hP
          have htr := tr2_conj P (compGL t1 d1)
          rw [hP, tr2_compGL, tr2_compGL] at htr
          have hdt := det2_conj P (compGL t1 d1)
          rw [hP, det2_compGL, det2_compGL] at hdt
          exact congrArg Sum.inr (Prod.ext htr.symm (Units.ext hdt.symm))
      · intro C
        refine Quotient.inductionOn' C fun A => ?_
        by_cases hs : ∃ a : Fˣ, (A : Matrix (Fin 2) (Fin 2) F) = a.1 • 1
        · rcases hs with ⟨a, ha⟩
          refine ⟨Sum.inl a, ?_⟩
          have hA : scalarGL a = A := Units.ext ha.symm
          exact congrArg ConjClasses.mk hA
        · refine ⟨Sum.inr (tr2 A.1, detUnit A), ?_⟩
          exact ConjClasses.mk_eq_mk_iff_isConj.mpr (conj_companion_of_nonscalar A hs))

private lemma card_gl2_conj_params {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Fˣ ⊕ (F × Fˣ)) = Fintype.card F ^ 2 - 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_units]
  zify [hq1, show 1 ≤ Fintype.card F ^ 2 by nlinarith]
  ring

/-! ### Part 4: Center and projective conjugacy classes of `PGL₂(F)` -/

private lemma center_gl2 {F : Type*} [Field F] (A : Matrix.GeneralLinearGroup (Fin 2) F) :
    (∀ B : Matrix.GeneralLinearGroup (Fin 2) F, A * B = B * A) ↔
      ∃ a : Fˣ, (A : Matrix (Fin 2) (Fin 2) F) = a.1 • (1 : Matrix (Fin 2) (Fin 2) F) := by
  constructor
  · intro hcent
    set U1 : Matrix.GeneralLinearGroup (Fin 2) F :=
      mkGL2 (Matrix.of ![![1, 1], ![0, 1]]) (by simp [det2])
    set U2 : Matrix.GeneralLinearGroup (Fin 2) F :=
      mkGL2 (Matrix.of ![![1, 0], ![1, 1]]) (by simp [det2])
    have h1 := congrArg Units.val (hcent U1)
    have h2 := congrArg Units.val (hcent U2)
    have h10 : A.1 1 0 = 0 := by
      have h := congrFun (congrFun h1 0) 0
      simp [U1, mkGL2, Matrix.mul_apply, Fin.sum_univ_two] at h
      exact h
    have h01 : A.1 0 1 = 0 := by
      have h := congrFun (congrFun h2 0) 0
      simp [U2, mkGL2, Matrix.mul_apply, Fin.sum_univ_two] at h
      exact h
    have hdiag : A.1 0 0 = A.1 1 1 := by
      have h := congrFun (congrFun h1 0) 1
      simp [U1, mkGL2, Matrix.mul_apply, Fin.sum_univ_two] at h
      rw [add_comm (A.1 0 1)] at h
      exact add_right_cancel h
    have ha0 : A.1 0 0 ≠ 0 := by
      intro h0
      apply det2_ne_zero_of_gl A
      simp [det2, h0, h01]
    refine ⟨Units.mk0 (A.1 0 0) ha0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hdiag]
  · rintro ⟨a, ha⟩ B
    apply Units.ext
    change A.1 * B.1 = B.1 * A.1
    rw [ha]
    simp

private lemma exists_nonsquare_partition {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    ∃ u : Fˣ, (∀ x : Fˣ, x * x ≠ u) ∧
      ∀ d : Fˣ, (∃ x : Fˣ, d = x * x) ∨ (∃ x : Fˣ, d = u * (x * x)) := by
  let sq : Fˣ → Fˣ := fun x => x * x
  have hneg : (-1 : Fˣ) ≠ 1 := by
    intro h
    have h1 : (-1 : F) = 1 := congrArg Units.val h
    apply h2
    calc (2 : F) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [h1]
      _ = 0 := by ring
  have hnotinj : ¬ Function.Injective sq := by
    intro hinj
    apply hneg
    apply hinj
    simp [sq]
  have hnotsurj : ¬ Function.Surjective sq := by
    intro hsurj
    exact hnotinj (Finite.injective_iff_surjective.mpr hsurj)
  have ⟨u, hu⟩ : ∃ u : Fˣ, ∀ x : Fˣ, x * x ≠ u := by
    by_contra hall
    push Not at hall
    exact hnotsurj hall
  refine ⟨u, hu, ?_⟩
  let S : Finset Fˣ := Finset.univ.image sq
  let T : Finset Fˣ := S.image (u * ·)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro y hyS hyT
    rcases Finset.mem_image.mp hyS with ⟨x1, _, rfl⟩
    rcases Finset.mem_image.mp hyT with ⟨z, hzS, hyz⟩
    rcases Finset.mem_image.mp hzS with ⟨x2, _, rfl⟩
    apply hu (x1 * x2⁻¹)
    have hsq_eq : (x1 * x2⁻¹) * (x1 * x2⁻¹) = (x1 * x1) * (x2 * x2)⁻¹ := by
      rw [mul_inv_rev]; ac_rfl
    have hyz' : u * (x2 * x2) = x1 * x1 := hyz
    rw [hsq_eq, ← hyz', mul_assoc, mul_inv_cancel, mul_one]
  have hcardT : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact mul_left_cancel hab
  have h2S : 2 * S.card = Fintype.card Fˣ := by
    have hsum : ∑ y ∈ S, (Finset.univ.filter (fun x : Fˣ => sq x = y)).card =
        Fintype.card Fˣ := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp [S]
      · intro y1 _ y2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
    have hfib : ∀ y ∈ S, (Finset.univ.filter (fun x : Fˣ => sq x = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x0, _, rfl⟩
      have hset : Finset.univ.filter (fun x : Fˣ => sq x = sq x0) = {x0, -x0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, sq]
        constructor
        · intro hx
          have hval : (x.1 - x0.1) * (x.1 + x0.1) = 0 := by
            have hv : x.1 * x.1 = x0.1 * x0.1 := congrArg Units.val hx
            calc (x.1 - x0.1) * (x.1 + x0.1) = x.1 * x.1 - x0.1 * x0.1 := by ring
              _ = 0 := by rw [hv, sub_self]
          rcases mul_eq_zero.mp hval with h1 | h2'
          · left; exact Units.ext (sub_eq_zero.mp h1)
          · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2')
        · rintro (rfl | rfl)
          · rfl
          · simp
      rw [hset, Finset.card_pair]
      intro hxeq
      apply hneg
      have h1 : (-1 : Fˣ) * x0 = 1 * x0 := by simpa using hxeq.symm
      exact mul_right_cancel h1
    rw [← hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hunion : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcardT, ← two_mul, h2S]
  intro d
  have hd : d ∈ S ∪ T := by rw [hunion]; exact Finset.mem_univ d
  rcases Finset.mem_union.mp hd with hdS | hdT
  · rcases Finset.mem_image.mp hdS with ⟨x, _, rfl⟩
    exact Or.inl ⟨x, rfl⟩
  · rcases Finset.mem_image.mp hdT with ⟨z, hzS, rfl⟩
    rcases Finset.mem_image.mp hzS with ⟨x, _, rfl⟩
    exact Or.inr ⟨x, rfl⟩

private lemma isProjConj_symm {F : Type*} [Field F]
    {A B : Matrix.GeneralLinearGroup (Fin 2) F} (h : IsProjConj A B) : IsProjConj B A := by
  rcases h with ⟨a, P, hB⟩
  refine ⟨a⁻¹, P⁻¹, ?_⟩
  change A.1 = (a⁻¹).1 • ((P⁻¹).1 * B.1 * P.1)
  rw [hB, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
  change A.1 = (P⁻¹).1 * (P.1 * A.1 * (P⁻¹).1) * P.1
  calc A.1 = 1 * A.1 * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((P⁻¹).1 * P.1) * A.1 * ((P⁻¹).1 * P.1) := by rw [Units.inv_mul]
    _ = (P⁻¹).1 * (P.1 * A.1 * (P⁻¹).1) * P.1 := by simp only [Matrix.mul_assoc]

private lemma isProjConj_trans {F : Type*} [Field F]
    {A B C : Matrix.GeneralLinearGroup (Fin 2) F}
    (h1 : IsProjConj A B) (h2 : IsProjConj B C) : IsProjConj A C := by
  rcases h1 with ⟨a, P, hB⟩
  rcases h2 with ⟨b, Q, hC⟩
  refine ⟨b * a, Q * P, ?_⟩
  change C.1 = (b.1 * a.1) • ((Q * P).1 * A.1 * ((Q * P)⁻¹).1)
  rw [hC]
  change b.1 • (Q.1 * B.1 * (Q⁻¹).1) = (b.1 * a.1) • ((Q * P).1 * A.1 * ((Q * P)⁻¹).1)
  rw [hB, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  have hPAP : (P * A * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F).1 = P.1 * A.1 * (P⁻¹).1 := rfl
  have hQP : (Q * P).1 = Q.1 * P.1 := rfl
  have hQPi : ((Q * P)⁻¹).1 = (P⁻¹).1 * (Q⁻¹).1 := by
    have hi : (Q * P)⁻¹ = P⁻¹ * Q⁻¹ := mul_inv_rev Q P
    rw [hi]; rfl
  rw [hPAP, hQP, hQPi]
  simp only [Matrix.mul_assoc]

private lemma isProjConj_refl {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin 2) F) : IsProjConj A A :=
  ⟨1, 1, by simp⟩

private lemma isProjConj_of_isConj {F : Type*} [Field F]
    {A B : Matrix.GeneralLinearGroup (Fin 2) F} (h : IsConj A B) : IsProjConj A B := by
  rcases h with ⟨P, hP⟩
  exact ⟨1, P, by rw [hP]; simp⟩

private lemma isProjConj_tr_det {F : Type*} [Field F]
    {A B : Matrix.GeneralLinearGroup (Fin 2) F} (h : IsProjConj A B) :
    ∃ a : Fˣ, tr2 B.1 = a.1 * tr2 A.1 ∧ det2 B.1 = (a.1 * a.1) * det2 A.1 := by
  rcases h with ⟨a, P, hB⟩
  refine ⟨a, ?_, ?_⟩
  · have htr : tr2 (a.1 • (P * A * P⁻¹).1) = a.1 * tr2 (P * A * P⁻¹).1 := by
      simp [tr2]; ring
    rw [hB, htr, tr2_conj]
  · have hdt : det2 (a.1 • (P * A * P⁻¹).1) = (a.1 * a.1) * det2 (P * A * P⁻¹).1 := by
      simp [det2]; ring
    rw [hB, hdt, det2_conj]


private lemma isProjConj_comp_scale {F : Type*} [Field F]
    (lam : Fˣ) (t : F) (d : Fˣ) :
    IsProjConj (compGL t d) (compGL ((lam⁻¹).1 * t) (lam⁻¹ * lam⁻¹ * d)) := by
  set P : Matrix.GeneralLinearGroup (Fin 2) F :=
    mkGL2 (Matrix.of ![![1, 0], ![0, lam.1]]) (by simp [det2, lam.ne_zero])
  refine ⟨lam⁻¹, P, ?_⟩
  have hPinv : (P⁻¹).1 = Matrix.of ![![1, 0], ![0, (lam⁻¹).1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, mkGL2, det2, Units.val_inv_eq_inv_val]
  change (compGL ((lam⁻¹).1 * t) (lam⁻¹ * lam⁻¹ * d)).1 =
    (lam⁻¹).1 • (P.1 * (compGL t d).1 * (P⁻¹).1)
  rw [hPinv]
  ext i j; fin_cases i <;> fin_cases j
  · simp [P, mkGL2, compGL, compMat]
  · simp [P, mkGL2, compGL, compMat]
    ring
  · simp [P, mkGL2, compGL, compMat]
  · simp [P, mkGL2, compGL, compMat]
    rw [mul_right_comm, mul_inv_cancel₀ lam.ne_zero, one_mul]

private lemma not_isProjConj_one_comp {F : Type*} [Field F] (t : F) (d : Fˣ) :
    ¬ IsProjConj (1 : Matrix.GeneralLinearGroup (Fin 2) F) (compGL t d) := by
  rintro ⟨a, P, h⟩
  have h1 : (P * 1 * P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) = 1 := by simp
  rw [h1] at h
  have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) h
  simp [compGL, compMat, mkGL2] at h10

private lemma pgl2_conj_classes {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    (∃ ψ : Unit ⊕ Fˣ ⊕ Bool → Matrix.GeneralLinearGroup (Fin 2) F,
      (∀ A, ∃ x, IsProjConj A (ψ x)) ∧
      (∀ x y, IsProjConj (ψ x) (ψ y) ↔ x = y)) ∧
    Fintype.card (Unit ⊕ Fˣ ⊕ Bool) = Fintype.card F + 2 := by
  rcases exists_nonsquare_partition h2 with ⟨u, hu_ns, hu_part⟩
  let ψ : Unit ⊕ Fˣ ⊕ Bool → Matrix.GeneralLinearGroup (Fin 2) F
    | Sum.inl () => 1
    | Sum.inr (Sum.inl v) => compGL 1 v
    | Sum.inr (Sum.inr false) => compGL 0 1
    | Sum.inr (Sum.inr true) => compGL 0 u
  have hcard : Fintype.card (Unit ⊕ Fˣ ⊕ Bool) = Fintype.card F + 2 := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_units, Fintype.card_bool]
    omega
  refine ⟨⟨ψ, ?_, ?_⟩, hcard⟩
  · intro A
    by_cases hs : ∃ a : Fˣ, (A : Matrix (Fin 2) (Fin 2) F) = a.1 • 1
    · rcases hs with ⟨a, ha⟩
      refine ⟨Sum.inl (), a⁻¹, 1, ?_⟩
      change (1 : Matrix (Fin 2) (Fin 2) F) = (a⁻¹).1 • ((1 * A * 1⁻¹ :
        Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
      simp only [one_mul, inv_one, mul_one, ha, smul_smul]
      rw [Units.inv_mul, one_smul]
    · have hconj : IsConj (compGL (tr2 A.1) (detUnit A)) A := conj_companion_of_nonscalar A hs
      have hA_comp : IsProjConj A (compGL (tr2 A.1) (detUnit A)) :=
        isProjConj_symm (isProjConj_of_isConj hconj)
      by_cases ht : tr2 A.1 = 0
      · rcases hu_part (detUnit A) with ⟨x, hx⟩ | ⟨x, hx⟩
        · refine ⟨Sum.inr (Sum.inr false), isProjConj_trans hA_comp ?_⟩
          have hsc := isProjConj_comp_scale x (tr2 A.1) (detUnit A)
          have ht0 : (x⁻¹).1 * tr2 A.1 = 0 := by rw [ht, mul_zero]
          have hd1 : x⁻¹ * x⁻¹ * detUnit A = 1 := by
            rw [hx]
            calc x⁻¹ * x⁻¹ * (x * x) = x⁻¹ * (x⁻¹ * x) * x := by group
              _ = 1 := by simp
          rw [ht0, hd1] at hsc
          exact hsc
        · refine ⟨Sum.inr (Sum.inr true), isProjConj_trans hA_comp ?_⟩
          have hsc := isProjConj_comp_scale x (tr2 A.1) (detUnit A)
          have ht0 : (x⁻¹).1 * tr2 A.1 = 0 := by rw [ht, mul_zero]
          have hdu : x⁻¹ * x⁻¹ * detUnit A = u := by
            rw [hx]
            calc x⁻¹ * x⁻¹ * (u * (x * x)) = u * ((x⁻¹ * x) * (x⁻¹ * x)) := by ac_rfl
              _ = u := by simp
          rw [ht0, hdu] at hsc
          exact hsc
      · set tU : Fˣ := Units.mk0 (tr2 A.1) ht
        refine ⟨Sum.inr (Sum.inl (tU⁻¹ * tU⁻¹ * detUnit A)), isProjConj_trans hA_comp ?_⟩
        have hsc := isProjConj_comp_scale tU (tr2 A.1) (detUnit A)
        have ht1 : (tU⁻¹).1 * tr2 A.1 = 1 := tU.inv_val
        rw [ht1] at hsc
        exact hsc
  · intro x y
    constructor
    · intro hxy
      rcases x with ⟨⟩ | (v1 | b1) <;> rcases y with ⟨⟩ | (v2 | b2)
      · rfl
      · exact False.elim (not_isProjConj_one_comp 1 v2 hxy)
      · cases b2
        · exact False.elim (not_isProjConj_one_comp 0 1 hxy)
        · exact False.elim (not_isProjConj_one_comp 0 u hxy)
      · exact False.elim (not_isProjConj_one_comp 1 v1 (isProjConj_symm hxy))
      · rcases isProjConj_tr_det hxy with ⟨a, htr, hdet⟩
        have ha1 : a.1 = 1 := by
          simp only [ψ, tr2_compGL, mul_one] at htr
          exact htr.symm
        have hv : v2.1 = v1.1 := by
          simp only [ψ, det2_compGL, ha1, one_mul] at hdet
          exact hdet
        exact congrArg (fun v => Sum.inr (Sum.inl v)) (Units.ext hv.symm)
      · rcases isProjConj_tr_det hxy with ⟨a, htr, _⟩
        cases b2 <;> simp only [ψ, tr2_compGL, mul_one] at htr <;> exact False.elim (a.ne_zero htr.symm)
      · cases b1
        · exact False.elim (not_isProjConj_one_comp 0 1 (isProjConj_symm hxy))
        · exact False.elim (not_isProjConj_one_comp 0 u (isProjConj_symm hxy))
      · rcases isProjConj_tr_det hxy with ⟨a, htr, _⟩
        cases b1 <;> simp only [ψ, tr2_compGL, mul_zero] at htr <;> exact False.elim (one_ne_zero htr)
      · cases b1 <;> cases b2
        · rfl
        · rcases isProjConj_tr_det hxy with ⟨a, _, hdet⟩
          simp only [ψ, det2_compGL, Units.val_one, mul_one] at hdet
          exact False.elim (hu_ns a (Units.ext hdet.symm))
        · rcases isProjConj_tr_det (isProjConj_symm hxy) with ⟨a, _, hdet⟩
          simp only [ψ, det2_compGL, Units.val_one, mul_one] at hdet
          exact False.elim (hu_ns a (Units.ext hdet.symm))
        · rfl
    · rintro rfl
      exact isProjConj_refl _

/-! ### Part 5: Burnside Irreducible Representation Count and Dimension Sum-of-Squares -/

private lemma gl2_burnside_identities (q : ℕ) (hq : 2 ≤ q) :
    (q - 1) + (q - 1) + (q - 1) * (q - 2) / 2 + q * (q - 1) / 2 = q ^ 2 - 1 ∧
    (q - 1) * 1 ^ 2 + (q - 1) * q ^ 2 +
      ((q - 1) * (q - 2) / 2) * (q + 1) ^ 2 +
      (q * (q - 1) / 2) * (q - 1) ^ 2 = q * (q - 1) ^ 2 * (q + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m + 1) * (m + m) / 2 = (2 * m + 1) * m := by
      have : (m + m + 1) * (m + m) = 2 * ((2 * m + 1) * m) := by ring
      omega
    have h2 : (m + m + 2) * (m + m + 1) / 2 = (m + 1) * (2 * m + 1) := by
      have : (m + m + 2) * (m + m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      omega
    have hq1 : m + m + 2 - 1 = 2 * m + 1 := by omega
    have hq2 : m + m + 2 - 2 = m + m := by omega
    have hsq : (m + m + 2) ^ 2 - 1 = (2 * m + 1) * (2 * m + 3) := by
      have : (m + m + 2) ^ 2 = (2 * m + 1) * (2 * m + 3) + 1 := by ring
      omega
    constructor
    · rw [hq1, hq2, hsq]
      have h1' : (2 * m + 1) * (m + m) / 2 = (2 * m + 1) * m := by
        have : (2 * m + 1) * (m + m) = 2 * ((2 * m + 1) * m) := by ring
        omega
      have h2' : (m + m + 2) * (2 * m + 1) / 2 = (m + 1) * (2 * m + 1) := by
        have : (m + m + 2) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
        omega
      rw [h1', h2']
      ring
    · rw [hq1, hq2]
      have h1' : (2 * m + 1) * (m + m) / 2 = (2 * m + 1) * m := by
        have : (2 * m + 1) * (m + m) = 2 * ((2 * m + 1) * m) := by ring
        omega
      have h2' : (m + m + 2) * (2 * m + 1) / 2 = (m + 1) * (2 * m + 1) := by
        have : (m + m + 2) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
        omega
      rw [h1', h2']
      ring
  · have hq1 : 2 * m + 1 + 2 - 1 = 2 * m + 2 := by omega
    have hq2 : 2 * m + 1 + 2 - 2 = 2 * m + 1 := by omega
    have h1' : (2 * m + 2) * (2 * m + 1) / 2 = (m + 1) * (2 * m + 1) := by
      have : (2 * m + 2) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      omega
    have h2' : (2 * m + 1 + 2) * (2 * m + 2) / 2 = (2 * m + 3) * (m + 1) := by
      have : (2 * m + 1 + 2) * (2 * m + 2) = 2 * ((2 * m + 3) * (m + 1)) := by ring
      omega
    have hsq : (2 * m + 1 + 2) ^ 2 - 1 = (2 * m + 2) * (2 * m + 4) := by
      have : (2 * m + 1 + 2) ^ 2 = (2 * m + 2) * (2 * m + 4) + 1 := by ring
      omega
    constructor
    · rw [hq1, hq2, h1', h2', hsq]
      ring
    · rw [hq1, hq2, h1', h2']
      ring

private lemma pgl2_burnside_identities (q : ℕ) (hq : 3 ≤ q) (hodd : q % 2 = 1) :
    2 + 2 + (q - 3) / 2 + (q - 1) / 2 = q + 2 ∧
    2 * 1 ^ 2 + 2 * q ^ 2 + ((q - 3) / 2) * (q + 1) ^ 2 + ((q - 1) / 2) * (q - 1) ^ 2 =
      q * (q - 1) * (q + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 3 := ⟨(q - 3) / 2, by omega⟩
  have h1 : (2 * m + 3 - 3) / 2 = m := by omega
  have h2 : (2 * m + 3 - 1) / 2 = m + 1 := by omega
  have h3 : 2 * m + 3 - 1 = 2 * m + 2 := by omega
  constructor
  · omega
  · rw [h1, h2, h3]
    ring

end OMA.P_mo_368978

theorem OMA.solution : type_of% @OMA.S_mo_368978.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro m n hcop
    exact ⟨OMA.P_mo_368978.crtGL2 hcop⟩
  · intro F _ _ _
    exact OMA.P_mo_368978.card_gl2
  · intro F _
    exact ⟨OMA.P_mo_368978.conjClassesEquiv⟩
  · intro F _ _ _
    exact OMA.P_mo_368978.card_gl2_conj_params
  · intro F _ A
    exact OMA.P_mo_368978.center_gl2 A
  · intro F _ _ _ h2
    exact OMA.P_mo_368978.pgl2_conj_classes h2
  · exact OMA.P_mo_368978.gl2_burnside_identities
  · exact OMA.P_mo_368978.pgl2_burnside_identities
