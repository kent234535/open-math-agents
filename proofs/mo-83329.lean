import OMAStatements.S_mo_83329
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Maximal

open OMA.S_mo_83329

private lemma hwLinearMap_bijective_iff_isUnit_det {R : Type*} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔ IsUnit A.det := by
  constructor
  · intro hbij
    let B : Matrix (Fin g) (Fin g) R :=
      Matrix.of fun i j => Classical.choose (hbij.2 (Pi.single j 1)) i
    have hAB : A * B = 1 := by
      ext i j
      have hj := Classical.choose_spec (hbij.2 (Pi.single j (1 : R)))
      have hij := congrFun hj i
      simpa [hwLinearMap, Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.one_apply,
        Pi.single_apply, eq_comm] using hij
    have hdet : A.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩
  · intro hunit
    refine ⟨?_, ?_⟩
    · intro v w hvw
      have h1 := congrArg (A⁻¹.mulVec) hvw
      simpa [hwLinearMap, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit] using h1
    · intro w
      refine ⟨A⁻¹.mulVec w, ?_⟩
      simp [hwLinearMap, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit]

private lemma isUnit_iff_forall_maximal_not_mem {R : Type*} [CommRing R] (d : R) :
    IsUnit d ↔ ∀ (m : Ideal R) [m.IsMaximal], d ∉ m := by
  constructor
  · intro hd m hm hmem
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hmem hd)
  · intro h
    by_contra hnu
    have hne : Ideal.span ({d} : Set R) ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    rcases Ideal.exists_le_maximal (Ideal.span ({d} : Set R)) hne with ⟨m, hm, hle⟩
    exact h m (hle (Ideal.subset_span (Set.mem_singleton d)))

private lemma hwLinearMap_bijective_iff_forall_maximal {R : Type*} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        Function.Bijective (hwLinearMap (hwSpec (Ideal.Quotient.mk m) A)) := by
  rw [hwLinearMap_bijective_iff_isUnit_det, isUnit_iff_forall_maximal_not_mem]
  constructor
  · intro h m hm
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    rw [hwLinearMap_bijective_iff_isUnit_det]
    change IsUnit ((Ideal.Quotient.mk m).mapMatrix A).det
    rw [← RingHom.map_det]
    have hne : Ideal.Quotient.mk m A.det ≠ 0 := by
      intro hz
      exact h m ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
    exact isUnit_iff_ne_zero.mpr hne
  · intro h m hm hmem
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    have hbij := h m
    rw [hwLinearMap_bijective_iff_isUnit_det] at hbij
    change IsUnit ((Ideal.Quotient.mk m).mapMatrix A).det at hbij
    rw [← RingHom.map_det] at hbij
    have hz : Ideal.Quotient.mk m A.det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [hz] at hbij
    exact not_isUnit_zero hbij

private lemma hwLinearMap_bijective_iff_forall_field {R : Type} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔
      ∀ (κ : Type) [Field κ] (s : R →+* κ), IsFiberOrdinary A s := by
  constructor
  · intro hbij κ _ s
    rw [hwLinearMap_bijective_iff_isUnit_det] at hbij
    unfold IsFiberOrdinary
    rw [hwLinearMap_bijective_iff_isUnit_det]
    change IsUnit (s.mapMatrix A).det
    rw [← RingHom.map_det]
    exact hbij.map s
  · intro h
    rw [hwLinearMap_bijective_iff_forall_maximal]
    intro m hm
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    exact h (R ⧸ m) (Ideal.Quotient.mk m)

private lemma hwFrobOp_add {p : ℕ} [Fact (Nat.Prime p)] {R : Type*} [CommRing R] [CharP R p]
    {g : ℕ} (A : Matrix (Fin g) (Fin g) R) (v w : Fin g → R) :
    hwFrobOp p A (v + w) = hwFrobOp p A v + hwFrobOp p A w := by
  have hpow : (fun j : Fin g => (v j + w j) ^ p) =
      (fun j => v j ^ p) + (fun j => w j ^ p) := by
    funext j
    exact add_pow_char (v j) (w j) p
  simp only [hwFrobOp, Pi.add_apply, hpow, Matrix.mulVec_add]

private lemma hwFrobOp_smul {p : ℕ} {R : Type*} [CommRing R]
    {g : ℕ} (A : Matrix (Fin g) (Fin g) R) (r : R) (v : Fin g → R) :
    hwFrobOp p A (r • v) = (r ^ p) • hwFrobOp p A v := by
  have hpow : (fun j : Fin g => (r * v j) ^ p) = (r ^ p) • (fun j => v j ^ p) := by
    funext j
    simp [mul_pow]
  simp only [hwFrobOp, Pi.smul_apply, smul_eq_mul, hpow, Matrix.mulVec_smul]

private lemma frobVec_injective {p : ℕ} [Fact (Nat.Prime p)] {κ : Type*} [Field κ] [CharP κ p]
    {g : ℕ} : Function.Injective (fun (v : Fin g → κ) j => v j ^ p) := by
  intro v w h
  funext j
  have hj : v j ^ p = w j ^ p := congrFun h j
  have hsub : (v j - w j) ^ p = 0 := by
    rw [sub_pow_char, hj, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

private lemma frobVec_bijective_of_perfect {p : ℕ} [Fact (Nat.Prime p)] {κ : Type*}
    [Field κ] [CharP κ p] {g : ℕ} (hperf : ∀ c : κ, ∃ d : κ, d ^ p = c) :
    Function.Bijective (fun (v : Fin g → κ) j => v j ^ p) := by
  refine ⟨frobVec_injective, fun w => ?_⟩
  refine ⟨fun j => Classical.choose (hperf (w j)), ?_⟩
  funext j
  exact Classical.choose_spec (hperf (w j))

private lemma bijective_iterate {α : Type*} {f : α → α} (hf : Function.Bijective f) :
    ∀ m : ℕ, Function.Bijective (f^[m])
  | 0 => Function.bijective_id
  | m + 1 => by
    rw [Function.iterate_succ]
    exact (bijective_iterate hf m).comp hf

private lemma part2_field {p : ℕ} [Fact (Nat.Prime p)] (κ : Type) [Field κ] [CharP κ p]
    (g : ℕ) (A : Matrix (Fin g) (Fin g) κ) :
    (Function.Bijective (hwLinearMap A) ↔ A.det ≠ 0) ∧
    (Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A)) ∧
    (Function.Bijective (hwLinearMap A) → Function.Injective (hwFrobOp p A)) ∧
    ((∀ c : κ, ∃ d : κ, d ^ p = c) →
      (Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwFrobOp p A)) ∧
      (Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A)) ∧
      (Function.Bijective (hwLinearMap A) ↔
        ∀ m : ℕ, Function.Bijective ((hwFrobOp p A)^[m]))) := by
  have hdet : Function.Bijective (hwLinearMap A) ↔ A.det ≠ 0 := by
    rw [hwLinearMap_bijective_iff_isUnit_det, isUnit_iff_ne_zero]
  have hinj : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A) := by
    constructor
    · exact fun h => h.1
    · intro hi
      have hsurj : Function.Surjective (Matrix.mulVecLin A) :=
        LinearMap.injective_iff_surjective.mp hi
      exact ⟨hi, hsurj⟩
  have hcomp : hwFrobOp p A = hwLinearMap A ∘ (fun (v : Fin g → κ) j => v j ^ p) := rfl
  have hto_inj : Function.Bijective (hwLinearMap A) → Function.Injective (hwFrobOp p A) := by
    intro hbij
    rw [hcomp]
    exact hbij.1.comp frobVec_injective
  refine ⟨hdet, hinj, hto_inj, fun hperf => ?_⟩
  have hfrob : Function.Bijective (fun (v : Fin g → κ) j => v j ^ p) :=
    frobVec_bijective_of_perfect hperf
  have hiff_inj : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwFrobOp p A) := by
    refine ⟨hto_inj, fun hfi => ?_⟩
    rw [hinj]
    intro v w hvw
    rcases hfrob.2 v with ⟨v', hv'⟩
    rcases hfrob.2 w with ⟨w', hw'⟩
    have heq : hwFrobOp p A v' = hwFrobOp p A w' := by
      rw [hcomp]
      simpa [hv', hw'] using hvw
    have hv'w' : v' = w' := hfi heq
    rw [← hv', ← hw', hv'w']
  have hiff_bij : Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A) := by
    constructor
    · intro hbij
      rw [hcomp]
      exact hbij.comp hfrob
    · intro hfbij
      exact hiff_inj.mpr hfbij.1
  have hiff_iter : Function.Bijective (hwLinearMap A) ↔
      ∀ m : ℕ, Function.Bijective ((hwFrobOp p A)^[m]) := by
    constructor
    · intro hbij m
      exact bijective_iterate (hiff_bij.mp hbij) m
    · intro hall
      exact hiff_bij.mpr (hall 1)
  exact ⟨hiff_inj, hiff_bij, hiff_iter⟩

private lemma part3_deg0 {p : ℕ} (R : Type) [CommRing R] :
    Function.Bijective (hwLinearMap (hwMat1 (1 : R))) ∧
    ∀ v : Fin 1 → R, hwFrobOp p (hwMat1 (1 : R)) v = fun i => (v i) ^ p := by
  constructor
  · rw [hwLinearMap_bijective_iff_isUnit_det]
    have hdet : (hwMat1 (1 : R)).det = 1 := by
      simp [hwMat1]
    rw [hdet]
    exact isUnit_one
  · intro v
    funext i
    fin_cases i
    simp [hwFrobOp, hwMat1, Matrix.mulVec, dotProduct]

private lemma part4a_cech_char3 (R : Type) [CommRing R] (a b c x y xinv : R)
    (hcurve : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) (hx : x * xinv = 1) :
    (y * xinv) ^ 3 = y + a * (y * xinv) + b * (y * xinv ^ 2) + c * (y * xinv ^ 3) := by
  have hx2 : x ^ 2 * xinv ^ 3 = xinv := by
    calc x ^ 2 * xinv ^ 3 = (x * xinv) ^ 2 * xinv := by ring
      _ = 1 ^ 2 * xinv := by rw [hx]
      _ = xinv := by ring
  have hx3 : x ^ 3 * xinv ^ 3 = 1 := by
    calc x ^ 3 * xinv ^ 3 = (x * xinv) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hx]
      _ = 1 := by ring
  have hx1 : x * xinv ^ 3 = xinv ^ 2 := by
    calc x * xinv ^ 3 = (x * xinv) * xinv ^ 2 := by ring
      _ = 1 * xinv ^ 2 := by rw [hx]
      _ = xinv ^ 2 := by ring
  calc (y * xinv) ^ 3 = y * y ^ 2 * xinv ^ 3 := by ring
    _ = y * (x ^ 3 + a * x ^ 2 + b * x + c) * xinv ^ 3 := by rw [hcurve]
    _ = y * (x ^ 3 * xinv ^ 3) + a * (y * (x ^ 2 * xinv ^ 3)) +
        b * (y * (x * xinv ^ 3)) + c * (y * xinv ^ 3) := by ring
    _ = y * 1 + a * (y * xinv) + b * (y * xinv ^ 2) + c * (y * xinv ^ 3) := by
        rw [hx3, hx2, hx1]
    _ = y + a * (y * xinv) + b * (y * xinv ^ 2) + c * (y * xinv ^ 3) := by ring

private lemma part4b_elliptic_family :
    IsUnit (paramSmooth ^ 2 + 1) ∧
    (∃ s₀ : SmoothBaseF3 →+* ZMod 3,
      s₀ paramSmooth = 0 ∧ ¬ IsFiberOrdinary (hwMat1 paramSmooth) s₀) ∧
    (∃ s₁ : SmoothBaseF3 →+* ZMod 3,
      s₁ paramSmooth = 1 ∧ IsFiberOrdinary (hwMat1 paramSmooth) s₁) ∧
    ¬ Function.Bijective (hwLinearMap (hwMat1 paramSmooth)) ∧
    IsUnit (paramOrdinary ^ 2 + 1) ∧
    Function.Bijective (hwLinearMap (hwMat1 paramOrdinary)) := by
  have hs_unit : IsUnit (paramSmooth ^ 2 + 1) := by
    have hmap : paramSmooth ^ 2 + 1 =
        algebraMap (Polynomial (ZMod 3)) SmoothBaseF3 (Polynomial.X ^ 2 + 1) := by
      simp [paramSmooth, map_add, map_pow, map_one]
    rw [hmap]
    exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))
  have hs0_u : IsUnit (Polynomial.evalRingHom (0 : ZMod 3) (Polynomial.X ^ 2 + 1)) := by
    simp
  let s₀ : SmoothBaseF3 →+* ZMod 3 :=
    IsLocalization.Away.lift (x := (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))) hs0_u
  have hs0_val : s₀ paramSmooth = 0 := by
    simp [s₀, paramSmooth]
  have hs0_not_ord : ¬ IsFiberOrdinary (hwMat1 paramSmooth) s₀ := by
    unfold IsFiberOrdinary
    rw [hwLinearMap_bijective_iff_isUnit_det]
    have hdet : (hwSpec s₀ (hwMat1 paramSmooth)).det = 0 := by
      simp [hwSpec, hwMat1, hs0_val]
    rw [hdet]
    exact not_isUnit_zero
  have hs1_u : IsUnit (Polynomial.evalRingHom (1 : ZMod 3) (Polynomial.X ^ 2 + 1)) := by
    have h2 : Polynomial.evalRingHom (1 : ZMod 3) (Polynomial.X ^ 2 + 1) = (2 : ZMod 3) := by
      simp; decide
    rw [h2]
    exact isUnit_iff_exists_inv.mpr ⟨(2 : ZMod 3), by decide⟩
  let s₁ : SmoothBaseF3 →+* ZMod 3 :=
    IsLocalization.Away.lift (x := (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))) hs1_u
  have hs1_val : s₁ paramSmooth = 1 := by
    simp [s₁, paramSmooth]
  have hs1_ord : IsFiberOrdinary (hwMat1 paramSmooth) s₁ := by
    unfold IsFiberOrdinary
    rw [hwLinearMap_bijective_iff_isUnit_det]
    have hdet : (hwSpec s₁ (hwMat1 paramSmooth)).det = 1 := by
      simp [hwSpec, hwMat1, hs1_val]
    rw [hdet]
    exact isUnit_one
  have hnot_bij : ¬ Function.Bijective (hwLinearMap (hwMat1 paramSmooth)) := by
    intro hbij
    exact hs0_not_ord ((hwLinearMap_bijective_iff_forall_field _).mp hbij (ZMod 3) s₀)
  have hord_prod : IsUnit (paramOrdinary * (paramOrdinary ^ 2 + 1)) := by
    have hmap : paramOrdinary * (paramOrdinary ^ 2 + 1) =
        algebraMap (Polynomial (ZMod 3)) OrdinaryBaseF3 (Polynomial.X * (Polynomial.X ^ 2 + 1)) := by
      simp [paramOrdinary, map_mul, map_add, map_pow, map_one]
    rw [hmap]
    exact IsLocalization.Away.algebraMap_isUnit
      (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial (ZMod 3))
  rcases isUnit_iff_exists_inv.mp hord_prod with ⟨u, hu⟩
  have hord_t : IsUnit paramOrdinary := isUnit_iff_exists_inv.mpr ⟨(paramOrdinary ^ 2 + 1) * u, by rw [← mul_assoc, hu]⟩
  have hord_disc : IsUnit (paramOrdinary ^ 2 + 1) := isUnit_iff_exists_inv.mpr ⟨paramOrdinary * u, by rw [← mul_assoc, mul_comm (paramOrdinary ^ 2 + 1) paramOrdinary, hu]⟩
  have hord_bij : Function.Bijective (hwLinearMap (hwMat1 paramOrdinary)) := by
    rw [hwLinearMap_bijective_iff_isUnit_det]
    have hdet : (hwMat1 paramOrdinary).det = paramOrdinary := by
      simp [hwMat1]
    rw [hdet]
    exact hord_t
  exact ⟨hs_unit, ⟨s₀, hs0_val, hs0_not_ord⟩, ⟨s₁, hs1_val, hs1_ord⟩,
    hnot_bij, hord_disc, hord_bij⟩

theorem OMA.solution : type_of% @OMA.S_mo_83329.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _ R _ _ g A
    exact ⟨hwFrobOp_add A, hwFrobOp_smul A,
      hwLinearMap_bijective_iff_isUnit_det A,
      hwLinearMap_bijective_iff_forall_maximal A,
      hwLinearMap_bijective_iff_forall_field A⟩
  · intro p _ κ _ _ g A
    exact part2_field κ g A
  · intro p _ R _ _
    exact part3_deg0 (p := p) R
  · intro R _ _ a b c x y xinv hcurve hx
    exact part4a_cech_char3 R a b c x y xinv hcurve hx
  · exact part4b_elliptic_family
