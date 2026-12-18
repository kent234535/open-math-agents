import OMAStatements.S_mo_5945
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# First-Principles Proof of MathOverflow 5945: 2-Periodicity Morphisms and Morita Equivalences in KK-Theory

Proves `OMA.S_mo_5945.main` from first principles in Lean 4 without any axioms beyond the standard
kernel axioms.
-/

open OMA.S_mo_5945
open scoped Matrix TensorProduct

/-! ## 1. Bit-Flip and Sign Combinatorics -/

private lemma flipBit_involutive {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    flipBit j (flipBit j v) = v := by
  funext l
  unfold flipBit
  by_cases h : l = j
  · subst h
    simp
  · simp [h]

private lemma flipBit_eq_iff {k : ℕ} (j : Fin k) (u v : SpinorIndex k) :
    u = flipBit j v ↔ v = flipBit j u := by
  constructor <;> intro h <;> subst h <;> rw [flipBit_involutive]

private lemma flipBit_apply_self {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    flipBit j v j = !v j := by
  simp [flipBit]

private lemma flipBit_apply_ne {k : ℕ} {j l : Fin k} (h : l ≠ j) (v : SpinorIndex k) :
    flipBit j v l = v l := by
  simp [flipBit, h]

private lemma flipBit_comm {k : ℕ} {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) (v : SpinorIndex k) :
    flipBit j₁ (flipBit j₂ v) = flipBit j₂ (flipBit j₁ v) := by
  funext l
  unfold flipBit
  by_cases h1 : l = j₁
  · subst h1
    simp [h]
  · by_cases h2 : l = j₂
    · subst h2
      simp [h1]
    · simp [h1, h2]

private lemma prefixSign_sq {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    prefixSign j v * prefixSign j v = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro l _
  split_ifs <;> norm_num

private lemma prefixSign_star {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    star (prefixSign j v) = prefixSign j v := by
  unfold prefixSign
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro l _
  split_ifs <;> simp

private lemma prefixSign_flipBit_self {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    prefixSign j (flipBit j v) = prefixSign j v := by
  unfold prefixSign
  apply Finset.prod_congr rfl
  intro l _
  by_cases h : l = j
  · subst h
    simp
  · simp [flipBit_apply_ne h]

private lemma prefixSign_flipBit_of_lt_left {k : ℕ} {j₁ j₂ : Fin k} (h : j₁.1 < j₂.1)
    (v : SpinorIndex k) : prefixSign j₁ (flipBit j₂ v) = prefixSign j₁ v := by
  unfold prefixSign
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l = j₂
  · subst hl
    have hnot : ¬ (l.1 < j₁.1) := by omega
    simp [hnot]
  · simp [flipBit_apply_ne hl]

private lemma prefixSign_flipBit_of_lt_right {k : ℕ} {j₁ j₂ : Fin k} (h : j₁.1 < j₂.1)
    (v : SpinorIndex k) : prefixSign j₂ (flipBit j₁ v) = -prefixSign j₂ v := by
  unfold prefixSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
  have hrest :
      ∏ l ∈ Finset.univ.erase j₁, (if l.1 < j₂.1 ∧ flipBit j₁ v l = true then (-1 : ℂ) else 1) =
      ∏ l ∈ Finset.univ.erase j₁, (if l.1 < j₂.1 ∧ v l = true then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hne : l ≠ j₁ := Finset.ne_of_mem_erase hl
    simp [flipBit_apply_ne hne]
  rw [hrest, flipBit_apply_self]
  cases hval : v j₁ <;> simp [h]

private lemma paritySign_sq {k : ℕ} (v : SpinorIndex k) :
    paritySign v * paritySign v = 1 := by
  unfold paritySign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro l _
  cases v l <;> norm_num

private lemma paritySign_star {k : ℕ} (v : SpinorIndex k) :
    star (paritySign v) = paritySign v := by
  unfold paritySign
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro l _
  cases v l <;> simp

private lemma paritySign_flipBit {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    paritySign (flipBit j v) = -paritySign v := by
  unfold paritySign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest :
      ∏ l ∈ Finset.univ.erase j, (if flipBit j v l = true then (-1 : ℂ) else 1) =
      ∏ l ∈ Finset.univ.erase j, (if v l = true then (-1 : ℂ) else 1) := by
    apply Finset.prod_congr rfl
    intro l hl
    have hne : l ≠ j := Finset.ne_of_mem_erase hl
    simp [flipBit_apply_ne hne]
  rw [hrest, flipBit_apply_self]
  cases v j <;> simp

private lemma paritySign_zero (k : ℕ) : paritySign (fun _ : Fin k => false) = 1 := by
  simp [paritySign]

/-! ## 2. Jordan–Wigner Matrices and Clifford Relations -/

private noncomputable def jwCoeff (k : ℕ) (r : Fin (2 * k)) (v : SpinorIndex k) : ℂ :=
  if r.1 % 2 = 0 then 1
  else if v ⟨r.1 / 2, by omega⟩ then Complex.I else -Complex.I

private lemma jwMat_apply (k : ℕ) (r : Fin (2 * k)) (u v : SpinorIndex k) :
    jwMat k r u v =
      if u = flipBit ⟨r.1 / 2, by omega⟩ v then
        jwCoeff k r v * prefixSign ⟨r.1 / 2, by omega⟩ v
      else 0 := by
  by_cases h0 : r.1 % 2 = 0 <;> simp [jwMat, jwCoeff, h0]

private lemma jwMat_conjTranspose (k : ℕ) (r : Fin (2 * k)) : (jwMat k r)ᴴ = jwMat k r := by
  ext u v
  simp only [Matrix.conjTranspose_apply, jwMat_apply]
  by_cases h : u = flipBit ⟨r.1 / 2, by omega⟩ v
  · have h' : v = flipBit ⟨r.1 / 2, by omega⟩ u := (flipBit_eq_iff _ u v).mp h
    rw [if_pos h', if_pos h, h, star_mul, mul_comm (star (prefixSign _ _)), prefixSign_star,
      prefixSign_flipBit_self]
    congr 1
    unfold jwCoeff
    by_cases h0 : r.1 % 2 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, flipBit_apply_self]
      cases v ⟨r.1 / 2, by omega⟩ <;> simp
  · have h' : ¬ (v = flipBit ⟨r.1 / 2, by omega⟩ u) := mt (flipBit_eq_iff _ u v).mpr h
    simp [h, h']

private lemma jwMat_mul_apply (k : ℕ) (r s : Fin (2 * k)) (u v : SpinorIndex k) :
    (jwMat k r * jwMat k s) u v =
      let jr : Fin k := ⟨r.1 / 2, by omega⟩
      let js : Fin k := ⟨s.1 / 2, by omega⟩
      if u = flipBit jr (flipBit js v) then
        (jwCoeff k r (flipBit js v) * prefixSign jr (flipBit js v)) *
        (jwCoeff k s v * prefixSign js v)
      else 0 := by
  simp only [Matrix.mul_apply, jwMat_apply]
  set jr : Fin k := ⟨r.1 / 2, by omega⟩
  set js : Fin k := ⟨s.1 / 2, by omega⟩
  rw [Finset.sum_eq_single (flipBit js v)]
  · simp
  · intro w _ hw
    have hne : w ≠ flipBit js v := hw
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma jwCoeff_flipBit_self (k : ℕ) (r : Fin (2 * k)) (v : SpinorIndex k) :
    jwCoeff k r (flipBit ⟨r.1 / 2, by omega⟩ v) * jwCoeff k r v = 1 := by
  unfold jwCoeff
  by_cases h0 : r.1 % 2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, flipBit_apply_self]
    cases v ⟨r.1 / 2, by omega⟩ <;> simp

private lemma jwCoeff_flipBit_ne (k : ℕ) (r : Fin (2 * k)) {j : Fin k}
    (h : ⟨r.1 / 2, by omega⟩ ≠ j) (v : SpinorIndex k) :
    jwCoeff k r (flipBit j v) = jwCoeff k r v := by
  unfold jwCoeff
  by_cases h0 : r.1 % 2 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, flipBit_apply_ne h]

private lemma jwMat_anticomm (k : ℕ) (r s : Fin (2 * k)) :
    jwMat k r * jwMat k s + jwMat k s * jwMat k r = if r = s then (2 : ℂ) • 1 else 0 := by
  ext u v
  simp only [Matrix.add_apply, jwMat_mul_apply]
  set jr : Fin k := ⟨r.1 / 2, by omega⟩
  set js : Fin k := ⟨s.1 / 2, by omega⟩
  by_cases hrs : r = s
  · subst hrs
    have hjeq : js = jr := rfl
    rw [hjeq, flipBit_involutive]
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    split_ifs with huv
    · have h1 :
          (jwCoeff k r (flipBit jr v) * prefixSign jr (flipBit jr v)) *
          (jwCoeff k r v * prefixSign jr v) = 1 := by
        rw [prefixSign_flipBit_self]
        calc
          (jwCoeff k r (flipBit jr v) * prefixSign jr v) * (jwCoeff k r v * prefixSign jr v)
              = (jwCoeff k r (flipBit jr v) * jwCoeff k r v) *
                (prefixSign jr v * prefixSign jr v) := by ring
          _ = 1 * 1 := by rw [jwCoeff_flipBit_self, prefixSign_sq]
          _ = 1 := one_mul 1
      rw [h1]
      ring
    · ring
  · simp only [hrs, ↓reduceIte, Matrix.zero_apply]
    by_cases hj : jr = js
    · have hjeq : r.1 / 2 = s.1 / 2 := congrArg Fin.val hj
      have hpar : r.1 % 2 ≠ s.1 % 2 := by
        intro hp
        apply hrs
        apply Fin.ext
        omega
      rw [hj, flipBit_involutive]
      split_ifs with huv
      · rw [prefixSign_flipBit_self]
        have hps : prefixSign js v * prefixSign js v = 1 := prefixSign_sq js v
        have hsum :
            jwCoeff k r (flipBit js v) * jwCoeff k s v +
            jwCoeff k s (flipBit js v) * jwCoeff k r v = 0 := by
          unfold jwCoeff
          have hfin : (⟨r.1 / 2, by omega⟩ : Fin k) = js := hj
          have hfin' : (⟨s.1 / 2, by omega⟩ : Fin k) = js := rfl
          rw [hfin, hfin', flipBit_apply_self]
          by_cases hr0 : r.1 % 2 = 0
          · have hs0 : s.1 % 2 ≠ 0 := by omega
            simp only [hr0, hs0, ↓reduceIte]
            cases v js <;> simp
          · have hs0 : s.1 % 2 = 0 := by omega
            simp only [hr0, hs0, ↓reduceIte]
            cases v js <;> simp
        calc
          (jwCoeff k r (flipBit js v) * prefixSign js v) * (jwCoeff k s v * prefixSign js v) +
          (jwCoeff k s (flipBit js v) * prefixSign js v) * (jwCoeff k r v * prefixSign js v)
              = (jwCoeff k r (flipBit js v) * jwCoeff k s v +
                 jwCoeff k s (flipBit js v) * jwCoeff k r v) *
                (prefixSign js v * prefixSign js v) := by ring
          _ = 0 * 1 := by rw [hsum, hps]
          _ = 0 := zero_mul 1
      · ring
    · have hcomm : flipBit jr (flipBit js v) = flipBit js (flipBit jr v) := flipBit_comm hj v
      rw [hcomm]
      split_ifs with huv
      · have hcr : jwCoeff k r (flipBit js v) = jwCoeff k r v := jwCoeff_flipBit_ne k r hj v
        have hcs : jwCoeff k s (flipBit jr v) = jwCoeff k s v :=
          jwCoeff_flipBit_ne k s (Ne.symm hj) v
        rw [hcr, hcs]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · rw [prefixSign_flipBit_of_lt_left hlt, prefixSign_flipBit_of_lt_right hlt]
          ring
        · rw [prefixSign_flipBit_of_lt_right hgt, prefixSign_flipBit_of_lt_left hgt]
          ring
      · ring

private lemma jwMat_pair_chirality (k : ℕ) (j : Fin k) :
    Complex.I • (jwMat k ⟨2 * j.1, by omega⟩ * jwMat k ⟨2 * j.1 + 1, by omega⟩) =
      Matrix.diagonal (fun v : SpinorIndex k => if v j then (-1 : ℂ) else 1) := by
  ext u v
  simp only [Matrix.smul_apply, smul_eq_mul, jwMat_mul_apply, Matrix.diagonal_apply]
  have hj1 : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  have hj2 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  rw [hj1, hj2, flipBit_involutive]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, prefixSign_flipBit_self]
    have h1 : jwCoeff k ⟨2 * j.1, by omega⟩ (flipBit j u) = 1 := by
      unfold jwCoeff
      simp
    have h2 : jwCoeff k ⟨2 * j.1 + 1, by omega⟩ u = if u j then Complex.I else -Complex.I := by
      unfold jwCoeff
      simp [hj2]
    rw [h1, h2]
    have hps : prefixSign j u * prefixSign j u = 1 := prefixSign_sq j u
    cases hu : u j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      calc
        Complex.I * (1 * prefixSign j u * (-Complex.I * prefixSign j u))
            = -(Complex.I * Complex.I) * (prefixSign j u * prefixSign j u) := by ring
        _ = -(-1) * 1 := by rw [Complex.I_mul_I, hps]
        _ = 1 := by ring
    · simp only [↓reduceIte]
      calc
        Complex.I * (1 * prefixSign j u * (Complex.I * prefixSign j u))
            = (Complex.I * Complex.I) * (prefixSign j u * prefixSign j u) := by ring
        _ = (-1) * 1 := by rw [Complex.I_mul_I, hps]
        _ = -1 := by ring
  · simp [huv]

/-! ## 3. Universal Clifford Homomorphism `spinorAlgHom` and Bijectivity -/

private noncomputable def jwLin (k : ℕ) : (Fin (2 * k) → ℂ) →ₗ[ℂ] SpinorMat k where
  toFun x := ∑ r : Fin (2 * k), x r • jwMat k r
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma jwLin_sq (k : ℕ) (x : Fin (2 * k) → ℂ) :
    jwLin k x * jwLin k x = algebraMap ℂ (SpinorMat k) (cliffordQuad k x) := by
  have h2 : (2 : ℂ) • (jwLin k x * jwLin k x) =
      (2 : ℂ) • algebraMap ℂ (SpinorMat k) (cliffordQuad k x) := by
    have hsum :
        jwLin k x * jwLin k x + jwLin k x * jwLin k x =
          ∑ r : Fin (2 * k), ∑ s : Fin (2 * k),
            (x r * x s) • (jwMat k r * jwMat k s + jwMat k s * jwMat k r) := by
      have hexp1 :
          jwLin k x * jwLin k x =
            ∑ r : Fin (2 * k), ∑ s : Fin (2 * k),
              (x r * x s) • (jwMat k r * jwMat k s) := by
        simp only [jwLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hexp2 :
          jwLin k x * jwLin k x =
            ∑ r : Fin (2 * k), ∑ s : Fin (2 * k),
              (x r * x s) • (jwMat k s * jwMat k r) := by
        rw [hexp1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        rw [mul_comm (x s) (x r)]
      conv_lhs => arg 1; rw [hexp1]
      conv_lhs => arg 2; rw [hexp2]
      simp only [← Finset.sum_add_distrib, ← smul_add]
    have htwo : (2 : ℂ) • (jwLin k x * jwLin k x) =
        jwLin k x * jwLin k x + jwLin k x * jwLin k x := by
      rw [two_smul]
    rw [htwo, hsum]
    have hrhs :
        (∑ r : Fin (2 * k), ∑ s : Fin (2 * k),
            (x r * x s) • (jwMat k r * jwMat k s + jwMat k s * jwMat k r)) =
          (2 : ℂ) • ((∑ r : Fin (2 * k), x r * x r) • (1 : SpinorMat k)) := by
      simp only [jwMat_anticomm, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, smul_smul, ← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hrhs]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one]
    congr 1
    unfold cliffordQuad
    simp [QuadraticMap.weightedSumSquares_apply]
  have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2
  simp only [smul_smul] at hinv
  norm_num at hinv
  exact hinv

private noncomputable def spinorAlgHom (k : ℕ) : CliffEven k →ₐ[ℂ] SpinorMat k :=
  CliffordAlgebra.lift (cliffordQuad k) ⟨jwLin k, jwLin_sq k⟩

private lemma spinorAlgHom_gen (k : ℕ) (r : Fin (2 * k)) :
    spinorAlgHom k (cliffordGen k r) = jwMat k r := by
  unfold spinorAlgHom cliffordGen
  rw [CliffordAlgebra.lift_ι_apply]
  change ∑ s : Fin (2 * k), (Pi.single r (1 : ℂ) : Fin (2 * k) → ℂ) s • jwMat k s = jwMat k r
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [Pi.single_eq_of_ne hs]
  · intro h
    exact absurd (Finset.mem_univ r) h

private lemma spinorAlgHom_pairChirality (k : ℕ) (j : Fin k) :
    spinorAlgHom k (pairChirality k j) =
      Matrix.diagonal (fun v : SpinorIndex k => if v j then (-1 : ℂ) else 1) := by
  unfold pairChirality
  rw [map_smul, map_mul, spinorAlgHom_gen, spinorAlgHom_gen, jwMat_pair_chirality]

private lemma list_prod_diagonal {α : Type*} [DecidableEq α] [Fintype α] {ι : Type*}
    (L : List ι) (f : ι → α → ℂ) :
    (L.map (fun i => Matrix.diagonal (f i))).prod =
      Matrix.diagonal (fun v => (L.map (fun i => f i v)).prod) := by
  induction L with
  | nil =>
    ext u v
    by_cases h : u = v <;> simp [h]
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

private noncomputable def diagProjElem (k : ℕ) (u : SpinorIndex k) : CliffEven k :=
  ((List.finRange k).map
    (fun j => ((2 : ℂ)⁻¹) • (1 + (if u j then (-1 : ℂ) else 1) • pairChirality k j))).prod

private lemma spinorAlgHom_diagProjElem (k : ℕ) (u : SpinorIndex k) :
    spinorAlgHom k (diagProjElem k u) = Matrix.single u u (1 : ℂ) := by
  unfold diagProjElem
  rw [map_list_prod, List.map_map]
  have hmap :
      List.map (spinorAlgHom k ∘
        fun j => ((2 : ℂ)⁻¹) • (1 + (if u j then (-1 : ℂ) else 1) • pairChirality k j))
        (List.finRange k) =
      (List.finRange k).map
        (fun j => Matrix.diagonal (fun v : SpinorIndex k => if v j = u j then (1 : ℂ) else 0)) := by
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, map_smul, map_add, map_one, spinorAlgHom_pairChirality]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        smul_eq_mul]
      cases ha : a j <;> cases hu : u j <;> norm_num
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hab,
        Matrix.diagonal_apply_ne _ hab, smul_eq_mul, add_zero, mul_zero]
  rw [hmap, list_prod_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq, Matrix.single_apply, and_self]
    by_cases hau : u = a
    · subst hau
      simp only [↓reduceIte]
      apply List.prod_eq_one
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      rfl
    · simp only [hau, ↓reduceIte]
      have hex : ∃ j : Fin k, a j ≠ u j := by
        by_contra hall
        push Not at hall
        exact hau (funext hall).symm
      rcases hex with ⟨j, hj⟩
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
      simp [hj]
  · simp only [Matrix.diagonal_apply_ne _ hab, Matrix.single_apply]
    symm
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h1.symm.trans h2) hab

private lemma spinorAlgHom_minimalProj (k : ℕ) :
    spinorAlgHom k (minimalProj k) = zeroProj k := by
  have hEq : minimalProj k = diagProjElem k (fun _ => false) := by
    unfold minimalProj diagProjElem
    congr 1
    apply List.map_congr_left
    intro j _
    simp
  rw [hEq, spinorAlgHom_diagProjElem]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [zeroProj, Matrix.single_apply, eq_comm]
  · simp only [zeroProj, Matrix.diagonal_apply_ne _ hab, Matrix.single_apply]
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h1.symm.trans h2) hab

private noncomputable def flipWord (k : ℕ) (L : List (Fin k)) : CliffEven k :=
  (L.map (fun j => cliffordGen k ⟨2 * j.1, by omega⟩)).prod

private lemma spinorAlgHom_flipWord_entry (k : ℕ) (L : List (Fin k)) (v : SpinorIndex k) :
    let c := (spinorAlgHom k (flipWord k L)) (L.foldr flipBit v) v
    c * c = 1 := by
  induction L with
  | nil =>
    simp [flipWord]
  | cons j L ih =>
    have hcons : flipWord k (j :: L) = cliffordGen k ⟨2 * j.1, by omega⟩ * flipWord k L := rfl
    dsimp only
    rw [hcons, map_mul, spinorAlgHom_gen, List.foldr_cons]
    set w := L.foldr flipBit v
    have hmul :
        (jwMat k ⟨2 * j.1, by omega⟩ * spinorAlgHom k (flipWord k L)) (flipBit j w) v =
          prefixSign j w * (spinorAlgHom k (flipWord k L)) w v := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single w]
      · rw [jwMat_apply]
        have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        have hmod : (2 * j.1) % 2 = 0 := by omega
        rw [hj]
        simp [jwCoeff, hmod]
      · intro x _ hx
        rw [jwMat_apply]
        have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
        have hne : flipBit j w ≠ flipBit j x := by
          intro heq
          apply hx
          have := congrArg (flipBit j) heq
          simpa [flipBit_involutive] using this.symm
        rw [hj]
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ w) h
    rw [hmul]
    calc
      (prefixSign j w * (spinorAlgHom k (flipWord k L)) w v) *
          (prefixSign j w * (spinorAlgHom k (flipWord k L)) w v)
          = (prefixSign j w * prefixSign j w) *
            ((spinorAlgHom k (flipWord k L)) w v * (spinorAlgHom k (flipWord k L)) w v) := by ring
      _ = 1 * 1 := by rw [prefixSign_sq, ih]
      _ = 1 := one_mul 1

private lemma foldr_flipBit_filter_ne {k : ℕ} (u v : SpinorIndex k) :
    ((List.finRange k).filter (fun j => decide (u j ≠ v j))).foldr flipBit v = u := by
  have haux : ∀ (L : List (Fin k)), L.Nodup → ∀ (i : Fin k),
      (L.foldr flipBit v) i = if i ∈ L then !v i else v i := by
    intro L hnd
    induction L with
    | nil => intro i; simp
    | cons a L ih =>
      rw [List.nodup_cons] at hnd
      intro i
      rw [List.foldr_cons]
      by_cases hia : i = a
      · subst hia
        rw [flipBit_apply_self, ih hnd.2]
        simp [hnd.1]
      · rw [flipBit_apply_ne hia, ih hnd.2]
        simp [hia]
  funext i
  have hnd : ((List.finRange k).filter (fun j => decide (u j ≠ v j))).Nodup :=
    (List.nodup_finRange k).filter _
  rw [haux _ hnd i]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  cases hu : u i <;> cases hv : v i <;> simp

private lemma spinorAlgHom_surjective (k : ℕ) : Function.Surjective (spinorAlgHom k) := by
  have hsingle : ∀ u v : SpinorIndex k,
      ∃ x : CliffEven k, spinorAlgHom k x = Matrix.single u v (1 : ℂ) := by
    intro u v
    set L := (List.finRange k).filter (fun j => decide (u j ≠ v j))
    have hfold : L.foldr flipBit v = u := foldr_flipBit_filter_ne u v
    set c : ℂ := (spinorAlgHom k (flipWord k L)) u v
    have hc : c * c = 1 := by
      have h := spinorAlgHom_flipWord_entry k L v
      simpa only [hfold] using h
    refine ⟨c • (diagProjElem k u * flipWord k L * diagProjElem k v), ?_⟩
    rw [map_smul, map_mul, map_mul, spinorAlgHom_diagProjElem, spinorAlgHom_diagProjElem]
    have hmul_single :
        Matrix.single u u (1 : ℂ) * spinorAlgHom k (flipWord k L) * Matrix.single v v (1 : ℂ) =
          c • Matrix.single u v (1 : ℂ) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases ha : u = a
      · subst ha
        by_cases hb : v = b
        · subst hb
          rw [Finset.sum_eq_single v]
          · rw [Finset.sum_eq_single u]
            · simp [c]
            · intro y _ hy; simp [Ne.symm hy]
            · intro h; exact absurd (Finset.mem_univ u) h
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ v) h
        · simp [hb]
      · simp [ha]
    rw [hmul_single, smul_smul, hc, one_smul]
  intro A
  choose f hf using hsingle
  refine ⟨∑ u : SpinorIndex k, ∑ v : SpinorIndex k, A u v • f u v, ?_⟩
  simp only [map_sum, map_smul, hf]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro v _ hv
      simp [hv]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    simp [hu]
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma cliffordGen_sq (k : ℕ) (r : Fin (2 * k)) :
    cliffordGen k r * cliffordGen k r = 1 := by
  unfold cliffordGen
  rw [CliffordAlgebra.ι_sq_scalar]
  have hq : cliffordQuad k (Pi.single r (1 : ℂ)) = 1 := by
    unfold cliffordQuad
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, one_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs
      simp [Pi.single_eq_of_ne hs]
    · intro h
      exact absurd (Finset.mem_univ r) h
  rw [hq, map_one]

private lemma cliffordGen_anticomm (k : ℕ) {r s : Fin (2 * k)} (h : r ≠ s) :
    cliffordGen k r * cliffordGen k s = -(cliffordGen k s * cliffordGen k r) := by
  unfold cliffordGen
  apply CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
  unfold QuadraticMap.IsOrtho cliffordQuad
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul, one_mul]
  have hsum :
      ∑ t : Fin (2 * k),
        ((Pi.single r (1 : ℂ) : Fin (2 * k) → ℂ) t + (Pi.single s (1 : ℂ) : Fin (2 * k) → ℂ) t) *
        ((Pi.single r (1 : ℂ) : Fin (2 * k) → ℂ) t + (Pi.single s (1 : ℂ) : Fin (2 * k) → ℂ) t) =
      ∑ t : Fin (2 * k),
        ((Pi.single r (1 : ℂ) : Fin (2 * k) → ℂ) t * (Pi.single r (1 : ℂ) : Fin (2 * k) → ℂ) t +
         (Pi.single s (1 : ℂ) : Fin (2 * k) → ℂ) t * (Pi.single s (1 : ℂ) : Fin (2 * k) → ℂ) t) := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases htr : t = r
    · subst htr
      simp [Pi.single_eq_of_ne h]
    · simp [Pi.single_eq_of_ne htr]
  rw [hsum, Finset.sum_add_distrib]

private noncomputable def cliffWord (k : ℕ) (S : Fin (2 * k) → Bool) : CliffEven k :=
  (((List.finRange (2 * k)).filter (fun r => S r)).map (cliffordGen k)).prod

-- Better: compute the exact sorted list for `e_r * cliffWord k S` directly using `List.finRange`!
private lemma cliffordGen_mul_cliffWord (k : ℕ) (r : Fin (2 * k)) (S : Fin (2 * k) → Bool) :
    ∃ ε : ℂ, cliffordGen k r * cliffWord k S =
      ε • cliffWord k (Function.update S r (!S r)) := by
  have haux :
      ∀ (L : List (Fin (2 * k))), L.Nodup →
        (∀ a ∈ L, a ≠ r) →
        cliffordGen k r * (L.map (cliffordGen k)).prod =
          ((-1 : ℂ) ^ L.length) • ((L.map (cliffordGen k)).prod * cliffordGen k r) := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a L ih =>
      intro hnd hne
      rw [List.nodup_cons] at hnd
      have ha : r ≠ a := Ne.symm (hne a (List.mem_cons_self))
      have hL : ∀ b ∈ L, b ≠ r := fun b hb => hne b (List.mem_cons_of_mem a hb)
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [← mul_assoc, cliffordGen_anticomm k ha, neg_mul, mul_assoc, ih hnd.2 hL]
      rw [pow_succ, mul_smul, neg_one_smul, smul_neg, mul_smul_comm, mul_assoc]
  -- Split `List.finRange (2 * k)` at `r` into `L₁ ++ [r] ++ L₂`
  have hsplit : List.finRange (2 * k) =
      (List.finRange (2 * k)).filter (fun s => decide (s.1 < r.1)) ++
      [r] ++
      (List.finRange (2 * k)).filter (fun s => decide (r.1 < s.1)) := by
    have hsorted : (List.finRange (2 * k)).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [Fin.lt_def, hij]
    have hnd := List.nodup_finRange (2 * k)
    have hmem : r ∈ List.finRange (2 * k) := List.mem_finRange r
    rcases List.append_of_mem hmem with ⟨L₁, L₂, hEq⟩
    rw [hEq] at hsorted
    have hpw_left : ∀ s ∈ L₁, s < r := by
      intro s hs
      have := (List.pairwise_append.mp hsorted).2.2 s hs r (List.mem_cons_self)
      exact this
    have hpw_right : ∀ s ∈ L₂, r < s := by
      intro s hs
      have := (List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 s hs
      exact this
    have hfilt1 : (L₁ ++ r :: L₂).filter (fun s => decide (s.1 < r.1)) = L₁ := by
      rw [List.filter_append, List.filter_cons]
      have h1 : L₁.filter (fun s => decide (s.1 < r.1)) = L₁ :=
        List.filter_eq_self.mpr (fun s hs => decide_eq_true (hpw_left s hs))
      have h2 : L₂.filter (fun s => decide (s.1 < r.1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun s hs => by
          have hlt : r.1 < s.1 := hpw_right s hs
          simp only [decide_eq_true_eq]
          omega)
      simp only [h1, h2, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
    have hfilt2 : (L₁ ++ r :: L₂).filter (fun s => decide (r.1 < s.1)) = L₂ := by
      rw [List.filter_append, List.filter_cons]
      have h1 : L₁.filter (fun s => decide (r.1 < s.1)) = [] :=
        List.filter_eq_nil_iff.mpr (fun s hs => by
          have hlt : s.1 < r.1 := hpw_left s hs
          simp only [decide_eq_true_eq]
          omega)
      have h2 : L₂.filter (fun s => decide (r.1 < s.1)) = L₂ :=
        List.filter_eq_self.mpr (fun s hs => decide_eq_true (hpw_right s hs))
      simp only [h1, h2, lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.nil_append]
    rw [hEq, hfilt1, hfilt2]
    simp
  set A := ((List.finRange (2 * k)).filter (fun s => decide (s.1 < r.1))).filter (fun s => S s)
  set B := ((List.finRange (2 * k)).filter (fun s => decide (r.1 < s.1))).filter (fun s => S s)
  have hA_upd :
      ((List.finRange (2 * k)).filter (fun s => decide (s.1 < r.1))).filter
        (fun s => Function.update S r (!S r) s) = A := by
    apply List.filter_congr
    intro s hs
    have hlt : s.1 < r.1 := of_decide_eq_true (List.mem_filter.mp hs).2
    have hne : s ≠ r := by intro h; subst h; omega
    simp [Function.update_of_ne hne]
  have hB_upd :
      ((List.finRange (2 * k)).filter (fun s => decide (r.1 < s.1))).filter
        (fun s => Function.update S r (!S r) s) = B := by
    apply List.filter_congr
    intro s hs
    have hgt : r.1 < s.1 := of_decide_eq_true (List.mem_filter.mp hs).2
    have hne : s ≠ r := by intro h; subst h; omega
    simp [Function.update_of_ne hne]
  have hA_nd : A.Nodup := ((List.nodup_finRange (2 * k)).filter _).filter _
  have hA_ne : ∀ a ∈ A, a ≠ r := by
    intro a ha
    have hlt : a.1 < r.1 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp ha).1).2
    intro h; subst h; omega
  have hcomm := haux A hA_nd hA_ne
  refine ⟨(-1 : ℂ) ^ A.length, ?_⟩
  unfold cliffWord
  rw [hsplit]
  simp only [List.filter_append, List.filter_cons, List.filter_nil, hA_upd, hB_upd,
    Function.update_self]
  cases hSr : S r
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.append_nil,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    change cliffordGen k r * ((A.map (cliffordGen k)).prod * (B.map (cliffordGen k)).prod) = _
    rw [← mul_assoc, hcomm, smul_mul_assoc, mul_assoc]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.append_nil,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    change cliffordGen k r * ((A.map (cliffordGen k)).prod * cliffordGen k r *
      (B.map (cliffordGen k)).prod) = _
    rw [← mul_assoc, ← mul_assoc, hcomm, smul_mul_assoc, mul_assoc,
      cliffordGen_sq, mul_one, smul_mul_assoc]

private lemma cliffWord_span_top (k : ℕ) :
    Submodule.span ℂ (Set.range (cliffWord k)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine CliffordAlgebra.induction (C := fun y => y ∈ Submodule.span ℂ (Set.range (cliffWord k)))
    ?_ ?_ ?_ ?_ x
  · intro c
    have h1 : (1 : CliffEven k) = cliffWord k (fun _ => false) := by
      unfold cliffWord
      have hnil : (List.finRange (2 * k)).filter (fun _ => false) = [] := by
        simp
      rw [hnil]
      simp
    rw [Algebra.algebraMap_eq_smul_one, h1]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨fun _ => false, rfl⟩)
  · intro m
    have hm : m = ∑ r : Fin (2 * k), m r • Pi.single r (1 : ℂ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hm, map_sum]
    apply Submodule.sum_mem
    intro r _
    rw [map_smul]
    apply Submodule.smul_mem
    have hgen : cliffordGen k r = cliffWord k (fun s => decide (s = r)) := by
      unfold cliffWord
      have hfilt : (List.finRange (2 * k)).filter (fun s => decide (s = r)) = [r] := by
        have hnd := List.nodup_finRange (2 * k)
        have hmem : r ∈ List.finRange (2 * k) := List.mem_finRange r
        rcases List.append_of_mem hmem with ⟨L₁, L₂, hEq⟩
        rw [hEq] at hnd ⊢
        have h1 : r ∉ L₁ := by
          intro h
          have := (List.nodup_append.mp hnd).2.2 r h r List.mem_cons_self
          exact this rfl
        have h2 : r ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
        rw [List.filter_append, List.filter_cons]
        have hf1 : L₁.filter (fun s => decide (s = r)) = [] :=
          List.filter_eq_nil_iff.mpr (fun s hs => by
            simp only [decide_eq_true_eq]
            intro h; subst h; exact h1 hs)
        have hf2 : L₂.filter (fun s => decide (s = r)) = [] :=
          List.filter_eq_nil_iff.mpr (fun s hs => by
            simp only [decide_eq_true_eq]
            intro h; subst h; exact h2 hs)
        simp [hf1, hf2]
      rw [hfilt]
      simp
    change cliffordGen k r ∈ Submodule.span ℂ (Set.range (cliffWord k))
    rw [hgen]
    exact Submodule.subset_span ⟨fun s => decide (s = r), rfl⟩
  · intro a b ha hb
    -- Show `a * b` is in the span by inducting on `a` using left multiplication by `cliffordGen`
    have hleft : ∀ y : CliffEven k,
        (∀ z ∈ Submodule.span ℂ (Set.range (cliffWord k)),
          y * z ∈ Submodule.span ℂ (Set.range (cliffWord k))) := by
      intro y
      refine CliffordAlgebra.induction
        (C := fun y => ∀ z ∈ Submodule.span ℂ (Set.range (cliffWord k)),
          y * z ∈ Submodule.span ℂ (Set.range (cliffWord k)))
        ?_ ?_ ?_ ?_ y
      · intro c z hz
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ c hz
      · intro m z hz
        have hm : m = ∑ r : Fin (2 * k), m r • Pi.single r (1 : ℂ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        rw [hm, map_sum, Finset.sum_mul]
        apply Submodule.sum_mem
        intro r _
        rw [map_smul, smul_mul_assoc]
        apply Submodule.smul_mem
        change cliffordGen k r * z ∈ Submodule.span ℂ (Set.range (cliffWord k))
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨S, rfl⟩
          rcases cliffordGen_mul_cliffWord k r S with ⟨ε, hε⟩
          rw [hε]
          exact Submodule.smul_mem _ ε (Submodule.subset_span ⟨Function.update S r (!S r), rfl⟩)
        · simp
        · intro u v _ _ hu hv
          rw [mul_add]
          exact Submodule.add_mem _ hu hv
        · intro c u _ hu
          rw [mul_smul_comm]
          exact Submodule.smul_mem _ c hu
      · intro u v hu hv z hz
        rw [mul_assoc]
        exact hu _ (hv z hz)
      · intro u v hu hv z hz
        rw [add_mul]
        exact Submodule.add_mem _ (hu z hz) (hv z hz)
    exact hleft a b hb
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

private lemma spinorAlgHom_injective (k : ℕ) : Function.Injective (spinorAlgHom k) := by
  let linSpan : ((Fin (2 * k) → Bool) → ℂ) →ₗ[ℂ] CliffEven k :=
    { toFun := fun c => ∑ S : Fin (2 * k) → Bool, c S • cliffWord k S
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, mul_smul] }
  have hlin_surj : Function.Surjective linSpan := by
    intro x
    have hx : x ∈ Submodule.span ℂ (Set.range (cliffWord k)) := by
      rw [cliffWord_span_top]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨S, rfl⟩
      refine ⟨(Pi.single S (1 : ℂ) : (Fin (2 * k) → Bool) → ℂ), ?_⟩
      change ∑ T : Fin (2 * k) → Bool,
        (Pi.single S (1 : ℂ) : (Fin (2 * k) → Bool) → ℂ) T • cliffWord k T = cliffWord k S
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hT; simp [Pi.single_eq_of_ne hT]
      · intro h; exact absurd (Finset.mem_univ S) h
    · exact ⟨0, by simp [linSpan]⟩
    · rintro u v _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, map_add linSpan c d⟩
    · rintro a u _ ⟨c, rfl⟩
      exact ⟨a • c, map_smul linSpan a c⟩
  let comp : ((Fin (2 * k) → Bool) → ℂ) →ₗ[ℂ] SpinorMat k :=
    (spinorAlgHom k).toLinearMap.comp linSpan
  have hcomp_surj : Function.Surjective comp :=
    (spinorAlgHom_surjective k).comp hlin_surj
  have hfin_eq : Module.finrank ℂ ((Fin (2 * k) → Bool) → ℂ) = Module.finrank ℂ (SpinorMat k) := by
    rw [Module.finrank_pi, Module.finrank_matrix]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Module.finrank_self]
    ring
  have hcomp_inj : Function.Injective comp :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hcomp_surj
  intro x y hxy
  rcases hlin_surj x with ⟨cx, rfl⟩
  rcases hlin_surj y with ⟨cy, rfl⟩
  have hceq : cx = cy := hcomp_inj hxy
  rw [hceq]

private noncomputable def spinorAlgEquiv (k : ℕ) : CliffEven k ≃ₐ[ℂ] SpinorMat k :=
  AlgEquiv.ofBijective (spinorAlgHom k) ⟨spinorAlgHom_injective k, spinorAlgHom_surjective k⟩

/-! ## 4. Volume Element, Grading Compatibility, Minimal Projection, and Full Corner -/

private lemma pairChirality_mem_even (k : ℕ) (j : Fin k) :
    pairChirality k j ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 := by
  unfold pairChirality cliffordGen
  exact Submodule.smul_mem _ Complex.I (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _)

private lemma list_prod_mem_even (k : ℕ) (L : List (CliffEven k))
    (hL : ∀ x ∈ L, x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0) :
    L.prod ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 := by
  induction L with
  | nil =>
    exact CliffordAlgebra.one_le_evenOdd_zero (cliffordQuad k) (Submodule.mem_one.mpr ⟨1, map_one (algebraMap ℂ (CliffEven k))⟩)
  | cons a L ih =>
    rw [List.prod_cons]
    have ha := hL a List.mem_cons_self
    have hL' := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
    have hmul := CliffordAlgebra.evenOdd_mul_le (cliffordQuad k) 0 0
    have hmem : a * L.prod ∈
        CliffordAlgebra.evenOdd (cliffordQuad k) 0 * CliffordAlgebra.evenOdd (cliffordQuad k) 0 :=
      Submodule.mul_mem_mul ha hL'
    simpa using hmul hmem

private lemma volumeElem_mem_even (k : ℕ) :
    volumeElem k ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 := by
  apply list_prod_mem_even
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  exact pairChirality_mem_even k j

private lemma minimalProj_mem_even (k : ℕ) :
    minimalProj k ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 := by
  apply list_prod_mem_even
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  apply Submodule.smul_mem
  apply Submodule.add_mem
  · exact CliffordAlgebra.one_le_evenOdd_zero (cliffordQuad k) (Submodule.mem_one.mpr ⟨1, map_one (algebraMap ℂ (CliffEven k))⟩)
  · exact pairChirality_mem_even k j

private lemma spinorAlgEquiv_volumeElem (k : ℕ) :
    spinorAlgEquiv k (volumeElem k) = Matrix.diagonal (paritySign (k := k)) := by
  change spinorAlgHom k (volumeElem k) = Matrix.diagonal (paritySign (k := k))
  unfold volumeElem
  rw [map_list_prod, List.map_map]
  have hmap :
      List.map (spinorAlgHom k ∘ pairChirality k) (List.finRange k) =
      (List.finRange k).map
        (fun j => Matrix.diagonal (fun v : SpinorIndex k => if v j then (-1 : ℂ) else 1)) := by
    apply List.map_congr_left
    intro j _
    exact spinorAlgHom_pairChirality k j
  rw [hmap, list_prod_diagonal]
  congr 1

private lemma volumeElem_mat_sq (k : ℕ) :
    Matrix.diagonal (paritySign (k := k)) * Matrix.diagonal (paritySign (k := k)) = 1 := by
  ext u v
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : u = v
  · subst h
    simp [paritySign_sq]
  · simp [h]

private lemma volumeElem_mat_conjTranspose (k : ℕ) :
    (Matrix.diagonal (paritySign (k := k)))ᴴ = Matrix.diagonal (paritySign (k := k)) := by
  ext u v
  by_cases h : u = v
  · subst h
    simp [paritySign_star]
  · simp [h, Ne.symm h]

private lemma volumeElem_mat_anticomm_jwMat (k : ℕ) (r : Fin (2 * k)) :
    Matrix.diagonal (paritySign (k := k)) * jwMat k r =
      -(jwMat k r * Matrix.diagonal (paritySign (k := k))) := by
  ext u v
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, jwMat_apply]
  split_ifs with h
  · subst h
    rw [paritySign_flipBit]
    ring
  · ring

private lemma spinorAlgEquiv_grading_iff (k : ℕ) (x : CliffEven k) :
    (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ↔
      spinorAlgEquiv k (volumeElem k) * spinorAlgEquiv k x =
        spinorAlgEquiv k x * spinorAlgEquiv k (volumeElem k)) ∧
    (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 1 ↔
      spinorAlgEquiv k (volumeElem k) * spinorAlgEquiv k x =
        -(spinorAlgEquiv k x * spinorAlgEquiv k (volumeElem k))) := by
  set Γ := spinorAlgEquiv k (volumeElem k)
  have hΓ : Γ = Matrix.diagonal (paritySign (k := k)) := spinorAlgEquiv_volumeElem k
  have hcomm_ι : ∀ m : Fin (2 * k) → ℂ,
      Γ * spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m) =
        -(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m) * Γ) := by
    intro m
    have hm : m = ∑ r : Fin (2 * k), m r • Pi.single r (1 : ℂ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hm, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
    congr 1
    change Γ * spinorAlgHom k (cliffordGen k r) = -(spinorAlgHom k (cliffordGen k r) * Γ)
    rw [spinorAlgHom_gen, hΓ]
    exact volumeElem_mat_anticomm_jwMat k r
  have heven : ∀ y ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0,
      Γ * spinorAlgEquiv k y = spinorAlgEquiv k y * Γ := by
    intro y hy
    refine CliffordAlgebra.even_induction (Q := cliffordQuad k)
      (motive := fun z _ => Γ * spinorAlgEquiv k z = spinorAlgEquiv k z * Γ)
      ?_ ?_ ?_ y hy
    · intro c
      rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    · intro y₁ y₂ _ _ ih₁ ih₂
      rw [map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
    · intro m₁ m₂ z _ ih
      simp only [map_mul]
      calc
        Γ * (spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
             spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * spinorAlgEquiv k z)
            = (Γ * spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁)) *
              spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * spinorAlgEquiv k z := by
                simp [Matrix.mul_assoc]
        _ = (-(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) * Γ)) *
            spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * spinorAlgEquiv k z := by
              rw [hcomm_ι m₁]
        _ = -(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
              (Γ * spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂))) *
            spinorAlgEquiv k z := by simp [Matrix.mul_assoc]
        _ = -(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
              (-(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * Γ))) *
            spinorAlgEquiv k z := by rw [hcomm_ι m₂]
        _ = spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
            spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) *
            (Γ * spinorAlgEquiv k z) := by simp [Matrix.mul_assoc]
        _ = spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
            spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) *
            spinorAlgEquiv k z * Γ := by rw [ih]; simp [Matrix.mul_assoc]
  have hodd : ∀ y ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 1,
      Γ * spinorAlgEquiv k y = -(spinorAlgEquiv k y * Γ) := by
    intro y hy
    refine CliffordAlgebra.odd_induction (Q := cliffordQuad k)
      (P := fun z _ => Γ * spinorAlgEquiv k z = -(spinorAlgEquiv k z * Γ))
      ?_ ?_ ?_ y hy
    · intro m
      exact hcomm_ι m
    · intro y₁ y₂ _ _ ih₁ ih₂
      rw [map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂, neg_add]
    · intro m₁ m₂ z _ ih
      simp only [map_mul]
      calc
        Γ * (spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
             spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * spinorAlgEquiv k z)
            = (Γ * spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁)) *
              spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * spinorAlgEquiv k z := by
                simp [Matrix.mul_assoc]
        _ = (-(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) * Γ)) *
            spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * spinorAlgEquiv k z := by
              rw [hcomm_ι m₁]
        _ = -(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
              (Γ * spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂))) *
            spinorAlgEquiv k z := by simp [Matrix.mul_assoc]
        _ = -(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
              (-(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) * Γ))) *
            spinorAlgEquiv k z := by rw [hcomm_ι m₂]
        _ = spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
            spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) *
            (Γ * spinorAlgEquiv k z) := by simp [Matrix.mul_assoc]
        _ = -(spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₁) *
            spinorAlgEquiv k (CliffordAlgebra.ι (cliffordQuad k) m₂) *
            spinorAlgEquiv k z * Γ) := by rw [ih]; simp [Matrix.mul_assoc]
  have hcompl := CliffordAlgebra.evenOdd_isCompl (cliffordQuad k)
  have hdecomp : ∃ x₀ ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0,
      ∃ x₁ ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 1, x = x₀ + x₁ := by
    have hmem : x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ⊔
        CliffordAlgebra.evenOdd (cliffordQuad k) 1 := by
      rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨x₀, hx₀, x₁, hx₁, hsum⟩
    exact ⟨x₀, hx₀, x₁, hx₁, hsum.symm⟩
  have hΓ2 : Γ * Γ = 1 := by rw [hΓ]; exact volumeElem_mat_sq k
  constructor
  · constructor
    · exact heven x
    · intro hcomm
      rcases hdecomp with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
      rw [map_add, Matrix.mul_add, Matrix.add_mul, heven x₀ hx₀, hodd x₁ hx₁] at hcomm
      have h2 : (2 : ℂ) • (spinorAlgEquiv k x₁ * Γ) = 0 := by
        rw [two_smul]
        have hsub : spinorAlgEquiv k x₁ * Γ + spinorAlgEquiv k x₁ * Γ = 0 := by
          have := sub_eq_zero.mpr hcomm
          have h1 : -(spinorAlgEquiv k x₁ * Γ) - spinorAlgEquiv k x₁ * Γ = 0 := by
            simpa [add_sub_add_left_eq_sub] using this
          have h2' := congrArg Neg.neg h1
          simpa [sub_eq_add_neg] using h2'
        exact hsub
      have hmul0 : spinorAlgEquiv k x₁ * Γ = 0 := by
        have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2
        simp only [smul_smul, smul_zero] at hinv
        norm_num at hinv
        exact hinv
      have hx1_0 : spinorAlgEquiv k x₁ = 0 := by
        calc
          spinorAlgEquiv k x₁ = spinorAlgEquiv k x₁ * (Γ * Γ) := by rw [hΓ2, Matrix.mul_one]
          _ = (spinorAlgEquiv k x₁ * Γ) * Γ := by rw [Matrix.mul_assoc]
          _ = 0 * Γ := by rw [hmul0]
          _ = 0 := Matrix.zero_mul Γ
      have hx1 : x₁ = 0 := (spinorAlgEquiv k).injective (by simpa using hx1_0)
      simpa [hx1] using hx₀
  · constructor
    · exact hodd x
    · intro hanti
      rcases hdecomp with ⟨x₀, hx₀, x₁, hx₁, rfl⟩
      rw [map_add, Matrix.mul_add, Matrix.add_mul, heven x₀ hx₀, hodd x₁ hx₁, neg_add] at hanti
      have h2 : (2 : ℂ) • (spinorAlgEquiv k x₀ * Γ) = 0 := by
        rw [two_smul]
        have hsub : spinorAlgEquiv k x₀ * Γ - -(spinorAlgEquiv k x₀ * Γ) = 0 := by
          have := sub_eq_zero.mpr hanti
          simpa [add_sub_add_right_eq_sub] using this
        simpa [sub_neg_eq_add] using hsub
      have hmul0 : spinorAlgEquiv k x₀ * Γ = 0 := by
        have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2
        simp only [smul_smul, smul_zero] at hinv
        norm_num at hinv
        exact hinv
      have hx0_0 : spinorAlgEquiv k x₀ = 0 := by
        calc
          spinorAlgEquiv k x₀ = spinorAlgEquiv k x₀ * (Γ * Γ) := by rw [hΓ2, Matrix.mul_one]
          _ = (spinorAlgEquiv k x₀ * Γ) * Γ := by rw [Matrix.mul_assoc]
          _ = 0 * Γ := by rw [hmul0]
          _ = 0 := Matrix.zero_mul Γ
      have hx0 : x₀ = 0 := (spinorAlgEquiv k).injective (by simpa using hx0_0)
      simpa [hx0] using hx₁

private lemma zeroProj_sq (k : ℕ) : zeroProj k * zeroProj k = zeroProj k := by
  ext u v
  unfold zeroProj
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : u = v
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    split_ifs <;> norm_num
  · simp [h]

private lemma zeroProj_conjTranspose (k : ℕ) : (zeroProj k)ᴴ = zeroProj k := by
  ext u v
  unfold zeroProj
  by_cases h : u = v
  · subst h
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [h, Ne.symm h]

private lemma minimalProj_full_corner (k : ℕ) (x : CliffEven k) :
    ∃ n : ℕ, ∃ a b : Fin n → CliffEven k,
      x = ∑ i : Fin n, a i * minimalProj k * b i := by
  let e : (SpinorIndex k × SpinorIndex k) ≃ Fin (Fintype.card (SpinorIndex k × SpinorIndex k)) :=
    Fintype.equivFin (SpinorIndex k × SpinorIndex k)
  let z₀ : SpinorIndex k := fun _ => false
  let A : SpinorMat k := spinorAlgEquiv k x
  refine ⟨Fintype.card (SpinorIndex k × SpinorIndex k),
    fun i => (spinorAlgEquiv k).symm (A (e.symm i).1 (e.symm i).2 • Matrix.single (e.symm i).1 z₀ 1),
    fun i => (spinorAlgEquiv k).symm (Matrix.single z₀ (e.symm i).2 1), ?_⟩
  apply (spinorAlgEquiv k).injective
  rw [map_sum]
  have hterm : ∀ i : Fin (Fintype.card (SpinorIndex k × SpinorIndex k)),
      spinorAlgEquiv k
        ((spinorAlgEquiv k).symm (A (e.symm i).1 (e.symm i).2 • Matrix.single (e.symm i).1 z₀ 1) *
         minimalProj k *
         (spinorAlgEquiv k).symm (Matrix.single z₀ (e.symm i).2 1)) =
      A (e.symm i).1 (e.symm i).2 • Matrix.single (e.symm i).1 (e.symm i).2 (1 : ℂ) := by
    intro i
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    change (A (e.symm i).1 (e.symm i).2 • Matrix.single (e.symm i).1 z₀ 1) *
      spinorAlgHom k (minimalProj k) * Matrix.single z₀ (e.symm i).2 1 = _
    rw [spinorAlgHom_minimalProj]
    have hzp : zeroProj k = Matrix.single z₀ z₀ (1 : ℂ) := by
      ext u v
      by_cases h : u = v
      · subst h; simp [zeroProj, z₀, Matrix.single_apply, eq_comm]
      · simp only [zeroProj, Matrix.diagonal_apply_ne _ h, Matrix.single_apply]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (h1.symm.trans h2) h
    rw [hzp, Matrix.smul_mul, Matrix.smul_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, one_mul, one_mul]
  simp only [hterm]
  rw [Equiv.sum_comp e.symm (fun p : SpinorIndex k × SpinorIndex k =>
    A p.1 p.2 • Matrix.single p.1 p.2 (1 : ℂ))]
  rw [Fintype.sum_prod_type]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [A]
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    simp [hu]
  · intro h; exact absurd (Finset.mem_univ a) h

/-! ## 5. Exact Classification of Compatible `ℤ/2`-Gradings on `W_k` -/

private lemma gradings_classification (k : ℕ) (γ : SpinorMat k) :
    (γ * γ = 1 ∧ ∀ r : Fin (2 * k), γ * jwMat k r = -(jwMat k r * γ)) ↔
      (γ = spinorAlgEquiv k (volumeElem k) ∨ γ = -(spinorAlgEquiv k (volumeElem k))) := by
  rw [spinorAlgEquiv_volumeElem]
  set Γ := Matrix.diagonal (paritySign (k := k))
  constructor
  · rintro ⟨hγ2, hanti⟩
    set C : SpinorMat k := γ * Γ
    have hC_comm_jw : ∀ r : Fin (2 * k), C * jwMat k r = jwMat k r * C := by
      intro r
      calc
        C * jwMat k r = γ * (Γ * jwMat k r) := Matrix.mul_assoc γ Γ _
        _ = γ * (-(jwMat k r * Γ)) := by rw [volumeElem_mat_anticomm_jwMat]
        _ = -(γ * jwMat k r * Γ) := by simp [Matrix.mul_assoc]
        _ = -(-(jwMat k r * γ) * Γ) := by rw [hanti r]
        _ = jwMat k r * C := by simp [C, Matrix.mul_assoc]
    have hC_comm_diag : ∀ j : Fin k,
        C * Matrix.diagonal (fun v : SpinorIndex k => if v j then (-1 : ℂ) else 1) =
          Matrix.diagonal (fun v : SpinorIndex k => if v j then (-1 : ℂ) else 1) * C := by
      intro j
      rw [← jwMat_pair_chirality k j]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc
        C * (jwMat k ⟨2 * j.1, by omega⟩ * jwMat k ⟨2 * j.1 + 1, by omega⟩)
            = (C * jwMat k ⟨2 * j.1, by omega⟩) * jwMat k ⟨2 * j.1 + 1, by omega⟩ := by
                rw [← Matrix.mul_assoc]
        _ = jwMat k ⟨2 * j.1, by omega⟩ * (C * jwMat k ⟨2 * j.1 + 1, by omega⟩) := by
              rw [hC_comm_jw, Matrix.mul_assoc]
        _ = jwMat k ⟨2 * j.1, by omega⟩ * jwMat k ⟨2 * j.1 + 1, by omega⟩ * C := by
              rw [hC_comm_jw, ← Matrix.mul_assoc]
    have hC_diag : ∀ u v : SpinorIndex k, u ≠ v → C u v = 0 := by
      intro u v huv
      have hex : ∃ j : Fin k, u j ≠ v j := by
        by_contra hall
        push Not at hall
        exact huv (funext hall)
      rcases hex with ⟨j, hj⟩
      have hent := congrFun (congrFun (hC_comm_diag j) u) v
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
      cases hu : u j <;> cases hv : v j
      · exact absurd (hu.trans hv.symm) hj
      · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, one_mul, mul_neg, mul_one] at hent
        have h2 : (2 : ℂ) * C u v = 0 := by linear_combination -hent
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul] at hent
        have h2 : (2 : ℂ) * C u v = 0 := by linear_combination hent
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · exact absurd (hu.trans hv.symm) hj
    have hC_flip : ∀ (j : Fin k) (u : SpinorIndex k), C (flipBit j u) (flipBit j u) = C u u := by
      intro j u
      have hent := congrFun (congrFun (hC_comm_jw ⟨2 * j.1, by omega⟩) (flipBit j u)) u
      have hL : (C * jwMat k ⟨2 * j.1, by omega⟩) (flipBit j u) u =
          C (flipBit j u) (flipBit j u) * prefixSign j u := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (flipBit j u)]
        · rw [jwMat_apply]
          have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
          have hmod : (2 * j.1) % 2 = 0 := by omega
          rw [hj]
          simp [jwCoeff, hmod]
        · intro w _ hw
          rw [hC_diag (flipBit j u) w (Ne.symm hw), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (jwMat k ⟨2 * j.1, by omega⟩ * C) (flipBit j u) u =
          prefixSign j u * C u u := by
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · rw [jwMat_apply]
          have hj : (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
          have hmod : (2 * j.1) % 2 = 0 := by omega
          rw [hj]
          simp [jwCoeff, hmod]
        · intro w _ hw
          rw [hC_diag w u hw, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at hent
      have hps_ne : prefixSign j u ≠ 0 := by
        intro hz
        have hsq := prefixSign_sq j u
        rw [hz, zero_mul] at hsq
        exact zero_ne_one hsq
      exact mul_right_cancel₀ hps_ne (by linear_combination hent)
    let z₀ : SpinorIndex k := fun _ => false
    have hC_const : ∀ u : SpinorIndex k, C u u = C z₀ z₀ := by
      intro u
      have hfold := foldr_flipBit_filter_ne u z₀
      rw [← hfold]
      generalize ((List.finRange k).filter (fun j => decide (u j ≠ z₀ j))) = L
      induction L with
      | nil => rfl
      | cons j L ih =>
        rw [List.foldr_cons, hC_flip, ih]
    have hC_scalar : C = C z₀ z₀ • (1 : SpinorMat k) := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp [hC_const u]
      · simp [huv, hC_diag u v huv]
    have hγ_eq : γ = C z₀ z₀ • Γ := by
      set c₀ : ℂ := C z₀ z₀
      calc
        γ = γ * (Γ * Γ) := by rw [volumeElem_mat_sq, Matrix.mul_one]
        _ = C * Γ := by rw [← Matrix.mul_assoc]
        _ = (c₀ • 1) * Γ := by rw [hC_scalar]
        _ = c₀ • Γ := by simp
    have hsq : C z₀ z₀ * C z₀ z₀ = 1 := by
      have h1 : (C z₀ z₀ • Γ) * (C z₀ z₀ • Γ) = (C z₀ z₀ * C z₀ z₀) • (1 : SpinorMat k) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, volumeElem_mat_sq]
      rw [← hγ_eq, hγ2] at h1
      have h00 := congrFun (congrFun h1 z₀) z₀
      simpa using h00.symm
    have hpm : C z₀ z₀ = 1 ∨ C z₀ z₀ = -1 := by
      have hfac : (C z₀ z₀ - 1) * (C z₀ z₀ + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
    rcases hpm with h1 | hm1
    · left; rw [hγ_eq, h1, one_smul]
    · right; rw [hγ_eq, hm1, neg_one_smul]
  · rintro (rfl | rfl)
    · exact ⟨volumeElem_mat_sq k, volumeElem_mat_anticomm_jwMat k⟩
    · refine ⟨?_, fun r => ?_⟩
      · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        exact volumeElem_mat_sq k
      · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, volumeElem_mat_anticomm_jwMat k r, neg_neg]

/-! ## 6. Right Kasparov Product Traces and Left Morita Bimodule Equivalence `Ψ` -/

private lemma trace_zeroProj_mul_gamma (k : ℕ) :
    Matrix.trace (zeroProj k * Matrix.diagonal (paritySign (k := k))) = 1 := by
  unfold Matrix.trace Matrix.diag zeroProj
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply_eq]
  rw [Finset.sum_eq_single (fun _ : Fin k => false)]
  · simp [paritySign_zero]
  · intro v _ hv
    simp [hv]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma zeroProj_mulVec_even (k : ℕ) (v : SpinorSpace k) :
    Matrix.diagonal (paritySign (k := k)) *ᵥ (zeroProj k *ᵥ v) = zeroProj k *ᵥ v := by
  ext u
  simp only [zeroProj, Matrix.mulVec_diagonal]
  by_cases hu : u = fun _ => false
  · subst hu
    simp [paritySign_zero]
  · simp [hu]

private lemma corner_entry_eq {k : ℕ} (b : cornerSubmodule k (zeroProj k))
    (u v : SpinorIndex k) :
    b.1 u v = if u = (fun _ => false) then b.1 (fun _ => false) v else 0 := by
  have h := congrFun (congrFun b.2 u) v
  simp only [zeroProj, Matrix.diagonal_mul] at h
  rw [← h]
  split_ifs with h'
  · subst h'; simp
  · simp

private noncomputable def moritaBilin (k : ℕ) :
    SpinorSpace k →ₗ[ℂ] cornerSubmodule k (zeroProj k) →ₗ[ℂ] SpinorMat k where
  toFun w :=
    { toFun := fun b => Matrix.of fun u v => w u * b.1 (fun _ => false) v
      map_add' := fun b₁ b₂ => by
        ext u v
        simp [mul_add]
      map_smul' := fun c b => by
        ext u v
        simp [mul_left_comm] }
  map_add' w₁ w₂ := by
    ext b u v
    simp [add_mul]
  map_smul' c w := by
    ext b u v
    simp [mul_assoc]

private noncomputable def moritaFwd (k : ℕ) :
    (SpinorSpace k ⊗[ℂ] cornerSubmodule k (zeroProj k)) →ₗ[ℂ] SpinorMat k :=
  TensorProduct.lift (moritaBilin k)

private def rowToCorner (k : ℕ) (A : SpinorMat k) (u : SpinorIndex k) :
    cornerSubmodule k (zeroProj k) :=
  ⟨Matrix.of fun r v => if r = (fun _ => false) then A u v else 0, by
    change zeroProj k * Matrix.of (fun r v => if r = (fun _ => false) then A u v else 0) = _
    ext r v
    simp only [zeroProj, Matrix.diagonal_mul, Matrix.of_apply]
    split_ifs <;> simp⟩

private noncomputable def moritaInv (k : ℕ) :
    SpinorMat k →ₗ[ℂ] (SpinorSpace k ⊗[ℂ] cornerSubmodule k (zeroProj k)) where
  toFun A := ∑ u : SpinorIndex k, (Pi.single u (1 : ℂ) : SpinorSpace k) ⊗ₜ[ℂ] rowToCorner k A u
  map_add' A B := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [← TensorProduct.tmul_add]
    congr 1
    apply Subtype.ext
    ext r v
    simp only [rowToCorner, Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> simp
  map_smul' c A := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← TensorProduct.tmul_smul]
    congr 1
    apply Subtype.ext
    ext r v
    simp only [rowToCorner, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    split_ifs <;> simp

private noncomputable def moritaEquiv (k : ℕ) :
    (SpinorSpace k ⊗[ℂ] cornerSubmodule k (zeroProj k)) ≃ₗ[ℂ] SpinorMat k :=
  LinearEquiv.ofLinearMap (moritaFwd k) (moritaInv k)
    (by
      ext A u v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, moritaInv, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, moritaFwd, TensorProduct.lift.tmul, moritaBilin, rowToCorner,
        Matrix.sum_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single u]
      · simp
      · intro x _ hx
        simp [Pi.single_eq_of_ne (Ne.symm hx)]
      · intro h
        exact absurd (Finset.mem_univ u) h)
    (by
      apply TensorProduct.ext'
      intro w b
      simp only [LinearMap.comp_apply, LinearMap.id_apply, moritaFwd, TensorProduct.lift.tmul,
        moritaBilin, LinearMap.coe_mk, AddHom.coe_mk, moritaInv]
      have hterm : ∀ u : SpinorIndex k,
          (Pi.single u (1 : ℂ) : SpinorSpace k) ⊗ₜ[ℂ]
            rowToCorner k (Matrix.of fun r v => w r * b.1 (fun _ => false) v) u =
          (w u • (Pi.single u (1 : ℂ) : SpinorSpace k)) ⊗ₜ[ℂ] b := by
        intro u
        rw [TensorProduct.smul_tmul]
        congr 1
        apply Subtype.ext
        ext r v
        simp only [rowToCorner, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
        rw [corner_entry_eq b r v]
        split_ifs <;> simp
      simp only [hterm, ← TensorProduct.sum_tmul]
      congr 1
      ext u
      simp [Finset.sum_apply, Pi.single_apply])

/-! ## 7. `ℂ_2` Normalization and Multiplicativity under `kroneckerSpinor` -/

private lemma c2_unnormalized_not_idempotent :
    let u : CliffEven 1 := 1 + pairChirality 1 ⟨0, by omega⟩
    u * u = (2 : ℂ) • u ∧ u * u ≠ u := by
  dsimp only
  set ω : CliffEven 1 := pairChirality 1 ⟨0, by omega⟩
  have hω2 : ω * ω = 1 := by
    apply (spinorAlgEquiv 1).injective
    change spinorAlgHom 1 (ω * ω) = spinorAlgHom 1 1
    rw [map_mul, map_one, spinorAlgHom_pairChirality]
    ext a b
    rw [Matrix.diagonal_mul_diagonal]
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      cases a ⟨0, by omega⟩ <;> norm_num
    · simp [h]
  have hsq : (1 + ω) * (1 + ω) = (2 : ℂ) • (1 + ω) := by
    calc
      (1 + ω) * (1 + ω) = 1 + ω + ω + ω * ω := by noncomm_ring
      _ = 1 + ω + ω + 1 := by rw [hω2]
      _ = (1 + ω) + (1 + ω) := by abel
      _ = (2 : ℂ) • (1 + ω) := (two_smul ℂ (1 + ω)).symm
  refine ⟨hsq, ?_⟩
  intro heq
  rw [hsq] at heq
  have h00 := congrFun (congrFun (congrArg (spinorAlgEquiv 1) heq) (fun _ => false)) (fun _ => false)
  have hω00 : (spinorAlgEquiv 1 ω) (fun _ => false) (fun _ => false) = 1 := by
    change (spinorAlgHom 1 ω) (fun _ => false) (fun _ => false) = 1
    rw [spinorAlgHom_pairChirality]
    simp
  simp only [map_smul, map_add, map_one, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
    smul_eq_mul, hω00] at h00
  norm_num at h00

private lemma c2_proj_eq_even_eigenspace (v : SpinorSpace 1) :
    zeroProj 1 *ᵥ v = v ↔ Matrix.diagonal (paritySign (k := 1)) *ᵥ v = v := by
  have hpar0 : paritySign (fun _ : Fin 1 => false) = 1 := paritySign_zero 1
  have hpar1 : paritySign (fun _ : Fin 1 => true) = -1 := by
    simp [paritySign]
  have hcase : ∀ u : SpinorIndex 1, u = (fun _ => false) ∨ u = (fun _ => true) := by
    intro u
    cases h0 : u ⟨0, by omega⟩
    · left; funext i; fin_cases i; exact h0
    · right; funext i; fin_cases i; exact h0
  constructor
  · intro h
    ext u
    have hu := congrFun h u
    simp only [zeroProj, Matrix.mulVec_diagonal] at hu ⊢
    rcases hcase u with rfl | rfl
    · simp [hpar0]
    · simp only [show (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) by
        intro heq; have := congrFun heq ⟨0, by omega⟩; simp at this, ↓reduceIte, zero_mul] at hu
      rw [← hu, hpar1, mul_zero]
  · intro h
    ext u
    have hu := congrFun h u
    simp only [zeroProj, Matrix.mulVec_diagonal] at hu ⊢
    rcases hcase u with rfl | rfl
    · simp
    · rw [hpar1] at hu
      have hv0 : v (fun _ : Fin 1 => true) = 0 := by
        have h2 : (2 : ℂ) * v (fun _ : Fin 1 => true) = 0 := by linear_combination -hu
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      simp [hv0]

private lemma paritySign_add (k l : ℕ) (u : SpinorIndex (k + l)) :
    paritySign u =
      paritySign (fun i : Fin k => u ⟨i.1, by omega⟩) *
      paritySign (fun j : Fin l => u ⟨k + j.1, by omega⟩) := by
  unfold paritySign
  rw [Fin.prod_univ_add]
  rfl

private lemma kronecker_volume_and_proj (k l : ℕ) :
    kroneckerSpinor k l (Matrix.diagonal (paritySign (k := k)))
      (Matrix.diagonal (paritySign (k := l))) =
      Matrix.diagonal (paritySign (k := k + l)) ∧
    kroneckerSpinor k l (zeroProj k) (zeroProj l) = zeroProj (k + l) := by
  have heq_iff : ∀ u v : SpinorIndex (k + l),
      u = v ↔
        ((fun i : Fin k => u ⟨i.1, by omega⟩) = (fun i : Fin k => v ⟨i.1, by omega⟩) ∧
         (fun j : Fin l => u ⟨k + j.1, by omega⟩) = (fun j : Fin l => v ⟨k + j.1, by omega⟩)) := by
    intro u v
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext m
      by_cases hm : m.1 < k
      · exact congrFun h1 ⟨m.1, hm⟩
      · have hge : k ≤ m.1 := Nat.le_of_not_lt hm
        have h := congrFun h2 ⟨m.1 - k, by omega⟩
        have hidx : (⟨k + (m.1 - k), by omega⟩ : Fin (k + l)) = m := Fin.ext (by dsimp; omega)
        simpa [hidx] using h
  constructor
  · ext u v
    simp only [kroneckerSpinor, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv
      simp [paritySign_add k l u]
    · simp only [huv, ↓reduceIte]
      rcases not_and_or.mp (mt (heq_iff u v).mpr huv) with h1 | h2
      · simp [h1]
      · simp [h2]
  · ext u v
    simp only [kroneckerSpinor, Matrix.of_apply, zeroProj, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hz := heq_iff u (fun _ => false)
      by_cases hu : u = fun _ => false
      · subst hu; simp
      · simp only [hu, ↓reduceIte]
        rcases not_and_or.mp (mt hz.mpr hu) with h1 | h2
        · simp [h1]
        · simp [h2]
    · simp only [huv, ↓reduceIte]
      rcases not_and_or.mp (mt (heq_iff u v).mpr huv) with h1 | h2
      · simp [h1]
      · simp [h2]

/-! ## 8. Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_5945.main := by
  refine ⟨fun k => ?_, ⟨c2_unnormalized_not_idempotent, c2_proj_eq_even_eigenspace⟩,
    kronecker_volume_and_proj⟩
  refine ⟨spinorAlgEquiv k, ?_, jwMat_anticomm k, ?_, ?_,
    gradings_classification k, ?_, ?_⟩
  · intro r
    exact ⟨spinorAlgHom_gen k r, jwMat_conjTranspose k r⟩
  · refine ⟨volumeElem_mem_even k, spinorAlgEquiv_volumeElem k, ?_, ?_,
      spinorAlgEquiv_grading_iff k⟩
    · rw [spinorAlgEquiv_volumeElem]; exact volumeElem_mat_sq k
    · rw [spinorAlgEquiv_volumeElem]; exact volumeElem_mat_conjTranspose k
  · have hρp : spinorAlgEquiv k (minimalProj k) = zeroProj k := spinorAlgHom_minimalProj k
    have hp2 : minimalProj k * minimalProj k = minimalProj k := by
      apply (spinorAlgEquiv k).injective
      rw [map_mul, hρp, zeroProj_sq]
    refine ⟨minimalProj_mem_even k, hρp, hp2, ?_, ?_, minimalProj_full_corner k⟩
    · rw [hρp]; exact zeroProj_conjTranspose k
    · intro z w
      refine ⟨?_, ?_, ?_⟩
      · unfold periodicityMorph
        rw [smul_mul_smul_comm, hp2]
      · unfold periodicityMorph
        rw [add_smul]
      · unfold periodicityMorph
        rw [map_smul, map_smul, hρp, Matrix.conjTranspose_smul, zeroProj_conjTranspose]
  · have hρp : spinorAlgEquiv k (minimalProj k) = zeroProj k := spinorAlgHom_minimalProj k
    rw [hρp, spinorAlgEquiv_volumeElem]
    refine ⟨trace_zeroProj_mul_gamma k, ?_, zeroProj_mulVec_even k⟩
    rw [Matrix.mul_neg, Matrix.trace_neg, trace_zeroProj_mul_gamma]
  · have hρp : spinorAlgEquiv k (minimalProj k) = zeroProj k := spinorAlgHom_minimalProj k
    have hρω : spinorAlgEquiv k (volumeElem k) = Matrix.diagonal (paritySign (k := k)) :=
      spinorAlgEquiv_volumeElem k
    have hPΓ : spinorAlgEquiv k (minimalProj k) * spinorAlgEquiv k (volumeElem k) =
        spinorAlgEquiv k (volumeElem k) * spinorAlgEquiv k (minimalProj k) := by
      rw [hρp, hρω]
      ext u v
      simp only [zeroProj, Matrix.diagonal_mul_diagonal]
      by_cases h : u = v <;> simp [h, mul_comm]
    -- Transport `moritaEquiv k` across `hρp : spinorAlgEquiv k (minimalProj k) = zeroProj k`
    let castSub : cornerSubmodule k (spinorAlgEquiv k (minimalProj k)) ≃ₗ[ℂ]
        cornerSubmodule k (zeroProj k) :=
      { toFun := fun b => ⟨b.1, by rw [← hρp]; exact b.2⟩
        invFun := fun b => ⟨b.1, by rw [hρp]; exact b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Ψ : (SpinorSpace k ⊗[ℂ] cornerSubmodule k (spinorAlgEquiv k (minimalProj k))) ≃ₗ[ℂ]
        SpinorMat k :=
      (TensorProduct.congr (LinearEquiv.refl ℂ (SpinorSpace k)) castSub).trans (moritaEquiv k)
    refine ⟨hPΓ, Ψ, ?_, ?_, ?_, ?_⟩
    · intro a w b
      ext u v
      change (spinorAlgEquiv k a *ᵥ w) u * b.1 (fun _ => false) v =
        (spinorAlgEquiv k a * Matrix.of (fun r c => w r * b.1 (fun _ => false) c)) u v
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul,
        mul_assoc]
    · intro w b c
      ext u v
      change w u * (b.1 * spinorAlgEquiv k c) (fun _ => false) v =
        (Matrix.of (fun r t => w r * b.1 (fun _ => false) t) * spinorAlgEquiv k c) u v
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    · intro w b
      ext u v
      change (spinorAlgEquiv k (volumeElem k) *ᵥ w) u *
          (spinorAlgEquiv k (volumeElem k) * b.1 * spinorAlgEquiv k (volumeElem k))
            (fun _ => false) v =
        (spinorAlgEquiv k (volumeElem k) *
          Matrix.of (fun r t => w r * b.1 (fun _ => false) t) *
          spinorAlgEquiv k (volumeElem k)) u v
      rw [hρω]
      simp only [Matrix.mulVec_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
        paritySign_zero, one_mul]
      ring
    · intro w₁ w₂ b₁ b₂
      ext u v
      change ((Matrix.of fun r c => w₁ r * b₁.1 (fun _ => false) c)ᴴ *
          Matrix.of (fun r c => w₂ r * b₂.1 (fun _ => false) c)) u v =
        (∑ r : SpinorIndex k, star (w₁ r) * w₂ r) * (b₁.1ᴴ * b₂.1) u v
      have hb1 : ∀ r : SpinorIndex k,
          b₁.1 r u = if r = (fun _ => false) then b₁.1 (fun _ => false) u else 0 :=
        fun r => corner_entry_eq ⟨b₁.1, by rw [← hρp]; exact b₁.2⟩ r u
      have hb2 : ∀ r : SpinorIndex k,
          b₂.1 r v = if r = (fun _ => false) then b₂.1 (fun _ => false) v else 0 :=
        fun r => corner_entry_eq ⟨b₂.1, by rw [← hρp]; exact b₂.2⟩ r v
      have hbb : (b₁.1ᴴ * b₂.1) u v =
          star (b₁.1 (fun _ => false) u) * b₂.1 (fun _ => false) v := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (fun _ : Fin k => false)]
        · simp [Matrix.conjTranspose_apply]
        · intro r _ hr
          simp [Matrix.conjTranspose_apply, hb1 r, hr]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hbb, Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul]
      ring
