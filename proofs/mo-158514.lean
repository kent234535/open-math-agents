import OMAStatements.S_mo_158514
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Algebra.Polynomial.Roots

open OMA.S_mo_158514

namespace OMA.P_mo_158514

/-! ### Section 1: Basic Ordered-Ring, `MvPolynomial`, and `Fin.append` Helpers -/

private theorem sq_add_sq_eq_zero_iff {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} : a ^ 2 + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a ^ 2 = 0 := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h |>.1
    have hb : b ^ 2 = 0 := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h |>.2
    exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem sum_sq_eq_zero_iff {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {ι : Type} [Fintype ι] {f : ι → R} :
    (∑ i : ι, (f i) ^ 2) = 0 ↔ ∀ i : ι, f i = 0 := by
  constructor
  · intro h i
    have hsq : (f i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    rw [h i, zero_pow (by decide : 2 ≠ 0)]

private theorem int_cast_aeval {σ : Type} (z : σ → Int) (P : MvPolynomial σ Int) :
    ((MvPolynomial.aeval z P : Int) : Rat) = MvPolynomial.aeval (fun i => (z i : Rat)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Int.cast_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Int.cast_mul, hp, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private def embLeft (k m₁ m₂ : Nat) : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
  fun i => ⟨i.1, by omega⟩

private def embRight (k m₁ m₂ : Nat) : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
  fun i => if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + m₁, by omega⟩

private theorem fin_append_comp_embLeft {R : Type} {k m₁ m₂ : Nat}
    (x : Fin k → R) (y₁ : Fin m₁ → R) (y₂ : Fin m₂ → R) :
    Fin.append x (Fin.append y₁ y₂) ∘ embLeft k m₁ m₂ = Fin.append x y₁ := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have h1 : embLeft k m₁ m₂ (Fin.castAdd m₁ a) = Fin.castAdd (m₁ + m₂) a := Fin.ext rfl
    simp only [Function.comp_apply, h1, Fin.append_left]
  · have h1 : embLeft k m₁ m₂ (Fin.natAdd k b) = Fin.natAdd k (Fin.castAdd m₂ b) := Fin.ext rfl
    simp only [Function.comp_apply, h1, Fin.append_right, Fin.append_left]

private theorem fin_append_comp_embRight {R : Type} {k m₁ m₂ : Nat}
    (x : Fin k → R) (y₁ : Fin m₁ → R) (y₂ : Fin m₂ → R) :
    Fin.append x (Fin.append y₁ y₂) ∘ embRight k m₁ m₂ = Fin.append x y₂ := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · have h1 : embRight k m₁ m₂ (Fin.castAdd m₂ a) = Fin.castAdd (m₁ + m₂) a := by
      ext; simp [embRight, a.2]
    simp only [Function.comp_apply, h1, Fin.append_left]
  · have h1 : embRight k m₁ m₂ (Fin.natAdd k b) = Fin.natAdd k (Fin.natAdd m₁ b) := by
      ext
      have hnot : ¬ (k + b.1 < k) := by omega
      simp [embRight, hnot]
      omega
    simp only [Function.comp_apply, h1, Fin.append_right]

/-! ### Section 2: Part 1 (Closure Under ∩, ∪ and Order Definability over ℚ) -/

private theorem diophantine_inter_union {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (k : Nat) (S₁ S₂ : Set (Fin k → R))
    (h₁ : IsDiophantine S₁) (h₂ : IsDiophantine S₂) :
    IsDiophantine (S₁ ∩ S₂) ∧ IsDiophantine (S₁ ∪ S₂) := by
  rcases h₁ with ⟨m₁, P₁, hP₁⟩
  rcases h₂ with ⟨m₂, P₂, hP₂⟩
  let Q₁ : MvPolynomial (Fin (k + (m₁ + m₂))) Int := MvPolynomial.rename (embLeft k m₁ m₂) P₁
  let Q₂ : MvPolynomial (Fin (k + (m₁ + m₂))) Int := MvPolynomial.rename (embRight k m₁ m₂) P₂
  constructor
  · refine ⟨m₁ + m₂, Q₁ ^ 2 + Q₂ ^ 2, fun x => ?_⟩
    constructor
    · rintro ⟨hx₁, hx₂⟩
      rcases (hP₁ x).mp hx₁ with ⟨y₁, hy₁⟩
      rcases (hP₂ x).mp hx₂ with ⟨y₂, hy₂⟩
      refine ⟨Fin.append y₁ y₂, ?_⟩
      simp only [Q₁, Q₂, map_add, map_pow, MvPolynomial.aeval_rename,
        fin_append_comp_embLeft, fin_append_comp_embRight, hy₁, hy₂]
      simp
    · rintro ⟨y, hy⟩
      let y₁ : Fin m₁ → R := fun j => y ⟨j.1, by omega⟩
      let y₂ : Fin m₂ → R := fun j => y ⟨m₁ + j.1, by omega⟩
      have hy_eq : y = Fin.append y₁ y₂ := by
        funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · rw [Fin.append_left]; rfl
        · rw [Fin.append_right]; rfl
      rw [hy_eq] at hy
      simp only [Q₁, Q₂, map_add, map_pow, MvPolynomial.aeval_rename,
        fin_append_comp_embLeft, fin_append_comp_embRight] at hy
      rcases sq_add_sq_eq_zero_iff.mp hy with ⟨hy₁, hy₂⟩
      exact ⟨(hP₁ x).mpr ⟨y₁, hy₁⟩, (hP₂ x).mpr ⟨y₂, hy₂⟩⟩
  · refine ⟨m₁ + m₂, Q₁ * Q₂, fun x => ?_⟩
    constructor
    · rintro (hx₁ | hx₂)
      · rcases (hP₁ x).mp hx₁ with ⟨y₁, hy₁⟩
        refine ⟨Fin.append y₁ (fun _ => 0), ?_⟩
        simp only [Q₁, Q₂, map_mul, MvPolynomial.aeval_rename,
          fin_append_comp_embLeft, fin_append_comp_embRight, hy₁, zero_mul]
      · rcases (hP₂ x).mp hx₂ with ⟨y₂, hy₂⟩
        refine ⟨Fin.append (fun _ => 0) y₂, ?_⟩
        simp only [Q₁, Q₂, map_mul, MvPolynomial.aeval_rename,
          fin_append_comp_embLeft, fin_append_comp_embRight, hy₂, mul_zero]
    · rintro ⟨y, hy⟩
      let y₁ : Fin m₁ → R := fun j => y ⟨j.1, by omega⟩
      let y₂ : Fin m₂ → R := fun j => y ⟨m₁ + j.1, by omega⟩
      have hy_eq : y = Fin.append y₁ y₂ := by
        funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · rw [Fin.append_left]; rfl
        · rw [Fin.append_right]; rfl
      rw [hy_eq] at hy
      simp only [Q₁, Q₂, map_mul, MvPolynomial.aeval_rename,
        fin_append_comp_embLeft, fin_append_comp_embRight] at hy
      rcases mul_eq_zero.mp hy with hy₁ | hy₂
      · exact Or.inl ((hP₁ x).mpr ⟨y₁, hy₁⟩)
      · exact Or.inr ((hP₂ x).mpr ⟨y₂, hy₂⟩)

private theorem part1_ne_zero_rat : IsDiophantine ({x : Fin 1 → Rat | x 0 ≠ 0}) := by
  refine ⟨1, MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) - 1, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨fun _ => (x 0)⁻¹, ?_⟩
    simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X]
    have h0 : Fin.append x (fun _ : Fin 1 => (x 0)⁻¹) (0 : Fin 2) = x 0 := rfl
    have h1 : Fin.append x (fun _ : Fin 1 => (x 0)⁻¹) (1 : Fin 2) = (x 0)⁻¹ := rfl
    rw [h0, h1, mul_inv_cancel₀ hx, sub_self]
  · rintro ⟨y, hy⟩ hx0
    simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X] at hy
    have h0 : Fin.append x y (0 : Fin 2) = x 0 := rfl
    rw [h0, hx0, zero_mul, zero_sub] at hy
    exact absurd hy (by decide)

private theorem rat_nonneg_iff_sum_four_squares (q : Rat) :
    0 ≤ q ↔ ∃ a b c d : Rat, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = q := by
  constructor
  · intro hq
    have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have hden_ne : (q.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rcases Nat.sum_four_squares (q.num.toNat * q.den) with ⟨a, b, c, d, habcd⟩
    refine ⟨(a : Rat) / q.den, (b : Rat) / q.den, (c : Rat) / q.den, (d : Rat) / q.den, ?_⟩
    have hcast : ((a : Rat) ^ 2 + (b : Rat) ^ 2 + (c : Rat) ^ 2 + (d : Rat) ^ 2) =
        (q.num.toNat : Rat) * (q.den : Rat) := by
      exact_mod_cast habcd
    have hnum_eq : (q.num.toNat : Rat) = (q.num : Rat) := by
      have : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg hnum
      exact_mod_cast this
    calc ((a : Rat) / q.den) ^ 2 + ((b : Rat) / q.den) ^ 2 + ((c : Rat) / q.den) ^ 2 +
            ((d : Rat) / q.den) ^ 2
      _ = ((a : Rat) ^ 2 + (b : Rat) ^ 2 + (c : Rat) ^ 2 + (d : Rat) ^ 2) / (q.den : Rat) ^ 2 := by
          simp only [div_pow, ← add_div]
      _ = ((q.num : Rat) * (q.den : Rat)) / ((q.den : Rat) * (q.den : Rat)) := by
          rw [hcast, hnum_eq, sq]
      _ = (q.num : Rat) / (q.den : Rat) := mul_div_mul_right _ _ hden_ne
      _ = q := Rat.num_div_den q
  · rintro ⟨a, b, c, d, rfl⟩
    exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg c)) (sq_nonneg d)

private theorem part1_nonneg_rat : IsDiophantine ({x : Fin 1 → Rat | (0 : Rat) ≤ x 0}) := by
  let P : MvPolynomial (Fin (1 + 4)) Int :=
    MvPolynomial.X 0 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 3 ^ 2 + MvPolynomial.X 4 ^ 2)
  refine ⟨4, P, fun x => ?_⟩
  constructor
  · intro hx
    rcases (rat_nonneg_iff_sum_four_squares (x 0)).mp hx with ⟨a, b, c, d, habcd⟩
    let y : Fin 4 → Rat := ![a, b, c, d]
    refine ⟨y, ?_⟩
    simp only [P, map_sub, map_add, map_pow, MvPolynomial.aeval_X]
    have h0 : Fin.append x y (0 : Fin 5) = x 0 := rfl
    have h1 : Fin.append x y (1 : Fin 5) = a := rfl
    have h2 : Fin.append x y (2 : Fin 5) = b := rfl
    have h3 : Fin.append x y (3 : Fin 5) = c := rfl
    have h4 : Fin.append x y (4 : Fin 5) = d := rfl
    rw [h0, h1, h2, h3, h4, habcd, sub_self]
  · rintro ⟨y, hy⟩
    simp only [P, map_sub, map_add, map_pow, MvPolynomial.aeval_X] at hy
    have h0 : Fin.append x y (0 : Fin 5) = x 0 := rfl
    rw [h0, sub_eq_zero] at hy
    exact (rat_nonneg_iff_sum_four_squares (x 0)).mpr
      ⟨Fin.append x y 1, Fin.append x y 2, Fin.append x y 3, Fin.append x y 4, hy.symm⟩

private theorem part1_pos_rat : IsDiophantine ({x : Fin 1 → Rat | (0 : Rat) < x 0}) := by
  have heq : {x : Fin 1 → Rat | (0 : Rat) < x 0} =
      {x : Fin 1 → Rat | (0 : Rat) ≤ x 0} ∩ {x : Fin 1 → Rat | x 0 ≠ 0} := by
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [heq]
  exact (diophantine_inter_union 1 _ _ part1_nonneg_rat part1_ne_zero_rat).1

/-! ### Section 3: Part 2 (Unconditional Reduction `H10(ℚ) → H10(ℤ)` via Homogenization) -/

private noncomputable def homog {n : Nat} (P : MvPolynomial (Fin n) Int) :
    MvPolynomial (Fin (n + 1)) Int :=
  P.support.sum fun s =>
    MvPolynomial.C (MvPolynomial.coeff s P) *
      (MvPolynomial.X (Fin.last n) ^ (P.totalDegree - s.sum fun _ e => e)) *
      (∏ i : Fin n, MvPolynomial.X i.castSucc ^ s i)

private theorem aeval_homog {n : Nat} (P : MvPolynomial (Fin n) Int)
    (u : Fin n → Rat) (v : Rat) (hv : v ≠ 0) :
    MvPolynomial.aeval (Fin.snoc u v) (homog P) =
      v ^ P.totalDegree * MvPolynomial.aeval (fun i => u i / v) P := by
  rw [homog, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hle : (s.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
  have hsum_eq : (s.sum fun _ e => e) = ∑ i : Fin n, s i :=
    Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl)
  simp only [map_mul, map_pow, map_prod, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.snoc_last, Fin.snoc_castSucc, algebraMap_int_eq, Int.coe_castRingHom]
  have hprod : (∏ i : Fin n, (u i) ^ s i) =
      v ^ (∑ i : Fin n, s i) * ∏ i : Fin n, (u i / v) ^ s i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← mul_pow, mul_div_cancel₀ (u i) hv]
  rw [hprod, hsum_eq]
  have hexp : P.totalDegree - (∑ i : Fin n, s i) + (∑ i : Fin n, s i) = P.totalDegree :=
    Nat.sub_add_cancel (hsum_eq ▸ hle)
  let c : Rat := ((MvPolynomial.coeff s P : Int) : Rat)
  change c * v ^ (P.totalDegree - ∑ i : Fin n, s i) *
      (v ^ (∑ i : Fin n, s i) * ∏ i : Fin n, (u i / v) ^ s i) =
    v ^ P.totalDegree * (c * ∏ i : Fin n, (u i / v) ^ s i)
  calc c * v ^ (P.totalDegree - ∑ i : Fin n, s i) *
          (v ^ (∑ i : Fin n, s i) * ∏ i : Fin n, (u i / v) ^ s i)
    _ = c * (v ^ (P.totalDegree - ∑ i : Fin n, s i) * v ^ (∑ i : Fin n, s i)) *
          ∏ i : Fin n, (u i / v) ^ s i := by
        rw [mul_assoc, mul_assoc, mul_assoc]
    _ = c * v ^ P.totalDegree * ∏ i : Fin n, (u i / v) ^ s i := by
        rw [← pow_add, hexp]
    _ = v ^ P.totalDegree * (c * ∏ i : Fin n, (u i / v) ^ s i) := by
        rw [mul_comm c (v ^ P.totalDegree), mul_assoc]

private theorem part2_homogenization_reduction :
    ∀ (n : Nat) (P : MvPolynomial (Fin n) Int),
      ∃ Q : MvPolynomial (Fin (n + 5)) Int,
        (∃ q : Fin n → Rat, MvPolynomial.aeval q P = (0 : Rat)) ↔
        (∃ z : Fin (n + 5) → Int, MvPolynomial.aeval z Q = (0 : Int)) := by
  intro n P
  let embH : Fin (n + 1) → Fin (n + 5) := fun i => ⟨i.1, by omega⟩
  let vVar : MvPolynomial (Fin (n + 5)) Int := MvPolynomial.X ⟨n, by omega⟩
  let y1Var : MvPolynomial (Fin (n + 5)) Int := MvPolynomial.X ⟨n + 1, by omega⟩
  let y2Var : MvPolynomial (Fin (n + 5)) Int := MvPolynomial.X ⟨n + 2, by omega⟩
  let y3Var : MvPolynomial (Fin (n + 5)) Int := MvPolynomial.X ⟨n + 3, by omega⟩
  let y4Var : MvPolynomial (Fin (n + 5)) Int := MvPolynomial.X ⟨n + 4, by omega⟩
  let nzPoly : MvPolynomial (Fin (n + 5)) Int :=
    vVar ^ 2 - (1 + y1Var ^ 2 + y2Var ^ 2 + y3Var ^ 2 + y4Var ^ 2)
  let Q : MvPolynomial (Fin (n + 5)) Int :=
    (MvPolynomial.rename embH (homog P)) ^ 2 + nzPoly ^ 2
  refine ⟨Q, ?_⟩
  constructor
  · rintro ⟨q, hq⟩
    let v0 : Nat := ∏ i : Fin n, (q i).den
    have hv0_pos : 0 < v0 := Finset.prod_pos (fun i _ => (q i).pos)
    have hv0_ne : (v0 : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv0_pos)
    have hdvd : ∀ i : Fin n, (q i).den ∣ v0 :=
      fun i => Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    let u : Fin n → Int := fun i => (q i).num * ((v0 / (q i).den : Nat) : Int)
    have hu_div : ∀ i : Fin n, (u i : Rat) / (v0 : Rat) = q i := by
      intro i
      have hmul : ((q i).den : Nat) * (v0 / (q i).den) = v0 := Nat.mul_div_cancel' (hdvd i)
      have hmul_q : ((q i).den : Rat) * ((v0 / (q i).den : Nat) : Rat) = (v0 : Rat) := by
        exact_mod_cast hmul
      calc (u i : Rat) / (v0 : Rat)
        _ = ((q i).num : Rat) * ((v0 / (q i).den : Nat) : Rat) /
              (((q i).den : Rat) * ((v0 / (q i).den : Nat) : Rat)) := by
            simp only [u, Int.cast_mul, Int.cast_natCast, hmul_q]
        _ = ((q i).num : Rat) / ((q i).den : Rat) := by
            have hqne : ((v0 / (q i).den : Nat) : Rat) ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hmul_q
              exact hv0_ne hmul_q.symm
            exact mul_div_mul_right _ _ hqne
        _ = q i := Rat.num_div_den (q i)
    have hv_sq_ge : 1 ≤ v0 ^ 2 := by
      have : 1 ≤ v0 := hv0_pos
      calc 1 = 1 ^ 2 := by decide
        _ ≤ v0 ^ 2 := Nat.pow_le_pow_left this 2
    rcases Nat.sum_four_squares (v0 ^ 2 - 1) with ⟨a, b, c, d, habcd⟩
    let z : Fin (n + 5) → Int := fun i =>
      if h : i.1 < n then u ⟨i.1, h⟩
      else if i.1 = n then (v0 : Int)
      else if i.1 = n + 1 then (a : Int)
      else if i.1 = n + 2 then (b : Int)
      else if i.1 = n + 3 then (c : Int)
      else (d : Int)
    have hcomp : z ∘ embH = Fin.snoc (α := fun _ => Int) u (v0 : Int) := by
      funext i
      simp only [Function.comp_apply, embH, z]
      by_cases hi : i.1 < n
      · have hcast : i = (⟨i.1, hi⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        simp [hi]
      · have hlast : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        rw [hlast, Fin.snoc_last]
        simp
    have hhom_zero : MvPolynomial.aeval (z ∘ embH) (homog P) = (0 : Int) := by
      apply Int.cast_injective (α := Rat)
      rw [int_cast_aeval]
      have hsnoc : (fun i : Fin (n + 1) => (((z ∘ embH) i : Int) : Rat)) =
          Fin.snoc (fun i => (u i : Rat)) (v0 : Rat) := by
        funext i
        have hi : (z ∘ embH) i = Fin.snoc (α := fun _ => Int) u (v0 : Int) i := congrFun hcomp i
        rw [hi]
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      rw [hsnoc, aeval_homog P (fun i => (u i : Rat)) (v0 : Rat) hv0_ne]
      have hfun : (fun i => (u i : Rat) / (v0 : Rat)) = q := funext hu_div
      rw [hfun, hq, mul_zero, Int.cast_zero]
    have hnz_zero : MvPolynomial.aeval z nzPoly = (0 : Int) := by
      simp only [nzPoly, vVar, y1Var, y2Var, y3Var, y4Var,
        map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X]
      have hz0 : z ⟨n, by omega⟩ = (v0 : Int) := by simp [z]
      have hz1 : z ⟨n + 1, by omega⟩ = (a : Int) := by simp [z]
      have hz2 : z ⟨n + 2, by omega⟩ = (b : Int) := by simp [z]
      have hz3 : z ⟨n + 3, by omega⟩ = (c : Int) := by simp [z]
      have hz4 : z ⟨n + 4, by omega⟩ = (d : Int) := by simp [z]
      rw [hz0, hz1, hz2, hz3, hz4]
      have hnat : 1 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = v0 ^ 2 := by omega
      have hint : (1 : Int) + (a : Int) ^ 2 + (b : Int) ^ 2 + (c : Int) ^ 2 + (d : Int) ^ 2 =
          (v0 : Int) ^ 2 := by
        exact_mod_cast hnat
      rw [hint, sub_self]
    refine ⟨z, ?_⟩
    simp only [Q, map_add, map_pow, MvPolynomial.aeval_rename, hhom_zero, hnz_zero]
    simp
  · rintro ⟨z, hz⟩
    simp only [Q, map_add, map_pow, MvPolynomial.aeval_rename] at hz
    rcases sq_add_sq_eq_zero_iff.mp hz with ⟨hhom, hnz⟩
    simp only [nzPoly, vVar, y1Var, y2Var, y3Var, y4Var,
      map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X, sub_eq_zero] at hnz
    let v : Int := z ⟨n, by omega⟩
    have hv_ne_int : v ≠ 0 := by
      intro hv0
      have hge1 : (1 : Int) ≤ v ^ 2 := by
        rw [hnz]
        have h1 : 0 ≤ z ⟨n + 1, by omega⟩ ^ 2 := sq_nonneg _
        have h2 : 0 ≤ z ⟨n + 2, by omega⟩ ^ 2 := sq_nonneg _
        have h3 : 0 ≤ z ⟨n + 3, by omega⟩ ^ 2 := sq_nonneg _
        have h4 : 0 ≤ z ⟨n + 4, by omega⟩ ^ 2 := sq_nonneg _
        omega
      rw [hv0] at hge1
      omega
    have hv_ne : (v : Rat) ≠ 0 := Int.cast_ne_zero.mpr hv_ne_int
    let u : Fin n → Rat := fun i => (z ⟨i.1, by omega⟩ : Rat)
    have hsnoc : (fun i => ((z (embH i) : Int) : Rat)) = Fin.snoc u (v : Rat) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [embH, v]
      · intro j; simp [embH, u]
    have hhom' : MvPolynomial.aeval (fun i => z (embH i)) (homog P) = (0 : Int) := hhom
    have hhom_rat : MvPolynomial.aeval (Fin.snoc u (v : Rat)) (homog P) = (0 : Rat) := by
      rw [← hsnoc, ← int_cast_aeval, hhom', Int.cast_zero]
    rw [aeval_homog P u (v : Rat) hv_ne] at hhom_rat
    rcases mul_eq_zero.mp hhom_rat with hpow | hP0
    · exact absurd hpow (pow_ne_zero P.totalDegree hv_ne)
    · exact ⟨fun i => u i / (v : Rat), hP0⟩

/-! ### Section 4: Part 3 (`ℤ ↔ ℕ` Equivalence & Conditional Reduction `H10(ℤ) → H10(ℚ)`) -/

private theorem part3_int_iff_nat : IsDiophantine IntInRat ↔ IsDiophantine NatInRat := by
  constructor
  · intro hint
    have heq : NatInRat = IntInRat ∩ {x : Fin 1 → Rat | (0 : Rat) ≤ x 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, NatInRat, IntInRat]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨⟨(n : Int), by simpa using hn⟩, ?_⟩
        rw [hn]
        exact Nat.cast_nonneg n
      · rintro ⟨⟨z, hz⟩, hle⟩
        have hz0 : 0 ≤ z := by
          rw [hz] at hle
          exact_mod_cast hle
        refine ⟨z.toNat, ?_⟩
        rw [hz]
        have : (z.toNat : Int) = z := Int.toNat_of_nonneg hz0
        exact_mod_cast this.symm
    rw [heq]
    exact (diophantine_inter_union 1 _ _ hint part1_nonneg_rat).1
  · rintro ⟨m, P, hP⟩
    let M : Nat := 2 + (m + m)
    let emb1 : Fin (1 + m) → Fin (1 + M) := fun i =>
      if h : i.1 = 0 then ⟨1, by omega⟩ else ⟨3 + (i.1 - 1), by omega⟩
    let emb2 : Fin (1 + m) → Fin (1 + M) := fun i =>
      if h : i.1 = 0 then ⟨2, by omega⟩ else ⟨3 + m + (i.1 - 1), by omega⟩
    let diffPoly : MvPolynomial (Fin (1 + M)) Int :=
      MvPolynomial.X ⟨0, by omega⟩ - (MvPolynomial.X ⟨1, by omega⟩ - MvPolynomial.X ⟨2, by omega⟩)
    let Q : MvPolynomial (Fin (1 + M)) Int :=
      diffPoly ^ 2 + (MvPolynomial.rename emb1 P) ^ 2 + (MvPolynomial.rename emb2 P) ^ 2
    refine ⟨M, Q, fun x => ?_⟩
    constructor
    · rintro ⟨z, hz⟩
      let a : Nat := z.toNat
      let b : Nat := (-z).toNat
      have hab : (a : Rat) - (b : Rat) = x 0 := by
        rw [hz]
        have hzi : (a : Int) - (b : Int) = z := by
          dsimp [a, b]
          omega
        exact_mod_cast hzi
      rcases (hP (fun _ => (a : Rat))).mp ⟨a, rfl⟩ with ⟨y₁, hy₁⟩
      rcases (hP (fun _ => (b : Rat))).mp ⟨b, rfl⟩ with ⟨y₂, hy₂⟩
      let y : Fin M → Rat := fun j =>
        if h0 : j.1 = 0 then (a : Rat)
        else if h1 : j.1 = 1 then (b : Rat)
        else if h2 : j.1 < 2 + m then y₁ ⟨j.1 - 2, by omega⟩
        else y₂ ⟨j.1 - (2 + m), by omega⟩
      have hcomp1 : Fin.append x y ∘ emb1 = Fin.append (fun _ : Fin 1 => (a : Rat)) y₁ := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hj0 : (Fin.castAdd m j).1 = 0 := by simp
          simp only [Function.comp_apply, Fin.append_left, emb1, hj0, ↓reduceDIte]
          have hnat : (⟨1, by omega⟩ : Fin (1 + M)) = Fin.natAdd 1 ⟨0, by omega⟩ := Fin.ext rfl
          rw [hnat, Fin.append_right]
          simp [y]
        · have hne0 : (Fin.natAdd 1 j).1 ≠ 0 := by simp
          simp only [Function.comp_apply, Fin.append_right, emb1, hne0, ↓reduceDIte]
          have hnat : (⟨3 + ((Fin.natAdd 1 j).1 - 1), by omega⟩ : Fin (1 + M)) =
              Fin.natAdd 1 ⟨2 + j.1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hnat, Fin.append_right]
          have h0 : 2 + j.1 ≠ 0 := by omega
          have h1 : 2 + j.1 ≠ 1 := by omega
          have h2 : 2 + j.1 < 2 + m := by omega
          simp only [y, h0, h1, h2, ↓reduceDIte]
          apply congrArg y₁
          ext
          dsimp
          omega
      have hcomp2 : Fin.append x y ∘ emb2 = Fin.append (fun _ : Fin 1 => (b : Rat)) y₂ := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hj0 : (Fin.castAdd m j).1 = 0 := by simp
          simp only [Function.comp_apply, Fin.append_left, emb2, hj0, ↓reduceDIte]
          have hnat : (⟨2, by omega⟩ : Fin (1 + M)) = Fin.natAdd 1 ⟨1, by omega⟩ := Fin.ext rfl
          rw [hnat, Fin.append_right]
          simp [y]
        · have hne0 : (Fin.natAdd 1 j).1 ≠ 0 := by simp
          simp only [Function.comp_apply, Fin.append_right, emb2, hne0, ↓reduceDIte]
          have hnat : (⟨3 + m + ((Fin.natAdd 1 j).1 - 1), by omega⟩ : Fin (1 + M)) =
              Fin.natAdd 1 ⟨2 + m + j.1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hnat, Fin.append_right]
          have h0 : 2 + m + j.1 ≠ 0 := by omega
          have h1 : 2 + m + j.1 ≠ 1 := by omega
          have h2 : ¬ (2 + m + j.1 < 2 + m) := by omega
          simp only [y, h0, h1, h2, ↓reduceDIte]
          apply congrArg y₂
          ext
          dsimp
          omega
      refine ⟨y, ?_⟩
      have hdiff : MvPolynomial.aeval (Fin.append x y) diffPoly = (0 : Rat) := by
        simp only [diffPoly, map_sub, MvPolynomial.aeval_X]
        have hx0 : Fin.append x y ⟨0, by omega⟩ = x 0 := rfl
        have hx1 : Fin.append x y ⟨1, by omega⟩ = (a : Rat) := by simp [Fin.append, Fin.addCases, y]
        have hx2 : Fin.append x y ⟨2, by omega⟩ = (b : Rat) := by simp [Fin.append, Fin.addCases, y]
        rw [hx0, hx1, hx2, hab, sub_self]
      simp only [Q, map_add, map_pow, MvPolynomial.aeval_rename, hcomp1, hcomp2, hdiff, hy₁, hy₂]
      simp
    · rintro ⟨y, hy⟩
      simp only [Q, map_add, map_pow, MvPolynomial.aeval_rename] at hy
      have h12 : (MvPolynomial.aeval (Fin.append x y) diffPoly) ^ 2 +
          (MvPolynomial.aeval (Fin.append x y ∘ emb1) P) ^ 2 = 0 ∧
          (MvPolynomial.aeval (Fin.append x y ∘ emb2) P) ^ 2 = 0 :=
        (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).mp hy
      rcases sq_add_sq_eq_zero_iff.mp h12.1 with ⟨hdiff, h1⟩
      have h2 : MvPolynomial.aeval (Fin.append x y ∘ emb2) P = 0 := sq_eq_zero_iff.mp h12.2
      let aVal : Rat := y ⟨0, by omega⟩
      let bVal : Rat := y ⟨1, by omega⟩
      let y₁ : Fin m → Rat := fun j => y ⟨2 + j.1, by omega⟩
      let y₂ : Fin m → Rat := fun j => y ⟨2 + m + j.1, by omega⟩
      have hcomp1 : Fin.append x y ∘ emb1 = Fin.append (fun _ : Fin 1 => aVal) y₁ := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hj0 : (Fin.castAdd m j).1 = 0 := by simp
          simp only [Function.comp_apply, Fin.append_left, emb1, hj0, ↓reduceDIte]
          have hnat : (⟨1, by omega⟩ : Fin (1 + M)) = Fin.natAdd 1 ⟨0, by omega⟩ := Fin.ext rfl
          rw [hnat, Fin.append_right]
        · have hne0 : (Fin.natAdd 1 j).1 ≠ 0 := by simp
          simp only [Function.comp_apply, Fin.append_right, emb1, hne0, ↓reduceDIte]
          have hnat : (⟨3 + ((Fin.natAdd 1 j).1 - 1), by omega⟩ : Fin (1 + M)) =
              Fin.natAdd 1 ⟨2 + j.1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hnat, Fin.append_right]
      have hcomp2 : Fin.append x y ∘ emb2 = Fin.append (fun _ : Fin 1 => bVal) y₂ := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · have hj0 : (Fin.castAdd m j).1 = 0 := by simp
          simp only [Function.comp_apply, Fin.append_left, emb2, hj0, ↓reduceDIte]
          have hnat : (⟨2, by omega⟩ : Fin (1 + M)) = Fin.natAdd 1 ⟨1, by omega⟩ := Fin.ext rfl
          rw [hnat, Fin.append_right]
        · have hne0 : (Fin.natAdd 1 j).1 ≠ 0 := by simp
          simp only [Function.comp_apply, Fin.append_right, emb2, hne0, ↓reduceDIte]
          have hnat : (⟨3 + m + ((Fin.natAdd 1 j).1 - 1), by omega⟩ : Fin (1 + M)) =
              Fin.natAdd 1 ⟨2 + m + j.1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hnat, Fin.append_right]
      rw [hcomp1] at h1
      rw [hcomp2] at h2
      rcases (hP (fun _ => aVal)).mpr ⟨y₁, h1⟩ with ⟨na, hna⟩
      rcases (hP (fun _ => bVal)).mpr ⟨y₂, h2⟩ with ⟨nb, hnb⟩
      dsimp at hna hnb
      simp only [diffPoly, map_sub, MvPolynomial.aeval_X, sub_eq_zero] at hdiff
      have hx0 : Fin.append x y ⟨0, by omega⟩ = x 0 := rfl
      have hx1 : Fin.append x y ⟨1, by omega⟩ = aVal := by simp [Fin.append, Fin.addCases, aVal]
      have hx2 : Fin.append x y ⟨2, by omega⟩ = bVal := by simp [Fin.append, Fin.addCases, bVal]
      rw [hx0, hx1, hx2] at hdiff
      refine ⟨(na : Int) - (nb : Int), ?_⟩
      rw [hdiff, hna, hnb]
      push_cast
      rfl

private theorem part3_conditional_reduction :
    IsDiophantine IntInRat →
      ∀ (n : Nat) (P : MvPolynomial (Fin n) Int),
        ∃ (M : Nat) (Q : MvPolynomial (Fin M) Int),
          (∃ z : Fin n → Int, MvPolynomial.aeval z P = (0 : Int)) ↔
          (∃ q : Fin M → Rat, MvPolynomial.aeval q Q = (0 : Rat)) := by
  rintro ⟨m, PZ, hPZ⟩ n P
  let M : Nat := n + n * m
  let embP : Fin n → Fin M := fun i => ⟨i.1, by omega⟩
  let embZ : Fin n → Fin (1 + m) → Fin M := fun i j =>
    if h : j.1 = 0 then ⟨i.1, by omega⟩
    else ⟨n + i.1 * m + (j.1 - 1), by
      have hi : i.1 + 1 ≤ n := i.2
      have hmul : (i.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m hi
      have : i.1 * m + m ≤ n * m := by simpa [Nat.add_mul] using hmul
      omega⟩
  let Q : MvPolynomial (Fin M) Int :=
    (MvPolynomial.rename embP P) ^ 2 +
      ∑ i : Fin n, (MvPolynomial.rename (embZ i) PZ) ^ 2
  refine ⟨M, Q, ?_⟩
  constructor
  · rintro ⟨z, hz⟩
    have hy_ex : ∀ i : Fin n, ∃ y : Fin m → Rat,
        MvPolynomial.aeval (Fin.append (fun _ : Fin 1 => (z i : Rat)) y) PZ = (0 : Rat) :=
      fun i => (hPZ (fun _ => (z i : Rat))).mp ⟨z i, rfl⟩
    let Y : Fin n → Fin m → Rat := fun i => Classical.choose (hy_ex i)
    have hY : ∀ i : Fin n,
        MvPolynomial.aeval (Fin.append (fun _ : Fin 1 => (z i : Rat)) (Y i)) PZ = (0 : Rat) :=
      fun i => Classical.choose_spec (hy_ex i)
    let q : Fin M → Rat := fun idx =>
      if h : idx.1 < n then (z ⟨idx.1, h⟩ : Rat)
      else
        let off := idx.1 - n
        if hm : 0 < m then
          Y ⟨off / m, by
            have hlt : off < n * m := by omega
            exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
            ⟨off % m, Nat.mod_lt off hm⟩
        else 0
    have hcompP : q ∘ embP = fun i => (z i : Rat) := by
      funext i
      simp [embP, q, i.2]
    have hcompZ : ∀ i : Fin n,
        q ∘ embZ i = Fin.append (fun _ : Fin 1 => (z i : Rat)) (Y i) := by
      intro i
      funext j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · have ha0 : (Fin.castAdd m a).1 = 0 := by simp
        simp only [Function.comp_apply, Fin.append_left, embZ, ha0, ↓reduceDIte, q, i.2]
      · have hbne : (Fin.natAdd 1 b).1 ≠ 0 := by simp
        have hnotn : ¬ (n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) < n) := by omega
        have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le b.1) b.2
        have hbsub : (Fin.natAdd 1 b).1 - 1 = b.1 := by simp
        have hoff : n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) - n = b.1 + m * i.1 := by
          rw [hbsub]
          have : i.1 * m = m * i.1 := Nat.mul_comm i.1 m
          omega
        have hdiv : (b.1 + m * i.1) / m = i.1 := by
          rw [Nat.add_mul_div_left _ _ hmpos, Nat.div_eq_of_lt b.2, Nat.zero_add]
        have hmod : (b.1 + m * i.1) % m = b.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
        simp only [Function.comp_apply, Fin.append_right, embZ, hbne, ↓reduceDIte, q, hnotn, hmpos]
        have hlt_nm : n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) - n < m * n := by
          rw [hoff]
          have h1 : (i.1 + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.2
          have h2 : i.1 * m + m ≤ n * m := by simpa [Nat.add_mul] using h1
          have h3 : m * i.1 = i.1 * m := Nat.mul_comm m i.1
          have h4 : m * n = n * m := Nat.mul_comm m n
          omega
        have hfi : (⟨(n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) - n) / m,
            Nat.div_lt_of_lt_mul hlt_nm⟩ : Fin n) = i :=
          Fin.ext (by show (n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) - n) / m = i.1; rw [hoff, hdiv])
        have hfj : (⟨(n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) - n) % m,
            Nat.mod_lt _ hmpos⟩ : Fin m) = b :=
          Fin.ext (by show (n + i.1 * m + ((Fin.natAdd 1 b).1 - 1) - n) % m = b.1; rw [hoff, hmod])
        rw [hfi, hfj]
    refine ⟨q, ?_⟩
    have hP0 : MvPolynomial.aeval (q ∘ embP) P = (0 : Rat) := by
      rw [hcompP, ← int_cast_aeval, hz, Int.cast_zero]
    have hZ0 : ∀ i : Fin n, MvPolynomial.aeval (q ∘ embZ i) PZ = (0 : Rat) := by
      intro i; rw [hcompZ i]; exact hY i
    simp only [Q, map_add, map_pow, map_sum, MvPolynomial.aeval_rename, hP0]
    rw [zero_pow (by decide : 2 ≠ 0), zero_add, sum_sq_eq_zero_iff]
    exact hZ0
  · rintro ⟨q, hq⟩
    simp only [Q, map_add, map_pow, map_sum, MvPolynomial.aeval_rename] at hq
    have hsplit : (MvPolynomial.aeval (q ∘ embP) P) ^ 2 = 0 ∧
        (∑ i : Fin n, (MvPolynomial.aeval (q ∘ embZ i) PZ) ^ 2) = 0 :=
      (add_eq_zero_iff_of_nonneg (sq_nonneg _)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).mp hq
    have hP0 : MvPolynomial.aeval (q ∘ embP) P = (0 : Rat) := sq_eq_zero_iff.mp hsplit.1
    have hZ0 : ∀ i : Fin n, MvPolynomial.aeval (q ∘ embZ i) PZ = (0 : Rat) :=
      sum_sq_eq_zero_iff.mp hsplit.2
    have hz_ex : ∀ i : Fin n, ∃ zi : Int, q (embP i) = (zi : Rat) := by
      intro i
      let yi : Fin m → Rat := fun j => q (embZ i ⟨j.1 + 1, by omega⟩)
      have hcomp : q ∘ embZ i = Fin.append (fun _ : Fin 1 => q (embP i)) yi := by
        funext j
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · have ha0 : (Fin.castAdd m a).1 = 0 := by simp
          simp only [Function.comp_apply, Fin.append_left, embZ, ha0, ↓reduceDIte, embP]
        · simp only [Function.comp_apply, Fin.append_right, yi]
          apply congrArg q
          apply congrArg (embZ i)
          ext
          simp
          omega
      have hZi : MvPolynomial.aeval (q ∘ embZ i) PZ = (0 : Rat) := hZ0 i
      rw [hcomp] at hZi
      exact (hPZ (fun _ => q (embP i))).mpr ⟨yi, hZi⟩
    let z : Fin n → Int := fun i => Classical.choose (hz_ex i)
    have hz_eq : ∀ i : Fin n, q (embP i) = (z i : Rat) :=
      fun i => Classical.choose_spec (hz_ex i)
    refine ⟨z, ?_⟩
    apply Int.cast_injective (α := Rat)
    rw [int_cast_aeval, Int.cast_zero]
    have hfun : (fun i => (z i : Rat)) = q ∘ embP := funext (fun i => (hz_eq i).symm)
    rw [hfun, hP0]

/-! ### Section 5: Part 4 (Zero-Existential-Variable Obstruction) -/

private theorem eval_mvPoly_to_poly (P : MvPolynomial (Fin 1) Int) (r : Rat) :
    Polynomial.eval r (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial Rat)) P) =
      MvPolynomial.aeval (fun _ : Fin 1 => r) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private theorem part4_no_zero_existential_def :
    ¬ ∃ P : MvPolynomial (Fin 1) Int,
      ∀ x : Fin 1 → Rat, x ∈ IntInRat ↔ MvPolynomial.aeval x P = (0 : Rat) := by
  rintro ⟨P, hP⟩
  let p : Polynomial Rat := MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial Rat)) P
  by_cases hp : p = 0
  · have hhalf : MvPolynomial.aeval (fun _ : Fin 1 => (1 / 2 : Rat)) P = 0 := by
      rw [← eval_mvPoly_to_poly]
      change Polynomial.eval (1 / 2 : Rat) p = 0
      rw [hp, Polynomial.eval_zero]
    rcases (hP (fun _ => (1 / 2 : Rat))).mpr hhalf with ⟨n, hn⟩
    dsimp at hn
    have hmul : (1 : Rat) = ((2 * n : Int) : Rat) := by
      have h2 : (2 : Rat) * (1 / 2 : Rat) = 1 := mul_one_div_cancel (by exact_mod_cast (show (2 : Nat) ≠ 0 by decide))
      rw [← h2, hn]
      push_cast
      rfl
    have hint : (1 : Int) = 2 * n := by exact_mod_cast hmul
    omega
  · let S : Finset Rat := (Finset.univ : Finset (Fin (p.natDegree + 1))).image (fun k => (k.1 : Rat))
    have hS_sub : S ⊆ p.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
      rw [eval_mvPoly_to_poly]
      exact (hP (fun _ => (k.1 : Rat))).mp ⟨(k.1 : Int), by simp⟩
    have hS_card : S.card = p.natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Fin.ext (Nat.cast_injective hab)
    have hle : p.natDegree + 1 ≤ p.natDegree :=
      calc p.natDegree + 1 = S.card := hS_card.symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
    omega

end OMA.P_mo_158514

theorem OMA.solution : type_of% @OMA.S_mo_158514.main :=
  ⟨OMA.P_mo_158514.diophantine_inter_union (R := Int),
   OMA.P_mo_158514.diophantine_inter_union (R := Rat),
   OMA.P_mo_158514.part1_ne_zero_rat,
   OMA.P_mo_158514.part1_nonneg_rat,
   OMA.P_mo_158514.part1_pos_rat,
   OMA.P_mo_158514.part2_homogenization_reduction,
   OMA.P_mo_158514.part3_int_iff_nat,
   OMA.P_mo_158514.part3_conditional_reduction,
   OMA.P_mo_158514.part4_no_zero_existential_def⟩
