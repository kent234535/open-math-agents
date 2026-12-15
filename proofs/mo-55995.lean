import OMAStatements.S_mo_55995
import Mathlib.Algebra.MvPolynomial.Eval

namespace OMA.P_mo_55995

section ActionAndReynolds

private noncomputable def polyEnd (M : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (fun j : Fin 2 => ∑ i : Fin 2, M i j • MvPolynomial.X i)

private lemma polyEnd_X (M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    polyEnd M (MvPolynomial.X j) = ∑ i : Fin 2, M i j • MvPolynomial.X i := by
  simp [polyEnd]

private lemma polyEnd_one :
    polyEnd (1 : Matrix (Fin 2) (Fin 2) ℂ) = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [polyEnd_X, Matrix.one_apply]

private lemma polyEnd_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    polyEnd (M * N) = (polyEnd M).comp (polyEnd N) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, polyEnd_X, map_sum, map_smul, Finset.smul_sum, smul_smul,
    Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (N k j) (M i k)]

private noncomputable def polyEquiv (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom (polyEnd g.val) (polyEnd g⁻¹.val)
    (by rw [← polyEnd_mul, Units.mul_inv, polyEnd_one])
    (by rw [← polyEnd_mul, Units.inv_mul, polyEnd_one])

private noncomputable def rhoHom :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ →* (MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ) where
  toFun := polyEquiv
  map_one' := by
    apply AlgEquiv.ext
    intro f
    change polyEnd (1 : Matrix (Fin 2) (Fin 2) ℂ) f = f
    rw [polyEnd_one]
    rfl
  map_mul' g₁ g₂ := by
    apply AlgEquiv.ext
    intro f
    change polyEnd (g₁.val * g₂.val) f = polyEnd g₁.val (polyEnd g₂.val f)
    rw [polyEnd_mul]
    rfl

private lemma rhoHom_X (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (j : Fin 2) :
    rhoHom g (MvPolynomial.X j) =
      ∑ i : Fin 2, ((g : Matrix (Fin 2) (Fin 2) ℂ) i j) • MvPolynomial.X i :=
  polyEnd_X g.val j

private def invSubalgebra (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
    Subalgebra ℂ (MvPolynomial (Fin 2) ℂ) where
  carrier := {f | ∀ g ∈ G, rhoHom g f = f}
  mul_mem' {a b} ha hb g hg := by
    rw [map_mul, ha g hg, hb g hg]
  one_mem' g _ := map_one (rhoHom g)
  add_mem' {a b} ha hb g hg := by
    rw [map_add, ha g hg, hb g hg]
  zero_mem' g _ := map_zero (rhoHom g)
  algebraMap_mem' c g _ := (rhoHom g).commutes c

private noncomputable def reynoldsOp (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Fintype G] :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun f := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, rhoHom g.1 f
  map_add' f₁ f₂ := by
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply, smul_comm c]

private lemma part1 (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Fintype G] :
    (∃ S : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ),
      (S : Set (MvPolynomial (Fin 2) ℂ)) = {f | ∀ g ∈ G, rhoHom g f = f}) ∧
    (∃ R : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ,
      (∀ f, R f = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, rhoHom g.1 f) ∧
      (∀ f (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ), g ∈ G → rhoHom g (R f) = R f) ∧
      (∀ f, (∀ g ∈ G, rhoHom g f = f) → R f = f) ∧
      (∀ f (h : (Matrix (Fin 2) (Fin 2) ℂ)ˣ), h ∈ G → R (rhoHom h f) = R f) ∧
      (∀ p q, (∀ g ∈ G, rhoHom g p = p) → R (p * q) = p * R q)) := by
  refine ⟨⟨invSubalgebra G, Set.ext fun _ => Iff.rfl⟩, reynoldsOp G, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro f g hg
    simp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
    congr 1
    have hcomp : ∀ x : G, rhoHom g (rhoHom x.1 f) = rhoHom (⟨g, hg⟩ * x : G).1 f := by
      intro x
      change (rhoHom g * rhoHom x.1) f = rhoHom (g * x.1) f
      rw [← map_mul]
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨g, hg⟩ : G)) (fun x : G => rhoHom x.1 f)
  · intro f hf
    simp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ g : G, rhoHom g.1 f = (Fintype.card G : ℂ) • f := by
      rw [Finset.sum_congr rfl (fun g _ => hf g.1 g.2), Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, smul_smul]
    have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    rw [inv_mul_cancel₀ hne, one_smul]
  · intro f h hh
    simp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    have hcomp : ∀ x : G, rhoHom x.1 (rhoHom h f) = rhoHom (x * ⟨h, hh⟩ : G).1 f := by
      intro x
      change (rhoHom x.1 * rhoHom h) f = rhoHom (x.1 * h) f
      rw [← map_mul]
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulRight (⟨h, hh⟩ : G)) (fun x : G => rhoHom x.1 f)
  · intro p q hp
    simp only [reynoldsOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ g : G, rhoHom g.1 (p * q) = p * rhoHom g.1 q := by
      intro g
      rw [map_mul, hp g.1 g.2]
    simp_rw [hterm, ← Finset.mul_sum, Algebra.mul_smul_comm]

end ActionAndReynolds

section CyclicAndBinaryDihedral

private noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

private lemma zeta_ne_zero (m : ℕ) : zeta m ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zeta_pow_int (m : ℕ) (k : ℤ) :
    zeta m ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) := by
  rw [zeta, ← Complex.exp_int_mul]

private lemma zeta_pow_nat (m : ℕ) (k : ℕ) :
    zeta m ^ k = Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ))) := by
  rw [zeta, ← Complex.exp_nat_mul]

private lemma zeta_zpow_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    zeta m ^ k = 1 ↔ (m : ℤ) ∣ k := by
  rw [zeta_pow_int, Complex.exp_eq_one_iff]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : ((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        ((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I)
            = (k : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by ring
        _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
    have h2 : (k : ℂ) / (m : ℂ) = (q : ℂ) := mul_right_cancel₀ h2pi h1
    have h3 : (k : ℂ) = (m : ℂ) * (q : ℂ) := by
      rw [div_eq_iff hm0] at h2
      rw [h2, mul_comm]
    exact_mod_cast h3
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hqC : (k : ℂ) = (m : ℂ) * (q : ℂ) := by exact_mod_cast hq
    rw [hqC]
    field_simp [hm0]

private lemma zeta_pow_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    zeta m ^ k = 1 ↔ m ∣ k := by
  have h := zeta_zpow_eq_one_iff hm (k : ℤ)
  rw [zpow_natCast] at h
  exact h.trans Int.ofNat_dvd

private lemma zeta_pow_self {m : ℕ} (hm : 1 ≤ m) : zeta m ^ m = 1 :=
  (zeta_pow_eq_one_iff hm m).mpr dvd_rfl

private lemma zeta_pow_inj {m : ℕ} (hm : 1 ≤ m) {a b : Fin m}
    (h : zeta m ^ a.val = zeta m ^ b.val) : a = b := by
  have h' : zeta m ^ ((a.val : ℤ) - (b.val : ℤ)) = 1 := by
    rw [zpow_sub₀ (zeta_ne_zero m), zpow_natCast, zpow_natCast, h, div_self (pow_ne_zero _ (zeta_ne_zero m))]
  rw [zeta_zpow_eq_one_iff hm] at h'
  rcases h' with ⟨q, hq⟩
  have ha : a.val < m := a.isLt
  have hb : b.val < m := b.isLt
  have hq0 : q = 0 := by nlinarith
  subst hq0
  have hab : a.val = b.val := by omega
  exact Fin.ext hab

private noncomputable def diagUnit (z : ℂ) (hz : z ≠ 0) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := Matrix.of ![![z, 0], ![0, z⁻¹]]
  inv := Matrix.of ![![z⁻¹, 0], ![0, z]]
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hz]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hz]

private lemma diagUnit_det (z : ℂ) (hz : z ≠ 0) :
    ((diagUnit z hz : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [diagUnit, hz]

private lemma diagUnit_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    diagUnit z hz * diagUnit w hw = diagUnit (z * w) (mul_ne_zero hz hw) := by
  apply Units.ext
  ext i j
  change ((diagUnit z hz).val * (diagUnit w hw).val) i j = (diagUnit (z * w) (mul_ne_zero hz hw)).val i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [diagUnit, mul_inv_rev, mul_comm]

private lemma diagUnit_one : diagUnit 1 one_ne_zero = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagUnit]

private lemma diagUnit_inv (z : ℂ) (hz : z ≠ 0) :
    (diagUnit z hz)⁻¹ = diagUnit z⁻¹ (inv_ne_zero hz) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagUnit]

private lemma diagUnit_pow (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    (diagUnit z hz) ^ k = diagUnit (z ^ k) (pow_ne_zero k hz) := by
  induction k with
  | zero => simp [diagUnit_one]
  | succ k ih =>
    rw [pow_succ, ih, diagUnit_mul]
    simp only [pow_succ]

private lemma rhoHom_diagUnit_X0 (z : ℂ) (hz : z ≠ 0) :
    rhoHom (diagUnit z hz) (MvPolynomial.X 0) = z • MvPolynomial.X 0 := by
  rw [rhoHom_X]
  simp [Fin.sum_univ_two, diagUnit]

private lemma rhoHom_diagUnit_X1 (z : ℂ) (hz : z ≠ 0) :
    rhoHom (diagUnit z hz) (MvPolynomial.X 1) = z⁻¹ • MvPolynomial.X 1 := by
  rw [rhoHom_X]
  simp [Fin.sum_univ_two, diagUnit]

private lemma monomial_eq_mul_X (d : Fin 2 →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := by
  rw [MvPolynomial.monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_two, mul_assoc]

private lemma rhoHom_diagUnit_monomial (z : ℂ) (hz : z ≠ 0) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    rhoHom (diagUnit z hz) (MvPolynomial.monomial d c) =
      MvPolynomial.monomial d (c * z ^ ((d 0 : ℤ) - (d 1 : ℤ))) := by
  rw [monomial_eq_mul_X, monomial_eq_mul_X, map_mul, map_mul, map_pow, map_pow,
    rhoHom_diagUnit_X0, rhoHom_diagUnit_X1]
  have hC : rhoHom (diagUnit z hz) (MvPolynomial.C c) = MvPolynomial.C c :=
    (rhoHom (diagUnit z hz)).commutes c
  rw [hC, smul_pow, smul_pow, zpow_sub₀ hz, zpow_natCast, zpow_natCast, div_eq_mul_inv,
    ← inv_pow, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

private lemma coeff_rhoHom_diagUnit (z : ℂ) (hz : z ≠ 0) (f : MvPolynomial (Fin 2) ℂ)
    (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d (rhoHom (diagUnit z hz) f) =
      MvPolynomial.coeff d f * z ^ ((d 0 : ℤ) - (d 1 : ℤ)) := by
  induction f using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [rhoHom_diagUnit_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add p q ihp ihq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq, add_mul]

private noncomputable def cyclicSubgroup (n : ℕ) (hn : 1 ≤ n) :
    Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  carrier := {g | ∃ k : Fin n, g = diagUnit (zeta n) (zeta_ne_zero n) ^ k.val}
  one_mem' := ⟨⟨0, by omega⟩, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨⟨(a.val + b.val) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [← pow_add, diagUnit_pow, diagUnit_pow]
    congr 1
    have hdiv : a.val + b.val = n * ((a.val + b.val) / n) + (a.val + b.val) % n :=
      (Nat.div_add_mod (a.val + b.val) n).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, zeta_pow_self hn, one_pow, one_mul]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨⟨(n - a.val) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
    rw [diagUnit_pow, diagUnit_inv, diagUnit_pow]
    congr 1
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    rw [zeta_pow_eq_one_iff hn]
    by_cases ha : a.val = 0
    · simp [ha]
    · dsimp only
      have hlt : n - a.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hsum : a.val + (n - a.val) = n := by omega
      rw [hsum]

private noncomputable def cyclicEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin n ≃ cyclicSubgroup n hn := by
  let f : Fin n → cyclicSubgroup n hn := fun k =>
    ⟨diagUnit (zeta n) (zeta_ne_zero n) ^ k.val, ⟨k, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hval : diagUnit (zeta n) (zeta_ne_zero n) ^ a.val =
          diagUnit (zeta n) (zeta_ne_zero n) ^ b.val := congrArg Subtype.val hab
      rw [diagUnit_pow, diagUnit_pow] at hval
      have h00 := congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ => u.val) hval) 0) 0
      simp only [diagUnit, Matrix.of_apply, Matrix.cons_val_zero] at h00
      exact zeta_pow_inj hn h00
    · rintro ⟨g, ⟨k, rfl⟩⟩
      exact ⟨k, rfl⟩
  exact Equiv.ofBijective f hbij

private lemma monomial_mem_adjoin_An {n : ℕ} (hn : 1 ≤ n) (d : Fin 2 →₀ ℕ) (c : ℂ)
    (hdvd : (n : ℤ) ∣ (d 0 : ℤ) - (d 1 : ℤ)) :
    MvPolynomial.monomial d c ∈
      Algebra.adjoin ℂ
        ({MvPolynomial.X 0 ^ n, MvPolynomial.X 1 ^ n,
          MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ)) := by
  let S : Set (MvPolynomial (Fin 2) ℂ) :=
    {MvPolynomial.X 0 ^ n, MvPolynomial.X 1 ^ n, MvPolynomial.X 0 * MvPolynomial.X 1}
  have hu : MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ n ∈ Algebra.adjoin ℂ S :=
    Algebra.subset_adjoin (by simp [S])
  have hv : MvPolynomial.X (R := ℂ) (1 : Fin 2) ^ n ∈ Algebra.adjoin ℂ S :=
    Algebra.subset_adjoin (by simp [S])
  have hw : MvPolynomial.X (R := ℂ) (0 : Fin 2) * MvPolynomial.X 1 ∈ Algebra.adjoin ℂ S :=
    Algebra.subset_adjoin (by simp [S])
  rw [monomial_eq_mul_X]
  rcases hdvd with ⟨q, hq⟩
  by_cases hle : d 1 ≤ d 0
  · have hqnn : 0 ≤ q := by nlinarith
    lift q to ℕ using hqnn
    have hd0Z : (d 0 : ℤ) = (d 1 : ℤ) + (n : ℤ) * (q : ℤ) := by nlinarith
    have hd0 : d 0 = d 1 + n * q := by exact_mod_cast hd0Z
    have heq : MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X 1 ^ d 1 =
        MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ d 1 *
          (MvPolynomial.X 0 ^ n) ^ q := by
      rw [hd0, pow_add, pow_mul, mul_pow]
      ring
    rw [heq]
    exact mul_mem (mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem hw _)) (pow_mem hu _)
  · have hqneg : 0 ≤ -q := by nlinarith
    lift -q to ℕ using hqneg with k hk
    have hd1Z : (d 1 : ℤ) = (d 0 : ℤ) + (n : ℤ) * (k : ℤ) := by nlinarith
    have hd1 : d 1 = d 0 + n * k := by exact_mod_cast hd1Z
    have heq : MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ d 0 * MvPolynomial.X 1 ^ d 1 =
        MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ d 0 *
          (MvPolynomial.X 1 ^ n) ^ k := by
      rw [hd1, pow_add, pow_mul, mul_pow]
      ring
    rw [heq]
    exact mul_mem (mul_mem (Subalgebra.algebraMap_mem _ c) (pow_mem hw _)) (pow_mem hv _)

private lemma part2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (_ : Fintype G),
      Fintype.card G = n ∧
      (∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) ∧
      (∀ f : MvPolynomial (Fin 2) ℂ,
        (∀ g ∈ G, rhoHom g f = f) ↔
          f ∈ Algebra.adjoin ℂ
            ({MvPolynomial.X 0 ^ n, MvPolynomial.X 1 ^ n,
              MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ∧
      (MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ n * MvPolynomial.X 1 ^ n =
        (MvPolynomial.X 0 * MvPolynomial.X 1) ^ n) := by
  let G := cyclicSubgroup n hn
  let _ : Fintype G := Fintype.ofEquiv (Fin n) (cyclicEquiv n hn)
  refine ⟨G, inferInstance, ?_, ?_, ?_, by rw [mul_pow]⟩
  · rw [Fintype.card_congr (cyclicEquiv n hn).symm, Fintype.card_fin]
  · rintro _ ⟨k, rfl⟩
    rw [diagUnit_pow]
    exact diagUnit_det _ _
  · intro f
    let g0 := diagUnit (zeta n) (zeta_ne_zero n)
    have hg0_mem : g0 ∈ G := ⟨⟨1 % n, Nat.mod_lt _ (by omega)⟩, by
      by_cases hn1 : n = 1
      · subst hn1
        simp only [Nat.mod_self, pow_zero]
        have hz1 : zeta 1 = 1 := by simpa using zeta_pow_self (le_refl 1)
        simp [g0, hz1, diagUnit_one]
      · have hlt : 1 < n := by omega
        simp [Nat.mod_eq_of_lt hlt, g0]⟩
    constructor
    · intro hinv
      have hf0 : rhoHom g0 f = f := hinv g0 hg0_mem
      rw [f.as_sum]
      refine Subalgebra.sum_mem _ fun d hd => ?_
      have hcoeff : MvPolynomial.coeff d (rhoHom g0 f) = MvPolynomial.coeff d f :=
        congrArg (MvPolynomial.coeff d) hf0
      rw [coeff_rhoHom_diagUnit] at hcoeff
      have hc0 : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hz1 : zeta n ^ ((d 0 : ℤ) - (d 1 : ℤ)) = 1 := by
        have h' : MvPolynomial.coeff d f * (zeta n ^ ((d 0 : ℤ) - (d 1 : ℤ)) - 1) = 0 := by
          linear_combination hcoeff
        rcases mul_eq_zero.mp h' with h1 | h2
        · exact absurd h1 hc0
        · exact sub_eq_zero.mp h2
      have hdvd : (n : ℤ) ∣ (d 0 : ℤ) - (d 1 : ℤ) := (zeta_zpow_eq_one_iff hn _).mp hz1
      exact monomial_mem_adjoin_An hn d (MvPolynomial.coeff d f) hdvd
    · intro hmem g hg
      have hsub : Algebra.adjoin ℂ
          ({MvPolynomial.X 0 ^ n, MvPolynomial.X 1 ^ n,
            MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ)) ≤
          invSubalgebra G := by
        rw [Algebra.adjoin_le_iff]
        intro p hp
        rcases hp with rfl | rfl | rfl
        · rintro _ ⟨k, rfl⟩
          rw [diagUnit_pow, map_pow, rhoHom_diagUnit_X0, smul_pow, ← pow_mul, mul_comm, pow_mul,
            zeta_pow_self hn, one_pow, one_smul]
        · rintro _ ⟨k, rfl⟩
          rw [diagUnit_pow, map_pow, rhoHom_diagUnit_X1, smul_pow, inv_pow, ← pow_mul, mul_comm,
            pow_mul, zeta_pow_self hn, one_pow, inv_one, one_smul]
        · rintro _ ⟨k, rfl⟩
          rw [diagUnit_pow, map_mul, rhoHom_diagUnit_X0, rhoHom_diagUnit_X1, smul_mul_smul_comm,
            mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero n)), one_smul]
      exact hsub hmem g hg

private noncomputable def bUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := Matrix.of ![![0, -1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![-1, 0]]
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp

private lemma bUnit_det :
    ((bUnit : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [bUnit]

private lemma bUnit_sq : bUnit * bUnit = diagUnit (-1) (by norm_num) := by
  apply Units.ext
  ext i j
  change (bUnit.val * bUnit.val) i j = (diagUnit (-1) (by norm_num)).val i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [bUnit, diagUnit]

private lemma bUnit_mul_diagUnit (z : ℂ) (hz : z ≠ 0) :
    bUnit * diagUnit z hz = diagUnit z⁻¹ (inv_ne_zero hz) * bUnit := by
  apply Units.ext
  ext i j
  change (bUnit.val * (diagUnit z hz).val) i j = ((diagUnit z⁻¹ (inv_ne_zero hz)).val * bUnit.val) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [bUnit, diagUnit]

private lemma zeta_two_mul_pow_self {n : ℕ} (hn : 1 ≤ n) : zeta (2 * n) ^ n = -1 := by
  rw [zeta_pow_nat]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    field_simp [hn0]
  rw [harg, Complex.exp_pi_mul_I]

private lemma rhoHom_bUnit_X0 : rhoHom bUnit (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  rw [rhoHom_X]
  simp [Fin.sum_univ_two, bUnit]

private lemma rhoHom_bUnit_X1 : rhoHom bUnit (MvPolynomial.X 1) = -MvPolynomial.X 0 := by
  rw [rhoHom_X]
  simp [Fin.sum_univ_two, bUnit]

private noncomputable def bdSubgroup (n : ℕ) (hn : 1 ≤ n) :
    Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  carrier := {g | ∃ k : Fin (2 * n),
    g = diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n)) ^ k.val ∨
    g = diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n)) ^ k.val * bUnit}
  one_mem' := ⟨⟨0, by omega⟩, Or.inl (by simp)⟩
  mul_mem' := by
    have h2n : 1 ≤ 2 * n := by omega
    let a := diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n))
    have ha_pow : ∀ m : ℕ, a ^ m = a ^ (m % (2 * n)) := fun m => by
      simp only [a, diagUnit_pow]
      congr 1
      have hdiv : m = 2 * n * (m / (2 * n)) + m % (2 * n) := (Nat.div_add_mod m (2 * n)).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, zeta_pow_self h2n, one_pow, one_mul]
    have ha_inv : ∀ k : ℕ, (a ^ k)⁻¹ = a ^ ((2 * n - k % (2 * n)) % (2 * n)) := fun k => by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, ha_pow]
      have hmod : (k + (2 * n - k % (2 * n)) % (2 * n)) % (2 * n) = 0 := by
        rw [Nat.add_mod, Nat.mod_mod]
        by_cases hk : k % (2 * n) = 0
        · simp [hk]
        · have hlt_k : k % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
          have hlt : 2 * n - k % (2 * n) < 2 * n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hsum : k % (2 * n) + (2 * n - k % (2 * n)) = 2 * n := by omega
          rw [hsum, Nat.mod_self]
      rw [hmod, pow_zero]
    have hb_comm : ∀ k : ℕ, bUnit * a ^ k = (a ^ k)⁻¹ * bUnit := fun k => by
      simp only [a, diagUnit_pow, diagUnit_inv]
      exact bUnit_mul_diagUnit _ _
    have hb_sq : bUnit * bUnit = a ^ n := by
      rw [bUnit_sq]
      simp only [a, diagUnit_pow, zeta_two_mul_pow_self hn]
    rintro _ _ ⟨j, hj | hj⟩ ⟨k, hk | hk⟩
    · subst hj hk
      refine ⟨⟨(j.val + k.val) % (2 * n), Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
      rw [← pow_add]
      exact ha_pow (j.val + k.val)
    · subst hj hk
      refine ⟨⟨(j.val + k.val) % (2 * n), Nat.mod_lt _ (by omega)⟩, Or.inr ?_⟩
      rw [← mul_assoc, ← pow_add, ha_pow (j.val + k.val)]
    · subst hj hk
      let r := (j.val + (2 * n - k.val % (2 * n)) % (2 * n)) % (2 * n)
      refine ⟨⟨r, Nat.mod_lt _ (by omega)⟩, Or.inr ?_⟩
      change a ^ j.val * bUnit * a ^ k.val = a ^ r * bUnit
      rw [mul_assoc, hb_comm, ha_inv, ← mul_assoc, ← pow_add, ha_pow]
    · subst hj hk
      let r := (j.val + (2 * n - k.val % (2 * n)) % (2 * n) + n) % (2 * n)
      refine ⟨⟨r, Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
      change a ^ j.val * bUnit * (a ^ k.val * bUnit) = a ^ r
      calc
        a ^ j.val * bUnit * (a ^ k.val * bUnit)
            = a ^ j.val * (bUnit * a ^ k.val) * bUnit := by simp only [mul_assoc]
        _ = a ^ j.val * ((a ^ k.val)⁻¹ * bUnit) * bUnit := by rw [hb_comm]
        _ = a ^ j.val * (a ^ k.val)⁻¹ * (bUnit * bUnit) := by simp only [mul_assoc]
        _ = a ^ j.val * a ^ ((2 * n - k.val % (2 * n)) % (2 * n)) * a ^ n := by rw [ha_inv, hb_sq]
        _ = a ^ (j.val + (2 * n - k.val % (2 * n)) % (2 * n) + n) := by rw [← pow_add, ← pow_add]
        _ = a ^ r := ha_pow _
  inv_mem' := by
    have h2n : 1 ≤ 2 * n := by omega
    let a := diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n))
    have ha_pow : ∀ m : ℕ, a ^ m = a ^ (m % (2 * n)) := fun m => by
      simp only [a, diagUnit_pow]
      congr 1
      have hdiv : m = 2 * n * (m / (2 * n)) + m % (2 * n) := (Nat.div_add_mod m (2 * n)).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, zeta_pow_self h2n, one_pow, one_mul]
    have ha_inv : ∀ k : ℕ, (a ^ k)⁻¹ = a ^ ((2 * n - k % (2 * n)) % (2 * n)) := fun k => by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, ha_pow]
      have hmod : (k + (2 * n - k % (2 * n)) % (2 * n)) % (2 * n) = 0 := by
        rw [Nat.add_mod, Nat.mod_mod]
        by_cases hk : k % (2 * n) = 0
        · simp [hk]
        · have hlt_k : k % (2 * n) < 2 * n := Nat.mod_lt _ (by omega)
          have hlt : 2 * n - k % (2 * n) < 2 * n := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have hsum : k % (2 * n) + (2 * n - k % (2 * n)) = 2 * n := by omega
          rw [hsum, Nat.mod_self]
      rw [hmod, pow_zero]
    have hb_comm : ∀ k : ℕ, bUnit * a ^ k = (a ^ k)⁻¹ * bUnit := fun k => by
      simp only [a, diagUnit_pow, diagUnit_inv]
      exact bUnit_mul_diagUnit _ _
    have hb_sq : bUnit * bUnit = a ^ n := by
      rw [bUnit_sq]
      simp only [a, diagUnit_pow, zeta_two_mul_pow_self hn]
    rintro _ ⟨k, rfl | rfl⟩
    · refine ⟨⟨(2 * n - k.val % (2 * n)) % (2 * n), Nat.mod_lt _ (by omega)⟩, Or.inl ?_⟩
      exact ha_inv k.val
    · refine ⟨⟨(k.val + n) % (2 * n), Nat.mod_lt _ (by omega)⟩, Or.inr ?_⟩
      change (a ^ k.val * bUnit)⁻¹ = a ^ ((k.val + n) % (2 * n)) * bUnit
      apply inv_eq_of_mul_eq_one_right
      calc
        a ^ k.val * bUnit * (a ^ ((k.val + n) % (2 * n)) * bUnit)
            = a ^ k.val * (bUnit * a ^ ((k.val + n) % (2 * n))) * bUnit := by simp only [mul_assoc]
        _ = a ^ k.val * ((a ^ ((k.val + n) % (2 * n)))⁻¹ * bUnit) * bUnit := by rw [hb_comm]
        _ = a ^ k.val * (a ^ (k.val + n))⁻¹ * (bUnit * bUnit) := by
          rw [← ha_pow (k.val + n)]; simp only [mul_assoc]
        _ = a ^ k.val * (a ^ k.val * a ^ n)⁻¹ * a ^ n := by rw [pow_add, hb_sq]
        _ = 1 := by group

private noncomputable def bdEquiv (n : ℕ) (hn : 1 ≤ n) :
    Fin (2 * n) ⊕ Fin (2 * n) ≃ bdSubgroup n hn := by
  have h2n : 1 ≤ 2 * n := by omega
  let a := diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n))
  let f : Fin (2 * n) ⊕ Fin (2 * n) → bdSubgroup n hn := fun s =>
    match s with
    | Sum.inl k => ⟨a ^ k.val, ⟨k, Or.inl rfl⟩⟩
    | Sum.inr k => ⟨a ^ k.val * bUnit, ⟨k, Or.inr rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro s₁ s₂ hs
      have hval := congrArg Subtype.val hs
      cases s₁ with
      | inl j =>
        cases s₂ with
        | inl k =>
          change a ^ j.val = a ^ k.val at hval
          rw [diagUnit_pow, diagUnit_pow] at hval
          have h00 : (diagUnit (zeta (2 * n) ^ j.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val 0 0 =
              (diagUnit (zeta (2 * n) ^ k.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val 0 0 :=
            congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ => u.val) hval) 0) 0
          exact congrArg Sum.inl (zeta_pow_inj h2n h00)
        | inr k =>
          change a ^ j.val = a ^ k.val * bUnit at hval
          rw [diagUnit_pow, diagUnit_pow] at hval
          have h00 : (diagUnit (zeta (2 * n) ^ j.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val 0 0 =
              ((diagUnit (zeta (2 * n) ^ k.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val *
                bUnit.val) 0 0 :=
            congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ => u.val) hval) 0) 0
          rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
          simp only [diagUnit, bUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, zero_mul, add_zero] at h00
          exact absurd h00 (pow_ne_zero _ (zeta_ne_zero (2 * n)))
      | inr j =>
        cases s₂ with
        | inl k =>
          change a ^ j.val * bUnit = a ^ k.val at hval
          rw [diagUnit_pow, diagUnit_pow] at hval
          have h00 : ((diagUnit (zeta (2 * n) ^ j.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val *
                bUnit.val) 0 0 =
              (diagUnit (zeta (2 * n) ^ k.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val 0 0 :=
            congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ => u.val) hval) 0) 0
          rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
          simp only [diagUnit, bUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, zero_mul, add_zero] at h00
          exact absurd h00.symm (pow_ne_zero _ (zeta_ne_zero (2 * n)))
        | inr k =>
          change a ^ j.val * bUnit = a ^ k.val * bUnit at hval
          have hmul : a ^ j.val = a ^ k.val := mul_right_cancel hval
          rw [diagUnit_pow, diagUnit_pow] at hmul
          have h00 : (diagUnit (zeta (2 * n) ^ j.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val 0 0 =
              (diagUnit (zeta (2 * n) ^ k.val) (pow_ne_zero _ (zeta_ne_zero (2 * n)))).val 0 0 :=
            congrFun (congrFun (congrArg (fun u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ => u.val) hmul) 0) 0
          exact congrArg Sum.inr (zeta_pow_inj h2n h00)
    · rintro ⟨g, ⟨k, rfl | rfl⟩⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr k, rfl⟩
  exact Equiv.ofBijective f hbij

private lemma part3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (_ : Fintype G),
      Fintype.card G = 4 * n ∧
      (∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) ∧
      (let u : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
       let v : MvPolynomial (Fin 2) ℂ :=
         MvPolynomial.X 0 ^ (2 * n) + MvPolynomial.X 1 ^ (2 * n)
       let w : MvPolynomial (Fin 2) ℂ :=
         MvPolynomial.X 0 * MvPolynomial.X 1 *
           (MvPolynomial.X 0 ^ (2 * n) - MvPolynomial.X 1 ^ (2 * n))
       (∀ g ∈ G, rhoHom g u = u ∧ rhoHom g v = v ∧ rhoHom g w = w) ∧
       w ^ 2 = u * (v ^ 2 - 4 * u ^ n)) := by
  have h2n : 1 ≤ 2 * n := by omega
  let G := bdSubgroup n hn
  let _ : Fintype G := Fintype.ofEquiv (Fin (2 * n) ⊕ Fin (2 * n)) (bdEquiv n hn)
  refine ⟨G, inferInstance, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr (bdEquiv n hn).symm, Fintype.card_sum, Fintype.card_fin]
    omega
  · rintro _ ⟨k, rfl | rfl⟩
    · rw [diagUnit_pow]
      exact diagUnit_det _ _
    · rw [Units.val_mul, Matrix.det_mul, diagUnit_pow, diagUnit_det, bUnit_det, mul_one]
  · dsimp only
    let u : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
    let v : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 0 ^ (2 * n) + MvPolynomial.X 1 ^ (2 * n)
    let w : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 *
        (MvPolynomial.X 0 ^ (2 * n) - MvPolynomial.X 1 ^ (2 * n))
    have hdiag : ∀ k : ℕ,
        rhoHom (diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n)) ^ k) u = u ∧
        rhoHom (diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n)) ^ k) v = v ∧
        rhoHom (diagUnit (zeta (2 * n)) (zeta_ne_zero (2 * n)) ^ k) w = w := by
      intro k
      have hz2n : (zeta (2 * n) ^ k) ^ (2 * n) = 1 := by
        rw [← pow_mul, mul_comm k (2 * n), pow_mul, zeta_pow_self h2n, one_pow]
      have hz2n_inv : ((zeta (2 * n) ^ k)⁻¹) ^ (2 * n) = 1 := by
        rw [inv_pow, hz2n, inv_one]
      have hz0 : zeta (2 * n) ^ k ≠ 0 := pow_ne_zero k (zeta_ne_zero (2 * n))
      rw [diagUnit_pow]
      refine ⟨?_, ?_, ?_⟩
      · simp only [u, map_mul, map_pow, rhoHom_diagUnit_X0, rhoHom_diagUnit_X1, smul_pow,
          smul_mul_smul_comm]
        rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_smul]
      · simp only [v, map_add, map_pow, rhoHom_diagUnit_X0, rhoHom_diagUnit_X1, smul_pow]
        rw [hz2n, hz2n_inv, one_smul, one_smul]
      · simp only [w, map_mul, map_sub, map_pow, rhoHom_diagUnit_X0, rhoHom_diagUnit_X1, smul_pow,
          smul_mul_smul_comm]
        rw [mul_inv_cancel₀ hz0, hz2n, hz2n_inv, one_smul, one_smul, one_smul]
    have hb : rhoHom bUnit u = u ∧ rhoHom bUnit v = v ∧ rhoHom bUnit w = w := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [u, map_mul, map_pow, rhoHom_bUnit_X0, rhoHom_bUnit_X1]
        ring
      · simp only [v, map_add, map_pow, rhoHom_bUnit_X0, rhoHom_bUnit_X1]
        have heven : (-MvPolynomial.X (R := ℂ) (0 : Fin 2)) ^ (2 * n) =
            MvPolynomial.X 0 ^ (2 * n) := by
          rw [pow_mul, neg_sq, ← pow_mul]
        rw [heven, add_comm]
      · simp only [w, map_mul, map_sub, map_pow, rhoHom_bUnit_X0, rhoHom_bUnit_X1]
        have heven : (-MvPolynomial.X (R := ℂ) (0 : Fin 2)) ^ (2 * n) =
            MvPolynomial.X 0 ^ (2 * n) := by
          rw [pow_mul, neg_sq, ← pow_mul]
        rw [heven]
        ring
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl | rfl⟩
      · exact hdiag k.val
      · rcases hdiag k.val with ⟨hu1, hv1, hw1⟩
        rcases hb with ⟨hu2, hv2, hw2⟩
        exact ⟨by rw [map_mul rhoHom, AlgEquiv.mul_apply, hu2, hu1],
          by rw [map_mul rhoHom, AlgEquiv.mul_apply, hv2, hv1],
          by rw [map_mul rhoHom, AlgEquiv.mul_apply, hw2, hw1]⟩
    ·
      have hpow : (MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ 2 * MvPolynomial.X 1 ^ 2) ^ n =
          MvPolynomial.X 0 ^ (2 * n) * MvPolynomial.X 1 ^ (2 * n) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [hpow]
      ring

end CyclicAndBinaryDihedral

section WeylUnitarizability

private lemma part4 (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Fintype G] :
    (∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).det ^ Fintype.card G = 1) ∧
    (∃ H : Matrix (Fin 2) (Fin 2) ℂ,
      H.conjTranspose = H ∧
      (∀ g ∈ G,
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * H *
          (g : Matrix (Fin 2) (Fin 2) ℂ) = H) ∧
      (∀ v : Fin 2 → ℂ, v ≠ 0 →
        0 < (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * H i j * v j).re)) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    have hpow : (⟨g, hg⟩ : G) ^ Fintype.card G = 1 := pow_card_eq_one
    have hpow_val : g ^ Fintype.card G = 1 := congrArg Subtype.val hpow
    have hmat : (g : Matrix (Fin 2) (Fin 2) ℂ) ^ Fintype.card G = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow_val, Units.val_one]
    rw [← Matrix.det_pow, hmat, Matrix.det_one]
  · let H : Matrix (Fin 2) (Fin 2) ℂ :=
      ∑ g : G, (g.1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (g.1 : Matrix (Fin 2) (Fin 2) ℂ)
    refine ⟨H, ?_, ?_, ?_⟩
    · simp only [H, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · intro g hg
      simp only [H, Matrix.mul_sum, Matrix.sum_mul]
      have hterm : ∀ x : G,
          (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              ((x.1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (x.1 : Matrix (Fin 2) (Fin 2) ℂ)) *
              (g : Matrix (Fin 2) (Fin 2) ℂ) =
            ((x * ⟨g, hg⟩ : G).1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              ((x * ⟨g, hg⟩ : G).1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        intro x
        change g.val.conjTranspose * (x.1.val.conjTranspose * x.1.val) * g.val =
          (x.1.val * g.val).conjTranspose * (x.1.val * g.val)
        rw [Matrix.conjTranspose_mul]
        simp only [mul_assoc]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : G))
        (fun x : G => (x.1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
          (x.1 : Matrix (Fin 2) (Fin 2) ℂ))
    · intro v hv
      have hquad : ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * H i j * v j =
          ∑ g : G, ∑ k : Fin 2,
            star (∑ i : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i) *
              (∑ j : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k j * v j) := by
        simp only [H, Fin.sum_univ_two, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add,
          star_mul']
        ring
      rw [hquad, Complex.re_sum]
      have hre_nonneg : ∀ g : G,
          0 ≤ (∑ k : Fin 2,
            star (∑ i : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i) *
              (∑ j : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k j * v j)).re := by
        intro g
        rw [Complex.re_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        have hns : (star (∑ i : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i) *
            (∑ j : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k j * v j)).re =
            Complex.normSq (∑ i : Fin 2, (g.1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i) := by
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply]
          ring
        rw [hns]
        exact Complex.normSq_nonneg _
      have hone_pos :
          0 < (∑ k : Fin 2,
            star (∑ i : Fin 2, ((1 : G).1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i) *
              (∑ j : Fin 2, ((1 : G).1 : Matrix (Fin 2) (Fin 2) ℂ) k j * v j)).re := by
        rw [Complex.re_sum]
        have hv_ex : ∃ k : Fin 2, v k ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv (funext hall)
        rcases hv_ex with ⟨k0, hk0⟩
        have hterm_eq : ∀ k : Fin 2,
            (star (∑ i : Fin 2, ((1 : G).1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i) *
              (∑ j : Fin 2, ((1 : G).1 : Matrix (Fin 2) (Fin 2) ℂ) k j * v j)).re =
            Complex.normSq (v k) := by
          intro k
          have h1 : ∑ i : Fin 2, ((1 : G).1 : Matrix (Fin 2) (Fin 2) ℂ) k i * v i = v k := by
            simp [Matrix.one_apply]
          rw [h1, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.normSq_apply]
          ring
        simp_rw [hterm_eq]
        exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (v k))
          ⟨k0, Finset.mem_univ k0, Complex.normSq_pos.mpr hk0⟩
      exact Finset.sum_pos' (fun g _ => hre_nonneg g) ⟨1, Finset.mem_univ 1, hone_pos⟩

end WeylUnitarizability

end OMA.P_mo_55995

theorem OMA.solution : type_of% @OMA.S_mo_55995.main :=
  ⟨OMA.P_mo_55995.rhoHom,
   OMA.P_mo_55995.rhoHom_X,
   fun G _ => OMA.P_mo_55995.part1 G,
   fun n hn => OMA.P_mo_55995.part2 n hn,
   fun n hn => OMA.P_mo_55995.part3 n hn,
   fun G _ => OMA.P_mo_55995.part4 G⟩
