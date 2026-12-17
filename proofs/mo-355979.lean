import OMAStatements.S_mo_355979

/-!
# Proof of `OMA.S_mo_355979.main`

Given a graded `K`-algebra equivalence `φ : K[x]/I ≃ₐ[K] K[y]/J` with non-degenerate
ideals `I, J`, we:
1. Define the degree-`d` graded subspace `degSub a I d ⊂ K[x]/I`, its decomposable
   subspace `decompSub a I d`, and the degree-`d` cotangent space
   `cotangentSpace a I d = degSub a I d ⧸ decompSub`.
2. Show `φ` induces a `K`-linear equivalence `cotangentSpace a I d ≃ₗ[K] cotangentSpace b J d`.
3. For every `1 ≤ d`, prove `({ i : Fin n // a i = d } → K) ≃ₗ[K] cotangentSpace a I d`,
   and apply `LinearEquiv.finrank_eq` + `Module.finrank_pi` to deduce equality of weight
   multisets.
4. Lift `φ` and `φ.symm` on generators `X i` and `X j` via `MvPolynomial.aeval`, verify
   that they preserve weighted homogeneity and are mutual inverses modulo zero-in-low-degree
   ideals `I, J`, and prove uniqueness of the graded ambient lift `Φ`.
-/

namespace OMA.S_mo_355979.Proof

open OMA.S_mo_355979
open MvPolynomial

/-- Degree-`d` homogeneous subspace of `K[x] ⧸ I`. -/
private noncomputable def degSub {K : Type*} [Field K] {n : ℕ} (a : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  Submodule.map (Ideal.Quotient.mkₐ K I).toLinearMap (weightedHomogeneousSubmodule K a d)

/-- Decomposable subspace `((K[x]/I)_+^2)_d` inside `K[x] ⧸ I`. -/
private noncomputable def decompSub {K : Type*} [Field K] {n : ℕ} (a : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) :
    Submodule K (MvPolynomial (Fin n) K ⧸ I) :=
  Submodule.span K
    { z | ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ p + q = d ∧
      ∃ u ∈ degSub a I p, ∃ v ∈ degSub a I q, z = u * v }

/-- Degree-`d` cotangent space `(K[x]/I)_d ⧸ ((K[x]/I)_+^2)_d`. -/
private abbrev cotangentSpace {K : Type*} [Field K] {n : ℕ} (a : Fin n → ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (d : ℕ) : Type _ :=
  degSub a I d ⧸ (decompSub a I d).comap (degSub a I d).subtype

private lemma mem_degSub_iff {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {d : ℕ} {z : MvPolynomial (Fin n) K ⧸ I} :
    z ∈ degSub a I d ↔
      ∃ f : MvPolynomial (Fin n) K, IsWeightedHomogeneous a f d ∧
        Ideal.Quotient.mkₐ K I f = z := by
  simp [degSub, mem_weightedHomogeneousSubmodule]

private lemma isWeightedHomogeneous_smul {K : Type*} [Field K] {n : ℕ} {a : Fin n → ℕ}
    {f : MvPolynomial (Fin n) K} {d : ℕ} (r : K) (hf : IsWeightedHomogeneous a f d) :
    IsWeightedHomogeneous a (r • f) d :=
  (weightedHomogeneousSubmodule K a d).smul_mem r hf

private lemma isWeightedHomogeneous_zero {K : Type*} [Field K] {n : ℕ} (a : Fin n → ℕ) (d : ℕ) :
    IsWeightedHomogeneous a (0 : MvPolynomial (Fin n) K) d :=
  (weightedHomogeneousSubmodule K a d).zero_mem

private lemma isWeightedHomogeneous_sum {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    {a : Fin n → ℕ} {d : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin n) K)
    (hf : ∀ i ∈ s, IsWeightedHomogeneous a (f i) d) :
    IsWeightedHomogeneous a (∑ i ∈ s, f i) d :=
  (weightedHomogeneousSubmodule K a d).sum_mem hf

private lemma map_degSub_eq {K : Type*} [Field K] {n m : ℕ}
    {a : Fin n → ℕ} {b : Fin m → ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {J : Ideal (MvPolynomial (Fin m) K)}
    {φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J)}
    (hφ : IsGradedQuotientEquiv a b I J φ) (d : ℕ) :
    Submodule.map φ.toLinearMap (degSub a I d) = degSub b J d := by
  ext z
  simp only [Submodule.mem_map, mem_degSub_iff]
  constructor
  · rintro ⟨w, ⟨f, hf, rfl⟩, rfl⟩
    rcases hφ.1 d f hf with ⟨g, hg, hfg⟩
    exact ⟨g, hg, hfg.symm⟩
  · rintro ⟨g, hg, rfl⟩
    rcases hφ.2 d g hg with ⟨f, hf, hgf⟩
    refine ⟨Ideal.Quotient.mkₐ K I f, ⟨f, hf, rfl⟩, ?_⟩
    change φ (Ideal.Quotient.mkₐ K I f) = Ideal.Quotient.mkₐ K J g
    rw [← hgf, AlgEquiv.apply_symm_apply]

private lemma map_decompSub_eq {K : Type*} [Field K] {n m : ℕ}
    {a : Fin n → ℕ} {b : Fin m → ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {J : Ideal (MvPolynomial (Fin m) K)}
    {φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J)}
    (hφ : IsGradedQuotientEquiv a b I J φ) (d : ℕ) :
    Submodule.map φ.toLinearMap (decompSub a I d) = decompSub b J d := by
  unfold decompSub
  rw [Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨p, q, hp, hq, hpq, u, hu, v, hv, rfl⟩, rfl⟩
    refine ⟨p, q, hp, hq, hpq, φ u, ?_, φ v, ?_, map_mul φ u v⟩
    · rw [← map_degSub_eq hφ p]
      exact Submodule.mem_map_of_mem hu
    · rw [← map_degSub_eq hφ q]
      exact Submodule.mem_map_of_mem hv
  · rintro ⟨p, q, hp, hq, hpq, u, hu, v, hv, rfl⟩
    rw [← map_degSub_eq hφ p] at hu
    rw [← map_degSub_eq hφ q] at hv
    rcases hu with ⟨u', hu', rfl⟩
    rcases hv with ⟨v', hv', rfl⟩
    exact ⟨u' * v', ⟨p, q, hp, hq, hpq, u', hu', v', hv', rfl⟩, map_mul φ u' v'⟩

private noncomputable def cotangentEquiv {K : Type*} [Field K] {n m : ℕ}
    {a : Fin n → ℕ} {b : Fin m → ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} {J : Ideal (MvPolynomial (Fin m) K)}
    {φ : (MvPolynomial (Fin n) K ⧸ I) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ J)}
    (hφ : IsGradedQuotientEquiv a b I J φ) (d : ℕ) :
    cotangentSpace a I d ≃ₗ[K] cotangentSpace b J d := by
  let e : degSub a I d ≃ₗ[K] degSub b J d :=
    φ.toLinearEquiv.submoduleMap (degSub a I d) ≪≫ₗ
      LinearEquiv.ofEq _ _ (map_degSub_eq hφ d)
  refine Submodule.Quotient.equiv _ _ e ?_
  ext ⟨z, hz⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨⟨w, hw⟩, hwd, hwe⟩
    have hze : z = φ w := by
      have := congrArg Subtype.val hwe
      simpa [e] using this.symm
    rw [hze, ← map_decompSub_eq hφ d]
    exact Submodule.mem_map_of_mem hwd
  · intro hzd
    rw [← map_decompSub_eq hφ d] at hzd
    rcases hzd with ⟨w, hwd, hwz⟩
    have hw_deg : w ∈ degSub a I d := by
      have hφw : φ w ∈ degSub b J d := hwz ▸ hz
      rw [← map_degSub_eq hφ d] at hφw
      rcases hφw with ⟨w', hw', hww'⟩
      have : w' = w := φ.injective hww'
      exact this ▸ hw'
    refine ⟨⟨w, hw_deg⟩, hwd, ?_⟩
    apply Subtype.ext
    simpa [e] using hwz

private lemma weight_pos_of_ne_zero {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {e : Fin n →₀ ℕ} (he : e ≠ 0) :
    0 < Finsupp.weight a e := by
  have hsupp : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
  rcases hsupp with ⟨i, hi⟩
  have hei : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hai : 1 ≤ a i := ha i
  have hle : e i * a i ≤ Finsupp.weight a e := by
    change e i * a i ≤ e.sum fun j k => k * a j
    unfold Finsupp.sum
    exact Finset.single_le_sum (f := fun j => e j * a j) (fun _ _ => Nat.zero_le _) hi
  have hpos : 0 < e i * a i := Nat.mul_pos hei hai
  omega

private lemma coeff_zero_eq_zero_of_homog_pos {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} {f : MvPolynomial (Fin n) K} {d : ℕ}
    (hd : 1 ≤ d) (hf : IsWeightedHomogeneous a f d) :
    coeff 0 f = 0 := by
  by_contra hne
  have hwt := hf hne
  have h0 : Finsupp.weight a (0 : Fin n →₀ ℕ) = 0 := map_zero _
  rw [h0] at hwt
  omega

private lemma decompSub_lift {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} {I : Ideal (MvPolynomial (Fin n) K)} {d : ℕ}
    {z : MvPolynomial (Fin n) K ⧸ I} (hz : z ∈ decompSub a I d) :
    ∃ g : MvPolynomial (Fin n) K,
      IsWeightedHomogeneous a g d ∧
      Ideal.Quotient.mkₐ K I g = z ∧
      ∀ i : Fin n, coeff (Finsupp.single i 1) g = 0 := by
  refine Submodule.span_induction (p := fun z _ =>
    ∃ g : MvPolynomial (Fin n) K,
      IsWeightedHomogeneous a g d ∧
      Ideal.Quotient.mkₐ K I g = z ∧
      ∀ i : Fin n, coeff (Finsupp.single i 1) g = 0) ?_ ?_ ?_ ?_ hz
  · rintro z ⟨p, q, hp, hq, hpq, u, hu, v, hv, rfl⟩
    rcases mem_degSub_iff.mp hu with ⟨f₁, hf₁, rfl⟩
    rcases mem_degSub_iff.mp hv with ⟨f₂, hf₂, rfl⟩
    refine ⟨f₁ * f₂, ?_, map_mul (Ideal.Quotient.mkₐ K I) f₁ f₂, ?_⟩
    · rw [← hpq]
      exact hf₁.mul hf₂
    · intro i
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd : x.1 + x.2 = Finsupp.single i 1 := Finset.mem_antidiagonal.mp hx
      have h0or : x.1 = 0 ∨ x.2 = 0 := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨h1, h2⟩
        have hs1 : ∃ j₁, 0 < x.1 j₁ := by
          rcases Finsupp.support_nonempty_iff.mpr h1 with ⟨j₁, hj₁⟩
          exact ⟨j₁, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₁)⟩
        have hs2 : ∃ j₂, 0 < x.2 j₂ := by
          rcases Finsupp.support_nonempty_iff.mpr h2 with ⟨j₂, hj₂⟩
          exact ⟨j₂, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj₂)⟩
        rcases hs1 with ⟨j₁, hj₁⟩
        rcases hs2 with ⟨j₂, hj₂⟩
        have hsum_eq : (x.1 + x.2).sum (fun _ k => k) = 1 := by
          rw [hadd, Finsupp.sum_single_index (by simp)]
        have hsum_add : (x.1 + x.2).sum (fun _ k => k) =
            x.1.sum (fun _ k => k) + x.2.sum (fun _ k => k) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        have hge1 : 1 ≤ x.1.sum (fun _ k => k) := by
          unfold Finsupp.sum
          have hm : j₁ ∈ x.1.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hj₁)
          exact le_trans hj₁ (Finset.single_le_sum (f := fun j => x.1 j) (fun _ _ => Nat.zero_le _) hm)
        have hge2 : 1 ≤ x.2.sum (fun _ k => k) := by
          unfold Finsupp.sum
          have hm : j₂ ∈ x.2.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hj₂)
          exact le_trans hj₂ (Finset.single_le_sum (f := fun j => x.2 j) (fun _ _ => Nat.zero_le _) hm)
        omega
      rcases h0or with h1 | h2
      · rw [h1, coeff_zero_eq_zero_of_homog_pos hp hf₁, zero_mul]
      · rw [h2, coeff_zero_eq_zero_of_homog_pos hq hf₂, mul_zero]
  · exact ⟨0, isWeightedHomogeneous_zero a d, map_zero _, fun _ => by simp⟩
  · rintro _ _ _ _ ⟨g₁, hg₁, hmk₁, hc₁⟩ ⟨g₂, hg₂, hmk₂, hc₂⟩
    exact ⟨g₁ + g₂, hg₁.add hg₂, by rw [map_add, hmk₁, hmk₂], fun i => by simp [hc₁ i, hc₂ i]⟩
  · rintro r _ _ ⟨g, hg, hmk, hc⟩
    exact ⟨r • g, isWeightedHomogeneous_smul r hg, by rw [map_smul, hmk], fun i => by simp [hc i]⟩

private lemma monomial_decomp_or_single {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {d : ℕ} (hd : 1 ≤ d)
    {e : Fin n →₀ ℕ} (he : Finsupp.weight a e = d) :
    (∃ i : Fin n, e = Finsupp.single i 1 ∧ a i = d) ∨
    (∃ e₁ e₂ : Fin n →₀ ℕ, e₁ + e₂ = e ∧ 1 ≤ Finsupp.weight a e₁ ∧ 1 ≤ Finsupp.weight a e₂) := by
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, map_zero] at he
    omega
  rcases Finsupp.support_nonempty_iff.mpr he_ne with ⟨i, hi⟩
  have hei : 1 ≤ e i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let e₁ : Fin n →₀ ℕ := Finsupp.single i 1
  let e₂ : Fin n →₀ ℕ := e - e₁
  have hadd : e₁ + e₂ = e := by
    ext j
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, e₁, e₂, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      omega
    · simp [hij]
  by_cases he2 : e₂ = 0
  · left
    have heq : e = Finsupp.single i 1 := by
      rw [← hadd, he2, add_zero]
    refine ⟨i, heq, ?_⟩
    rw [heq] at he
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using he
  · right
    refine ⟨e₁, e₂, hadd, ?_, weight_pos_of_ne_zero ha he2⟩
    have h1 : Finsupp.weight a e₁ = a i := by
      simp [e₁, Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [h1]
    exact ha i

private noncomputable def cotangentBasisEquiv {K : Type*} [Field K] {n : ℕ}
    {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : ∀ f ∈ I, ∀ d : ℕ, IsWeightedHomogeneous a f d → (∃ i : Fin n, d ≤ a i) → f = 0)
    {d : ℕ} (hd : 1 ≤ d) :
    ({ i : Fin n // a i = d } → K) ≃ₗ[K] cotangentSpace a I d := by
  let polyOf : ({ i : Fin n // a i = d } → K) →ₗ[K] MvPolynomial (Fin n) K :=
    { toFun := fun c => ∑ i : { i : Fin n // a i = d }, c i • X i.1
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Finset.smul_sum, mul_smul] }
  have hpoly_hom : ∀ c, IsWeightedHomogeneous a (polyOf c) d := by
    intro c
    refine isWeightedHomogeneous_sum Finset.univ _ fun i _ => ?_
    refine isWeightedHomogeneous_smul (c i) ?_
    simpa [i.2] using isWeightedHomogeneous_X K a i.1
  let toDeg : ({ i : Fin n // a i = d } → K) →ₗ[K] degSub a I d :=
    { toFun := fun c => ⟨Ideal.Quotient.mkₐ K I (polyOf c),
        mem_degSub_iff.mpr ⟨polyOf c, hpoly_hom c, rfl⟩⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        simp [map_add]
      map_smul' := fun r c => by
        apply Subtype.ext
        simp [map_smul] }
  let L : ({ i : Fin n // a i = d } → K) →ₗ[K] cotangentSpace a I d :=
    (Submodule.mkQ _).comp toDeg
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · -- Injectivity
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hmem : Ideal.Quotient.mkₐ K I (polyOf c) ∈ decompSub a I d := by
      have := (Submodule.Quotient.mk_eq_zero _).mp hc
      simpa [Submodule.mem_comap, toDeg] using this
    rcases decompSub_lift hmem with ⟨g, hg_hom, hg_mk, hg_coeff⟩
    funext i₀
    have hdiff_mem : polyOf c - g ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ K I (polyOf c - g) = 0
      rw [map_sub, hg_mk, sub_self]
    have hdiff_hom : IsWeightedHomogeneous a (polyOf c - g) d :=
      (hpoly_hom c).sub hg_hom
    have hdiff_zero : polyOf c - g = 0 :=
      hI (polyOf c - g) hdiff_mem d hdiff_hom ⟨i₀.1, le_of_eq i₀.2.symm⟩
    have heq : polyOf c = g := sub_eq_zero.mp hdiff_zero
    have hcoeff_eq := congrArg (coeff (Finsupp.single i₀.1 1)) heq
    rw [hg_coeff i₀.1] at hcoeff_eq
    have hpoly_coeff : coeff (Finsupp.single i₀.1 1) (polyOf c) = c i₀ := by
      simp only [polyOf, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_smul, coeff_X,
        smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        have hne : Finsupp.single i.1 (1 : ℕ) ≠ Finsupp.single i₀.1 1 := by
          intro hsing
          apply hi
          apply Subtype.ext
          have := congrArg (fun f : Fin n →₀ ℕ => f i.1) hsing
          simp only [Finsupp.single_eq_same] at this
          by_contra hne_val
          rw [Finsupp.single_eq_of_ne hne_val] at this
          omega
        simp [hne]
      · intro habs
        exact absurd (Finset.mem_univ i₀) habs
    rw [hpoly_coeff] at hcoeff_eq
    exact hcoeff_eq
  · -- Surjectivity
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ w =>
      rcases w with ⟨z, hz⟩
      rcases mem_degSub_iff.mp hz with ⟨f, hf, rfl⟩
      have hterm :
          ∀ e (he_supp : e ∈ f.support),
            ∃ c : { i : Fin n // a i = d } → K,
              L c = Submodule.mkQ _
                ⟨Ideal.Quotient.mkₐ K I (monomial e (coeff e f)),
                  mem_degSub_iff.mpr
                    ⟨monomial e (coeff e f),
                      isWeightedHomogeneous_monomial a e (coeff e f)
                        (hf (MvPolynomial.mem_support_iff.mp he_supp)),
                      rfl⟩⟩ := by
        intro e he_supp
        have hwt : Finsupp.weight a e = d := hf (MvPolynomial.mem_support_iff.mp he_supp)
        rcases monomial_decomp_or_single (K := K) ha hd hwt with
          ⟨i, rfl, hai⟩ | ⟨e₁, e₂, hadd, hwt1, hwt2⟩
        · refine ⟨fun j => if j = ⟨i, hai⟩ then coeff (Finsupp.single i 1) f else 0, ?_⟩
          apply congrArg Submodule.Quotient.mk
          apply Subtype.ext
          change Ideal.Quotient.mkₐ K I (∑ j : { j : Fin n // a j = d },
            (if j = ⟨i, hai⟩ then coeff (Finsupp.single i 1) f else 0) • X j.1) =
            Ideal.Quotient.mkₐ K I (monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) f))
          congr 1
          rw [Finset.sum_eq_single ⟨i, hai⟩]
          · simp [X, smul_monomial]
          · intro j _ hj
            simp [hj]
          · intro habs
            exact absurd (Finset.mem_univ _) habs
        · refine ⟨0, ?_⟩
          rw [map_zero]
          symm
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change Ideal.Quotient.mkₐ K I (monomial e (coeff e f)) ∈ decompSub a I d
          have hmul : monomial e (coeff e f) =
              monomial e₁ (coeff e f) * monomial e₂ 1 := by
            rw [monomial_mul, hadd, mul_one]
          rw [hmul, map_mul]
          refine Submodule.subset_span ?_
          refine ⟨Finsupp.weight a e₁, Finsupp.weight a e₂, hwt1, hwt2, ?_,
            Ideal.Quotient.mkₐ K I (monomial e₁ (coeff e f)), ?_,
            Ideal.Quotient.mkₐ K I (monomial e₂ 1), ?_, rfl⟩
          · rw [← map_add, hadd, hwt]
          · exact mem_degSub_iff.mpr
              ⟨monomial e₁ (coeff e f), isWeightedHomogeneous_monomial a e₁ _ rfl, rfl⟩
          · exact mem_degSub_iff.mpr
              ⟨monomial e₂ 1, isWeightedHomogeneous_monomial a e₂ _ rfl, rfl⟩
      choose cs hcs using hterm
      refine ⟨∑ e ∈ f.support.attach, cs e.1 e.2, ?_⟩
      rw [map_sum]
      have hsum_mk :
          ∑ e ∈ f.support.attach, L (cs e.1 e.2) =
            Submodule.Quotient.mk
              ⟨Ideal.Quotient.mkₐ K I (∑ e ∈ f.support, monomial e (coeff e f)),
                mem_degSub_iff.mpr ⟨_, by rw [← MvPolynomial.as_sum f]; exact hf, rfl⟩⟩ := by
        have hstep :
            ∑ e ∈ f.support.attach, L (cs e.1 e.2) =
              ∑ e ∈ f.support.attach,
                Submodule.mkQ ((decompSub a I d).comap (degSub a I d).subtype)
                  ⟨Ideal.Quotient.mkₐ K I (monomial e.1 (coeff e.1 f)),
                    mem_degSub_iff.mpr
                      ⟨monomial e.1 (coeff e.1 f),
                        isWeightedHomogeneous_monomial a e.1 (coeff e.1 f)
                          (hf (MvPolynomial.mem_support_iff.mp e.2)),
                        rfl⟩⟩ :=
          Finset.sum_congr rfl fun e _ => hcs e.1 e.2
        rw [hstep, ← map_sum (Submodule.mkQ _)]
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, map_sum]
        exact Finset.sum_attach f.support (fun e => Ideal.Quotient.mkₐ K I (monomial e (coeff e f)))
      rw [hsum_mk]
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      simp [← MvPolynomial.as_sum f]

private lemma aeval_isWeightedHomogeneous {K : Type*} [Field K] {n m : ℕ}
    {a : Fin n → ℕ} {b : Fin m → ℕ} (g : Fin n → MvPolynomial (Fin m) K)
    (hg : ∀ i : Fin n, IsWeightedHomogeneous b (g i) (a i))
    {d : ℕ} {f : MvPolynomial (Fin n) K} (hf : IsWeightedHomogeneous a f d) :
    IsWeightedHomogeneous b (aeval g f) d := by
  rw [MvPolynomial.as_sum f, map_sum]
  refine isWeightedHomogeneous_sum f.support _ fun e he => ?_
  have hwt : Finsupp.weight a e = d := hf (MvPolynomial.mem_support_iff.mp he)
  rw [aeval_monomial]
  have hC : IsWeightedHomogeneous b (algebraMap K (MvPolynomial (Fin m) K) (coeff e f)) 0 :=
    isWeightedHomogeneous_C b (coeff e f)
  have hprod :
      IsWeightedHomogeneous b (e.prod fun i k => g i ^ k) (Finsupp.weight a e) := by
    unfold Finsupp.prod
    change IsWeightedHomogeneous b (∏ i ∈ e.support, g i ^ e i)
      (∑ i ∈ e.support, e i * a i)
    induction e.support using Finset.cons_induction with
    | empty =>
      simpa using isWeightedHomogeneous_C b (1 : K)
    | cons i s his ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hpow : IsWeightedHomogeneous b (g i ^ e i) (e i * a i) := by
        simpa [smul_eq_mul] using (hg i).pow (e i)
      exact hpow.mul ih
  have hmul := hC.mul hprod
  simpa [zero_add, hwt] using hmul

end OMA.S_mo_355979.Proof

theorem OMA.solution : type_of% @OMA.S_mo_355979.main := by
  intro K _ n m a b I J φ ha hb hI hJ hφ
  have hweights :
      ∀ d : ℕ,
        (Finset.univ.filter fun i : Fin n => a i = d).card =
        (Finset.univ.filter fun j : Fin m => b j = d).card := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h1 : (Finset.univ.filter fun i : Fin n => a i = 0) = ∅ := by
        ext i
        simp [Nat.ne_of_gt (ha i)]
      have h2 : (Finset.univ.filter fun j : Fin m => b j = 0) = ∅ := by
        ext j
        simp [Nat.ne_of_gt (hb j)]
      simp [h1, h2]
    · have e :
          ({ i : Fin n // a i = d } → K) ≃ₗ[K] ({ j : Fin m // b j = d } → K) :=
        (OMA.S_mo_355979.Proof.cotangentBasisEquiv ha hI hd).trans
          ((OMA.S_mo_355979.Proof.cotangentEquiv hφ d).trans
            (OMA.S_mo_355979.Proof.cotangentBasisEquiv hb hJ hd).symm)
      have hcard :
          Fintype.card { i : Fin n // a i = d } = Fintype.card { j : Fin m // b j = d } := by
        have hfr := LinearEquiv.finrank_eq e
        rw [Module.finrank_pi K, Module.finrank_pi K] at hfr
        exact hfr
      simpa [Fintype.card_subtype] using hcard
  have ha_le_b : ∀ i : Fin n, ∃ j : Fin m, a i ≤ b j := by
    intro i
    have hpos : 0 < (Finset.univ.filter fun i' : Fin n => a i' = a i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    rw [hweights (a i)] at hpos
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    exact ⟨j, le_of_eq (Finset.mem_filter.mp hj).2.symm⟩
  refine ⟨hweights, ?_⟩
  have hg_ex :
      ∀ i : Fin n,
        ∃ g : MvPolynomial (Fin m) K,
          MvPolynomial.IsWeightedHomogeneous b g (a i) ∧
          φ (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)) = Ideal.Quotient.mkₐ K J g :=
    fun i => hφ.1 (a i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X K a i)
  choose g hg_hom hg_eq using hg_ex
  have hh_ex :
      ∀ j : Fin m,
        ∃ h : MvPolynomial (Fin n) K,
          MvPolynomial.IsWeightedHomogeneous a h (b j) ∧
          φ.symm (Ideal.Quotient.mkₐ K J (MvPolynomial.X j)) = Ideal.Quotient.mkₐ K I h :=
    fun j => hφ.2 (b j) (MvPolynomial.X j) (MvPolynomial.isWeightedHomogeneous_X K b j)
  choose h hh_hom hh_eq using hh_ex
  let Φhom : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K := MvPolynomial.aeval g
  let Ψhom : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K := MvPolynomial.aeval h
  have hΦ_mk :
      ∀ f : MvPolynomial (Fin n) K,
        Ideal.Quotient.mkₐ K J (Φhom f) = φ (Ideal.Quotient.mkₐ K I f) := by
    have hcomp :
        (Ideal.Quotient.mkₐ K J).comp Φhom =
          φ.toAlgHom.comp (Ideal.Quotient.mkₐ K I) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Φhom, MvPolynomial.aeval_X]
      exact (hg_eq i).symm
    intro f
    exact AlgHom.congr_fun hcomp f
  have hΨ_mk :
      ∀ f : MvPolynomial (Fin m) K,
        Ideal.Quotient.mkₐ K I (Ψhom f) = φ.symm (Ideal.Quotient.mkₐ K J f) := by
    have hcomp :
        (Ideal.Quotient.mkₐ K I).comp Ψhom =
          φ.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K J) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ψhom, MvPolynomial.aeval_X]
      exact (hh_eq j).symm
    intro f
    exact AlgHom.congr_fun hcomp f
  have hΨΦ : Ψhom.comp Φhom = AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    have h1 : MvPolynomial.IsWeightedHomogeneous a (Ψhom (Φhom (MvPolynomial.X i))) (a i) :=
      OMA.S_mo_355979.Proof.aeval_isWeightedHomogeneous h hh_hom
        (by simpa [Φhom] using hg_hom i)
    have h2 : MvPolynomial.IsWeightedHomogeneous a (MvPolynomial.X i) (a i) :=
      MvPolynomial.isWeightedHomogeneous_X K a i
    have hmem : Ψhom (Φhom (MvPolynomial.X i)) - MvPolynomial.X i ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ K I (Ψhom (Φhom (MvPolynomial.X i)) - MvPolynomial.X i) = 0
      rw [map_sub, hΨ_mk, hΦ_mk, AlgEquiv.symm_apply_apply, sub_self]
    have hzero := hI _ hmem (a i) (h1.sub h2) ⟨i, le_rfl⟩
    simpa [AlgHom.comp_apply] using sub_eq_zero.mp hzero
  have hΦΨ : Φhom.comp Ψhom = AlgHom.id K (MvPolynomial (Fin m) K) := by
    apply MvPolynomial.algHom_ext
    intro j
    have h1 : MvPolynomial.IsWeightedHomogeneous b (Φhom (Ψhom (MvPolynomial.X j))) (b j) :=
      OMA.S_mo_355979.Proof.aeval_isWeightedHomogeneous g hg_hom
        (by simpa [Ψhom] using hh_hom j)
    have h2 : MvPolynomial.IsWeightedHomogeneous b (MvPolynomial.X j) (b j) :=
      MvPolynomial.isWeightedHomogeneous_X K b j
    have hmem : Φhom (Ψhom (MvPolynomial.X j)) - MvPolynomial.X j ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ K J (Φhom (Ψhom (MvPolynomial.X j)) - MvPolynomial.X j) = 0
      rw [map_sub, hΦ_mk, hΨ_mk, AlgEquiv.apply_symm_apply, sub_self]
    have hzero := hJ _ hmem (b j) (h1.sub h2) ⟨j, le_rfl⟩
    simpa [AlgHom.comp_apply] using sub_eq_zero.mp hzero
  let Φ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin m) K :=
    AlgEquiv.ofAlgHom Φhom Ψhom hΦΨ hΨΦ
  refine ⟨Φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro d f hf
    exact OMA.S_mo_355979.Proof.aeval_isWeightedHomogeneous g hg_hom hf
  · intro f
    exact hΦ_mk f
  · intro f
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ K I f = 0 ↔ Ideal.Quotient.mkₐ K J (Φhom f) = 0
    rw [hΦ_mk f]
    exact (map_eq_zero_iff φ φ.injective).symm
  · intro Φ' ⟨hΦ'_hom, hΦ'_mk, _⟩
    have hEqHom : Φ'.toAlgHom = Φ.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      have h1 : MvPolynomial.IsWeightedHomogeneous b (Φ' (MvPolynomial.X i)) (a i) :=
        hΦ'_hom (a i) (MvPolynomial.X i) (MvPolynomial.isWeightedHomogeneous_X K a i)
      have h2 : MvPolynomial.IsWeightedHomogeneous b (Φ (MvPolynomial.X i)) (a i) :=
        OMA.S_mo_355979.Proof.aeval_isWeightedHomogeneous g hg_hom
          (MvPolynomial.isWeightedHomogeneous_X K a i)
      have hmem : Φ' (MvPolynomial.X i) - Φ (MvPolynomial.X i) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change Ideal.Quotient.mkₐ K J (Φ' (MvPolynomial.X i) - Φhom (MvPolynomial.X i)) = 0
        rw [map_sub, hΦ'_mk, hΦ_mk, sub_self]
      have hzero := hJ _ hmem (a i) (h1.sub h2) (ha_le_b i)
      exact sub_eq_zero.mp hzero
    exact AlgEquiv.ext fun f => AlgHom.congr_fun hEqHom f
