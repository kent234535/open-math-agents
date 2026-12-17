import OMAStatements.S_mo_359524
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Proof of MathOverflow 359524

We prove all three parts of `OMA.S_mo_359524.main`:
1. Over any Noetherian ring `R`, `Module.Finite R` is closed under exact sequences
   `M₁ → M₂ → M₃` (Serre subcategory property) and under finite ascending filtrations.
2. For any cohomological functor `F` of finite cohomological amplitude `[0, d]` with
   canonical truncations `τ_{≤ k}`, `τ_{> k}` and single-degree Grothendieck coherence:
   - `F^n(A) ≃ₗ[R] F^n(τ_{> n - d - 1}(τ_{≤ n} A))` for every unbounded `A` and `n : ℤ`;
   - `F^n(A)` is `Module.Finite R` whenever `HasCohFinite A q` holds for all `q : ℤ`.
3. Over any nontrivial commutative ring `R`, the polynomial module `R[X]` filtered by
   degree `< k` exhibits an infinite exhaustive ascending filtration whose successive
   quotients are all isomorphic to `R` (hence `Module.Finite R`), yet `R[X]` is not
   `Module.Finite R`.
-/

namespace OMA.P_mo_359524

open OMA.S_mo_359524

/-! ### Section 1: Part 1 — Serre Subcategory & Finite-Filtration Coherence -/

private theorem part1a_exact_finite :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (M₁ M₂ M₃ : Type) [AddCommGroup M₁] [Module R M₁]
      [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
      (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃),
    LinearMap.range f = LinearMap.ker g →
    Module.Finite R M₁ → Module.Finite R M₃ → Module.Finite R M₂ := by
  intro R _ _ M₁ M₂ M₃ _ _ _ _ _ _ f g hex hfin₁ hfin₃
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective f.rangeRestrict (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have : Module.Finite R (LinearMap.ker g) :=
    Module.Finite.equiv (LinearEquiv.ofEq (LinearMap.range f) (LinearMap.ker g) hex)
  have : IsNoetherian R M₃ := isNoetherian_of_isNoetherianRing_of_finite R M₃
  have : Module.Finite R (LinearMap.range g) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range g))
  have : Module.Finite R (M₂ ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g)

private theorem part1b_finite_filtration :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (M : Type) [AddCommGroup M] [Module R M]
      (d : ℕ) (fil : Fin (d + 1) → Submodule R M),
    fil 0 = ⊥ → fil (Fin.last d) = ⊤ → Monotone fil →
    (∀ i : Fin d,
      Module.Finite R (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype)) →
    Module.Finite R M := by
  intro R _ _ M _ _ d fil h0 hlast hmono hgr
  have hstep : ∀ (k : ℕ) (hk : k ≤ d), Module.Finite R (fil ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbot : fil ⟨0, Nat.zero_lt_succ d⟩ = ⊥ := h0
      rw [Module.Finite.iff_fg, hbot]
      exact Submodule.fg_bot
    | succ k ih =>
      intro hk
      let i : Fin d := ⟨k, Nat.lt_of_succ_le hk⟩
      have hle : fil i.castSucc ≤ fil i.succ := hmono (Fin.castSucc_le_succ i)
      have hprev : Module.Finite R (fil i.castSucc) := ih (Nat.le_of_succ_le hk)
      have hnext : Module.Finite R (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype) :=
        hgr i
      let inc : fil i.castSucc →ₗ[R] fil i.succ := Submodule.inclusion hle
      let proj : fil i.succ →ₗ[R]
          (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype) :=
        Submodule.mkQ ((fil i.castSucc).comap (fil i.succ).subtype)
      have hex : LinearMap.range inc = LinearMap.ker proj := by
        ext ⟨x, hx⟩
        simp only [LinearMap.mem_range, LinearMap.mem_ker, proj, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, inc]
        constructor
        · rintro ⟨⟨y, hy⟩, hyx⟩
          have hxy : y = x := congr_arg Subtype.val hyx
          rwa [← hxy]
        · intro hx'
          exact ⟨⟨x, hx'⟩, rfl⟩
      exact part1a_exact_finite R (fil i.castSucc) (fil i.succ)
        (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype) inc proj hex hprev hnext
  have htop : Module.Finite R (fil (Fin.last d)) := hstep d le_rfl
  have htop' : Module.Finite R (⊤ : Submodule R M) := by
    rwa [hlast] at htop
  exact Module.Finite.equiv (Submodule.topEquiv (R := R) (M := M))

/-! ### Section 2: Part 2 — Finite-Window Truncation & Unbounded `D_coh` Preservation -/

private lemma bijective_of_subsingleton_flanks {R : Type} [CommRing R]
    {A B C D : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (u : A →ₗ[R] B) (v : B →ₗ[R] C) (w : C →ₗ[R] D)
    (huv : LinearMap.range u = LinearMap.ker v)
    (hvw : LinearMap.range v = LinearMap.ker w)
    [Subsingleton A] [Subsingleton D] :
    Function.Bijective v := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← huv]
    ext b
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨a, rfl⟩
      rw [Subsingleton.elim a 0, map_zero]
    · rintro rfl
      exact ⟨0, map_zero u⟩
  · rw [← LinearMap.range_eq_top, hvw]
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
    exact Subsingleton.elim (w c) 0

private theorem part2_unbounded_coherence :
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (D : Type) (HasCohZero HasCohFinite : D → ℤ → Prop)
      (truncLE truncGT : ℤ → D → D)
      (F : ℤ → D → Type) [∀ n A, AddCommGroup (F n A)] [∀ n A, Module R (F n A)]
      (iMap : ∀ A k n, F n (truncLE k A) →ₗ[R] F n A)
      (pMap : ∀ A k n, F n A →ₗ[R] F n (truncGT k A))
      (δMap : ∀ A k n, F n (truncGT k A) →ₗ[R] F (n + 1) (truncLE k A))
      (d : ℕ),
    HasCanonicalTruncations HasCohZero HasCohFinite truncLE truncGT →
    HasTruncLongExact truncLE truncGT F iMap pMap δMap →
    HasFiniteAmplitude HasCohZero F d →
    (∀ B q, (∀ j, j ≠ q → HasCohZero B j) → HasCohFinite B q →
      ∀ n, Module.Finite R (F n B)) →
    (∀ (A : D) (n : ℤ),
      Nonempty (F n A ≃ₗ[R] F n (truncGT (n - (d : ℤ) - 1) (truncLE n A)))) ∧
    (∀ (A : D), (∀ q, HasCohFinite A q) → ∀ n, Module.Finite R (F n A)) := by
  intro R _ _ D HasCohZero HasCohFinite truncLE truncGT F _ _ iMap pMap δMap d
    hTrunc hExact hAmp hSingle
  rcases hTrunc with ⟨hLE_hi, hLE_pres, hGT_lo, hGT_pres, hLE_fin, hGT_fin⟩
  rcases hExact with ⟨hEx_A, hEx_GT, hEx_LE⟩
  rcases hAmp with ⟨hLeft, hRight⟩
  have h2a : ∀ (A : D) (n : ℤ),
      Nonempty (F n A ≃ₗ[R] F n (truncGT (n - (d : ℤ) - 1) (truncLE n A))) := by
    intro A n
    obtain ⟨n', rfl⟩ : ∃ n' : ℤ, n = n' + 1 := ⟨n - 1, by omega⟩
    -- Step 1: `F (n' + 1) (truncLE (n' + 1) A) ≃ₗ[R] F (n' + 1) A`
    have : Subsingleton (F n' (truncGT (n' + 1) A)) :=
      hLeft (truncGT (n' + 1) A) (n' + 1) (fun q hq => hGT_lo A (n' + 1) q hq) n' (by omega)
    have : Subsingleton (F (n' + 1) (truncGT (n' + 1) A)) :=
      hLeft (truncGT (n' + 1) A) (n' + 1) (fun q hq => hGT_lo A (n' + 1) q hq) (n' + 1) le_rfl
    have hbij₁ : Function.Bijective (iMap A (n' + 1) (n' + 1)) :=
      bijective_of_subsingleton_flanks (δMap A (n' + 1) n') (iMap A (n' + 1) (n' + 1))
        (pMap A (n' + 1) (n' + 1)) (hEx_LE A (n' + 1) n') (hEx_A A (n' + 1) (n' + 1))
    let e₁ : F (n' + 1) (truncLE (n' + 1) A) ≃ₗ[R] F (n' + 1) A :=
      LinearEquiv.ofBijective (iMap A (n' + 1) (n' + 1)) hbij₁
    -- Step 2: `F (n' + 1) B ≃ₗ[R] F (n' + 1) (truncGT m B)`
    let B := truncLE (n' + 1) A
    let m : ℤ := (n' + 1) - (d : ℤ) - 1
    have : Subsingleton (F (n' + 1) (truncLE m B)) :=
      hRight (truncLE m B) m (fun q hq => hLE_hi B m q hq) (n' + 1) (by omega)
    have : Subsingleton (F (n' + 1 + 1) (truncLE m B)) :=
      hRight (truncLE m B) m (fun q hq => hLE_hi B m q hq) (n' + 1 + 1) (by omega)
    have hbij₂ : Function.Bijective (pMap B m (n' + 1)) :=
      bijective_of_subsingleton_flanks (iMap B m (n' + 1)) (pMap B m (n' + 1))
        (δMap B m (n' + 1)) (hEx_A B m (n' + 1)) (hEx_GT B m (n' + 1))
    let e₂ : F (n' + 1) B ≃ₗ[R] F (n' + 1) (truncGT m B) :=
      LinearEquiv.ofBijective (pMap B m (n' + 1)) hbij₂
    exact ⟨e₁.symm.trans e₂⟩
  -- Bounded-window induction for Part 2b
  have hBounded : ∀ (w : ℕ) (a : ℤ) (B : D),
      (∀ q, q < a → HasCohZero B q) →
      (∀ q, a + (w : ℤ) < q → HasCohZero B q) →
      (∀ q, HasCohFinite B q) →
      ∀ n, Module.Finite R (F n B) := by
    intro w
    induction w with
    | zero =>
      intro a B hlo hhi hfin n
      refine hSingle B a (fun j hj => ?_) (hfin a) n
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact hlo j hlt
      · exact hhi j (by omega)
    | succ w ih =>
      intro a B hlo hhi hfin n
      let k : ℤ := a + (w : ℤ)
      have hfin_le : Module.Finite R (F n (truncLE k B)) := by
        refine ih a (truncLE k B)
          (fun q hq => hLE_pres B k q (hlo q hq))
          (fun q hq => hLE_hi B k q hq)
          (fun q => hLE_fin B k q (hfin q)) n
      have hfin_gt : Module.Finite R (F n (truncGT k B)) := by
        refine hSingle (truncGT k B) (a + ((w + 1 : ℕ) : ℤ)) (fun j hj => ?_)
          (hGT_fin B k (a + ((w + 1 : ℕ) : ℤ)) (hfin _)) n
        by_cases hjk : j ≤ k
        · exact hGT_lo B k j hjk
        · exact hGT_pres B k j (hhi j (by omega))
      exact part1a_exact_finite R (F n (truncLE k B)) (F n B) (F n (truncGT k B))
        (iMap B k n) (pMap B k n) (hEx_A B k n) hfin_le hfin_gt
  refine ⟨h2a, ?_⟩
  intro A hfin n
  let W := truncGT (n - (d : ℤ) - 1) (truncLE n A)
  have hfinW : Module.Finite R (F n W) := by
    refine hBounded d (n - (d : ℤ)) W
      (fun q hq => hGT_lo (truncLE n A) (n - (d : ℤ) - 1) q (by omega))
      (fun q hq => hGT_pres (truncLE n A) (n - (d : ℤ) - 1) q (hLE_hi A n q (by omega)))
      (fun q => hGT_fin (truncLE n A) (n - (d : ℤ) - 1) q (hLE_fin A n q (hfin q))) n
  obtain ⟨e⟩ := h2a A n
  exact Module.Finite.equiv e.symm

/-! ### Section 3: Part 3 — Infinite-Filtration Counterexample (`R[X]`) -/

private def degLTSubmodule (R : Type) [CommRing R] (k : ℕ) : Submodule R (Polynomial R) where
  carrier := {p : Polynomial R | ∀ i, k ≤ i → p.coeff i = 0}
  add_mem' := fun hp hq i hi => by
    rw [Polynomial.coeff_add, hp i hi, hq i hi, add_zero]
  zero_mem' := fun _ _ => Polynomial.coeff_zero _
  smul_mem' := fun c p hp i hi => by
    rw [Polynomial.coeff_smul, smul_eq_mul, hp i hi, mul_zero]

private theorem part3_infinite_filtration :
    ∀ (R : Type) [CommRing R] [Nontrivial R],
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (fil : ℕ → Submodule R M),
      fil 0 = ⊥ ∧
      Monotone fil ∧
      (⨆ k : ℕ, fil k) = ⊤ ∧
      (∀ k : ℕ,
        Nonempty ((fil (k + 1) ⧸ (fil k).comap (fil (k + 1)).subtype) ≃ₗ[R] R)) ∧
      (∀ k : ℕ,
        Module.Finite R (fil (k + 1) ⧸ (fil k).comap (fil (k + 1)).subtype)) ∧
      ¬ Module.Finite R M := by
  intro R _ _
  have heq : ∀ k : ℕ,
      Nonempty ((degLTSubmodule R (k + 1) ⧸
        (degLTSubmodule R k).comap (degLTSubmodule R (k + 1)).subtype) ≃ₗ[R] R) := by
    intro k
    let φ : degLTSubmodule R (k + 1) →ₗ[R] R :=
      { toFun := fun p => p.1.coeff k
        map_add' := fun p q => Polynomial.coeff_add p.1 q.1 k
        map_smul' := fun r p => by
          change (r • p.1).coeff k = r • p.1.coeff k
          rw [Polynomial.coeff_smul] }
    have hker : LinearMap.ker φ =
        (degLTSubmodule R k).comap (degLTSubmodule R (k + 1)).subtype := by
      ext ⟨p, hp⟩
      simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hpk i hi
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact hpk
        · exact hp i (Nat.succ_le_of_lt hlt)
      · intro hpk
        exact hpk k le_rfl
    have hsurj : Function.Surjective φ := by
      intro r
      refine ⟨⟨Polynomial.monomial k r, fun i hi => ?_⟩, ?_⟩
      · exact Polynomial.coeff_monomial_of_ne r (Nat.ne_of_gt (Nat.lt_of_succ_le hi))
      · exact Polynomial.coeff_monomial_same k r
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩
  refine ⟨Polynomial R, inferInstance, inferInstance, degLTSubmodule R, ?_, ?_, ?_, heq, ?_, ?_⟩
  · ext p
    rw [Submodule.mem_bot]
    constructor
    · intro hp
      ext i
      exact hp i (Nat.zero_le i)
    · rintro rfl i _
      exact Polynomial.coeff_zero i
  · intro a b hab p hp i hi
    exact hp i (le_trans hab hi)
  · rw [eq_top_iff]
    intro p _
    refine Submodule.mem_iSup_of_mem (p.natDegree + 1) ?_
    intro i hi
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)
  · intro k
    obtain ⟨e⟩ := heq k
    exact Module.Finite.equiv e.symm
  · intro hfin
    obtain ⟨s, hs⟩ := hfin.fg_top
    let N : ℕ := s.sup Polynomial.natDegree + 1
    have hle : Submodule.span R (s : Set (Polynomial R)) ≤ degLTSubmodule R N := by
      rw [Submodule.span_le]
      intro p hp i hi
      have hdeg : p.natDegree < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hp)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hi)
    have hmem : (Polynomial.monomial N (1 : R)) ∈ degLTSubmodule R N := by
      apply hle
      rw [hs]
      trivial
    have h0 : (Polynomial.monomial N (1 : R)).coeff N = 0 := hmem N le_rfl
    rw [Polynomial.coeff_monomial_same] at h0
    exact one_ne_zero h0

end OMA.P_mo_359524

theorem OMA.solution : type_of% @OMA.S_mo_359524.main :=
  ⟨⟨OMA.P_mo_359524.part1a_exact_finite,
    OMA.P_mo_359524.part1b_finite_filtration⟩,
   OMA.P_mo_359524.part2_unbounded_coherence,
   OMA.P_mo_359524.part3_infinite_filtration⟩
