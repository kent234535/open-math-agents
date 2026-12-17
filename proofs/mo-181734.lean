import OMAStatements.S_mo_181734
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.P_mo_181734

open OMA.S_mo_181734

/-! ### Part 1: Finite locally free resolutions over a PID -/

private theorem pid_hasFiniteLocallyFreeResolution
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasFiniteLocallyFreeResolution R M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let f : (s → R) →ₗ[R] M := Fintype.linearCombination R (fun x : s => (x : M))
  have hf : Function.Surjective f := by
    intro m
    have hm : m ∈ Submodule.span R (s : Set M) := by
      rw [hs]
      trivial
    rw [Submodule.mem_span_finset] at hm
    obtain ⟨c, -, hcm⟩ := hm
    refine ⟨fun x => c x.1, ?_⟩
    change ∑ i : s, c i.1 • i.1 = m
    rw [Finset.univ_eq_attach, Finset.sum_attach s (fun a => c a • a)]
    exact hcm
  let K : Submodule R (s → R) := LinearMap.ker f
  let bK := (Submodule.basisOfPid (Pi.basisFun R s) K).2
  have hK_free : Module.Free R K := Module.Free.of_basis bK
  have hK_proj : Module.Projective R K := Module.Projective.of_free
  have hK_fin : Module.Finite R K :=
    Module.Finite.of_surjective bK.equivFun.symm.toLinearMap bK.equivFun.symm.surjective
  have hUnit_proj : Module.Projective R PUnit :=
    Module.Projective.of_lifting_property' (fun _ g _ => ⟨0, by
      ext x
      cases x
      rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
      change 0 = g 0
      exact (map_zero g).symm⟩)
  have hUnit_fin : Module.Finite R PUnit := ⟨⟨∅, by
    ext x
    cases x
    simp⟩⟩
  let P : ℕ → Type := fun
    | 0 => (s → R)
    | 1 => K
    | _ + 2 => PUnit
  let instAdd : ∀ i, AddCommGroup (P i) := fun
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  let instMod : ∀ i, Module R (P i) := fun
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  let instProj : ∀ i, Module.Projective R (P i) := fun
    | 0 => inferInstance
    | 1 => hK_proj
    | _ + 2 => hUnit_proj
  let instFin : ∀ i, Module.Finite R (P i) := fun
    | 0 => inferInstance
    | 1 => hK_fin
    | _ + 2 => hUnit_fin
  let d : ∀ i, P (i + 1) →ₗ[R] P i := fun
    | 0 => K.subtype
    | _ + 1 => 0
  refine ⟨1, P, instAdd, instMod, instProj, instFin, f, d, hf, ?_, ?_, ?_⟩
  · exact Submodule.range_subtype K
  · intro i
    cases i with
    | zero =>
      change LinearMap.range (0 : PUnit →ₗ[R] K) = LinearMap.ker K.subtype
      rw [LinearMap.range_zero, Submodule.ker_subtype]
    | succ j =>
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ => rfl, fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩
  · intro i hi
    match i, hi with
    | _ + 2, _ => exact inferInstance

/-! ### Part 2: General homological lemmas (Schanuel's lemma and periodic syzygies) -/

private def HasProjResLe (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] (n : ℕ) : Prop :=
  ∃ (P : ℕ → Type) (_ : ∀ i, AddCommGroup (P i)) (_ : ∀ i, Module R (P i))
    (_ : ∀ i, Module.Projective R (P i)) (aug : P 0 →ₗ[R] M)
    (d : ∀ i, P (i + 1) →ₗ[R] P i),
    Function.Surjective aug ∧
    LinearMap.range (d 0) = LinearMap.ker aug ∧
    (∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) ∧
    (∀ i, n < i → Subsingleton (P i))

private theorem hasProjResLe_of_equiv {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (e : M ≃ₗ[R] N) (h : HasProjResLe R M n) : HasProjResLe R N n := by
  obtain ⟨P, hA, hM, hP, aug, d, hsurj, h0, hd, hsub⟩ := h
  refine ⟨P, hA, hM, hP, e.toLinearMap.comp aug, d, e.surjective.comp hsurj, ?_, hd, hsub⟩
  rw [h0]
  ext x
  simp [LinearMap.mem_ker]

private theorem hasProjResLe_zero_projective {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (h : HasProjResLe R M 0) : Module.Projective R M := by
  obtain ⟨P, hA, hM, hP, aug, d, hsurj, h0, -, hsub⟩ := h
  have : Subsingleton (P 1) := hsub 1 Nat.zero_lt_one
  have hinj : Function.Injective aug := by
    rw [← LinearMap.ker_eq_bot, ← h0]
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
    · rintro rfl
      exact ⟨0, map_zero _⟩
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective aug ⟨hinj, hsurj⟩)

private theorem hasProjResLe_prod_proj {R M Q : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    {n : ℕ} (h : HasProjResLe R M n) : HasProjResLe R (M × Q) n := by
  obtain ⟨P, hA, hM, hP, aug, d, hsurj, h0, hd, hsub⟩ := h
  let P' : ℕ → Type := fun
    | 0 => P 0 × Q
    | i + 1 => P (i + 1)
  let hA' : ∀ i, AddCommGroup (P' i) := fun
    | 0 => inferInstance
    | i + 1 => hA (i + 1)
  let hM' : ∀ i, Module R (P' i) := fun
    | 0 => inferInstance
    | i + 1 => hM (i + 1)
  let hP' : ∀ i, Module.Projective R (P' i) := fun
    | 0 => inferInstance
    | i + 1 => hP (i + 1)
  let aug' : P' 0 →ₗ[R] M × Q := LinearMap.prodMap aug LinearMap.id
  let d' : ∀ i, P' (i + 1) →ₗ[R] P' i := fun
    | 0 => (LinearMap.inl R (P 0) Q).comp (d 0)
    | i + 1 => d (i + 1)
  refine ⟨P', hA', hM', hP', aug', d', ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, q⟩
    obtain ⟨x, rfl⟩ := hsurj m
    exact ⟨(x, q), rfl⟩
  · ext ⟨x, q⟩
    change (∃ y, (d 0 y, (0 : Q)) = (x, q)) ↔ (aug x, q) = (0, 0)
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy⟩
      rw [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      refine ⟨?_, rfl⟩
      have hmem : d 0 y ∈ LinearMap.range (d 0) := ⟨y, rfl⟩
      rw [h0] at hmem
      exact hmem
    · rintro ⟨hx, rfl⟩
      have hmem : x ∈ LinearMap.range (d 0) := by
        rw [h0]
        exact hx
      obtain ⟨y, rfl⟩ := hmem
      exact ⟨y, rfl⟩
  · intro i
    cases i with
    | zero =>
      rw [hd 0]
      ext y
      change (d 0 y = 0) ↔ ((d 0 y, (0 : Q)) = (0, 0))
      rw [Prod.mk.injEq]
      exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
    | succ j =>
      exact hd (j + 1)
  · intro i hi
    cases i with
    | zero => exact (Nat.not_lt_zero n hi).elim
    | succ j => exact hsub (j + 1) hi

private theorem schanuel_lemma {R M P₁ P₂ : Type} [CommRing R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup P₁] [Module R P₁] [Module.Projective R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] M) (f₂ : P₂ →ₗ[R] M)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁)) := by
  obtain ⟨g₁, hg₁⟩ := Module.projective_lifting_property f₂ f₁ hf₂
  obtain ⟨g₂, hg₂⟩ := Module.projective_lifting_property f₁ f₂ hf₁
  have hg₁_apply : ∀ x, f₂ (g₁ x) = f₁ x := fun x => LinearMap.congr_fun hg₁ x
  have hg₂_apply : ∀ y, f₁ (g₂ y) = f₂ y := fun y => LinearMap.congr_fun hg₂ y
  let Q : Submodule R (P₁ × P₂) :=
    { carrier := {x | f₁ x.1 = f₂ x.2}
      add_mem' := fun {a b} ha hb => by
        change f₁ (a.1 + b.1) = f₂ (a.2 + b.2)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by
        change f₁ 0 = f₂ 0
        rw [map_zero, map_zero]
      smul_mem' := fun r {x} hx => by
        change f₁ (r • x.1) = f₂ (r • x.2)
        rw [map_smul, map_smul, hx] }
  let e₁ : (LinearMap.ker f₁ × P₂) ≃ₗ[R] Q :=
    { toFun := fun ⟨k, p₂⟩ => ⟨(k.1 + g₂ p₂, p₂), by
        change f₁ (k.1 + g₂ p₂) = f₂ p₂
        rw [map_add, k.2, zero_add, hg₂_apply]⟩
      invFun := fun q => (⟨q.1.1 - g₂ q.1.2, by
        rw [LinearMap.mem_ker, map_sub, hg₂_apply, q.2, sub_self]⟩, q.1.2)
      left_inv := fun ⟨k, p₂⟩ => by
        ext <;> simp
      right_inv := fun q => by
        ext <;> simp
      map_add' := fun ⟨k, p₂⟩ ⟨k', p₂'⟩ => by
        ext
        · simp [add_assoc, add_left_comm]
        · rfl
      map_smul' := fun r ⟨k, p₂⟩ => by
        ext <;> simp [smul_add] }
  let e₂ : (LinearMap.ker f₂ × P₁) ≃ₗ[R] Q :=
    { toFun := fun ⟨k, p₁⟩ => ⟨(p₁, k.1 + g₁ p₁), by
        change f₁ p₁ = f₂ (k.1 + g₁ p₁)
        rw [map_add, k.2, zero_add, hg₁_apply]⟩
      invFun := fun q => (⟨q.1.2 - g₁ q.1.1, by
        rw [LinearMap.mem_ker, map_sub, hg₁_apply, q.2, sub_self]⟩, q.1.1)
      left_inv := fun ⟨k, p₁⟩ => by
        ext <;> simp
      right_inv := fun q => by
        ext <;> simp
      map_add' := fun ⟨k, p₁⟩ ⟨k', p₁'⟩ => by
        ext
        · rfl
        · simp [add_assoc, add_left_comm]
      map_smul' := fun r ⟨k, p₁⟩ => by
        ext <;> simp [smul_add] }
  exact ⟨e₁.trans e₂.symm⟩

private theorem hasProjResLe_ker_of_succ {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasProjResLe R M (n + 1)) :
    ∃ (P₀ : Type) (_ : AddCommGroup P₀) (_ : Module R P₀) (_ : Module.Projective R P₀)
      (aug : P₀ →ₗ[R] M),
      Function.Surjective aug ∧ HasProjResLe R (LinearMap.ker aug) n := by
  obtain ⟨P, hA, hM, hP, aug, d, hsurj, h0, hd, hsub⟩ := h
  let augK : P 1 →ₗ[R] LinearMap.ker aug :=
    LinearMap.codRestrict (LinearMap.ker aug) (d 0) (fun x => by rw [← h0]; exact ⟨x, rfl⟩)
  refine ⟨P 0, hA 0, hM 0, hP 0, aug, hsurj, ?_⟩
  refine ⟨fun i => P (i + 1), fun i => hA (i + 1), fun i => hM (i + 1), fun i => hP (i + 1),
    augK, fun i => d (i + 1), ?_, ?_, fun i => hd (i + 1),
    fun i hi => hsub (i + 1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨x, hx⟩
    rw [← h0] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, rfl⟩
  · rw [hd 0]
    ext y
    simp [augK, LinearMap.mem_ker]

private theorem projective_of_self_syzygy {R N F : Type} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] [Module.Projective R F]
    (π : F →ₗ[R] N) (hπ : Function.Surjective π) (hker : Nonempty (LinearMap.ker π ≃ₗ[R] N)) :
    ∀ (n : ℕ) (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Projective R Q],
      HasProjResLe R (N × Q) n → Module.Projective R N := by
  intro n
  induction n with
  | zero =>
    intro Q _ _ _ hres
    have : Module.Projective R (N × Q) := hasProjResLe_zero_projective hres
    exact Module.Projective.of_split (LinearMap.inl R N Q) (LinearMap.fst R N Q) rfl
  | succ n ih =>
    intro Q _ _ _ hres
    obtain ⟨P₀, _, _, _, aug, hsurj, hK⟩ := hasProjResLe_ker_of_succ hres
    let π' : (F × Q) →ₗ[R] (N × Q) := LinearMap.prodMap π LinearMap.id
    have hπ' : Function.Surjective π' := by
      rintro ⟨x, q⟩
      obtain ⟨f, rfl⟩ := hπ x
      exact ⟨(f, q), rfl⟩
    obtain ⟨eS⟩ := schanuel_lemma π' aug hπ' hsurj
    obtain ⟨eK⟩ := hker
    let eKer' : LinearMap.ker π' ≃ₗ[R] LinearMap.ker π :=
      { toFun := fun x => ⟨x.1.1, by
          have hx : (π x.1.1, x.1.2) = (0, 0) := x.2
          exact (Prod.mk.inj hx).1⟩
        invFun := fun y => ⟨(y.1, 0), by
          change (π y.1, (0 : Q)) = (0, 0)
          exact Prod.ext y.2 rfl⟩
        left_inv := fun x => by
          apply Subtype.ext
          have hx : (π x.1.1, x.1.2) = (0, 0) := x.2
          exact Prod.ext rfl (Prod.mk.inj hx).2.symm
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let eComb : (LinearMap.ker aug × (F × Q)) ≃ₗ[R] (N × P₀) :=
      eS.symm.trans ((eKer'.trans eK).prodCongr (LinearEquiv.refl R P₀))
    have hNP : HasProjResLe R (N × P₀) n :=
      hasProjResLe_of_equiv eComb (hasProjResLe_prod_proj hK)
    exact ih P₀ hNP

/-! ### Part 3: The nodal curve `R = k[x, y] / (x * y)` and its ring equivalence -/

private theorem poly_C_eq_monomial_zero {k : Type} [Field k] (a : k) :
    Polynomial.C a = Polynomial.monomial 0 a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one]

private theorem X_dvd_of_eval_zero {k : Type} [Field k] (p : Polynomial k)
    (hp : p.eval 0 = 0) : ∃ q : Polynomial k, p = Polynomial.X * q := by
  have haux : ∀ r : Polynomial k,
      ∃ q : Polynomial k, r - Polynomial.C (r.eval 0) = Polynomial.X * q := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ =>
      obtain ⟨q₁, hq₁⟩ := h₁
      obtain ⟨q₂, hq₂⟩ := h₂
      refine ⟨q₁ + q₂, ?_⟩
      rw [Polynomial.eval_add, map_add, mul_add, ← hq₁, ← hq₂]
      abel
    | monomial n a =>
      cases n with
      | zero =>
        refine ⟨0, ?_⟩
        rw [Polynomial.eval_monomial, pow_zero, mul_one, poly_C_eq_monomial_zero, sub_self, mul_zero]
      | succ m =>
        refine ⟨Polynomial.C a * Polynomial.X ^ m, ?_⟩
        rw [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero m), mul_zero, map_zero, sub_zero,
          ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']
        ring
  obtain ⟨q, hq⟩ := haux p
  rw [hp, map_zero, sub_zero] at hq
  exact ⟨q, hq⟩

private def NodeSubring (k : Type) [Field k] : Subring (Polynomial k × Polynomial k) where
  carrier := {p | p.1.eval 0 = p.2.eval 0}
  mul_mem' := fun {a b} ha hb => by
    change (a.1 * b.1).eval 0 = (a.2 * b.2).eval 0
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ha, hb]
  one_mem' := by
    change (1 : Polynomial k).eval 0 = (1 : Polynomial k).eval 0
    rfl
  add_mem' := fun {a b} ha hb => by
    change (a.1 + b.1).eval 0 = (a.2 + b.2).eval 0
    rw [Polynomial.eval_add, Polynomial.eval_add, ha, hb]
  zero_mem' := by
    change (0 : Polynomial k).eval 0 = (0 : Polynomial k).eval 0
    rfl
  neg_mem' := fun {a} ha => by
    change (-a.1).eval 0 = (-a.2).eval 0
    rw [Polynomial.eval_neg, Polynomial.eval_neg, ha]

private noncomputable def evalLeft (k : Type) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)

private noncomputable def evalRight (k : Type) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 0 else Polynomial.X)

private theorem evalLeft_C {k : Type} [Field k] (a : k) :
    evalLeft k (MvPolynomial.C a) = Polynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem evalRight_C {k : Type} [Field k] (a : k) :
    evalRight k (MvPolynomial.C a) = Polynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem evalLeft_X0 {k : Type} [Field k] :
    evalLeft k (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
  change MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
    (MvPolynomial.X 0) = Polynomial.X
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private theorem evalLeft_X1 {k : Type} [Field k] :
    evalLeft k (MvPolynomial.X (1 : Fin 2)) = 0 := by
  change MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
    (MvPolynomial.X 1) = 0
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private theorem evalRight_X0 {k : Type} [Field k] :
    evalRight k (MvPolynomial.X (0 : Fin 2)) = 0 := by
  change MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
    (MvPolynomial.X 0) = 0
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private theorem evalRight_X1 {k : Type} [Field k] :
    evalRight k (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
  change MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
    (MvPolynomial.X 1) = Polynomial.X
  rw [MvPolynomial.eval₂Hom_X']
  rfl

private theorem evalLeft_eval_zero_eq_evalRight {k : Type} [Field k]
    (f : MvPolynomial (Fin 2) k) :
    (evalLeft k f).eval 0 = (evalRight k f).eval 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [evalLeft_C, evalRight_C]
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval_add, Polynomial.eval_add, hp, hq]
  | mul_X p i _ =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [map_mul, map_mul, evalLeft_X0, evalRight_X0, mul_zero, Polynomial.eval_mul,
        Polynomial.eval_X, mul_zero, Polynomial.eval_zero]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change (evalLeft k (p * MvPolynomial.X (1 : Fin 2))).eval 0 =
        (evalRight k (p * MvPolynomial.X (1 : Fin 2))).eval 0
      rw [map_mul, map_mul, evalLeft_X1, evalRight_X1, mul_zero, Polynomial.eval_zero,
        Polynomial.eval_mul, Polynomial.eval_X, mul_zero]

private noncomputable def toNodeSubring (k : Type) [Field k] :
    NodalCurveRing k →+* NodeSubring k :=
  Ideal.Quotient.lift
    (Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
      Set (MvPolynomial (Fin 2) k)))
    { toFun := fun f => ⟨(evalLeft k f, evalRight k f), evalLeft_eval_zero_eq_evalRight f⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
      map_mul' := fun f g => Subtype.ext (Prod.ext (map_mul _ f g) (map_mul _ f g))
      map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
      map_add' := fun f g => Subtype.ext (Prod.ext (map_add _ f g) (map_add _ f g)) }
    (fun f hf => by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨g, rfl⟩ := hf
      apply Subtype.ext
      apply Prod.ext
      · change evalLeft k (MvPolynomial.X 0 * MvPolynomial.X 1 * g) = 0
        rw [map_mul, map_mul, evalLeft_X1, mul_zero, zero_mul]
      · change evalRight k (MvPolynomial.X 0 * MvPolynomial.X 1 * g) = 0
        rw [map_mul, map_mul, evalRight_X0, zero_mul, zero_mul])

private noncomputable def embedLeft (k : Type) [Field k] :
    Polynomial k →+* NodalCurveRing k :=
  Polynomial.eval₂RingHom
    ((Ideal.Quotient.mk _).comp MvPolynomial.C)
    (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)))

private noncomputable def embedRight (k : Type) [Field k] :
    Polynomial k →+* NodalCurveRing k :=
  Polynomial.eval₂RingHom
    ((Ideal.Quotient.mk _).comp MvPolynomial.C)
    (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)))

private theorem embedLeft_monomial {k : Type} [Field k] (n : ℕ) (a : k) :
    embedLeft k (Polynomial.monomial n a) =
      Ideal.Quotient.mk _ (MvPolynomial.C a) *
      (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) ^ n :=
  Polynomial.eval₂_monomial _ _

private theorem embedRight_monomial {k : Type} [Field k] (n : ℕ) (a : k) :
    embedRight k (Polynomial.monomial n a) =
      Ideal.Quotient.mk _ (MvPolynomial.C a) *
      (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) ^ n :=
  Polynomial.eval₂_monomial _ _

private theorem embedLeft_C {k : Type} [Field k] (a : k) :
    embedLeft k (Polynomial.C a) = Ideal.Quotient.mk _ (MvPolynomial.C a) :=
  Polynomial.eval₂_C _ _

private theorem embedRight_C {k : Type} [Field k] (a : k) :
    embedRight k (Polynomial.C a) = Ideal.Quotient.mk _ (MvPolynomial.C a) :=
  Polynomial.eval₂_C _ _

private theorem embedLeft_X {k : Type} [Field k] :
    embedLeft k Polynomial.X = Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)) :=
  Polynomial.eval₂_X _ _

private theorem embedRight_X {k : Type} [Field k] :
    embedRight k Polynomial.X = Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)) :=
  Polynomial.eval₂_X _ _

private theorem nodal_xy_eq_zero {k : Type} [Field k] :
    Ideal.Quotient.mk
      (Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
        Set (MvPolynomial (Fin 2) k)))
      (MvPolynomial.X (0 : Fin 2)) *
    Ideal.Quotient.mk
      (Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
        Set (MvPolynomial (Fin 2) k)))
      (MvPolynomial.X (1 : Fin 2)) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private theorem toNodeSubring_mk {k : Type} [Field k] (f : MvPolynomial (Fin 2) k) :
    (toNodeSubring k (Ideal.Quotient.mk _ f)).1 = (evalLeft k f, evalRight k f) :=
  rfl

private theorem toNodeSubring_embedLeft {k : Type} [Field k] (p : Polynomial k) :
    (toNodeSubring k (embedLeft k p)).1 = (p, Polynomial.C (p.eval 0)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Subring.coe_add, hp, hq, Prod.mk_add_mk, Polynomial.eval_add, map_add]
  | monomial n a =>
    rw [embedLeft_monomial, map_mul, map_pow]
    cases n with
    | zero =>
      apply Prod.ext
      · change evalLeft k (MvPolynomial.C a) * (evalLeft k (MvPolynomial.X 0)) ^ 0 =
          Polynomial.monomial 0 a
        rw [pow_zero, mul_one, evalLeft_C, poly_C_eq_monomial_zero]
      · change evalRight k (MvPolynomial.C a) * (evalRight k (MvPolynomial.X 0)) ^ 0 =
          Polynomial.C ((Polynomial.monomial 0 a).eval 0)
        rw [pow_zero, mul_one, evalRight_C, Polynomial.eval_monomial, pow_zero, mul_one]
    | succ m =>
      apply Prod.ext
      · change evalLeft k (MvPolynomial.C a) * (evalLeft k (MvPolynomial.X 0)) ^ (m + 1) =
          Polynomial.monomial (m + 1) a
        rw [evalLeft_C, evalLeft_X0, Polynomial.C_mul_X_pow_eq_monomial]
      · change evalRight k (MvPolynomial.C a) * (evalRight k (MvPolynomial.X 0)) ^ (m + 1) =
          Polynomial.C ((Polynomial.monomial (m + 1) a).eval 0)
        rw [evalRight_C, evalRight_X0, zero_pow (Nat.succ_ne_zero m), mul_zero,
          Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero m), mul_zero, map_zero]

private theorem toNodeSubring_embedRight {k : Type} [Field k] (p : Polynomial k) :
    (toNodeSubring k (embedRight k p)).1 = (Polynomial.C (p.eval 0), p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Subring.coe_add, hp, hq, Prod.mk_add_mk, Polynomial.eval_add, map_add]
  | monomial n a =>
    rw [embedRight_monomial, map_mul, map_pow]
    cases n with
    | zero =>
      apply Prod.ext
      · change evalLeft k (MvPolynomial.C a) * (evalLeft k (MvPolynomial.X 1)) ^ 0 =
          Polynomial.C ((Polynomial.monomial 0 a).eval 0)
        rw [pow_zero, mul_one, evalLeft_C, Polynomial.eval_monomial, pow_zero, mul_one]
      · change evalRight k (MvPolynomial.C a) * (evalRight k (MvPolynomial.X 1)) ^ 0 =
          Polynomial.monomial 0 a
        rw [pow_zero, mul_one, evalRight_C, poly_C_eq_monomial_zero]
    | succ m =>
      apply Prod.ext
      · change evalLeft k (MvPolynomial.C a) * (evalLeft k (MvPolynomial.X 1)) ^ (m + 1) =
          Polynomial.C ((Polynomial.monomial (m + 1) a).eval 0)
        rw [evalLeft_C, evalLeft_X1, zero_pow (Nat.succ_ne_zero m), mul_zero,
          Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero m), mul_zero, map_zero]
      · change evalRight k (MvPolynomial.C a) * (evalRight k (MvPolynomial.X 1)) ^ (m + 1) =
          Polynomial.monomial (m + 1) a
        rw [evalRight_C, evalRight_X1, Polynomial.C_mul_X_pow_eq_monomial]

private theorem embedRight_sub_const_mul_x {k : Type} [Field k] (p : Polynomial k) :
    (embedRight k p -
      Ideal.Quotient.mk _ (MvPolynomial.C (p.eval 0))) *
      Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : embedRight k (p + q) -
        Ideal.Quotient.mk _ (MvPolynomial.C ((p + q).eval 0)) =
        (embedRight k p - Ideal.Quotient.mk _ (MvPolynomial.C (p.eval 0))) +
        (embedRight k q - Ideal.Quotient.mk _ (MvPolynomial.C (q.eval 0))) := by
      rw [map_add, Polynomial.eval_add, map_add, map_add]
      abel
    rw [h1, add_mul, hp, hq, add_zero]
  | monomial n a =>
    rw [embedRight_monomial]
    cases n with
    | zero =>
      rw [pow_zero, mul_one, Polynomial.eval_monomial, pow_zero, mul_one, sub_self, zero_mul]
    | succ m =>
      have hev : (Polynomial.monomial (m + 1) a).eval 0 = 0 := by
        rw [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero m), mul_zero]
      have hxy : (Ideal.Quotient.mk
          (Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
            Set (MvPolynomial (Fin 2) k)))
          (MvPolynomial.X (1 : Fin 2))) *
        Ideal.Quotient.mk
          (Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
            Set (MvPolynomial (Fin 2) k)))
          (MvPolynomial.X (0 : Fin 2)) = 0 :=
        (mul_comm _ _).trans nodal_xy_eq_zero
      rw [hev, map_zero, map_zero, sub_zero, pow_succ]
      calc (Ideal.Quotient.mk _ (MvPolynomial.C a) *
              ((Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) ^ m *
                Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)))) *
            Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))
          = Ideal.Quotient.mk _ (MvPolynomial.C a) *
              ((Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) ^ m *
                (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)) *
                  Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)))) := by
            simp only [mul_assoc]
        _ = 0 := by
            rw [hxy, mul_zero, mul_zero]

private theorem embedLeft_sub_const_mul_y {k : Type} [Field k] (p : Polynomial k) :
    (embedLeft k p -
      Ideal.Quotient.mk _ (MvPolynomial.C (p.eval 0))) *
      Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 : embedLeft k (p + q) -
        Ideal.Quotient.mk _ (MvPolynomial.C ((p + q).eval 0)) =
        (embedLeft k p - Ideal.Quotient.mk _ (MvPolynomial.C (p.eval 0))) +
        (embedLeft k q - Ideal.Quotient.mk _ (MvPolynomial.C (q.eval 0))) := by
      rw [map_add, Polynomial.eval_add, map_add, map_add]
      abel
    rw [h1, add_mul, hp, hq, add_zero]
  | monomial n a =>
    rw [embedLeft_monomial]
    cases n with
    | zero =>
      rw [pow_zero, mul_one, Polynomial.eval_monomial, pow_zero, mul_one, sub_self, zero_mul]
    | succ m =>
      have hev : (Polynomial.monomial (m + 1) a).eval 0 = 0 := by
        rw [Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero m), mul_zero]
      rw [hev, map_zero, map_zero, sub_zero, pow_succ]
      calc (Ideal.Quotient.mk _ (MvPolynomial.C a) *
              ((Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) ^ m *
                Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)))) *
            Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))
          = Ideal.Quotient.mk _ (MvPolynomial.C a) *
              ((Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) ^ m *
                (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)) *
                  Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)))) := by
            simp only [mul_assoc]
        _ = 0 := by
            rw [nodal_xy_eq_zero, mul_zero, mul_zero]

private theorem mk_eq_embedLeft_add_embedRight_sub_const {k : Type} [Field k]
    (f : MvPolynomial (Fin 2) k) :
    Ideal.Quotient.mk
      (Ideal.span ({MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2)} :
        Set (MvPolynomial (Fin 2) k))) f =
      embedLeft k (evalLeft k f) + embedRight k (evalRight k f) -
        Ideal.Quotient.mk _ (MvPolynomial.C ((evalLeft k f).eval 0)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [evalLeft_C, evalRight_C, Polynomial.eval_C, embedLeft_C, embedRight_C, add_sub_cancel_right]
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add, map_add, map_add, map_add, Polynomial.eval_add, map_add, map_add]
    abel
  | mul_X p i hp =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have h0 : evalLeft k (p * MvPolynomial.X 0) = evalLeft k p * Polynomial.X := by
        rw [map_mul, evalLeft_X0]
      have h1 : evalRight k (p * MvPolynomial.X 0) = 0 := by
        rw [map_mul, evalRight_X0, mul_zero]
      rw [h0, h1, map_mul, hp, map_mul, embedLeft_X, map_zero, Polynomial.eval_mul,
        Polynomial.eval_X, mul_zero, map_zero, map_zero, add_zero, sub_zero]
      have heq := evalLeft_eval_zero_eq_evalRight p
      rw [heq, add_sub_assoc, add_mul, embedRight_sub_const_mul_x, add_zero]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change Ideal.Quotient.mk _ (p * MvPolynomial.X (1 : Fin 2)) =
        embedLeft k (evalLeft k (p * MvPolynomial.X (1 : Fin 2))) +
        embedRight k (evalRight k (p * MvPolynomial.X (1 : Fin 2))) -
        Ideal.Quotient.mk _ (MvPolynomial.C ((evalLeft k (p * MvPolynomial.X (1 : Fin 2))).eval 0))
      have h0 : evalLeft k (p * MvPolynomial.X 1) = 0 := by
        rw [map_mul, evalLeft_X1, mul_zero]
      have h1 : evalRight k (p * MvPolynomial.X 1) = evalRight k p * Polynomial.X := by
        rw [map_mul, evalRight_X1]
      rw [h0, h1, map_mul, hp, map_mul, embedRight_X, map_zero, Polynomial.eval_zero, map_zero,
        map_zero, zero_add, sub_zero]
      have hre : embedLeft k (evalLeft k p) + embedRight k (evalRight k p) -
          Ideal.Quotient.mk _ (MvPolynomial.C ((evalLeft k p).eval 0)) =
          embedRight k (evalRight k p) +
          (embedLeft k (evalLeft k p) -
            Ideal.Quotient.mk _ (MvPolynomial.C ((evalLeft k p).eval 0))) := by
        abel
      rw [hre, add_mul, embedLeft_sub_const_mul_y, add_zero]

private noncomputable def nodalEquiv (k : Type) [Field k] :
    NodalCurveRing k ≃+* NodeSubring k :=
  RingEquiv.ofBijective (toNodeSubring k)
    ⟨by
      intro a b hab
      refine Quotient.inductionOn₂' a b (fun f g hfg => ?_) hab
      have hL : evalLeft k f = evalLeft k g := congrArg (fun z => z.1.1) hfg
      have hR : evalRight k f = evalRight k g := congrArg (fun z => z.1.2) hfg
      change Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ g
      rw [mk_eq_embedLeft_add_embedRight_sub_const f,
        mk_eq_embedLeft_add_embedRight_sub_const g, hL, hR],
    by
      rintro ⟨⟨p₁, p₂⟩, hp⟩
      refine ⟨embedLeft k p₁ + embedRight k p₂ -
        Ideal.Quotient.mk _ (MvPolynomial.C (p₁.eval 0)), ?_⟩
      apply Subtype.ext
      rw [map_sub, map_add, AddSubgroupClass.coe_sub, Subring.coe_add,
        toNodeSubring_embedLeft, toNodeSubring_embedRight, toNodeSubring_mk,
        evalLeft_C, evalRight_C]
      apply Prod.ext
      · change p₁ + Polynomial.C (p₂.eval 0) - Polynomial.C (p₁.eval 0) = p₁
        have hpeq : p₁.eval 0 = p₂.eval 0 := hp
        rw [← hpeq, add_sub_cancel_right]
      · change Polynomial.C (p₁.eval 0) + p₂ - Polynomial.C (p₁.eval 0) = p₂
        rw [add_sub_cancel_left]⟩

private noncomputable def projLeft (k : Type) [Field k] :
    NodalCurveRing k →+* Polynomial k :=
  (RingHom.fst (Polynomial k) (Polynomial k)).comp
    ((NodeSubring k).subtype.comp (nodalEquiv k).toRingHom)

private noncomputable def projRight (k : Type) [Field k] :
    NodalCurveRing k →+* Polynomial k :=
  (RingHom.snd (Polynomial k) (Polynomial k)).comp
    ((NodeSubring k).subtype.comp (nodalEquiv k).toRingHom)

private theorem projLeft_eval_zero_eq_projRight {k : Type} [Field k] (r : NodalCurveRing k) :
    (projLeft k r).eval 0 = (projRight k r).eval 0 :=
  (nodalEquiv k r).2

private theorem nodal_ext {k : Type} [Field k] {a b : NodalCurveRing k}
    (h1 : projLeft k a = projLeft k b) (h2 : projRight k a = projRight k b) : a = b :=
  (nodalEquiv k).injective (Subtype.ext (Prod.ext h1 h2))

private theorem projLeft_x {k : Type} [Field k] :
    projLeft k (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) = Polynomial.X :=
  evalLeft_X0

private theorem projRight_x {k : Type} [Field k] :
    projRight k (Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))) = 0 :=
  evalRight_X0

private theorem projLeft_y {k : Type} [Field k] :
    projLeft k (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) = 0 :=
  evalLeft_X1

private theorem projRight_y {k : Type} [Field k] :
    projRight k (Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))) = Polynomial.X :=
  evalRight_X1

private theorem projLeft_symm {k : Type} [Field k] (p : NodeSubring k) :
    projLeft k ((nodalEquiv k).symm p) = p.1.1 := by
  change ((nodalEquiv k) ((nodalEquiv k).symm p)).1.1 = p.1.1
  rw [RingEquiv.apply_symm_apply]

private theorem projRight_symm {k : Type} [Field k] (p : NodeSubring k) :
    projRight k ((nodalEquiv k).symm p) = p.1.2 := by
  change ((nodalEquiv k) ((nodalEquiv k).symm p)).1.2 = p.1.2
  rw [RingEquiv.apply_symm_apply]

/-! ### Part 4: Properties of `NodalCurveRing k` and non-existence of finite projective resolution -/

private theorem nodal_isReduced (k : Type) [Field k] : IsReduced (NodalCurveRing k) := by
  refine ⟨fun r ⟨n, hn⟩ => ?_⟩
  have h1 : (projLeft k r) ^ n = 0 := by
    rw [← map_pow, hn, map_zero]
  have h2 : (projRight k r) ^ n = 0 := by
    rw [← map_pow, hn, map_zero]
  exact nodal_ext
    (by rw [map_zero]; exact eq_zero_of_pow_eq_zero h1)
    (by rw [map_zero]; exact eq_zero_of_pow_eq_zero h2)

private theorem nodal_reducible (k : Type) [Field k] :
    ∃ p q : Ideal (NodalCurveRing k), p.IsPrime ∧ q.IsPrime ∧ p ≠ q ∧ p ⊓ q = ⊥ := by
  refine ⟨RingHom.ker (projLeft k), RingHom.ker (projRight k),
    RingHom.ker_isPrime (projLeft k), RingHom.ker_isPrime (projRight k), ?_, ?_⟩
  · intro heq
    let x : NodalCurveRing k := Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))
    have hx₂ : x ∈ RingHom.ker (projRight k) := projRight_x
    rw [← heq] at hx₂
    have hx₁ : projLeft k x = 0 := hx₂
    rw [projLeft_x] at hx₁
    exact Polynomial.X_ne_zero hx₁
  · ext r
    simp only [Submodule.mem_inf, RingHom.mem_ker, Submodule.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      exact nodal_ext (by rw [h1, map_zero]) (by rw [h2, map_zero])
    · rintro rfl
      exact ⟨map_zero _, map_zero _⟩

private theorem nodal_connected (k : Type) [Field k] :
    ∀ e : NodalCurveRing k, e * e = e → e = 0 ∨ e = 1 := by
  intro u hu
  have h1 : projLeft k u * projLeft k u = projLeft k u := by
    rw [← map_mul, hu]
  have h2 : projRight k u * projRight k u = projRight k u := by
    rw [← map_mul, hu]
  have h1' : projLeft k u = 0 ∨ projLeft k u = 1 := by
    have hfac : projLeft k u * (projLeft k u - 1) = 0 := by
      rw [mul_sub, mul_one, h1, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h2' : projRight k u = 0 ∨ projRight k u = 1 := by
    have hfac : projRight k u * (projRight k u - 1) = 0 := by
      rw [mul_sub, mul_one, h2, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hmatch := projLeft_eval_zero_eq_projRight u
  rcases h1' with hp1 | hp1 <;> rcases h2' with hp2 | hp2
  · left
    exact nodal_ext (by rw [hp1, map_zero]) (by rw [hp2, map_zero])
  · exfalso
    rw [hp1, hp2, Polynomial.eval_zero, Polynomial.eval_one] at hmatch
    exact zero_ne_one hmatch
  · exfalso
    rw [hp1, hp2, Polynomial.eval_one, Polynomial.eval_zero] at hmatch
    exact one_ne_zero hmatch
  · right
    exact nodal_ext (by rw [hp1, map_one]) (by rw [hp2, map_one])

private theorem mem_nodalMaximalIdeal_iff {k : Type} [Field k] (r : NodalCurveRing k) :
    r ∈ nodalMaximalIdeal k ↔ (projLeft k r).eval 0 = 0 := by
  let x : NodalCurveRing k := Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))
  let y : NodalCurveRing k := Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))
  let ev0 : NodalCurveRing k →+* k := (Polynomial.evalRingHom (0 : k)).comp (projLeft k)
  constructor
  · intro hr
    have hle : nodalMaximalIdeal k ≤ RingHom.ker ev0 := by
      rw [nodalMaximalIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · change (projLeft k x).eval 0 = 0
        rw [projLeft_x, Polynomial.eval_X]
      · change (projLeft k y).eval 0 = 0
        rw [projLeft_y, Polynomial.eval_zero]
    exact hle hr
  · intro hr
    have hr2 : (projRight k r).eval 0 = 0 := by
      rw [← projLeft_eval_zero_eq_projRight r, hr]
    obtain ⟨q₁, hq₁⟩ := X_dvd_of_eval_zero (projLeft k r) hr
    obtain ⟨q₂, hq₂⟩ := X_dvd_of_eval_zero (projRight k r) hr2
    let a : NodalCurveRing k :=
      (nodalEquiv k).symm ⟨(q₁, Polynomial.C (q₁.eval 0)), by
        change q₁.eval 0 = (Polynomial.C (q₁.eval 0)).eval 0
        rw [Polynomial.eval_C]⟩
    let b : NodalCurveRing k :=
      (nodalEquiv k).symm ⟨(Polynomial.C (q₂.eval 0), q₂), by
        change (Polynomial.C (q₂.eval 0)).eval 0 = q₂.eval 0
        rw [Polynomial.eval_C]⟩
    have hrx : r = a * x + b * y := by
      apply nodal_ext
      · rw [map_add, map_mul, map_mul, projLeft_symm, projLeft_symm, projLeft_x, projLeft_y,
          mul_zero, add_zero]
        exact hq₁.trans (mul_comm _ _)
      · rw [map_add, map_mul, map_mul, projRight_symm, projRight_symm, projRight_x, projRight_y,
          mul_zero, zero_add]
        exact hq₂.trans (mul_comm _ _)
    rw [hrx]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ b (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private noncomputable def nodalMaximalMap (k : Type) [Field k] :
    (NodalCurveRing k × NodalCurveRing k) →ₗ[NodalCurveRing k] nodalMaximalIdeal k :=
  let x : NodalCurveRing k := Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))
  let y : NodalCurveRing k := Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))
  have hx_mem : x ∈ nodalMaximalIdeal k := Ideal.subset_span (Set.mem_insert _ _)
  have hy_mem : y ∈ nodalMaximalIdeal k := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  { toFun := fun p => ⟨p.1 * x + p.2 * y,
      Ideal.add_mem _ (Ideal.mul_mem_left _ p.1 hx_mem) (Ideal.mul_mem_left _ p.2 hy_mem)⟩
    map_add' := fun p q => by
      apply Subtype.ext
      change (p.1 + q.1) * x + (p.2 + q.2) * y = (p.1 * x + p.2 * y) + (q.1 * x + q.2 * y)
      ring
    map_smul' := fun r p => by
      apply Subtype.ext
      change (r * p.1) * x + (r * p.2) * y = r * (p.1 * x + p.2 * y)
      ring }

private theorem nodalMaximalMap_surjective (k : Type) [Field k] :
    Function.Surjective (nodalMaximalMap k) := by
  rintro ⟨r, hr⟩
  rw [mem_nodalMaximalIdeal_iff] at hr
  have hr2 : (projRight k r).eval 0 = 0 := by
    rw [← projLeft_eval_zero_eq_projRight r, hr]
  obtain ⟨q₁, hq₁⟩ := X_dvd_of_eval_zero (projLeft k r) hr
  obtain ⟨q₂, hq₂⟩ := X_dvd_of_eval_zero (projRight k r) hr2
  let a : NodalCurveRing k :=
    (nodalEquiv k).symm ⟨(q₁, Polynomial.C (q₁.eval 0)), by
      change q₁.eval 0 = (Polynomial.C (q₁.eval 0)).eval 0
      rw [Polynomial.eval_C]⟩
  let b : NodalCurveRing k :=
    (nodalEquiv k).symm ⟨(Polynomial.C (q₂.eval 0), q₂), by
      change (Polynomial.C (q₂.eval 0)).eval 0 = q₂.eval 0
      rw [Polynomial.eval_C]⟩
  refine ⟨(a, b), Subtype.ext ?_⟩
  apply nodal_ext
  · change projLeft k (a * Ideal.Quotient.mk _ (MvPolynomial.X 0) +
      b * Ideal.Quotient.mk _ (MvPolynomial.X 1)) = projLeft k r
    rw [map_add, map_mul, map_mul, projLeft_symm, projLeft_symm, projLeft_x, projLeft_y,
      mul_zero, add_zero]
    exact (mul_comm _ _).trans hq₁.symm
  · change projRight k (a * Ideal.Quotient.mk _ (MvPolynomial.X 0) +
      b * Ideal.Quotient.mk _ (MvPolynomial.X 1)) = projRight k r
    rw [map_add, map_mul, map_mul, projRight_symm, projRight_symm, projRight_x, projRight_y,
      mul_zero, zero_add]
    exact (mul_comm _ _).trans hq₂.symm

private theorem nodal_not_projective_residue (k : Type) [Field k] :
    ¬ Module.Projective (NodalCurveRing k) (NodalCurveRing k ⧸ nodalMaximalIdeal k) := by
  intro hproj
  let R := NodalCurveRing k
  let m := nodalMaximalIdeal k
  let q : R →ₗ[R] R ⧸ m := (Ideal.Quotient.mkₐ R m).toLinearMap
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective q
    (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective)
  let u : R := s (Ideal.Quotient.mk m 1)
  let x : R := Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))
  let y : R := Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))
  have hx_mem : x ∈ m := Ideal.subset_span (Set.mem_insert _ _)
  have hy_mem : y ∈ m := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hxu : x * u = 0 := by
    have : x • u = s (x • Ideal.Quotient.mk m 1) := (map_smul s x _).symm
    rw [smul_eq_mul] at this
    rw [this]
    have hx0 : x • Ideal.Quotient.mk m 1 = 0 := by
      change Ideal.Quotient.mk m (x * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact hx_mem
    rw [hx0, map_zero]
  have hyu : y * u = 0 := by
    have : y • u = s (y • Ideal.Quotient.mk m 1) := (map_smul s y _).symm
    rw [smul_eq_mul] at this
    rw [this]
    have hy0 : y • Ideal.Quotient.mk m 1 = 0 := by
      change Ideal.Quotient.mk m (y * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact hy_mem
    rw [hy0, map_zero]
  have hu1 : projLeft k u = 0 := by
    have hmul : projLeft k x * projLeft k u = 0 := by
      rw [← map_mul, hxu, map_zero]
    rw [projLeft_x] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
  have hu2 : projRight k u = 0 := by
    have hmul : projRight k y * projRight k u = 0 := by
      rw [← map_mul, hyu, map_zero]
    rw [projRight_y] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left Polynomial.X_ne_zero
  have hu0 : u = 0 := nodal_ext (by rw [hu1, map_zero]) (by rw [hu2, map_zero])
  have h1 : Ideal.Quotient.mk m u = Ideal.Quotient.mk m 1 :=
    LinearMap.congr_fun hs (Ideal.Quotient.mk m 1)
  rw [hu0, map_zero] at h1
  have h1m : (1 : R) ∈ m := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact h1.symm
  rw [mem_nodalMaximalIdeal_iff, map_one, Polynomial.eval_one] at h1m
  exact one_ne_zero h1m

private theorem nodal_not_projective_maximalIdeal (k : Type) [Field k] :
    ¬ Module.Projective (NodalCurveRing k) (nodalMaximalIdeal k) := by
  intro hproj
  let R := NodalCurveRing k
  let m := nodalMaximalIdeal k
  let x : R := Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2))
  let y : R := Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2))
  have hx_mem : x ∈ m := Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (nodalMaximalMap k)
    (LinearMap.range_eq_top.mpr (nodalMaximalMap_surjective k))
  let p := s ⟨x, hx_mem⟩
  have hp_eq : p.1 * x + p.2 * y = x := congrArg Subtype.val (LinearMap.congr_fun hs ⟨x, hx_mem⟩)
  have hp_ann : y • p = 0 := by
    have : y • p = s (y • ⟨x, hx_mem⟩) := (map_smul s y _).symm
    rw [this]
    have hyx : y • (⟨x, hx_mem⟩ : m) = 0 := by
      apply Subtype.ext
      change y * x = 0
      rw [mul_comm]
      exact nodal_xy_eq_zero
    rw [hyx, map_zero]
  have hp1_left : projLeft k p.1 = 1 := by
    have h : projLeft k p.1 * projLeft k x + projLeft k p.2 * projLeft k y = projLeft k x := by
      rw [← map_mul, ← map_mul, ← map_add, hp_eq]
    rw [projLeft_x, projLeft_y, mul_zero, add_zero] at h
    have hfac : (projLeft k p.1 - 1) * Polynomial.X = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right Polynomial.X_ne_zero)
  have hp1_right : projRight k p.1 = 0 := by
    have h : y * p.1 = 0 := congrArg Prod.fst hp_ann
    have h' : projRight k y * projRight k p.1 = 0 := by
      rw [← map_mul, h, map_zero]
    rw [projRight_y] at h'
    exact (mul_eq_zero.mp h').resolve_left Polynomial.X_ne_zero
  have hmatch := projLeft_eval_zero_eq_projRight p.1
  rw [hp1_left, hp1_right, Polynomial.eval_one, Polynomial.eval_zero] at hmatch
  exact one_ne_zero hmatch

private theorem nodal_not_hasFiniteProjectiveResolution (k : Type) [Field k] :
    ¬ HasFiniteProjectiveResolution (NodalCurveRing k)
        (NodalCurveRing k ⧸ nodalMaximalIdeal k) := by
  rintro ⟨n, P, hA, hM, hP, aug, d, hsurj, h0, hd, hsub⟩
  have hres : HasProjResLe (NodalCurveRing k) (NodalCurveRing k ⧸ nodalMaximalIdeal k) n :=
    ⟨P, hA, hM, hP, aug, d, hsurj, h0, hd, hsub⟩
  cases n with
  | zero =>
    exact nodal_not_projective_residue k (hasProjResLe_zero_projective hres)
  | succ n' =>
    let R := NodalCurveRing k
    let m := nodalMaximalIdeal k
    obtain ⟨P₀, _, _, _, aug₀, hsurj₀, hK⟩ := hasProjResLe_ker_of_succ hres
    let q : R →ₗ[R] R ⧸ m := (Ideal.Quotient.mkₐ R m).toLinearMap
    obtain ⟨eS⟩ := schanuel_lemma q aug₀ Ideal.Quotient.mk_surjective hsurj₀
    have hkerq : LinearMap.ker q = m := by
      ext r
      exact Ideal.Quotient.eq_zero_iff_mem
    let em : LinearMap.ker q ≃ₗ[R] m := LinearEquiv.ofEq (LinearMap.ker q) m hkerq
    let eComb : (LinearMap.ker aug₀ × R) ≃ₗ[R] (m × P₀) :=
      eS.symm.trans (em.prodCongr (LinearEquiv.refl R P₀))
    have hmP : HasProjResLe R (m × P₀) n' :=
      hasProjResLe_of_equiv eComb (hasProjResLe_prod_proj hK)
    have hkerπ_mem : ∀ p : LinearMap.ker (nodalMaximalMap k),
        projLeft k p.1.1 = 0 ∧ projRight k p.1.2 = 0 := by
      intro p
      have hp : p.1.1 * Ideal.Quotient.mk _ (MvPolynomial.X (0 : Fin 2)) +
          p.1.2 * Ideal.Quotient.mk _ (MvPolynomial.X (1 : Fin 2)) = 0 :=
        congrArg Subtype.val p.2
      have h1 : projLeft k p.1.1 * Polynomial.X = 0 := by
        have h := congrArg (projLeft k) hp
        rw [map_add, map_mul, map_mul, map_zero, projLeft_x, projLeft_y, mul_zero, add_zero] at h
        exact h
      have h2 : projRight k p.1.2 * Polynomial.X = 0 := by
        have h := congrArg (projRight k) hp
        rw [map_add, map_mul, map_mul, map_zero, projRight_x, projRight_y, mul_zero, zero_add] at h
        exact h
      exact ⟨(mul_eq_zero.mp h1).resolve_right Polynomial.X_ne_zero,
        (mul_eq_zero.mp h2).resolve_right Polynomial.X_ne_zero⟩
    let eKerπ : LinearMap.ker (nodalMaximalMap k) ≃ₗ[R] m :=
      { toFun := fun p => ⟨p.1.1 + p.1.2, by
          rw [mem_nodalMaximalIdeal_iff, map_add, Polynomial.eval_add]
          have ⟨h1, h2⟩ := hkerπ_mem p
          have h2' : (projLeft k p.1.2).eval 0 = 0 := by
            rw [projLeft_eval_zero_eq_projRight, h2, Polynomial.eval_zero]
          rw [h1, Polynomial.eval_zero, h2', add_zero]⟩
        invFun := fun z =>
          let a : R := (nodalEquiv k).symm ⟨(0, projRight k z.1), by
            change (0 : Polynomial k).eval 0 = (projRight k z.1).eval 0
            have hz1 : (projLeft k z.1).eval 0 = 0 := (mem_nodalMaximalIdeal_iff z.1).mp z.2
            rw [Polynomial.eval_zero, ← projLeft_eval_zero_eq_projRight, hz1]⟩
          let b : R := (nodalEquiv k).symm ⟨(projLeft k z.1, 0), by
            change (projLeft k z.1).eval 0 = (0 : Polynomial k).eval 0
            have hz1 : (projLeft k z.1).eval 0 = 0 := (mem_nodalMaximalIdeal_iff z.1).mp z.2
            rw [Polynomial.eval_zero, hz1]⟩
          ⟨(a, b), by
            apply Subtype.ext
            apply nodal_ext
            · change projLeft k (a * Ideal.Quotient.mk _ (MvPolynomial.X 0) +
                b * Ideal.Quotient.mk _ (MvPolynomial.X 1)) = projLeft k 0
              rw [map_add, map_mul, map_mul, map_zero, projLeft_symm, projLeft_symm,
                projLeft_x, projLeft_y, zero_mul, mul_zero, add_zero]
            · change projRight k (a * Ideal.Quotient.mk _ (MvPolynomial.X 0) +
                b * Ideal.Quotient.mk _ (MvPolynomial.X 1)) = projRight k 0
              rw [map_add, map_mul, map_mul, map_zero, projRight_symm, projRight_symm,
                projRight_x, projRight_y, mul_zero, zero_mul, add_zero]⟩
        left_inv := fun p => by
          have ⟨h1, h2⟩ := hkerπ_mem p
          apply Subtype.ext
          apply Prod.ext
          · apply nodal_ext
            · rw [projLeft_symm]
              exact h1.symm
            · rw [projRight_symm]
              change projRight k (p.1.1 + p.1.2) = projRight k p.1.1
              rw [map_add, h2, add_zero]
          · apply nodal_ext
            · rw [projLeft_symm]
              change projLeft k (p.1.1 + p.1.2) = projLeft k p.1.2
              rw [map_add, h1, zero_add]
            · rw [projRight_symm]
              exact h2.symm
        right_inv := fun z => by
          apply Subtype.ext
          apply nodal_ext
          · change projLeft k ((nodalEquiv k).symm _ + (nodalEquiv k).symm _) = projLeft k z.1
            rw [map_add, projLeft_symm, projLeft_symm]
            exact zero_add _
          · change projRight k ((nodalEquiv k).symm _ + (nodalEquiv k).symm _) = projRight k z.1
            rw [map_add, projRight_symm, projRight_symm]
            exact add_zero _
        map_add' := fun p q => by
          apply Subtype.ext
          change (p.1.1 + q.1.1) + (p.1.2 + q.1.2) = (p.1.1 + p.1.2) + (q.1.1 + q.1.2)
          abel
        map_smul' := fun r p => by
          apply Subtype.ext
          change r * p.1.1 + r * p.1.2 = r * (p.1.1 + p.1.2)
          ring }
    have hm_proj : Module.Projective R m :=
      projective_of_self_syzygy (nodalMaximalMap k) (nodalMaximalMap_surjective k) ⟨eKerπ⟩ n' P₀ hmP
    exact nodal_not_projective_maximalIdeal k hm_proj

end OMA.P_mo_181734

theorem OMA.solution : type_of% @OMA.S_mo_181734.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ _ M _ _ _
    exact OMA.P_mo_181734.pid_hasFiniteLocallyFreeResolution R M
  · intro k _
    refine ⟨OMA.P_mo_181734.nodal_isReduced k,
      OMA.P_mo_181734.nodal_reducible k,
      OMA.P_mo_181734.nodal_connected k,
      ?_,
      OMA.P_mo_181734.nodal_not_hasFiniteProjectiveResolution k⟩
    exact Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ (OMA.S_mo_181734.NodalCurveRing k)
        (OMA.S_mo_181734.nodalMaximalIdeal k)).toLinearMap
      Ideal.Quotient.mk_surjective
