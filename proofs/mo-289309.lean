import OMAStatements.S_mo_289309
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proof for MathOverflow #289309: Double Dual of the Simple Module in Local Artin Algebras

We prove all four parts of `OMA.S_mo_289309.main`:
1. An explicit 6-dimensional local Artin `ℚ`-algebra `ExAlg` (corresponding to
   `ℚ⟨x, z⟩ / (x², z² - zx, zxz)`) which is neither left nor right self-injective, yet whose
   unique simple left module `S` has an indecomposable 4-dimensional double dual `S** ≅ ExAlg · z`.
2. Universal isomorphisms `S* ≃ₗ[Aᵐᵒᵖ] r_A(J)` and `S** ≃ₗ[A] Hom_{Aᵐᵒᵖ}(r_A(J), A)` for every
   local ring `A`.
3. Direct-sum-of-ideals theorem: whenever `r_A(J) ≃ₗ[Aᵐᵒᵖ] ∏ i, y_i A`, we have
   `S** ≃ₗ[A] ∏ i, l_A(r_A(y_i))`.
4. Semisimple-right-socle case: whenever `r_A(J) ≃ₗ[Aᵐᵒᵖ] (Fin t → A / J_R)`, we have
   `S** ≃ₗ[A] (Fin t → l_A(J))`, which is decomposable whenever `2 ≤ t` and `l_A(J)` is nontrivial.
-/

namespace OMA.S_mo_289309

section GeneralTheory

variable (A : Type) [Ring A] [IsLocalRing A]

/-- The quotient `SimpleLeftModule A = A ⧸ nonunitsIdeal A` is a simple left `A`-module. -/
private lemma simpleLeftModule_isSimple : IsSimpleModule A (SimpleLeftModule A) :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have hmem : (Submodule.Quotient.mk (1 : A) : SimpleLeftModule A) ∈
          (⊥ : Submodule A (SimpleLeftModule A)) := by
        rw [h]
        trivial
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
      exact hmem isUnit_one⟩
    eq_bot_or_eq_top := fun N => by
      by_cases hN : N = ⊥
      · exact Or.inl hN
      · right
        have hex : ∃ y ∈ N, y ≠ 0 := by
          by_contra h
          apply hN
          ext y
          simp only [Submodule.mem_bot]
          refine ⟨fun hy => ?_, fun hy => hy ▸ N.zero_mem⟩
          by_contra hy0
          exact h ⟨y, hy, hy0⟩
        rcases hex with ⟨y, hyN, hy0⟩
        rcases Submodule.Quotient.mk_surjective (nonunitsIdeal A) y with ⟨a, rfl⟩
        have ha_unit : IsUnit a := by
          by_contra ha_nonunit
          exact hy0 ((Submodule.Quotient.mk_eq_zero (nonunitsIdeal A)).mpr ha_nonunit)
        rcases ha_unit with ⟨u, hu⟩
        rw [eq_top_iff]
        intro x _
        rcases Submodule.Quotient.mk_surjective (nonunitsIdeal A) x with ⟨b, rfl⟩
        have hmul : (b * (u⁻¹ : Aˣ)) • (Submodule.Quotient.mk a : SimpleLeftModule A) =
            Submodule.Quotient.mk b := by
          change Submodule.Quotient.mk ((b * (u⁻¹ : Aˣ)) * a) = Submodule.Quotient.mk b
          rw [← hu, mul_assoc, Units.inv_mul, mul_one]
        rw [← hmul]
        exact N.smul_mem (b * (u⁻¹ : Aˣ)) hyN }

/-- Universal right `A`-module isomorphism `S* = Hom_A(A / J, A) ≃ₗ[Aᵐᵒᵖ] r_A(J)`. -/
private def leftDualEquivRightAnnihilator :
    LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ] rightAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f :=
    ⟨f (Submodule.Quotient.mk 1), fun j hj => by
      have h1 : j * f (Submodule.Quotient.mk 1) = j • f (Submodule.Quotient.mk 1) := rfl
      rw [h1, ← f.map_smul]
      have h2 : j • (Submodule.Quotient.mk (1 : A) : SimpleLeftModule A) =
          Submodule.Quotient.mk j := by
        change Submodule.Quotient.mk (j * 1) = Submodule.Quotient.mk j
        rw [mul_one]
      rw [h2, (Submodule.Quotient.mk_eq_zero (nonunitsIdeal A)).mpr hj, f.map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x :=
    (nonunitsIdeal A).liftQ
      { toFun := fun a => a * x.1
        map_add' := fun a b => add_mul a b x.1
        map_smul' := fun r a => mul_assoc r a x.1 }
      (fun j hj => by
        change j * x.1 = 0
        exact x.2 j hj)
  left_inv f := by
    apply LinearMap.ext
    intro y
    rcases Submodule.Quotient.mk_surjective (nonunitsIdeal A) y with ⟨a, rfl⟩
    change a * f (Submodule.Quotient.mk 1) = f (Submodule.Quotient.mk a)
    have h1 : a * f (Submodule.Quotient.mk 1) = a • f (Submodule.Quotient.mk 1) := rfl
    rw [h1, ← f.map_smul]
    change f (Submodule.Quotient.mk (a * 1)) = f (Submodule.Quotient.mk a)
    rw [mul_one]
  right_inv x := by
    ext
    change (1 : A) * x.1 = x.1
    rw [one_mul]

/-- Universal left `A`-module isomorphism `S** ≃ₗ[A] Hom_{Aᵐᵒᵖ}(r_A(J), A)`. -/
private def doubleDualEquivHomRightAnnihilator :
    DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A) :=
  let e := leftDualEquivRightAnnihilator A
  { toFun := fun g => g.comp e.symm.toLinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun h => h.comp e.toLinearMap
    left_inv := fun g => by
      ext f
      change g (e.symm (e f)) = g f
      rw [e.symm_apply_apply]
    right_inv := fun h => by
      ext x
      change h (e (e.symm x)) = h x
      rw [e.apply_symm_apply] }

/-- Precomposition of `Hom_{Aᵐᵒᵖ}(-, A)` with a right `A`-module equivalence induces a left
`A`-module equivalence. -/
private def homEquivOfEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N] (e : M ≃ₗ[Aᵐᵒᵖ] N) :
    (M →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] (N →ₗ[Aᵐᵒᵖ] A) where
  toFun g := g.comp e.symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun h := h.comp e.toLinearMap
  left_inv g := by
    ext x
    change g (e.symm (e x)) = g x
    rw [e.symm_apply_apply]
  right_inv h := by
    ext y
    change h (e (e.symm y)) = h y
    rw [e.apply_symm_apply]

/-- Canonical inclusion of the `i`-th summand into a finite product of `Aᵐᵒᵖ`-modules. -/
private def piInc {n : ℕ} (M : Fin n → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module Aᵐᵒᵖ (M i)] (i : Fin n) :
    M i →ₗ[Aᵐᵒᵖ] ((j : Fin n) → M j) where
  toFun m j := if h : j = i then h ▸ m else 0
  map_add' m₁ m₂ := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_smul' r m := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- `Hom_{Aᵐᵒᵖ}(∏ i, M i, A) ≃ₗ[A] ∏ i, Hom_{Aᵐᵒᵖ}(M i, A)` for finite products. -/
private def homPiEquivPiHom {n : ℕ} (M : Fin n → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module Aᵐᵒᵖ (M i)] :
    (((i : Fin n) → M i) →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] ((i : Fin n) → (M i →ₗ[Aᵐᵒᵖ] A)) where
  toFun f i := f.comp (piInc A M i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    { toFun := fun v => ∑ i : Fin n, g i (v i)
      map_add' := fun v w => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  left_inv f := by
    apply LinearMap.ext
    intro v
    change ∑ i : Fin n, f (piInc A M i (v i)) = f v
    rw [← map_sum]
    congr 1
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [piInc]
    · intro i _ hij
      simp [piInc, hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  right_inv g := by
    funext i
    ext m
    change ∑ j : Fin n, g j (piInc A M i m j) = g i m
    rw [Finset.sum_eq_single i]
    · simp [piInc]
    · intro j _ hji
      simp [piInc, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

/-- Coordinatewise `LinearEquiv` on finite products of left `A`-modules. -/
private def piCongrRight {n : ℕ} {M N : Fin n → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (e : ∀ i, M i ≃ₗ[A] N i) :
    ((i : Fin n) → M i) ≃ₗ[A] ((i : Fin n) → N i) where
  toFun v i := e i (v i)
  map_add' v w := by funext i; exact (e i).map_add (v i) (w i)
  map_smul' r v := by funext i; exact (e i).map_smul r (v i)
  invFun w i := (e i).symm (w i)
  left_inv v := by funext i; exact (e i).symm_apply_apply (v i)
  right_inv w := by funext i; exact (e i).apply_symm_apply (w i)

/-- Membership in the principal right ideal `y A`. -/
private lemma mem_cyclicRightIdeal_iff (y x : A) :
    x ∈ cyclicRightIdeal A y ↔ ∃ b : A, y * b = x := by
  rw [cyclicRightIdeal, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.unop, hr⟩
  · rintro ⟨b, hb⟩
    exact ⟨MulOpposite.op b, hb⟩

/-- For any `y ∈ A`, `Hom_{Aᵐᵒᵖ}(y A, A) ≃ₗ[A] l_A(r_A(y))`. -/
private noncomputable def homCyclicRightIdealEquivDoubleAnnihilator (y : A) :
    (cyclicRightIdeal A y →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] doubleAnnihilatorIdeal A y := by
  have hyMem : y ∈ cyclicRightIdeal A y := Submodule.subset_span (Set.mem_singleton y)
  refine
    { toFun := fun f =>
        ⟨f ⟨y, hyMem⟩, fun b hb => by
          have h1 : f ⟨y, hyMem⟩ * b = (MulOpposite.op b) • f ⟨y, hyMem⟩ := rfl
          rw [h1, ← f.map_smul]
          have h2 : (MulOpposite.op b) • (⟨y, hyMem⟩ : cyclicRightIdeal A y) = 0 := by
            ext
            change y * b = 0
            exact hb
          rw [h2, f.map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a =>
        { toFun := fun x => a.1 * Classical.choose ((mem_cyclicRightIdeal_iff A y x.1).mp x.2)
          map_add' := fun x₁ x₂ => by
            let b₁ := Classical.choose ((mem_cyclicRightIdeal_iff A y x₁.1).mp x₁.2)
            let b₂ := Classical.choose ((mem_cyclicRightIdeal_iff A y x₂.1).mp x₂.2)
            let b₃ := Classical.choose ((mem_cyclicRightIdeal_iff A y (x₁ + x₂).1).mp (x₁ + x₂).2)
            have hb₁ : y * b₁ = x₁.1 :=
              Classical.choose_spec ((mem_cyclicRightIdeal_iff A y x₁.1).mp x₁.2)
            have hb₂ : y * b₂ = x₂.1 :=
              Classical.choose_spec ((mem_cyclicRightIdeal_iff A y x₂.1).mp x₂.2)
            have hb₃ : y * b₃ = x₁.1 + x₂.1 :=
              Classical.choose_spec ((mem_cyclicRightIdeal_iff A y (x₁ + x₂).1).mp (x₁ + x₂).2)
            have hdiff : y * (b₃ - (b₁ + b₂)) = 0 := by
              rw [mul_sub, mul_add, hb₁, hb₂, hb₃, sub_self]
            have ha := a.2 (b₃ - (b₁ + b₂)) hdiff
            rw [mul_sub, mul_add] at ha
            exact sub_eq_zero.mp ha
          map_smul' := fun r x => by
            let b := Classical.choose ((mem_cyclicRightIdeal_iff A y x.1).mp x.2)
            let br := Classical.choose ((mem_cyclicRightIdeal_iff A y (r • x).1).mp (r • x).2)
            have hb : y * b = x.1 :=
              Classical.choose_spec ((mem_cyclicRightIdeal_iff A y x.1).mp x.2)
            have hbr : y * br = x.1 * r.unop :=
              Classical.choose_spec ((mem_cyclicRightIdeal_iff A y (r • x).1).mp (r • x).2)
            have hdiff : y * (br - b * r.unop) = 0 := by
              rw [mul_sub, ← mul_assoc, hb, hbr, sub_self]
            have ha := a.2 (br - b * r.unop) hdiff
            rw [mul_sub, ← mul_assoc] at ha
            exact sub_eq_zero.mp ha }
      left_inv := fun f => by
        ext x
        let b := Classical.choose ((mem_cyclicRightIdeal_iff A y x.1).mp x.2)
        have hb : y * b = x.1 :=
          Classical.choose_spec ((mem_cyclicRightIdeal_iff A y x.1).mp x.2)
        change f ⟨y, hyMem⟩ * b = f x
        have h1 : f ⟨y, hyMem⟩ * b = (MulOpposite.op b) • f ⟨y, hyMem⟩ := rfl
        rw [h1, ← f.map_smul]
        congr 1
        ext
        exact hb
      right_inv := fun a => by
        ext
        let b := Classical.choose ((mem_cyclicRightIdeal_iff A y y).mp hyMem)
        have hb : y * b = y :=
          Classical.choose_spec ((mem_cyclicRightIdeal_iff A y y).mp hyMem)
        change a.1 * b = a.1
        have hdiff : y * (b - 1) = 0 := by rw [mul_sub, mul_one, hb, sub_self]
        have ha := a.2 (b - 1) hdiff
        rw [mul_sub, mul_one] at ha
        exact sub_eq_zero.mp ha }

/-- Part 3: Direct-sum-of-ideals theorem when `r_A(J)` decomposes into cyclic right ideals. -/
private noncomputable def doubleDualEquivPiDoubleAnnihilator (n : ℕ) (y : Fin n → A)
    (e : rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
      ((i : Fin n) → cyclicRightIdeal A (y i))) :
    DoubleDual A (SimpleLeftModule A) ≃ₗ[A] ((i : Fin n) → doubleAnnihilatorIdeal A (y i)) :=
  (doubleDualEquivHomRightAnnihilator A).trans <|
    (homEquivOfEquiv A e).trans <|
      (homPiEquivPiHom A (fun i => cyclicRightIdeal A (y i))).trans <|
        piCongrRight A (fun i => homCyclicRightIdealEquivDoubleAnnihilator A (y i))

/-- Right-left dual of `leftDualEquivRightAnnihilator`:
`Hom_{Aᵐᵒᵖ}(A / J_R, A) ≃ₗ[A] l_A(J)`. -/
private def homRightSimpleEquivLeftAnnihilator :
    ((A ⧸ nonunitsRightIdeal A) →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A]
      leftAnnihilator A (nonunitsIdeal A : Set A) where
  toFun f :=
    ⟨f (Submodule.Quotient.mk 1), fun j hj => by
      have h1 : f (Submodule.Quotient.mk 1) * j =
          (MulOpposite.op j) • f (Submodule.Quotient.mk 1) := rfl
      rw [h1, ← f.map_smul]
      have h2 : (MulOpposite.op j) • (Submodule.Quotient.mk (1 : A) : A ⧸ nonunitsRightIdeal A) =
          Submodule.Quotient.mk j := by
        change Submodule.Quotient.mk (1 * j) = Submodule.Quotient.mk j
        rw [one_mul]
      have hjR : j ∈ nonunitsRightIdeal A := hj
      rw [h2, (Submodule.Quotient.mk_eq_zero (nonunitsRightIdeal A)).mpr hjR, f.map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a :=
    (nonunitsRightIdeal A).liftQ
      { toFun := fun x => a.1 * x
        map_add' := fun x y => mul_add a.1 x y
        map_smul' := fun r x => by
          change a.1 * (x * r.unop) = (a.1 * x) * r.unop
          rw [mul_assoc] }
      (fun j hj => by
        change a.1 * j = 0
        exact a.2 j hj)
  left_inv f := by
    apply LinearMap.ext
    intro y
    rcases Submodule.Quotient.mk_surjective (nonunitsRightIdeal A) y with ⟨b, rfl⟩
    change f (Submodule.Quotient.mk 1) * b = f (Submodule.Quotient.mk b)
    have h1 : f (Submodule.Quotient.mk 1) * b =
        (MulOpposite.op b) • f (Submodule.Quotient.mk 1) := rfl
    rw [h1, ← f.map_smul]
    change f (Submodule.Quotient.mk (1 * b)) = f (Submodule.Quotient.mk b)
    rw [one_mul]
  right_inv a := by
    ext
    change a.1 * 1 = a.1
    rw [mul_one]

/-- Part 4a: When `r_A(J) ≃ₗ[Aᵐᵒᵖ] (Fin t → A / J_R)`, `S** ≃ₗ[A] (Fin t → l_A(J))`. -/
private def doubleDualEquivPiLeftAnnihilator (t : ℕ)
    (e : rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
      (Fin t → (A ⧸ nonunitsRightIdeal A))) :
    DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
      (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A)) :=
  (doubleDualEquivHomRightAnnihilator A).trans <|
    (homEquivOfEquiv A e).trans <|
      (homPiEquivPiHom A (fun _ : Fin t => A ⧸ nonunitsRightIdeal A)).trans <|
        piCongrRight A (fun _ : Fin t => homRightSimpleEquivLeftAnnihilator A)

/-- Indecomposability is preserved under left `A`-module isomorphisms. -/
private lemma isIndecomposable_of_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (e : M ≃ₗ[A] N) (hN : IsIndecomposableModule A N) :
    IsIndecomposableModule A M := by
  refine ⟨?_, fun M₁ M₂ hcomp => ?_⟩
  · rcases hN.1 with ⟨x, y, hxy⟩
    exact ⟨⟨e.symm x, e.symm y, fun h => hxy (e.symm.injective h)⟩⟩
  · have hcomp' : IsCompl (M₁.map e.toLinearMap) (M₂.map e.toLinearMap) := by
      constructor
      · rw [disjoint_iff]
        ext y
        simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_bot]
        constructor
        · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
          have hx : x₂ = x₁ := e.injective heq
          subst hx
          have hbot : x₂ ∈ M₁ ⊓ M₂ := ⟨hx₁, hx₂⟩
          rw [hcomp.inf_eq_bot, Submodule.mem_bot] at hbot
          rw [hbot, map_zero]
        · rintro rfl
          exact ⟨⟨0, M₁.zero_mem, map_zero _⟩, ⟨0, M₂.zero_mem, map_zero _⟩⟩
      · rw [codisjoint_iff, eq_top_iff]
        intro y _
        have hmem : e.symm y ∈ M₁ ⊔ M₂ := by rw [hcomp.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨x₁, hx₁, x₂, hx₂, hx⟩
        rw [Submodule.mem_sup]
        refine ⟨e x₁, ⟨x₁, hx₁, rfl⟩, e x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩
        rw [← e.map_add, hx, e.apply_symm_apply]
    rcases hN.2 _ _ hcomp' with h1 | h2
    · left
      ext x
      simp only [Submodule.mem_bot]
      refine ⟨fun hx => ?_, fun hx => hx ▸ M₁.zero_mem⟩
      have hmem : e x ∈ M₁.map e.toLinearMap := ⟨x, hx, rfl⟩
      rw [h1, Submodule.mem_bot] at hmem
      exact e.injective (by simpa using hmem)
    · right
      ext x
      simp only [Submodule.mem_bot]
      refine ⟨fun hx => ?_, fun hx => hx ▸ M₂.zero_mem⟩
      have hmem : e x ∈ M₂.map e.toLinearMap := ⟨x, hx, rfl⟩
      rw [h2, Submodule.mem_bot] at hmem
      exact e.injective (by simpa using hmem)

/-- Part 4b: For `t ≥ 2` and nontrivial `L`, `Fin t → L` is decomposable. -/
private lemma not_isIndecomposable_pi {L : Type*} [AddCommGroup L] [Module A L]
    (t : ℕ) (ht : 2 ≤ t) (hL : Nontrivial L) :
    ¬ IsIndecomposableModule A (Fin t → L) := by
  intro hind
  have h0 : 0 < t := by omega
  have h1 : 1 < t := by omega
  let M₁ : Submodule A (Fin t → L) :=
    { carrier := {v | ∀ i : Fin t, i.val ≠ 0 → v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hv hw i hi => by simp [hv i hi, hw i hi]
      smul_mem' := fun r v hv i hi => by simp [hv i hi] }
  let M₂ : Submodule A (Fin t → L) :=
    { carrier := {v | v ⟨0, h0⟩ = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a ⟨0, h0⟩ + b ⟨0, h0⟩ = 0
        change a ⟨0, h0⟩ = 0 at ha
        change b ⟨0, h0⟩ = 0 at hb
        rw [ha, hb, add_zero]
      smul_mem' := fun r {v} hv => by
        change r • v ⟨0, h0⟩ = 0
        change v ⟨0, h0⟩ = 0 at hv
        rw [hv, smul_zero] }
  have hcomp : IsCompl M₁ M₂ := by
    constructor
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hv1, hv2⟩
        funext i
        by_cases hi : i.val = 0
        · have : i = ⟨0, h0⟩ := Fin.ext hi
          rw [this]
          exact hv2
        · exact hv1 i hi
      · rintro rfl
        exact ⟨M₁.zero_mem, M₂.zero_mem⟩
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨fun i => if i.val = 0 then v i else 0, fun i hi => by simp [hi],
        fun i => if i.val = 0 then 0 else v i, if_pos rfl, ?_⟩
      funext i
      by_cases hi : i.val = 0 <;> simp [hi]
  rcases hL with ⟨x, y, hxy⟩
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rcases hind.2 M₁ M₂ hcomp with hM1 | hM2
  · let v₁ : Fin t → L := fun i => if i.val = 0 then x - y else 0
    have hv₁ : v₁ ∈ M₁ := fun i hi => by simp [v₁, hi]
    rw [hM1, Submodule.mem_bot] at hv₁
    have hval : v₁ ⟨0, h0⟩ = 0 := congrFun hv₁ ⟨0, h0⟩
    simp [v₁] at hval
    exact hne hval
  · let v₂ : Fin t → L := fun i => if i.val = 1 then x - y else 0
    have hv₂ : v₂ ∈ M₂ := by simp [M₂, v₂]
    rw [hM2, Submodule.mem_bot] at hv₂
    have hval : v₂ ⟨1, h1⟩ = 0 := congrFun hv₂ ⟨1, h1⟩
    simp [v₂] at hval
    exact hne hval

end GeneralTheory

section Counterexample

/-- Explicit 6-dimensional local Artin `ℚ`-algebra `ℚ⟨x, z⟩ / (x², z² - zx, zxz)` with basis
`{1, x, z, xz, zx, xzx}`. -/
private structure ExAlg where
  c1 : ℚ
  cx : ℚ
  cz : ℚ
  cxz : ℚ
  czx : ℚ
  cxzx : ℚ

namespace ExAlg

private lemma ext {a b : ExAlg}
    (h1 : a.c1 = b.c1) (hx : a.cx = b.cx) (hz : a.cz = b.cz)
    (hxz : a.cxz = b.cxz) (hzx : a.czx = b.czx) (hxzx : a.cxzx = b.cxzx) : a = b := by
  cases a; cases b; simp_all

private def zero : ExAlg := ⟨0, 0, 0, 0, 0, 0⟩
private def one : ExAlg := ⟨1, 0, 0, 0, 0, 0⟩
private def add (a b : ExAlg) : ExAlg :=
  ⟨a.c1 + b.c1, a.cx + b.cx, a.cz + b.cz, a.cxz + b.cxz, a.czx + b.czx, a.cxzx + b.cxzx⟩
private def neg (a : ExAlg) : ExAlg :=
  ⟨-a.c1, -a.cx, -a.cz, -a.cxz, -a.czx, -a.cxzx⟩
private def sub (a b : ExAlg) : ExAlg :=
  ⟨a.c1 - b.c1, a.cx - b.cx, a.cz - b.cz, a.cxz - b.cxz, a.czx - b.czx, a.cxzx - b.cxzx⟩
private def mul (a b : ExAlg) : ExAlg :=
  ⟨a.c1 * b.c1,
   a.c1 * b.cx + a.cx * b.c1,
   a.c1 * b.cz + a.cz * b.c1,
   a.c1 * b.cxz + a.cx * b.cz + a.cxz * b.c1,
   a.c1 * b.czx + a.cz * b.cx + a.cz * b.cz + a.czx * b.c1,
   a.c1 * b.cxzx + a.cx * b.czx + a.cxz * b.cx + a.cxz * b.cz + a.cxzx * b.c1⟩
private def smulQ (q : ℚ) (a : ExAlg) : ExAlg :=
  ⟨q * a.c1, q * a.cx, q * a.cz, q * a.cxz, q * a.czx, q * a.cxzx⟩

private instance : Zero ExAlg := ⟨ExAlg.zero⟩
private instance : One ExAlg := ⟨ExAlg.one⟩
private instance : Add ExAlg := ⟨ExAlg.add⟩
private instance : Neg ExAlg := ⟨ExAlg.neg⟩
private instance : Sub ExAlg := ⟨ExAlg.sub⟩
private instance : Mul ExAlg := ⟨ExAlg.mul⟩
private instance : SMul ℚ ExAlg := ⟨ExAlg.smulQ⟩

@[simp] private lemma zero_c1 : (0 : ExAlg).c1 = 0 := rfl
@[simp] private lemma zero_cx : (0 : ExAlg).cx = 0 := rfl
@[simp] private lemma zero_cz : (0 : ExAlg).cz = 0 := rfl
@[simp] private lemma zero_cxz : (0 : ExAlg).cxz = 0 := rfl
@[simp] private lemma zero_czx : (0 : ExAlg).czx = 0 := rfl
@[simp] private lemma zero_cxzx : (0 : ExAlg).cxzx = 0 := rfl

@[simp] private lemma one_c1 : (1 : ExAlg).c1 = 1 := rfl
@[simp] private lemma one_cx : (1 : ExAlg).cx = 0 := rfl
@[simp] private lemma one_cz : (1 : ExAlg).cz = 0 := rfl
@[simp] private lemma one_cxz : (1 : ExAlg).cxz = 0 := rfl
@[simp] private lemma one_czx : (1 : ExAlg).czx = 0 := rfl
@[simp] private lemma one_cxzx : (1 : ExAlg).cxzx = 0 := rfl

@[simp] private lemma add_c1 (a b : ExAlg) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma add_cx (a b : ExAlg) : (a + b).cx = a.cx + b.cx := rfl
@[simp] private lemma add_cz (a b : ExAlg) : (a + b).cz = a.cz + b.cz := rfl
@[simp] private lemma add_cxz (a b : ExAlg) : (a + b).cxz = a.cxz + b.cxz := rfl
@[simp] private lemma add_czx (a b : ExAlg) : (a + b).czx = a.czx + b.czx := rfl
@[simp] private lemma add_cxzx (a b : ExAlg) : (a + b).cxzx = a.cxzx + b.cxzx := rfl

@[simp] private lemma neg_c1 (a : ExAlg) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma neg_cx (a : ExAlg) : (-a).cx = -a.cx := rfl
@[simp] private lemma neg_cz (a : ExAlg) : (-a).cz = -a.cz := rfl
@[simp] private lemma neg_cxz (a : ExAlg) : (-a).cxz = -a.cxz := rfl
@[simp] private lemma neg_czx (a : ExAlg) : (-a).czx = -a.czx := rfl
@[simp] private lemma neg_cxzx (a : ExAlg) : (-a).cxzx = -a.cxzx := rfl

@[simp] private lemma sub_c1 (a b : ExAlg) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma sub_cx (a b : ExAlg) : (a - b).cx = a.cx - b.cx := rfl
@[simp] private lemma sub_cz (a b : ExAlg) : (a - b).cz = a.cz - b.cz := rfl
@[simp] private lemma sub_cxz (a b : ExAlg) : (a - b).cxz = a.cxz - b.cxz := rfl
@[simp] private lemma sub_czx (a b : ExAlg) : (a - b).czx = a.czx - b.czx := rfl
@[simp] private lemma sub_cxzx (a b : ExAlg) : (a - b).cxzx = a.cxzx - b.cxzx := rfl

@[simp] private lemma mul_c1 (a b : ExAlg) : (a * b).c1 = a.c1 * b.c1 := rfl
@[simp] private lemma mul_cx (a b : ExAlg) : (a * b).cx = a.c1 * b.cx + a.cx * b.c1 := rfl
@[simp] private lemma mul_cz (a b : ExAlg) : (a * b).cz = a.c1 * b.cz + a.cz * b.c1 := rfl
@[simp] private lemma mul_cxz (a b : ExAlg) :
    (a * b).cxz = a.c1 * b.cxz + a.cx * b.cz + a.cxz * b.c1 := rfl
@[simp] private lemma mul_czx (a b : ExAlg) :
    (a * b).czx = a.c1 * b.czx + a.cz * b.cx + a.cz * b.cz + a.czx * b.c1 := rfl
@[simp] private lemma mul_cxzx (a b : ExAlg) :
    (a * b).cxzx =
      a.c1 * b.cxzx + a.cx * b.czx + a.cxz * b.cx + a.cxz * b.cz + a.cxzx * b.c1 := rfl

@[simp] private lemma smul_c1 (q : ℚ) (a : ExAlg) : (q • a).c1 = q * a.c1 := rfl
@[simp] private lemma smul_cx (q : ℚ) (a : ExAlg) : (q • a).cx = q * a.cx := rfl
@[simp] private lemma smul_cz (q : ℚ) (a : ExAlg) : (q • a).cz = q * a.cz := rfl
@[simp] private lemma smul_cxz (q : ℚ) (a : ExAlg) : (q • a).cxz = q * a.cxz := rfl
@[simp] private lemma smul_czx (q : ℚ) (a : ExAlg) : (q • a).czx = q * a.czx := rfl
@[simp] private lemma smul_cxzx (q : ℚ) (a : ExAlg) : (q • a).cxzx = q * a.cxzx := rfl

private instance : Ring ExAlg where
  add_assoc a b c := by apply ExAlg.ext <;> simp <;> ring
  zero_add a := by apply ExAlg.ext <;> simp
  add_zero a := by apply ExAlg.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ExAlg.ext <;> simp
  sub_eq_add_neg a b := by apply ExAlg.ext <;> simp [sub_eq_add_neg]
  add_comm a b := by apply ExAlg.ext <;> simp <;> ring
  mul_assoc a b c := by apply ExAlg.ext <;> simp <;> ring
  one_mul a := by apply ExAlg.ext <;> simp
  mul_one a := by apply ExAlg.ext <;> simp
  left_distrib a b c := by apply ExAlg.ext <;> simp <;> ring
  right_distrib a b c := by apply ExAlg.ext <;> simp <;> ring
  zero_mul a := by apply ExAlg.ext <;> simp
  mul_zero a := by apply ExAlg.ext <;> simp

private instance : Module ℚ ExAlg where
  one_smul a := by apply ExAlg.ext <;> simp
  mul_smul q r a := by apply ExAlg.ext <;> simp <;> ring
  smul_zero q := by apply ExAlg.ext <;> simp
  smul_add q a b := by apply ExAlg.ext <;> simp <;> ring
  add_smul q r a := by apply ExAlg.ext <;> simp <;> ring
  zero_smul a := by apply ExAlg.ext <;> simp

private instance : Algebra ℚ ExAlg where
  algebraMap :=
    { toFun := fun q => ⟨q, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun q r => by apply ExAlg.ext <;> simp
      map_zero' := rfl
      map_add' := fun q r => by apply ExAlg.ext <;> simp }
  commutes' q a := by
    change ({ c1 := q, cx := 0, cz := 0, cxz := 0, czx := 0, cxzx := 0 } : ExAlg) * a =
      a * { c1 := q, cx := 0, cz := 0, cxz := 0, czx := 0, cxzx := 0 }
    apply ExAlg.ext <;> simp <;> ring
  smul_def' q a := by
    change q • a = ({ c1 := q, cx := 0, cz := 0, cxz := 0, czx := 0, cxzx := 0 } : ExAlg) * a
    apply ExAlg.ext <;> simp

private def equivFin6 : ExAlg ≃ₗ[ℚ] (Fin 6 → ℚ) where
  toFun a i := match i with
    | ⟨0, _⟩ => a.c1
    | ⟨1, _⟩ => a.cx
    | ⟨2, _⟩ => a.cz
    | ⟨3, _⟩ => a.cxz
    | ⟨4, _⟩ => a.czx
    | ⟨5, _⟩ => a.cxzx
  map_add' a b := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
  map_smul' q a := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv a := by apply ExAlg.ext <;> rfl
  right_inv v := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl

private lemma finite_Q : Module.Finite ℚ ExAlg :=
  Module.Finite.equiv equivFin6.symm

private lemma isArtinian : IsArtinianRing ExAlg :=
  haveI : Module.Finite ℚ ExAlg := finite_Q
  IsArtinianRing.of_finite ℚ ExAlg

private def opEquivFin6 : ExAlgᵐᵒᵖ ≃ₗ[ℚ] (Fin 6 → ℚ) where
  toFun a := equivFin6 a.unop
  map_add' a b := equivFin6.map_add a.unop b.unop
  map_smul' q a := equivFin6.map_smul q a.unop
  invFun v := MulOpposite.op (equivFin6.symm v)
  left_inv a := by
    change MulOpposite.op (equivFin6.symm (equivFin6 a.unop)) = a
    rw [equivFin6.symm_apply_apply, MulOpposite.op_unop]
  right_inv v := equivFin6.apply_symm_apply v

private lemma isArtinian_op : IsArtinianRing ExAlgᵐᵒᵖ := by
  haveI : Module.Finite ℚ ExAlgᵐᵒᵖ := Module.Finite.equiv opEquivFin6.symm
  exact IsArtinianRing.of_finite ℚ ExAlgᵐᵒᵖ

/-- Explicit inverse of an element `a : ExAlg` with `a.c1 ≠ 0`. -/
private def invOfNeZero (a : ExAlg) : ExAlg :=
  let q := a.c1⁻¹
  let u : ExAlg := ⟨0, q * a.cx, q * a.cz, q * a.cxz, q * a.czx, q * a.cxzx⟩
  q • (1 - u + u * u - u * u * u)

private lemma mul_invOfNeZero {a : ExAlg} (ha : a.c1 ≠ 0) :
    a * invOfNeZero a = 1 := by
  apply ExAlg.ext <;> (simp [invOfNeZero, ha]; try field_simp; try ring)

private lemma invOfNeZero_mul {a : ExAlg} (ha : a.c1 ≠ 0) :
    invOfNeZero a * a = 1 := by
  apply ExAlg.ext <;> (simp [invOfNeZero, ha]; try field_simp; try ring)

private lemma isUnit_iff (a : ExAlg) : IsUnit a ↔ a.c1 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : ((u : ExAlg) * (u⁻¹ : ExAlgˣ)).c1 = 1 := by
      rw [Units.mul_inv]; rfl
    rw [ExAlg.mul_c1, h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro ha
    exact ⟨⟨a, invOfNeZero a, mul_invOfNeZero ha, invOfNeZero_mul ha⟩, rfl⟩

private instance : Nontrivial ExAlg :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg ExAlg.c1 h)⟩⟩

private instance : IsLocalRing ExAlg where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    have hsum : a.c1 + b.c1 = 1 := by
      have := congrArg ExAlg.c1 hab
      simpa using this
    by_cases ha : a.c1 = 0
    · right
      rw [isUnit_iff]
      intro hb
      rw [ha, hb, add_zero] at hsum
      exact zero_ne_one hsum
    · left
      exact (isUnit_iff a).mpr ha

private lemma mem_nonunitsIdeal_iff (a : ExAlg) :
    a ∈ nonunitsIdeal ExAlg ↔ a.c1 = 0 := by
  change ¬ IsUnit a ↔ a.c1 = 0
  rw [isUnit_iff, not_not]

private def exX : ExAlg := ⟨0, 1, 0, 0, 0, 0⟩
private def exZ : ExAlg := ⟨0, 0, 1, 0, 0, 0⟩
private def exXZ : ExAlg := ⟨0, 0, 0, 1, 0, 0⟩
private def exZX : ExAlg := ⟨0, 0, 0, 0, 1, 0⟩
private def exXZX : ExAlg := ⟨0, 0, 0, 0, 0, 1⟩

/-- `ExAlg` is not left self-injective. -/
private lemma not_left_injective : ¬ Module.Injective ExAlg ExAlg := by
  intro hinj
  let I : Ideal ExAlg :=
    { carrier := {a : ExAlg | a.c1 = 0 ∧ a.cx = 0 ∧ a.cz = 0 ∧ a.czx = 0}
      zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
      add_mem' := fun ha hb => by
        rcases ha with ⟨ha1, hax, haz, hazx⟩
        rcases hb with ⟨hb1, hbx, hbz, hbzx⟩
        exact ⟨by simp [ha1, hb1], by simp [hax, hbx], by simp [haz, hbz], by simp [hazx, hbzx]⟩
      smul_mem' := fun r a ha => by
        rcases ha with ⟨ha1, hax, haz, hazx⟩
        exact ⟨by simp [ha1], by simp [ha1, hax], by simp [ha1, haz], by simp [ha1, hax, haz, hazx]⟩ }
  let g : I →ₗ[ExAlg] ExAlg :=
    { toFun := fun a => ⟨0, 0, 0, a.1.cxz, 0, 0⟩
      map_add' := fun a b => by apply ExAlg.ext <;> simp
      map_smul' := fun r a => by
        rcases a.2 with ⟨ha1, hax, haz, hazx⟩
        apply ExAlg.ext <;> simp [ha1, hax, haz, hazx] }
  rcases hinj.out I.subtype Subtype.val_injective g with ⟨h, hh⟩
  let u := h 1
  have hmul : ∀ a : ExAlg, h a = a * u := fun a => by
    have : a = a • (1 : ExAlg) := (mul_one a).symm
    conv_lhs => rw [this]
    rw [h.map_smul]
    rfl
  have hxz_mem : exXZ ∈ I := ⟨rfl, rfl, rfl, rfl⟩
  have hxzx_mem : exXZX ∈ I := ⟨rfl, rfl, rfl, rfl⟩
  have h1 : (exXZ * u).cxz = 1 := by
    have := congrArg ExAlg.cxz (by simpa [hmul] using hh ⟨exXZ, hxz_mem⟩)
    simpa [g, exXZ] using this
  have h2 : (exXZX * u).cxzx = 0 := by
    have := congrArg ExAlg.cxzx (by simpa [hmul] using hh ⟨exXZX, hxzx_mem⟩)
    simpa [g, exXZX] using this
  simp [exXZ] at h1
  simp [exXZX] at h2
  rw [h1] at h2
  exact one_ne_zero h2

/-- `ExAlg` is not right self-injective. -/
private lemma not_right_injective : ¬ Module.Injective ExAlgᵐᵒᵖ ExAlgᵐᵒᵖ := by
  intro hinj
  let IR : Submodule ExAlgᵐᵒᵖ ExAlgᵐᵒᵖ :=
    { carrier := {a : ExAlgᵐᵒᵖ | a.unop.c1 = 0 ∧ a.unop.cx = 0 ∧ a.unop.cz = 0 ∧ a.unop.cxz = 0}
      zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
      add_mem' := fun ha hb => by
        rcases ha with ⟨ha1, hax, haz, haxz⟩
        rcases hb with ⟨hb1, hbx, hbz, hbxz⟩
        exact ⟨by simp [ha1, hb1], by simp [hax, hbx], by simp [haz, hbz], by simp [haxz, hbxz]⟩
      smul_mem' := fun r a ha => by
        rcases ha with ⟨ha1, hax, haz, haxz⟩
        change (a.unop * r.unop).c1 = 0 ∧ (a.unop * r.unop).cx = 0 ∧
          (a.unop * r.unop).cz = 0 ∧ (a.unop * r.unop).cxz = 0
        exact ⟨by simp [ha1], by simp [ha1, hax], by simp [ha1, haz], by simp [ha1, hax, haxz]⟩ }
  let gR : IR →ₗ[ExAlgᵐᵒᵖ] ExAlgᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op ⟨0, 0, 0, 0, a.1.unop.czx, 0⟩
      map_add' := fun a b => by
        apply MulOpposite.unop_injective
        apply ExAlg.ext <;> simp
      map_smul' := fun r a => by
        rcases a.2 with ⟨ha1, hax, haz, haxz⟩
        apply MulOpposite.unop_injective
        change (⟨0, 0, 0, 0, (a.1.unop * r.unop).czx, 0⟩ : ExAlg) =
          (⟨0, 0, 0, 0, a.1.unop.czx, 0⟩ : ExAlg) * r.unop
        apply ExAlg.ext <;> simp [ha1, hax, haz, haxz] }
  rcases hinj.out IR.subtype Subtype.val_injective gR with ⟨h, hh⟩
  let u := (h 1).unop
  have hmul : ∀ a : ExAlg, (h (MulOpposite.op a)).unop = u * a := fun a => by
    have : MulOpposite.op a = (MulOpposite.op a) • (1 : ExAlgᵐᵒᵖ) := (mul_one _).symm
    conv_lhs => rw [this]
    rw [h.map_smul]
    rfl
  have hzx_mem : MulOpposite.op exZX ∈ IR := ⟨rfl, rfl, rfl, rfl⟩
  have hxzx_mem : MulOpposite.op exXZX ∈ IR := ⟨rfl, rfl, rfl, rfl⟩
  have h1 : (u * exZX).czx = 1 := by
    have hstep := congrArg (fun t => t.unop.czx) (hh ⟨MulOpposite.op exZX, hzx_mem⟩)
    simpa [hmul, gR, exZX] using hstep
  have h2 : (u * exXZX).cxzx = 0 := by
    have hstep := congrArg (fun t => t.unop.cxzx) (hh ⟨MulOpposite.op exXZX, hxzx_mem⟩)
    simpa [hmul, gR, exXZX] using hstep
  simp [exZX] at h1
  simp [exXZX] at h2
  rw [h1] at h2
  exact one_ne_zero h2

/-- The left socle `r_A(J)` of `ExAlg` equals the principal right ideal `exXZ * ExAlg`. -/
private lemma rightAnnihilator_eq_cyclic :
    rightAnnihilator ExAlg (nonunitsIdeal ExAlg : Set ExAlg) = cyclicRightIdeal ExAlg exXZ := by
  ext x
  rw [mem_cyclicRightIdeal_iff]
  constructor
  · intro hx
    have hX : exX * x = 0 := hx exX ((mem_nonunitsIdeal_iff exX).mpr rfl)
    have hZ : exZ * x = 0 := hx exZ ((mem_nonunitsIdeal_iff exZ).mpr rfl)
    have hc1 : x.c1 = 0 := by
      have := congrArg ExAlg.cx hX
      simpa [exX] using this
    have hcz : x.cz = 0 := by
      have := congrArg ExAlg.cxz hX
      simpa [exX] using this
    have hczx : x.czx = 0 := by
      have := congrArg ExAlg.cxzx hX
      simpa [exX] using this
    have hcx : x.cx = 0 := by
      have := congrArg ExAlg.czx hZ
      simpa [exZ, hc1, hcz] using this
    refine ⟨⟨x.cxz, x.cxzx, 0, 0, 0, 0⟩, ?_⟩
    apply ExAlg.ext <;> simp [exXZ, hc1, hcx, hcz, hczx]
  · rintro ⟨b, rfl⟩ j hj
    have hj1 : j.c1 = 0 := (mem_nonunitsIdeal_iff j).mp hj
    apply ExAlg.ext <;> simp [exXZ, hj1]

/-- Characterization of `l_A(r_A(exXZ))`: precisely the elements with `c1 = 0` and `cx = 0`. -/
private lemma mem_doubleAnnihilator_exXZ_iff (a : ExAlg) :
    a ∈ doubleAnnihilatorIdeal ExAlg exXZ ↔ a.c1 = 0 ∧ a.cx = 0 := by
  constructor
  · intro ha
    let b : ExAlg := ⟨0, 1, -1, 0, 0, 0⟩
    have hxb : exXZ * b = 0 := by apply ExAlg.ext <;> simp [exXZ, b]
    have hab : a * b = 0 := ha b hxb
    have hc1 : a.c1 = 0 := by
      have := congrArg ExAlg.cx hab
      simpa [b] using this
    have hcx : a.cx = 0 := by
      have := congrArg ExAlg.cxz hab
      simpa [b, hc1] using this
    exact ⟨hc1, hcx⟩
  · rintro ⟨ha1, hax⟩ b hb
    have hb1 : b.c1 = 0 := by
      have := congrArg ExAlg.cxz hb
      simpa [exXZ] using this
    have hbxz : b.cx + b.cz = 0 := by
      have := congrArg ExAlg.cxzx hb
      simpa [exXZ, hb1] using this
    apply ExAlg.ext <;> simp [ha1, hax, hb1]
    · calc a.cz * b.cx + a.cz * b.cz = a.cz * (b.cx + b.cz) := by ring
        _ = 0 := by rw [hbxz, mul_zero]
    · calc a.cxz * b.cx + a.cxz * b.cz = a.cxz * (b.cx + b.cz) := by ring
        _ = 0 := by rw [hbxz, mul_zero]

/-- `l_A(r_A(exXZ))` is indecomposable as a left `ExAlg`-module (it is the principal left ideal
`ExAlg · z`). -/
private lemma isIndecomposable_doubleAnnihilator_exXZ :
    IsIndecomposableModule ExAlg (doubleAnnihilatorIdeal ExAlg exXZ) := by
  have hzMem : exZ ∈ doubleAnnihilatorIdeal ExAlg exXZ :=
    (mem_doubleAnnihilator_exXZ_iff exZ).mpr ⟨rfl, rfl⟩
  refine ⟨⟨⟨0, ⟨exZ, hzMem⟩, fun h => zero_ne_one (congrArg (fun t => t.1.cz) h)⟩⟩,
    fun M₁ M₂ hcomp => ?_⟩
  have hzTop : (⟨exZ, hzMem⟩ : doubleAnnihilatorIdeal ExAlg exXZ) ∈ M₁ ⊔ M₂ := by
    rw [hcomp.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hzTop with ⟨m₁, hm₁, m₂, hm₂, hsum⟩
  have hcz : m₁.1.cz + m₂.1.cz = 1 := by
    have := congrArg (fun t => t.1.cz) hsum
    simpa [exZ] using this
  have hgen : ∀ (M : Submodule ExAlg (doubleAnnihilatorIdeal ExAlg exXZ))
      (m : doubleAnnihilatorIdeal ExAlg exXZ), m ∈ M → m.1.cz ≠ 0 → M = ⊤ := by
    intro M m hm hmcz
    rcases (mem_doubleAnnihilator_exXZ_iff m.1).mp m.2 with ⟨hm1, hmx⟩
    let u : ExAlg := ⟨m.1.cz, m.1.cxz, m.1.czx, m.1.cxzx, 0, 0⟩
    have hum : u * exZ = m.1 := by apply ExAlg.ext <;> simp [u, exZ, hm1, hmx]
    have hu_ne : u.c1 ≠ 0 := hmcz
    have hzM : (⟨exZ, hzMem⟩ : doubleAnnihilatorIdeal ExAlg exXZ) ∈ M := by
      have hsmul : invOfNeZero u • m = ⟨exZ, hzMem⟩ := by
        ext
        change invOfNeZero u * m.1 = exZ
        rw [← hum, ← mul_assoc, invOfNeZero_mul hu_ne, one_mul]
      rw [← hsmul]
      exact M.smul_mem (invOfNeZero u) hm
    rw [eq_top_iff]
    intro w _
    rcases (mem_doubleAnnihilator_exXZ_iff w.1).mp w.2 with ⟨hw1, hwx⟩
    let v : ExAlg := ⟨w.1.cz, w.1.cxz, w.1.czx, w.1.cxzx, 0, 0⟩
    have hvw : v • (⟨exZ, hzMem⟩ : doubleAnnihilatorIdeal ExAlg exXZ) = w := by
      ext
      change v * exZ = w.1
      apply ExAlg.ext <;> simp [v, exZ, hw1, hwx]
    rw [← hvw]
    exact M.smul_mem v hzM
  by_cases h1 : m₁.1.cz = 0
  · have h2 : m₂.1.cz ≠ 0 := by
      intro h2
      rw [h1, h2, add_zero] at hcz
      exact zero_ne_one hcz
    have hM2 : M₂ = ⊤ := hgen M₂ m₂ hm₂ h2
    left
    rw [← inf_top_eq M₁, ← hM2, hcomp.inf_eq_bot]
  · have hM1 : M₁ = ⊤ := hgen M₁ m₁ hm₁ h1
    right
    rw [← top_inf_eq M₂, ← hM1, hcomp.inf_eq_bot]

/-- The double dual of the simple left module of `ExAlg` is indecomposable. -/
private lemma isIndecomposable_doubleDual :
    IsIndecomposableModule ExAlg (DoubleDual ExAlg (SimpleLeftModule ExAlg)) := by
  let e1 : rightAnnihilator ExAlg (nonunitsIdeal ExAlg : Set ExAlg) ≃ₗ[ExAlgᵐᵒᵖ]
      cyclicRightIdeal ExAlg exXZ :=
    LinearEquiv.ofEq _ _ rightAnnihilator_eq_cyclic
  let e : DoubleDual ExAlg (SimpleLeftModule ExAlg) ≃ₗ[ExAlg]
      doubleAnnihilatorIdeal ExAlg exXZ :=
    (doubleDualEquivHomRightAnnihilator ExAlg).trans <|
      (homEquivOfEquiv ExAlg e1).trans <|
        homCyclicRightIdealEquivDoubleAnnihilator ExAlg exXZ
  exact isIndecomposable_of_equiv ExAlg e isIndecomposable_doubleAnnihilator_exXZ

private def asLocalQAlgebra : LocalQAlgebra where
  carrier := ExAlg
  ring := inferInstance
  algebra := inferInstance
  localRing := inferInstance

end ExAlg

end Counterexample

end OMA.S_mo_289309

theorem OMA.solution : type_of% @OMA.S_mo_289309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨OMA.S_mo_289309.ExAlg.asLocalQAlgebra,
      OMA.S_mo_289309.ExAlg.finite_Q,
      OMA.S_mo_289309.ExAlg.isArtinian,
      OMA.S_mo_289309.ExAlg.isArtinian_op,
      OMA.S_mo_289309.ExAlg.not_left_injective,
      OMA.S_mo_289309.ExAlg.not_right_injective,
      OMA.S_mo_289309.simpleLeftModule_isSimple OMA.S_mo_289309.ExAlg,
      OMA.S_mo_289309.ExAlg.isIndecomposable_doubleDual⟩
  · intro A _ _
    exact ⟨⟨OMA.S_mo_289309.leftDualEquivRightAnnihilator A⟩,
      ⟨OMA.S_mo_289309.doubleDualEquivHomRightAnnihilator A⟩⟩
  · intro A _ _ n y ⟨e⟩
    exact ⟨OMA.S_mo_289309.doubleDualEquivPiDoubleAnnihilator A n y e⟩
  · intro A _ _ t ⟨e⟩
    refine ⟨⟨OMA.S_mo_289309.doubleDualEquivPiLeftAnnihilator A t e⟩, fun ht hL hind => ?_⟩
    have eTotal := OMA.S_mo_289309.doubleDualEquivPiLeftAnnihilator A t e
    exact OMA.S_mo_289309.not_isIndecomposable_pi A t ht hL
      (OMA.S_mo_289309.isIndecomposable_of_equiv A eTotal.symm hind)
