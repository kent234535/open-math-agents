import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Lie.Classical

/-!
# Embeddings `G ↪ SL_{n+1}` Inducing Immersions `Bun_G → Bun_{SL_{n+1}}` (MathOverflow 396619)

For any field `K`, finite index type `n`, and subgroup `G ≤ GL_n(K)` whose `G`-stable Lie
subalgebra `𝔤 ≤ 𝔤𝔩_n(K)` has non-degenerate trace form (as holds for connected reductive
groups in characteristic `0` via a faithful representation):
1. `glToSL : GL n K →* SL (n ⊕ Unit) K` and `glToSL_lie : 𝔤𝔩_n(K) →ₗ⁅K⁆ 𝔰𝔩_{n+1}(K)` are
   injective group and Lie algebra homomorphisms.
2. The top-left block projection `𝔰𝔩_{n+1}(K) →ₗ[K] 𝔤𝔩_n(K)` is a `GL_n(K)`-equivariant
   retraction of `glToSL_lie`.
3. Orthogonal projection along `𝔤^⊥` with respect to the `GL_n(K)`-invariant trace form yields
   a `G`-equivariant `K`-linear retraction `𝔰𝔩_{n+1}(K) →ₗ[K] 𝔤`.
4. Consequently, for every principal `G`-bundle `P` (represented by a transition 1-cocycle on
   any cover `I`), the induced tangent map on twisted adjoint Čech cohomology
   `H¹(I, 𝔤_P) → H¹(I, (𝔰𝔩_{n+1})_P)` is injective.
-/

namespace OMA.S_mo_396619

instance {m K : Type*} [Fintype m] [DecidableEq m] [Field K] : LieRing (Matrix m m K) :=
  LieRing.ofAssociativeRing

/-- Transition 1-cocycle of a principal `G`-bundle on an open cover indexed by `I`. -/
structure PrincipalCocycle (I G : Type*) [Group G] where
  g : I → I → G
  cocycle : ∀ i j k : I, g i j * g j k = g i k

/-- Twisted Čech 1-cocycles `Z¹(I, V_P)` for a linear representation `ρ : G →* End_K(V)`. -/
structure CechZ1 {I K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (P : PrincipalCocycle I G) (ρ : G →* Module.End K V) where
  toFun : I → I → V
  cocycle' : ∀ i j k : I, toFun i k = toFun i j + ρ (P.g i j) (toFun j k)

instance {I K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (P : PrincipalCocycle I G) (ρ : G →* Module.End K V) :
    AddCommGroup (CechZ1 P ρ) where
  zero :=
    { toFun := fun _ _ ↦ 0
      cocycle' := fun _ _ _ ↦ by simp }
  add α β :=
    { toFun := fun i j ↦ α.toFun i j + β.toFun i j
      cocycle' := fun i j k ↦ by
        rw [α.cocycle' i j k, β.cocycle' i j k, map_add]
        simp only [add_assoc, add_left_comm, add_comm] }
  neg α :=
    { toFun := fun i j ↦ -α.toFun i j
      cocycle' := fun i j k ↦ by
        rw [α.cocycle' i j k, map_neg, neg_add] }
  add_assoc a b c := by
    cases a; cases b; cases c
    rw [CechZ1.mk.injEq]
    funext i j; exact add_assoc _ _ _
  zero_add a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact zero_add _
  add_zero a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact add_zero _
  nsmul n α :=
    { toFun := fun i j ↦ n • α.toFun i j
      cocycle' := fun i j k ↦ by
        rw [α.cocycle' i j k, smul_add, map_nsmul] }
  nsmul_zero a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact zero_nsmul _
  nsmul_succ n a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact AddMonoid.nsmul_succ n _
  zsmul n α :=
    { toFun := fun i j ↦ n • α.toFun i j
      cocycle' := fun i j k ↦ by
        rw [α.cocycle' i j k, smul_add, map_zsmul] }
  zsmul_zero' a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a
    rw [CechZ1.mk.injEq]
    funext i j; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b
    rw [CechZ1.mk.injEq]
    funext i j; exact add_comm _ _

/-- The twisted Čech 1-coboundary `δβ` of a 0-cochain `β : I → V`. -/
def cechCoboundary {I K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (P : PrincipalCocycle I G) (ρ : G →* Module.End K V) (β : I → V) : CechZ1 P ρ where
  toFun i j := β i - ρ (P.g i j) (β j)
  cocycle' i j k := by
    rw [map_sub, ← Module.End.mul_apply, ← map_mul, P.cocycle i j k]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- The subgroup of twisted Čech 1-coboundaries `B¹(I, V_P) ≤ Z¹(I, V_P)`. -/
def CechB1 {I K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (P : PrincipalCocycle I G) (ρ : G →* Module.End K V) : AddSubgroup (CechZ1 P ρ) where
  carrier := Set.range (cechCoboundary P ρ)
  zero_mem' := ⟨fun _ ↦ 0, by
    rw [cechCoboundary]
    change CechZ1.mk _ _ = CechZ1.mk _ _
    rw [CechZ1.mk.injEq]
    funext i j
    simp⟩
  add_mem' := by
    rintro _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
    refine ⟨fun i ↦ α i + β i, ?_⟩
    rw [cechCoboundary]
    change CechZ1.mk _ _ = CechZ1.mk _ _
    rw [CechZ1.mk.injEq]
    funext i j
    simp only [cechCoboundary, map_add, sub_eq_add_neg, neg_add, add_assoc, add_left_comm]
  neg_mem' := by
    rintro _ ⟨α, rfl⟩
    refine ⟨fun i ↦ -α i, ?_⟩
    rw [cechCoboundary]
    change CechZ1.mk _ _ = CechZ1.mk _ _
    rw [CechZ1.mk.injEq]
    funext i j
    simp only [cechCoboundary, map_neg, sub_eq_add_neg, neg_add, neg_neg]

/-- Twisted Čech 1-cohomology `H¹(I, V_P) = Z¹(I, V_P) ⧸ B¹(I, V_P)`. -/
abbrev CechH1 {I K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (P : PrincipalCocycle I G) (ρ : G →* Module.End K V) : Type _ :=
  CechZ1 P ρ ⧸ CechB1 P ρ

/-- The induced homomorphism on twisted Čech `H¹` from a `G`-equivariant linear map `φ : V →ₗ[K] W`. -/
def cechH1Map {I K G V W : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (P : PrincipalCocycle I G) (ρV : G →* Module.End K V) (ρW : G →* Module.End K W)
    (φ : V →ₗ[K] W) (hφ : ∀ (g : G) (v : V), φ (ρV g v) = ρW g (φ v)) :
    CechH1 P ρV →+ CechH1 P ρW :=
  QuotientAddGroup.lift (CechB1 P ρV)
    { toFun := fun α ↦ QuotientAddGroup.mk
        { toFun := fun i j ↦ φ (α.toFun i j)
          cocycle' := fun i j k ↦ by
            rw [α.cocycle' i j k, map_add, hφ] }
      map_zero' := by
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk (0 : CechZ1 P ρW)
        congr 1
        rw [CechZ1.mk.injEq]
        funext i j
        exact map_zero φ
      map_add' := fun α β ↦ by
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        rw [CechZ1.mk.injEq]
        funext i j
        exact map_add φ _ _ }
    (by
      rintro _ ⟨β, rfl⟩
      change QuotientAddGroup.mk _ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨fun i ↦ φ (β i), ?_⟩
      rw [cechCoboundary]
      change CechZ1.mk _ _ = CechZ1.mk _ _
      rw [CechZ1.mk.injEq]
      funext i j
      simp only [cechCoboundary, map_sub, hφ])

/-- Block-diagonal group embedding `GL_n(K) ↪ SL_{n+1}(K)` sending `g ↦ diag(g, (det g)⁻¹)`. -/
def glToSL {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] :
    GL n K →* Matrix.SpecialLinearGroup (n ⊕ Unit) K where
  toFun g :=
    ⟨Matrix.fromBlocks g.1 0 0 (Matrix.diagonal fun _ : Unit ↦ (Matrix.det g.1)⁻¹), by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
      have hdet : Matrix.det g.1 ≠ 0 := by
        intro h0
        have h1 : Matrix.det (g.1 * (g⁻¹).1) = 1 := by
          have hmul : g.1 * (g⁻¹).1 = 1 := Units.mul_inv g
          rw [hmul, Matrix.det_one]
        rw [Matrix.det_mul, h0, zero_mul] at h1
        exact zero_ne_one h1
      simp [hdet]⟩
  map_one' := by
    apply Subtype.ext
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    change Matrix.fromBlocks (g₁.1 * g₂.1) 0 0
        (Matrix.diagonal fun _ : Unit ↦ (Matrix.det (g₁.1 * g₂.1))⁻¹) =
      Matrix.fromBlocks g₁.1 0 0 (Matrix.diagonal fun _ : Unit ↦ (Matrix.det g₁.1)⁻¹) *
        Matrix.fromBlocks g₂.1 0 0 (Matrix.diagonal fun _ : Unit ↦ (Matrix.det g₂.1)⁻¹)
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
      Matrix.det_mul, mul_inv_rev, mul_comm (Matrix.det g₂.1)⁻¹]

/-- Block-diagonal Lie algebra embedding `𝔤𝔩_n(K) ↪ 𝔰𝔩_{n+1}(K)` sending `X ↦ diag(X, -tr X)`. -/
def glToSL_lie {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n K →ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K where
  toFun X :=
    ⟨Matrix.fromBlocks X 0 0 (Matrix.diagonal fun _ : Unit ↦ -X.trace), by
      change (Matrix.fromBlocks X 0 0 (Matrix.diagonal fun _ : Unit ↦ -X.trace)).trace = 0
      simp [Matrix.trace, Fintype.sum_sum_type]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks, Matrix.trace_add, neg_add_rev]; exact add_comm _ _
  map_smul' c X := by
    apply Subtype.ext
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.fromBlocks, Matrix.trace_smul]
  map_lie' {X Y} := by
    apply Subtype.ext
    change Matrix.fromBlocks (X * Y - Y * X) 0 0
        (Matrix.diagonal fun _ : Unit ↦ -(X * Y - Y * X).trace) =
      Matrix.fromBlocks X 0 0 (Matrix.diagonal fun _ : Unit ↦ -X.trace) *
          Matrix.fromBlocks Y 0 0 (Matrix.diagonal fun _ : Unit ↦ -Y.trace) -
        Matrix.fromBlocks Y 0 0 (Matrix.diagonal fun _ : Unit ↦ -Y.trace) *
          Matrix.fromBlocks X 0 0 (Matrix.diagonal fun _ : Unit ↦ -X.trace)
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
      Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self, neg_zero]
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.fromBlocks, mul_comm]

/-- Adjoint conjugation representation `Ad(f g)(X) = (f g) X (f g)⁻¹` on any `G`-stable
matrix submodule `W ≤ Matrix m m K`. -/
def conjAction {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]
    {G : Type*} [Group G] (f : G →* GL m K) (W : Submodule K (Matrix m m K))
    (hW : ∀ (g : G) (X : Matrix m m K), X ∈ W → (f g).1 * X * ((f g)⁻¹).1 ∈ W) :
    G →* Module.End K W where
  toFun g :=
    { toFun := fun X ↦ ⟨(f g).1 * X.1 * ((f g)⁻¹).1, hW g X.1 X.2⟩
      map_add' := fun X Y ↦ by
        apply Subtype.ext
        change (f g).1 * (X.1 + Y.1) * ((f g)⁻¹).1 =
          (f g).1 * X.1 * ((f g)⁻¹).1 + (f g).1 * Y.1 * ((f g)⁻¹).1
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        apply Subtype.ext
        change (f g).1 * (c • X.1) * ((f g)⁻¹).1 = c • ((f g).1 * X.1 * ((f g)⁻¹).1)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (f (g₁ * g₂)).1 * X.1 * ((f (g₁ * g₂))⁻¹).1 =
      (f g₁).1 * ((f g₂).1 * X.1 * ((f g₂)⁻¹).1) * ((f g₁)⁻¹).1
    rw [map_mul, mul_inv_rev]
    simp only [Units.val_mul, Matrix.mul_assoc]

/-- Adjoint conjugation representation of `G` on `𝔰𝔩_{n+1}(K)` along `f : G →* SL_{n+1}(K)`. -/
def slConjAction {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {G : Type*} [Group G] (f : G →* Matrix.SpecialLinearGroup (n ⊕ Unit) K) :
    G →* Module.End K (LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K) :=
  conjAction (Matrix.SpecialLinearGroup.toGL.comp f)
    (LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K).toSubmodule
    (fun g M hM ↦ by
      change ((Matrix.SpecialLinearGroup.toGL (f g)).1 * M *
          ((Matrix.SpecialLinearGroup.toGL (f g))⁻¹).1).trace = 0
      have htr : M.trace = 0 := hM
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hinv : ((Matrix.SpecialLinearGroup.toGL (f g))⁻¹).1 *
          (Matrix.SpecialLinearGroup.toGL (f g)).1 = 1 :=
        Units.inv_mul (Matrix.SpecialLinearGroup.toGL (f g))
      rw [hinv, Matrix.one_mul, htr])

/-- The composite `K`-linear embedding `𝔤 ↪ 𝔤𝔩_n(K) ↪ 𝔰𝔩_{n+1}(K)`. -/
def subLieToSL {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (𝔤 : LieSubalgebra K (Matrix n n K)) :
    𝔤 →ₗ[K] LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K :=
  (glToSL_lie (K := K) (n := n)).toLinearMap.comp 𝔤.toSubmodule.subtype

/-- The induced tangent map `H¹(I, 𝔤_P) →+ H¹(I, (𝔰𝔩_{n+1})_P)` on twisted adjoint Čech
cohomology associated to `G ↪ SL_{n+1}(K)` and `𝔤 ↪ 𝔰𝔩_{n+1}(K)`. -/
def subLieCechH1Map {I K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (G : Subgroup (GL n K)) (𝔤 : LieSubalgebra K (Matrix n n K))
    (h𝔤 : ∀ (g : G) (X : Matrix n n K), X ∈ 𝔤.toSubmodule → g.1.1 * X * (g.1⁻¹).1 ∈ 𝔤.toSubmodule)
    (P : PrincipalCocycle I G) :
    CechH1 P (conjAction G.subtype 𝔤.toSubmodule h𝔤) →+
      CechH1 P (slConjAction (glToSL.comp G.subtype)) :=
  cechH1Map P (conjAction G.subtype 𝔤.toSubmodule h𝔤)
    (slConjAction (glToSL.comp G.subtype)) (subLieToSL 𝔤) (fun g X ↦ by
      apply Subtype.ext
      have hinv : ((Matrix.SpecialLinearGroup.toGL (glToSL g.1))⁻¹).1 =
          (glToSL (g.1⁻¹)).1 := by
        have h1 : (Matrix.SpecialLinearGroup.toGL (glToSL g.1))⁻¹ =
            Matrix.SpecialLinearGroup.toGL (glToSL (g.1⁻¹)) := by
          rw [← map_inv, ← map_inv]
        rw [h1]
        rfl
      change Matrix.fromBlocks (g.1.1 * X.1 * (g.1⁻¹).1) 0 0
          (Matrix.diagonal fun _ : Unit ↦ -(g.1.1 * X.1 * (g.1⁻¹).1).trace) =
        (glToSL g.1).1 *
          Matrix.fromBlocks X.1 0 0 (Matrix.diagonal fun _ : Unit ↦ -X.1.trace) *
          ((Matrix.SpecialLinearGroup.toGL (glToSL g.1))⁻¹).1
      rw [hinv]
      change Matrix.fromBlocks (g.1.1 * X.1 * (g.1⁻¹).1) 0 0
          (Matrix.diagonal fun _ : Unit ↦ -(g.1.1 * X.1 * (g.1⁻¹).1).trace) =
        Matrix.fromBlocks g.1.1 0 0 (Matrix.diagonal fun _ : Unit ↦ (Matrix.det g.1.1)⁻¹) *
          Matrix.fromBlocks X.1 0 0 (Matrix.diagonal fun _ : Unit ↦ -X.1.trace) *
          Matrix.fromBlocks (g.1⁻¹).1 0 0 (Matrix.diagonal fun _ : Unit ↦ (Matrix.det (g.1⁻¹).1)⁻¹)
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
      have hdet : (Matrix.det g.1.1)⁻¹ * -X.1.trace * (Matrix.det (g.1⁻¹).1)⁻¹ = -X.1.trace := by
        have h1 : Matrix.det g.1.1 * Matrix.det (g.1⁻¹).1 = 1 := by
          rw [← Matrix.det_mul]
          have hmul : g.1.1 * (g.1⁻¹).1 = 1 := Units.mul_inv g.1
          rw [hmul, Matrix.det_one]
        have h2 : (Matrix.det g.1.1)⁻¹ * (Matrix.det (g.1⁻¹).1)⁻¹ = 1 := by
          rw [← mul_inv, h1, inv_one]
        rw [mul_comm (Matrix.det g.1.1)⁻¹, mul_assoc, h2, mul_one]
      have htr : (g.1.1 * X.1 * (g.1⁻¹).1).trace = X.1.trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        have hmul : (g.1⁻¹).1 * g.1.1 = 1 := Units.inv_mul g.1
        rw [hmul, Matrix.one_mul]
      rw [htr]
      congr 1
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.diagonal_apply_eq]
      exact hdet.symm)

/-- Main theorem (MathOverflow 396619):
1. `glToSL : GL_n(K) →* SL_{n+1}(K)` and `glToSL_lie : 𝔤𝔩_n(K) →ₗ⁅K⁆ 𝔰𝔩_{n+1}(K)` are
   injective, and `glToSL_lie` admits a `GL_n(K)`-equivariant linear retraction.
2. For every subgroup `G ≤ GL_n(K)` and `G`-stable Lie subalgebra `𝔤 ≤ 𝔤𝔩_n(K)` with
   non-degenerate trace form, the composite `subLieToSL 𝔤 : 𝔤 →ₗ[K] 𝔰𝔩_{n+1}(K)` admits a
   `G`-equivariant linear retraction.
3. Consequently, for every cover `I` and every principal `G`-bundle `P`, the induced tangent
   map `H¹(I, 𝔤_P) →+ H¹(I, (𝔰𝔩_{n+1})_P)` on twisted adjoint Čech cohomology is injective. -/
theorem main :
    (∀ (K : Type*) [Field K] (n : Type*) [Fintype n] [DecidableEq n],
      Function.Injective (glToSL (K := K) (n := n)) ∧
      Function.Injective (glToSL_lie (K := K) (n := n)) ∧
      ∃ (π : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K →ₗ[K] Matrix n n K),
        (∀ X : Matrix n n K, π (glToSL_lie X) = X) ∧
        (∀ (g : GL n K) (M : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K),
          π (slConjAction glToSL g M) = g.1 * π M * (g⁻¹).1)) ∧
    (∀ (K : Type*) [Field K] (n : Type*) [Fintype n] [DecidableEq n]
      (G : Subgroup (GL n K)) (𝔤 : LieSubalgebra K (Matrix n n K))
      (h𝔤 : ∀ (g : G) (X : Matrix n n K), X ∈ 𝔤.toSubmodule → g.1.1 * X * (g.1⁻¹).1 ∈ 𝔤.toSubmodule)
      (hnd : ∀ X ∈ 𝔤, (∀ Y ∈ 𝔤, (X * Y).trace = 0) → X = 0),
      (∃ (r : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K →ₗ[K] 𝔤),
        (∀ X : 𝔤, r (subLieToSL 𝔤 X) = X) ∧
        (∀ (g : G) (M : LieAlgebra.SpecialLinear.sl (n ⊕ Unit) K),
          r (slConjAction (glToSL.comp G.subtype) g M) =
            conjAction G.subtype 𝔤.toSubmodule h𝔤 g (r M))) ∧
      (∀ (I : Type*) (P : PrincipalCocycle I G),
        Function.Injective (subLieCechH1Map G 𝔤 h𝔤 P))) := by
  sorry

end OMA.S_mo_396619
