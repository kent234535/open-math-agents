import OMAStatements.S_mo_55293
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Basic

open scoped TensorProduct

namespace OMA.P_mo_55293

section Part1

private lemma primitive_zero {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A] :
    Coalgebra.comul (R := R) (0 : A) = (0 : A) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] 0 := by
  simp

private lemma primitive_add {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    {x y : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hy : Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    Coalgebra.comul (R := R) (x + y) = (x + y) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (x + y) := by
  rw [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

private lemma primitive_smul {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    (r : R) {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    Coalgebra.comul (R := R) (r • x) = (r • x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (r • x) := by
  rw [map_smul, hx, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

private lemma primitive_commutator {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    {x y : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x)
    (hy : Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y) :
    Coalgebra.comul (R := R) (x * y - y * x) =
      (x * y - y * x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (x * y - y * x) := by
  rw [map_sub, Bialgebra.comul_mul, Bialgebra.comul_mul, hx, hy]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma primitive_counit_antipode {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    {x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x) :
    Coalgebra.counit (R := R) x = 0 ∧ HopfAlgebra.antipode R x = -x := by
  have hcounit : Coalgebra.counit (R := R) x = 0 := by
    have h1 := congr_arg (TensorProduct.lid R A)
      (LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := R) (A := A)) x)
    simp only [LinearMap.comp_apply, hx, map_add, LinearMap.rTensor_tmul,
      TensorProduct.mk_apply, TensorProduct.lid_tmul, Bialgebra.counit_one, one_smul] at h1
    have h2 : Coalgebra.counit (R := R) x • (1 : A) = 0 :=
      add_right_cancel (h1.trans (zero_add x).symm)
    have h3 := congr_arg (Coalgebra.counit (R := R) (A := A)) h2
    simp only [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, map_zero] at h3
    exact h3
  refine ⟨hcounit, ?_⟩
  have hS := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := R) (A := A)) x
  simp only [LinearMap.comp_apply, hx, map_add, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, HopfAlgebra.antipode_one, mul_one, one_mul,
    hcounit, map_zero] at hS
  exact eq_neg_of_add_eq_zero_left hS

private lemma primitively_generated_cocomm {R A : Type} [CommRing R] [Ring A] [HopfAlgebra R A]
    (hgen : Algebra.adjoin R {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x} = ⊤) :
    ∀ a : A, TensorProduct.comm R A A (Coalgebra.comul (R := R) a) =
      Coalgebra.comul (R := R) a := by
  let S : Subalgebra R A :=
    { carrier := {a : A | TensorProduct.comm R A A (Coalgebra.comul (R := R) a) =
        Coalgebra.comul (R := R) a}
      mul_mem' := fun {a b} ha hb => by
        show TensorProduct.comm R A A (Coalgebra.comul (R := R) (a * b)) =
          Coalgebra.comul (R := R) (a * b)
        rw [Bialgebra.comul_mul]
        change Algebra.TensorProduct.comm R A A
          (Coalgebra.comul (R := R) a * Coalgebra.comul (R := R) b) = _
        rw [map_mul]
        change TensorProduct.comm R A A (Coalgebra.comul (R := R) a) *
          TensorProduct.comm R A A (Coalgebra.comul (R := R) b) = _
        rw [ha, hb]
      add_mem' := fun {a b} ha hb => by
        show TensorProduct.comm R A A (Coalgebra.comul (R := R) (a + b)) =
          Coalgebra.comul (R := R) (a + b)
        rw [map_add, map_add, ha, hb]
      algebraMap_mem' := fun r => by
        show TensorProduct.comm R A A (Coalgebra.comul (R := R) (algebraMap R A r)) =
          Coalgebra.comul (R := R) (algebraMap R A r)
        rw [Bialgebra.comul_algebraMap]
        change Algebra.TensorProduct.comm R A A (algebraMap R (A ⊗[R] A) r) = _
        exact AlgHom.commutes (Algebra.TensorProduct.comm R A A).toAlgHom r }
  have hsub : Algebra.adjoin R {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x} ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    show TensorProduct.comm R A A (Coalgebra.comul (R := R) x) = Coalgebra.comul (R := R) x
    rw [hx, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]
  rw [hgen] at hsub
  intro a
  exact hsub (Algebra.mem_top : a ∈ (⊤ : Subalgebra R A))

end Part1

section Part2

private lemma part2_quotient {R A B : Type} [CommRing R] [Ring A] [Ring B]
    [HopfAlgebra R A] [HopfAlgebra R B] (f : A →ₐ[R] B)
    (hf : ∀ a : A, TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := R) a) =
      Coalgebra.comul (R := R) (f a)) :
    let PA : Set A := {x : A | Coalgebra.comul (R := R) x = x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x}
    let PB : Set B := {y : B | Coalgebra.comul (R := R) y = y ⊗ₜ[R] 1 + 1 ⊗ₜ[R] y}
    (∀ x ∈ PA, f x ∈ PB) ∧
    (Function.Surjective f → Algebra.adjoin R PA = ⊤ → Algebra.adjoin R PB = ⊤) := by
  intro PA PB
  have hmap : ∀ x ∈ PA, f x ∈ PB := by
    intro x hx
    show Coalgebra.comul (R := R) (f x) = f x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] f x
    rw [← hf x, hx, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    simp
  refine ⟨hmap, ?_⟩
  intro hsurj hgen
  apply eq_top_iff.mpr
  have htop : Subalgebra.map f (⊤ : Subalgebra R A) = ⊤ := by
    ext b
    simp only [Subalgebra.mem_map, Algebra.mem_top, true_and, iff_true]
    exact hsurj b
  rw [← htop, ← hgen, AlgHom.map_adjoin]
  apply Algebra.adjoin_mono
  rintro y ⟨x, hx, rfl⟩
  exact hmap x hx

end Part2

section Part3

private lemma char2_add_self {K : Type} [Field K] (h2 : (2 : K) = 0)
    {M : Type} [AddCommGroup M] [Module K M] (v : M) : v + v = 0 := by
  have h : (2 : K) • v = v + v := by rw [two_smul]
  rw [← h, h2, zero_smul]

private def splits {A : Type} [One A] [Mul A] : List A → List (A × A)
  | [] => [(1, 1)]
  | g :: t =>
    (splits t).map (fun p => (g * p.1, p.2)) ++
    (splits t).map (fun p => (p.1, g * p.2))

private lemma splits_reverse {A : Type} [One A] [Mul A] (l : List A) :
    (splits l).reverse = (splits l).map Prod.swap := by
  induction l with
  | nil => rfl
  | cons g t ih =>
    simp only [splits, List.reverse_append, List.map_append, ← List.map_reverse, ih, List.map_map]
    congr 1

private lemma list_mul_sum {S : Type} [Semiring S] (a : S) (l : List S) :
    a * l.sum = (l.map (fun x => a * x)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma comul_list_prod {K A : Type} [Field K] [Ring A] [HopfAlgebra K A]
    (l : List A) (hl : ∀ g ∈ l, Coalgebra.comul (R := K) g = g ⊗ₜ[K] 1 + 1 ⊗ₜ[K] g) :
    Coalgebra.comul (R := K) l.prod = ((splits l).map (fun p => p.1 ⊗ₜ[K] p.2)).sum := by
  induction l with
  | nil =>
    simp [splits, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  | cons g t ih =>
    have hg := hl g (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x :=
      fun x hx => hl x (List.mem_cons_of_mem g hx)
    rw [List.prod_cons, Bialgebra.comul_mul, hg, ih ht]
    simp only [splits, List.map_append, List.sum_append, List.map_map]
    rw [add_mul, list_mul_sum, list_mul_sum, List.map_map, List.map_map]
    congr 1
    · congr 1
      apply List.map_congr_left
      intro p _
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    · congr 1
      apply List.map_congr_left
      intro p _
      simp [Algebra.TensorProduct.tmul_mul_tmul]

private lemma part3_general {K A : Type} [Field K] (h2 : (2 : K) = 0)
    [Ring A] [HopfAlgebra K A] :
    let P : Set A := {x : A | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x}
    (∀ x ∈ P, x ^ 2 ∈ P) ∧
    (Algebra.adjoin K P = ⊤ →
      ∀ φ : A →ₗ[K] K, φ 1 = 0 →
        ∀ a : A, LinearMap.mul' K K (TensorProduct.map φ φ (Coalgebra.comul (R := K) a)) = 0) := by
  intro P
  refine ⟨?_, ?_⟩
  · intro x hx
    show Coalgebra.comul (R := K) (x ^ 2) = (x ^ 2) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (x ^ 2)
    rw [sq, Bialgebra.comul_mul, hx, add_mul, mul_add, mul_add]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← sq]
    have hxx : x ⊗ₜ[K] x + x ⊗ₜ[K] x = 0 := char2_add_self h2 (x ⊗ₜ[K] x)
    calc
      ((x ^ 2) ⊗ₜ[K] 1 + x ⊗ₜ[K] x) + (x ⊗ₜ[K] x + 1 ⊗ₜ[K] (x ^ 2))
          = (x ^ 2) ⊗ₜ[K] 1 + (x ⊗ₜ[K] x + x ⊗ₜ[K] x) + 1 ⊗ₜ[K] (x ^ 2) := by abel
      _ = (x ^ 2) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (x ^ 2) := by rw [hxx, add_zero]
  · intro hgen φ hφ1
    let ψ : A →ₗ[K] K := (LinearMap.mul' K K).comp
      ((TensorProduct.map φ φ).comp (Coalgebra.comul (R := K)))
    have hlist : ∀ l : List A, (∀ g ∈ l, g ∈ P) → ψ l.prod = 0 := by
      intro l hl
      cases l with
      | nil =>
        simp [ψ, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hφ1]
      | cons g t =>
        have hcom := comul_list_prod (K := K) (g :: t) hl
        have hψ : ψ (g :: t).prod =
            ((splits (g :: t)).map (fun p => φ p.1 * φ p.2)).sum := by
          simp only [ψ, LinearMap.comp_apply, hcom, map_list_sum, List.map_map]
          rfl
        rw [hψ]
        simp only [splits, List.map_append, List.sum_append, List.map_map]
        have heq : ((splits t).map ((fun p : A × A => φ p.1 * φ p.2) ∘ fun p => (p.1, g * p.2))).sum =
            ((splits t).map ((fun p : A × A => φ p.1 * φ p.2) ∘ fun p => (g * p.1, p.2))).sum := by
          rw [← List.sum_reverse, ← List.map_reverse, splits_reverse, List.map_map]
          congr 1
          apply List.map_congr_left
          intro p _
          simp [mul_comm]
        rw [heq]
        exact char2_add_self h2 _
    let L : Submodule K A := Submodule.span K {a : A | ∃ l : List A, (∀ g ∈ l, g ∈ P) ∧ a = l.prod}
    let S : Subalgebra K A :=
      { carrier := L
        mul_mem' := fun {a b} ha hb => by
          induction ha using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨l1, hl1, rfl⟩
            induction hb using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨l2, hl2, rfl⟩
              apply Submodule.subset_span
              refine ⟨l1 ++ l2, ?_, (List.prod_append).symm⟩
              intro g hg
              rcases List.mem_append.mp hg with h | h
              · exact hl1 g h
              · exact hl2 g h
            | zero => simp
            | add y1 y2 _ _ ih1 ih2 => rw [mul_add]; exact L.add_mem ih1 ih2
            | smul r y _ ih => rw [mul_smul_comm]; exact L.smul_mem r ih
          | zero => simp
          | add x1 x2 _ _ ih1 ih2 => rw [add_mul]; exact L.add_mem ih1 ih2
          | smul r x _ ih => rw [smul_mul_assoc]; exact L.smul_mem r ih
        add_mem' := fun ha hb => L.add_mem ha hb
        algebraMap_mem' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one]
          apply L.smul_mem r
          apply Submodule.subset_span
          refine ⟨[], ?_, rfl⟩
          intro _ h
          cases h }
    have hPsub : Algebra.adjoin K P ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      apply Submodule.subset_span
      refine ⟨[x], ?_, by simp⟩
      intro g hg
      rw [List.mem_singleton.mp hg]
      exact hx
    rw [hgen] at hPsub
    intro a
    have haL : a ∈ L := hPsub (Algebra.mem_top : a ∈ (⊤ : Subalgebra K A))
    change ψ a = 0
    induction haL using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨l, hl, rfl⟩
      exact hlist l hl
    | zero => exact map_zero ψ
    | add x y _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | smul r x _ ih => rw [map_smul, ih, smul_zero]

private structure Gamma4 (K : Type) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K

namespace Gamma4

variable {K : Type} [Field K]

omit [Field K] in
private lemma mk_ext {a b : Gamma4 K}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b
  simp only [Gamma4.mk.injEq]
  exact ⟨h0, h1, h2, h3⟩

private instance : Zero (Gamma4 K) := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One (Gamma4 K) := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add (Gamma4 K) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
private instance : Neg (Gamma4 K) :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
private instance : Sub (Gamma4 K) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
private instance : SMul K (Gamma4 K) :=
  ⟨fun r a => ⟨r * a.c0, r * a.c1, r * a.c2, r * a.c3⟩⟩
private instance : Mul (Gamma4 K) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0,
     a.c0 * b.c1 + a.c1 * b.c0,
     a.c0 * b.c2 + a.c2 * b.c0,
     a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩⟩

@[simp] private lemma zero_c0 : (0 : Gamma4 K).c0 = 0 := rfl
@[simp] private lemma zero_c1 : (0 : Gamma4 K).c1 = 0 := rfl
@[simp] private lemma zero_c2 : (0 : Gamma4 K).c2 = 0 := rfl
@[simp] private lemma zero_c3 : (0 : Gamma4 K).c3 = 0 := rfl
@[simp] private lemma one_c0 : (1 : Gamma4 K).c0 = 1 := rfl
@[simp] private lemma one_c1 : (1 : Gamma4 K).c1 = 0 := rfl
@[simp] private lemma one_c2 : (1 : Gamma4 K).c2 = 0 := rfl
@[simp] private lemma one_c3 : (1 : Gamma4 K).c3 = 0 := rfl
@[simp] private lemma add_c0 (a b : Gamma4 K) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma add_c1 (a b : Gamma4 K) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma add_c2 (a b : Gamma4 K) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma add_c3 (a b : Gamma4 K) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] private lemma neg_c0 (a : Gamma4 K) : (-a).c0 = -a.c0 := rfl
@[simp] private lemma neg_c1 (a : Gamma4 K) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma neg_c2 (a : Gamma4 K) : (-a).c2 = -a.c2 := rfl
@[simp] private lemma neg_c3 (a : Gamma4 K) : (-a).c3 = -a.c3 := rfl
@[simp] private lemma sub_c0 (a b : Gamma4 K) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private lemma sub_c1 (a b : Gamma4 K) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma sub_c2 (a b : Gamma4 K) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] private lemma sub_c3 (a b : Gamma4 K) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] private lemma smul_c0 (r : K) (a : Gamma4 K) : (r • a).c0 = r * a.c0 := rfl
@[simp] private lemma smul_c1 (r : K) (a : Gamma4 K) : (r • a).c1 = r * a.c1 := rfl
@[simp] private lemma smul_c2 (r : K) (a : Gamma4 K) : (r • a).c2 = r * a.c2 := rfl
@[simp] private lemma smul_c3 (r : K) (a : Gamma4 K) : (r • a).c3 = r * a.c3 := rfl
@[simp] private lemma mul_c0 (a b : Gamma4 K) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private lemma mul_c1 (a b : Gamma4 K) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] private lemma mul_c2 (a b : Gamma4 K) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl
@[simp] private lemma mul_c3 (a b : Gamma4 K) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl

private instance : CommRing (Gamma4 K) where
  add_assoc a b c := by apply mk_ext <;> simp [add_assoc]
  zero_add a := by apply mk_ext <;> simp
  add_zero a := by apply mk_ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply mk_ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by apply mk_ext <;> simp
  sub_eq_add_neg a b := by apply mk_ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply mk_ext <;> simp <;> ring
  one_mul a := by apply mk_ext <;> simp
  mul_one a := by apply mk_ext <;> simp
  left_distrib a b c := by apply mk_ext <;> simp <;> ring
  right_distrib a b c := by apply mk_ext <;> simp <;> ring
  zero_mul a := by apply mk_ext <;> simp
  mul_zero a := by apply mk_ext <;> simp
  mul_comm a b := by apply mk_ext <;> simp <;> ring

private instance : Algebra K (Gamma4 K) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => by apply mk_ext <;> simp
      map_zero' := rfl
      map_add' := fun r s => by apply mk_ext <;> simp }
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r a := by apply mk_ext <;> simp

private def e0 : Gamma4 K := ⟨1, 0, 0, 0⟩
private def e1 : Gamma4 K := ⟨0, 1, 0, 0⟩
private def e2 : Gamma4 K := ⟨0, 0, 1, 0⟩
private def e3 : Gamma4 K := ⟨0, 0, 0, 1⟩

private lemma decomp (a : Gamma4 K) :
    a = a.c0 • e0 + a.c1 • e1 + a.c2 • e2 + a.c3 • e3 := by
  apply mk_ext <;> simp [e0, e1, e2, e3]

private def Δ : Gamma4 K →ₗ[K] Gamma4 K ⊗[K] Gamma4 K where
  toFun a :=
    a.c0 • (e0 ⊗ₜ[K] e0) +
    a.c1 • (e1 ⊗ₜ[K] e0 + e0 ⊗ₜ[K] e1) +
    a.c2 • (e2 ⊗ₜ[K] e0 + e1 ⊗ₜ[K] e1 + e0 ⊗ₜ[K] e2) +
    a.c3 • (e3 ⊗ₜ[K] e0 + e2 ⊗ₜ[K] e1 + e1 ⊗ₜ[K] e2 + e0 ⊗ₜ[K] e3)
  map_add' a b := by
    simp only [add_c0, add_c1, add_c2, add_c3, add_smul]
    abel
  map_smul' r a := by
    simp only [smul_c0, smul_c1, smul_c2, smul_c3, RingHom.id_apply, smul_add, mul_smul]

private def ε : Gamma4 K →ₗ[K] K where
  toFun a := a.c0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma Δ_e0 : Δ (e0 : Gamma4 K) = e0 ⊗ₜ[K] e0 := by simp [Δ, e0]
private lemma Δ_e1 : Δ (e1 : Gamma4 K) = e1 ⊗ₜ[K] e0 + e0 ⊗ₜ[K] e1 := by simp [Δ, e1]
private lemma Δ_e2 : Δ (e2 : Gamma4 K) = e2 ⊗ₜ[K] e0 + e1 ⊗ₜ[K] e1 + e0 ⊗ₜ[K] e2 := by
  simp [Δ, e2]
private lemma Δ_e3 :
    Δ (e3 : Gamma4 K) = e3 ⊗ₜ[K] e0 + e2 ⊗ₜ[K] e1 + e1 ⊗ₜ[K] e2 + e0 ⊗ₜ[K] e3 := by
  simp [Δ, e3]

private lemma ε_e0 : ε (e0 : Gamma4 K) = 1 := rfl
private lemma ε_e1 : ε (e1 : Gamma4 K) = 0 := rfl
private lemma ε_e2 : ε (e2 : Gamma4 K) = 0 := rfl
private lemma ε_e3 : ε (e3 : Gamma4 K) = 0 := rfl

private lemma ext_basis {M : Type} [AddCommGroup M] [Module K M]
    (f g : Gamma4 K →ₗ[K] M)
    (h0 : f e0 = g e0) (h1 : f e1 = g e1) (h2 : f e2 = g e2) (h3 : f e3 = g e3) :
    f = g := by
  ext a
  conv_lhs => rw [decomp a]
  conv_rhs => rw [decomp a]
  simp only [map_add, map_smul, h0, h1, h2, h3]

private local instance coalg : Coalgebra K (Gamma4 K) where
  comul := Δ
  counit := ε
  coassoc := by
    apply ext_basis
    · simp [Δ_e0]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Δ_e0, Δ_e1,
        map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Δ_e0, Δ_e1, Δ_e2,
        map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Δ_e0, Δ_e1, Δ_e2, Δ_e3,
        map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
      abel
  rTensor_counit_comp_comul := by
    apply ext_basis
    · simp [Δ_e0, ε_e0]
    · simp [Δ_e1, ε_e0, ε_e1]
    · simp [Δ_e2, ε_e0, ε_e1, ε_e2]
    · simp [Δ_e3, ε_e0, ε_e1, ε_e2, ε_e3]
  lTensor_counit_comp_comul := by
    apply ext_basis
    · simp [Δ_e0, ε_e0]
    · simp [Δ_e1, ε_e0, ε_e1]
    · simp [Δ_e2, ε_e0, ε_e1, ε_e2]
    · simp [Δ_e3, ε_e0, ε_e1, ε_e2, ε_e3]

private lemma e0_eq_one : (e0 : Gamma4 K) = 1 := rfl
private lemma e1_mul_e1 : (e1 : Gamma4 K) * e1 = 0 := by apply mk_ext <;> simp [e1]
private lemma e1_mul_e2 : (e1 : Gamma4 K) * e2 = e3 := by apply mk_ext <;> simp [e1, e2, e3]
private lemma e2_mul_e1 : (e2 : Gamma4 K) * e1 = e3 := by apply mk_ext <;> simp [e1, e2, e3]
private lemma e2_mul_e2 : (e2 : Gamma4 K) * e2 = 0 := by apply mk_ext <;> simp [e2]
private lemma e1_mul_e3 : (e1 : Gamma4 K) * e3 = 0 := by apply mk_ext <;> simp [e1, e3]
private lemma e3_mul_e1 : (e3 : Gamma4 K) * e1 = 0 := by apply mk_ext <;> simp [e1, e3]
private lemma e2_mul_e3 : (e2 : Gamma4 K) * e3 = 0 := by apply mk_ext <;> simp [e2, e3]
private lemma e3_mul_e2 : (e3 : Gamma4 K) * e2 = 0 := by apply mk_ext <;> simp [e2, e3]
private lemma e3_mul_e3 : (e3 : Gamma4 K) * e3 = 0 := by apply mk_ext <;> simp [e3]

private lemma Δ_mul_basis (h2 : (2 : K) = 0) :
    ∀ a b : Gamma4 K, Δ (a * b) = Δ a * Δ b := by
  have h11 : Δ (e1 * e1 : Gamma4 K) = Δ e1 * Δ e1 := by
    rw [e1_mul_e1, map_zero, Δ_e1]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one,
      mul_one, one_mul, e1_mul_e1, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      zero_add, add_zero]
    exact (char2_add_self h2 (v := (e1 : Gamma4 K) ⊗ₜ[K] e1)).symm
  have h12 : Δ (e1 * e2 : Gamma4 K) = Δ e1 * Δ e2 := by
    rw [e1_mul_e2, Δ_e3, Δ_e1, Δ_e2]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one,
      mul_one, one_mul, e1_mul_e1, e1_mul_e2, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      add_zero]
    abel
  have h22 : Δ (e2 * e2 : Gamma4 K) = Δ e2 * Δ e2 := by
    rw [e2_mul_e2, map_zero, Δ_e2]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one,
      mul_one, one_mul, e1_mul_e1, e1_mul_e2, e2_mul_e1, e2_mul_e2,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
    have hA := char2_add_self h2 (v := (e2 : Gamma4 K) ⊗ₜ[K] (e2 : Gamma4 K))
    have hB := char2_add_self h2 (v := (e3 : Gamma4 K) ⊗ₜ[K] (e1 : Gamma4 K))
    have hC := char2_add_self h2 (v := (e1 : Gamma4 K) ⊗ₜ[K] (e3 : Gamma4 K))
    calc
      (0 : Gamma4 K ⊗[K] Gamma4 K) = ((e3 : Gamma4 K) ⊗ₜ[K] e1 + e3 ⊗ₜ[K] e1) + (e2 ⊗ₜ[K] e2 + e2 ⊗ₜ[K] e2) +
          (e1 ⊗ₜ[K] e3 + e1 ⊗ₜ[K] e3) := by rw [hA, hB, hC, add_zero, add_zero]
      _ = _ := by abel
  have h13 : Δ (e1 * e3 : Gamma4 K) = Δ e1 * Δ e3 := by
    rw [e1_mul_e3, map_zero, Δ_e1, Δ_e3]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one,
      mul_one, one_mul, e1_mul_e1, e1_mul_e2, e1_mul_e3,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
    have hA := char2_add_self h2 (v := (e3 : Gamma4 K) ⊗ₜ[K] (e1 : Gamma4 K))
    have hB := char2_add_self h2 (v := (e1 : Gamma4 K) ⊗ₜ[K] (e3 : Gamma4 K))
    calc
      (0 : Gamma4 K ⊗[K] Gamma4 K) = ((e3 : Gamma4 K) ⊗ₜ[K] e1 + e3 ⊗ₜ[K] e1) + (e1 ⊗ₜ[K] e3 + e1 ⊗ₜ[K] e3) := by
        rw [hA, hB, add_zero]
      _ = _ := by abel
  have h23 : Δ (e2 * e3 : Gamma4 K) = Δ e2 * Δ e3 := by
    rw [e2_mul_e3, map_zero, Δ_e2, Δ_e3]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one,
      mul_one, one_mul, e1_mul_e1, e1_mul_e2, e2_mul_e1, e2_mul_e2, e1_mul_e3, e2_mul_e3,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
    have hA := char2_add_self h2 (v := (e3 : Gamma4 K) ⊗ₜ[K] (e2 : Gamma4 K))
    have hB := char2_add_self h2 (v := (e2 : Gamma4 K) ⊗ₜ[K] (e3 : Gamma4 K))
    calc
      (0 : Gamma4 K ⊗[K] Gamma4 K) = ((e3 : Gamma4 K) ⊗ₜ[K] e2 + e3 ⊗ₜ[K] e2) + (e2 ⊗ₜ[K] e3 + e2 ⊗ₜ[K] e3) := by
        rw [hA, hB, add_zero]
      _ = _ := by abel
  have h33 : Δ (e3 * e3 : Gamma4 K) = Δ e3 * Δ e3 := by
    rw [e3_mul_e3, map_zero, Δ_e3]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e0_eq_one,
      mul_one, one_mul, e1_mul_e1, e1_mul_e2, e2_mul_e1, e2_mul_e2, e1_mul_e3, e3_mul_e1,
      e2_mul_e3, e3_mul_e2, e3_mul_e3,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
    have hA := char2_add_self h2 (v := (e3 : Gamma4 K) ⊗ₜ[K] (e3 : Gamma4 K))
    calc
      (0 : Gamma4 K ⊗[K] Gamma4 K) = ((e3 : Gamma4 K) ⊗ₜ[K] e3 + e3 ⊗ₜ[K] e3) + ((e3 : Gamma4 K) ⊗ₜ[K] e3 + e3 ⊗ₜ[K] e3) := by
        rw [hA, add_zero]
      _ = _ := by abel
  intro a b
  have h0x : ∀ x : Gamma4 K, Δ (e0 * x) = Δ e0 * Δ x := fun x => by
    rw [e0_eq_one, one_mul, ← e0_eq_one, Δ_e0, e0_eq_one, ← Algebra.TensorProduct.one_def, one_mul]
  have hx0 : ∀ x : Gamma4 K, Δ (x * e0) = Δ x * Δ e0 := fun x => by
    rw [e0_eq_one, mul_one, ← e0_eq_one, Δ_e0, e0_eq_one, ← Algebra.TensorProduct.one_def, mul_one]
  have h21 : Δ (e2 * e1 : Gamma4 K) = Δ e2 * Δ e1 := by rw [mul_comm, h12, mul_comm]
  have h31 : Δ (e3 * e1 : Gamma4 K) = Δ e3 * Δ e1 := by rw [mul_comm, h13, mul_comm]
  have h32 : Δ (e3 * e2 : Gamma4 K) = Δ e3 * Δ e2 := by rw [mul_comm, h23, mul_comm]
  conv_lhs => rw [decomp a, decomp b]
  conv_rhs => rw [decomp a, decomp b]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
    h0x, hx0, h11, h12, h21, h22, h13, h31, h23, h32, h33]

private lemma antipode_rTensor_eq (h2 : (2 : K) = 0) :
    (LinearMap.mul' K (Gamma4 K)).comp
      ((LinearMap.rTensor (Gamma4 K) LinearMap.id).comp Δ) =
    (Algebra.linearMap K (Gamma4 K)).comp ε := by
  apply ext_basis
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.rTensor (Gamma4 K) LinearMap.id (Δ e0)) =
      Algebra.linearMap K (Gamma4 K) (ε e0)
    rw [Δ_e0, ε_e0, LinearMap.rTensor_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
      e0_eq_one, mul_one, Algebra.linearMap_apply, map_one]
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.rTensor (Gamma4 K) LinearMap.id (Δ e1)) =
      Algebra.linearMap K (Gamma4 K) (ε e1)
    rw [Δ_e1, ε_e1, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.id_apply, LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      e0_eq_one, mul_one, one_mul, map_zero]
    exact char2_add_self h2 (v := (e1 : Gamma4 K))
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.rTensor (Gamma4 K) LinearMap.id (Δ e2)) =
      Algebra.linearMap K (Gamma4 K) (ε e2)
    rw [Δ_e2, ε_e2, map_add, map_add, map_add, map_add,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      e0_eq_one, mul_one, one_mul, e1_mul_e1, add_zero, map_zero]
    exact char2_add_self h2 (v := (e2 : Gamma4 K))
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.rTensor (Gamma4 K) LinearMap.id (Δ e3)) =
      Algebra.linearMap K (Gamma4 K) (ε e3)
    rw [Δ_e3, ε_e3, map_add, map_add, map_add, map_add, map_add, map_add,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      LinearMap.mul'_apply, e0_eq_one, mul_one, one_mul, e2_mul_e1, e1_mul_e2, map_zero]
    have hA : (e3 : Gamma4 K) + e3 = 0 := char2_add_self h2 (v := (e3 : Gamma4 K))
    rw [hA, zero_add, hA]

private lemma antipode_lTensor_eq (h2 : (2 : K) = 0) :
    (LinearMap.mul' K (Gamma4 K)).comp
      ((LinearMap.lTensor (Gamma4 K) LinearMap.id).comp Δ) =
    (Algebra.linearMap K (Gamma4 K)).comp ε := by
  apply ext_basis
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.lTensor (Gamma4 K) LinearMap.id (Δ e0)) =
      Algebra.linearMap K (Gamma4 K) (ε e0)
    rw [Δ_e0, ε_e0, LinearMap.lTensor_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
      e0_eq_one, mul_one, Algebra.linearMap_apply, map_one]
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.lTensor (Gamma4 K) LinearMap.id (Δ e1)) =
      Algebra.linearMap K (Gamma4 K) (ε e1)
    rw [Δ_e1, ε_e1, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.id_apply, LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      e0_eq_one, mul_one, one_mul, map_zero]
    exact char2_add_self h2 (v := (e1 : Gamma4 K))
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.lTensor (Gamma4 K) LinearMap.id (Δ e2)) =
      Algebra.linearMap K (Gamma4 K) (ε e2)
    rw [Δ_e2, ε_e2, map_add, map_add, map_add, map_add,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      e0_eq_one, mul_one, one_mul, e1_mul_e1, add_zero, map_zero]
    exact char2_add_self h2 (v := (e2 : Gamma4 K))
  · change LinearMap.mul' K (Gamma4 K) (LinearMap.lTensor (Gamma4 K) LinearMap.id (Δ e3)) =
      Algebra.linearMap K (Gamma4 K) (ε e3)
    rw [Δ_e3, ε_e3, map_add, map_add, map_add, map_add, map_add, map_add,
      LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
      LinearMap.id_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply,
      LinearMap.mul'_apply, e0_eq_one, mul_one, one_mul, e2_mul_e1, e1_mul_e2, map_zero]
    have hA : (e3 : Gamma4 K) + e3 = 0 := char2_add_self h2 (v := (e3 : Gamma4 K))
    rw [hA, zero_add, hA]

private lemma exists_counterexample (h2 : (2 : K) = 0) :
    ∃ (Γ : Type) (_ : CommRing Γ) (_ : HopfAlgebra K Γ),
      (∀ a : Γ, TensorProduct.comm K Γ Γ (Coalgebra.comul (R := K) a) =
        Coalgebra.comul (R := K) a) ∧
      Algebra.adjoin K {x : Γ | Coalgebra.comul (R := K) x = x ⊗ₜ[K] 1 + 1 ⊗ₜ[K] x} ≠ ⊤ := by
  let : Bialgebra K (Gamma4 K) :=
    Bialgebra.mk' K (Gamma4 K) rfl (fun {_ _} => rfl)
      (by
        change Δ (1 : Gamma4 K) = 1
        rw [← e0_eq_one, Δ_e0, e0_eq_one, Algebra.TensorProduct.one_def])
      (fun {a b} => Δ_mul_basis h2 a b)
  let hopfInst : HopfAlgebra K (Gamma4 K) :=
    { toBialgebra := inferInstance
      antipode := LinearMap.id
      mul_antipode_rTensor_comul := antipode_rTensor_eq h2
      mul_antipode_lTensor_comul := antipode_lTensor_eq h2 }
  refine ⟨Gamma4 K, inferInstance, hopfInst, ?_, ?_⟩
  · have hfn : (TensorProduct.comm K (Gamma4 K) (Gamma4 K)).toLinearMap ∘ₗ Δ = Δ := by
      apply ext_basis
      · simp [Δ_e0]
      · simp [Δ_e1, add_comm]
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Δ_e2, map_add,
          TensorProduct.comm_tmul]
        abel
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Δ_e3, map_add,
          TensorProduct.comm_tmul]
        abel
    intro a
    exact LinearMap.congr_fun hfn a
  · intro hgen
    let φ : Gamma4 K →ₗ[K] K :=
      { toFun := fun a => a.c1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h0 := (@part3_general K (Gamma4 K) _ h2 _ hopfInst).2 hgen φ rfl e2
    change LinearMap.mul' K K (TensorProduct.map φ φ (Δ e2)) = 0 at h0
    rw [Δ_e2] at h0
    simp [φ, e0, e1, e2] at h0

end Gamma4

end Part3

section Part4

open Polynomial

private noncomputable def polyComul : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ :=
  Polynomial.aeval (X ⊗ₜ[ℤ] (1 : Polynomial ℤ) + (1 : Polynomial ℤ) ⊗ₜ[ℤ] X)

private noncomputable def polyCounit : Polynomial ℤ →ₐ[ℤ] ℤ :=
  Polynomial.aeval (0 : ℤ)

private noncomputable def polyAntipode : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ :=
  Polynomial.aeval (-X : Polynomial ℤ)

private noncomputable local instance polyBialg : Bialgebra ℤ (Polynomial ℤ) :=
  Bialgebra.ofAlgHom polyComul polyCounit
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, polyComul, aeval_X, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (by
      apply Polynomial.algHom_ext
      simp [polyComul, polyCounit])
    (by
      apply Polynomial.algHom_ext
      simp [polyComul, polyCounit])

private noncomputable local instance polyHopf : HopfAlgebra ℤ (Polynomial ℤ) :=
  letI : Bialgebra ℤ (Polynomial ℤ) := polyBialg
  HopfAlgebra.ofAlgHom polyAntipode
    (by
      apply Polynomial.algHom_ext
      change (Algebra.TensorProduct.lift polyAntipode (AlgHom.id ℤ ℤ[X]) fun _ => Commute.all _)
        (polyComul X) = algebraMap ℤ ℤ[X] (polyCounit X)
      simp [polyComul, polyCounit, polyAntipode])
    (by
      apply Polynomial.algHom_ext
      change (Algebra.TensorProduct.lift (AlgHom.id ℤ ℤ[X]) polyAntipode fun _ _ => Commute.all _ _)
        (polyComul X) = algebraMap ℤ ℤ[X] (polyCounit X)
      simp [polyComul, polyCounit, polyAntipode])

private lemma poly_comul_X_pow (n : ℕ) :
    polyComul (X ^ n) =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℤ) • ((X ^ i) ⊗ₜ[ℤ] (X ^ (n - i))) := by
  rw [map_pow]
  simp only [polyComul, aeval_X]
  rw [add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul : ((X : Polynomial ℤ) ⊗ₜ[ℤ] (1 : Polynomial ℤ)) ^ i * ((1 : Polynomial ℤ) ⊗ₜ[ℤ] (X : Polynomial ℤ)) ^ (n - i) =
      (X ^ i) ⊗ₜ[ℤ] (X ^ (n - i)) := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_pow, mul_one, one_mul]
  rw [hmul, mul_comm, ← nsmul_eq_mul, ← natCast_zsmul]

private lemma two_dvd_choose_odd (i j : ℕ) (hi : i % 2 = 1) (hj : j % 2 = 1) :
    2 ∣ Nat.choose (i + j) i := by
  have hi_pos : 0 < i := by omega
  have h1 := Nat.add_one_mul_choose_eq (i + j - 1) (i - 1)
  have heq1 : i + j - 1 + 1 = i + j := by omega
  have heq2 : i - 1 + 1 = i := by omega
  rw [heq1, heq2] at h1
  have heven : 2 ∣ (i + j) * Nat.choose (i + j - 1) (i - 1) := by
    have : 2 ∣ (i + j) := by omega
    exact dvd_mul_of_dvd_left this _
  rw [h1] at heven
  have hcop : Nat.Coprime 2 i := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  exact hcop.dvd_of_dvd_mul_right heven

private lemma pow_two_div_step (n i : ℕ) (hi : i ≤ n) :
    (2 : ℤ) ^ ((i + 1) / 2 + (n - i + 1) / 2) ∣
      (2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n i : ℤ) := by
  by_cases hodd : i % 2 = 1 ∧ (n - i) % 2 = 1
  · have hexp : (i + 1) / 2 + (n - i + 1) / 2 = (n + 1) / 2 + 1 := by omega
    rw [hexp, pow_succ]
    apply mul_dvd_mul_left
    have hd := two_dvd_choose_odd i (n - i) hodd.1 hodd.2
    rw [Nat.add_sub_cancel' hi] at hd
    exact_mod_cast hd
  · have hexp : (i + 1) / 2 + (n - i + 1) / 2 = (n + 1) / 2 := by omega
    rw [hexp]
    exact dvd_mul_right _ _

private def BSub : Subalgebra ℤ (Polynomial ℤ) where
  carrier := {f : Polynomial ℤ | ∀ n : ℕ, (2 : ℤ) ^ ((n + 1) / 2) ∣ f.coeff n}
  mul_mem' := fun {f g} hf hg n => by
    rw [Polynomial.coeff_mul]
    refine Finset.dvd_sum fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hd1 := hf p.1
    have hd2 := hg p.2
    have hmul := mul_dvd_mul hd1 hd2
    rw [← pow_add] at hmul
    have hle : (n + 1) / 2 ≤ (p.1 + 1) / 2 + (p.2 + 1) / 2 := by omega
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hle) hmul
  add_mem' := fun {f g} hf hg n => by
    rw [Polynomial.coeff_add]
    exact dvd_add (hf n) (hg n)
  algebraMap_mem' := fun r n => by
    rw [Polynomial.algebraMap_eq, Polynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · exact dvd_zero _

private noncomputable def bGen (n : ℕ) : BSub :=
  ⟨(2 : ℤ) ^ ((n + 1) / 2) • X ^ n, fun k => by
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; simp
    · simp⟩

private noncomputable def bCoord (n : ℕ) : BSub →ₗ[ℤ] ℤ where
  toFun f := f.1.coeff n / (2 : ℤ) ^ ((n + 1) / 2)
  map_add' f g := by
    change (f.1.coeff n + g.1.coeff n) / (2 : ℤ) ^ ((n + 1) / 2) = _
    exact Int.add_ediv_of_dvd_left (f.2 n)
  map_smul' r f := by
    change (r * f.1.coeff n) / (2 : ℤ) ^ ((n + 1) / 2) = r * (f.1.coeff n / (2 : ℤ) ^ ((n + 1) / 2))
    exact Int.mul_ediv_assoc r (f.2 n)

private lemma bCoord_mul_pow (f : BSub) (n : ℕ) :
    bCoord n f * (2 : ℤ) ^ ((n + 1) / 2) = f.1.coeff n :=
  Int.ediv_mul_cancel (f.2 n)

private lemma bCoord_bGen (a b : ℕ) : bCoord a (bGen b) = if a = b then 1 else 0 := by
  change ((2 : ℤ) ^ ((b + 1) / 2) • (X ^ b : Polynomial ℤ)).coeff a /
    (2 : ℤ) ^ ((a + 1) / 2) = if a = b then 1 else 0
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
  by_cases h : a = b
  · subst h
    have hpos : (2 : ℤ) ^ ((a + 1) / 2) ≠ 0 := by positivity
    simp [Int.ediv_self hpos]
  · simp [h]

private lemma bSub_decomp (f : BSub) :
    f = ∑ n ∈ f.1.support, bCoord n f • bGen n := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  conv_lhs => rw [f.1.as_sum_support]
  refine Finset.sum_congr rfl fun n _ => ?_
  change Polynomial.monomial n (f.1.coeff n) =
    bCoord n f • ((2 : ℤ) ^ ((n + 1) / 2) • X ^ n)
  rw [smul_smul, bCoord_mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]

private lemma bSub_ext {M : Type} [AddCommGroup M] [Module ℤ M]
    (F G : BSub →ₗ[ℤ] M) (h : ∀ n : ℕ, F (bGen n) = G (bGen n)) : F = G := by
  ext f
  conv_lhs => rw [bSub_decomp f]
  conv_rhs => rw [bSub_decomp f]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ => by rw [F.map_smul, G.map_smul, h]

private def cCoeff (n i : ℕ) : ℤ :=
  ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n i : ℤ)) /
    (2 : ℤ) ^ ((i + 1) / 2 + (n - i + 1) / 2)

private lemma cCoeff_mul (n i : ℕ) (hi : i ≤ n) :
    cCoeff n i * (2 : ℤ) ^ ((i + 1) / 2 + (n - i + 1) / 2) =
      (2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n i : ℤ) :=
  Int.ediv_mul_cancel (pow_two_div_step n i hi)

private lemma cCoeff_assoc (n i j : ℕ) (hij : i + j ≤ n) :
    cCoeff n (i + j) * cCoeff (i + j) i = cCoeff n i * cCoeff (n - i) j := by
  have hi : i ≤ n := by omega
  have hj : j ≤ n - i := by omega
  have hi2 : i ≤ i + j := Nat.le_add_right i j
  have hpos : (2 : ℤ) ^ ((i + 1) / 2 + (j + 1) / 2 + (n - (i + j) + 1) / 2) *
      (2 : ℤ) ^ ((i + j + 1) / 2) * (2 : ℤ) ^ ((n - i + 1) / 2) ≠ 0 := by positivity
  apply mul_right_cancel₀ hpos
  have h1 := cCoeff_mul n (i + j) hij
  have h2 := cCoeff_mul (i + j) i hi2
  have h3 := cCoeff_mul n i hi
  have h4 := cCoeff_mul (n - i) j hj
  have hsub1 : i + j - i = j := Nat.add_sub_cancel_left i j
  have hsub2 : n - i - j = n - (i + j) := Nat.sub_sub n i j
  rw [hsub1] at h2
  rw [hsub2] at h4
  have hch : (Nat.choose n (i + j) : ℤ) * (Nat.choose (i + j) i : ℤ) =
      (Nat.choose n i : ℤ) * (Nat.choose (n - i) j : ℤ) := by
    have hnat := Nat.choose_mul (n := n) hi2
    rw [hsub1] at hnat
    exact_mod_cast hnat
  have hmid :
      ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n (i + j) : ℤ)) *
          ((2 : ℤ) ^ ((i + j + 1) / 2) * (Nat.choose (i + j) i : ℤ)) *
          (2 : ℤ) ^ ((n - i + 1) / 2) =
      ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n i : ℤ)) *
          ((2 : ℤ) ^ ((n - i + 1) / 2) * (Nat.choose (n - i) j : ℤ)) *
          (2 : ℤ) ^ ((i + j + 1) / 2) := by
    calc
      ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n (i + j) : ℤ)) *
            ((2 : ℤ) ^ ((i + j + 1) / 2) * (Nat.choose (i + j) i : ℤ)) *
            (2 : ℤ) ^ ((n - i + 1) / 2)
          = (2 : ℤ) ^ ((n + 1) / 2) * (2 : ℤ) ^ ((i + j + 1) / 2) * (2 : ℤ) ^ ((n - i + 1) / 2) *
            ((Nat.choose n (i + j) : ℤ) * (Nat.choose (i + j) i : ℤ)) := by ring
      _ = (2 : ℤ) ^ ((n + 1) / 2) * (2 : ℤ) ^ ((i + j + 1) / 2) * (2 : ℤ) ^ ((n - i + 1) / 2) *
            ((Nat.choose n i : ℤ) * (Nat.choose (n - i) j : ℤ)) := by rw [hch]
      _ = _ := by ring
  calc
    cCoeff n (i + j) * cCoeff (i + j) i *
        ((2 : ℤ) ^ ((i + 1) / 2 + (j + 1) / 2 + (n - (i + j) + 1) / 2) *
          (2 : ℤ) ^ ((i + j + 1) / 2) * (2 : ℤ) ^ ((n - i + 1) / 2))
        = (cCoeff n (i + j) * (2 : ℤ) ^ ((i + j + 1) / 2 + (n - (i + j) + 1) / 2)) *
          (cCoeff (i + j) i * (2 : ℤ) ^ ((i + 1) / 2 + (j + 1) / 2)) *
          (2 : ℤ) ^ ((n - i + 1) / 2) := by simp only [pow_add]; ring
    _ = ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n (i + j) : ℤ)) *
          ((2 : ℤ) ^ ((i + j + 1) / 2) * (Nat.choose (i + j) i : ℤ)) *
          (2 : ℤ) ^ ((n - i + 1) / 2) := by rw [h1, h2]
    _ = ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n i : ℤ)) *
          ((2 : ℤ) ^ ((n - i + 1) / 2) * (Nat.choose (n - i) j : ℤ)) *
          (2 : ℤ) ^ ((i + j + 1) / 2) := hmid
    _ = (cCoeff n i * (2 : ℤ) ^ ((i + 1) / 2 + (n - i + 1) / 2)) *
          (cCoeff (n - i) j * (2 : ℤ) ^ ((j + 1) / 2 + (n - (i + j) + 1) / 2)) *
          (2 : ℤ) ^ ((i + j + 1) / 2) := by rw [h3, h4]
    _ = cCoeff n i * cCoeff (n - i) j *
        ((2 : ℤ) ^ ((i + 1) / 2 + (j + 1) / 2 + (n - (i + j) + 1) / 2) *
          (2 : ℤ) ^ ((i + j + 1) / 2) * (2 : ℤ) ^ ((n - i + 1) / 2)) := by
          simp only [pow_add]; ring

private noncomputable def bComulAux (f : BSub) : BSub ⊗[ℤ] BSub :=
  ∑ n ∈ f.1.support,
    bCoord n f • ∑ i ∈ Finset.range (n + 1), cCoeff n i • (bGen i ⊗ₜ[ℤ] bGen (n - i))

private lemma bComulAux_bGen (n : ℕ) :
    bComulAux (bGen n) =
      ∑ i ∈ Finset.range (n + 1), cCoeff n i • (bGen i ⊗ₜ[ℤ] bGen (n - i)) := by
  have hsupp : (bGen n).1.support = {n} := by
    ext k
    simp only [Polynomial.mem_support_iff, Finset.mem_singleton]
    change ((2 : ℤ) ^ ((n + 1) / 2) • (X ^ n : Polynomial ℤ)).coeff k ≠ 0 ↔ k = n
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    by_cases h : k = n
    · subst h
      have hpos : (2 : ℤ) ^ ((k + 1) / 2) ≠ 0 := by positivity
      simp [hpos]
    · simp [h]
  simp only [bComulAux, hsupp, Finset.sum_singleton, bCoord_bGen, ↓reduceIte, one_smul]

private lemma map_bComulAux (f : BSub) :
    TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap (bComulAux f) =
      polyComul f.1 := by
  have h1 : TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap (bComulAux f) =
      ∑ n ∈ f.1.support, (f.1.coeff n) • polyComul (X ^ n) := by
    simp only [bComulAux, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, map_sum, poly_comul_X_pow, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_smul, TensorProduct.map_tmul]
    change bCoord n f • (cCoeff n i •
      (((2 : ℤ) ^ ((i + 1) / 2) • X ^ i) ⊗ₜ[ℤ] ((2 : ℤ) ^ ((n - i + 1) / 2) • X ^ (n - i)))) =
      f.1.coeff n • ((Nat.choose n i : ℤ) • ((X ^ i) ⊗ₜ[ℤ] (X ^ (n - i))))
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [smul_smul]
    congr 1
    calc
      bCoord n f * (cCoeff n i * ((2 : ℤ) ^ ((i + 1) / 2) * (2 : ℤ) ^ ((n - i + 1) / 2)))
          = bCoord n f * (cCoeff n i * (2 : ℤ) ^ ((i + 1) / 2 + (n - i + 1) / 2)) := by
            rw [pow_add]
      _ = bCoord n f * ((2 : ℤ) ^ ((n + 1) / 2) * (Nat.choose n i : ℤ)) := by
            rw [cCoeff_mul n i hle]
      _ = (bCoord n f * (2 : ℤ) ^ ((n + 1) / 2)) * (Nat.choose n i : ℤ) := by ring
      _ = f.1.coeff n * (Nat.choose n i : ℤ) := by rw [bCoord_mul_pow]
  rw [h1]
  conv_rhs => rw [f.1.as_sum_support, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]

private noncomputable def bEval (m n : ℕ) : BSub ⊗[ℤ] BSub →ₗ[ℤ] ℤ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x y : BSub => bCoord m x * bCoord n y)
      (fun x1 x2 y => by simp [add_mul])
      (fun r x y => by
        change bCoord m (r • x) * bCoord n y = r * (bCoord m x * bCoord n y)
        rw [map_smul, smul_eq_mul, mul_assoc])
      (fun x y1 y2 => by simp [mul_add])
      (fun r x y => by
        change bCoord m x * bCoord n (r • y) = r * (bCoord m x * bCoord n y)
        rw [map_smul, smul_eq_mul, mul_left_comm]))

private lemma bEval_tmul (m n : ℕ) (x y : BSub) :
    bEval m n (x ⊗ₜ[ℤ] y) = bCoord m x * bCoord n y := rfl

private noncomputable def polyEval (m n : ℕ) : Polynomial ℤ ⊗[ℤ] Polynomial ℤ →ₗ[ℤ] ℤ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun x y : Polynomial ℤ => x.coeff m * y.coeff n)
      (fun x1 x2 y => by simp [add_mul])
      (fun r x y => by simp [mul_assoc])
      (fun x y1 y2 => by simp [mul_add])
      (fun r x y => by simp [mul_left_comm]))

private lemma polyEval_tmul (m n : ℕ) (x y : Polynomial ℤ) :
    polyEval m n (x ⊗ₜ[ℤ] y) = x.coeff m * y.coeff n := rfl

private lemma bTensor_inj :
    Function.Injective (TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap) := by
  have hrep : ∀ u : BSub ⊗[ℤ] BSub,
      ∃ (S : Finset (ℕ × ℕ)),
        u = ∑ p ∈ S, bEval p.1 p.2 u • (bGen p.1 ⊗ₜ[ℤ] bGen p.2) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => exact ⟨∅, by simp⟩
    | tmul x y =>
      refine ⟨x.1.support ×ˢ y.1.support, ?_⟩
      conv_lhs => rw [bSub_decomp x, bSub_decomp y]
      rw [TensorProduct.sum_tmul]
      simp_rw [TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        smul_smul]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [bEval_tmul, mul_comm]
    | add u v ihu ihv =>
      rcases ihu with ⟨Su, hSu⟩
      rcases ihv with ⟨Sv, hSv⟩
      classical
      refine ⟨Su ∪ Sv, ?_⟩
      have hpad : ∀ (w : BSub ⊗[ℤ] BSub) (Sw S : Finset (ℕ × ℕ)), Sw ⊆ S →
          w = ∑ p ∈ Sw, bEval p.1 p.2 w • (bGen p.1 ⊗ₜ[ℤ] bGen p.2) →
          w = ∑ p ∈ S, bEval p.1 p.2 w • (bGen p.1 ⊗ₜ[ℤ] bGen p.2) := by
        intro w Sw S hsub hw
        conv_lhs => rw [hw]
        refine Finset.sum_subset hsub fun p _ hpSw => ?_
        have hzc : bEval p.1 p.2 w = 0 := by
          rw [hw, map_sum]
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : q ≠ p := fun h => hpSw (h ▸ hq)
          rw [map_smul, bEval_tmul, bCoord_bGen, bCoord_bGen]
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1.symm h2.symm)
            simp only [h1, h2, ↓reduceIte, mul_zero, smul_zero]
          · simp only [h1, ↓reduceIte, zero_mul, smul_zero]
        rw [hzc, zero_smul]
      conv_lhs =>
        rw [hpad u Su (Su ∪ Sv) Finset.subset_union_left hSu,
          hpad v Sv (Su ∪ Sv) Finset.subset_union_right hSv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_add, add_smul]
  intro t1 t2 ht
  rw [← sub_eq_zero]
  have h0 : TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap (t1 - t2) = 0 := by
    rw [map_sub, ht, sub_self]
  have hrel : ∀ (m n : ℕ) (u : BSub ⊗[ℤ] BSub),
      polyEval m n (TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap u) =
      ((2 : ℤ) ^ ((m + 1) / 2) * (2 : ℤ) ^ ((n + 1) / 2)) * bEval m n u := by
    intro m n u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.map_tmul, polyEval_tmul, bEval_tmul]
      change x.1.coeff m * y.1.coeff n =
        (2 : ℤ) ^ ((m + 1) / 2) * (2 : ℤ) ^ ((n + 1) / 2) * (bCoord m x * bCoord n y)
      rw [← bCoord_mul_pow x m, ← bCoord_mul_pow y n]
      ring
    | add u v ihu ihv =>
      rw [map_add, map_add, map_add, ihu, ihv, mul_add]
  rcases hrep (t1 - t2) with ⟨S, hS⟩
  rw [hS]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hev := congr_arg (polyEval p.1 p.2) h0
  rw [map_zero, hrel] at hev
  have hne : (2 : ℤ) ^ ((p.1 + 1) / 2) * (2 : ℤ) ^ ((p.2 + 1) / 2) ≠ 0 := by positivity
  rw [(mul_eq_zero.mp hev).resolve_left hne, zero_smul]

private noncomputable def bComul : BSub →ₗ[ℤ] BSub ⊗[ℤ] BSub where
  toFun := bComulAux
  map_add' x y := bTensor_inj (by rw [map_add, map_bComulAux, map_bComulAux, map_bComulAux,
    Subalgebra.coe_add, map_add])
  map_smul' r x := bTensor_inj (by rw [map_smul, map_bComulAux, map_bComulAux,
    Subalgebra.coe_smul, map_smul]; rfl)

private noncomputable def bCounit : BSub →ₗ[ℤ] ℤ :=
  polyCounit.toLinearMap.comp BSub.val.toLinearMap

private lemma bCounit_bGen (n : ℕ) : bCounit (bGen n) = if n = 0 then 1 else 0 := by
  change polyCounit ((2 : ℤ) ^ ((n + 1) / 2) • X ^ n) = if n = 0 then 1 else 0
  simp only [polyCounit, map_smul, map_pow, aeval_X, smul_eq_mul]
  cases n with
  | zero => simp
  | succ k => simp

private noncomputable def bAntipode : BSub →ₗ[ℤ] BSub where
  toFun f := ⟨polyAntipode f.1, fun n => by
    have hcoeff : (polyAntipode f.1).coeff n = (-1 : ℤ) ^ n * f.1.coeff n := by
      conv_lhs => rw [f.1.as_sum_support, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ k : ℕ, (polyAntipode (Polynomial.monomial k (f.1.coeff k))).coeff n =
          if k = n then (-1 : ℤ) ^ n * f.1.coeff n else 0 := by
        intro k
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
          map_smul, map_pow]
        simp only [polyAntipode, aeval_X]
        have hneg : (-X : Polynomial ℤ) ^ k = (-1 : ℤ) ^ k • X ^ k := by
          rw [← neg_one_smul ℤ (X : Polynomial ℤ), smul_pow]
        rw [hneg, Polynomial.coeff_smul, Polynomial.coeff_smul, Polynomial.coeff_X_pow]
        by_cases h : k = n
        · subst h; simp [mul_comm]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      by_cases hmem : n ∈ f.1.support
      · rw [Finset.sum_ite_eq' f.1.support n, if_pos hmem]
      · rw [Finset.sum_ite_eq' f.1.support n, if_neg hmem]
        have hc0 : f.1.coeff n = 0 := Polynomial.notMem_support_iff.mp hmem
        simp [hc0]
    rw [hcoeff]
    exact dvd_mul_of_dvd_right (f.2 n) _⟩
  map_add' x y := Subtype.ext (map_add polyAntipode x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul polyAntipode r x.1)

private noncomputable local instance bHopf : HopfAlgebra ℤ BSub :=
  letI : Coalgebra ℤ BSub :=
    { comul := bComul
      counit := bCounit
      coassoc := by
        apply bSub_ext
        intro n
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        change (TensorProduct.assoc ℤ BSub BSub BSub)
            (LinearMap.rTensor BSub bComul (bComulAux (bGen n))) =
          LinearMap.lTensor BSub bComul (bComulAux (bGen n))
        rw [bComulAux_bGen]
        have hassoc_sum : (TensorProduct.assoc ℤ BSub BSub BSub)
            (LinearMap.rTensor BSub bComul
              (∑ k ∈ Finset.range (n + 1), cCoeff n k • (bGen k ⊗ₜ[ℤ] bGen (n - k)))) =
            ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
              (cCoeff n k * cCoeff k i) •
                (bGen i ⊗ₜ[ℤ] (bGen (k - i) ⊗ₜ[ℤ] bGen (n - k))) := by
          let F : BSub ⊗[ℤ] BSub →ₗ[ℤ] BSub ⊗[ℤ] (BSub ⊗[ℤ] BSub) :=
            (TensorProduct.assoc ℤ BSub BSub BSub).toLinearMap.comp (LinearMap.rTensor BSub bComul)
          change F (∑ k ∈ Finset.range (n + 1), cCoeff n k • (bGen k ⊗ₜ[ℤ] bGen (n - k))) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [F.map_smul]
          change cCoeff n k • (TensorProduct.assoc ℤ BSub BSub BSub)
            (bComulAux (bGen k) ⊗ₜ[ℤ] bGen (n - k)) = _
          let Gk : BSub ⊗[ℤ] BSub →ₗ[ℤ] BSub ⊗[ℤ] (BSub ⊗[ℤ] BSub) :=
            (TensorProduct.assoc ℤ BSub BSub BSub).toLinearMap.comp
              ((TensorProduct.mk ℤ (BSub ⊗[ℤ] BSub) BSub).flip (bGen (n - k)))
          change cCoeff n k • Gk (bComulAux (bGen k)) = _
          rw [bComulAux_bGen, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Gk.map_smul, smul_smul]
          rfl
        have hlt_sum : LinearMap.lTensor BSub bComul
            (∑ i ∈ Finset.range (n + 1), cCoeff n i • (bGen i ⊗ₜ[ℤ] bGen (n - i))) =
            ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
              (cCoeff n i * cCoeff (n - i) j) •
                (bGen i ⊗ₜ[ℤ] (bGen j ⊗ₜ[ℤ] bGen (n - i - j))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, LinearMap.lTensor_tmul]
          change cCoeff n i • (bGen i ⊗ₜ[ℤ] bComulAux (bGen (n - i))) = _
          rw [bComulAux_bGen, TensorProduct.tmul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsm : bGen i ⊗ₜ[ℤ] (cCoeff (n - i) j • (bGen j ⊗ₜ[ℤ] bGen (n - i - j))) =
              cCoeff (n - i) j • (bGen i ⊗ₜ[ℤ] (bGen j ⊗ₜ[ℤ] bGen (n - i - j))) :=
            (TensorProduct.mk ℤ BSub (BSub ⊗[ℤ] BSub) (bGen i)).map_smul
              (cCoeff (n - i) j) (bGen j ⊗ₜ[ℤ] bGen (n - i - j))
          rw [hsm, smul_smul]
        rw [hassoc_sum, hlt_sum, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun p => ⟨p.2, p.1 - p.2⟩)
          (fun q => ⟨q.1 + q.2, q.1⟩)
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            omega)
          (fun q hq => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
            omega)
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
          (fun q hq => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hq
            exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
          (fun p hp => by
            simp only [Finset.mem_sigma, Finset.mem_range] at hp
            dsimp
            have hij : p.2 + (p.1 - p.2) = p.1 := by omega
            have hle : p.2 + (p.1 - p.2) ≤ n := by omega
            have hsub : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
            rw [hsub]
            congr 1
            have hc := cCoeff_assoc n p.2 (p.1 - p.2) hle
            rwa [hij] at hc)
      rTensor_counit_comp_comul := by
        apply bSub_ext
        intro n
        change LinearMap.rTensor BSub bCounit (bComulAux (bGen n)) = 1 ⊗ₜ[ℤ] bGen n
        rw [bComulAux_bGen, map_sum]
        have hterm : ∀ i ∈ Finset.range (n + 1),
            LinearMap.rTensor BSub bCounit (cCoeff n i • (bGen i ⊗ₜ[ℤ] bGen (n - i))) =
            if i = 0 then (1 : ℤ) ⊗ₜ[ℤ] bGen n else 0 := by
          intro i _
          rw [map_smul, LinearMap.rTensor_tmul, bCounit_bGen]
          by_cases hi : i = 0
          · subst hi
            have hc0 : cCoeff n 0 = 1 := by
              have h := cCoeff_mul n 0 (Nat.zero_le n)
              simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, Nat.sub_zero] at h
              have hpos : (2 : ℤ) ^ ((n + 1) / 2) ≠ 0 := by positivity
              have : cCoeff n 0 * (2 : ℤ) ^ ((n + 1) / 2) = 1 * (2 : ℤ) ^ ((n + 1) / 2) := by
                simpa using h
              exact mul_right_cancel₀ hpos this
            simp [hc0]
          · simp only [hi, ↓reduceIte, TensorProduct.zero_tmul, smul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
      lTensor_counit_comp_comul := by
        apply bSub_ext
        intro n
        change LinearMap.lTensor BSub bCounit (bComulAux (bGen n)) = bGen n ⊗ₜ[ℤ] 1
        rw [bComulAux_bGen, map_sum]
        have hterm : ∀ i ∈ Finset.range (n + 1),
            LinearMap.lTensor BSub bCounit (cCoeff n i • (bGen i ⊗ₜ[ℤ] bGen (n - i))) =
            if i = n then bGen n ⊗ₜ[ℤ] (1 : ℤ) else 0 := by
          intro i hi
          have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [map_smul, LinearMap.lTensor_tmul, bCounit_bGen]
          by_cases hin : i = n
          · subst hin
            have hcn : cCoeff i i = 1 := by
              have h := cCoeff_mul i i (le_refl i)
              simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, zero_add] at h
              have hpos : (2 : ℤ) ^ ((i + 1) / 2) ≠ 0 := by positivity
              have : cCoeff i i * (2 : ℤ) ^ ((i + 1) / 2) = 1 * (2 : ℤ) ^ ((i + 1) / 2) := by
                simpa using h
              exact mul_right_cancel₀ hpos this
            simp [hcn]
          · have hne : n - i ≠ 0 := by omega
            simp only [hin, hne, ↓reduceIte, TensorProduct.tmul_zero, smul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] }
  letI : Bialgebra ℤ BSub :=
    Bialgebra.mk' ℤ BSub
      (by
        change polyCounit (1 : Polynomial ℤ) = 1
        exact map_one polyCounit)
      (fun {a b} => by
        change polyCounit (a.1 * b.1) = polyCounit a.1 * polyCounit b.1
        exact map_mul polyCounit a.1 b.1)
      (bTensor_inj (by
        change TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap (bComulAux 1) = _
        rw [map_bComulAux]
        simp [Algebra.TensorProduct.one_def]))
      (fun {a b} => bTensor_inj (by
        change TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap (bComulAux (a * b)) =
          TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap (bComulAux a * bComulAux b)
        rw [map_bComulAux]
        change polyComul (a.1 * b.1) =
          Algebra.TensorProduct.map BSub.val BSub.val (bComulAux a * bComulAux b)
        rw [map_mul, map_mul]
        exact congr_arg₂ (· * ·) (map_bComulAux a).symm (map_bComulAux b).symm))
  { toBialgebra := inferInstance
    antipode := bAntipode
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      have hA := LinearMap.congr_fun
        (HopfAlgebra.mul_antipode_rTensor_comul (R := ℤ) (A := Polynomial ℤ)) f.1
      have hrel : ∀ u : BSub ⊗[ℤ] BSub,
          (LinearMap.mul' ℤ BSub (LinearMap.rTensor BSub bAntipode u)).1 =
          LinearMap.mul' ℤ (Polynomial ℤ)
            (LinearMap.rTensor (Polynomial ℤ) polyAntipode.toLinearMap
              (TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap u)) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => rfl
        | add u1 u2 ih1 ih2 => simp [map_add, ih1, ih2]
      change (LinearMap.mul' ℤ BSub (LinearMap.rTensor BSub bAntipode (bComulAux f))).1 =
        (Algebra.linearMap ℤ BSub (bCounit f)).1
      rw [hrel, map_bComulAux]
      exact hA
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      have hA := LinearMap.congr_fun
        (HopfAlgebra.mul_antipode_lTensor_comul (R := ℤ) (A := Polynomial ℤ)) f.1
      have hrel : ∀ u : BSub ⊗[ℤ] BSub,
          (LinearMap.mul' ℤ BSub (LinearMap.lTensor BSub bAntipode u)).1 =
          LinearMap.mul' ℤ (Polynomial ℤ)
            (LinearMap.lTensor (Polynomial ℤ) polyAntipode.toLinearMap
              (TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap u)) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => rfl
        | add u1 u2 ih1 ih2 => simp [map_add, ih1, ih2]
      change (LinearMap.mul' ℤ BSub (LinearMap.lTensor BSub bAntipode (bComulAux f))).1 =
        (Algebra.linearMap ℤ BSub (bCounit f)).1
      rw [hrel, map_bComulAux]
      exact hA }

private lemma part4_integral_counterexample :
    ∃ (A B : Type) (_ : CommSemiring A) (_ : CommSemiring B)
      (_ : HopfAlgebra ℤ A) (_ : HopfAlgebra ℤ B)
      (ι : B →ₐ[ℤ] A),
      Function.Injective ι ∧
      (∀ b : B, TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul (R := ℤ) b) =
        Coalgebra.comul (R := ℤ) (ι b)) ∧
      (∀ b : B, Coalgebra.counit (R := ℤ) (ι b) = Coalgebra.counit (R := ℤ) b) ∧
      Algebra.adjoin ℤ {x : A | Coalgebra.comul (R := ℤ) x = x ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x} = ⊤ ∧
      Algebra.adjoin ℤ {y : B | Coalgebra.comul (R := ℤ) y = y ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y} ≠ ⊤ := by
  refine ⟨Polynomial ℤ, BSub, inferInstance, inferInstance, polyHopf, bHopf, BSub.val,
    Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro b
    exact map_bComulAux b
  · intro b
    rfl
  · apply eq_top_iff.mpr
    intro p _
    have hX : (X : Polynomial ℤ) ∈
        Algebra.adjoin ℤ {x : Polynomial ℤ |
          Coalgebra.comul (R := ℤ) x = x ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x} := by
      apply Algebra.subset_adjoin
      show polyComul X = X ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] X
      simp [polyComul]
    rw [p.as_sum_support]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hX n) _
  · intro hgen
    let S4 : Subalgebra ℤ BSub :=
      { carrier := {f : BSub | (4 : ℤ) ∣ f.1.coeff 2}
        mul_mem' := fun {f g} hf hg => by
          show (4 : ℤ) ∣ (f.1 * g.1).coeff 2
          rw [Polynomial.coeff_mul]
          have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
          rw [hanti]
          simp
          have h1 : (2 : ℤ) ∣ f.1.coeff 1 := by simpa using f.2 1
          have h2 : (2 : ℤ) ∣ g.1.coeff 1 := by simpa using g.2 1
          have h12 : (4 : ℤ) ∣ f.1.coeff 1 * g.1.coeff 1 := by
            have := mul_dvd_mul h1 h2
            norm_num at this
            exact this
          exact dvd_add (dvd_mul_of_dvd_right hg _)
            (dvd_add h12 (dvd_mul_of_dvd_left hf _))
        add_mem' := fun {f g} hf hg => by
          show (4 : ℤ) ∣ (f.1 + g.1).coeff 2
          rw [Polynomial.coeff_add]
          exact dvd_add hf hg
        algebraMap_mem' := fun r => by
          show (4 : ℤ) ∣ (algebraMap ℤ (Polynomial ℤ) r).coeff 2
          rw [Polynomial.algebraMap_eq, Polynomial.coeff_C]
          simp }
    have hPsub : Algebra.adjoin ℤ
        {y : BSub | Coalgebra.comul (R := ℤ) y = y ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y} ≤ S4 := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      have hyA : polyComul y.1 = y.1 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y.1 := by
        rw [← map_bComulAux y]
        change TensorProduct.map BSub.val.toLinearMap BSub.val.toLinearMap
          (Coalgebra.comul (R := ℤ) y) = _
        rw [hy, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
        rfl
      have hev := congr_arg (polyEval 1 1) hyA
      have hR : polyEval 1 1 (y.1 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y.1) = 0 := by
        rw [map_add, polyEval_tmul, polyEval_tmul]
        simp [Polynomial.coeff_one]
      have hL : polyEval 1 1 (polyComul y.1) = 2 * y.1.coeff 2 := by
        conv_lhs => rw [y.1.as_sum_support, map_sum, map_sum]
        have hterm : ∀ n : ℕ, polyEval 1 1 (polyComul (Polynomial.monomial n (y.1.coeff n))) =
            if n = 2 then 2 * y.1.coeff 2 else 0 := by
          intro n
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
            map_smul, map_smul, poly_comul_X_pow, map_sum]
          have hinner : ∀ i ∈ Finset.range (n + 1),
              polyEval 1 1 ((Nat.choose n i : ℤ) • ((X ^ i) ⊗ₜ[ℤ] (X ^ (n - i)))) =
              if i = 1 ∧ n - i = 1 then (Nat.choose n 1 : ℤ) else 0 := by
            intro i _
            rw [map_smul, polyEval_tmul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
            by_cases h1 : i = 1
            · subst h1
              by_cases h2 : n - 1 = 1
              · rw [h2]; simp
              · simp only [h2, Ne.symm h2, ↓reduceIte, mul_zero, smul_zero, and_false]
            · simp only [h1, Ne.symm h1, ↓reduceIte, zero_mul, smul_zero, false_and]
          rw [Finset.sum_congr rfl hinner]
          by_cases hn : n = 2
          · subst hn
            simp [Finset.sum_range_succ, mul_comm]
          · have hzero : ∑ i ∈ Finset.range (n + 1),
                (if i = 1 ∧ n - i = 1 then (Nat.choose n 1 : ℤ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hne : ¬ (i = 1 ∧ n - i = 1) := by omega
              simp [hne]
            rw [hzero, smul_zero, if_neg hn]
        rw [Finset.sum_congr rfl fun n _ => hterm n]
        by_cases hmem : 2 ∈ y.1.support
        · rw [Finset.sum_ite_eq' y.1.support 2, if_pos hmem]
        · rw [Finset.sum_ite_eq' y.1.support 2, if_neg hmem]
          have hc0 : y.1.coeff 2 = 0 := Polynomial.notMem_support_iff.mp hmem
          simp [hc0]
      rw [hL, hR] at hev
      have hc2 : y.1.coeff 2 = 0 := by omega
      show (4 : ℤ) ∣ y.1.coeff 2
      rw [hc2]
      exact dvd_zero 4
    rw [hgen] at hPsub
    have hb2 : bGen 2 ∈ S4 := hPsub (Algebra.mem_top : bGen 2 ∈ (⊤ : Subalgebra ℤ BSub))
    have hval : (bGen 2).1.coeff 2 = 2 := by
      change ((2 : ℤ) ^ ((2 + 1) / 2) • (X ^ 2 : Polynomial ℤ)).coeff 2 = 2
      simp
    have h42 : (4 : ℤ) ∣ 2 := hval ▸ hb2
    omega

end Part4

end OMA.P_mo_55293

open OMA.P_mo_55293 in
theorem OMA.solution : type_of% @OMA.S_mo_55293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A _ _ _
    exact ⟨primitive_zero, fun _ hx _ hy => primitive_add hx hy,
      fun r _ hx => primitive_smul r hx, fun _ hx _ hy => primitive_commutator hx hy,
      fun _ hx => primitive_counit_antipode hx, primitively_generated_cocomm⟩
  · intro R A B _ _ _ _ _ f hf
    exact part2_quotient f hf
  · intro K _ h2
    exact ⟨fun A _ _ => part3_general h2, Gamma4.exists_counterexample h2⟩
  · exact part4_integral_counterexample
