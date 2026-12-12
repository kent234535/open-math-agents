import OMAStatements.S_mo_441077
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.S_mo_441077_Proof

open OMA.S_mo_441077

universe u

private abbrev Gen {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) : Type u :=
  R ⊕ (Σ α : ι, Fin (Sigma_fam α).m × Fin (Sigma_fam α).n)

private inductive Rel {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    FreeAlgebra ℤ (Gen E Sigma_fam) → FreeAlgebra ℤ (Gen E Sigma_fam) → Prop
  | map_zero : Rel E Sigma_fam (FreeAlgebra.ι ℤ (Sum.inl 0)) 0
  | map_add (r s : R) :
      Rel E Sigma_fam (FreeAlgebra.ι ℤ (Sum.inl (r + s)))
        (FreeAlgebra.ι ℤ (Sum.inl r) + FreeAlgebra.ι ℤ (Sum.inl s))
  | map_mul (r s : R) :
      Rel E Sigma_fam (FreeAlgebra.ι ℤ (Sum.inl (r * s)))
        (FreeAlgebra.ι ℤ (Sum.inl r) * FreeAlgebra.ι ℤ (Sum.inl s))
  | inv_left_idem (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) :
      Rel E Sigma_fam
        (∑ a' : Fin (Sigma_fam α).m,
          FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).srcIdem a a')) *
          FreeAlgebra.ι ℤ (Sum.inr ⟨α, a', b⟩))
        (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩))
  | inv_right_idem (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) :
      Rel E Sigma_fam
        (∑ b' : Fin (Sigma_fam α).n,
          FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b'⟩) *
          FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).tgtIdem b' b)))
        (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩))
  | right_inv (α : ι) (b b' : Fin (Sigma_fam α).n) :
      Rel E Sigma_fam
        (∑ a : Fin (Sigma_fam α).m,
          FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).mat b a)) *
          FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b'⟩))
        (FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).tgtIdem b b')))
  | left_inv (α : ι) (a a' : Fin (Sigma_fam α).m) :
      Rel E Sigma_fam
        (∑ b : Fin (Sigma_fam α).n,
          FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩) *
          FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).mat b a')))
        (FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).srcIdem a a')))

private abbrev Amb {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) : Type u :=
  RingQuot (Rel E Sigma_fam)

private def genR {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) (r : R) :
    Amb E Sigma_fam :=
  RingQuot.mkRingHom (Rel E Sigma_fam) (FreeAlgebra.ι ℤ (Sum.inl r))

private def genX {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) : Amb E Sigma_fam :=
  RingQuot.mkRingHom (Rel E Sigma_fam) (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩))

private def lamAmb {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    R →ₙ+* Amb E Sigma_fam where
  toFun := genR E Sigma_fam
  map_zero' := (RingQuot.mkRingHom_rel (Rel.map_zero (E := E) (Sigma_fam := Sigma_fam))).trans (map_zero _)
  map_add' r s := by
    have h := RingQuot.mkRingHom_rel (Rel.map_add (E := E) (Sigma_fam := Sigma_fam) r s)
    simpa [genR] using h
  map_mul' r s := by
    have h := RingQuot.mkRingHom_rel (Rel.map_mul (E := E) (Sigma_fam := Sigma_fam) r s)
    simpa [genR] using h

private lemma genX_left_idem {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) :
    ∑ a' : Fin (Sigma_fam α).m, genR E Sigma_fam ((Sigma_fam α).srcIdem a a') * genX E Sigma_fam α a' b =
      genX E Sigma_fam α a b := by
  have h := RingQuot.mkRingHom_rel (Rel.inv_left_idem (E := E) (Sigma_fam := Sigma_fam) α a b)
  simpa [genR, genX, map_sum, map_mul] using h

private lemma genX_right_idem {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) :
    ∑ b' : Fin (Sigma_fam α).n, genX E Sigma_fam α a b' * genR E Sigma_fam ((Sigma_fam α).tgtIdem b' b) =
      genX E Sigma_fam α a b := by
  have h := RingQuot.mkRingHom_rel (Rel.inv_right_idem (E := E) (Sigma_fam := Sigma_fam) α a b)
  simpa [genR, genX, map_sum, map_mul] using h

private lemma genX_right_inv {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (α : ι) (b b' : Fin (Sigma_fam α).n) :
    ∑ a : Fin (Sigma_fam α).m, genR E Sigma_fam ((Sigma_fam α).mat b a) * genX E Sigma_fam α a b' =
      genR E Sigma_fam ((Sigma_fam α).tgtIdem b b') := by
  have h := RingQuot.mkRingHom_rel (Rel.right_inv (E := E) (Sigma_fam := Sigma_fam) α b b')
  simpa [genR, genX, map_sum, map_mul] using h

private lemma genX_left_inv {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (α : ι) (a a' : Fin (Sigma_fam α).m) :
    ∑ b : Fin (Sigma_fam α).n, genX E Sigma_fam α a b * genR E Sigma_fam ((Sigma_fam α).mat b a') =
      genR E Sigma_fam ((Sigma_fam α).srcIdem a a') := by
  have h := RingQuot.mkRingHom_rel (Rel.left_inv (E := E) (Sigma_fam := Sigma_fam) α a a')
  simpa [genR, genX, map_sum, map_mul] using h

private inductive InSub {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    Amb E Sigma_fam → Prop
  | zero : InSub E Sigma_fam 0
  | ofR (r : R) : InSub E Sigma_fam (genR E Sigma_fam r)
  | ofX (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) : InSub E Sigma_fam (genX E Sigma_fam α a b)
  | add {x y : Amb E Sigma_fam} : InSub E Sigma_fam x → InSub E Sigma_fam y → InSub E Sigma_fam (x + y)
  | neg {x : Amb E Sigma_fam} : InSub E Sigma_fam x → InSub E Sigma_fam (-x)
  | mul {x y : Amb E Sigma_fam} : InSub E Sigma_fam x → InSub E Sigma_fam y → InSub E Sigma_fam (x * y)

private abbrev Rloc {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) : Type u :=
  { u : Amb E Sigma_fam // InSub E Sigma_fam u }

private instance {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    Zero (Rloc E Sigma_fam) := ⟨⟨0, InSub.zero⟩⟩

private instance {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    Add (Rloc E Sigma_fam) := ⟨fun x y => ⟨x.1 + y.1, InSub.add x.2 y.2⟩⟩

private instance {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    Neg (Rloc E Sigma_fam) := ⟨fun x => ⟨-x.1, InSub.neg x.2⟩⟩

private instance {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    Mul (Rloc E Sigma_fam) := ⟨fun x y => ⟨x.1 * y.1, InSub.mul x.2 y.2⟩⟩

private instance {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    NonUnitalRing (Rloc E Sigma_fam) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)

private lemma coe_finset_sum {R : Type u} [NonUnitalRing R] {I : Type u}
    {E : EnoughIdempotents R I} {ι : Type u} {Sigma_fam : ι → FGProjMorphism E}
    {κ : Type*} (s : Finset κ) (f : κ → Rloc E Sigma_fam) :
    (∑ k ∈ s, f k).1 = ∑ k ∈ s, (f k).1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg ((f a).1 + ·) ih

private lemma amb_idem_subset_left {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    {F1 F : Finset I} (hsub : F1 ⊆ F) {u : Amb E Sigma_fam}
    (hu : (∑ i ∈ F1, genR E Sigma_fam (E.e i)) * u = u) :
    (∑ i ∈ F, genR E Sigma_fam (E.e i)) * u = u := by
  classical
  have hprod : (∑ i ∈ F, genR E Sigma_fam (E.e i)) * (∑ j ∈ F1, genR E Sigma_fam (E.e j)) =
      ∑ j ∈ F1, genR E Sigma_fam (E.e j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single j]
    · change lamAmb E Sigma_fam (E.e j) * lamAmb E Sigma_fam (E.e j) = lamAmb E Sigma_fam (E.e j)
      rw [← map_mul, E.idem j]
    · intro i _ hij
      change lamAmb E Sigma_fam (E.e i) * lamAmb E Sigma_fam (E.e j) = 0
      rw [← map_mul, E.orth i j hij, map_zero]
    · intro hnot; exact absurd (hsub hj) hnot
  calc
    (∑ i ∈ F, genR E Sigma_fam (E.e i)) * u
        = (∑ i ∈ F, genR E Sigma_fam (E.e i)) * ((∑ j ∈ F1, genR E Sigma_fam (E.e j)) * u) := by rw [hu]
    _ = ((∑ i ∈ F, genR E Sigma_fam (E.e i)) * (∑ j ∈ F1, genR E Sigma_fam (E.e j))) * u := by rw [mul_assoc]
    _ = (∑ j ∈ F1, genR E Sigma_fam (E.e j)) * u := by rw [hprod]
    _ = u := hu

private lemma amb_idem_subset_right {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    {F1 F : Finset I} (hsub : F1 ⊆ F) {u : Amb E Sigma_fam}
    (hu : u * (∑ i ∈ F1, genR E Sigma_fam (E.e i)) = u) :
    u * (∑ i ∈ F, genR E Sigma_fam (E.e i)) = u := by
  classical
  have hprod : (∑ j ∈ F1, genR E Sigma_fam (E.e j)) * (∑ i ∈ F, genR E Sigma_fam (E.e i)) =
      ∑ j ∈ F1, genR E Sigma_fam (E.e j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    rw [Finset.sum_eq_single j]
    · change lamAmb E Sigma_fam (E.e j) * lamAmb E Sigma_fam (E.e j) = lamAmb E Sigma_fam (E.e j)
      rw [← map_mul, E.idem j]
    · intro i _ hij
      change lamAmb E Sigma_fam (E.e j) * lamAmb E Sigma_fam (E.e i) = 0
      rw [← map_mul, E.orth j i (Ne.symm hij), map_zero]
    · intro hnot; exact absurd (hsub hj) hnot
  calc
    u * (∑ i ∈ F, genR E Sigma_fam (E.e i))
        = (u * (∑ j ∈ F1, genR E Sigma_fam (E.e j))) * (∑ i ∈ F, genR E Sigma_fam (E.e i)) := by rw [hu]
    _ = u * ((∑ j ∈ F1, genR E Sigma_fam (E.e j)) * (∑ i ∈ F, genR E Sigma_fam (E.e i))) := by rw [mul_assoc]
    _ = u * (∑ j ∈ F1, genR E Sigma_fam (E.e j)) := by rw [hprod]
    _ = u := hu

private lemma inSub_enough {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    {u : Amb E Sigma_fam} (hu : InSub E Sigma_fam u) :
    ∃ F : Finset I,
      (∑ i ∈ F, genR E Sigma_fam (E.e i)) * u = u ∧
      u * (∑ i ∈ F, genR E Sigma_fam (E.e i)) = u := by
  classical
  induction hu with
  | zero => exact ⟨∅, by simp, by simp⟩
  | ofR r =>
    obtain ⟨F, hL, hR⟩ := E.enough r
    refine ⟨F, ?_, ?_⟩
    · have h := congrArg (lamAmb E Sigma_fam) hL
      rw [map_mul, map_sum] at h; exact h
    · have h := congrArg (lamAmb E Sigma_fam) hR
      rw [map_mul, map_sum] at h; exact h
  | ofX α a b =>
    let i0 : I := (Sigma_fam α).srcIdx a
    let j0 : I := (Sigma_fam α).tgtIdx b
    have hL0 : (∑ i ∈ ({i0} : Finset I), genR E Sigma_fam (E.e i)) * genX E Sigma_fam α a b =
        genX E Sigma_fam α a b := by
      rw [Finset.sum_singleton]
      calc
        genR E Sigma_fam (E.e i0) * genX E Sigma_fam α a b
            = genR E Sigma_fam (E.e i0) *
                ∑ a' : Fin (Sigma_fam α).m, genR E Sigma_fam ((Sigma_fam α).srcIdem a a') * genX E Sigma_fam α a' b := by
              rw [genX_left_idem]
        _ = ∑ a' : Fin (Sigma_fam α).m,
              (genR E Sigma_fam (E.e i0) * genR E Sigma_fam ((Sigma_fam α).srcIdem a a')) * genX E Sigma_fam α a' b := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _; rw [← mul_assoc]
        _ = ∑ a' : Fin (Sigma_fam α).m, genR E Sigma_fam ((Sigma_fam α).srcIdem a a') * genX E Sigma_fam α a' b := by
              apply Finset.sum_congr rfl; intro a' _
              have hc : lamAmb E Sigma_fam (E.e i0) * lamAmb E Sigma_fam ((Sigma_fam α).srcIdem a a') =
                  lamAmb E Sigma_fam ((Sigma_fam α).srcIdem a a') := by
                rw [← map_mul, ((Sigma_fam α).srcIdem_corner a a').1]
              exact congrArg (· * genX E Sigma_fam α a' b) hc
        _ = genX E Sigma_fam α a b := genX_left_idem E Sigma_fam α a b
    have hR0 : genX E Sigma_fam α a b * (∑ j ∈ ({j0} : Finset I), genR E Sigma_fam (E.e j)) =
        genX E Sigma_fam α a b := by
      rw [Finset.sum_singleton]
      calc
        genX E Sigma_fam α a b * genR E Sigma_fam (E.e j0)
            = (∑ b' : Fin (Sigma_fam α).n, genX E Sigma_fam α a b' * genR E Sigma_fam ((Sigma_fam α).tgtIdem b' b)) *
                genR E Sigma_fam (E.e j0) := by
              rw [genX_right_idem]
        _ = ∑ b' : Fin (Sigma_fam α).n,
              genX E Sigma_fam α a b' * (genR E Sigma_fam ((Sigma_fam α).tgtIdem b' b) * genR E Sigma_fam (E.e j0)) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b' _; rw [mul_assoc]
        _ = ∑ b' : Fin (Sigma_fam α).n, genX E Sigma_fam α a b' * genR E Sigma_fam ((Sigma_fam α).tgtIdem b' b) := by
              apply Finset.sum_congr rfl; intro b' _
              have hc : lamAmb E Sigma_fam ((Sigma_fam α).tgtIdem b' b) * lamAmb E Sigma_fam (E.e j0) =
                  lamAmb E Sigma_fam ((Sigma_fam α).tgtIdem b' b) := by
                rw [← map_mul, ((Sigma_fam α).tgtIdem_corner b' b).2]
              exact congrArg (genX E Sigma_fam α a b' * ·) hc
        _ = genX E Sigma_fam α a b := genX_right_idem E Sigma_fam α a b
    refine ⟨{i0} ∪ {j0}, ?_, ?_⟩
    · exact amb_idem_subset_left E Sigma_fam Finset.subset_union_left hL0
    · exact amb_idem_subset_right E Sigma_fam Finset.subset_union_right hR0
  | add _ _ ihx ihy =>
    obtain ⟨Fx, hLx, hRx⟩ := ihx
    obtain ⟨Fy, hLy, hRy⟩ := ihy
    refine ⟨Fx ∪ Fy, ?_, ?_⟩
    · rw [mul_add, amb_idem_subset_left E Sigma_fam Finset.subset_union_left hLx,
        amb_idem_subset_left E Sigma_fam Finset.subset_union_right hLy]
    · rw [add_mul, amb_idem_subset_right E Sigma_fam Finset.subset_union_left hRx,
        amb_idem_subset_right E Sigma_fam Finset.subset_union_right hRy]
  | @neg x _ ih =>
    obtain ⟨F, hL, hR⟩ := ih
    exact ⟨F, (mul_neg _ x).trans (congrArg Neg.neg hL), (neg_mul x _).trans (congrArg Neg.neg hR)⟩
  | mul _ _ ihx ihy =>
    obtain ⟨Fx, hLx, _⟩ := ihx
    obtain ⟨Fy, _, hRy⟩ := ihy
    refine ⟨Fx ∪ Fy, ?_, ?_⟩
    · rw [← mul_assoc, amb_idem_subset_left E Sigma_fam Finset.subset_union_left hLx]
    · rw [mul_assoc, amb_idem_subset_right E Sigma_fam Finset.subset_union_right hRy]

private def enoughLoc {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    EnoughIdempotents (Rloc E Sigma_fam) I where
  e i := ⟨genR E Sigma_fam (E.e i), InSub.ofR (E.e i)⟩
  idem i := Subtype.ext (by
    change lamAmb E Sigma_fam (E.e i) * lamAmb E Sigma_fam (E.e i) = lamAmb E Sigma_fam (E.e i)
    rw [← map_mul, E.idem i])
  orth i j hij := Subtype.ext (by
    change lamAmb E Sigma_fam (E.e i) * lamAmb E Sigma_fam (E.e j) = 0
    rw [← map_mul, E.orth i j hij, map_zero])
  enough u := by
    obtain ⟨F, hL, hR⟩ := inSub_enough E Sigma_fam u.2
    refine ⟨F, Subtype.ext ?_, Subtype.ext ?_⟩
    · change (∑ i ∈ F, (⟨genR E Sigma_fam (E.e i), InSub.ofR (E.e i)⟩ : Rloc E Sigma_fam)).1 * u.1 = u.1
      rw [coe_finset_sum]; exact hL
    · change u.1 * (∑ i ∈ F, (⟨genR E Sigma_fam (E.e i), InSub.ofR (E.e i)⟩ : Rloc E Sigma_fam)).1 = u.1
      rw [coe_finset_sum]; exact hR

private def lamLoc {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
    R →ₙ+* Rloc E Sigma_fam where
  toFun r := ⟨genR E Sigma_fam r, InSub.ofR r⟩
  map_zero' := Subtype.ext (map_zero (lamAmb E Sigma_fam))
  map_add' r s := Subtype.ext (map_add (lamAmb E Sigma_fam) r s)
  map_mul' r s := Subtype.ext (map_mul (lamAmb E Sigma_fam) r s)

private def xLoc {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n) : Rloc E Sigma_fam :=
  ⟨genX E Sigma_fam α a b, InSub.ofX α a b⟩

private lemma lamLoc_inverts {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) (α : ι) :
    IsInvertedBy (lamLoc E Sigma_fam) (Sigma_fam α) := by
  refine ⟨fun a b => xLoc E Sigma_fam α a b, ?_, ?_, ?_, ?_⟩
  · intro a b; apply Subtype.ext; rw [coe_finset_sum]; exact genX_left_idem E Sigma_fam α a b
  · intro a b; apply Subtype.ext; rw [coe_finset_sum]; exact genX_right_idem E Sigma_fam α a b
  · intro b b'; apply Subtype.ext; rw [coe_finset_sum]; exact genX_right_inv E Sigma_fam α b b'
  · intro a a'; apply Subtype.ext; rw [coe_finset_sum]; exact genX_left_inv E Sigma_fam α a a'

private def inrHom {S : Type u} [NonUnitalRing S] : S →ₙ+* Unitization ℤ S where
  toFun s := (s : Unitization ℤ S)
  map_zero' := Unitization.inr_zero ℤ
  map_add' := Unitization.inr_add ℤ
  map_mul' := Unitization.inr_mul ℤ

private lemma universal_property {R : Type u} [NonUnitalRing R] {I : Type u}
    (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E)
    (S : Type u) [NonUnitalRing S] (φ : R →ₙ+* S)
    (hinv : ∀ α : ι, IsInvertedBy φ (Sigma_fam α)) :
    ∃! φbar : Rloc E Sigma_fam →ₙ+* S, ∀ r : R, φbar (lamLoc E Sigma_fam r) = φ r := by
  classical
  haveI : IsScalarTower ℤ S S := ⟨fun n x y =>
    map_zsmul ({ toFun := (· * y), map_zero' := zero_mul y, map_add' := fun a b => add_mul a b y } : S →+ S) n x⟩
  haveI : SMulCommClass ℤ S S := ⟨fun n x y =>
    (map_zsmul ({ toFun := (x * ·), map_zero' := mul_zero x, map_add' := fun a b => mul_add x a b } : S →+ S) n y).symm⟩
  let N : ∀ α : ι, Fin (Sigma_fam α).m → Fin (Sigma_fam α).n → S := fun α => Classical.choose (hinv α)
  have hN : ∀ α : ι,
      (∀ (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n),
        ∑ a' : Fin (Sigma_fam α).m, φ ((Sigma_fam α).srcIdem a a') * N α a' b = N α a b) ∧
      (∀ (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n),
        ∑ b' : Fin (Sigma_fam α).n, N α a b' * φ ((Sigma_fam α).tgtIdem b' b) = N α a b) ∧
      (∀ b b' : Fin (Sigma_fam α).n,
        ∑ a : Fin (Sigma_fam α).m, φ ((Sigma_fam α).mat b a) * N α a b' = φ ((Sigma_fam α).tgtIdem b b')) ∧
      (∀ a a' : Fin (Sigma_fam α).m,
        ∑ b : Fin (Sigma_fam α).n, N α a b * φ ((Sigma_fam α).mat b a') = φ ((Sigma_fam α).srcIdem a a')) :=
    fun α => Classical.choose_spec (hinv α)
  let g : Gen E Sigma_fam → Unitization ℤ S := fun x =>
    match x with
    | Sum.inl r => inrHom (φ r)
    | Sum.inr ⟨α, a, b⟩ => inrHom (N α a b)
  let ψ0 : FreeAlgebra ℤ (Gen E Sigma_fam) →+* Unitization ℤ S := (FreeAlgebra.lift ℤ g).toRingHom
  have hψ0_R : ∀ r : R, ψ0 (FreeAlgebra.ι ℤ (Sum.inl r)) = inrHom (φ r) := fun r =>
    FreeAlgebra.lift_ι_apply g (Sum.inl r)
  have hψ0_X : ∀ (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n),
      ψ0 (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩)) = inrHom (N α a b) := fun α a b =>
    FreeAlgebra.lift_ι_apply g (Sum.inr ⟨α, a, b⟩)
  have hrel : ∀ ⦃x y : FreeAlgebra ℤ (Gen E Sigma_fam)⦄, Rel E Sigma_fam x y → ψ0 x = ψ0 y := by
    intro x y h
    cases h with
    | map_zero => rw [hψ0_R, map_zero, map_zero, map_zero]
    | map_add r s => rw [map_add, hψ0_R, hψ0_R, hψ0_R, map_add, map_add]
    | map_mul r s => rw [map_mul, hψ0_R, hψ0_R, hψ0_R, map_mul, map_mul]
    | inv_left_idem α a b =>
      rw [map_sum, hψ0_X]
      have hsum : ∑ a' : Fin (Sigma_fam α).m,
          ψ0 (FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).srcIdem a a')) *
            FreeAlgebra.ι ℤ (Sum.inr ⟨α, a', b⟩)) =
          inrHom (∑ a' : Fin (Sigma_fam α).m, φ ((Sigma_fam α).srcIdem a a') * N α a' b) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a' _
        rw [map_mul, hψ0_R, hψ0_X, map_mul]
      rw [hsum, (hN α).1 a b]
    | inv_right_idem α a b =>
      rw [map_sum, hψ0_X]
      have hsum : ∑ b' : Fin (Sigma_fam α).n,
          ψ0 (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b'⟩) *
            FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).tgtIdem b' b))) =
          inrHom (∑ b' : Fin (Sigma_fam α).n, N α a b' * φ ((Sigma_fam α).tgtIdem b' b)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro b' _
        rw [map_mul, hψ0_X, hψ0_R, map_mul]
      rw [hsum, (hN α).2.1 a b]
    | right_inv α b b' =>
      rw [map_sum, hψ0_R]
      have hsum : ∑ a : Fin (Sigma_fam α).m,
          ψ0 (FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).mat b a)) *
            FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b'⟩)) =
          inrHom (∑ a : Fin (Sigma_fam α).m, φ ((Sigma_fam α).mat b a) * N α a b') := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [map_mul, hψ0_R, hψ0_X, map_mul]
      rw [hsum, (hN α).2.2.1 b b']
    | left_inv α a a' =>
      rw [map_sum, hψ0_R]
      have hsum : ∑ b : Fin (Sigma_fam α).n,
          ψ0 (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩) *
            FreeAlgebra.ι ℤ (Sum.inl ((Sigma_fam α).mat b a'))) =
          inrHom (∑ b : Fin (Sigma_fam α).n, N α a b * φ ((Sigma_fam α).mat b a')) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [map_mul, hψ0_X, hψ0_R, map_mul]
      rw [hsum, (hN α).2.2.2 a a']
  let ψ : Amb E Sigma_fam →+* Unitization ℤ S := RingQuot.lift ⟨ψ0, hrel⟩
  have hψ_R : ∀ r : R, ψ (genR E Sigma_fam r) = inrHom (φ r) := fun r => by
    change RingQuot.lift ⟨ψ0, hrel⟩ (RingQuot.mkRingHom (Rel E Sigma_fam) (FreeAlgebra.ι ℤ (Sum.inl r))) = _
    rw [RingQuot.lift_mkRingHom_apply, hψ0_R]
  have hψ_X : ∀ (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n),
      ψ (genX E Sigma_fam α a b) = inrHom (N α a b) := fun α a b => by
    change RingQuot.lift ⟨ψ0, hrel⟩ (RingQuot.mkRingHom (Rel E Sigma_fam) (FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩))) = _
    rw [RingQuot.lift_mkRingHom_apply, hψ0_X]
  have h_fst : ∀ u : Amb E Sigma_fam, InSub E Sigma_fam u → (ψ u).fst = 0 := by
    intro u hu
    induction hu with
    | zero => rw [map_zero]; rfl
    | ofR r => rw [hψ_R]; exact Unitization.fst_inr ℤ (φ r)
    | ofX α a b => rw [hψ_X]; exact Unitization.fst_inr ℤ (N α a b)
    | add _ _ ihx ihy => rw [map_add, Unitization.fst_add, ihx, ihy, add_zero]
    | neg hx ih =>
      rw [map_neg]
      exact (neg_eq_zero.mpr ih)
    | mul _ _ ihx ihy => rw [map_mul, Unitization.fst_mul, ihx, ihy, mul_zero]
  let φbar : Rloc E Sigma_fam →ₙ+* S :=
    { toFun := fun u => (ψ u.1).snd
      map_zero' := by change (ψ 0).snd = 0; rw [map_zero]; rfl
      map_add' := fun x y => by
        change (ψ (x.1 + y.1)).snd = (ψ x.1).snd + (ψ y.1).snd
        rw [map_add, Unitization.snd_add]
      map_mul' := fun x y => by
        change (ψ (x.1 * y.1)).snd = (ψ x.1).snd * (ψ y.1).snd
        rw [map_mul, Unitization.snd_mul, h_fst x.1 x.2, h_fst y.1 y.2,
          zero_smul, zero_smul, zero_add, zero_add] }
  refine ⟨φbar, fun r => ?_, fun ψ' hψ' => ?_⟩
  · change (ψ (genR E Sigma_fam r)).snd = φ r
    rw [hψ_R]; exact Unitization.snd_inr ℤ (φ r)
  · have h_genX : ∀ (α : ι) (a : Fin (Sigma_fam α).m) (b : Fin (Sigma_fam α).n),
        ψ' (xLoc E Sigma_fam α a b) = φbar (xLoc E Sigma_fam α a b) := by
      intro α a b
      have hbar_X : φbar (xLoc E Sigma_fam α a b) = N α a b := by
        change (ψ (genX E Sigma_fam α a b)).snd = N α a b
        rw [hψ_X]; exact Unitization.snd_inr ℤ (N α a b)
      rw [hbar_X]
      have hR1 : ∑ b' : Fin (Sigma_fam α).n, ψ' (xLoc E Sigma_fam α a b') * φ ((Sigma_fam α).tgtIdem b' b) =
          ψ' (xLoc E Sigma_fam α a b) := by
        have h := congrArg ψ' (Subtype.ext (by rw [coe_finset_sum]; exact genX_right_idem E Sigma_fam α a b) :
          (∑ b' : Fin (Sigma_fam α).n, xLoc E Sigma_fam α a b' * lamLoc E Sigma_fam ((Sigma_fam α).tgtIdem b' b)) =
            xLoc E Sigma_fam α a b)
        rw [map_sum] at h
        refine (Finset.sum_congr rfl fun b' _ => ?_).symm.trans h
        rw [map_mul, hψ']
      have hL1 : ∀ a' : Fin (Sigma_fam α).m,
          ∑ b' : Fin (Sigma_fam α).n, ψ' (xLoc E Sigma_fam α a b') * φ ((Sigma_fam α).mat b' a') =
            φ ((Sigma_fam α).srcIdem a a') := fun a' => by
        have h := congrArg ψ' (Subtype.ext (by rw [coe_finset_sum]; exact genX_left_inv E Sigma_fam α a a') :
          (∑ b' : Fin (Sigma_fam α).n, xLoc E Sigma_fam α a b' * lamLoc E Sigma_fam ((Sigma_fam α).mat b' a')) =
            lamLoc E Sigma_fam ((Sigma_fam α).srcIdem a a'))
        rw [map_sum, hψ'] at h
        refine (Finset.sum_congr rfl fun b' _ => ?_).symm.trans h
        rw [map_mul, hψ']
      calc
        ψ' (xLoc E Sigma_fam α a b)
            = ∑ b' : Fin (Sigma_fam α).n, ψ' (xLoc E Sigma_fam α a b') * φ ((Sigma_fam α).tgtIdem b' b) :=
              hR1.symm
        _ = ∑ b' : Fin (Sigma_fam α).n,
              ψ' (xLoc E Sigma_fam α a b') *
                ∑ a' : Fin (Sigma_fam α).m, φ ((Sigma_fam α).mat b' a') * N α a' b := by
              apply Finset.sum_congr rfl; intro b' _; rw [(hN α).2.2.1 b' b]
        _ = ∑ b' : Fin (Sigma_fam α).n, ∑ a' : Fin (Sigma_fam α).m,
              (ψ' (xLoc E Sigma_fam α a b') * φ ((Sigma_fam α).mat b' a')) * N α a' b := by
              apply Finset.sum_congr rfl; intro b' _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a' _; rw [← mul_assoc]
        _ = ∑ a' : Fin (Sigma_fam α).m, ∑ b' : Fin (Sigma_fam α).n,
              (ψ' (xLoc E Sigma_fam α a b') * φ ((Sigma_fam α).mat b' a')) * N α a' b :=
              Finset.sum_comm
        _ = ∑ a' : Fin (Sigma_fam α).m,
              (∑ b' : Fin (Sigma_fam α).n, ψ' (xLoc E Sigma_fam α a b') * φ ((Sigma_fam α).mat b' a')) *
                N α a' b := by
              apply Finset.sum_congr rfl; intro a' _; rw [← Finset.sum_mul]
        _ = ∑ a' : Fin (Sigma_fam α).m, φ ((Sigma_fam α).srcIdem a a') * N α a' b := by
              apply Finset.sum_congr rfl; intro a' _; rw [hL1 a']
        _ = N α a b := (hN α).1 a b
    apply NonUnitalRingHom.ext
    rintro ⟨u, hu⟩
    induction hu with
    | zero =>
      change ψ' 0 = φbar 0
      rw [map_zero, map_zero]
    | ofR r =>
      change ψ' (lamLoc E Sigma_fam r) = φbar (lamLoc E Sigma_fam r)
      rw [hψ']
      change φ r = (ψ (genR E Sigma_fam r)).snd
      rw [hψ_R]; exact (Unitization.snd_inr ℤ (φ r)).symm
    | ofX α a b => exact h_genX α a b
    | @add x y hx hy ihx ihy =>
      change ψ' ((⟨x, hx⟩ : Rloc E Sigma_fam) + ⟨y, hy⟩) = φbar ((⟨x, hx⟩ : Rloc E Sigma_fam) + ⟨y, hy⟩)
      rw [map_add, map_add, ihx, ihy]
    | @neg x hx ih =>
      change ψ' (-(⟨x, hx⟩ : Rloc E Sigma_fam)) = φbar (-(⟨x, hx⟩ : Rloc E Sigma_fam))
      rw [map_neg, map_neg, ih]
    | @mul x y hx hy ihx ihy =>
      change ψ' ((⟨x, hx⟩ : Rloc E Sigma_fam) * ⟨y, hy⟩) = φbar ((⟨x, hx⟩ : Rloc E Sigma_fam) * ⟨y, hy⟩)
      rw [map_mul, map_mul, ihx, ihy]

end OMA.S_mo_441077_Proof

theorem OMA.solution : type_of% @OMA.S_mo_441077.main := by
  intro R _ I E ι Sigma_fam
  refine ⟨OMA.S_mo_441077_Proof.Rloc E Sigma_fam, inferInstance,
    OMA.S_mo_441077_Proof.enoughLoc E Sigma_fam,
    OMA.S_mo_441077_Proof.lamLoc E Sigma_fam, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro α; exact OMA.S_mo_441077_Proof.lamLoc_inverts E Sigma_fam α
  · intro S _ _ φ _ hinv
    exact OMA.S_mo_441077_Proof.universal_property E Sigma_fam S φ hinv
