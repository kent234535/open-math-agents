import OMAStatements.S_mo_250441
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.S_mo_250441

universe u

/-! ## Section 1: Algebra Isomorphism Combinators and Brauer Group Laws -/

private def isoOfEquiv {R : Type u} [CommRing R] {A B : FreeAlg R}
    (f : Fin A.rank → Fin B.rank) (g : Fin B.rank → Fin A.rank)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y)
    (h_one : ∀ i : Fin A.rank, A.one i = B.one (f i))
    (h_mul : ∀ a b k : Fin A.rank, A.mul a b k = B.mul (f a) (f b) (f k)) :
    FreeAlgIso A B where
  toMat i j := if f j = i then 1 else 0
  invMat i j := if f i = j then 1 else 0
  to_inv i j := by
    have hinj : Function.Injective f := fun x y h => by rw [← hfg x, ← hfg y, h]
    rw [Finset.sum_eq_single (g i)]
    · simp only [hgf, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : f k ≠ i := fun h => hk (hinj (h.trans (hgf i).symm))
      rw [if_neg hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  inv_to i j := by
    have hinj : Function.Injective f := fun x y h => by rw [← hfg x, ← hfg y, h]
    rw [Finset.sum_eq_single (f i)]
    · simp only [↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg (fun h => hij (hinj h.symm))]
    · intro k _ hk
      rw [if_neg (Ne.symm hk), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_one j := by
    have hinj : Function.Injective f := fun x y h => by rw [← hfg x, ← hfg y, h]
    rw [Finset.sum_eq_single (g j)]
    · simp only [hgf, ↓reduceIte, one_mul, h_one]
    · intro k _ hk
      have hne : f k ≠ j := fun h => hk (hinj (h.trans (hgf j).symm))
      rw [if_neg hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_mul a b l := by
    have hinj : Function.Injective f := fun x y h => by rw [← hfg x, ← hfg y, h]
    rw [Finset.sum_eq_single (g l)]
    · simp only [hgf, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (f a)]
      · rw [Finset.sum_eq_single (f b)]
        · simp only [↓reduceIte, one_mul]
          have hm := h_mul a b (g l)
          simpa only [hgf] using hm
        · intro q _ hq
          rw [if_neg (Ne.symm hq), mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p _ hp
        exact Finset.sum_eq_zero (fun _ _ => by rw [if_neg (Ne.symm hp), zero_mul, zero_mul])
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      have hne : f k ≠ l := fun h => hk (hinj (h.trans (hgf l).symm))
      rw [if_neg hne, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

private def isoSymm {R : Type u} [CommRing R] {A B : FreeAlg R}
    (iso : FreeAlgIso A B) : FreeAlgIso B A where
  toMat := iso.invMat
  invMat := iso.toMat
  to_inv := iso.inv_to
  inv_to := iso.to_inv
  map_one j := by
    have h : ∑ i : Fin B.rank, iso.invMat j i * B.one i =
        ∑ i : Fin B.rank, iso.invMat j i * (∑ k : Fin A.rank, iso.toMat i k * A.one k) :=
      Finset.sum_congr rfl (fun i _ => by rw [iso.map_one])
    rw [h]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · have h1 : (∑ x : Fin B.rank, iso.invMat j x * (iso.toMat x j * A.one j)) =
          (∑ x : Fin B.rank, iso.invMat j x * iso.toMat x j) * A.one j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
      rw [h1, iso.inv_to, if_pos rfl, one_mul]
    · intro k _ hk
      have h1 : (∑ x : Fin B.rank, iso.invMat j x * (iso.toMat x k * A.one k)) =
          (∑ x : Fin B.rank, iso.invMat j x * iso.toMat x k) * A.one k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
      rw [h1, iso.inv_to, if_neg (Ne.symm hk), zero_mul]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  map_mul a b l := by
    have hRHS :
        ∑ p : Fin A.rank, ∑ q : Fin A.rank, iso.invMat p a * iso.invMat q b * A.mul p q l =
        ∑ p : Fin A.rank, ∑ q : Fin A.rank, ∑ r : Fin B.rank, ∑ s : Fin A.rank,
          iso.invMat p a * iso.invMat q b * (iso.invMat l r * (iso.toMat r s * A.mul p q s)) := by
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single l]
      · have h1 : (∑ x : Fin B.rank,
            iso.invMat p a * iso.invMat q b * (iso.invMat l x * (iso.toMat x l * A.mul p q l))) =
            iso.invMat p a * iso.invMat q b *
              ((∑ x : Fin B.rank, iso.invMat l x * iso.toMat x l) * A.mul p q l) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, iso.inv_to, if_pos rfl, one_mul]
      · intro s _ hs
        have h1 : (∑ x : Fin B.rank,
            iso.invMat p a * iso.invMat q b * (iso.invMat l x * (iso.toMat x s * A.mul p q s))) =
            iso.invMat p a * iso.invMat q b *
              ((∑ x : Fin B.rank, iso.invMat l x * iso.toMat x s) * A.mul p q s) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [h1, iso.inv_to, if_neg (Ne.symm hs), zero_mul, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hRHS]
    have hPull :
        ∑ p : Fin A.rank, ∑ q : Fin A.rank, ∑ r : Fin B.rank, ∑ s : Fin A.rank,
          iso.invMat p a * iso.invMat q b * (iso.invMat l r * (iso.toMat r s * A.mul p q s)) =
        ∑ r : Fin B.rank, iso.invMat l r *
          (∑ p : Fin A.rank, ∑ q : Fin A.rank,
            iso.invMat p a * iso.invMat q b *
              (∑ s : Fin A.rank, iso.toMat r s * A.mul p q s)) := by
      symm
      calc ∑ r : Fin B.rank, iso.invMat l r *
            (∑ p : Fin A.rank, ∑ q : Fin A.rank,
              iso.invMat p a * iso.invMat q b * (∑ s : Fin A.rank, iso.toMat r s * A.mul p q s))
          = ∑ r : Fin B.rank, ∑ p : Fin A.rank, ∑ q : Fin A.rank, ∑ s : Fin A.rank,
              iso.invMat p a * iso.invMat q b * (iso.invMat l r * (iso.toMat r s * A.mul p q s)) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun s _ => by ring)
        _ = ∑ p : Fin A.rank, ∑ r : Fin B.rank, ∑ q : Fin A.rank, ∑ s : Fin A.rank,
              iso.invMat p a * iso.invMat q b * (iso.invMat l r * (iso.toMat r s * A.mul p q s)) :=
            Finset.sum_comm
        _ = ∑ p : Fin A.rank, ∑ q : Fin A.rank, ∑ r : Fin B.rank, ∑ s : Fin A.rank,
              iso.invMat p a * iso.invMat q b * (iso.invMat l r * (iso.toMat r s * A.mul p q s)) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hPull]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    congr 1
    simp_rw [iso.map_mul]
    have hInner :
        ∑ p : Fin A.rank, ∑ q : Fin A.rank,
          iso.invMat p a * iso.invMat q b *
            (∑ u : Fin B.rank, ∑ v : Fin B.rank, iso.toMat u p * iso.toMat v q * B.mul u v r) =
        ∑ u : Fin B.rank, ∑ v : Fin B.rank,
          (∑ p : Fin A.rank, iso.toMat u p * iso.invMat p a) *
          (∑ q : Fin A.rank, iso.toMat v q * iso.invMat q b) * B.mul u v r := by
      have h1 : ∀ u v : Fin B.rank,
          (∑ p : Fin A.rank, iso.toMat u p * iso.invMat p a) *
          (∑ q : Fin A.rank, iso.toMat v q * iso.invMat q b) * B.mul u v r =
          ∑ p : Fin A.rank, ∑ q : Fin A.rank,
            iso.invMat p a * iso.invMat q b * (iso.toMat u p * iso.toMat v q * B.mul u v r) := by
        intro u v
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun q _ => by ring)
      calc ∑ p : Fin A.rank, ∑ q : Fin A.rank,
            iso.invMat p a * iso.invMat q b *
              (∑ u : Fin B.rank, ∑ v : Fin B.rank, iso.toMat u p * iso.toMat v q * B.mul u v r)
          = ∑ p : Fin A.rank, ∑ q : Fin A.rank, ∑ u : Fin B.rank, ∑ v : Fin B.rank,
              iso.invMat p a * iso.invMat q b * (iso.toMat u p * iso.toMat v q * B.mul u v r) := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ p : Fin A.rank, ∑ u : Fin B.rank, ∑ q : Fin A.rank, ∑ v : Fin B.rank,
              iso.invMat p a * iso.invMat q b * (iso.toMat u p * iso.toMat v q * B.mul u v r) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ u : Fin B.rank, ∑ p : Fin A.rank, ∑ q : Fin A.rank, ∑ v : Fin B.rank,
              iso.invMat p a * iso.invMat q b * (iso.toMat u p * iso.toMat v q * B.mul u v r) :=
            Finset.sum_comm
        _ = ∑ u : Fin B.rank, ∑ p : Fin A.rank, ∑ v : Fin B.rank, ∑ q : Fin A.rank,
              iso.invMat p a * iso.invMat q b * (iso.toMat u p * iso.toMat v q * B.mul u v r) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ u : Fin B.rank, ∑ v : Fin B.rank, ∑ p : Fin A.rank, ∑ q : Fin A.rank,
              iso.invMat p a * iso.invMat q b * (iso.toMat u p * iso.toMat v q * B.mul u v r) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ u : Fin B.rank, ∑ v : Fin B.rank,
              (∑ p : Fin A.rank, iso.toMat u p * iso.invMat p a) *
              (∑ q : Fin A.rank, iso.toMat v q * iso.invMat q b) * B.mul u v r :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => (h1 u v).symm))
    rw [hInner]
    symm
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [iso.to_inv, iso.to_inv, if_pos rfl, if_pos rfl, one_mul, one_mul]
      · intro v _ hv
        rw [iso.to_inv, if_pos rfl, one_mul, iso.to_inv, if_neg hv, zero_mul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro u _ hu
      exact Finset.sum_eq_zero (fun _ _ => by rw [iso.to_inv, if_neg hu, zero_mul, zero_mul])
    · intro h'; exact (h' (Finset.mem_univ _)).elim

private def isoTrans {R : Type u} [CommRing R] {A B C : FreeAlg R}
    (f : FreeAlgIso A B) (g : FreeAlgIso B C) : FreeAlgIso A C where
  toMat i j := ∑ k : Fin B.rank, g.toMat i k * f.toMat k j
  invMat i j := ∑ k : Fin B.rank, f.invMat i k * g.invMat k j
  to_inv i j := by
    have h1 :
        ∑ x : Fin A.rank,
          (∑ k : Fin B.rank, g.toMat i k * f.toMat k x) *
          (∑ l : Fin B.rank, f.invMat x l * g.invMat l j) =
        ∑ k : Fin B.rank, ∑ l : Fin B.rank,
          g.toMat i k * (∑ x : Fin A.rank, f.toMat k x * f.invMat x l) * g.invMat l j := by
      calc ∑ x : Fin A.rank,
            (∑ k : Fin B.rank, g.toMat i k * f.toMat k x) *
            (∑ l : Fin B.rank, f.invMat x l * g.invMat l j)
          = ∑ x : Fin A.rank, ∑ k : Fin B.rank, ∑ l : Fin B.rank,
              g.toMat i k * (f.toMat k x * f.invMat x l) * g.invMat l j := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
        _ = ∑ k : Fin B.rank, ∑ x : Fin A.rank, ∑ l : Fin B.rank,
              g.toMat i k * (f.toMat k x * f.invMat x l) * g.invMat l j := Finset.sum_comm
        _ = ∑ k : Fin B.rank, ∑ l : Fin B.rank, ∑ x : Fin A.rank,
              g.toMat i k * (f.toMat k x * f.invMat x l) * g.invMat l j :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k : Fin B.rank, ∑ l : Fin B.rank,
              g.toMat i k * (∑ x : Fin A.rank, f.toMat k x * f.invMat x l) * g.invMat l j := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    simp_rw [f.to_inv]
    have h2 :
        ∑ k : Fin B.rank, ∑ l : Fin B.rank,
          g.toMat i k * (if k = l then (1 : R) else 0) * g.invMat l j =
        ∑ k : Fin B.rank, g.toMat i k * g.invMat k j := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [h2, g.to_inv]
  inv_to i j := by
    have h1 :
        ∑ x : Fin C.rank,
          (∑ k : Fin B.rank, f.invMat i k * g.invMat k x) *
          (∑ l : Fin B.rank, g.toMat x l * f.toMat l j) =
        ∑ k : Fin B.rank, ∑ l : Fin B.rank,
          f.invMat i k * (∑ x : Fin C.rank, g.invMat k x * g.toMat x l) * f.toMat l j := by
      calc ∑ x : Fin C.rank,
            (∑ k : Fin B.rank, f.invMat i k * g.invMat k x) *
            (∑ l : Fin B.rank, g.toMat x l * f.toMat l j)
          = ∑ x : Fin C.rank, ∑ k : Fin B.rank, ∑ l : Fin B.rank,
              f.invMat i k * (g.invMat k x * g.toMat x l) * f.toMat l j := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun l _ => by ring)
        _ = ∑ k : Fin B.rank, ∑ x : Fin C.rank, ∑ l : Fin B.rank,
              f.invMat i k * (g.invMat k x * g.toMat x l) * f.toMat l j := Finset.sum_comm
        _ = ∑ k : Fin B.rank, ∑ l : Fin B.rank, ∑ x : Fin C.rank,
              f.invMat i k * (g.invMat k x * g.toMat x l) * f.toMat l j :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ k : Fin B.rank, ∑ l : Fin B.rank,
              f.invMat i k * (∑ x : Fin C.rank, g.invMat k x * g.toMat x l) * f.toMat l j := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    simp_rw [g.inv_to]
    have h2 :
        ∑ k : Fin B.rank, ∑ l : Fin B.rank,
          f.invMat i k * (if k = l then (1 : R) else 0) * f.toMat l j =
        ∑ k : Fin B.rank, f.invMat i k * f.toMat k j := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [h2, f.inv_to]
  map_one j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin B.rank,
        ∑ i : Fin A.rank, g.toMat j k * f.toMat k i * A.one i =
        g.toMat j k * B.one k := by
      intro k
      rw [← f.map_one k, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    simp_rw [h1]
    exact g.map_one j
  map_mul a b l := by
    conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ r : Fin B.rank,
        ∑ k : Fin A.rank, g.toMat l r * f.toMat r k * A.mul a b k =
        g.toMat l r * (∑ u : Fin B.rank, ∑ v : Fin B.rank, f.toMat u a * f.toMat v b * B.mul u v r) := by
      intro r
      rw [← f.map_mul a b r, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    simp_rw [h1]
    have h2 :
        ∑ r : Fin B.rank, g.toMat l r *
          (∑ u : Fin B.rank, ∑ v : Fin B.rank, f.toMat u a * f.toMat v b * B.mul u v r) =
        ∑ u : Fin B.rank, ∑ v : Fin B.rank,
          f.toMat u a * f.toMat v b * (∑ r : Fin B.rank, g.toMat l r * B.mul u v r) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun r _ => by ring))
    rw [h2]
    simp_rw [g.map_mul]
    have h3 :
        ∑ u : Fin B.rank, ∑ v : Fin B.rank,
          f.toMat u a * f.toMat v b *
            (∑ p : Fin C.rank, ∑ q : Fin C.rank, g.toMat p u * g.toMat q v * C.mul p q l) =
        ∑ p : Fin C.rank, ∑ q : Fin C.rank,
          (∑ u : Fin B.rank, g.toMat p u * f.toMat u a) *
          (∑ v : Fin B.rank, g.toMat q v * f.toMat v b) * C.mul p q l := by
      have h4 : ∀ p q : Fin C.rank,
          (∑ u : Fin B.rank, g.toMat p u * f.toMat u a) *
          (∑ v : Fin B.rank, g.toMat q v * f.toMat v b) * C.mul p q l =
          ∑ u : Fin B.rank, ∑ v : Fin B.rank,
            f.toMat u a * f.toMat v b * (g.toMat p u * g.toMat q v * C.mul p q l) := by
        intro p q
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun v _ => by ring)
      calc ∑ u : Fin B.rank, ∑ v : Fin B.rank,
            f.toMat u a * f.toMat v b *
              (∑ p : Fin C.rank, ∑ q : Fin C.rank, g.toMat p u * g.toMat q v * C.mul p q l)
          = ∑ u : Fin B.rank, ∑ v : Fin B.rank, ∑ p : Fin C.rank, ∑ q : Fin C.rank,
              f.toMat u a * f.toMat v b * (g.toMat p u * g.toMat q v * C.mul p q l) := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ u : Fin B.rank, ∑ p : Fin C.rank, ∑ v : Fin B.rank, ∑ q : Fin C.rank,
              f.toMat u a * f.toMat v b * (g.toMat p u * g.toMat q v * C.mul p q l) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ p : Fin C.rank, ∑ u : Fin B.rank, ∑ v : Fin B.rank, ∑ q : Fin C.rank,
              f.toMat u a * f.toMat v b * (g.toMat p u * g.toMat q v * C.mul p q l) :=
            Finset.sum_comm
        _ = ∑ p : Fin C.rank, ∑ u : Fin B.rank, ∑ q : Fin C.rank, ∑ v : Fin B.rank,
              f.toMat u a * f.toMat v b * (g.toMat p u * g.toMat q v * C.mul p q l) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ p : Fin C.rank, ∑ q : Fin C.rank, ∑ u : Fin B.rank, ∑ v : Fin B.rank,
              f.toMat u a * f.toMat v b * (g.toMat p u * g.toMat q v * C.mul p q l) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ p : Fin C.rank, ∑ q : Fin C.rank,
              (∑ u : Fin B.rank, g.toMat p u * f.toMat u a) *
              (∑ v : Fin B.rank, g.toMat q v * f.toMat v b) * C.mul p q l :=
            Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => (h4 p q).symm))
    exact h3

private def isoTensorRight {R : Type u} [CommRing R] {A B : FreeAlg R}
    (iso : FreeAlgIso A B) (C : FreeAlg R) :
    FreeAlgIso (tensorAlg A C) (tensorAlg B C) where
  toMat i j :=
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      iso.toMat (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    else 0
  invMat i j :=
    if (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 then
      iso.invMat (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    else 0
  to_inv i j := by
    change (∑ k : Fin (A.rank * C.rank), _) = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    by_cases h2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm i).2]
      · simp only [↓reduceIte, h2]
        rw [iso.to_inv]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          have h1 : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 :=
            fun h1 => hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
          rw [if_neg h1]
      · intro c _ hc; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hc])
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · have hij : i ≠ j := fun h => h2 (by rw [h])
      rw [if_neg hij]
      exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun c _ => by
        by_cases hc : (finProdFinEquiv.symm i).2 = c
        · have : c ≠ (finProdFinEquiv.symm j).2 := fun h => h2 (hc.trans h)
          simp [this]
        · simp [hc]))
  inv_to i j := by
    change (∑ k : Fin (B.rank * C.rank), _) = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    by_cases h2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm i).2]
      · simp only [↓reduceIte, h2]
        rw [iso.inv_to]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]
          have h1 : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 :=
            fun h1 => hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
          rw [if_neg h1]
      · intro c _ hc; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hc])
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · have hij : i ≠ j := fun h => h2 (by rw [h])
      rw [if_neg hij]
      exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun c _ => by
        by_cases hc : (finProdFinEquiv.symm i).2 = c
        · have : c ≠ (finProdFinEquiv.symm j).2 := fun h => h2 (hc.trans h)
          simp [this]
        · simp [hc]))
  map_one j := by
    change (∑ i : Fin (A.rank * C.rank), _) = _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm j).2]
    · simp only [↓reduceIte]
      have hsimp : (∑ a : Fin A.rank,
          iso.toMat (finProdFinEquiv.symm j).1 a * (tensorAlg A C).one (finProdFinEquiv (a, (finProdFinEquiv.symm j).2))) =
          ∑ a : Fin A.rank, iso.toMat (finProdFinEquiv.symm j).1 a * (A.one a * C.one (finProdFinEquiv.symm j).2) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        dsimp only [tensorAlg]; rw [Equiv.symm_apply_apply]
      rw [hsimp]
      have hpull :
          (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv.symm j).1 a * (A.one a * C.one (finProdFinEquiv.symm j).2)) =
          (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv.symm j).1 a * A.one a) * C.one (finProdFinEquiv.symm j).2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
      rw [hpull, iso.map_one]; rfl
    · intro c _ hc; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hc])
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  map_mul a b l := by
    change (∑ k : Fin (A.rank * C.rank), _) =
      ∑ p : Fin (B.rank * C.rank), ∑ q : Fin (B.rank * C.rank), _
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [tensorAlg, Equiv.symm_apply_apply]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm l).2]
    · simp only [↓reduceIte]
      have hL :
          (∑ x : Fin A.rank,
            iso.toMat (finProdFinEquiv.symm l).1 x *
            (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
             C.mul (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm l).2)) =
          (∑ x : Fin A.rank,
            iso.toMat (finProdFinEquiv.symm l).1 x *
            A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x) *
          C.mul (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm l).2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
      rw [hL, iso.map_mul]
      symm
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm a).2]
      · simp only [↓reduceIte]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single (finProdFinEquiv.symm b).2]
        · simp only [↓reduceIte]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun q _ => by ring)
        · intro c _ hc; exact Finset.sum_eq_zero (fun _ _ => by simp [hc])
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro c _ hc
        exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hc]))
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro c _ hc; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hc])
    · intro h'; exact (h' (Finset.mem_univ _)).elim

private theorem fp_symm {m n : ℕ} (p : Fin m × Fin n) :
    finProdFinEquiv.symm (finProdFinEquiv p) = p :=
  Equiv.symm_apply_apply finProdFinEquiv p

private def isoTensorAssoc {R : Type u} [CommRing R] (A B C : FreeAlg R) :
    FreeAlgIso (tensorAlg (tensorAlg A B) C) (tensorAlg A (tensorAlg B C)) :=
  isoOfEquiv
    (fun i =>
      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
        finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
          (finProdFinEquiv.symm i).2)))
    (fun j =>
      finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm j).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm j).2).1),
        (finProdFinEquiv.symm (finProdFinEquiv.symm j).2).2))
    (fun i => by
      simp only [Equiv.symm_apply_apply, Prod.mk.eta]
      have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm i).1) =
          (finProdFinEquiv.symm i).1 := finProdFinEquiv.apply_symm_apply _
      rw [h1]
      exact finProdFinEquiv.apply_symm_apply i)
    (fun j => by
      simp only [Equiv.symm_apply_apply, Prod.mk.eta]
      have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm j).2) =
          (finProdFinEquiv.symm j).2 := finProdFinEquiv.apply_symm_apply _
      rw [h1]
      exact finProdFinEquiv.apply_symm_apply j)
    (fun i => by dsimp only [tensorAlg]; erw [fp_symm]; dsimp only; erw [fp_symm]; exact (mul_assoc _ _ _))
    (fun a b k => by dsimp only [tensorAlg]; erw [fp_symm, fp_symm, fp_symm]; dsimp only; erw [fp_symm, fp_symm, fp_symm]; exact (mul_assoc _ _ _))

private theorem matAlg_tensor_one {R : Type u} [CommRing R]
    (d₁ d₂ : ℕ) (p1 : Fin d₁ × Fin d₁) (p2 : Fin d₂ × Fin d₂) :
    (if p1.1 = p1.2 then (1 : R) else 0) * (if p2.1 = p2.2 then 1 else 0) =
      if finProdFinEquiv (p1.1, p2.1) = finProdFinEquiv (p1.2, p2.2) then 1 else 0 := by
  by_cases h1 : p1.1 = p1.2
  · by_cases h2 : p2.1 = p2.2
    · rw [if_pos h1, if_pos h2, one_mul, if_pos (congrArg finProdFinEquiv (Prod.ext h1 h2))]
    · rw [if_pos h1, if_neg h2, mul_zero,
          if_neg (fun hh => h2 (congrArg Prod.snd (finProdFinEquiv.injective hh)))]
  · rw [if_neg h1, zero_mul,
        if_neg (fun hh => h1 (congrArg Prod.fst (finProdFinEquiv.injective hh)))]

private theorem matAlg_tensor_mul {R : Type u} [CommRing R]
    (d₁ d₂ : ℕ)
    (a1 b1 k1 : Fin d₁ × Fin d₁) (a2 b2 k2 : Fin d₂ × Fin d₂) :
    (if a1.2 = b1.1 ∧ a1.1 = k1.1 ∧ b1.2 = k1.2 then (1 : R) else 0) *
    (if a2.2 = b2.1 ∧ a2.1 = k2.1 ∧ b2.2 = k2.2 then 1 else 0) =
    if finProdFinEquiv (a1.2, a2.2) = finProdFinEquiv (b1.1, b2.1) ∧
       finProdFinEquiv (a1.1, a2.1) = finProdFinEquiv (k1.1, k2.1) ∧
       finProdFinEquiv (b1.2, b2.2) = finProdFinEquiv (k1.2, k2.2) then 1 else 0 := by
  have hiff :
      ((a1.2 = b1.1 ∧ a1.1 = k1.1 ∧ b1.2 = k1.2) ∧
       (a2.2 = b2.1 ∧ a2.1 = k2.1 ∧ b2.2 = k2.2)) ↔
      (finProdFinEquiv (a1.2, a2.2) = finProdFinEquiv (b1.1, b2.1) ∧
       finProdFinEquiv (a1.1, a2.1) = finProdFinEquiv (k1.1, k2.1) ∧
       finProdFinEquiv (b1.2, b2.2) = finProdFinEquiv (k1.2, k2.2)) := by
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      exact ⟨congrArg finProdFinEquiv (Prod.ext h1 h4),
             congrArg finProdFinEquiv (Prod.ext h2 h5),
             congrArg finProdFinEquiv (Prod.ext h3 h6)⟩
    · rintro ⟨h1, h2, h3⟩
      have p1 := finProdFinEquiv.injective h1
      have p2 := finProdFinEquiv.injective h2
      have p3 := finProdFinEquiv.injective h3
      exact ⟨⟨(Prod.mk.inj p1).1, (Prod.mk.inj p2).1, (Prod.mk.inj p3).1⟩,
             ⟨(Prod.mk.inj p1).2, (Prod.mk.inj p2).2, (Prod.mk.inj p3).2⟩⟩
  by_cases hA : a1.2 = b1.1 ∧ a1.1 = k1.1 ∧ b1.2 = k1.2
  · by_cases hB : a2.2 = b2.1 ∧ a2.1 = k2.1 ∧ b2.2 = k2.2
    · rw [if_pos hA, if_pos hB, one_mul, if_pos (hiff.mp ⟨hA, hB⟩)]
    · rw [if_pos hA, if_neg hB, mul_zero, if_neg (fun h => hB (hiff.mpr h).2)]
  · rw [if_neg hA, zero_mul, if_neg (fun h => hA (hiff.mpr h).1)]

private def isoTensorMatCollapse {R : Type u} [CommRing R] (A : FreeAlg R)
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    FreeAlgIso (tensorAlg (tensorAlg A (matAlg R d₁ hd₁)) (matAlg R d₂ hd₂))
               (tensorAlg A (matAlg R (d₁ * d₂) (Nat.mul_pos hd₁ hd₂))) :=
  let eMat : Fin (d₁ * d₁ * (d₂ * d₂)) ≃ Fin (d₁ * d₂ * (d₁ * d₂)) :=
    { toFun := fun p =>
        let p1 := finProdFinEquiv.symm (finProdFinEquiv.symm p).1
        let p2 := finProdFinEquiv.symm (finProdFinEquiv.symm p).2
        finProdFinEquiv (finProdFinEquiv (p1.1, p2.1), finProdFinEquiv (p1.2, p2.2))
      invFun := fun q =>
        let q1 := finProdFinEquiv.symm (finProdFinEquiv.symm q).1
        let q2 := finProdFinEquiv.symm (finProdFinEquiv.symm q).2
        finProdFinEquiv (finProdFinEquiv (q1.1, q2.1), finProdFinEquiv (q1.2, q2.2))
      left_inv := fun p => by
        dsimp only
        repeat (rw [Equiv.symm_apply_apply]; dsimp only)
        rw [Prod.mk.eta, Prod.mk.eta, finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply,
            Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
      right_inv := fun q => by
        dsimp only
        repeat (rw [Equiv.symm_apply_apply]; dsimp only)
        rw [Prod.mk.eta, Prod.mk.eta, finProdFinEquiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply,
            Prod.mk.eta, finProdFinEquiv.apply_symm_apply] }
  isoTrans (isoTensorAssoc A (matAlg R d₁ hd₁) (matAlg R d₂ hd₂))
    (isoOfEquiv
      (fun i => finProdFinEquiv ((finProdFinEquiv.symm i).1, eMat (finProdFinEquiv.symm i).2))
      (fun j => finProdFinEquiv ((finProdFinEquiv.symm j).1, eMat.symm (finProdFinEquiv.symm j).2))
      (fun i => by
        simp only [Equiv.symm_apply_apply]
        have h : eMat.symm (eMat (finProdFinEquiv.symm i).2) = (finProdFinEquiv.symm i).2 :=
          eMat.symm_apply_apply _
        rw [h, Prod.mk.eta]
        exact finProdFinEquiv.apply_symm_apply i)
      (fun j => by
        simp only [Equiv.symm_apply_apply]
        have h : eMat (eMat.symm (finProdFinEquiv.symm j).2) = (finProdFinEquiv.symm j).2 :=
          eMat.apply_symm_apply _
        rw [h, Prod.mk.eta]
        exact finProdFinEquiv.apply_symm_apply j)
      (fun i => by
        dsimp only [tensorAlg]
        simp only [Equiv.symm_apply_apply]
        congr 1
        dsimp only [matAlg, eMat]
        simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact matAlg_tensor_one d₁ d₂ _ _)
      (fun a b k => by
        dsimp only [tensorAlg]
        simp only [Equiv.symm_apply_apply]
        congr 1
        dsimp only [matAlg, eMat]
        simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact matAlg_tensor_mul d₁ d₂ _ _ _ _ _ _))

private theorem brauerEquiv_refl {R : Type u} [CommRing R] (A : AzumayaAlg R) :
    BrauerEquiv A A :=
  ⟨1, 1, Nat.one_pos, Nat.one_pos,
    ⟨isoOfEquiv id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)⟩⟩

private theorem brauerEquiv_symm {R : Type u} [CommRing R] {A B : AzumayaAlg R}
    (h : BrauerEquiv A B) : BrauerEquiv B A := by
  rcases h with ⟨d₁, d₂, hd₁, hd₂, ⟨iso⟩⟩
  exact ⟨d₂, d₁, hd₂, hd₁, ⟨isoSymm iso⟩⟩

private theorem brauerEquiv_trans {R : Type u} [CommRing R] {A B C : AzumayaAlg R}
    (h1 : BrauerEquiv A B) (h2 : BrauerEquiv B C) : BrauerEquiv A C := by
  rcases h1 with ⟨d₁, d₂, hd₁, hd₂, ⟨f⟩⟩
  rcases h2 with ⟨d₃, d₄, hd₃, hd₄, ⟨g⟩⟩
  have f' := isoTensorRight f (matAlg R d₃ hd₃)
  have g' := isoTensorRight g (matAlg R d₂ hd₂)
  have swapMat : FreeAlgIso
      (tensorAlg (tensorAlg B.toFreeAlg (matAlg R d₂ hd₂)) (matAlg R d₃ hd₃))
      (tensorAlg (tensorAlg B.toFreeAlg (matAlg R d₃ hd₃)) (matAlg R d₂ hd₂)) :=
    isoOfEquiv
      (fun i =>
        finProdFinEquiv
          (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
                            (finProdFinEquiv.symm i).2),
           (finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2))
      (fun j =>
        finProdFinEquiv
          (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1,
                            (finProdFinEquiv.symm j).2),
           (finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2))
      (fun i => by
        simp only [Equiv.symm_apply_apply, Prod.mk.eta]
        have h := finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm i).1
        rw [h]
        exact finProdFinEquiv.apply_symm_apply i)
      (fun j => by
        simp only [Equiv.symm_apply_apply, Prod.mk.eta]
        have h := finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm j).1
        rw [h]
        exact finProdFinEquiv.apply_symm_apply j)
      (fun i => by dsimp only [tensorAlg]; erw [fp_symm]; dsimp only; erw [fp_symm]; exact mul_right_comm _ _ _)
      (fun a b k => by dsimp only [tensorAlg]; erw [fp_symm, fp_symm, fp_symm]; dsimp only; erw [fp_symm, fp_symm, fp_symm]; exact mul_right_comm _ _ _)
  exact ⟨d₁ * d₃, d₄ * d₂, Nat.mul_pos hd₁ hd₃, Nat.mul_pos hd₄ hd₂,
    ⟨isoTrans (isoSymm (isoTensorMatCollapse A.toFreeAlg d₁ d₃ hd₁ hd₃))
      (isoTrans f' (isoTrans swapMat (isoTrans g' (isoTensorMatCollapse C.toFreeAlg d₄ d₂ hd₄ hd₂))))⟩⟩

private theorem brauerEquiv_of_eq {R : Type u} [CommRing R] {A B : AzumayaAlg R}
    (h : BrauerGroup.mk A = BrauerGroup.mk B) : BrauerEquiv A B := by
  let _ : Setoid (AzumayaAlg R) :=
    ⟨BrauerEquiv, ⟨brauerEquiv_refl, brauerEquiv_symm, brauerEquiv_trans⟩⟩
  exact Quotient.exact h

private theorem brauer_mul_assoc {R : Type u} [CommRing R] (A B C : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B)) (BrauerGroup.mk C) =
      BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mul (BrauerGroup.mk B) (BrauerGroup.mk C)) := by
  apply Quot.sound
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos, ⟨isoTensorRight (isoTensorAssoc A.toFreeAlg B.toFreeAlg C.toFreeAlg) (matAlg R 1 Nat.one_pos)⟩⟩

private theorem brauer_mul_comm {R : Type u} [CommRing R] (A B : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B) =
      BrauerGroup.mul (BrauerGroup.mk B) (BrauerGroup.mk A) := by
  apply Quot.sound
  have hcomm : FreeAlgIso (tensorAlg A.toFreeAlg B.toFreeAlg) (tensorAlg B.toFreeAlg A.toFreeAlg) :=
    isoOfEquiv
      (fun i => finProdFinEquiv ((finProdFinEquiv.symm i).2, (finProdFinEquiv.symm i).1))
      (fun j => finProdFinEquiv ((finProdFinEquiv.symm j).2, (finProdFinEquiv.symm j).1))
      (fun i => by simp only [Equiv.symm_apply_apply, Prod.mk.eta]; exact finProdFinEquiv.apply_symm_apply i)
      (fun j => by simp only [Equiv.symm_apply_apply, Prod.mk.eta]; exact finProdFinEquiv.apply_symm_apply j)
      (fun i => by dsimp only [tensorAlg]; simp only [Equiv.symm_apply_apply]; exact mul_comm _ _)
      (fun a b k => by dsimp only [tensorAlg]; simp only [Equiv.symm_apply_apply]; exact mul_comm _ _)
  exact ⟨1, 1, Nat.one_pos, Nat.one_pos, ⟨isoTensorRight hcomm (matAlg R 1 Nat.one_pos)⟩⟩

private theorem brauer_mul_trivial {R : Type u} [CommRing R] (A : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.trivial R) = BrauerGroup.mk A := by
  apply Quot.sound
  have htriv : FreeAlgIso (tensorAlg A.toFreeAlg (trivialAzumaya R).toFreeAlg) A.toFreeAlg :=
    isoOfEquiv
      (fun i => (finProdFinEquiv.symm i).1)
      (fun j => finProdFinEquiv (j, ⟨0, Nat.one_pos⟩))
      (fun i => by
        have h2 : ((finProdFinEquiv.symm i).1, (⟨0, Nat.one_pos⟩ : Fin (trivialAzumaya R).rank)) =
            finProdFinEquiv.symm i := Prod.ext rfl (Fin.ext (by dsimp only [trivialAzumaya]; omega))
        rw [h2]; exact finProdFinEquiv.apply_symm_apply i)
      (fun j => by simp only [Equiv.symm_apply_apply])
      (fun i => by dsimp only [tensorAlg, trivialAzumaya]; exact mul_one _)
      (fun a b k => by dsimp only [tensorAlg, trivialAzumaya]; exact mul_one _)
  exact ⟨1, 1, Nat.one_pos, Nat.one_pos, ⟨isoTensorRight htriv (matAlg R 1 Nat.one_pos)⟩⟩

private theorem brauer_mul_op {R : Type u} [CommRing R] (A : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk A.op) = BrauerGroup.trivial R := by
  apply Quot.sound
  have henv : FreeAlgIso (tensorAlg A.toFreeAlg A.op.toFreeAlg) (matAlg R A.rank A.rank_pos) :=
    { toMat := fun i j => envMatrix A.toFreeAlg (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
      invMat := fun i j => A.envInv (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
      to_inv := fun i j => by
        change (∑ k : Fin (A.rank * A.rank), _) = _
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rw [A.env_mul_inv]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]; exact if_neg (fun h => hij (finProdFinEquiv.symm.injective h))
      inv_to := fun i j => by
        change (∑ k : Fin (A.rank * A.rank), _) = _
        rw [← finProdFinEquiv.sum_comp]
        simp only [Equiv.symm_apply_apply]
        rw [A.inv_mul_env]
        by_cases hij : i = j
        · subst hij; simp
        · rw [if_neg hij]; exact if_neg (fun h => hij (finProdFinEquiv.symm.injective h))
      map_one := fun j => by
        change (∑ i : Fin (A.rank * A.rank), _) = _
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [tensorAlg, AzumayaAlg.op, matAlg, envMatrix, Equiv.symm_apply_apply]
        have h1 :
            ∑ a : Fin A.rank, ∑ b : Fin A.rank,
              (∑ r : Fin A.rank, A.mul a (finProdFinEquiv.symm j).2 r *
                A.mul r b (finProdFinEquiv.symm j).1) * (A.one a * A.one b) =
            ∑ r : Fin A.rank,
              (∑ a : Fin A.rank, A.one a * A.mul a (finProdFinEquiv.symm j).2 r) *
              (∑ b : Fin A.rank, A.mul r b (finProdFinEquiv.symm j).1 * A.one b) := by
          have h2 : ∀ r : Fin A.rank,
              (∑ a : Fin A.rank, A.one a * A.mul a (finProdFinEquiv.symm j).2 r) *
              (∑ b : Fin A.rank, A.mul r b (finProdFinEquiv.symm j).1 * A.one b) =
              ∑ a : Fin A.rank, ∑ b : Fin A.rank,
                A.mul a (finProdFinEquiv.symm j).2 r * A.mul r b (finProdFinEquiv.symm j).1 *
                  (A.one a * A.one b) := by
            intro r
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => by ring)
          calc ∑ a : Fin A.rank, ∑ b : Fin A.rank,
                (∑ r : Fin A.rank, A.mul a (finProdFinEquiv.symm j).2 r *
                  A.mul r b (finProdFinEquiv.symm j).1) * (A.one a * A.one b)
              = ∑ a : Fin A.rank, ∑ b : Fin A.rank, ∑ r : Fin A.rank,
                  A.mul a (finProdFinEquiv.symm j).2 r * A.mul r b (finProdFinEquiv.symm j).1 *
                    (A.one a * A.one b) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_mul _ _ _))
            _ = ∑ a : Fin A.rank, ∑ r : Fin A.rank, ∑ b : Fin A.rank,
                  A.mul a (finProdFinEquiv.symm j).2 r * A.mul r b (finProdFinEquiv.symm j).1 *
                    (A.one a * A.one b) := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ r : Fin A.rank, ∑ a : Fin A.rank, ∑ b : Fin A.rank,
                  A.mul a (finProdFinEquiv.symm j).2 r * A.mul r b (finProdFinEquiv.symm j).1 *
                    (A.one a * A.one b) := Finset.sum_comm
            _ = ∑ r : Fin A.rank,
                  (∑ a : Fin A.rank, A.one a * A.mul a (finProdFinEquiv.symm j).2 r) *
                  (∑ b : Fin A.rank, A.mul r b (finProdFinEquiv.symm j).1 * A.one b) :=
                Finset.sum_congr rfl (fun r _ => (h2 r).symm)
        rw [h1]
        simp_rw [A.one_mul, A.mul_one]
        rw [Finset.sum_eq_single (finProdFinEquiv.symm j).2]
        · simp only [↓reduceIte, one_mul]
          by_cases h : (finProdFinEquiv.symm j).1 = (finProdFinEquiv.symm j).2
          · rw [if_pos h.symm, if_pos h]
          · rw [if_neg (Ne.symm h), if_neg h]
        · intro r _ hr; rw [if_neg (Ne.symm hr), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      map_mul := fun a b l => by
        change (∑ k : Fin (A.rank * A.rank), _) =
          ∑ p : Fin (A.rank * A.rank), ∑ q : Fin (A.rank * A.rank), _
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [tensorAlg, AzumayaAlg.op, matAlg, envMatrix, Equiv.symm_apply_apply]
        have hL :
            ∑ x : Fin A.rank, ∑ y : Fin A.rank,
              (∑ r : Fin A.rank, A.mul x (finProdFinEquiv.symm l).2 r *
                A.mul r y (finProdFinEquiv.symm l).1) *
              (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) =
            ∑ r : Fin A.rank,
              (∑ x : Fin A.rank,
                A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                  A.mul x (finProdFinEquiv.symm l).2 r) *
              (∑ y : Fin A.rank,
                A.mul r y (finProdFinEquiv.symm l).1 *
                  A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) := by
          have h1 : ∀ r : Fin A.rank,
              (∑ x : Fin A.rank,
                A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                  A.mul x (finProdFinEquiv.symm l).2 r) *
              (∑ y : Fin A.rank,
                A.mul r y (finProdFinEquiv.symm l).1 *
                  A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) =
              ∑ x : Fin A.rank, ∑ y : Fin A.rank,
                A.mul x (finProdFinEquiv.symm l).2 r * A.mul r y (finProdFinEquiv.symm l).1 *
                (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                  A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) := by
            intro r
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
          calc ∑ x : Fin A.rank, ∑ y : Fin A.rank,
                (∑ r : Fin A.rank, A.mul x (finProdFinEquiv.symm l).2 r *
                  A.mul r y (finProdFinEquiv.symm l).1) *
                (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                  A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y)
              = ∑ x : Fin A.rank, ∑ y : Fin A.rank, ∑ r : Fin A.rank,
                  A.mul x (finProdFinEquiv.symm l).2 r * A.mul r y (finProdFinEquiv.symm l).1 *
                  (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                    A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_mul _ _ _))
            _ = ∑ x : Fin A.rank, ∑ r : Fin A.rank, ∑ y : Fin A.rank,
                  A.mul x (finProdFinEquiv.symm l).2 r * A.mul r y (finProdFinEquiv.symm l).1 *
                  (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                    A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
            _ = ∑ r : Fin A.rank, ∑ x : Fin A.rank, ∑ y : Fin A.rank,
                  A.mul x (finProdFinEquiv.symm l).2 r * A.mul r y (finProdFinEquiv.symm l).1 *
                  (A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                    A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) := Finset.sum_comm
            _ = ∑ r : Fin A.rank,
                  (∑ x : Fin A.rank,
                    A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                      A.mul x (finProdFinEquiv.symm l).2 r) *
                  (∑ y : Fin A.rank,
                    A.mul r y (finProdFinEquiv.symm l).1 *
                      A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) :=
                Finset.sum_congr rfl (fun r _ => (h1 r).symm)
        refine hL.trans ?_
        have hAssoc :
            ∑ r : Fin A.rank,
              (∑ x : Fin A.rank,
                A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                  A.mul x (finProdFinEquiv.symm l).2 r) *
              (∑ y : Fin A.rank,
                A.mul r y (finProdFinEquiv.symm l).1 *
                  A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) =
            ∑ m : Fin A.rank,
              (∑ t : Fin A.rank, A.mul (finProdFinEquiv.symm a).1 m t *
                A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1) *
              (∑ s : Fin A.rank, A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                A.mul s (finProdFinEquiv.symm b).2 m) := by
          have hstep1 : ∀ r : Fin A.rank,
              (∑ x : Fin A.rank,
                A.mul (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 x *
                  A.mul x (finProdFinEquiv.symm l).2 r) =
              ∑ s : Fin A.rank,
                A.mul (finProdFinEquiv.symm a).1 s r *
                  A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s :=
            fun r => A.mul_assoc _ _ _ r
          have hstep2 : ∀ r : Fin A.rank,
              (∑ y : Fin A.rank,
                A.mul r y (finProdFinEquiv.symm l).1 *
                  A.mul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 y) =
              ∑ t : Fin A.rank,
                A.mul r (finProdFinEquiv.symm b).2 t *
                  A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 :=
            fun r => (A.mul_assoc _ _ _ _).symm
          simp_rw [hstep1, hstep2]
          have hmid :
              ∑ r : Fin A.rank,
                (∑ s : Fin A.rank,
                  A.mul (finProdFinEquiv.symm a).1 s r *
                    A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s) *
                (∑ t : Fin A.rank,
                  A.mul r (finProdFinEquiv.symm b).2 t *
                    A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1) =
              ∑ s : Fin A.rank, ∑ t : Fin A.rank,
                A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                (∑ r : Fin A.rank,
                  A.mul (finProdFinEquiv.symm a).1 s r * A.mul r (finProdFinEquiv.symm b).2 t) := by
            have h1 : ∀ s t : Fin A.rank,
                A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                (∑ r : Fin A.rank,
                  A.mul (finProdFinEquiv.symm a).1 s r * A.mul r (finProdFinEquiv.symm b).2 t) =
                ∑ r : Fin A.rank,
                  A.mul (finProdFinEquiv.symm a).1 s r *
                    A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                  (A.mul r (finProdFinEquiv.symm b).2 t *
                    A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1) := by
              intro s t
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
            simp_rw [h1]
            conv_lhs =>
              arg 2; ext r
              rw [Finset.sum_mul]
              arg 2; ext s
              rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.sum_comm]
          rw [hmid]
          have hma : ∀ s t : Fin A.rank,
              (∑ r : Fin A.rank, A.mul (finProdFinEquiv.symm a).1 s r * A.mul r (finProdFinEquiv.symm b).2 t) =
              ∑ m : Fin A.rank, A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m :=
            fun s t => A.mul_assoc _ _ _ t
          simp_rw [hma]
          have hfin :
              ∑ s : Fin A.rank, ∑ t : Fin A.rank,
                A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                (∑ m : Fin A.rank,
                  A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m) =
              ∑ m : Fin A.rank,
                (∑ t : Fin A.rank, A.mul (finProdFinEquiv.symm a).1 m t *
                  A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1) *
                (∑ s : Fin A.rank, A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                  A.mul s (finProdFinEquiv.symm b).2 m) := by
            have h1 : ∀ m : Fin A.rank,
                (∑ t : Fin A.rank, A.mul (finProdFinEquiv.symm a).1 m t *
                  A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1) *
                (∑ s : Fin A.rank, A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                  A.mul s (finProdFinEquiv.symm b).2 m) =
                ∑ s : Fin A.rank, ∑ t : Fin A.rank,
                  A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                  A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                  (A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m) := by
              intro m
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun s _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun t _ => by ring)
            calc ∑ s : Fin A.rank, ∑ t : Fin A.rank,
                  A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                  A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                  (∑ m : Fin A.rank,
                    A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m)
                = ∑ s : Fin A.rank, ∑ t : Fin A.rank, ∑ m : Fin A.rank,
                    A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                    A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                    (A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m) :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _))
              _ = ∑ s : Fin A.rank, ∑ m : Fin A.rank, ∑ t : Fin A.rank,
                    A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                    A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                    (A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m) :=
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
              _ = ∑ m : Fin A.rank, ∑ s : Fin A.rank, ∑ t : Fin A.rank,
                    A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                    A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1 *
                    (A.mul (finProdFinEquiv.symm a).1 m t * A.mul s (finProdFinEquiv.symm b).2 m) :=
                  Finset.sum_comm
              _ = ∑ m : Fin A.rank,
                    (∑ t : Fin A.rank, A.mul (finProdFinEquiv.symm a).1 m t *
                      A.mul t (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm l).1) *
                    (∑ s : Fin A.rank, A.mul (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm l).2 s *
                      A.mul s (finProdFinEquiv.symm b).2 m) :=
                  Finset.sum_congr rfl (fun m _ => (h1 m).symm)
          exact hfin
        refine hAssoc.trans ?_
        symm
        rw [Finset.sum_eq_single (finProdFinEquiv.symm l).1]
        · refine Finset.sum_congr rfl (fun m _ => ?_)
          change (∑ q : Fin (A.rank * A.rank), _) = _
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          rw [Finset.sum_eq_single m]
          · rw [Finset.sum_eq_single (finProdFinEquiv.symm l).2]
            · simp only [↓reduceIte, and_self, mul_one]; rfl
            · intro q2 _ hq2
              rw [if_neg (fun h => hq2 h.2.2), mul_zero]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro q1 _ hq1
            exact Finset.sum_eq_zero (fun _ _ => by rw [if_neg (fun h => hq1 h.1.symm), mul_zero])
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro p1 _ hp1
          exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by
            rw [if_neg (fun h => hp1 h.2.1), mul_zero]))
        · intro h'; exact (h' (Finset.mem_univ _)).elim }
  have hL : FreeAlgIso (tensorAlg (tensorAlg A.toFreeAlg A.op.toFreeAlg) (matAlg R 1 Nat.one_pos))
                       (tensorAlg A.toFreeAlg A.op.toFreeAlg) :=
    isoOfEquiv
      (fun i => (finProdFinEquiv.symm i).1)
      (fun j => finProdFinEquiv (j, ⟨0, Nat.one_pos⟩))
      (fun i => by
        have h2 : ((finProdFinEquiv.symm i).1, (⟨0, Nat.one_pos⟩ : Fin (matAlg R 1 Nat.one_pos).rank)) =
            finProdFinEquiv.symm i := Prod.ext rfl (Fin.ext (by dsimp only [matAlg]; omega))
        rw [h2]; exact finProdFinEquiv.apply_symm_apply i)
      (fun j => by simp only [Equiv.symm_apply_apply])
      (fun i => by
        dsimp only [tensorAlg, matAlg]
        split_ifs with h
        · exact mul_one _
        · exact (h (Fin.ext (by omega))).elim)
      (fun a b k => by
        dsimp only [tensorAlg, matAlg]
        split_ifs with h
        · exact mul_one _
        · exact (h ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩).elim)
  have hR : FreeAlgIso (matAlg R A.rank A.rank_pos)
                       (tensorAlg (trivialAzumaya R).toFreeAlg (matAlg R A.rank A.rank_pos)) :=
    isoOfEquiv
      (fun j => finProdFinEquiv (⟨0, Nat.one_pos⟩, j))
      (fun i => (finProdFinEquiv.symm i).2)
      (fun j => by simp only [Equiv.symm_apply_apply])
      (fun i => by
        have h1 : ((⟨0, Nat.one_pos⟩ : Fin (trivialAzumaya R).rank), (finProdFinEquiv.symm i).2) =
            finProdFinEquiv.symm i := Prod.ext (Fin.ext (by dsimp only [trivialAzumaya]; omega)) rfl
        rw [h1]; exact finProdFinEquiv.apply_symm_apply i)
      (fun j => by dsimp only [tensorAlg, trivialAzumaya]; erw [fp_symm]; exact (one_mul _).symm)
      (fun a b k => by dsimp only [tensorAlg, trivialAzumaya]; erw [fp_symm, fp_symm, fp_symm]; exact (one_mul _).symm)
  exact ⟨1, A.rank, Nat.one_pos, A.rank_pos, ⟨isoTrans hL (isoTrans henv hR)⟩⟩

/-! ## Section 2: Pullback Functoriality and Rigidity on Categories with Terminal `Spec(k)` -/

private theorem pullback_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (x : BrauerGroup R) :
    BrauerGroup.pullback (ψ.comp φ) x = BrauerGroup.pullback ψ (BrauerGroup.pullback φ x) :=
  Quot.inductionOn x (fun _ => rfl)

private theorem azumayaAlg_eq {R : Type u} [CommRing R] {A B : AzumayaAlg R}
    (hr : A.rank = B.rank)
    (hmul : HEq A.mul B.mul) (hone : HEq A.one B.one) (henv : HEq A.envInv B.envInv) :
    A = B := by
  rcases A with ⟨⟨r1, rp1, m1, o1, ma1, om1, mo1⟩, e1, em1, me1⟩
  rcases B with ⟨⟨r2, rp2, m2, o2, ma2, om2, mo2⟩, e2, em2, me2⟩
  dsimp only at hr hmul hone henv
  subst hr
  simp only [heq_eq_eq] at hmul hone henv
  subst hmul; subst hone; subst henv
  rfl

private theorem pullback_trivial {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    BrauerGroup.pullback φ (BrauerGroup.trivial R) = BrauerGroup.trivial S := by
  change BrauerGroup.mk ((trivialAzumaya R).baseChange φ) = BrauerGroup.mk (trivialAzumaya S)
  congr 1
  refine azumayaAlg_eq rfl ?_ ?_ ?_
  · exact heq_of_eq (funext fun _ => funext fun _ => funext fun _ => map_one φ)
  · exact heq_of_eq (funext fun _ => map_one φ)
  · exact heq_of_eq (funext fun _ => funext fun _ => map_one φ)

private theorem part2_rigidity {k : Type u} [Field k]
    (C : AffSubcat k) (pt : C.Obj)
    (e : letI := C.commRing pt; C.ring pt ≃+* k)
    (toPt : ∀ X : C.Obj, C.Hom X pt)
    (c : FunctorialBrauerClass C) :
    (∀ X : C.Obj,
      letI := C.commRing pt
      letI := C.commRing X
      c.val X = BrauerGroup.pullback
        ((C.comap (toPt X)).comp e.symm.toRingHom)
        (BrauerGroup.pullback e.toRingHom (c.val pt))) ∧
    ((∀ α : BrauerGroup k, α = BrauerGroup.trivial k) →
      ∀ X : C.Obj, c.val X = @BrauerGroup.trivial (C.ring X) (C.commRing X)) := by
  have h1 : ∀ X : C.Obj,
      letI := C.commRing pt
      letI := C.commRing X
      c.val X = BrauerGroup.pullback
        ((C.comap (toPt X)).comp e.symm.toRingHom)
        (BrauerGroup.pullback e.toRingHom (c.val pt)) := by
    intro X
    let _ := C.commRing pt
    let _ := C.commRing X
    rw [c.natural (toPt X), ← pullback_comp]
    have hcomp : ((C.comap (toPt X)).comp e.symm.toRingHom).comp e.toRingHom = C.comap (toPt X) := by
      ext x
      simp
    rw [hcomp]
  refine ⟨h1, fun htriv X => ?_⟩
  let _ := C.commRing pt
  let _ := C.commRing X
  rw [h1 X, htriv (BrauerGroup.pullback e.toRingHom (c.val pt)), pullback_trivial]

/-! ## Section 3: Quaternion Azumaya Algebra and Functorial 2-Torsion Class on `Aff_k / G_m^2` -/

private def qIdx (a b : Fin 4) : Fin 4 :=
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩ => 2 | ⟨0, _⟩, ⟨3, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 0 | ⟨1, _⟩, ⟨2, _⟩ => 3 | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨2, _⟩, ⟨1, _⟩ => 3 | ⟨2, _⟩, ⟨2, _⟩ => 0 | ⟨2, _⟩, ⟨3, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 3 | ⟨3, _⟩, ⟨1, _⟩ => 2 | ⟨3, _⟩, ⟨2, _⟩ => 1 | ⟨3, _⟩, ⟨3, _⟩ => 0

private def qCoeff {R : Type u} [CommRing R] (u v : R) (a b : Fin 4) : R :=
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => u  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => u
  | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => -1 | ⟨2, _⟩, ⟨2, _⟩ => v | ⟨2, _⟩, ⟨3, _⟩ => -v
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, ⟨1, _⟩ => -u | ⟨3, _⟩, ⟨2, _⟩ => v | ⟨3, _⟩, ⟨3, _⟩ => -(u * v)

private def qMul {R : Type u} [CommRing R] (u v : R) (a b k : Fin 4) : R :=
  if k = qIdx a b then qCoeff u v a b else 0

private def qWInv {R : Type u} [CommRing R] (uInv vInv : R) (a : Fin 4) : R :=
  match a with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => uInv
  | ⟨2, _⟩ => vInv
  | ⟨3, _⟩ => -(uInv * vInv)

private theorem qIdx_assoc (i j k : Fin 4) : qIdx (qIdx i j) k = qIdx i (qIdx j k) := by
  decide +revert

private theorem qCoeff_assoc {R : Type u} [CommRing R] (u v : R) (i j k : Fin 4) :
    qCoeff u v i j * qCoeff u v (qIdx i j) k = qCoeff u v j k * qCoeff u v i (qIdx j k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [qIdx, qCoeff] <;> ring

private theorem qEnv_eq {R : Type u} [CommRing R] (u v : R) (a b c d : Fin 4) :
    (∑ r : Fin 4, qMul u v a d r * qMul u v r b c) =
      if c = qIdx (qIdx a d) b then qCoeff u v a d * qCoeff u v (qIdx a d) b else 0 := by
  rw [Finset.sum_eq_single (qIdx a d)]
  · simp only [qMul, ↓reduceIte]
    split_ifs <;> simp
  · intro r _ hr; simp [qMul, hr]
  · intro h'; exact (h' (Finset.mem_univ _)).elim

private theorem qEnv_mul_inv_aux {R : Type u} [CommRing R]
    (u uInv : R) (hu : u * uInv = 1) (v vInv : R) (hv : v * vInv = 1)
    (twoInv : R) (h2 : (2 : R) * twoInv = 1) (p1 p2 q1 q2 : Fin 4) :
    (∑ d : Fin 4,
      (qCoeff u v (qIdx (qIdx p1 d) p2) p2 * qCoeff u v (qIdx (qIdx (qIdx p1 d) p2) p2) d) *
      ((twoInv * twoInv) * qWInv uInv vInv (qIdx (qIdx p1 d) p2) * qWInv uInv vInv d *
        (if q2 = qIdx (qIdx (qIdx (qIdx p1 d) p2) q1) d
         then qCoeff u v (qIdx (qIdx p1 d) p2) q1 * qCoeff u v (qIdx (qIdx (qIdx p1 d) p2) q1) d
         else 0))) =
    if (p1, p2) = (q1, q2) then 1 else 0 := by
  have hcond : ∀ d : Fin 4,
      (q2 = qIdx (qIdx (qIdx (qIdx p1 d) p2) q1) d) ↔ (q2 = qIdx (qIdx p1 p2) q1) := by
    intro d; revert p1 p2 q1 q2 d; decide
  simp_rw [hcond]
  by_cases hq : q2 = qIdx (qIdx p1 p2) q1
  · simp_rw [if_pos hq]
    have h4 : (4 : R) * (twoInv * twoInv) = 1 := by linear_combination (2 * twoInv + 1) * h2
    have hcase : ∀ a b c : Fin 4,
        (∑ d : Fin 4,
          (qCoeff u v (qIdx (qIdx a d) b) b * qCoeff u v (qIdx (qIdx (qIdx a d) b) b) d) *
          ((twoInv * twoInv) * qWInv uInv vInv (qIdx (qIdx a d) b) * qWInv uInv vInv d *
            (qCoeff u v (qIdx (qIdx a d) b) c * qCoeff u v (qIdx (qIdx (qIdx a d) b) c) d))) =
        if a = c then 1 else 0 := by
      intro a b c
      rw [Fin.sum_univ_four]
      by_cases hac : a = c
      · subst hac
        rw [if_pos rfl]
        fin_cases a <;> fin_cases b <;> dsimp only [qIdx, qCoeff, qWInv] <;>
          first
          | linear_combination h4
          | linear_combination (4 * twoInv * twoInv) * hu + h4
          | linear_combination (4 * twoInv * twoInv) * hv + h4
          | linear_combination (4 * twoInv * twoInv * v * vInv) * hu + (4 * twoInv * twoInv) * hv + h4
          | (have h4' : (4 : R) * (twoInv * twoInv) = 1 := h4;
             have hu' : u * uInv = 1 := hu;
             have hv' : v * vInv = 1 := hv;
             grind)
      · rw [if_neg hac]
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          (try exact absurd rfl hac) <;>
          dsimp only [qIdx, qCoeff, qWInv] <;>
          (have hu' : u * uInv = 1 := hu; have hv' : v * vInv = 1 := hv; grind)
    rw [hcase p1 p2 q1]
    by_cases h1 : p1 = q1
    · rw [if_pos h1]
      have h2eq : p2 = q2 := by
        subst h1
        have hself : qIdx (qIdx p1 p2) p1 = p2 := by clear hcond hq; revert p1 p2; decide
        rw [hq, hself]
      rw [if_pos (Prod.ext h1 h2eq)]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h))]
  · simp_rw [if_neg hq]
    have hne : (p1, p2) ≠ (q1, q2) := by
      intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hq (by clear hcond hq; revert p1 p2; decide)
    rw [if_neg hne]
    simp

private theorem qInv_mul_env_aux {R : Type u} [CommRing R]
    (u uInv : R) (hu : u * uInv = 1) (v vInv : R) (hv : v * vInv = 1)
    (twoInv : R) (h2 : (2 : R) * twoInv = 1) (p1 p2 q1 q2 : Fin 4) :
    (∑ d : Fin 4,
      ((twoInv * twoInv) * qWInv uInv vInv p1 * qWInv uInv vInv p2 *
        (if d = qIdx (qIdx p1 (qIdx (qIdx q1 d) q2)) p2
         then qCoeff u v p1 (qIdx (qIdx q1 d) q2) * qCoeff u v (qIdx p1 (qIdx (qIdx q1 d) q2)) p2
         else 0)) *
      (qCoeff u v q1 d * qCoeff u v (qIdx q1 d) q2)) =
    if (p1, p2) = (q1, q2) then 1 else 0 := by
  have hcond : ∀ d : Fin 4,
      (d = qIdx (qIdx p1 (qIdx (qIdx q1 d) q2)) p2) ↔ (qIdx p1 p2 = qIdx q1 q2) := by
    intro d; revert p1 p2 q1 q2 d; decide
  simp_rw [hcond]
  by_cases hq : qIdx p1 p2 = qIdx q1 q2
  · simp_rw [if_pos hq]
    have h4 : (4 : R) * (twoInv * twoInv) = 1 := by linear_combination (2 * twoInv + 1) * h2
    have hq2 : q2 = qIdx (qIdx p1 p2) q1 := by
      have hself : qIdx (qIdx q1 q2) q1 = q2 := by clear hcond hq; revert q1 q2; decide
      rw [← hq] at hself; exact hself.symm
    subst hq2
    have hcase : ∀ a b c : Fin 4,
        (∑ d : Fin 4,
          ((twoInv * twoInv) * qWInv uInv vInv a * qWInv uInv vInv b *
            (qCoeff u v a (qIdx (qIdx c d) (qIdx (qIdx a b) c)) *
             qCoeff u v (qIdx a (qIdx (qIdx c d) (qIdx (qIdx a b) c))) b)) *
          (qCoeff u v c d * qCoeff u v (qIdx c d) (qIdx (qIdx a b) c))) =
        if a = c then 1 else 0 := by
      intro a b c
      rw [Fin.sum_univ_four]
      by_cases hac : a = c
      · subst hac
        rw [if_pos rfl]
        fin_cases a <;> fin_cases b <;> dsimp only [qIdx, qCoeff, qWInv] <;>
          first
          | linear_combination h4
          | linear_combination (4 * twoInv * twoInv) * hu + h4
          | linear_combination (4 * twoInv * twoInv) * hv + h4
          | linear_combination (4 * twoInv * twoInv * v * vInv) * hu + (4 * twoInv * twoInv) * hv + h4
          | (have h4' : (4 : R) * (twoInv * twoInv) = 1 := h4;
             have hu' : u * uInv = 1 := hu;
             have hv' : v * vInv = 1 := hv;
             grind)
      · rw [if_neg hac]
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          (try exact absurd rfl hac) <;>
          dsimp only [qIdx, qCoeff, qWInv] <;> ring
    rw [hcase p1 p2 q1]
    by_cases h1 : p1 = q1
    · rw [if_pos h1]
      have h2eq : p2 = qIdx (qIdx p1 p2) q1 := by
        subst h1; clear hcond hq; revert p1 p2; decide
      rw [if_pos (Prod.ext h1 h2eq)]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h))]
  · simp_rw [if_neg hq]
    have hne : (p1, p2) ≠ (q1, q2) := by
      intro h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact hq rfl
    rw [if_neg hne]
    simp

private def quatAzumaya (R : Type u) [CommRing R]
    (u uInv : R) (hu : u * uInv = 1)
    (v vInv : R) (hv : v * vInv = 1)
    (twoInv : R) (h2 : (2 : R) * twoInv = 1) : AzumayaAlg R where
  rank := 4
  rank_pos := by decide
  mul := qMul u v
  one i := if i.val = 0 then 1 else 0
  mul_assoc i j k l := by
    rw [Finset.sum_eq_single (qIdx i j), Finset.sum_eq_single (qIdx j k)]
    · simp only [qMul, ↓reduceIte, qIdx_assoc]
      by_cases hl : l = qIdx i (qIdx j k)
      · rw [if_pos hl, if_pos hl, qCoeff_assoc, mul_comm]
      · rw [if_neg hl, if_neg hl, mul_zero, zero_mul]
    · intro r _ hr; simp [qMul, hr]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro r _ hr; simp [qMul, hr]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  one_mul i j := by
    fin_cases i <;> fin_cases j <;> simp [qMul, qIdx, qCoeff]
  mul_one i j := by
    fin_cases i <;> fin_cases j <;> simp [qMul, qIdx, qCoeff]
  envInv p q :=
    (twoInv * twoInv) * qWInv uInv vInv p.1 * qWInv uInv vInv p.2 *
      (∑ r : Fin 4, qMul u v p.1 q.1 r * qMul u v r p.2 q.2)
  env_mul_inv p q := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ d : Fin 4, ∑ c : Fin 4,
      (∑ r : Fin 4, qMul u v c p2 r * qMul u v r d p1) *
      ((twoInv * twoInv) * qWInv uInv vInv c * qWInv uInv vInv d *
        (∑ r : Fin 4, qMul u v c q1 r * qMul u v r d q2))) = _
    simp_rw [qEnv_eq]
    have hinner : ∀ d : Fin 4,
        (∑ c : Fin 4,
          (if p1 = qIdx (qIdx c p2) d then qCoeff u v c p2 * qCoeff u v (qIdx c p2) d else 0) *
          ((twoInv * twoInv) * qWInv uInv vInv c * qWInv uInv vInv d *
            (if q2 = qIdx (qIdx c q1) d then qCoeff u v c q1 * qCoeff u v (qIdx c q1) d else 0))) =
        (qCoeff u v (qIdx (qIdx p1 d) p2) p2 * qCoeff u v (qIdx (qIdx (qIdx p1 d) p2) p2) d) *
        ((twoInv * twoInv) * qWInv uInv vInv (qIdx (qIdx p1 d) p2) * qWInv uInv vInv d *
          (if q2 = qIdx (qIdx (qIdx (qIdx p1 d) p2) q1) d
           then qCoeff u v (qIdx (qIdx p1 d) p2) q1 * qCoeff u v (qIdx (qIdx (qIdx p1 d) p2) q1) d
           else 0)) := by
      intro d
      rw [Finset.sum_eq_single (qIdx (qIdx p1 d) p2)]
      · have hp1 : p1 = qIdx (qIdx (qIdx (qIdx p1 d) p2) p2) d := by revert p1 p2 d; decide
        rw [if_pos hp1]
      · intro c _ hc
        have hne : p1 ≠ qIdx (qIdx c p2) d := by
          intro h; apply hc
          have hinv : qIdx (qIdx (qIdx (qIdx c p2) d) d) p2 = c := by clear h hc; revert c p2 d; decide
          rw [← h] at hinv; exact hinv.symm
        simp [hne]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    simp_rw [hinner]
    exact qEnv_mul_inv_aux u uInv hu v vInv hv twoInv h2 p1 p2 q1 q2
  inv_mul_env p q := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    change (∑ d : Fin 4, ∑ c : Fin 4,
      ((twoInv * twoInv) * qWInv uInv vInv p1 * qWInv uInv vInv p2 *
        (∑ r : Fin 4, qMul u v p1 c r * qMul u v r p2 d)) *
      (∑ r : Fin 4, qMul u v q1 d r * qMul u v r q2 c)) = _
    simp_rw [qEnv_eq]
    have hinner : ∀ d : Fin 4,
        (∑ c : Fin 4,
          ((twoInv * twoInv) * qWInv uInv vInv p1 * qWInv uInv vInv p2 *
            (if d = qIdx (qIdx p1 c) p2 then qCoeff u v p1 c * qCoeff u v (qIdx p1 c) p2 else 0)) *
          (if c = qIdx (qIdx q1 d) q2 then qCoeff u v q1 d * qCoeff u v (qIdx q1 d) q2 else 0)) =
        ((twoInv * twoInv) * qWInv uInv vInv p1 * qWInv uInv vInv p2 *
          (if d = qIdx (qIdx p1 (qIdx (qIdx q1 d) q2)) p2
           then qCoeff u v p1 (qIdx (qIdx q1 d) q2) * qCoeff u v (qIdx p1 (qIdx (qIdx q1 d) q2)) p2
           else 0)) *
        (qCoeff u v q1 d * qCoeff u v (qIdx q1 d) q2) := by
      intro d
      rw [Finset.sum_eq_single (qIdx (qIdx q1 d) q2)]
      · simp only [↓reduceIte]
      · intro c _ hc; simp [hc]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    simp_rw [hinner]
    exact qInv_mul_env_aux u uInv hu v vInv hv twoInv h2 p1 p2 q1 q2

private theorem quatAzumaya_baseChange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (u uInv : R) (hu : u * uInv = 1) (v vInv : R) (hv : v * vInv = 1)
    (twoInv : R) (h2 : (2 : R) * twoInv = 1)
    (u' uInv' : S) (hu' : u' * uInv' = 1) (v' vInv' : S) (hv' : v' * vInv' = 1)
    (twoInv' : S) (h2' : (2 : S) * twoInv' = 1)
    (hfu : φ u = u') (hfv : φ v = v') :
    (quatAzumaya R u uInv hu v vInv hv twoInv h2).baseChange φ =
      quatAzumaya S u' uInv' hu' v' vInv' hv' twoInv' h2' := by
  have hfui : φ uInv = uInv' := by
    have h1 : u' * φ uInv = 1 := by rw [← hfu, ← map_mul, hu, map_one]
    calc φ uInv = 1 * φ uInv := (one_mul _).symm
      _ = (uInv' * u') * φ uInv := by rw [mul_comm uInv' u', hu']
      _ = uInv' * (u' * φ uInv) := mul_assoc _ _ _
      _ = uInv' := by rw [h1, mul_one]
  have hfvi : φ vInv = vInv' := by
    have h1 : v' * φ vInv = 1 := by rw [← hfv, ← map_mul, hv, map_one]
    calc φ vInv = 1 * φ vInv := (one_mul _).symm
      _ = (vInv' * v') * φ vInv := by rw [mul_comm vInv' v', hv']
      _ = vInv' * (v' * φ vInv) := mul_assoc _ _ _
      _ = vInv' := by rw [h1, mul_one]
  have hf2 : φ twoInv = twoInv' := by
    have h1 : (2 : S) * φ twoInv = 1 := by
      have hmap2 : φ 2 = (2 : S) := map_ofNat φ 2
      rw [← hmap2, ← map_mul, h2, map_one]
    calc φ twoInv = 1 * φ twoInv := (one_mul _).symm
      _ = (twoInv' * (2 : S)) * φ twoInv := by rw [mul_comm twoInv' 2, h2']
      _ = twoInv' * ((2 : S) * φ twoInv) := mul_assoc _ _ _
      _ = twoInv' := by rw [h1, mul_one]
  have hqmul : ∀ a b k : Fin 4, φ (qMul u v a b k) = qMul u' v' a b k := by
    intro a b k
    fin_cases a <;> fin_cases b <;> fin_cases k <;>
      simp [qMul, qIdx, qCoeff, hfu, hfv]
  have hqw : ∀ a : Fin 4, φ (qWInv uInv vInv a) = qWInv uInv' vInv' a := by
    intro a
    fin_cases a <;> simp [qWInv, hfui, hfvi]
  refine azumayaAlg_eq rfl ?_ ?_ ?_
  · exact heq_of_eq (funext fun a => funext fun b => funext fun k => hqmul a b k)
  · exact heq_of_eq (funext fun i => by fin_cases i <;> simp [AzumayaAlg.baseChange, quatAzumaya])
  · exact heq_of_eq (funext fun p => funext fun q => by
      dsimp only [AzumayaAlg.baseChange, quatAzumaya]
      simp only [map_mul, map_sum, hf2, hqw, hqmul])

private theorem quatAzumaya_eq_op {R : Type u} [CommRing R]
    (u uInv : R) (hu : u * uInv = 1) (v vInv : R) (hv : v * vInv = 1)
    (twoInv : R) (h2 : (2 : R) * twoInv = 1) :
    BrauerGroup.mk (quatAzumaya R u uInv hu v vInv hv twoInv h2) =
      BrauerGroup.mk (quatAzumaya R u uInv hu v vInv hv twoInv h2).op := by
  apply Quot.sound
  let sgn : Fin 4 → R := fun i => if i.val = 0 then 1 else -1
  have hsgn_sq : ∀ i : Fin 4, sgn i * sgn i = 1 := by
    intro i; fin_cases i <;> simp [sgn]
  have hsgn_mul : ∀ a b : Fin 4, sgn (qIdx a b) * qCoeff u v a b = sgn a * sgn b * qCoeff u v b a := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [sgn, qIdx, qCoeff]
  have hidx_comm : ∀ a b : Fin 4, qIdx a b = qIdx b a := by decide +revert
  have hiso : FreeAlgIso (quatAzumaya R u uInv hu v vInv hv twoInv h2).toFreeAlg
                         (quatAzumaya R u uInv hu v vInv hv twoInv h2).op.toFreeAlg :=
    { toMat := fun (i j : Fin 4) => if i = j then sgn i else 0
      invMat := fun (i j : Fin 4) => if i = j then sgn i else 0
      to_inv := fun (i j : Fin 4) => by
        change (∑ k : Fin 4, (if i = k then sgn i else 0) * (if k = j then sgn k else 0)) =
          if i = j then 1 else 0
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; exact hsgn_sq i
          · simp only [↓reduceIte, if_neg hij, mul_zero]
        · intro k _ hk; simp only [if_neg (Ne.symm hk), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      inv_to := fun (i j : Fin 4) => by
        change (∑ k : Fin 4, (if i = k then sgn i else 0) * (if k = j then sgn k else 0)) =
          if i = j then 1 else 0
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; exact hsgn_sq i
          · simp only [↓reduceIte, if_neg hij, mul_zero]
        · intro k _ hk; simp only [if_neg (Ne.symm hk), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      map_one := fun (j : Fin 4) => by
        change (∑ i : Fin 4, (if j = i then sgn j else 0) * (if i.val = 0 then 1 else 0)) =
          if j.val = 0 then 1 else 0
        rw [Finset.sum_eq_single j]
        · fin_cases j <;> simp [sgn]
        · intro k _ hk; simp only [if_neg (Ne.symm hk), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      map_mul := fun (a b l : Fin 4) => by
        change (∑ k : Fin 4, (if l = k then sgn l else 0) * qMul u v a b k) =
          ∑ p : Fin 4, ∑ q : Fin 4, (if p = a then sgn p else 0) * (if q = b then sgn q else 0) * qMul u v q p l
        rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, qMul]
              rw [hidx_comm b a]
              by_cases hl : l = qIdx a b
              · subst hl; simp only [↓reduceIte]; exact hsgn_mul a b
              · simp only [if_neg hl, mul_zero]
            · intro q _ hq; simp only [if_neg hq, mul_zero, zero_mul]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · intro p _ hp; exact Finset.sum_eq_zero (fun _ _ => by simp only [if_neg hp, zero_mul])
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro k _ hk; simp only [if_neg (Ne.symm hk), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim }
  exact ⟨1, 1, Nat.one_pos, Nat.one_pos, ⟨isoTensorRight hiso (matAlg R 1 Nat.one_pos)⟩⟩

private noncomputable def quatFunctorialClass (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    FunctorialBrauerClass (pairUnitSubcat k) where
  val X :=
    @BrauerGroup.mk X.R X.commRing
      (@quatAzumaya X.R X.commRing X.u X.uInv X.u_mul_inv X.v X.vInv X.v_mul_inv
        (X.algebraMap (2 : k)⁻¹) (by
          let _ := X.commRing
          have h : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
          have hm := congrArg X.algebraMap h
          simpa [map_mul, map_ofNat] using hm))
  natural {X Y} f := by
    let _ := Y.commRing
    let _ := X.commRing
    change BrauerGroup.mk _ = BrauerGroup.mk ((quatAzumaya Y.R _ _ _ _ _ _ _ _).baseChange f.comap)
    symm
    congr 1
    exact quatAzumaya_baseChange f.comap Y.u Y.uInv Y.u_mul_inv Y.v Y.vInv Y.v_mul_inv
      (Y.algebraMap (2 : k)⁻¹) _ X.u X.uInv X.u_mul_inv X.v X.vInv X.v_mul_inv
      (X.algebraMap (2 : k)⁻¹) _ f.map_u f.map_v

/-! ## Section 4: Non-Triviality of the Quaternion Class on `G_m^2 = Spec(k[x^{±1}, y^{±1}])` -/

private abbrev Rat1 (k : Type u) [Field k] : Type u :=
  FractionRing (Polynomial k)

private abbrev Rat2 (k : Type u) [Field k] : Type u :=
  FractionRing (Polynomial (Rat1 k))

private theorem rat1_sq_eq_x_mul_sq {k : Type u} [Field k] (u v : Rat1 k)
    (h : u ^ 2 = algebraMap (Polynomial k) (Rat1 k) Polynomial.X * v ^ 2) :
    u = 0 ∧ v = 0 := by
  let p1 : Polynomial k := (IsLocalization.sec (nonZeroDivisors (Polynomial k)) u).1
  let s1 : nonZeroDivisors (Polynomial k) := (IsLocalization.sec (nonZeroDivisors (Polynomial k)) u).2
  have h1 : u * algebraMap (Polynomial k) (Rat1 k) (s1 : Polynomial k) =
      algebraMap (Polynomial k) (Rat1 k) p1 :=
    IsLocalization.sec_spec (nonZeroDivisors (Polynomial k)) u
  let p2 : Polynomial k := (IsLocalization.sec (nonZeroDivisors (Polynomial k)) v).1
  let s2 : nonZeroDivisors (Polynomial k) := (IsLocalization.sec (nonZeroDivisors (Polynomial k)) v).2
  have h2 : v * algebraMap (Polynomial k) (Rat1 k) (s2 : Polynomial k) =
      algebraMap (Polynomial k) (Rat1 k) p2 :=
    IsLocalization.sec_spec (nonZeroDivisors (Polynomial k)) v
  have hs1 : (s1 : Polynomial k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s1.2
  have hs2 : (s2 : Polynomial k) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s2.2
  have hpoly : (p1 * (s2 : Polynomial k)) ^ 2 =
      Polynomial.X * (p2 * (s1 : Polynomial k)) ^ 2 := by
    apply IsFractionRing.injective (Polynomial k) (Rat1 k)
    simp only [map_pow, map_mul]
    have hs1' : algebraMap (Polynomial k) (Rat1 k) (s1 : Polynomial k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr hs1
    have hs2' : algebraMap (Polynomial k) (Rat1 k) (s2 : Polynomial k) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr hs2
    have hu : algebraMap (Polynomial k) (Rat1 k) p1 =
        u * algebraMap (Polynomial k) (Rat1 k) (s1 : Polynomial k) := h1.symm
    have hv : algebraMap (Polynomial k) (Rat1 k) p2 =
        v * algebraMap (Polynomial k) (Rat1 k) (s2 : Polynomial k) := h2.symm
    rw [hu, hv]
    linear_combination (algebraMap (Polynomial k) (Rat1 k) (s1 : Polynomial k)) ^ 2 *
      (algebraMap (Polynomial k) (Rat1 k) (s2 : Polynomial k)) ^ 2 * h
  have hzero : p1 * (s2 : Polynomial k) = 0 ∧ p2 * (s1 : Polynomial k) = 0 := by
    by_cases hq : p2 * (s1 : Polynomial k) = 0
    · rw [hq, zero_pow two_ne_zero, mul_zero] at hpoly
      exact ⟨sq_eq_zero_iff.mp hpoly, hq⟩
    · have hp : p1 * (s2 : Polynomial k) ≠ 0 := by
        intro hp
        rw [hp, zero_pow two_ne_zero] at hpoly
        have hX : (Polynomial.X : Polynomial k) ≠ 0 := Polynomial.X_ne_zero
        rcases mul_eq_zero.mp hpoly.symm with hX0 | hq0
        · exact hX hX0
        · exact hq (sq_eq_zero_iff.mp hq0)
      have hdeg := congrArg Polynomial.natDegree hpoly
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero 2 hq),
          Polynomial.natDegree_pow] at hdeg
      omega
  have hp1 : p1 = 0 := (mul_eq_zero.mp hzero.1).resolve_right hs2
  have hp2 : p2 = 0 := (mul_eq_zero.mp hzero.2).resolve_right hs1
  have hs1' : algebraMap (Polynomial k) (Rat1 k) (s1 : Polynomial k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr hs1
  have hs2' : algebraMap (Polynomial k) (Rat1 k) (s2 : Polynomial k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr hs2
  rw [hp1, map_zero] at h1
  rw [hp2, map_zero] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right hs1', (mul_eq_zero.mp h2).resolve_right hs2'⟩

private theorem poly_rat1_sq_eq_x_mul_sq {k : Type u} [Field k] (C D : Polynomial (Rat1 k))
    (h : C ^ 2 = Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2) :
    C = 0 ∧ D = 0 := by
  have hx0 : algebraMap (Polynomial k) (Rat1 k) Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr Polynomial.X_ne_zero
  by_cases hD : D = 0
  · rw [hD, zero_pow two_ne_zero, mul_zero] at h
    exact ⟨sq_eq_zero_iff.mp h, hD⟩
  · have hC : C ≠ 0 := by
      intro hC
      rw [hC, zero_pow two_ne_zero] at h
      rcases mul_eq_zero.mp h.symm with hx | hD2
      · exact hx0 (Polynomial.C_eq_zero.mp hx)
      · exact hD (sq_eq_zero_iff.mp hD2)
    have hdeg := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_mul hx0, Polynomial.natDegree_pow] at hdeg
    have hlc := congrArg Polynomial.leadingCoeff h
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_pow] at hlc
    have h0 := rat1_sq_eq_x_mul_sq C.leadingCoeff D.leadingCoeff hlc
    exact False.elim (Polynomial.leadingCoeff_ne_zero.mpr hD h0.2)

private theorem poly_rat1_quat_norm_zero {k : Type u} [Field k] :
    ∀ n : ℕ, ∀ A B C D : Polynomial (Rat1 k),
      A.natDegree + B.natDegree + C.natDegree + D.natDegree ≤ n →
      A ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * B ^ 2 =
        Polynomial.X * (C ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2) →
      A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  intro n
  induction n with
  | zero =>
    intro A B C D hdeg h
    have hA0 : A.natDegree = 0 := by omega
    have hB0 : B.natDegree = 0 := by omega
    have hC0 : C.natDegree = 0 := by omega
    have hD0 : D.natDegree = 0 := by omega
    have hev := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, zero_mul, sub_eq_zero] at hev
    have hAB := rat1_sq_eq_x_mul_sq (A.eval 0) (B.eval 0) hev
    have hA : A = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0]
      have : A.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hAB.1
      rw [this, map_zero]
    have hB : B = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hB0]
      have : B.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hAB.2
      rw [this, map_zero]
    rw [hA, hB, zero_pow two_ne_zero, mul_zero, sub_self] at h
    have hCD0 : C ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2 = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left Polynomial.X_ne_zero
    have hCD := poly_rat1_sq_eq_x_mul_sq C D (sub_eq_zero.mp hCD0)
    exact ⟨hA, hB, hCD.1, hCD.2⟩
  | succ n ih =>
    intro A B C D hdeg h
    by_cases hAB0 : A = 0 ∧ B = 0
    · rcases hAB0 with ⟨hA, hB⟩
      rw [hA, hB, zero_pow two_ne_zero, mul_zero, sub_self] at h
      have hCD0 : C ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2 = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left Polynomial.X_ne_zero
      have hCD := poly_rat1_sq_eq_x_mul_sq C D (sub_eq_zero.mp hCD0)
      exact ⟨hA, hB, hCD.1, hCD.2⟩
    · have hev := congrArg (Polynomial.eval 0) h
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, zero_mul, sub_eq_zero] at hev
      have hAB := rat1_sq_eq_x_mul_sq (A.eval 0) (B.eval 0) hev
      have hdvdA : Polynomial.X ∣ A := Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hAB.1)
      have hdvdB : Polynomial.X ∣ B := Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hAB.2)
      rcases hdvdA with ⟨A₁, rfl⟩
      rcases hdvdB with ⟨B₁, rfl⟩
      have h1 : Polynomial.X * (C ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2) =
          Polynomial.X * (Polynomial.X * (A₁ ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * B₁ ^ 2)) := by
        rw [← h]; ring
      have h2 : C ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2 =
          Polynomial.X * (A₁ ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * B₁ ^ 2) :=
        mul_left_cancel₀ Polynomial.X_ne_zero h1
      have hdegA : A₁.natDegree ≤ (Polynomial.X * A₁).natDegree := by
        by_cases hA1 : A₁ = 0
        · simp [hA1]
        · rw [Polynomial.natDegree_X_mul hA1]; omega
      have hdegB : B₁.natDegree ≤ (Polynomial.X * B₁).natDegree := by
        by_cases hB1 : B₁ = 0
        · simp [hB1]
        · rw [Polynomial.natDegree_X_mul hB1]; omega
      have hlt : C.natDegree + D.natDegree + A₁.natDegree + B₁.natDegree ≤ n := by
        by_cases hA1 : A₁ = 0
        · have hB1 : B₁ ≠ 0 := fun hB1 => hAB0 ⟨by simp [hA1], by simp [hB1]⟩
          rw [Polynomial.natDegree_X_mul hB1] at hdeg
          omega
        · rw [Polynomial.natDegree_X_mul hA1] at hdeg
          omega
      rcases ih C D A₁ B₁ hlt h2 with ⟨hC, hD, hA1, hB1⟩
      exact ⟨by simp [hA1], by simp [hB1], hC, hD⟩

private theorem rat2_quat_norm_ne_zero {k : Type u} [Field k] (a b c d : Rat2 k)
    (h : a ^ 2 - algebraMap (Rat1 k) (Rat2 k) (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * b ^ 2 -
         algebraMap (Polynomial (Rat1 k)) (Rat2 k) Polynomial.X * c ^ 2 +
         algebraMap (Rat1 k) (Rat2 k) (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) *
         algebraMap (Polynomial (Rat1 k)) (Rat2 k) Polynomial.X * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let p1 : Polynomial (Rat1 k) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) a).1
  let s1 : nonZeroDivisors (Polynomial (Rat1 k)) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) a).2
  have ha : a * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s1 : Polynomial (Rat1 k)) =
      algebraMap (Polynomial (Rat1 k)) (Rat2 k) p1 :=
    IsLocalization.sec_spec (nonZeroDivisors (Polynomial (Rat1 k))) a
  let p2 : Polynomial (Rat1 k) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) b).1
  let s2 : nonZeroDivisors (Polynomial (Rat1 k)) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) b).2
  have hb : b * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s2 : Polynomial (Rat1 k)) =
      algebraMap (Polynomial (Rat1 k)) (Rat2 k) p2 :=
    IsLocalization.sec_spec (nonZeroDivisors (Polynomial (Rat1 k))) b
  let p3 : Polynomial (Rat1 k) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) c).1
  let s3 : nonZeroDivisors (Polynomial (Rat1 k)) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) c).2
  have hc : c * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s3 : Polynomial (Rat1 k)) =
      algebraMap (Polynomial (Rat1 k)) (Rat2 k) p3 :=
    IsLocalization.sec_spec (nonZeroDivisors (Polynomial (Rat1 k))) c
  let p4 : Polynomial (Rat1 k) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) d).1
  let s4 : nonZeroDivisors (Polynomial (Rat1 k)) := (IsLocalization.sec (nonZeroDivisors (Polynomial (Rat1 k))) d).2
  have hd : d * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s4 : Polynomial (Rat1 k)) =
      algebraMap (Polynomial (Rat1 k)) (Rat2 k) p4 :=
    IsLocalization.sec_spec (nonZeroDivisors (Polynomial (Rat1 k))) d
  have hs1 : (s1 : Polynomial (Rat1 k)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s1.2
  have hs2 : (s2 : Polynomial (Rat1 k)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s2.2
  have hs3 : (s3 : Polynomial (Rat1 k)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s3.2
  have hs4 : (s4 : Polynomial (Rat1 k)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s4.2
  let A : Polynomial (Rat1 k) := p1 * s2 * s3 * s4
  let B : Polynomial (Rat1 k) := p2 * s1 * s3 * s4
  let C : Polynomial (Rat1 k) := p3 * s1 * s2 * s4
  let D : Polynomial (Rat1 k) := p4 * s1 * s2 * s3
  have hpoly : A ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * B ^ 2 =
      Polynomial.X * (C ^ 2 - Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) * D ^ 2) := by
    apply IsFractionRing.injective (Polynomial (Rat1 k)) (Rat2 k)
    have hCx : algebraMap (Polynomial (Rat1 k)) (Rat2 k)
        (Polynomial.C (algebraMap (Polynomial k) (Rat1 k) Polynomial.X)) =
        algebraMap (Rat1 k) (Rat2 k) (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) := rfl
    simp only [A, B, C, D, map_sub, map_mul, map_pow, hCx]
    have ha' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) p1 =
        a * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s1 : Polynomial (Rat1 k)) := ha.symm
    have hb' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) p2 =
        b * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s2 : Polynomial (Rat1 k)) := hb.symm
    have hc' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) p3 =
        c * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s3 : Polynomial (Rat1 k)) := hc.symm
    have hd' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) p4 =
        d * algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s4 : Polynomial (Rat1 k)) := hd.symm
    rw [ha', hb', hc', hd']
    linear_combination
      (algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s1 : Polynomial (Rat1 k))) ^ 2 *
      (algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s2 : Polynomial (Rat1 k))) ^ 2 *
      (algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s3 : Polynomial (Rat1 k))) ^ 2 *
      (algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s4 : Polynomial (Rat1 k))) ^ 2 * h
  rcases poly_rat1_quat_norm_zero (A.natDegree + B.natDegree + C.natDegree + D.natDegree)
      A B C D le_rfl hpoly with ⟨hA, hB, hC, hD⟩
  have hp1 : p1 = 0 := by
    have : ((p1 * (s2 : Polynomial (Rat1 k))) * (s3 : Polynomial (Rat1 k))) * (s4 : Polynomial (Rat1 k)) = 0 := hA
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs4)).resolve_right hs3)).resolve_right hs2)
  have hp2 : p2 = 0 := by
    have : ((p2 * (s1 : Polynomial (Rat1 k))) * (s3 : Polynomial (Rat1 k))) * (s4 : Polynomial (Rat1 k)) = 0 := hB
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs4)).resolve_right hs3)).resolve_right hs1)
  have hp3 : p3 = 0 := by
    have : ((p3 * (s1 : Polynomial (Rat1 k))) * (s2 : Polynomial (Rat1 k))) * (s4 : Polynomial (Rat1 k)) = 0 := hC
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs4)).resolve_right hs2)).resolve_right hs1)
  have hp4 : p4 = 0 := by
    have : ((p4 * (s1 : Polynomial (Rat1 k))) * (s2 : Polynomial (Rat1 k))) * (s3 : Polynomial (Rat1 k)) = 0 := hD
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs3)).resolve_right hs2)).resolve_right hs1)
  have hs1' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s1 : Polynomial (Rat1 k)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) (Rat2 k))).mpr hs1
  have hs2' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s2 : Polynomial (Rat1 k)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) (Rat2 k))).mpr hs2
  have hs3' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s3 : Polynomial (Rat1 k)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) (Rat2 k))).mpr hs3
  have hs4' : algebraMap (Polynomial (Rat1 k)) (Rat2 k) (s4 : Polynomial (Rat1 k)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) (Rat2 k))).mpr hs4
  rw [hp1, map_zero] at ha
  rw [hp2, map_zero] at hb
  rw [hp3, map_zero] at hc
  rw [hp4, map_zero] at hd
  exact ⟨(mul_eq_zero.mp ha).resolve_right hs1', (mul_eq_zero.mp hb).resolve_right hs2',
         (mul_eq_zero.mp hc).resolve_right hs3', (mul_eq_zero.mp hd).resolve_right hs4'⟩

private theorem qInv_mul_aux {F : Type u} [Field F] (u v a b c d : F)
    (hN : a ^ 2 - u * b ^ 2 - v * c ^ 2 + u * v * d ^ 2 ≠ 0) :
    let N := a ^ 2 - u * b ^ 2 - v * c ^ 2 + u * v * d ^ 2
    let q : Fin 4 → F := fun i => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
    let qInv : Fin 4 → F := fun i =>
      match i with | ⟨0, _⟩ => N⁻¹ * a | ⟨1, _⟩ => -(N⁻¹ * b) | ⟨2, _⟩ => -(N⁻¹ * c) | ⟨3, _⟩ => -(N⁻¹ * d)
    (fun k => ∑ i : Fin 4, ∑ j : Fin 4, qInv i * q j * qMul u v i j k) =
      (fun i : Fin 4 => if i.val = 0 then 1 else 0) := by
  intro N q qInv
  have hNN : N⁻¹ * N = 1 := inv_mul_cancel₀ hN
  funext k
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_four]
  fin_cases k
  · dsimp only [qInv, q]
    simp [qMul, qIdx, qCoeff]
    linear_combination hNN
  · dsimp only [qInv, q]
    simp [qMul, qIdx, qCoeff]
    ring
  · dsimp only [qInv, q]
    simp [qMul, qIdx, qCoeff]
    ring
  · dsimp only [qInv, q]
    simp [qMul, qIdx, qCoeff]
    ring

private theorem qOne_mul_aux {F : Type u} [Field F] (u v : F) (q : Fin 4 → F) :
    (fun k : Fin 4 => ∑ a : Fin 4, ∑ b : Fin 4, (if a.val = 0 then (1 : F) else 0) * q b * qMul u v a b k) = q := by
  funext k
  rw [Fin.sum_univ_four]
  simp_rw [Fin.sum_univ_four]
  fin_cases k <;> simp [qMul, qIdx, qCoeff]

private theorem mat_act_mul {K : Type u} [Field K] {A : FreeAlg K} {d₂ : ℕ} {hd₂ : 0 < d₂}
    (iso : FreeAlgIso A (matAlg K d₂ hd₂))
    (x y : Fin A.rank → K) (v : Fin d₂ → K) :
    (fun i : Fin d₂ => ∑ j : Fin d₂,
      (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l *
        (∑ a : Fin A.rank, ∑ b : Fin A.rank, x a * y b * A.mul a b l)) * v j) =
    (fun i : Fin d₂ => ∑ j : Fin d₂,
      (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * x l) *
      (∑ m : Fin d₂, (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (j, m)) l * y l) * v m)) := by
  funext i
  have hcoeff : ∀ j : Fin d₂,
      (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l *
        (∑ a : Fin A.rank, ∑ b : Fin A.rank, x a * y b * A.mul a b l)) =
      ∑ m : Fin d₂,
        (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv (i, m)) a * x a) *
        (∑ b : Fin A.rank, iso.toMat (finProdFinEquiv (m, j)) b * y b) := by
    intro j
    have h1 :
        ∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l *
          (∑ a : Fin A.rank, ∑ b : Fin A.rank, x a * y b * A.mul a b l) =
        ∑ a : Fin A.rank, ∑ b : Fin A.rank, x a * y b *
          (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * A.mul a b l) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun l _ => by ring))
    rw [h1]
    have hmap : ∀ a b : Fin A.rank,
        (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * A.mul a b l) =
        ∑ p : Fin (matAlg K d₂ hd₂).rank, ∑ q : Fin (matAlg K d₂ hd₂).rank,
          iso.toMat p a * iso.toMat q b * (matAlg K d₂ hd₂).mul p q (finProdFinEquiv (i, j)) :=
      fun a b => iso.map_mul a b (finProdFinEquiv (i, j))
    have h2 : ∀ a b : Fin A.rank,
        (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * A.mul a b l) =
        ∑ m : Fin d₂, iso.toMat (finProdFinEquiv (i, m)) a * iso.toMat (finProdFinEquiv (m, j)) b := by
      intro a b
      rw [hmap a b]
      change (∑ p : Fin (d₂ * d₂), ∑ q : Fin (d₂ * d₂), _) = _
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      dsimp only [matAlg]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, and_self, mul_one]
          · intro q2 _ hq2; rw [if_neg (fun h => hq2 h.2.2), mul_zero]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro q1 _ hq1
          exact Finset.sum_eq_zero (fun _ _ => by rw [if_neg (fun h => hq1 h.1.symm), mul_zero])
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro p1 _ hp1
        exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by
          rw [if_neg (fun h => hp1 h.2.1), mul_zero]))
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    simp_rw [h2]
    have h3 : ∀ m : Fin d₂,
        (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv (i, m)) a * x a) *
        (∑ b : Fin A.rank, iso.toMat (finProdFinEquiv (m, j)) b * y b) =
        ∑ a : Fin A.rank, ∑ b : Fin A.rank,
          x a * y b * (iso.toMat (finProdFinEquiv (i, m)) a * iso.toMat (finProdFinEquiv (m, j)) b) := by
      intro m
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    simp_rw [h3, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact Finset.sum_comm
  simp_rw [hcoeff]
  calc ∑ j : Fin d₂,
        (∑ m : Fin d₂,
          (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv (i, m)) a * x a) *
          (∑ b : Fin A.rank, iso.toMat (finProdFinEquiv (m, j)) b * y b)) * v j
      = ∑ j : Fin d₂, ∑ m : Fin d₂,
          (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv (i, m)) a * x a) *
          ((∑ b : Fin A.rank, iso.toMat (finProdFinEquiv (m, j)) b * y b) * v j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun m _ => by ring)
    _ = ∑ m : Fin d₂, ∑ j : Fin d₂,
          (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv (i, m)) a * x a) *
          ((∑ b : Fin A.rank, iso.toMat (finProdFinEquiv (m, j)) b * y b) * v j) := Finset.sum_comm
    _ = ∑ m : Fin d₂,
          (∑ a : Fin A.rank, iso.toMat (finProdFinEquiv (i, m)) a * x a) *
          (∑ j : Fin d₂, (∑ b : Fin A.rank, iso.toMat (finProdFinEquiv (m, j)) b * y b) * v j) :=
        Finset.sum_congr rfl (fun m _ => (Finset.mul_sum _ _ _).symm)

private theorem pure_tensor_mul {K : Type u} [Field K] (Q : FreeAlg K) (d₁ : ℕ) (hd₁ : 0 < d₁)
    (q₁ q₂ : Fin Q.rank → K) (r₁ s₁ r₂ s₂ : Fin d₁) :
    (fun idx : Fin (tensorAlg Q (matAlg K d₁ hd₁)).rank =>
      ∑ a : Fin (tensorAlg Q (matAlg K d₁ hd₁)).rank,
        ∑ b : Fin (tensorAlg Q (matAlg K d₁ hd₁)).rank,
          (let p : Fin Q.rank × Fin (d₁ * d₁) := finProdFinEquiv.symm a
           if p.2 = finProdFinEquiv (r₁, s₁) then q₁ p.1 else 0) *
          (let p : Fin Q.rank × Fin (d₁ * d₁) := finProdFinEquiv.symm b
           if p.2 = finProdFinEquiv (r₂, s₂) then q₂ p.1 else 0) *
          (tensorAlg Q (matAlg K d₁ hd₁)).mul a b idx) =
    if s₁ = r₂ then
      (fun idx : Fin (tensorAlg Q (matAlg K d₁ hd₁)).rank =>
        let p : Fin Q.rank × Fin (d₁ * d₁) := finProdFinEquiv.symm idx
        if p.2 = finProdFinEquiv (r₁, s₂) then
          (∑ a : Fin Q.rank, ∑ b : Fin Q.rank, q₁ a * q₂ b * Q.mul a b p.1)
        else 0)
    else 0 := by
  funext idx
  let pIdx : Fin Q.rank × Fin (d₁ * d₁) := finProdFinEquiv.symm idx
  dsimp only [tensorAlg]
  change (∑ a : Fin (Q.rank * (d₁ * d₁)), ∑ b : Fin (Q.rank * (d₁ * d₁)),
    (if (finProdFinEquiv.symm a : Fin Q.rank × Fin (d₁ * d₁)).2 = finProdFinEquiv (r₁, s₁)
      then q₁ (finProdFinEquiv.symm a : Fin Q.rank × Fin (d₁ * d₁)).1 else 0) *
    (if (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).2 = finProdFinEquiv (r₂, s₂)
      then q₂ (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).1 else 0) *
    (Q.mul (finProdFinEquiv.symm a : Fin Q.rank × Fin (d₁ * d₁)).1
           (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).1 pIdx.1 *
     (matAlg K d₁ hd₁).mul (finProdFinEquiv.symm a : Fin Q.rank × Fin (d₁ * d₁)).2
                           (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).2 pIdx.2)) = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have h1 : ∀ a1 : Fin Q.rank,
      (∑ a2 : Fin (d₁ * d₁), ∑ b : Fin (Q.rank * (d₁ * d₁)),
        (if a2 = finProdFinEquiv (r₁, s₁) then q₁ a1 else 0) *
        (if (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).2 = finProdFinEquiv (r₂, s₂)
          then q₂ (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).1 else 0) *
        (Q.mul a1 (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).1 pIdx.1 *
          (matAlg K d₁ hd₁).mul a2 (finProdFinEquiv.symm b : Fin Q.rank × Fin (d₁ * d₁)).2 pIdx.2)) =
      ∑ b1 : Fin Q.rank,
        q₁ a1 * q₂ b1 *
        (Q.mul a1 b1 pIdx.1 *
          (matAlg K d₁ hd₁).mul (finProdFinEquiv (r₁, s₁)) (finProdFinEquiv (r₂, s₂)) pIdx.2) := by
    intro a1
    rw [Finset.sum_eq_single (finProdFinEquiv (r₁, s₁))]
    · simp only [↓reduceIte]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      refine Finset.sum_congr rfl (fun b1 _ => ?_)
      rw [Finset.sum_eq_single (finProdFinEquiv (r₂, s₂))]
      · simp only [↓reduceIte]
      · intro b2 _ hb2; simp [hb2]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    · intro a2 _ ha2; exact Finset.sum_eq_zero (fun _ _ => by simp [ha2])
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  trans (∑ a1 : Fin Q.rank, ∑ b1 : Fin Q.rank,
    q₁ a1 * q₂ b1 *
      (Q.mul a1 b1 pIdx.1 *
        (matAlg K d₁ hd₁).mul (finProdFinEquiv (r₁, s₁)) (finProdFinEquiv (r₂, s₂)) pIdx.2))
  · exact Finset.sum_congr rfl (fun a1 _ => h1 a1)
  have hmat : (matAlg K d₁ hd₁).mul (finProdFinEquiv (r₁, s₁)) (finProdFinEquiv (r₂, s₂)) pIdx.2 =
      if s₁ = r₂ ∧ pIdx.2 = finProdFinEquiv (r₁, s₂) then 1 else 0 := by
    dsimp only [matAlg]
    simp only [Equiv.symm_apply_apply]
    by_cases hs : s₁ = r₂
    · by_cases hi : pIdx.2 = finProdFinEquiv (r₁, s₂)
      · rw [if_pos ⟨hs, by rw [hi, Equiv.symm_apply_apply], by rw [hi, Equiv.symm_apply_apply]⟩,
            if_pos ⟨hs, hi⟩]
      · rw [if_neg (fun h => hi (finProdFinEquiv.symm.injective (by
              rw [Equiv.symm_apply_apply]
              exact Prod.ext h.2.1.symm h.2.2.symm))),
            if_neg (fun h => hi h.2)]
    · rw [if_neg (fun h => hs h.1), if_neg (fun h => hs h.1)]
  simp_rw [hmat]
  by_cases hs : s₁ = r₂
  · simp only [hs, true_and, ↓reduceIte]
    change (∑ a1 : Fin Q.rank, ∑ b1 : Fin Q.rank,
      q₁ a1 * q₂ b1 * (Q.mul a1 b1 pIdx.1 * if pIdx.2 = finProdFinEquiv (r₁, s₂) then 1 else 0)) =
      if pIdx.2 = finProdFinEquiv (r₁, s₂) then ∑ a : Fin Q.rank, ∑ b : Fin Q.rank, q₁ a * q₂ b * Q.mul a b pIdx.1 else 0
    by_cases hi : pIdx.2 = finProdFinEquiv (r₁, s₂)
    · simp only [hi, ↓reduceIte, mul_one]
    · simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [hs, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
private theorem pure_sum_id {K : Type u} [Field K] (Q : FreeAlg K) (d₁ : ℕ) (hd₁ : 0 < d₁) :
    (∑ r : Fin d₁, fun idx : Fin (tensorAlg Q (matAlg K d₁ hd₁)).rank =>
      let p : Fin Q.rank × Fin (d₁ * d₁) := finProdFinEquiv.symm idx
      if p.2 = finProdFinEquiv (r, r) then Q.one p.1 else 0) =
    (tensorAlg Q (matAlg K d₁ hd₁)).one := by
  funext idx
  rw [Finset.sum_apply]
  dsimp only [tensorAlg, matAlg]
  set p : Fin Q.rank × Fin (d₁ * d₁) := finProdFinEquiv.symm idx
  set q2 : Fin d₁ × Fin d₁ := finProdFinEquiv.symm p.2
  split_ifs with hdiag
  · rw [mul_one]
    rw [Finset.sum_eq_single q2.1]
    · have heq : p.2 = finProdFinEquiv (q2.1, q2.1) := by
        have hp : p.2 = finProdFinEquiv q2 := (finProdFinEquiv.apply_symm_apply p.2).symm
        rw [hp]
        exact congrArg finProdFinEquiv (Prod.ext rfl hdiag.symm)
      rw [if_pos heq]
    · intro r _ hr
      rw [if_neg (fun h => hr (by
        have h' : q2 = (r, r) := by
          have := congrArg finProdFinEquiv.symm h
          rwa [Equiv.symm_apply_apply] at this
        exact (congrArg Prod.fst h').symm))]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · rw [mul_zero]
    exact Finset.sum_eq_zero (fun r _ => by
      rw [if_neg (fun h => hdiag (by
        have h' : q2 = (r, r) := by
          have := congrArg finProdFinEquiv.symm h
          rwa [Equiv.symm_apply_apply] at this
        exact (congrArg Prod.fst h').trans (congrArg Prod.snd h').symm))])

private theorem quat_rat2_not_split {k : Type u} [Field k] (h2 : (2 : k) ≠ 0) :
    let K := Rat2 k
    let xK : K := algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X)
    let yK : K := algebraMap (Polynomial (Rat1 k)) K Polynomial.X
    have hxK : xK ≠ 0 := by
      have hx1 : algebraMap (Polynomial k) (Rat1 k) Polynomial.X ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr Polynomial.X_ne_zero
      exact (map_ne_zero_iff _ (algebraMap (Rat1 k) K).injective).mpr hx1
    have hyK : yK ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) K)).mpr Polynomial.X_ne_zero
    have h2K : (2 : K) ≠ 0 := by
      have h21 : (2 : Rat1 k) ≠ 0 := by
        intro h
        have hm : algebraMap k (Rat1 k) 2 = 0 := by simpa [map_ofNat] using h
        exact h2 ((map_eq_zero_iff _ (algebraMap k (Rat1 k)).injective).mp hm)
      intro h
      have hm : algebraMap (Rat1 k) K 2 = 0 := by simpa [map_ofNat] using h
      exact h21 ((map_eq_zero_iff _ (algebraMap (Rat1 k) K).injective).mp hm)
    ∀ (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂),
      ¬ Nonempty (FreeAlgIso
        (tensorAlg (quatAzumaya K xK xK⁻¹ (mul_inv_cancel₀ hxK) yK yK⁻¹ (mul_inv_cancel₀ hyK)
          (2 : K)⁻¹ (mul_inv_cancel₀ h2K)).toFreeAlg (matAlg K d₁ hd₁))
        (matAlg K d₂ hd₂)) := by
  intro K xK yK hxK hyK h2K d₁ d₂ hd₁ hd₂ ⟨iso⟩
  let Q := quatAzumaya K xK xK⁻¹ (mul_inv_cancel₀ hxK) yK yK⁻¹ (mul_inv_cancel₀ hyK)
    (2 : K)⁻¹ (mul_inv_cancel₀ h2K)
  -- Step 1: Dimension equality 4 * d₁² = d₂², hence d₂ = 2 * d₁
  let linEquiv : (Fin (tensorAlg Q.toFreeAlg (matAlg K d₁ hd₁)).rank → K) ≃ₗ[K]
      (Fin (matAlg K d₂ hd₂).rank → K) :=
    { toFun := fun v i => ∑ j, iso.toMat i j * v j
      invFun := fun w j => ∑ i, iso.invMat j i * w i
      map_add' := fun v₁ v₂ => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      left_inv := fun v => by
        funext j
        dsimp only
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j]
        · have h1 : (∑ x, iso.invMat j x * (iso.toMat x j * v j)) =
              (∑ x, iso.invMat j x * iso.toMat x j) * v j := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
          rw [h1, iso.inv_to, if_pos rfl, one_mul]
        · intro k _ hk
          have h1 : (∑ x, iso.invMat j x * (iso.toMat x k * v k)) =
              (∑ x, iso.invMat j x * iso.toMat x k) * v k := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
          rw [h1, iso.inv_to, if_neg (Ne.symm hk), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      right_inv := fun w => by
        funext i
        dsimp only
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single i]
        · have h1 : (∑ x, iso.toMat i x * (iso.invMat x i * w i)) =
              (∑ x, iso.toMat i x * iso.invMat x i) * w i := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
          rw [h1, iso.to_inv, if_pos rfl, one_mul]
        · intro k _ hk
          have h1 : (∑ x, iso.toMat i x * (iso.invMat x k * w k)) =
              (∑ x, iso.toMat i x * iso.invMat x k) * w k := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
          rw [h1, iso.to_inv, if_neg (Ne.symm hk), zero_mul]
        · intro h'; exact (h' (Finset.mem_univ _)).elim }
  have hcard : 4 * (d₁ * d₁) = d₂ * d₂ := by
    have hfr := linEquiv.finrank_eq
    rw [Module.finrank_pi K, Module.finrank_pi K, Fintype.card_fin, Fintype.card_fin] at hfr
    exact hfr
  have hd2 : d₂ = 2 * d₁ := by
    nlinarith
  -- Step 2: Action of A := Q ⊗ M_{d₁}(K) on V := Fin d₂ → K via iso and standard matrix action
  let A := tensorAlg Q.toFreeAlg (matAlg K d₁ hd₁)
  let act : (Fin A.rank → K) → (Fin d₂ → K) → (Fin d₂ → K) := fun x v i =>
    ∑ j : Fin d₂, (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * x l) * v j
  have hact_add : ∀ x y v, act (x + y) v = act x v + act y v := by
    intro x y v; funext i
    simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
  have hact_smul : ∀ (c : K) x v, act (c • x) v = c • act x v := by
    intro c x v; funext i
    simp only [act, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hact_vadd : ∀ x v₁ v₂, act x (v₁ + v₂) = act x v₁ + act x v₂ := by
    intro x v₁ v₂; funext i
    simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hact_vsmul : ∀ (c : K) x v, act x (c • v) = c • act x v := by
    intro c x v; funext i
    simp only [act, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hact_zero : ∀ v, act 0 v = 0 := by
    intro v; funext i; simp [act]
  have hact_one : ∀ v, act A.one v = v := by
    intro v; funext i
    simp only [act]
    have h1 : ∀ j : Fin d₂,
        ∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * A.one l =
        if i = j then 1 else 0 := by
      intro j
      have hm := iso.map_one (finProdFinEquiv (i, j))
      change (∑ l : Fin A.rank, iso.toMat (finProdFinEquiv (i, j)) l * A.one l) =
        (matAlg K d₂ hd₂).one (finProdFinEquiv (i, j)) at hm
      rw [hm]
      dsimp only [matAlg]
      simp only [Equiv.symm_apply_apply]
    simp_rw [h1]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  let algMul : (Fin A.rank → K) → (Fin A.rank → K) → (Fin A.rank → K) := fun x y k =>
    ∑ a : Fin A.rank, ∑ b : Fin A.rank, x a * y b * A.mul a b k
  have hact_mul : ∀ x y v, act (algMul x y) v = act x (act y v) :=
    fun x y v => mat_act_mul iso x y v
  -- Step 3: Matrix units E_{r, s} = 1_Q ⊗ e_{r, s} and pure tensors q ⊗ e_{r, s}
  let pure : (Fin 4 → K) → Fin d₁ → Fin d₁ → (Fin A.rank → K) := fun q r s idx =>
    let p : Fin 4 × Fin (d₁ * d₁) := finProdFinEquiv.symm idx
    if p.2 = finProdFinEquiv (r, s) then q p.1 else 0
  have hpure_mul : ∀ q₁ q₂ r₁ s₁ r₂ s₂,
      algMul (pure q₁ r₁ s₁) (pure q₂ r₂ s₂) =
      if s₁ = r₂ then pure (fun k => ∑ a : Fin 4, ∑ b : Fin 4, q₁ a * q₂ b * Q.mul a b k) r₁ s₂ else 0 :=
    fun q₁ q₂ r₁ s₁ r₂ s₂ => pure_tensor_mul Q.toFreeAlg d₁ hd₁ q₁ q₂ r₁ s₁ r₂ s₂
  let i0 : Fin d₁ := ⟨0, hd₁⟩
  let qOne : Fin 4 → K := Q.one
  have hsum_id : (∑ r : Fin d₁, pure qOne r r) = A.one :=
    pure_sum_id Q.toFreeAlg d₁ hd₁
  have hqOne_mul : ∀ q : Fin 4 → K,
      (fun k => ∑ a : Fin 4, ∑ b : Fin 4, qOne a * q b * Q.mul a b k) = q :=
    fun q => qOne_mul_aux xK yK q
  -- Step 4: Subspace W := {v | act (pure qOne i0 i0) v = v} and LinearEquiv V ≃ₗ[K] (Fin d₁ → W)
  let W : Submodule K (Fin d₂ → K) :=
    { carrier := {v | act (pure qOne i0 i0) v = v}
      add_mem' := fun {v₁ v₂} h₁ h₂ => by
        change act (pure qOne i0 i0) (v₁ + v₂) = v₁ + v₂
        rw [hact_vadd, h₁, h₂]
      zero_mem' := by
        change act (pure qOne i0 i0) 0 = 0
        funext i; simp [act]
      smul_mem' := fun c {v} hv => by
        change act (pure qOne i0 i0) (c • v) = c • v
        rw [hact_vsmul, hv] }
  have hmemW : ∀ q : Fin 4 → K, ∀ s : Fin d₁, ∀ v : Fin d₂ → K,
      act (pure q i0 s) v ∈ W := by
    intro q s v
    change act (pure qOne i0 i0) (act (pure q i0 s) v) = act (pure q i0 s) v
    rw [← hact_mul, hpure_mul qOne q i0 i0 i0 s, if_pos rfl]; congr 1; exact congrArg (fun f => pure f i0 s) (hqOne_mul q)
  let decomp : (Fin d₂ → K) ≃ₗ[K] (Fin d₁ → W) :=
    { toFun := fun v r => ⟨act (pure qOne i0 r) v, hmemW qOne r v⟩
      invFun := fun f => ∑ r : Fin d₁, act (pure qOne r i0) (f r).1
      map_add' := fun v₁ v₂ => by
        funext r; apply Subtype.ext; exact hact_vadd _ v₁ v₂
      map_smul' := fun c v => by
        funext r; apply Subtype.ext; exact hact_vsmul c _ v
      left_inv := fun v => by
        have h1 : ∀ r : Fin d₁,
            act (pure qOne r i0) (act (pure qOne i0 r) v) = act (pure qOne r r) v := by
          intro r
          rw [← hact_mul, hpure_mul qOne qOne r i0 i0 r, if_pos rfl]; congr 1; exact congrArg (fun f => pure f r r) (hqOne_mul qOne)
        simp_rw [h1]
        have hsum_act : ∀ s : Finset (Fin d₁),
            (∑ r ∈ s, act (pure qOne r r) v) = act (∑ r ∈ s, pure qOne r r) v := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [hact_zero]
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, ← hact_add]
        rw [hsum_act, hsum_id, hact_one]
      right_inv := fun f => by
        funext s; apply Subtype.ext
        have hsum_vact : ∀ (t : Finset (Fin d₁)) (g : Fin d₁ → (Fin d₂ → K)),
            act (pure qOne i0 s) (∑ r ∈ t, g r) = ∑ r ∈ t, act (pure qOne i0 s) (g r) := by
          intro t g
          induction t using Finset.cons_induction with
          | empty => funext i; simp [act]
          | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, hact_vadd, ih]
        dsimp only
        rw [hsum_vact]
        rw [Finset.sum_eq_single s]
        · rw [← hact_mul, hpure_mul qOne qOne i0 s s i0, if_pos rfl]
          have hq1 : pure (fun k => ∑ a : Fin 4, ∑ b : Fin 4, qOne a * qOne b * Q.mul a b k) i0 i0 = pure qOne i0 i0 :=
            congrArg (fun g => pure g i0 i0) (hqOne_mul qOne)
          rw [hq1]
          exact (f s).2
        · intro r _ hr
          rw [← hact_mul, hpure_mul, if_neg (Ne.symm hr), hact_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim }
  have hfinW : Module.finrank K W = 2 := by
    have hfr := decomp.finrank_eq
    rw [Module.finrank_pi K, Module.finrank_pi_fintype K] at hfr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfr
    exact (Nat.mul_left_cancel hd₁ (by linarith)).symm
  -- Step 5: Pick non-zero w₀ ∈ W and inject Q into W via q ↦ act (q ⊗ E_{0,0}) w₀
  have hWnontriv : ∃ w₀ : W, w₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hW0 : W ≃ₗ[K] (Fin 0 → K) :=
      { toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => 0
        map_add' := fun _ _ => funext fun i => Fin.elim0 i
        map_smul' := fun _ _ => funext fun i => Fin.elim0 i
        left_inv := fun w => (h w).symm
        right_inv := fun f => funext fun i => Fin.elim0 i }
    have : Module.finrank K W = 0 := by
      rw [hW0.finrank_eq, Module.finrank_pi]; simp
    omega
  rcases hWnontriv with ⟨w₀, hw₀⟩
  let embed : (Fin 4 → K) →ₗ[K] W :=
    { toFun := fun q => ⟨act (pure q i0 i0) w₀.1, hmemW q i0 w₀.1⟩
      map_add' := fun q₁ q₂ => by
        apply Subtype.ext
        change act (pure (q₁ + q₂) i0 i0) w₀.1 = act (pure q₁ i0 i0) w₀.1 + act (pure q₂ i0 i0) w₀.1
        have hp : pure (q₁ + q₂) i0 i0 = pure q₁ i0 i0 + pure q₂ i0 i0 := by
          funext idx; dsimp only [pure, Pi.add_apply]; split_ifs <;> simp
        rw [hp, hact_add]
      map_smul' := fun c q => by
        apply Subtype.ext
        change act (pure (c • q) i0 i0) w₀.1 = c • act (pure q i0 i0) w₀.1
        have hp : pure (c • q) i0 i0 = c • pure q i0 i0 := by
          funext idx; dsimp only [pure, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
        rw [hp, hact_smul] }
  have hinj : Function.Injective embed := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hq0
    let a := q 0; let b := q 1; let c := q 2; let d := q 3
    let N : K := a ^ 2 - xK * b ^ 2 - yK * c ^ 2 + xK * yK * d ^ 2
    have hN : N ≠ 0 := by
      intro hN0
      rcases rat2_quat_norm_ne_zero a b c d hN0 with ⟨ha, hb, hc, hd⟩
      apply hq0
      funext i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    let qInv : Fin 4 → K := fun i =>
      match i with
      | ⟨0, _⟩ => N⁻¹ * a
      | ⟨1, _⟩ => -(N⁻¹ * b)
      | ⟨2, _⟩ => -(N⁻¹ * c)
      | ⟨3, _⟩ => -(N⁻¹ * d)
    have hq_eq : q = (fun i : Fin 4 => match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d) := by
      funext i; fin_cases i <;> rfl
    have hqInv_mul : (fun k => ∑ i : Fin 4, ∑ j : Fin 4, qInv i * q j * Q.mul i j k) = qOne := by
      rw [hq_eq]
      exact qInv_mul_aux xK yK a b c d hN
    have hzero : act (pure q i0 i0) w₀.1 = 0 := congrArg Subtype.val hq
    have hw0_eq : w₀.1 = 0 := by
      calc w₀.1 = act (pure qOne i0 i0) w₀.1 := w₀.2.symm
        _ = act (algMul (pure qInv i0 i0) (pure q i0 i0)) w₀.1 := by
            rw [hpure_mul qInv q i0 i0 i0 i0, if_pos rfl]
            congr 1
            exact (congrArg (fun g => pure g i0 i0) hqInv_mul).symm
        _ = act (pure qInv i0 i0) (act (pure q i0 i0) w₀.1) := hact_mul _ _ _
        _ = act (pure qInv i0 i0) 0 := by rw [hzero]
        _ = 0 := by funext i; simp [act]
    exact hw₀ (Subtype.ext hw0_eq)
  have hle : Module.finrank K (Fin 4 → K) ≤ Module.finrank K W :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi K, Fintype.card_fin, hfinW] at hle
  omega

private noncomputable def evalRat2 (k : Type u) [Field k] : LaurentPoly2 k →+* Rat2 k :=
  let K := Rat2 k
  let xK : K := algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X)
  let yK : K := algebraMap (Polynomial (Rat1 k)) K Polynomial.X
  have hxK : xK ≠ 0 := by
    have hx1 : algebraMap (Polynomial k) (Rat1 k) Polynomial.X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr Polynomial.X_ne_zero
    exact (map_ne_zero_iff _ (algebraMap (Rat1 k) K).injective).mpr hx1
  have hyK : yK ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) K)).mpr Polynomial.X_ne_zero
  let g : Multiplicative (ℤ × ℤ) →* K :=
    { toFun := fun p => xK ^ (Multiplicative.toAdd p).1 * yK ^ (Multiplicative.toAdd p).2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add₀ hxK, zpow_add₀ hyK]
        ring }
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (Rat1 k) K).comp (algebraMap k (Rat1 k))) g (fun _ _ => Commute.all _ _)

private theorem part3_quaternion (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ c : FunctorialBrauerClass (pairUnitSubcat k),
      (∀ X : PairUnitObj k,
        @BrauerGroup.mul X.R X.commRing (c.val X) (c.val X) =
          @BrauerGroup.trivial X.R X.commRing) ∧
      c.val (torus2 k) ≠ BrauerGroup.trivial (LaurentPoly2 k) := by
  refine ⟨quatFunctorialClass k h2, ?_, ?_⟩
  · intro X
    let _ := X.commRing
    dsimp only [quatFunctorialClass]
    conv_lhs =>
      arg 2
      rw [quatAzumaya_eq_op]
    exact brauer_mul_op _
  · intro htriv
    let K := Rat2 k
    let φ : LaurentPoly2 k →+* K := evalRat2 k
    have hpb : BrauerGroup.pullback φ ((quatFunctorialClass k h2).val (torus2 k)) =
        BrauerGroup.trivial K := by
      rw [htriv, pullback_trivial]
    have hfu : φ (torus2 k).u =
        algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) := by
      change AddMonoidAlgebra.liftNCRingHom _ _ (fun _ _ => Commute.all _ _) (AddMonoidAlgebra.single (1, 0) 1) = _
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      simp [K]
    have hfv : φ (torus2 k).v =
        algebraMap (Polynomial (Rat1 k)) K Polynomial.X := by
      change AddMonoidAlgebra.liftNCRingHom _ _ (fun _ _ => Commute.all _ _) (AddMonoidAlgebra.single (0, 1) 1) = _
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      simp [K]
    have hxK : algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X) ≠ 0 := by
      have hx1 : algebraMap (Polynomial k) (Rat1 k) Polynomial.X ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (Rat1 k))).mpr Polynomial.X_ne_zero
      exact (map_ne_zero_iff _ (algebraMap (Rat1 k) K).injective).mpr hx1
    have hyK : algebraMap (Polynomial (Rat1 k)) K Polynomial.X ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (Rat1 k)) K)).mpr Polynomial.X_ne_zero
    have h2K : (2 : K) ≠ 0 := by
      have h21 : (2 : Rat1 k) ≠ 0 := by
        intro h
        have hm : algebraMap k (Rat1 k) 2 = 0 := by simpa [map_ofNat] using h
        exact h2 ((map_eq_zero_iff _ (algebraMap k (Rat1 k)).injective).mp hm)
      intro h
      have hm : algebraMap (Rat1 k) K 2 = 0 := by simpa [map_ofNat] using h
      exact h21 ((map_eq_zero_iff _ (algebraMap (Rat1 k) K).injective).mp hm)
    let _ := (torus2 k).commRing
    have h2T : (2 : (torus2 k).R) * (torus2 k).algebraMap (2 : k)⁻¹ = 1 := by
      have h : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
      have hm := congrArg (torus2 k).algebraMap h
      simpa [map_mul, map_ofNat] using hm
    have hbc : ((quatAzumaya (LaurentPoly2 k) (torus2 k).u (torus2 k).uInv (torus2 k).u_mul_inv
          (torus2 k).v (torus2 k).vInv (torus2 k).v_mul_inv
          ((torus2 k).algebraMap (2 : k)⁻¹) h2T).baseChange φ) =
        quatAzumaya K
          (algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X))
          (algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X))⁻¹
          (mul_inv_cancel₀ hxK)
          (algebraMap (Polynomial (Rat1 k)) K Polynomial.X)
          (algebraMap (Polynomial (Rat1 k)) K Polynomial.X)⁻¹
          (mul_inv_cancel₀ hyK)
          (2 : K)⁻¹ (mul_inv_cancel₀ h2K) :=
      quatAzumaya_baseChange φ _ _ _ _ _ _ _ h2T _ _ _ _ _ _ _ (mul_inv_cancel₀ h2K) hfu hfv
    have hpb2 : BrauerGroup.mk (quatAzumaya K
          (algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X))
          (algebraMap (Rat1 k) K (algebraMap (Polynomial k) (Rat1 k) Polynomial.X))⁻¹
          (mul_inv_cancel₀ hxK)
          (algebraMap (Polynomial (Rat1 k)) K Polynomial.X)
          (algebraMap (Polynomial (Rat1 k)) K Polynomial.X)⁻¹
          (mul_inv_cancel₀ hyK)
          (2 : K)⁻¹ (mul_inv_cancel₀ h2K)) = BrauerGroup.mk (trivialAzumaya K) :=
      (congrArg BrauerGroup.mk hbc).symm.trans hpb
    rcases brauerEquiv_of_eq hpb2 with ⟨d₁, d₂, hd₁, hd₂, ⟨iso⟩⟩
    have htrivR : FreeAlgIso (tensorAlg (trivialAzumaya K).toFreeAlg (matAlg K d₂ hd₂))
                             (matAlg K d₂ hd₂) :=
      isoOfEquiv
        (fun i => (finProdFinEquiv.symm i).2)
        (fun j => finProdFinEquiv (⟨0, Nat.one_pos⟩, j))
        (fun i => by
          have h1 : ((⟨0, Nat.one_pos⟩ : Fin (trivialAzumaya K).rank), (finProdFinEquiv.symm i).2) =
              finProdFinEquiv.symm i := Prod.ext (Fin.ext (by dsimp only [trivialAzumaya]; omega)) rfl
          rw [h1]; exact finProdFinEquiv.apply_symm_apply i)
        (fun j => by simp only [Equiv.symm_apply_apply])
        (fun i => by dsimp only [tensorAlg, trivialAzumaya]; exact one_mul _)
        (fun a b k => by dsimp only [tensorAlg, trivialAzumaya]; exact one_mul _)
    exact quat_rat2_not_split h2 d₁ d₂ hd₁ hd₂ ⟨isoTrans iso htrivR⟩

end OMA.S_mo_250441

theorem OMA.solution : type_of% @OMA.S_mo_250441.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A B C
    exact ⟨OMA.S_mo_250441.brauer_mul_assoc A B C,
           OMA.S_mo_250441.brauer_mul_comm A B,
           OMA.S_mo_250441.brauer_mul_trivial A,
           OMA.S_mo_250441.brauer_mul_op A⟩
  · exact OMA.S_mo_250441.part2_rigidity
  · exact OMA.S_mo_250441.part3_quaternion k
