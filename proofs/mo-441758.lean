import OMAStatements.S_mo_441758

namespace OMA.S_mo_441758
open Polynomial
variable {K : Type} [Field K]

private theorem support {A : Type} [CommRing A] (n : Nat) (D : A → A)
    (h : orderLE n D) (hz : D 0 = 0) {x y : A} (e : x * y = 0) :
    x ^ (n+1) * D y = 0 := by
  induction n generalizing D with
  | zero => rw [pow_one, ← h x y, e, hz]
  | succ n ih =>
    have t := ih _ (h x) (by simp [hz])
    rw [e, hz, zero_sub, mul_neg, neg_eq_zero] at t
    rw [pow_succ, mul_assoc]
    exact t

private def diag (x : K[X]) : node K := ⟨(x, x), rfl⟩

private theorem sliced (n : Nat) (D : node K → node K) (h : orderLE n D) :
    orderLE n (fun x => left K (D (diag x))) ∧
    orderLE n (fun x => right K (D (diag x))) := by
  induction n generalizing D with
  | zero =>
    constructor
    · intro a x; exact congrArg (left K) (h (diag a) (diag x))
    · intro a x; exact congrArg (right K) (h (diag a) (diag x))
  | succ n ih =>
    constructor
    · intro a; exact (ih _ (h (diag a))).1
    · intro a; exact (ih _ (h (diag a))).2

private theorem joined (n : Nat) (D : node K → node K) (L R : K[X] → K[X])
    (h : ∀ x, left K (D x) = L (left K x) ∧ right K (D x) = R (right K x))
    (hl : orderLE n L) (hr : orderLE n R) : orderLE n D := by
  induction n generalizing D L R with
  | zero =>
    intro a x
    apply Subtype.ext
    apply Prod.ext
    · change left K (D (a*x)) = left K a * left K (D x)
      rw [(h _).1, (h _).1]
      exact hl _ _
    · change right K (D (a*x)) = right K a * right K (D x)
      rw [(h _).2, (h _).2]
      exact hr _ _
  | succ n ih =>
    intro a
    refine ih _ _ _ ?_ (hl (left K a)) (hr (right K a))
    intro x
    exact ⟨congrArg₂ (fun p q => p - left K a * q) (h (a*x)).1 (h x).1,
           congrArg₂ (fun p q => p - right K a * q) (h (a*x)).2 (h x).2⟩

end OMA.S_mo_441758
open OMA.S_mo_441758 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_441758.main := by
  intro K _ n
  constructor
  · intro D hd
    let L : K[X] →ₗ[K] K[X] :=
      { toFun := fun x => left K (D (diag x))
        map_add' := fun x y => congrArg (left K) (D.map_add (diag x) (diag y))
        map_smul' := fun c x => congrArg (left K) (D.map_smul c (diag x)) }
    let R : K[X] →ₗ[K] K[X] :=
      { toFun := fun x => right K (D (diag x))
        map_add' := fun x y => congrArg (right K) (D.map_add (diag x) (diag y))
        map_smul' := fun c x => congrArg (right K) (D.map_smul c (diag x)) }
    have ha : acts K D L R := by
      intro x
      constructor
      · let t : node K := ⟨(X,0), by change (X : K[X]).coeff 0 = (0 : K[X]).coeff 0; simp⟩
        have hy : t * (x - diag (left K x)) = 0 := by
          apply Subtype.ext
          apply Prod.ext
          · change X * (left K x - left K x) = 0
            simp
          · exact zero_mul _
        have hs := support n D hd D.map_zero hy
        rw [D.map_sub] at hs
        have ht : (X : K[X]) ^ (n+1) * (left K (D x) - L (left K x)) = 0 :=
          congrArg (left K) hs
        exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ X_ne_zero))
      · let t : node K := ⟨(0,X), by change (0 : K[X]).coeff 0 = (X : K[X]).coeff 0; simp⟩
        have hy : t * (x - diag (right K x)) = 0 := by
          apply Subtype.ext
          apply Prod.ext
          · exact zero_mul _
          · change X * (right K x - right K x) = 0
            simp
        have hs := support n D hd D.map_zero hy
        rw [D.map_sub] at hs
        have ht : (X : K[X]) ^ (n+1) * (right K (D x) - R (right K x)) = 0 :=
          congrArg (right K) hs
        exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ X_ne_zero))
    exact ⟨L,R,ha,(sliced n D hd).1,(sliced n D hd).2,by
      intro x y h
      let z : node K := ⟨(x,y), h⟩
      change (L (left K z)).coeff 0 = (R (right K z)).coeff 0
      rw [← (ha z).1, ← (ha z).2]
      exact (D z).property⟩
  · intro L R hl hr hc
    let D : node K →ₗ[K] node K :=
      { toFun := fun z => ⟨(L (left K z),R (right K z)), hc _ _ z.property⟩
        map_add' := fun x y => Subtype.ext (Prod.ext (L.map_add _ _) (R.map_add _ _))
        map_smul' := fun c x => Subtype.ext (Prod.ext (L.map_smul c _) (R.map_smul c _)) }
    have ha : acts K D L R := fun _ => ⟨rfl,rfl⟩
    refine ⟨D,⟨ha,joined n D L R ha hl hr⟩,?_⟩
    intro E he
    exact LinearMap.ext fun x => Subtype.ext (Prod.ext (he.1 x).1 (he.1 x).2)
