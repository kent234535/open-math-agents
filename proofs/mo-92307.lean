import OMAStatements.S_mo_92307
import Mathlib.Init

/-!
# Proof of mo-92307: Khovanov-Rozansky `sl_2` Homology vs. Original Khovanov Homology

Constructive, first-principles proof of the main theorem establishing:
1. `H^0(M_○) ≅ k^2`, `H^1(M_○) = 0`, `H^0(M_○○) ≅ k^4`, `H^1(M_○○) = 0` for the
   `sl_2` Khovanov-Rozansky matrix factorizations over any field `k` with `char ≠ 3`.
2. The KR merge (`p(x, y) ↦ p(x, x)`) and split (`p(x) ↦ 3(x + y) p(x)`) morphisms
   induce `krFrobAlg k`, both `krFrobAlg k` and `khFrobAlg k` satisfy all commutative
   Frobenius algebra axioms, and `1 ↦ 1, x ↦ 3⁻¹ x` is a strict Frobenius isomorphism
   `krFrobAlg k ≃ khFrobAlg k`.
3. For any link resolution cube `D` and any Frobenius isomorphism `φ : F1 ≃ F2`,
   the tensor-power map `Φ_v = φ^{⊗ c(v)}` is an isomorphism of chain complexes
   `Φ ∘ d_{F1} = d_{F2} ∘ Φ`.
4. Explicit concrete instantiation over `𝔽_5` for the unknot (`dim H^0 = 2`) and the
   Hopf link (`d^1 ∘ d^0 = 0`, `dim H^0 = 2`, `dim H^1 = 0`, `dim H^2 = 2`) in both
   `sl_2` KR homology and original Khovanov homology.
-/

namespace OMA.S_mo_92307

/-! ## Section 1: Elementary Field and `fieldFinSum` Lemmas -/

private theorem add_zero (k : FieldCharNe3) (a : k.Carrier) : k.add a k.zero = a := by
  rw [k.add_comm, k.zero_add]

private theorem add_right_neg (k : FieldCharNe3) (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem neg_zero (k : FieldCharNe3) : k.neg k.zero = k.zero := by
  have h := k.add_left_neg k.zero
  rw [add_zero] at h
  exact h

private theorem neg_neg (k : FieldCharNe3) (a : k.Carrier) : k.neg (k.neg a) = a := by
  have h1 : k.add (k.neg (k.neg a)) (k.neg a) = k.zero := k.add_left_neg (k.neg a)
  have h2 := congrArg (fun z => k.add z a) h1
  rw [k.add_assoc, k.add_left_neg, add_zero, k.zero_add] at h2
  exact h2

private theorem neg_add (k : FieldCharNe3) (a b : k.Carrier) :
    k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := by
  have h1 : k.add (k.add (k.neg a) (k.neg b)) (k.add a b) = k.zero := by
    calc k.add (k.add (k.neg a) (k.neg b)) (k.add a b)
        = k.add (k.neg a) (k.add (k.neg b) (k.add a b)) := k.add_assoc _ _ _
      _ = k.add (k.neg a) (k.add (k.neg b) (k.add b a)) := by rw [k.add_comm a b]
      _ = k.add (k.neg a) (k.add (k.add (k.neg b) b) a) := by rw [k.add_assoc]
      _ = k.add (k.neg a) a := by rw [k.add_left_neg, k.zero_add]
      _ = k.zero := k.add_left_neg a
  have h2 := congrArg (fun z => k.add z (k.neg (k.add a b))) h1
  rw [k.zero_add, k.add_assoc, add_right_neg, add_zero] at h2
  exact h2.symm

private theorem sub_eq_zero_iff (k : FieldCharNe3) (a b : k.Carrier) :
    k.add a (k.neg b) = k.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun z => k.add z b) h
    rw [k.add_assoc, k.add_left_neg, add_zero, k.zero_add] at h2
    exact h2
  · intro h
    subst h
    exact add_right_neg k a

private theorem mul_one (k : FieldCharNe3) (a : k.Carrier) : k.mul a k.one = a := by
  rw [k.mul_comm, k.one_mul]

private theorem mul_zero (k : FieldCharNe3) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h1 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.left_distrib, k.zero_add]
  have h2 := congrArg (k.add (k.neg (k.mul a k.zero))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

private theorem zero_mul (k : FieldCharNe3) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, mul_zero]

private theorem mul_neg (k : FieldCharNe3) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  have h1 : k.add (k.mul a (k.neg b)) (k.mul a b) = k.zero := by
    rw [← k.left_distrib, k.add_left_neg, mul_zero]
  have h2 := congrArg (fun z => k.add z (k.neg (k.mul a b))) h1
  rw [k.add_assoc, add_right_neg, add_zero, k.zero_add] at h2
  exact h2

private theorem neg_mul (k : FieldCharNe3) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, mul_neg, k.mul_comm]

private theorem inv_mul_cancel (k : FieldCharNe3) (a : k.Carrier) (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

private theorem three_mul_inv (k : FieldCharNe3) :
    k.mul (fieldThree k) (k.inv (fieldThree k)) = k.one :=
  k.mul_inv_cancel (fieldThree k) k.three_ne_zero

private theorem inv_three_mul (k : FieldCharNe3) :
    k.mul (k.inv (fieldThree k)) (fieldThree k) = k.one :=
  inv_mul_cancel k (fieldThree k) k.three_ne_zero

private theorem mul_three_eq_zero (k : FieldCharNe3) (a : k.Carrier)
    (h : k.mul (fieldThree k) a = k.zero) : a = k.zero := by
  have h2 := congrArg (k.mul (k.inv (fieldThree k))) h
  rw [← k.mul_assoc, inv_three_mul, k.one_mul, mul_zero] at h2
  exact h2

private theorem fieldFinSum_two (k : FieldCharNe3) (f : Fin 2 → k.Carrier) :
    fieldFinSum k f = k.add (f 0) (f 1) := by
  change k.add (k.add k.zero (f ⟨0, by decide⟩)) (f ⟨1, by decide⟩) = k.add (f 0) (f 1)
  rw [k.zero_add]
  rfl

private theorem fieldFinSum_zero (k : FieldCharNe3) {n : Nat} (f : Fin n → k.Carrier)
    (hf : ∀ i, f i = k.zero) : fieldFinSum k f = k.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change k.add (fieldFinSum k (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨m, Nat.lt_succ_self m⟩) = k.zero
    rw [ih _ (fun i => hf _), hf, k.zero_add]

private theorem fieldFinSum_add (k : FieldCharNe3) {n : Nat} (f g : Fin n → k.Carrier) :
    fieldFinSum k (fun i => k.add (f i) (g i)) = k.add (fieldFinSum k f) (fieldFinSum k g) := by
  induction n with
  | zero => exact (k.zero_add k.zero).symm
  | succ m ih =>
    change k.add (fieldFinSum k (fun i : Fin m => k.add (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                                        (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (k.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩)) =
           k.add (k.add (fieldFinSum k (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (f ⟨m, Nat.lt_succ_self m⟩))
                 (k.add (fieldFinSum k (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (g ⟨m, Nat.lt_succ_self m⟩))
    rw [ih]
    let A := fieldFinSum k (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let B := fieldFinSum k (fun i : Fin m => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let C := f ⟨m, Nat.lt_succ_self m⟩
    let D := g ⟨m, Nat.lt_succ_self m⟩
    calc k.add (k.add A B) (k.add C D)
        = k.add A (k.add B (k.add C D)) := k.add_assoc _ _ _
      _ = k.add A (k.add (k.add B C) D) := by rw [k.add_assoc]
      _ = k.add A (k.add (k.add C B) D) := by rw [k.add_comm B C]
      _ = k.add A (k.add C (k.add B D)) := by rw [k.add_assoc]
      _ = k.add (k.add A C) (k.add B D) := (k.add_assoc _ _ _).symm

private theorem fieldFinSum_mul_left (k : FieldCharNe3) {n : Nat} (c : k.Carrier)
    (f : Fin n → k.Carrier) :
    fieldFinSum k (fun i => k.mul c (f i)) = k.mul c (fieldFinSum k f) := by
  induction n with
  | zero => exact (mul_zero k c).symm
  | succ m ih =>
    change k.add (fieldFinSum k (fun i : Fin m => k.mul c (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (k.mul c (f ⟨m, Nat.lt_succ_self m⟩)) =
           k.mul c (k.add (fieldFinSum k (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                          (f ⟨m, Nat.lt_succ_self m⟩))
    rw [ih, k.left_distrib]

private theorem fieldFinSum_mul_right (k : FieldCharNe3) {n : Nat} (f : Fin n → k.Carrier)
    (c : k.Carrier) :
    fieldFinSum k (fun i => k.mul (f i) c) = k.mul (fieldFinSum k f) c := by
  have h1 : (fun i => k.mul (f i) c) = (fun i => k.mul c (f i)) := by
    funext i; exact k.mul_comm _ _
  rw [h1, fieldFinSum_mul_left, k.mul_comm]

private theorem fieldFinSum_swap2 (k : FieldCharNe3) (f : Fin 2 → Fin 2 → k.Carrier) :
    fieldFinSum k (fun a : Fin 2 => fieldFinSum k (fun b : Fin 2 => f a b)) =
    fieldFinSum k (fun b : Fin 2 => fieldFinSum k (fun a : Fin 2 => f a b)) := by
  rw [fieldFinSum_two, fieldFinSum_two, fieldFinSum_two, fieldFinSum_two,
      fieldFinSum_two, fieldFinSum_two]
  calc k.add (k.add (f 0 0) (f 0 1)) (k.add (f 1 0) (f 1 1))
      = k.add (f 0 0) (k.add (f 0 1) (k.add (f 1 0) (f 1 1))) := k.add_assoc _ _ _
    _ = k.add (f 0 0) (k.add (k.add (f 0 1) (f 1 0)) (f 1 1)) := by rw [k.add_assoc]
    _ = k.add (f 0 0) (k.add (k.add (f 1 0) (f 0 1)) (f 1 1)) := by rw [k.add_comm (f 0 1)]
    _ = k.add (f 0 0) (k.add (f 1 0) (k.add (f 0 1) (f 1 1))) := by rw [k.add_assoc]
    _ = k.add (k.add (f 0 0) (f 1 0)) (k.add (f 0 1) (f 1 1)) := (k.add_assoc _ _ _).symm

private theorem fieldFinSum_congr (k : FieldCharNe3) {n : Nat} (f g : Fin n → k.Carrier)
    (h : ∀ i, f i = g i) : fieldFinSum k f = fieldFinSum k g := by
  have hfg : f = g := funext h
  rw [hfg]

/-! ## Section 2: Part 1 — Matrix Factorization Homology of `krUnknotMF` and `krTwoCircleMF` -/

private def krUnknotVecToPoly (k : FieldCharNe3) (v : Fin 2 → k.Carrier) : Poly1 k :=
  ⟨fun n => match n with
    | 0 => v 0
    | 1 => v 1
    | _ + 2 => k.zero,
   ⟨1, fun n hn => by
     cases n with
     | zero => omega
     | succ n' =>
       cases n' with
       | zero => omega
       | succ _ => rfl⟩⟩

private def krUnknotH0FromVec (k : FieldCharNe3) (v : Fin 2 → k.Carrier) :
    MFH0 (krUnknotMF k) :=
  Quot.mk (mfH0Rel (krUnknotMF k)) ⟨krUnknotVecToPoly k v, rfl⟩

private theorem krUnknotH0_right_inv (k : FieldCharNe3) (v : Fin 2 → k.Carrier) :
    krUnknotH0ToVec k (krUnknotH0FromVec k v) = v := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private theorem krUnknotH0_left_inv (k : FieldCharNe3) (x : MFH0 (krUnknotMF k)) :
    krUnknotH0FromVec k (krUnknotH0ToVec k x) = x := by
  induction x using Quot.ind with
  | _ p =>
  apply Quot.sound
  let r : Poly1 k :=
    ⟨fun m => k.neg (k.mul (k.inv (fieldThree k)) (p.val.val (m + 2))), by
      rcases p.val.property with ⟨N, hN⟩
      refine ⟨N, fun m hm => ?_⟩
      dsimp only
      rw [hN (m + 2) (by omega), mul_zero, neg_zero]⟩
  refine ⟨r, ?_⟩
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    change k.add (p.val.val 0) (k.neg (p.val.val 0)) = k.zero
    exact add_right_neg k _
  | succ n' =>
    cases n' with
    | zero =>
      change k.add (p.val.val 1) (k.neg (p.val.val 1)) = k.zero
      exact add_right_neg k _
    | succ m =>
      change k.add k.zero (k.neg (p.val.val (m + 2))) =
             k.mul (fieldThree k) (k.neg (k.mul (k.inv (fieldThree k)) (p.val.val (m + 2))))
      rw [k.zero_add, mul_neg, ← k.mul_assoc, three_mul_inv, k.one_mul]

private theorem krUnknotH1_subsingleton (k : FieldCharNe3) (x y : MFH1 (krUnknotMF k)) :
    x = y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  have ha : a.val = poly1Zero k := by
    apply Subtype.ext
    funext m
    have hm := congrArg (fun p : Poly1 k => p.val (m + 2)) a.property
    change k.mul (fieldThree k) (a.val.val m) = k.zero at hm
    exact mul_three_eq_zero k _ hm
  have hb : b.val = poly1Zero k := by
    apply Subtype.ext
    funext m
    have hm := congrArg (fun p : Poly1 k => p.val (m + 2)) b.property
    change k.mul (fieldThree k) (b.val.val m) = k.zero at hm
    exact mul_three_eq_zero k _ hm
  have hab : a = b := Subtype.ext (ha.trans hb.symm)
  rw [hab]

private def krTwoCircleVecToPoly (k : FieldCharNe3) (v : Fin 2 × Fin 2 → k.Carrier) : Poly2 k :=
  ⟨fun i j =>
    match i, j with
    | 0, 0 => v (0, 0)
    | 0, 1 => v (0, 1)
    | 1, 0 => v (1, 0)
    | 1, 1 => v (1, 1)
    | _, _ => k.zero,
   ⟨1, 1, fun i j h => by
     cases i with
     | zero =>
       cases j with
       | zero => omega
       | succ j' =>
         cases j' with
         | zero => omega
         | succ _ => rfl
     | succ i' =>
       cases i' with
       | zero =>
         cases j with
         | zero => omega
         | succ j' =>
           cases j' with
           | zero => omega
           | succ _ => rfl
       | succ _ => rfl⟩⟩

private def krTwoCircleH0FromVec (k : FieldCharNe3) (v : Fin 2 × Fin 2 → k.Carrier) :
    MFH0 (krTwoCircleMF k) :=
  Quot.mk (mfH0Rel (krTwoCircleMF k))
    ⟨(krTwoCircleVecToPoly k v, poly2Zero k), by
      apply Prod.ext
      · apply Subtype.ext; funext i j
        cases j with
        | zero => rfl
        | succ j' =>
          cases j' with
          | zero => rfl
          | succ _ => exact mul_zero k (fieldThree k)
      · apply Subtype.ext; funext i j
        cases i with
        | zero => exact neg_zero k
        | succ i' =>
          cases i' with
          | zero => exact neg_zero k
          | succ _ =>
            change k.neg (k.mul (fieldThree k) k.zero) = k.zero
            rw [mul_zero, neg_zero]⟩

private theorem krTwoCircleH0_right_inv (k : FieldCharNe3) (v : Fin 2 × Fin 2 → k.Carrier) :
    krTwoCircleH0ToVec k (krTwoCircleH0FromVec k v) = v := by
  funext idx
  rcases idx with ⟨i, j⟩
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

private theorem krTwoCircleH0_left_inv (k : FieldCharNe3) (x : MFH0 (krTwoCircleMF k)) :
    krTwoCircleH0FromVec k (krTwoCircleH0ToVec k x) = x := by
  induction x using Quot.ind with
  | _ pq =>
  have hq : pq.val.2 = poly2Zero k := by
    apply Subtype.ext
    funext i j
    have h1 := congrArg (fun z : Poly2 k × Poly2 k => z.1.val i (j + 2)) pq.property
    change k.mul (fieldThree k) (pq.val.2.val i j) = k.zero at h1
    exact mul_three_eq_zero k _ h1
  apply Quot.sound
  let p := pq.val.1
  let u : Poly2 k :=
    ⟨fun m j => k.neg (k.mul (k.inv (fieldThree k)) (p.val (m + 2) j)), by
      rcases p.property with ⟨Nx, Ny, hp⟩
      refine ⟨Nx, Ny, fun m j h => ?_⟩
      dsimp only
      cases h with
      | inl hm => rw [hp (m + 2) j (Or.inl (by omega)), mul_zero, neg_zero]
      | inr hj => rw [hp (m + 2) j (Or.inr hj), mul_zero, neg_zero]⟩
  let v : Poly2 k :=
    ⟨fun i n => if i < 2 then k.neg (k.mul (k.inv (fieldThree k)) (p.val i (n + 2))) else k.zero, by
      rcases p.property with ⟨Nx, Ny, hp⟩
      refine ⟨1, Ny, fun i n h => ?_⟩
      dsimp only
      cases h with
      | inl hi =>
        have hnot : ¬(i < 2) := by omega
        simp [hnot]
      | inr hn =>
        by_cases hi : i < 2
        · simp [hi, hp i (n + 2) (Or.inr (by omega)), mul_zero, neg_zero]
        · simp [hi]⟩
  refine ⟨(u, v), ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    cases i with
    | zero =>
      cases j with
      | zero =>
        change k.add (p.val 0 0) (k.neg (p.val 0 0)) = k.add k.zero k.zero
        rw [add_right_neg, k.zero_add]
      | succ j' =>
        cases j' with
        | zero =>
          change k.add (p.val 0 1) (k.neg (p.val 0 1)) = k.add k.zero k.zero
          rw [add_right_neg, k.zero_add]
        | succ n =>
          change k.add k.zero (k.neg (p.val 0 (n + 2))) =
                 k.add k.zero (k.mul (fieldThree k)
                   (if 0 < 2 then k.neg (k.mul (k.inv (fieldThree k)) (p.val 0 (n + 2))) else k.zero))
          simp only [Nat.zero_lt_succ, ↓reduceIte]
          rw [k.zero_add, k.zero_add, mul_neg, ← k.mul_assoc, three_mul_inv, k.one_mul]
    | succ i' =>
      cases i' with
      | zero =>
        cases j with
        | zero =>
          change k.add (p.val 1 0) (k.neg (p.val 1 0)) = k.add k.zero k.zero
          rw [add_right_neg, k.zero_add]
        | succ j' =>
          cases j' with
          | zero =>
            change k.add (p.val 1 1) (k.neg (p.val 1 1)) = k.add k.zero k.zero
            rw [add_right_neg, k.zero_add]
          | succ n =>
            change k.add k.zero (k.neg (p.val 1 (n + 2))) =
                   k.add k.zero (k.mul (fieldThree k)
                     (if 1 < 2 then k.neg (k.mul (k.inv (fieldThree k)) (p.val 1 (n + 2))) else k.zero))
            simp only [Nat.one_lt_two, ↓reduceIte]
            rw [k.zero_add, k.zero_add, mul_neg, ← k.mul_assoc, three_mul_inv, k.one_mul]
      | succ m =>
        cases j with
        | zero =>
          change k.add k.zero (k.neg (p.val (m + 2) 0)) =
                 k.add (k.mul (fieldThree k) (k.neg (k.mul (k.inv (fieldThree k)) (p.val (m + 2) 0)))) k.zero
          rw [k.zero_add, add_zero, mul_neg, ← k.mul_assoc, three_mul_inv, k.one_mul]
        | succ j' =>
          cases j' with
          | zero =>
            change k.add k.zero (k.neg (p.val (m + 2) 1)) =
                   k.add (k.mul (fieldThree k) (k.neg (k.mul (k.inv (fieldThree k)) (p.val (m + 2) 1)))) k.zero
            rw [k.zero_add, add_zero, mul_neg, ← k.mul_assoc, three_mul_inv, k.one_mul]
          | succ n =>
            change k.add k.zero (k.neg (p.val (m + 2) (n + 2))) =
                   k.add (k.mul (fieldThree k) (k.neg (k.mul (k.inv (fieldThree k)) (p.val (m + 2) (n + 2)))))
                         (k.mul (fieldThree k)
                           (if m + 2 < 2 then k.neg (k.mul (k.inv (fieldThree k)) (p.val (m + 2) (n + 2))) else k.zero))
            have hnot : ¬(m + 2 < 2) := by omega
            simp only [hnot, ↓reduceIte]
            rw [k.zero_add, mul_zero, add_zero, mul_neg, ← k.mul_assoc, three_mul_inv, k.one_mul]
  · change poly2Add k (poly2Zero k) (poly2Neg k pq.val.2) = poly2Zero k
    rw [hq]
    apply Subtype.ext; funext i j
    change k.add k.zero (k.neg k.zero) = k.zero
    rw [neg_zero, k.zero_add]

private theorem krTwoCircleH1_eq_zero (k : FieldCharNe3)
    (a : { y : (krTwoCircleMF k).M1 // (krTwoCircleMF k).d1 y = (krTwoCircleMF k).zero0 }) :
    Quot.mk (mfH1Rel (krTwoCircleMF k)) a =
    Quot.mk (mfH1Rel (krTwoCircleMF k))
      ⟨(poly2Zero k, poly2Zero k), by
        apply Prod.ext
        · apply Subtype.ext; funext i j
          have h1 : (poly2MulThreeXSq k (poly2Zero k)).val i j = k.zero := by
            cases i with
            | zero => rfl
            | succ i' =>
              cases i' with
              | zero => rfl
              | succ _ => exact mul_zero k (fieldThree k)
          have h2 : (poly2MulThreeYSq k (poly2Zero k)).val i j = k.zero := by
            cases j with
            | zero => rfl
            | succ j' =>
              cases j' with
              | zero => rfl
              | succ _ => exact mul_zero k (fieldThree k)
          change k.add ((poly2MulThreeXSq k (poly2Zero k)).val i j)
                       ((poly2MulThreeYSq k (poly2Zero k)).val i j) = k.zero
          rw [h1, h2, k.zero_add]
        · rfl⟩ := by
  apply Quot.sound
  let u := a.val.1
  let v := a.val.2
  have huv : ∀ i j, k.add ((poly2MulThreeXSq k u).val i j) ((poly2MulThreeYSq k v).val i j) = k.zero := by
    intro i j
    exact congrArg (fun z : Poly2 k × Poly2 k => z.1.val i j) a.property
  let q : Poly2 k :=
    ⟨fun m n => k.mul (k.inv (fieldThree k)) (u.val m (n + 2)), by
      rcases u.property with ⟨Nx, Ny, hu⟩
      refine ⟨Nx, Ny, fun m n h => ?_⟩
      dsimp only
      cases h with
      | inl hm => rw [hu m (n + 2) (Or.inl hm), mul_zero]
      | inr hn => rw [hu m (n + 2) (Or.inr (by omega)), mul_zero]⟩
  refine ⟨(poly2Zero k, q), ?_⟩
  apply Prod.ext
  · apply Subtype.ext; funext i j
    change k.add (u.val i j) (k.neg k.zero) = (poly2MulThreeYSq k q).val i j
    rw [neg_zero, add_zero]
    cases j with
    | zero =>
      have h := huv (i + 2) 0
      change k.add (k.mul (fieldThree k) (u.val i 0)) k.zero = k.zero at h
      rw [add_zero] at h
      exact mul_three_eq_zero k _ h
    | succ j' =>
      cases j' with
      | zero =>
        have h := huv (i + 2) 1
        change k.add (k.mul (fieldThree k) (u.val i 1)) k.zero = k.zero at h
        rw [add_zero] at h
        exact mul_three_eq_zero k _ h
      | succ n =>
        change u.val i (n + 2) = k.mul (fieldThree k) (k.mul (k.inv (fieldThree k)) (u.val i (n + 2)))
        rw [← k.mul_assoc, three_mul_inv, k.one_mul]
  · apply Subtype.ext; funext i j
    change k.add (v.val i j) (k.neg k.zero) = k.neg ((poly2MulThreeXSq k q).val i j)
    rw [neg_zero, add_zero]
    cases i with
    | zero =>
      rw [show (poly2MulThreeXSq k q).val 0 j = k.zero from rfl, neg_zero]
      have h := huv 0 (j + 2)
      change k.add k.zero (k.mul (fieldThree k) (v.val 0 j)) = k.zero at h
      rw [k.zero_add] at h
      exact mul_three_eq_zero k _ h
    | succ i' =>
      cases i' with
      | zero =>
        rw [show (poly2MulThreeXSq k q).val 1 j = k.zero from rfl, neg_zero]
        have h := huv 1 (j + 2)
        change k.add k.zero (k.mul (fieldThree k) (v.val 1 j)) = k.zero at h
        rw [k.zero_add] at h
        exact mul_three_eq_zero k _ h
      | succ m =>
        change v.val (m + 2) j =
               k.neg (k.mul (fieldThree k) (k.mul (k.inv (fieldThree k)) (u.val m (j + 2))))
        rw [← k.mul_assoc, three_mul_inv, k.one_mul]
        have h := huv (m + 2) (j + 2)
        change k.add (k.mul (fieldThree k) (u.val m (j + 2)))
                     (k.mul (fieldThree k) (v.val (m + 2) j)) = k.zero at h
        rw [← k.left_distrib] at h
        have hsum := mul_three_eq_zero k _ h
        have h2 := congrArg (fun z => k.add (k.neg (u.val m (j + 2))) z) hsum
        rw [← k.add_assoc, k.add_left_neg, k.zero_add, add_zero] at h2
        exact h2

private theorem krTwoCircleH1_subsingleton (k : FieldCharNe3) (x y : MFH1 (krTwoCircleMF k)) :
    x = y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  exact (krTwoCircleH1_eq_zero k a).trans (krTwoCircleH1_eq_zero k b).symm

/-! ## Section 3: Part 2 — KR Saddle Cobordisms & Frobenius Algebra Isomorphism `A_KR ≃ A_Kh` -/

private theorem krMerge_matches_frobMul (k : FieldCharNe3) (p : Poly2 k) :
    (fun idx : Fin 2 => (poly2Diag k p).val idx.val) =
    frobMulVec k (krFrobAlg k) (fun idx : Fin 2 × Fin 2 => p.val idx.1.val idx.2.val) := by
  funext idx
  unfold frobMulVec krFrobAlg
  rw [fieldFinSum_two]
  simp only [fieldFinSum_two]
  match idx with
  | ⟨0, _⟩ =>
    change k.add k.zero (p.val 0 0) =
           k.add (k.add (k.mul k.one (p.val 0 0)) (k.mul k.zero (p.val 0 1)))
                 (k.add (k.mul k.zero (p.val 1 0)) (k.mul k.zero (p.val 1 1)))
    rw [k.zero_add, k.one_mul, zero_mul, zero_mul, zero_mul, add_zero, k.zero_add, add_zero]
  | ⟨1, _⟩ =>
    change k.add (k.add k.zero (p.val 0 1)) (p.val 1 0) =
           k.add (k.add (k.mul k.zero (p.val 0 0)) (k.mul k.one (p.val 0 1)))
                 (k.add (k.mul k.one (p.val 1 0)) (k.mul k.zero (p.val 1 1)))
    rw [k.zero_add, zero_mul, k.one_mul, k.one_mul, zero_mul, k.zero_add, add_zero]

private theorem krSplit_matches_frobComul (k : FieldCharNe3) (p : Poly1 k) :
    (fun idx : Fin 2 × Fin 2 => (poly1KRSplit k p).val idx.1.val idx.2.val) =
    frobComulVec k (krFrobAlg k) (fun idx : Fin 2 => p.val idx.val) := by
  funext idx
  rcases idx with ⟨i, j⟩
  unfold frobComulVec krFrobAlg
  rw [fieldFinSum_two]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    change k.zero = k.add (k.mul k.zero (p.val 0)) (k.mul k.zero (p.val 1))
    rw [zero_mul, zero_mul, k.zero_add]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change k.mul (fieldThree k) (p.val 0) =
           k.add (k.mul (fieldThree k) (p.val 0)) (k.mul k.zero (p.val 1))
    rw [zero_mul, add_zero]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change k.mul (fieldThree k) (p.val 0) =
           k.add (k.mul (fieldThree k) (p.val 0)) (k.mul k.zero (p.val 1))
    rw [zero_mul, add_zero]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    change k.mul (fieldThree k) (p.val 1) =
           k.add (k.mul k.zero (p.val 0)) (k.mul (fieldThree k) (p.val 1))
    rw [zero_mul, k.zero_add]

private theorem isCommFrob_kr (k : FieldCharNe3) : IsCommFrobAlg2 k (krFrobAlg k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c r
    simp only [fieldFinSum_two, krFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      rcases c with ⟨_ | _ | _, _⟩ <;> rcases r with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, mul_zero, add_zero, k.zero_add]
  · intro a b r
    simp only [krFrobAlg, Nat.add_comm]
  · intro a r
    simp only [fieldFinSum_two, krFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases r with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, add_zero]
  · intro r a b c
    simp only [fieldFinSum_two, krFrobAlg]
    rcases r with ⟨_ | _ | _, _⟩ <;> rcases a with ⟨_ | _ | _, _⟩ <;>
      rcases b with ⟨_ | _ | _, _⟩ <;> rcases c with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [zero_mul, mul_zero, add_zero, k.zero_add]
  · intro r a b
    simp only [krFrobAlg, Nat.add_comm]
  · intro r b
    simp only [fieldFinSum_two, krFrobAlg]
    rcases r with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [mul_zero, zero_mul, k.zero_add, inv_three_mul]
  · intro a b c d
    simp only [fieldFinSum_two, krFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      rcases c with ⟨_ | _ | _, _⟩ <;> rcases d with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [mul_zero, zero_mul, k.one_mul, mul_one, add_zero, k.zero_add]

private theorem isCommFrob_kh (k : FieldCharNe3) : IsCommFrobAlg2 k (khFrobAlg k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c r
    simp only [fieldFinSum_two, khFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      rcases c with ⟨_ | _ | _, _⟩ <;> rcases r with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, mul_zero, add_zero, k.zero_add]
  · intro a b r
    simp only [khFrobAlg, Nat.add_comm]
  · intro a r
    simp only [fieldFinSum_two, khFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases r with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, add_zero]
  · intro r a b c
    simp only [fieldFinSum_two, khFrobAlg]
    rcases r with ⟨_ | _ | _, _⟩ <;> rcases a with ⟨_ | _ | _, _⟩ <;>
      rcases b with ⟨_ | _ | _, _⟩ <;> rcases c with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [zero_mul, mul_zero, add_zero, k.zero_add]
  · intro r a b
    simp only [khFrobAlg, Nat.add_comm]
  · intro r b
    simp only [fieldFinSum_two, khFrobAlg]
    rcases r with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [mul_zero, zero_mul, k.one_mul, k.zero_add]
  · intro a b c d
    simp only [fieldFinSum_two, khFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      rcases c with ⟨_ | _ | _, _⟩ <;> rcases d with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [mul_zero, k.one_mul, mul_one, add_zero, k.zero_add]

private def krToKhFrobIso (k : FieldCharNe3) : FrobIso k (krFrobAlg k) (khFrobAlg k) where
  mat r a := if r = a then (if r.val = 0 then k.one else k.inv (fieldThree k)) else k.zero
  invMat r a := if r = a then (if r.val = 0 then k.one else fieldThree k) else k.zero
  left_inv a c := by
    simp only [fieldFinSum_two]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases c with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, mul_zero, add_zero, k.zero_add, three_mul_inv]
  right_inv a c := by
    simp only [fieldFinSum_two]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases c with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, mul_zero, add_zero, k.zero_add, inv_three_mul]
  map_mul a b s := by
    simp only [fieldFinSum_two, krFrobAlg, khFrobAlg]
    rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;> rcases s with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, mul_one, zero_mul, mul_zero, add_zero, k.zero_add]
  map_comul r a b := by
    simp only [fieldFinSum_two, krFrobAlg, khFrobAlg]
    rcases r with ⟨_ | _ | _, _⟩ <;> rcases a with ⟨_ | _ | _, _⟩ <;> rcases b with ⟨_ | _ | _, _⟩ <;>
      first
      | omega
      | simp [k.one_mul, mul_one, zero_mul, mul_zero, add_zero, k.zero_add, inv_three_mul, k.mul_assoc]
  map_unit s := by
    simp only [fieldFinSum_two, krFrobAlg, khFrobAlg]
    rcases s with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, mul_zero, add_zero]
  map_counit r := by
    simp only [fieldFinSum_two, krFrobAlg, khFrobAlg]
    rcases r with ⟨_ | _ | _, _⟩ <;>
      first | omega | simp [k.one_mul, zero_mul, mul_zero, k.zero_add]

/-! ## Section 4: Part 3 — Chain-Level Cube Isomorphism for Arbitrary Link Resolution Cubes -/

private def matMul2 (k : FieldCharNe3) (M1 M2 : Fin 2 → Fin 2 → k.Carrier) :
    Fin 2 → Fin 2 → k.Carrier :=
  fun a c => fieldFinSum k (fun b : Fin 2 => k.mul (M1 a b) (M2 b c))

private def matId2 (k : FieldCharNe3) : Fin 2 → Fin 2 → k.Carrier :=
  fun a c => if a = c then k.one else k.zero

private theorem applyFactor_id (k : FieldCharNe3) {c : Nat} (idx : Fin c)
    (α : StateSpace k c) :
    applyFactor k (matId2 k) idx α = α := by
  funext t
  unfold applyFactor matId2
  rw [fieldFinSum_two]
  match ht : t idx with
  | ⟨0, _⟩ =>
    have hupd : (fun x => if x = idx then (0 : Fin 2) else t x) = t := by
      funext x
      by_cases hx : x = idx
      · subst hx; simp [ht]
      · simp [hx]
    simp [k.one_mul, zero_mul, add_zero, hupd]
  | ⟨1, _⟩ =>
    have hupd : (fun x => if x = idx then (1 : Fin 2) else t x) = t := by
      funext x
      by_cases hx : x = idx
      · subst hx; simp [ht]
      · simp [hx]
    simp [k.one_mul, zero_mul, k.zero_add, hupd]

private theorem applyFactor_comp_same (k : FieldCharNe3) {c : Nat}
    (M1 M2 : Fin 2 → Fin 2 → k.Carrier) (idx : Fin c) (α : StateSpace k c) :
    applyFactor k M1 idx (applyFactor k M2 idx α) =
    applyFactor k (matMul2 k M1 M2) idx α := by
  funext t
  unfold applyFactor matMul2
  have hinner : ∀ a : Fin 2,
      k.mul (M1 (t idx) a)
        (fieldFinSum k (fun b : Fin 2 =>
          k.mul (M2 ((fun x => if x = idx then a else t x) idx) b)
                (α (fun x => if x = idx then b else if x = idx then a else t x)))) =
      fieldFinSum k (fun b : Fin 2 =>
        k.mul (k.mul (M1 (t idx) a) (M2 a b))
              (α (fun x => if x = idx then b else t x))) := by
    intro a
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr
    intro b
    have hidx : (fun x => if x = idx then a else t x) idx = a := by simp
    have hfun : (fun x => if x = idx then b else if x = idx then a else t x) =
                (fun x => if x = idx then b else t x) := by
      funext x; by_cases hx : x = idx <;> simp [hx]
    rw [hidx, hfun, k.mul_assoc]
  rw [fieldFinSum_congr k _ _ hinner, fieldFinSum_swap2]
  apply fieldFinSum_congr
  intro b
  rw [fieldFinSum_mul_right]

private theorem applyFactor_comm (k : FieldCharNe3) {c : Nat}
    (M1 M2 : Fin 2 → Fin 2 → k.Carrier) (idx1 idx2 : Fin c) (hne : idx1 ≠ idx2)
    (α : StateSpace k c) :
    applyFactor k M1 idx1 (applyFactor k M2 idx2 α) =
    applyFactor k M2 idx2 (applyFactor k M1 idx1 α) := by
  funext t
  unfold applyFactor
  have hl : ∀ a : Fin 2,
      k.mul (M1 (t idx1) a)
        (fieldFinSum k (fun b : Fin 2 =>
          k.mul (M2 ((fun x => if x = idx1 then a else t x) idx2) b)
                (α (fun x => if x = idx2 then b else if x = idx1 then a else t x)))) =
      fieldFinSum k (fun b : Fin 2 =>
        k.mul (k.mul (M1 (t idx1) a) (M2 (t idx2) b))
              (α (fun x => if x = idx2 then b else if x = idx1 then a else t x))) := by
    intro a
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr
    intro b
    have h2 : (fun x => if x = idx1 then a else t x) idx2 = t idx2 := by
      simp [hne.symm]
    rw [h2, k.mul_assoc]
  have hr : ∀ b : Fin 2,
      k.mul (M2 (t idx2) b)
        (fieldFinSum k (fun a : Fin 2 =>
          k.mul (M1 ((fun x => if x = idx2 then b else t x) idx1) a)
                (α (fun x => if x = idx1 then a else if x = idx2 then b else t x)))) =
      fieldFinSum k (fun a : Fin 2 =>
        k.mul (k.mul (M1 (t idx1) a) (M2 (t idx2) b))
              (α (fun x => if x = idx2 then b else if x = idx1 then a else t x))) := by
    intro b
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr
    intro a
    have h1 : (fun x => if x = idx2 then b else t x) idx1 = t idx1 := by
      simp [hne]
    have hfun : (fun x => if x = idx1 then a else if x = idx2 then b else t x) =
                (fun x => if x = idx2 then b else if x = idx1 then a else t x) := by
      funext x
      by_cases h1x : x = idx1
      · subst h1x; simp [hne]
      · by_cases h2x : x = idx2
        · subst h2x; simp [h1x]
        · simp [h1x, h2x]
    rw [h1, hfun, ← k.mul_assoc, k.mul_comm (M2 (t idx2) b)]
  rw [fieldFinSum_congr k _ _ hl, fieldFinSum_congr k _ _ hr, fieldFinSum_swap2]

private theorem applyFactor_zero (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (idx : Fin c) :
    applyFactor k M idx (fun _ => k.zero) = (fun _ => k.zero) := by
  funext t
  unfold applyFactor
  apply fieldFinSum_zero
  intro a
  exact mul_zero k _

private theorem applyFactor_add (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (idx : Fin c) (α β : StateSpace k c) :
    applyFactor k M idx (fun s => k.add (α s) (β s)) =
    fun s => k.add (applyFactor k M idx α s) (applyFactor k M idx β s) := by
  funext t
  unfold applyFactor
  rw [← fieldFinSum_add]
  apply fieldFinSum_congr
  intro a
  exact k.left_distrib _ _ _

private theorem applyFactor_mul_left (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (idx : Fin c) (s0 : k.Carrier) (α : StateSpace k c) :
    applyFactor k M idx (fun s => k.mul s0 (α s)) =
    fun s => k.mul s0 (applyFactor k M idx α s) := by
  funext t
  unfold applyFactor
  rw [← fieldFinSum_mul_left]
  apply fieldFinSum_congr
  intro a
  rw [← k.mul_assoc, k.mul_comm (M (t idx) a) s0, k.mul_assoc]

private theorem tensorPowerPrefix_comm_above (k : FieldCharNe3) {c : Nat}
    (M1 M2 : Fin 2 → Fin 2 → k.Carrier) (m : Nat) (hm : m ≤ c)
    (idx : Fin c) (hidx : m ≤ idx.val) (α : StateSpace k c) :
    tensorPowerPrefix k M1 m hm (applyFactor k M2 idx α) =
    applyFactor k M2 idx (tensorPowerPrefix k M1 m hm α) := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    change applyFactor k M1 ⟨m', hm⟩ (tensorPowerPrefix k M1 m' (Nat.le_of_lt hm) (applyFactor k M2 idx α)) =
           applyFactor k M2 idx (applyFactor k M1 ⟨m', hm⟩ (tensorPowerPrefix k M1 m' (Nat.le_of_lt hm) α))
    rw [ih (Nat.le_of_lt hm) (Nat.le_of_lt hidx)]
    have hne : (⟨m', hm⟩ : Fin c) ≠ idx := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    exact applyFactor_comm k M1 M2 ⟨m', hm⟩ idx hne _

private theorem tensorPowerPrefix_comp (k : FieldCharNe3) {c : Nat}
    (M1 M2 : Fin 2 → Fin 2 → k.Carrier) (m : Nat) (hm : m ≤ c) (α : StateSpace k c) :
    tensorPowerPrefix k M1 m hm (tensorPowerPrefix k M2 m hm α) =
    tensorPowerPrefix k (matMul2 k M1 M2) m hm α := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    change applyFactor k M1 ⟨m', hm⟩
             (tensorPowerPrefix k M1 m' (Nat.le_of_lt hm)
               (applyFactor k M2 ⟨m', hm⟩ (tensorPowerPrefix k M2 m' (Nat.le_of_lt hm) α))) =
           applyFactor k (matMul2 k M1 M2) ⟨m', hm⟩
             (tensorPowerPrefix k (matMul2 k M1 M2) m' (Nat.le_of_lt hm) α)
    rw [tensorPowerPrefix_comm_above k M1 M2 m' (Nat.le_of_lt hm) ⟨m', hm⟩ (Nat.le_refl m'),
        applyFactor_comp_same, ih (Nat.le_of_lt hm)]

private theorem tensorPowerPrefix_id (k : FieldCharNe3) {c : Nat}
    (m : Nat) (hm : m ≤ c) (α : StateSpace k c) :
    tensorPowerPrefix k (matId2 k) m hm α = α := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    change applyFactor k (matId2 k) ⟨m', hm⟩ (tensorPowerPrefix k (matId2 k) m' (Nat.le_of_lt hm) α) = α
    rw [ih (Nat.le_of_lt hm), applyFactor_id]

private theorem tensorPower_left_inv (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) (c : Nat) (α : StateSpace k c) :
    tensorPower k c φ.invMat (tensorPower k c φ.mat α) = α := by
  unfold tensorPower
  rw [tensorPowerPrefix_comp]
  have hid : matMul2 k φ.invMat φ.mat = matId2 k := by
    funext a b
    exact φ.left_inv a b
  rw [hid, tensorPowerPrefix_id]

private theorem tensorPower_right_inv (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) (c : Nat) (β : StateSpace k c) :
    tensorPower k c φ.mat (tensorPower k c φ.invMat β) = β := by
  unfold tensorPower
  rw [tensorPowerPrefix_comp]
  have hid : matMul2 k φ.mat φ.invMat = matId2 k := by
    funext a b
    exact φ.right_inv a b
  rw [hid, tensorPowerPrefix_id]

private theorem tensorPower_zero (k : FieldCharNe3) (c : Nat)
    (M : Fin 2 → Fin 2 → k.Carrier) :
    tensorPower k c M (fun _ => k.zero) = (fun _ => k.zero) := by
  unfold tensorPower
  suffices ∀ (m : Nat) (hm : m ≤ c), tensorPowerPrefix k M m hm (fun _ => k.zero) = (fun _ => k.zero) from
    this c (Nat.le_refl c)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m' ih =>
    intro hm
    change applyFactor k M ⟨m', hm⟩ (tensorPowerPrefix k M m' (Nat.le_of_lt hm) (fun _ => k.zero)) = _
    rw [ih (Nat.le_of_lt hm), applyFactor_zero]

private theorem tensorPower_add (k : FieldCharNe3) (c : Nat)
    (M : Fin 2 → Fin 2 → k.Carrier) (α β : StateSpace k c) :
    tensorPower k c M (fun s => k.add (α s) (β s)) =
    fun s => k.add (tensorPower k c M α s) (tensorPower k c M β s) := by
  unfold tensorPower
  suffices ∀ (m : Nat) (hm : m ≤ c),
      tensorPowerPrefix k M m hm (fun s => k.add (α s) (β s)) =
      fun s => k.add (tensorPowerPrefix k M m hm α s) (tensorPowerPrefix k M m hm β s) from
    this c (Nat.le_refl c)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m' ih =>
    intro hm
    change applyFactor k M ⟨m', hm⟩ (tensorPowerPrefix k M m' (Nat.le_of_lt hm) (fun s => k.add (α s) (β s))) = _
    rw [ih (Nat.le_of_lt hm), applyFactor_add]
    rfl

private theorem tensorPower_mul_left (k : FieldCharNe3) (c : Nat)
    (M : Fin 2 → Fin 2 → k.Carrier) (s0 : k.Carrier) (α : StateSpace k c) :
    tensorPower k c M (fun s => k.mul s0 (α s)) =
    fun s => k.mul s0 (tensorPower k c M α s) := by
  unfold tensorPower
  suffices ∀ (m : Nat) (hm : m ≤ c),
      tensorPowerPrefix k M m hm (fun s => k.mul s0 (α s)) =
      fun s => k.mul s0 (tensorPowerPrefix k M m hm α s) from
    this c (Nat.le_refl c)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m' ih =>
    intro hm
    change applyFactor k M ⟨m', hm⟩ (tensorPowerPrefix k M m' (Nat.le_of_lt hm) (fun s => k.mul s0 (α s))) = _
    rw [ih (Nat.le_of_lt hm), applyFactor_mul_left]
    rfl

private theorem tensorPower_finSum (k : FieldCharNe3) (c : Nat)
    (M : Fin 2 → Fin 2 → k.Carrier) {n : Nat} (f : Fin n → StateSpace k c) :
    tensorPower k c M (fun s => fieldFinSum k (fun i => f i s)) =
    fun s => fieldFinSum k (fun i => tensorPower k c M (f i) s) := by
  induction n with
  | zero => exact tensorPower_zero k c M
  | succ m ih =>
    let g : StateSpace k c := fun s => fieldFinSum k (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s)
    let h : StateSpace k c := f ⟨m, Nat.lt_succ_self m⟩
    have hsplit : (fun s => fieldFinSum k (fun i : Fin (m + 1) => f i s)) =
        (fun s => k.add (g s) (h s)) := rfl
    rw [hsplit, tensorPower_add k c M g h]
    have hg : tensorPower k c M g = fun s => fieldFinSum k (fun i : Fin m => tensorPower k c M (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) s) :=
      ih (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [hg]
    rfl

/-- Masked prefix tensor power: applies `M` to all indices `< m` where `skip i = false`. -/
private def tensorPowerSkipPrefix (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (skip : Fin c → Bool) :
    (m : Nat) → m ≤ c → StateSpace k c → StateSpace k c
  | 0, _, α => α
  | m + 1, hm, α =>
    if skip ⟨m, hm⟩ then
      tensorPowerSkipPrefix k M skip m (Nat.le_of_lt hm) α
    else
      applyFactor k M ⟨m, hm⟩ (tensorPowerSkipPrefix k M skip m (Nat.le_of_lt hm) α)

private def tensorPowerSkip (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (skip : Fin c → Bool) (α : StateSpace k c) :
    StateSpace k c :=
  tensorPowerSkipPrefix k M skip c (Nat.le_refl c) α

private theorem tensorPowerSkip_false (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (α : StateSpace k c) :
    tensorPowerSkip k M (fun _ => false) α = tensorPower k c M α := by
  unfold tensorPowerSkip tensorPower
  suffices ∀ (m : Nat) (hm : m ≤ c),
      tensorPowerSkipPrefix k M (fun _ => false) m hm α = tensorPowerPrefix k M m hm α from
    this c (Nat.le_refl c)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m' ih =>
    intro hm
    change applyFactor k M ⟨m', hm⟩ (tensorPowerSkipPrefix k M (fun _ => false) m' (Nat.le_of_lt hm) α) =
           applyFactor k M ⟨m', hm⟩ (tensorPowerPrefix k M m' (Nat.le_of_lt hm) α)
    rw [ih (Nat.le_of_lt hm)]

private theorem tensorPowerSkip_true (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (skip : Fin c → Bool) (hskip : ∀ i, skip i = true)
    (α : StateSpace k c) :
    tensorPowerSkip k M skip α = α := by
  unfold tensorPowerSkip
  suffices ∀ (m : Nat) (hm : m ≤ c), tensorPowerSkipPrefix k M skip m hm α = α from
    this c (Nat.le_refl c)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m' ih =>
    intro hm
    change (if skip ⟨m', hm⟩ then tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α
            else applyFactor k M ⟨m', hm⟩ (tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α)) = α
    rw [hskip ⟨m', hm⟩]
    exact ih (Nat.le_of_lt hm)

private theorem tensorPowerSkipPrefix_extract (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (skip : Fin c → Bool) (idx : Fin c) (hidx : skip idx = false)
    (m : Nat) (hm : m ≤ c) (α : StateSpace k c) :
    tensorPowerSkipPrefix k M skip m hm α =
    if idx.val < m then
      applyFactor k M idx (tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m hm α)
    else
      tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m hm α := by
  induction m with
  | zero => simp [tensorPowerSkipPrefix]
  | succ m' ih =>
    by_cases hlt : idx.val < m'
    · have hne : (⟨m', hm⟩ : Fin c) ≠ idx := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
      have hlt' : idx.val < m' + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt', ↓reduceIte]
      change (if skip ⟨m', hm⟩ then tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α
              else applyFactor k M ⟨m', hm⟩ (tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α)) =
             applyFactor k M idx
               (if (skip ⟨m', hm⟩ || decide (⟨m', hm⟩ = idx)) then
                  tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) α
                else
                  applyFactor k M ⟨m', hm⟩
                    (tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) α))
      rw [ih (Nat.le_of_lt hm)]
      simp only [hlt, ↓reduceIte, hne, decide_false, Bool.or_false]
      cases skip ⟨m', hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact applyFactor_comm k M M ⟨m', hm⟩ idx hne _
      · simp only [↓reduceIte]
    · by_cases heq : idx.val = m'
      · have hid : (⟨m', hm⟩ : Fin c) = idx := Fin.ext heq.symm
        have hlt' : idx.val < m' + 1 := by omega
        simp only [hlt', ↓reduceIte]
        change (if skip ⟨m', hm⟩ then tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α
                else applyFactor k M ⟨m', hm⟩ (tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α)) =
               applyFactor k M idx
                 (if (skip ⟨m', hm⟩ || decide (⟨m', hm⟩ = idx)) then
                    tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) α
                  else
                    applyFactor k M ⟨m', hm⟩
                      (tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) α))
        rw [ih (Nat.le_of_lt hm)]
        simp only [hlt, ↓reduceIte, hid, hidx, decide_true, Bool.or_true, Bool.false_eq_true]
      · have hgt : ¬(idx.val < m' + 1) := by omega
        have hne : (⟨m', hm⟩ : Fin c) ≠ idx := by
          intro h; exact heq (congrArg Fin.val h).symm
        simp only [hgt, ↓reduceIte]
        change (if skip ⟨m', hm⟩ then tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α
                else applyFactor k M ⟨m', hm⟩ (tensorPowerSkipPrefix k M skip m' (Nat.le_of_lt hm) α)) =
               (if (skip ⟨m', hm⟩ || decide (⟨m', hm⟩ = idx)) then
                  tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) α
                else
                  applyFactor k M ⟨m', hm⟩
                    (tensorPowerSkipPrefix k M (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) α))
        rw [ih (Nat.le_of_lt hm)]
        simp only [hlt, ↓reduceIte, hne, decide_false, Bool.or_false]

private theorem tensorPowerSkip_extract (k : FieldCharNe3) {c : Nat}
    (M : Fin 2 → Fin 2 → k.Carrier) (skip : Fin c → Bool) (idx : Fin c) (hidx : skip idx = false)
    (α : StateSpace k c) :
    tensorPowerSkip k M skip α =
    applyFactor k M idx (tensorPowerSkip k M (fun x => skip x || decide (x = idx)) α) := by
  unfold tensorPowerSkip
  rw [tensorPowerSkipPrefix_extract k M skip idx hidx c (Nat.le_refl c) α]
  simp only [idx.isLt, ↓reduceIte]

/-- Number of `false` entries in `skip : Fin c → Bool` among indices `< m`. -/
private def countFalsePrefix {c : Nat} (skip : Fin c → Bool) : (m : Nat) → m ≤ c → Nat
  | 0, _ => 0
  | m + 1, hm =>
    countFalsePrefix skip m (Nat.le_of_lt hm) + (if skip ⟨m, hm⟩ then 0 else 1)

private def countFalse {c : Nat} (skip : Fin c → Bool) : Nat :=
  countFalsePrefix skip c (Nat.le_refl c)

private theorem countFalsePrefix_eq_zero {c : Nat} (skip : Fin c → Bool) (m : Nat) (hm : m ≤ c)
    (hz : countFalsePrefix skip m hm = 0) :
    ∀ i : Fin c, i.val < m → skip i = true := by
  induction m with
  | zero => intro _ hi; omega
  | succ m' ih =>
    intro i hi
    change countFalsePrefix skip m' (Nat.le_of_lt hm) + (if skip ⟨m', hm⟩ then 0 else 1) = 0 at hz
    have h1 : countFalsePrefix skip m' (Nat.le_of_lt hm) = 0 := by omega
    have h2 : (if skip ⟨m', hm⟩ then 0 else 1) = 0 := by omega
    by_cases hlt : i.val < m'
    · exact ih (Nat.le_of_lt hm) h1 i hlt
    · have heq : i = ⟨m', hm⟩ := Fin.ext (by dsimp only; omega)
      subst heq
      cases hval : skip ⟨m', hm⟩
      · rw [hval] at h2; simp at h2
      · rfl

private theorem exists_false_of_countFalsePrefix_pos {c : Nat} (skip : Fin c → Bool)
    (m : Nat) (hm : m ≤ c) (hpos : 0 < countFalsePrefix skip m hm) :
    ∃ i : Fin c, i.val < m ∧ skip i = false := by
  induction m with
  | zero => simp [countFalsePrefix] at hpos
  | succ m' ih =>
    change 0 < countFalsePrefix skip m' (Nat.le_of_lt hm) + (if skip ⟨m', hm⟩ then 0 else 1) at hpos
    cases hval : skip ⟨m', hm⟩
    · exact ⟨⟨m', hm⟩, Nat.lt_succ_self m', hval⟩
    · rw [hval] at hpos
      have hpos' : 0 < countFalsePrefix skip m' (Nat.le_of_lt hm) := by
        simp only [↓reduceIte, Nat.add_zero] at hpos; exact hpos
      rcases ih (Nat.le_of_lt hm) hpos' with ⟨i, hi, hsi⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, hsi⟩

private theorem countFalsePrefix_setTrue {c : Nat} (skip : Fin c → Bool)
    (idx : Fin c) (hidx : skip idx = false) (m : Nat) (hm : m ≤ c) :
    countFalsePrefix (fun x => skip x || decide (x = idx)) m hm + (if idx.val < m then 1 else 0) =
    countFalsePrefix skip m hm := by
  induction m with
  | zero => simp [countFalsePrefix]
  | succ m' ih =>
    have hih := ih (Nat.le_of_lt hm)
    change countFalsePrefix (fun x => skip x || decide (x = idx)) m' (Nat.le_of_lt hm) +
           (if (skip ⟨m', hm⟩ || decide (⟨m', hm⟩ = idx)) then 0 else 1) +
           (if idx.val < m' + 1 then 1 else 0) =
           countFalsePrefix skip m' (Nat.le_of_lt hm) + (if skip ⟨m', hm⟩ then 0 else 1)
    by_cases hlt : idx.val < m'
    · have hne : (⟨m', hm⟩ : Fin c) ≠ idx := by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hlt' : idx.val < m' + 1 := Nat.lt_succ_of_lt hlt
      simp only [hne, decide_false, Bool.or_false, hlt', ↓reduceIte]
      simp only [hlt, ↓reduceIte] at hih
      omega
    · by_cases heq : idx.val = m'
      · have hid : (⟨m', hm⟩ : Fin c) = idx := Fin.ext heq.symm
        have hlt' : idx.val < m' + 1 := by omega
        simp only [hid, hidx, decide_true, Bool.or_true, hlt', ↓reduceIte, Bool.false_eq_true]
        simp only [hlt, ↓reduceIte, Nat.add_zero] at hih
        omega
      · have hne : (⟨m', hm⟩ : Fin c) ≠ idx := by intro h; exact heq (congrArg Fin.val h).symm
        have hgt : ¬(idx.val < m' + 1) := by omega
        simp only [hne, decide_false, Bool.or_false, hgt, ↓reduceIte]
        simp only [hlt, ↓reduceIte] at hih
        omega

private theorem applyFactor_mergeMap_other (k : FieldCharNe3) (F : FrobAlg2 k)
    {c1 c2 : Nat} (e : MergeData c1 c2) (M : Fin 2 → Fin 2 → k.Carrier)
    (y : Fin c2) (hy : y ≠ e.j) (α : StateSpace k c1) :
    applyFactor k M y (mergeMap k F e α) =
    mergeMap k F e (applyFactor k M (e.other y) α) := by
  funext t
  unfold applyFactor mergeMap
  have hl : ∀ c0 : Fin 2,
      k.mul (M (t y) c0)
        (fieldFinSum k (fun a : Fin 2 =>
          fieldFinSum k (fun b : Fin 2 =>
            k.mul (F.mulC a b ((fun x => if x = y then c0 else t x) e.j))
                  (α (mergeLift e (fun x => if x = y then c0 else t x) a b))))) =
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun b : Fin 2 =>
          k.mul (F.mulC a b (t e.j))
                (k.mul (M (t y) c0)
                       (α (fun x => if x = e.other y then c0 else mergeLift e t a b x))))) := by
    intro c0
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro a
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro b
    have hj : (fun x => if x = y then c0 else t x) e.j = t e.j := by simp [hy.symm]
    have hlift : mergeLift e (fun x => if x = y then c0 else t x) a b =
                 (fun x => if x = e.other y then c0 else mergeLift e t a b x) := by
      funext x
      unfold mergeLift
      by_cases h1 : x = e.i1
      · subst h1
        have hne : e.i1 ≠ e.other y := (e.other_ne_i1 y hy).symm
        simp [hne]
      · by_cases h2 : x = e.i2
        · subst h2
          have hne : e.i2 ≠ e.other y := (e.other_ne_i2 y hy).symm
          simp [h1, hne]
        · have hop := e.other_proj x h1 h2
          by_cases hxy : x = e.other y
          · subst hxy
            simp [h1, h2, e.proj_other y hy]
          · have hpy : e.proj x ≠ y := by
              intro hp; apply hxy; rw [← hop.2, hp]
            simp [h1, h2, hxy, hpy]
    rw [hj, hlift, ← k.mul_assoc, k.mul_comm (M (t y) c0), k.mul_assoc]
  rw [fieldFinSum_congr k _ _ hl]
  rw [fieldFinSum_swap2]
  apply fieldFinSum_congr; intro a
  rw [fieldFinSum_swap2]
  apply fieldFinSum_congr; intro b
  rw [fieldFinSum_mul_left]
  have hval : mergeLift e t a b (e.other y) = t y := by
    unfold mergeLift
    simp [e.other_ne_i1 y hy, e.other_ne_i2 y hy, e.proj_other y hy]
  dsimp only; rw [hval]

private theorem applyFactor_mergeMap_j (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) {c1 c2 : Nat} (e : MergeData c1 c2) (α : StateSpace k c1) :
    applyFactor k φ.mat e.j (mergeMap k F1 e α) =
    mergeMap k F2 e (applyFactor k φ.mat e.i1 (applyFactor k φ.mat e.i2 α)) := by
  funext t
  unfold applyFactor mergeMap
  have hl : ∀ r : Fin 2,
      k.mul (φ.mat (t e.j) r)
        (fieldFinSum k (fun a : Fin 2 =>
          fieldFinSum k (fun b : Fin 2 =>
            k.mul (F1.mulC a b ((fun x => if x = e.j then r else t x) e.j))
                  (α (mergeLift e (fun x => if x = e.j then r else t x) a b))))) =
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun b : Fin 2 =>
          k.mul (k.mul (φ.mat (t e.j) r) (F1.mulC a b r))
                (α (mergeLift e t a b)))) := by
    intro r
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro a
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro b
    have hj : (fun x => if x = e.j then r else t x) e.j = r := by simp
    have hlift : mergeLift e (fun x => if x = e.j then r else t x) a b = mergeLift e t a b := by
      funext x
      unfold mergeLift
      by_cases h1 : x = e.i1
      · simp [h1]
      · by_cases h2 : x = e.i2
        · simp [h2]
        · have hop := (e.other_proj x h1 h2).1
          simp [h1, h2, hop]
    rw [hj, hlift, k.mul_assoc]
  rw [fieldFinSum_congr k _ _ hl]
  rw [fieldFinSum_swap2]
  have hswap :
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun r : Fin 2 =>
          fieldFinSum k (fun b : Fin 2 =>
            k.mul (k.mul (φ.mat (t e.j) r) (F1.mulC a b r)) (α (mergeLift e t a b))))) =
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun b : Fin 2 =>
          k.mul (fieldFinSum k (fun r : Fin 2 => k.mul (φ.mat (t e.j) r) (F1.mulC a b r)))
                (α (mergeLift e t a b)))) := by
    apply fieldFinSum_congr; intro a
    rw [fieldFinSum_swap2]
    apply fieldFinSum_congr; intro b
    rw [fieldFinSum_mul_right]
  rw [hswap]
  have hmul :
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun b : Fin 2 =>
          k.mul (fieldFinSum k (fun r : Fin 2 => k.mul (φ.mat (t e.j) r) (F1.mulC a b r)))
                (α (mergeLift e t a b)))) =
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun b : Fin 2 =>
          fieldFinSum k (fun a' : Fin 2 =>
            fieldFinSum k (fun b' : Fin 2 =>
              k.mul (F2.mulC a' b' (t e.j))
                    (k.mul (φ.mat a' a) (k.mul (φ.mat b' b) (α (mergeLift e t a b)))))))) := by
    apply fieldFinSum_congr; intro a
    apply fieldFinSum_congr; intro b
    rw [φ.map_mul a b (t e.j), ← fieldFinSum_mul_right]
    apply fieldFinSum_congr; intro a'
    rw [← fieldFinSum_mul_right]
    apply fieldFinSum_congr; intro b'
    rw [k.mul_assoc, k.mul_assoc]
  rw [hmul]
  -- Swap (a, b, a', b') to (a', b', a, b)
  have hreord :
      fieldFinSum k (fun a : Fin 2 =>
        fieldFinSum k (fun b : Fin 2 =>
          fieldFinSum k (fun a' : Fin 2 =>
            fieldFinSum k (fun b' : Fin 2 =>
              k.mul (F2.mulC a' b' (t e.j))
                    (k.mul (φ.mat a' a) (k.mul (φ.mat b' b) (α (mergeLift e t a b)))))))) =
      fieldFinSum k (fun a' : Fin 2 =>
        fieldFinSum k (fun b' : Fin 2 =>
          k.mul (F2.mulC a' b' (t e.j))
            (fieldFinSum k (fun a : Fin 2 =>
              k.mul (φ.mat a' a)
                (fieldFinSum k (fun b : Fin 2 =>
                  k.mul (φ.mat b' b) (α (mergeLift e t a b)))))))) := by
    have s1 : ∀ a : Fin 2,
        fieldFinSum k (fun b : Fin 2 =>
          fieldFinSum k (fun a' : Fin 2 =>
            fieldFinSum k (fun b' : Fin 2 =>
              k.mul (F2.mulC a' b' (t e.j))
                    (k.mul (φ.mat a' a) (k.mul (φ.mat b' b) (α (mergeLift e t a b))))))) =
        fieldFinSum k (fun a' : Fin 2 =>
          fieldFinSum k (fun b' : Fin 2 =>
            fieldFinSum k (fun b : Fin 2 =>
              k.mul (F2.mulC a' b' (t e.j))
                    (k.mul (φ.mat a' a) (k.mul (φ.mat b' b) (α (mergeLift e t a b))))))) := by
      intro a
      rw [fieldFinSum_swap2]
      apply fieldFinSum_congr; intro a'
      rw [fieldFinSum_swap2]
    rw [fieldFinSum_congr k _ _ s1, fieldFinSum_swap2]
    apply fieldFinSum_congr; intro a'
    rw [fieldFinSum_swap2]
    apply fieldFinSum_congr; intro b'
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro a
    rw [← fieldFinSum_mul_left, ← fieldFinSum_mul_left]
  rw [hreord]
  apply fieldFinSum_congr; intro a'
  apply fieldFinSum_congr; intro b'
  congr 1
  dsimp only
  have hi1 : mergeLift e t a' b' e.i1 = a' := by unfold mergeLift; simp
  rw [hi1]
  apply fieldFinSum_congr; intro a
  congr 1
  have hi2 : (if e.i2 = e.i1 then a else mergeLift e t a' b' e.i2) = b' := by
    unfold mergeLift; simp [e.hneq.symm]
  rw [hi2]
  apply fieldFinSum_congr; intro b
  congr 1
  have hfun : (fun x => if x = e.i2 then b else if x = e.i1 then a else mergeLift e t a' b' x) =
              mergeLift e t a b := by
    funext x
    unfold mergeLift
    by_cases h1 : x = e.i1
    · subst h1; simp [e.hneq]
    · by_cases h2 : x = e.i2
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hfun]

private theorem tensorPowerSkip_mergeMap_untouched (k : FieldCharNe3) (F : FrobAlg2 k)
    {c1 c2 : Nat} (e : MergeData c1 c2) (M : Fin 2 → Fin 2 → k.Carrier) :
    ∀ (n : Nat) (skip2 : Fin c2 → Bool) (skip1 : Fin c1 → Bool),
      countFalse skip2 = n →
      skip2 e.j = true →
      skip1 e.i1 = true →
      skip1 e.i2 = true →
      (∀ x, x ≠ e.i1 → x ≠ e.i2 → skip1 x = skip2 (e.proj x)) →
      ∀ α : StateSpace k c1,
        tensorPowerSkip k M skip2 (mergeMap k F e α) =
        mergeMap k F e (tensorPowerSkip k M skip1 α) := by
  intro n
  induction n with
  | zero =>
    intro skip2 skip1 hcnt _ hi1 hi2 hmatch α
    have hs2 : ∀ y, skip2 y = true := fun y =>
      countFalsePrefix_eq_zero skip2 c2 (Nat.le_refl c2) hcnt y y.isLt
    have hs1 : ∀ x, skip1 x = true := by
      intro x
      by_cases h1 : x = e.i1
      · subst h1; exact hi1
      · by_cases h2 : x = e.i2
        · subst h2; exact hi2
        · rw [hmatch x h1 h2, hs2]
    rw [tensorPowerSkip_true k M skip2 hs2, tensorPowerSkip_true k M skip1 hs1]
  | succ n' ih =>
    intro skip2 skip1 hcnt hj hi1 hi2 hmatch α
    have hpos : 0 < countFalsePrefix skip2 c2 (Nat.le_refl c2) := by
      unfold countFalse at hcnt; omega
    rcases exists_false_of_countFalsePrefix_pos skip2 c2 (Nat.le_refl c2) hpos with ⟨y, _, hyfalse⟩
    have hyne : y ≠ e.j := by
      intro heq; subst heq; rw [hj] at hyfalse; cases hyfalse
    have hxfalse : skip1 (e.other y) = false := by
      rw [hmatch (e.other y) (e.other_ne_i1 y hyne) (e.other_ne_i2 y hyne),
          e.proj_other y hyne, hyfalse]
    rw [tensorPowerSkip_extract k M skip2 y hyfalse,
        tensorPowerSkip_extract k M skip1 (e.other y) hxfalse]
    let skip2' : Fin c2 → Bool := fun z => skip2 z || decide (z = y)
    let skip1' : Fin c1 → Bool := fun x => skip1 x || decide (x = e.other y)
    have hcnt' : countFalse skip2' = n' := by
      have h1 := countFalsePrefix_setTrue skip2 y hyfalse c2 (Nat.le_refl c2)
      simp only [y.isLt, ↓reduceIte] at h1
      unfold countFalse at hcnt ⊢
      dsimp only [skip2']
      omega
    have hj' : skip2' e.j = true := by simp [skip2', hj]
    have hi1' : skip1' e.i1 = true := by simp [skip1', hi1]
    have hi2' : skip1' e.i2 = true := by simp [skip1', hi2]
    have hmatch' : ∀ x, x ≠ e.i1 → x ≠ e.i2 → skip1' x = skip2' (e.proj x) := by
      intro x h1 h2
      simp only [skip1', skip2', hmatch x h1 h2]
      have hop := e.other_proj x h1 h2
      by_cases hxy : x = e.other y
      · subst hxy; simp [e.proj_other y hyne]
      · have hpy : e.proj x ≠ y := by intro hp; apply hxy; rw [← hop.2, hp]
        simp [hxy, hpy]
    rw [ih skip2' skip1' hcnt' hj' hi1' hi2' hmatch' α,
        applyFactor_mergeMap_other k F e M y hyne]

private theorem tensorPower_mergeMap (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) {c1 c2 : Nat} (e : MergeData c1 c2) (α : StateSpace k c1) :
    tensorPower k c2 φ.mat (mergeMap k F1 e α) =
    mergeMap k F2 e (tensorPower k c1 φ.mat α) := by
  rw [← tensorPowerSkip_false, ← tensorPowerSkip_false]
  rw [tensorPowerSkip_extract k φ.mat (fun _ => false) e.j rfl]
  rw [tensorPowerSkip_extract k φ.mat (fun _ => false) e.i1 rfl]
  have hi2f : (false || decide (e.i2 = e.i1)) = false := by simp [e.hneq.symm]
  rw [tensorPowerSkip_extract k φ.mat (fun x => false || decide (x = e.i1)) e.i2 hi2f]
  let skip2 : Fin c2 → Bool := fun z => false || decide (z = e.j)
  let skip1 : Fin c1 → Bool := fun x => (false || decide (x = e.i1)) || decide (x = e.i2)
  have hmatch : ∀ x, x ≠ e.i1 → x ≠ e.i2 → skip1 x = skip2 (e.proj x) := by
    intro x h1 h2
    have hp := (e.other_proj x h1 h2).1
    simp [skip1, skip2, h1, h2, hp]
  rw [tensorPowerSkip_mergeMap_untouched k F1 e φ.mat (countFalse skip2) skip2 skip1
        rfl (by simp [skip2]) (by simp [skip1]) (by simp [skip1]) hmatch α]
  exact applyFactor_mergeMap_j k φ e _

private theorem applyFactor_splitMap_other (k : FieldCharNe3) (F : FrobAlg2 k)
    {c1 c2 : Nat} (e : MergeData c2 c1) (M : Fin 2 → Fin 2 → k.Carrier)
    (y : Fin c1) (hy : y ≠ e.j) (α : StateSpace k c1) :
    applyFactor k M (e.other y) (splitMap k F e α) =
    splitMap k F e (applyFactor k M y α) := by
  funext t
  unfold applyFactor splitMap
  have hl : ∀ c0 : Fin 2,
      k.mul (M (t (e.other y)) c0)
        (fieldFinSum k (fun a : Fin 2 =>
          k.mul (F.comulC a ((fun x => if x = e.other y then c0 else t x) e.i1)
                            ((fun x => if x = e.other y then c0 else t x) e.i2))
                (α (splitLift e (fun x => if x = e.other y then c0 else t x) a)))) =
      fieldFinSum k (fun a : Fin 2 =>
        k.mul (F.comulC a (t e.i1) (t e.i2))
              (k.mul (M (t (e.other y)) c0)
                     (α (fun z => if z = y then c0 else splitLift e t a z)))) := by
    intro c0
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro a
    have hi1 : (fun x => if x = e.other y then c0 else t x) e.i1 = t e.i1 := by
      simp [(e.other_ne_i1 y hy).symm]
    have hi2 : (fun x => if x = e.other y then c0 else t x) e.i2 = t e.i2 := by
      simp [(e.other_ne_i2 y hy).symm]
    have hlift : splitLift e (fun x => if x = e.other y then c0 else t x) a =
                 (fun z => if z = y then c0 else splitLift e t a z) := by
      funext z
      unfold splitLift
      by_cases hzj : z = e.j
      · subst hzj; simp [hy.symm]
      · by_cases hzy : z = y
        · subst hzy; simp [hzj]
        · have hne : e.other z ≠ e.other y := by
            intro heq
            have hp := congrArg e.proj heq
            rw [e.proj_other z hzj, e.proj_other y hy] at hp
            exact hzy hp
          simp [hzj, hzy, hne]
    rw [hi1, hi2, hlift, ← k.mul_assoc, k.mul_comm (M (t (e.other y)) c0), k.mul_assoc]
  rw [fieldFinSum_congr k _ _ hl, fieldFinSum_swap2]
  apply fieldFinSum_congr; intro a
  rw [fieldFinSum_mul_left]
  dsimp only
  have hval : splitLift e t a y = t (e.other y) := by
    unfold splitLift; simp [hy]
  rw [hval]

private theorem applyFactor_splitMap_i12 (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) {c1 c2 : Nat} (e : MergeData c2 c1) (α : StateSpace k c1) :
    applyFactor k φ.mat e.i1 (applyFactor k φ.mat e.i2 (splitMap k F1 e α)) =
    splitMap k F2 e (applyFactor k φ.mat e.j α) := by
  funext t
  unfold applyFactor splitMap
  have h1 : ∀ a' : Fin 2,
      k.mul (φ.mat (t e.i1) a')
        (fieldFinSum k (fun b' : Fin 2 =>
          k.mul (φ.mat ((fun x => if x = e.i1 then a' else t x) e.i2) b')
            (fieldFinSum k (fun r : Fin 2 =>
              k.mul (F1.comulC r
                      ((fun x => if x = e.i2 then b' else if x = e.i1 then a' else t x) e.i1)
                      ((fun x => if x = e.i2 then b' else if x = e.i1 then a' else t x) e.i2))
                    (α (splitLift e (fun x => if x = e.i2 then b' else if x = e.i1 then a' else t x) r)))))) =
      fieldFinSum k (fun b' : Fin 2 =>
        fieldFinSum k (fun r : Fin 2 =>
          k.mul (k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))
                (α (splitLift e t r)))) := by
    intro a'
    rw [← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro b'
    rw [← fieldFinSum_mul_left, ← fieldFinSum_mul_left]
    apply fieldFinSum_congr; intro r
    have he2 : (fun x => if x = e.i1 then a' else t x) e.i2 = t e.i2 := by simp [e.hneq.symm]
    have hx1 : (fun x => if x = e.i2 then b' else if x = e.i1 then a' else t x) e.i1 = a' := by
      simp [e.hneq]
    have hx2 : (fun x => if x = e.i2 then b' else if x = e.i1 then a' else t x) e.i2 = b' := by
      simp
    have hlift : splitLift e (fun x => if x = e.i2 then b' else if x = e.i1 then a' else t x) r =
                 splitLift e t r := by
      funext y
      unfold splitLift
      by_cases hy : y = e.j
      · simp [hy]
      · simp [hy, e.other_ne_i1 y hy, e.other_ne_i2 y hy]
    rw [he2, hx1, hx2, hlift, k.mul_assoc, k.mul_assoc]
  rw [fieldFinSum_congr k _ _ h1]
  have hswap :
      fieldFinSum k (fun a' : Fin 2 =>
        fieldFinSum k (fun b' : Fin 2 =>
          fieldFinSum k (fun r : Fin 2 =>
            k.mul (k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))
                  (α (splitLift e t r))))) =
      fieldFinSum k (fun r : Fin 2 =>
        k.mul (fieldFinSum k (fun a' : Fin 2 =>
                 fieldFinSum k (fun b' : Fin 2 =>
                   k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))))
              (α (splitLift e t r))) := by
    have s1 : ∀ a' : Fin 2,
        fieldFinSum k (fun b' : Fin 2 =>
          fieldFinSum k (fun r : Fin 2 =>
            k.mul (k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))
                  (α (splitLift e t r)))) =
        fieldFinSum k (fun r : Fin 2 =>
          fieldFinSum k (fun b' : Fin 2 =>
            k.mul (k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))
                  (α (splitLift e t r)))) := fun a' => fieldFinSum_swap2 k _
    rw [fieldFinSum_congr k _ _ s1, fieldFinSum_swap2]
    apply fieldFinSum_congr; intro r
    rw [← fieldFinSum_mul_right]
    apply fieldFinSum_congr; intro a'
    rw [fieldFinSum_mul_right]
  rw [hswap]
  have hcomul :
      fieldFinSum k (fun r : Fin 2 =>
        k.mul (fieldFinSum k (fun a' : Fin 2 =>
                 fieldFinSum k (fun b' : Fin 2 =>
                   k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))))
              (α (splitLift e t r))) =
      fieldFinSum k (fun r' : Fin 2 =>
        k.mul (F2.comulC r' (t e.i1) (t e.i2))
          (fieldFinSum k (fun r : Fin 2 =>
            k.mul (φ.mat r' r) (α (splitLift e t r))))) := by
    have s1 : ∀ r : Fin 2,
        k.mul (fieldFinSum k (fun a' : Fin 2 =>
                 fieldFinSum k (fun b' : Fin 2 =>
                   k.mul (k.mul (φ.mat (t e.i1) a') (φ.mat (t e.i2) b')) (F1.comulC r a' b'))))
              (α (splitLift e t r)) =
        fieldFinSum k (fun r' : Fin 2 =>
          k.mul (F2.comulC r' (t e.i1) (t e.i2))
                (k.mul (φ.mat r' r) (α (splitLift e t r)))) := by
      intro r
      rw [φ.map_comul r (t e.i1) (t e.i2), ← fieldFinSum_mul_right]
      apply fieldFinSum_congr; intro r'
      rw [k.mul_assoc]
    rw [fieldFinSum_congr k _ _ s1, fieldFinSum_swap2]
    apply fieldFinSum_congr; intro r'
    rw [fieldFinSum_mul_left]
  rw [hcomul]
  apply fieldFinSum_congr; intro r'
  congr 1
  dsimp only
  have hj : splitLift e t r' e.j = r' := by unfold splitLift; simp
  rw [hj]
  apply fieldFinSum_congr; intro r
  congr 1
  have hfun : (fun x => if x = e.j then r else splitLift e t r' x) = splitLift e t r := by
    funext y
    unfold splitLift
    by_cases hy : y = e.j <;> simp [hy]
  rw [hfun]

private theorem tensorPowerSkip_splitMap_untouched (k : FieldCharNe3) (F : FrobAlg2 k)
    {c1 c2 : Nat} (e : MergeData c2 c1) (M : Fin 2 → Fin 2 → k.Carrier) :
    ∀ (n : Nat) (skip1 : Fin c1 → Bool) (skip2 : Fin c2 → Bool),
      countFalse skip1 = n →
      skip1 e.j = true →
      skip2 e.i1 = true →
      skip2 e.i2 = true →
      (∀ x, x ≠ e.i1 → x ≠ e.i2 → skip2 x = skip1 (e.proj x)) →
      ∀ α : StateSpace k c1,
        tensorPowerSkip k M skip2 (splitMap k F e α) =
        splitMap k F e (tensorPowerSkip k M skip1 α) := by
  intro n
  induction n with
  | zero =>
    intro skip1 skip2 hcnt _ hi1 hi2 hmatch α
    have hs1 : ∀ y, skip1 y = true := fun y =>
      countFalsePrefix_eq_zero skip1 c1 (Nat.le_refl c1) hcnt y y.isLt
    have hs2 : ∀ x, skip2 x = true := by
      intro x
      by_cases h1 : x = e.i1
      · subst h1; exact hi1
      · by_cases h2 : x = e.i2
        · subst h2; exact hi2
        · rw [hmatch x h1 h2, hs1]
    rw [tensorPowerSkip_true k M skip2 hs2, tensorPowerSkip_true k M skip1 hs1]
  | succ n' ih =>
    intro skip1 skip2 hcnt hj hi1 hi2 hmatch α
    have hpos : 0 < countFalsePrefix skip1 c1 (Nat.le_refl c1) := by
      unfold countFalse at hcnt; omega
    rcases exists_false_of_countFalsePrefix_pos skip1 c1 (Nat.le_refl c1) hpos with ⟨y, _, hyfalse⟩
    have hyne : y ≠ e.j := by
      intro heq; subst heq; rw [hj] at hyfalse; cases hyfalse
    have hxfalse : skip2 (e.other y) = false := by
      rw [hmatch (e.other y) (e.other_ne_i1 y hyne) (e.other_ne_i2 y hyne),
          e.proj_other y hyne, hyfalse]
    rw [tensorPowerSkip_extract k M skip2 (e.other y) hxfalse,
        tensorPowerSkip_extract k M skip1 y hyfalse]
    let skip1' : Fin c1 → Bool := fun z => skip1 z || decide (z = y)
    let skip2' : Fin c2 → Bool := fun x => skip2 x || decide (x = e.other y)
    have hcnt' : countFalse skip1' = n' := by
      have h1 := countFalsePrefix_setTrue skip1 y hyfalse c1 (Nat.le_refl c1)
      simp only [y.isLt, ↓reduceIte] at h1
      unfold countFalse at hcnt ⊢
      dsimp only [skip1']
      omega
    have hj' : skip1' e.j = true := by simp [skip1', hj]
    have hi1' : skip2' e.i1 = true := by simp [skip2', hi1]
    have hi2' : skip2' e.i2 = true := by simp [skip2', hi2]
    have hmatch' : ∀ x, x ≠ e.i1 → x ≠ e.i2 → skip2' x = skip1' (e.proj x) := by
      intro x h1 h2
      simp only [skip1', skip2', hmatch x h1 h2]
      have hop := e.other_proj x h1 h2
      by_cases hxy : x = e.other y
      · subst hxy; simp [e.proj_other y hyne]
      · have hpy : e.proj x ≠ y := by intro hp; apply hxy; rw [← hop.2, hp]
        simp [hxy, hpy]
    rw [ih skip1' skip2' hcnt' hj' hi1' hi2' hmatch' α,
        applyFactor_splitMap_other k F e M y hyne]

private theorem tensorPower_splitMap (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) {c1 c2 : Nat} (e : MergeData c2 c1) (α : StateSpace k c1) :
    tensorPower k c2 φ.mat (splitMap k F1 e α) =
    splitMap k F2 e (tensorPower k c1 φ.mat α) := by
  rw [← tensorPowerSkip_false, ← tensorPowerSkip_false]
  rw [tensorPowerSkip_extract k φ.mat (fun _ => false) e.i1 rfl]
  have hi2f : (false || decide (e.i2 = e.i1)) = false := by simp [e.hneq.symm]
  rw [tensorPowerSkip_extract k φ.mat (fun x => false || decide (x = e.i1)) e.i2 hi2f]
  rw [tensorPowerSkip_extract k φ.mat (fun _ => false) e.j rfl]
  let skip1 : Fin c1 → Bool := fun z => false || decide (z = e.j)
  let skip2 : Fin c2 → Bool := fun x => (false || decide (x = e.i1)) || decide (x = e.i2)
  have hmatch : ∀ x, x ≠ e.i1 → x ≠ e.i2 → skip2 x = skip1 (e.proj x) := by
    intro x h1 h2
    have hp := (e.other_proj x h1 h2).1
    simp [skip1, skip2, h1, h2, hp]
  rw [tensorPowerSkip_splitMap_untouched k F1 e φ.mat (countFalse skip1) skip1 skip2
        rfl (by simp [skip1]) (by simp [skip2]) (by simp [skip2]) hmatch α]
  exact applyFactor_splitMap_i12 k φ e _

private theorem tensorPower_edgeMap (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) {c1 c2 : Nat} (e : EdgeCobordism c1 c2) (α : StateSpace k c1) :
    tensorPower k c2 φ.mat (edgeMap k F1 e α) =
    edgeMap k F2 e (tensorPower k c1 φ.mat α) := by
  cases e with
  | merge m => exact tensorPower_mergeMap k φ m α
  | split s => exact tensorPower_splitMap k φ s α

private theorem cubeTensorMap_comm_diff (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) (D : LinkCube) (r : Nat) (α : CubeCochain k D r) :
    cubeTensorMap k D φ.mat (r + 1) (cubeDiff k F1 D r α) =
    cubeDiff k F2 D r (cubeTensorMap k D φ.mat r α) := by
  funext w hw s
  unfold cubeTensorMap cubeDiff
  let f : Fin D.N → StateSpace k (D.circles w) := fun i s' =>
    if hi : w i = true then
      have hvFalse : toggleBit w i i = false := by simp [toggleBit, hi]
      have hvw : toggleBit (toggleBit w i) i = w := by
        funext j; by_cases h : j = i
        · subst h; simp [toggleBit]
        · simp [toggleBit, h]
      have hwt : hammingWeightAux (toggleBit w i) = r := by
        have htw : ∀ {N : Nat} (u : Fin N → Bool) (idx : Fin N), u idx = true →
            hammingWeightAux (toggleBit u idx) + 1 = hammingWeightAux u := by
          intro N
          induction N with
          | zero => intro _ idx _; exact Fin.elim0 idx
          | succ n ih =>
            intro u idx hidx
            cases idx with
            | mk m hm =>
              change hammingWeightAux (fun j : Fin n => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                     (if toggleBit u ⟨m, hm⟩ ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) + 1 =
                     hammingWeightAux (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                     (if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)
              by_cases hlast : m = n
              · subst hlast
                have hsub : (fun j : Fin m => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                            (fun j : Fin m => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
                  funext j
                  have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) ≠ ⟨m, hm⟩ := by
                    intro heq; exact Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                  simp [toggleBit, hne]
                rw [hsub]
                have hself : toggleBit u ⟨m, hm⟩ ⟨m, Nat.lt_succ_self m⟩ = false := by
                  simp [toggleBit, hidx]
                have hi' : u ⟨m, Nat.lt_succ_self m⟩ = true := hidx
                rw [hself, hi']
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              · have hlt : m < n := by omega
                have hsub : (fun j : Fin n => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                            toggleBit (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m, hlt⟩ := by
                  funext j
                  by_cases hj : j.val = m
                  · have h2 : j = ⟨m, hlt⟩ := Fin.ext hj
                    simp [toggleBit, h2]
                  · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
                      intro heq; exact hj (congrArg Fin.val heq)
                    have h2 : j ≠ ⟨m, hlt⟩ := by
                      intro heq; exact hj (congrArg Fin.val heq)
                    simp [toggleBit, h1, h2]
                have hlastNe : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
                  intro heq; exact hlast (congrArg Fin.val heq).symm
                have hlastEq : toggleBit u ⟨m, hm⟩ ⟨n, Nat.lt_succ_self n⟩ = u ⟨n, Nat.lt_succ_self n⟩ := by
                  simp [toggleBit, hlastNe]
                rw [hsub, hlastEq]
                have hih := ih (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m, hlt⟩ hidx
                omega
        have h1 := htw w i hi
        omega
      let edgeW : EdgeCobordism (D.circles (toggleBit w i)) (D.circles w) :=
        Eq.mp (congrArg (fun u => EdgeCobordism (D.circles (toggleBit w i)) (D.circles u)) hvw)
          (D.edge (toggleBit w i) i hvFalse)
      k.mul (koszulSign k w i) (edgeMap k F1 edgeW (α (toggleBit w i) hwt) s')
    else
      k.zero
  have hsum := congrFun (tensorPower_finSum k (D.circles w) φ.mat f) s
  change tensorPower k (D.circles w) φ.mat (fun s' => fieldFinSum k (fun i => f i s')) s = _
  rw [hsum]
  apply fieldFinSum_congr
  intro i
  by_cases hi : w i = true
  · have hwt_i : hammingWeightAux (toggleBit w i) = r := by
      have htw : ∀ {N : Nat} (u : Fin N → Bool) (idx : Fin N), u idx = true →
          hammingWeightAux (toggleBit u idx) + 1 = hammingWeightAux u := by
        intro N
        induction N with
        | zero => intro _ idx _; exact Fin.elim0 idx
        | succ n ih =>
          intro u idx hidx
          cases idx with
          | mk m hm =>
            change hammingWeightAux (fun j : Fin n => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                   (if toggleBit u ⟨m, hm⟩ ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) + 1 =
                   hammingWeightAux (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                   (if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)
            by_cases hlast : m = n
            · subst hlast
              have hsub : (fun j : Fin m => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                          (fun j : Fin m => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
                funext j
                have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) ≠ ⟨m, hm⟩ := by
                  intro heq; exact Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                simp [toggleBit, hne]
              rw [hsub]
              have hself : toggleBit u ⟨m, hm⟩ ⟨m, Nat.lt_succ_self m⟩ = false := by
                simp [toggleBit, hidx]
              have hi' : u ⟨m, Nat.lt_succ_self m⟩ = true := hidx
              rw [hself, hi']
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            · have hlt : m < n := by omega
              have hsub : (fun j : Fin n => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                          toggleBit (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m, hlt⟩ := by
                funext j
                by_cases hj : j.val = m
                · have h2 : j = ⟨m, hlt⟩ := Fin.ext hj
                  simp [toggleBit, h2]
                · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
                    intro heq; exact hj (congrArg Fin.val heq)
                  have h2 : j ≠ ⟨m, hlt⟩ := by
                    intro heq; exact hj (congrArg Fin.val heq)
                  simp [toggleBit, h1, h2]
              have hlastNe : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
                intro heq; exact hlast (congrArg Fin.val heq).symm
              have hlastEq : toggleBit u ⟨m, hm⟩ ⟨n, Nat.lt_succ_self n⟩ = u ⟨n, Nat.lt_succ_self n⟩ := by
                simp [toggleBit, hlastNe]
              rw [hsub, hlastEq]
              have hih := ih (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m, hlt⟩ hidx
              omega
      have h1 := htw w i hi
      omega
    let g_i : StateSpace k (D.circles w) :=
      edgeMap k F1
        (Eq.mp (congrArg (fun u => EdgeCobordism (D.circles (toggleBit w i)) (D.circles u))
          (by funext j; by_cases h : j = i
              · subst h; simp [toggleBit]
              · simp [toggleBit, h]))
          (D.edge (toggleBit w i) i (by simp [toggleBit, hi])))
        (α (toggleBit w i) hwt_i)
    have hfi : f i = fun s' => k.mul (koszulSign k w i) (g_i s') := by
      funext s'
      simp only [f, g_i, hi, ↓reduceDIte]
    rw [hfi]
    have hmul := congrFun (tensorPower_mul_left k (D.circles w) φ.mat (koszulSign k w i) g_i) s
    rw [hmul, tensorPower_edgeMap]
    simp only [hi, ↓reduceDIte]
  · have hfi : f i = fun _ => k.zero := by
      funext s'; dsimp only [f]; rw [dif_neg hi]
    rw [hfi, tensorPower_zero, dif_neg hi]

/-! ## Section 5: Part 4 — Concrete Instantiation over `𝔽_5` (Unknot & Hopf Link) -/

private theorem cubeCochainAdd_tensor (k : FieldCharNe3) (D : LinkCube) (M : Fin 2 → Fin 2 → k.Carrier)
    (r : Nat) (α β : CubeCochain k D r) :
    cubeTensorMap k D M r (cubeCochainAdd k D r α β) =
    cubeCochainAdd k D r (cubeTensorMap k D M r α) (cubeTensorMap k D M r β) := by
  funext v hv s
  exact congrFun (tensorPower_add k (D.circles v) M (α v hv) (β v hv)) s

private theorem cubeCochainZero_tensor (k : FieldCharNe3) (D : LinkCube) (M : Fin 2 → Fin 2 → k.Carrier)
    (r : Nat) :
    cubeTensorMap k D M r (cubeCochainZero k D r) = cubeCochainZero k D r := by
  funext v hv s
  exact congrFun (tensorPower_zero k (D.circles v) M) s

private theorem cubeCochainNeg_tensor (k : FieldCharNe3) (D : LinkCube) (M : Fin 2 → Fin 2 → k.Carrier)
    (r : Nat) (α : CubeCochain k D r) :
    cubeTensorMap k D M r (cubeCochainNeg k D r α) =
    cubeCochainNeg k D r (cubeTensorMap k D M r α) := by
  funext v hv s
  have hneg : (fun s' => k.neg (α v hv s')) = (fun s' => k.mul (k.neg k.one) (α v hv s')) := by
    funext s'; rw [neg_mul, k.one_mul]
  change tensorPower k (D.circles v) M (fun s' => k.neg (α v hv s')) s = _
  rw [hneg, congrFun (tensorPower_mul_left k (D.circles v) M (k.neg k.one) (α v hv)) s,
      neg_mul, k.one_mul]
  rfl

/-- Transport `CubeH0` across a Frobenius algebra isomorphism (direct without inverting `FrobIso`). -/
private theorem cubeDiff_comm_inv (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) (D : LinkCube) (r : Nat) (β : CubeCochain k D r) :
    cubeTensorMap k D φ.invMat (r + 1) (cubeDiff k F2 D r β) =
    cubeDiff k F1 D r (cubeTensorMap k D φ.invMat r β) := by
  have h1 := cubeTensorMap_comm_diff k φ D r (cubeTensorMap k D φ.invMat r β)
  have h2 : cubeTensorMap k D φ.mat r (cubeTensorMap k D φ.invMat r β) = β := by
    funext v hv; exact tensorPower_right_inv k φ (D.circles v) (β v hv)
  rw [h2] at h1
  have h3 := congrArg (cubeTensorMap k D φ.invMat (r + 1)) h1
  have h4 : cubeTensorMap k D φ.invMat (r + 1)
      (cubeTensorMap k D φ.mat (r + 1) (cubeDiff k F1 D r (cubeTensorMap k D φ.invMat r β))) =
      cubeDiff k F1 D r (cubeTensorMap k D φ.invMat r β) := by
    funext v hv; exact tensorPower_left_inv k φ (D.circles v) _
  rw [h4] at h3
  exact h3.symm

private theorem cubeH0_iso_clean (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) (D : LinkCube) :
    ∃ (to2 : CubeH0 k F1 D → CubeH0 k F2 D) (to1 : CubeH0 k F2 D → CubeH0 k F1 D),
      (∀ x, to1 (to2 x) = x) ∧ (∀ y, to2 (to1 y) = y) := by
  refine ⟨fun x => ⟨cubeTensorMap k D φ.mat 0 x.val, by
            rw [← cubeTensorMap_comm_diff k φ D 0 x.val, x.property, cubeCochainZero_tensor]⟩,
          fun y => ⟨cubeTensorMap k D φ.invMat 0 y.val, by
            rw [← cubeDiff_comm_inv k φ D 0 y.val, y.property, cubeCochainZero_tensor]⟩,
          fun x => Subtype.ext (by funext v hv; exact tensorPower_left_inv k φ (D.circles v) (x.val v hv)),
          fun y => Subtype.ext (by funext v hv; exact tensorPower_right_inv k φ (D.circles v) (y.val v hv))⟩

private theorem cubeHSucc_iso_clean (k : FieldCharNe3) {F1 F2 : FrobAlg2 k}
    (φ : FrobIso k F1 F2) (D : LinkCube) (r : Nat) :
    ∃ (to2 : CubeHSucc k F1 D r → CubeHSucc k F2 D r)
      (to1 : CubeHSucc k F2 D r → CubeHSucc k F1 D r),
      (∀ x, to1 (to2 x) = x) ∧ (∀ y, to2 (to1 y) = y) := by
  let mapCocycle12 :
      { x : CubeCochain k D (r + 1) // cubeDiff k F1 D (r + 1) x = cubeCochainZero k D (r + 2) } →
      { x : CubeCochain k D (r + 1) // cubeDiff k F2 D (r + 1) x = cubeCochainZero k D (r + 2) } :=
    fun x => ⟨cubeTensorMap k D φ.mat (r + 1) x.val, by
      rw [← cubeTensorMap_comm_diff k φ D (r + 1) x.val, x.property, cubeCochainZero_tensor]⟩
  let mapCocycle21 :
      { x : CubeCochain k D (r + 1) // cubeDiff k F2 D (r + 1) x = cubeCochainZero k D (r + 2) } →
      { x : CubeCochain k D (r + 1) // cubeDiff k F1 D (r + 1) x = cubeCochainZero k D (r + 2) } :=
    fun y => ⟨cubeTensorMap k D φ.invMat (r + 1) y.val, by
      rw [← cubeDiff_comm_inv k φ D (r + 1) y.val, y.property, cubeCochainZero_tensor]⟩
  let to2 : CubeHSucc k F1 D r → CubeHSucc k F2 D r :=
    Quot.lift (fun x => Quot.mk _ (mapCocycle12 x)) (fun a b hab => by
      rcases hab with ⟨γ, hγ⟩
      apply Quot.sound
      refine ⟨cubeTensorMap k D φ.mat r γ, ?_⟩
      change cubeCochainAdd k D (r + 1) (cubeTensorMap k D φ.mat (r + 1) a.val)
               (cubeCochainNeg k D (r + 1) (cubeTensorMap k D φ.mat (r + 1) b.val)) =
             cubeDiff k F2 D r (cubeTensorMap k D φ.mat r γ)
      rw [← cubeCochainNeg_tensor, ← cubeCochainAdd_tensor, hγ, cubeTensorMap_comm_diff])
  let to1 : CubeHSucc k F2 D r → CubeHSucc k F1 D r :=
    Quot.lift (fun y => Quot.mk _ (mapCocycle21 y)) (fun a b hab => by
      rcases hab with ⟨γ, hγ⟩
      apply Quot.sound
      refine ⟨cubeTensorMap k D φ.invMat r γ, ?_⟩
      change cubeCochainAdd k D (r + 1) (cubeTensorMap k D φ.invMat (r + 1) a.val)
               (cubeCochainNeg k D (r + 1) (cubeTensorMap k D φ.invMat (r + 1) b.val)) =
             cubeDiff k F1 D r (cubeTensorMap k D φ.invMat r γ)
      rw [← cubeCochainNeg_tensor, ← cubeCochainAdd_tensor, hγ, cubeDiff_comm_inv])
  refine ⟨to2, to1, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ a =>
    change Quot.mk _ (mapCocycle21 (mapCocycle12 a)) = Quot.mk _ a
    have heq : mapCocycle21 (mapCocycle12 a) = a :=
      Subtype.ext (by funext v hv; exact tensorPower_left_inv k φ (D.circles v) (a.val v hv))
    rw [heq]
  · intro y
    induction y using Quot.ind with
    | _ b =>
    change Quot.mk _ (mapCocycle12 (mapCocycle21 b)) = Quot.mk _ b
    have heq : mapCocycle12 (mapCocycle21 b) = b :=
      Subtype.ext (by funext v hv; exact tensorPower_right_inv k φ (D.circles v) (b.val v hv))
    rw [heq]

/-! ### Concrete Unknot and Hopf Link Homology for `khFrobAlg F5Field` -/

private theorem unknot_kh_H0 :
    ∃ (f : CubeH0 F5Field (khFrobAlg F5Field) unknotCube → (Fin 2 → Fin 5))
      (g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) unknotCube),
      (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v) := by
  let v0 : Fin 0 → Bool := Fin.elim0
  refine ⟨fun x a => x.val v0 rfl (fun _ => a),
          fun v => ⟨fun _ _ s => v (s ⟨0, Nat.zero_lt_one⟩), by
            funext w hw s; rfl⟩,
          ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext w hw s
    have hvw : w = v0 := funext (fun i => Fin.elim0 i)
    subst hvw
    have hs : (fun _ : Fin (unknotCube.circles v0) => s ⟨0, by decide⟩) = s := by
      funext i; match i with | ⟨0, _⟩ => rfl
    exact congrArg (x.val v0 rfl) hs
  · intro v
    funext a
    rfl

private def hopfV00 : Fin 2 → Bool := fun _ => false
private def hopfV10 : Fin 2 → Bool := fun i => if i = 0 then true else false
private def hopfV01 : Fin 2 → Bool := fun i => if i = 1 then true else false
private def hopfV11 : Fin 2 → Bool := fun _ => true

private theorem hopf_wt0_eq (v : Fin 2 → Bool) (hv : hammingWeightAux v = 0) :
    v = hopfV00 := by
  funext i
  cases h0 : v 0 <;> cases h1 : v 1
  · match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 0 at hv
    rw [h0, h1] at hv; simp at hv
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 0 at hv
    rw [h0, h1] at hv; simp at hv
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 0 at hv
    rw [h0, h1] at hv; simp at hv

private theorem hopf_wt1_cases (v : Fin 2 → Bool) (hv : hammingWeightAux v = 1) :
    v = hopfV10 ∨ v = hopfV01 := by
  cases h0 : v 0 <;> cases h1 : v 1
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 1 at hv
    rw [h0, h1] at hv; simp at hv
  · right
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  · left
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 1 at hv
    rw [h0, h1] at hv; simp at hv

private theorem hopf_wt2_eq (v : Fin 2 → Bool) (hv : hammingWeightAux v = 2) :
    v = hopfV11 := by
  funext i
  cases h0 : v 0 <;> cases h1 : v 1
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 2 at hv
    rw [h0, h1] at hv; simp at hv
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 2 at hv
    rw [h0, h1] at hv; simp at hv
  · change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 2 at hv
    rw [h0, h1] at hv; simp at hv
  · match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1

private theorem hopf_wt3_absurd (v : Fin 2 → Bool) (hv : hammingWeightAux v = 3) : False := by
  change (0 + (if v 0 then 1 else 0)) + (if v 1 then 1 else 0) = 3 at hv
  cases h0 : v 0 <;> cases h1 : v 1 <;> (rw [h0, h1] at hv; simp at hv)

private def s2 (a b : Fin 2) : Fin 2 → Fin 2 := fun i => if i = 0 then a else b
private def s1 (a : Fin 2) : Fin 1 → Fin 2 := fun _ => a

private theorem fin2_state_eq (s : Fin 2 → Fin 2) : s = s2 (s 0) (s 1) := by
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem fin1_state_eq (s : Fin 1 → Fin 2) : s = s1 (s 0) := by
  funext i; match i with | ⟨0, _⟩ => rfl

private theorem hopf_d0_eval_10 (α : CubeCochain F5Field hopfCube 0) (a : Fin 2) :
    cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α hopfV10 rfl (s1 a) =
    mergeMap F5Field (khFrobAlg F5Field) merge2to1 (α hopfV00 rfl) (s1 a) := by
  unfold cubeDiff
  change fieldFinSum F5Field (fun i : Fin 2 =>
    if hi : hopfV10 i = true then
      have hvFalse : toggleBit hopfV10 i i = false := by simp [toggleBit, hi]
      have hvw : toggleBit (toggleBit hopfV10 i) i = hopfV10 := by
        funext j; by_cases h : j = i
        · subst h; simp [toggleBit]
        · simp [toggleBit, h]
      have hwt : hammingWeightAux (toggleBit hopfV10 i) = 0 := by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => cases hi
      let edgeW : EdgeCobordism (hopfCube.circles (toggleBit hopfV10 i)) (hopfCube.circles hopfV10) :=
        Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles (toggleBit hopfV10 i)) (hopfCube.circles u)) hvw)
          (hopfCube.edge (toggleBit hopfV10 i) i hvFalse)
      F5Field.mul (koszulSign F5Field hopfV10 i) (edgeMap F5Field (khFrobAlg F5Field) edgeW (α (toggleBit hopfV10 i) hwt) (s1 a))
    else F5Field.zero) = _
  rw [fieldFinSum_two]
  have h0 : hopfV10 0 = true := rfl
  have h1 : hopfV10 1 = false := rfl
  rw [dif_pos h0, dif_neg (by rw [h1]; decide), add_zero]
  have hks : koszulSign F5Field hopfV10 0 = F5Field.one := rfl
  rw [hks, F5Field.one_mul]
  have htog : toggleBit hopfV10 0 = hopfV00 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hcast : ∀ (v : Fin 2 → Bool) (hv : v = hopfV00) (hw : hammingWeightAux v = 0)
      (hv0 : v 0 = false) (hvw : toggleBit v 0 = hopfV10),
      edgeMap F5Field (khFrobAlg F5Field)
        (Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles v) (hopfCube.circles u)) hvw)
          (hopfCube.edge v (⟨0, by decide⟩ : Fin hopfCube.N) hv0))
        (α v hw) (s1 a) =
      mergeMap F5Field (khFrobAlg F5Field) merge2to1 (α hopfV00 rfl) (s1 a) := by
    intro v hv hw hv0 hvw; subst hv; rfl
  exact hcast _ htog _ _ (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hopf_d0_eval_01 (α : CubeCochain F5Field hopfCube 0) (a : Fin 2) :
    cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α hopfV01 rfl (s1 a) =
    mergeMap F5Field (khFrobAlg F5Field) merge2to1 (α hopfV00 rfl) (s1 a) := by
  unfold cubeDiff
  change fieldFinSum F5Field (fun i : Fin 2 =>
    if hi : hopfV01 i = true then
      have hvFalse : toggleBit hopfV01 i i = false := by simp [toggleBit, hi]
      have hvw : toggleBit (toggleBit hopfV01 i) i = hopfV01 := by
        funext j; by_cases h : j = i
        · subst h; simp [toggleBit]
        · simp [toggleBit, h]
      have hwt : hammingWeightAux (toggleBit hopfV01 i) = 0 := by
        match i with
        | ⟨0, _⟩ => cases hi
        | ⟨1, _⟩ => rfl
      let edgeW : EdgeCobordism (hopfCube.circles (toggleBit hopfV01 i)) (hopfCube.circles hopfV01) :=
        Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles (toggleBit hopfV01 i)) (hopfCube.circles u)) hvw)
          (hopfCube.edge (toggleBit hopfV01 i) i hvFalse)
      F5Field.mul (koszulSign F5Field hopfV01 i) (edgeMap F5Field (khFrobAlg F5Field) edgeW (α (toggleBit hopfV01 i) hwt) (s1 a))
    else F5Field.zero) = _
  rw [fieldFinSum_two]
  have h0 : hopfV01 0 = false := rfl
  have h1 : hopfV01 1 = true := rfl
  rw [dif_neg (by rw [h0]; decide), dif_pos h1, F5Field.zero_add]
  have hks : koszulSign F5Field hopfV01 1 = F5Field.one := rfl
  rw [hks, F5Field.one_mul]
  have htog : toggleBit hopfV01 1 = hopfV00 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hcast : ∀ (v : Fin 2 → Bool) (hv : v = hopfV00) (hw : hammingWeightAux v = 0)
      (hv1 : v 1 = false) (hvw : toggleBit v 1 = hopfV01),
      edgeMap F5Field (khFrobAlg F5Field)
        (Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles v) (hopfCube.circles u)) hvw)
          (hopfCube.edge v (⟨1, by decide⟩ : Fin hopfCube.N) hv1))
        (α v hw) (s1 a) =
      mergeMap F5Field (khFrobAlg F5Field) merge2to1 (α hopfV00 rfl) (s1 a) := by
    intro v hv hw hv1 hvw; subst hv; rfl
  exact hcast _ htog _ _ (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hopf_d1_eval_11 (β : CubeCochain F5Field hopfCube 1) (s : Fin 2 → Fin 2) :
    cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 β hopfV11 rfl s =
    F5Field.add
      (splitMap F5Field (khFrobAlg F5Field) merge2to1 (β hopfV01 rfl) s)
      (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (β hopfV10 rfl) s)) := by
  unfold cubeDiff
  change fieldFinSum F5Field (fun i : Fin 2 =>
    if hi : hopfV11 i = true then
      have hvFalse : toggleBit hopfV11 i i = false := by simp [toggleBit, hi]
      have hvw : toggleBit (toggleBit hopfV11 i) i = hopfV11 := by
        funext j; by_cases h : j = i
        · subst h; simp [toggleBit]
        · simp [toggleBit, h]
      have hwt : hammingWeightAux (toggleBit hopfV11 i) = 1 := by
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      let edgeW : EdgeCobordism (hopfCube.circles (toggleBit hopfV11 i)) (hopfCube.circles hopfV11) :=
        Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles (toggleBit hopfV11 i)) (hopfCube.circles u)) hvw)
          (hopfCube.edge (toggleBit hopfV11 i) i hvFalse)
      F5Field.mul (koszulSign F5Field hopfV11 i) (edgeMap F5Field (khFrobAlg F5Field) edgeW (β (toggleBit hopfV11 i) hwt) s)
    else F5Field.zero) = _
  rw [fieldFinSum_two]
  have h0 : hopfV11 0 = true := rfl
  have h1 : hopfV11 1 = true := rfl
  rw [dif_pos h0, dif_pos h1]
  have hks0 : koszulSign F5Field hopfV11 0 = F5Field.one := rfl
  have hks1 : koszulSign F5Field hopfV11 1 = F5Field.neg F5Field.one := rfl
  rw [hks0, hks1, F5Field.one_mul, neg_mul, F5Field.one_mul]
  have htog0 : toggleBit hopfV11 0 = hopfV01 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have htog1 : toggleBit hopfV11 1 = hopfV10 := by
    funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  congr 1
  · have hcast : ∀ (v : Fin 2 → Bool) (hv : v = hopfV01) (hw : hammingWeightAux v = 1)
        (hv0 : v 0 = false) (hvw : toggleBit v 0 = hopfV11),
        edgeMap F5Field (khFrobAlg F5Field)
          (Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles v) (hopfCube.circles u)) hvw)
            (hopfCube.edge v (⟨0, by decide⟩ : Fin hopfCube.N) hv0))
          (β v hw) s =
        splitMap F5Field (khFrobAlg F5Field) merge2to1 (β hopfV01 rfl) s := by
      intro v hv hw hv0 hvw; subst hv; rfl
    exact hcast _ htog0 _ _ (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  · congr 1
    have hcast : ∀ (v : Fin 2 → Bool) (hv : v = hopfV10) (hw : hammingWeightAux v = 1)
        (hv1 : v 1 = false) (hvw : toggleBit v 1 = hopfV11),
        edgeMap F5Field (khFrobAlg F5Field)
          (Eq.mp (congrArg (fun u => EdgeCobordism (hopfCube.circles v) (hopfCube.circles u)) hvw)
            (hopfCube.edge v (⟨1, by decide⟩ : Fin hopfCube.N) hv1))
          (β v hw) s =
        splitMap F5Field (khFrobAlg F5Field) merge2to1 (β hopfV10 rfl) s := by
      intro v hv hw hv1 hvw; subst hv; rfl
    exact hcast _ htog1 _ _ (by funext j; match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem hopf_kh_d1_d0 (α : CubeCochain F5Field hopfCube 0) :
    cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1
      (cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α) =
    cubeCochainZero F5Field hopfCube 2 := by
  funext w hw s
  have hw11 := hopf_wt2_eq w hw
  subst hw11
  let s' : Fin 2 → Fin 2 := s
  change cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1
      (cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α) hopfV11 rfl s' = F5Field.zero
  rw [hopf_d1_eval_11]
  have heq : cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α hopfV01 rfl =
             cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α hopfV10 rfl := by
    funext s'
    rw [fin1_state_eq s', hopf_d0_eval_01, hopf_d0_eval_10]
  rw [heq]
  exact add_right_neg F5Field _

private theorem kh_merge_0 (α : StateSpace F5Field 2) :
    mergeMap F5Field (khFrobAlg F5Field) merge2to1 α (s1 0) = α (s2 0 0) := by
  unfold mergeMap khFrobAlg merge2to1
  rw [fieldFinSum_two]
  simp only [fieldFinSum_two]
  change F5Field.add (F5Field.add (F5Field.mul F5Field.one (α (mergeLift merge2to1 (s1 0) 0 0)))
                                  (F5Field.mul F5Field.zero (α (mergeLift merge2to1 (s1 0) 0 1))))
                     (F5Field.add (F5Field.mul F5Field.zero (α (mergeLift merge2to1 (s1 0) 1 0)))
                                  (F5Field.mul F5Field.zero (α (mergeLift merge2to1 (s1 0) 1 1)))) =
         α (s2 0 0)
  rw [F5Field.one_mul, zero_mul, zero_mul, zero_mul, add_zero, F5Field.zero_add, add_zero]
  congr 1
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem kh_merge_1 (α : StateSpace F5Field 2) :
    mergeMap F5Field (khFrobAlg F5Field) merge2to1 α (s1 1) =
    F5Field.add (α (s2 0 1)) (α (s2 1 0)) := by
  unfold mergeMap khFrobAlg merge2to1
  rw [fieldFinSum_two]
  simp only [fieldFinSum_two]
  change F5Field.add (F5Field.add (F5Field.mul F5Field.zero (α (mergeLift merge2to1 (s1 1) 0 0)))
                                  (F5Field.mul F5Field.one (α (mergeLift merge2to1 (s1 1) 0 1))))
                     (F5Field.add (F5Field.mul F5Field.one (α (mergeLift merge2to1 (s1 1) 1 0)))
                                  (F5Field.mul F5Field.zero (α (mergeLift merge2to1 (s1 1) 1 1)))) =
         F5Field.add (α (s2 0 1)) (α (s2 1 0))
  rw [zero_mul, F5Field.one_mul, F5Field.one_mul, zero_mul, F5Field.zero_add, add_zero]
  congr 1
  · congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem kh_split_eval (β : StateSpace F5Field 1) (a b : Fin 2) :
    splitMap F5Field (khFrobAlg F5Field) merge2to1 β (s2 a b) =
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => F5Field.zero
    | ⟨0, _⟩, ⟨1, _⟩ => β (s1 0)
    | ⟨1, _⟩, ⟨0, _⟩ => β (s1 0)
    | ⟨1, _⟩, ⟨1, _⟩ => β (s1 1) := by
  unfold splitMap khFrobAlg merge2to1
  rw [fieldFinSum_two]
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    change F5Field.add (F5Field.mul F5Field.zero _) (F5Field.mul F5Field.zero _) = F5Field.zero
    rw [zero_mul, zero_mul, F5Field.zero_add]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change F5Field.add (F5Field.mul F5Field.one (β (splitLift merge2to1 (s2 0 1) 0)))
                       (F5Field.mul F5Field.zero _) = β (s1 0)
    rw [F5Field.one_mul, zero_mul, add_zero]
    congr 1; funext i; match i with | ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change F5Field.add (F5Field.mul F5Field.one (β (splitLift merge2to1 (s2 1 0) 0)))
                       (F5Field.mul F5Field.zero _) = β (s1 0)
    rw [F5Field.one_mul, zero_mul, add_zero]
    congr 1; funext i; match i with | ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ =>
    change F5Field.add (F5Field.mul F5Field.zero _)
                       (F5Field.mul F5Field.one (β (splitLift merge2to1 (s2 1 1) 1))) = β (s1 1)
    rw [zero_mul, F5Field.one_mul, F5Field.zero_add]
    congr 1; funext i; match i with | ⟨0, _⟩ => rfl

private theorem hopf_kh_H0 :
    ∃ (f : CubeH0 F5Field (khFrobAlg F5Field) hopfCube → (Fin 2 → Fin 5))
      (g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) hopfCube),
      (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v) := by
  let f : CubeH0 F5Field (khFrobAlg F5Field) hopfCube → (Fin 2 → Fin 5) := fun x idx =>
    match idx with
    | ⟨0, _⟩ => x.val hopfV00 rfl (s2 0 1)
    | ⟨1, _⟩ => x.val hopfV00 rfl (s2 1 1)
  let gCoc : (Fin 2 → Fin 5) → CubeCochain F5Field hopfCube 0 := fun v w hw =>
    have hw00 := hopf_wt0_eq w hw
    Eq.mp (congrArg (fun u => StateSpace F5Field (hopfCube.circles u)) hw00.symm)
      (fun s : Fin 2 → Fin 2 =>
        match s 0, s 1 with
        | ⟨0, _⟩, ⟨0, _⟩ => F5Field.zero
        | ⟨0, _⟩, ⟨1, _⟩ => v 0
        | ⟨1, _⟩, ⟨0, _⟩ => F5Field.neg (v 0)
        | ⟨1, _⟩, ⟨1, _⟩ => v 1)
  let g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) hopfCube := fun v =>
    ⟨gCoc v, by
      funext w hw s
      rcases hopf_wt1_cases w hw with rfl | rfl
      · change cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 (gCoc v) hopfV10 rfl s = F5Field.zero
        let s' : Fin 1 → Fin 2 := s
        change cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 (gCoc v) hopfV10 rfl s' = F5Field.zero
        rw [fin1_state_eq s', hopf_d0_eval_10]
        match s' 0 with
        | ⟨0, _⟩ =>
          exact (kh_merge_0 (gCoc v hopfV00 rfl)).trans rfl
        | ⟨1, _⟩ =>
          exact (kh_merge_1 (gCoc v hopfV00 rfl)).trans (add_right_neg F5Field (v 0))
      · change cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 (gCoc v) hopfV01 rfl s = F5Field.zero
        let s' : Fin 1 → Fin 2 := s
        change cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 (gCoc v) hopfV01 rfl s' = F5Field.zero
        rw [fin1_state_eq s', hopf_d0_eval_01]
        match s' 0 with
        | ⟨0, _⟩ =>
          exact (kh_merge_0 (gCoc v hopfV00 rfl)).trans rfl
        | ⟨1, _⟩ =>
          exact (kh_merge_1 (gCoc v hopfV00 rfl)).trans (add_right_neg F5Field (v 0))⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext w hw s
    have hw00 := hopf_wt0_eq w hw
    subst hw00
    let s' : Fin 2 → Fin 2 := s
    change (g (f x)).val hopfV00 rfl s' = x.val hopfV00 rfl s'
    have hker0 : x.val hopfV00 rfl (s2 0 0) = F5Field.zero := by
      have h : cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 x.val hopfV10 rfl (s1 0) = F5Field.zero :=
        congrFun (congrFun (congrFun x.property hopfV10) rfl) (s1 0)
      rw [hopf_d0_eval_10] at h
      have hm := kh_merge_0 (x.val hopfV00 rfl)
      exact hm.symm.trans h
    have hker1 : F5Field.add (x.val hopfV00 rfl (s2 0 1)) (x.val hopfV00 rfl (s2 1 0)) = F5Field.zero := by
      have h : cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 x.val hopfV10 rfl (s1 1) = F5Field.zero :=
        congrFun (congrFun (congrFun x.property hopfV10) rfl) (s1 1)
      rw [hopf_d0_eval_10] at h
      have hm := kh_merge_1 (x.val hopfV00 rfl)
      exact hm.symm.trans h
    have h10 : x.val hopfV00 rfl (s2 1 0) = F5Field.neg (x.val hopfV00 rfl (s2 0 1)) := by
      have h2 := congrArg (fun z => F5Field.add (F5Field.neg (x.val hopfV00 rfl (s2 0 1))) z) hker1
      rw [← F5Field.add_assoc, F5Field.add_left_neg, F5Field.zero_add, add_zero] at h2
      exact h2
    rw [fin2_state_eq s']
    match s' 0, s' 1 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hker0.symm
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => exact h10.symm
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · intro v
    funext idx
    match idx with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private theorem hopf_kh_H1_eq_zero
    (a : { x : CubeCochain F5Field hopfCube 1 //
           cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 x = cubeCochainZero F5Field hopfCube 2 }) :
    Quot.mk (cubeHomRel F5Field (khFrobAlg F5Field) hopfCube 0) a =
    Quot.mk (cubeHomRel F5Field (khFrobAlg F5Field) hopfCube 0)
      ⟨cubeCochainZero F5Field hopfCube 1, by
        funext w hw s
        have hw11 := hopf_wt2_eq w hw
        subst hw11
        let s' : Fin 2 → Fin 2 := s
        change cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 (cubeCochainZero F5Field hopfCube 1) hopfV11 rfl s' = F5Field.zero
        rw [hopf_d1_eval_11, fin2_state_eq s']
        have hz : ∀ u v : Fin 2, splitMap F5Field (khFrobAlg F5Field) merge2to1 (fun _ => F5Field.zero) (s2 u v) = F5Field.zero := by
          intro u v; rw [kh_split_eval (fun _ => F5Field.zero) u v]; match u, v with
          | ⟨0,_⟩, ⟨0,_⟩ => rfl | ⟨0,_⟩, ⟨1,_⟩ => rfl | ⟨1,_⟩, ⟨0,_⟩ => rfl | ⟨1,_⟩, ⟨1,_⟩ => rfl
        change F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (fun _ => F5Field.zero) (s2 (s' 0) (s' 1)))
                           (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (fun _ => F5Field.zero) (s2 (s' 0) (s' 1)))) = F5Field.zero
        rw [hz, neg_zero, F5Field.zero_add]⟩ := by
  have heq0 : a.val hopfV01 rfl (s1 0) = a.val hopfV10 rfl (s1 0) := by
    have h : cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 a.val hopfV11 rfl (s2 0 1) = F5Field.zero :=
      congrFun (congrFun (congrFun a.property hopfV11) rfl) (s2 0 1)
    rw [hopf_d1_eval_11] at h
    have hs1 := kh_split_eval (a.val hopfV01 rfl) 0 1
    have hs2 := kh_split_eval (a.val hopfV10 rfl) 0 1
    change F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (a.val hopfV01 rfl) (s2 0 1))
                       (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (a.val hopfV10 rfl) (s2 0 1))) = F5Field.zero at h
    rw [hs1, hs2] at h
    exact (sub_eq_zero_iff F5Field _ _).mp h
  have heq1 : a.val hopfV01 rfl (s1 1) = a.val hopfV10 rfl (s1 1) := by
    have h : cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 a.val hopfV11 rfl (s2 1 1) = F5Field.zero :=
      congrFun (congrFun (congrFun a.property hopfV11) rfl) (s2 1 1)
    rw [hopf_d1_eval_11] at h
    have hs1 := kh_split_eval (a.val hopfV01 rfl) 1 1
    have hs2 := kh_split_eval (a.val hopfV10 rfl) 1 1
    change F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (a.val hopfV01 rfl) (s2 1 1))
                       (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (a.val hopfV10 rfl) (s2 1 1))) = F5Field.zero at h
    rw [hs1, hs2] at h
    exact (sub_eq_zero_iff F5Field _ _).mp h
  apply Quot.sound
  let γ : CubeCochain F5Field hopfCube 0 := fun w hw =>
    have hw00 := hopf_wt0_eq w hw
    Eq.mp (congrArg (fun u => StateSpace F5Field (hopfCube.circles u)) hw00.symm)
      (fun s : Fin 2 → Fin 2 =>
        match s 0, s 1 with
        | ⟨0, _⟩, ⟨0, _⟩ => a.val hopfV01 rfl (s1 0)
        | ⟨0, _⟩, ⟨1, _⟩ => a.val hopfV01 rfl (s1 1)
        | ⟨1, _⟩, ⟨0, _⟩ => F5Field.zero
        | ⟨1, _⟩, ⟨1, _⟩ => F5Field.zero)
  refine ⟨γ, ?_⟩
  funext w hw s
  change F5Field.add (a.val w hw s) (F5Field.neg F5Field.zero) = _
  rw [neg_zero, add_zero]
  rcases hopf_wt1_cases w hw with rfl | rfl
  · let s' : Fin 1 → Fin 2 := s
    change a.val hopfV10 rfl s' = cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 γ hopfV10 rfl s'
    rw [fin1_state_eq s', hopf_d0_eval_10]
    match s' 0 with
    | ⟨0, _⟩ =>
      have hm := kh_merge_0 (γ hopfV00 rfl)
      exact heq0.symm.trans hm.symm
    | ⟨1, _⟩ =>
      have hm := kh_merge_1 (γ hopfV00 rfl)
      change a.val hopfV10 rfl (s1 1) = mergeMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV00 rfl) (s1 1)
      rw [hm]
      change a.val hopfV10 rfl (s1 1) = F5Field.add (a.val hopfV01 rfl (s1 1)) F5Field.zero
      rw [add_zero]; exact heq1.symm
  · let s' : Fin 1 → Fin 2 := s
    change a.val hopfV01 rfl s' = cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 γ hopfV01 rfl s'
    rw [fin1_state_eq s', hopf_d0_eval_01]
    match s' 0 with
    | ⟨0, _⟩ =>
      have hm := kh_merge_0 (γ hopfV00 rfl)
      exact hm.symm
    | ⟨1, _⟩ =>
      have hm := kh_merge_1 (γ hopfV00 rfl)
      change a.val hopfV01 rfl (s1 1) = mergeMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV00 rfl) (s1 1)
      rw [hm]
      change a.val hopfV01 rfl (s1 1) = F5Field.add (a.val hopfV01 rfl (s1 1)) F5Field.zero
      rw [add_zero]

private theorem hopf_kh_H1_subsingleton (x y : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 0) :
    x = y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  exact (hopf_kh_H1_eq_zero a).trans (hopf_kh_H1_eq_zero b).symm

private theorem hopf_kh_H2 :
    ∃ (f : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1 → (Fin 2 → Fin 5))
      (g : (Fin 2 → Fin 5) → CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1),
      (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v) := by
  let f : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1 → (Fin 2 → Fin 5) :=
    Quot.lift
      (fun a idx =>
        match idx with
        | ⟨0, _⟩ => a.val hopfV11 rfl (s2 0 0)
        | ⟨1, _⟩ => F5Field.add (a.val hopfV11 rfl (s2 0 1)) (F5Field.neg (a.val hopfV11 rfl (s2 1 0))))
      (fun a b hab => by
        rcases hab with ⟨γ, hγ⟩
        funext idx
        match idx with
        | ⟨0, _⟩ =>
          have h := congrFun (congrFun (congrFun hγ hopfV11) rfl) (s2 0 0)
          change F5Field.add (a.val hopfV11 rfl (s2 0 0)) (F5Field.neg (b.val hopfV11 rfl (s2 0 0))) =
                 cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 γ hopfV11 rfl (s2 0 0) at h
          rw [hopf_d1_eval_11] at h
          have hs1 := kh_split_eval (γ hopfV01 rfl) 0 0
          have hs2 := kh_split_eval (γ hopfV10 rfl) 0 0
          change F5Field.add (a.val hopfV11 rfl (s2 0 0)) (F5Field.neg (b.val hopfV11 rfl (s2 0 0))) =
                 F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 0 0))
                             (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 0 0))) at h
          rw [hs1, hs2, neg_zero, F5Field.zero_add] at h
          exact (sub_eq_zero_iff F5Field _ _).mp h
        | ⟨1, _⟩ =>
          have h01 := congrFun (congrFun (congrFun hγ hopfV11) rfl) (s2 0 1)
          have h10 := congrFun (congrFun (congrFun hγ hopfV11) rfl) (s2 1 0)
          change F5Field.add (a.val hopfV11 rfl (s2 0 1)) (F5Field.neg (b.val hopfV11 rfl (s2 0 1))) =
                 cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 γ hopfV11 rfl (s2 0 1) at h01
          change F5Field.add (a.val hopfV11 rfl (s2 1 0)) (F5Field.neg (b.val hopfV11 rfl (s2 1 0))) =
                 cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 γ hopfV11 rfl (s2 1 0) at h10
          rw [hopf_d1_eval_11] at h01 h10
          have hs01_1 := kh_split_eval (γ hopfV01 rfl) 0 1
          have hs01_2 := kh_split_eval (γ hopfV10 rfl) 0 1
          have hs10_1 := kh_split_eval (γ hopfV01 rfl) 1 0
          have hs10_2 := kh_split_eval (γ hopfV10 rfl) 1 0
          have h01' : F5Field.add (a.val hopfV11 rfl (s2 0 1)) (F5Field.neg (b.val hopfV11 rfl (s2 0 1))) =
                      F5Field.add (γ hopfV01 rfl (s1 0)) (F5Field.neg (γ hopfV10 rfl (s1 0))) := by
            calc F5Field.add (a.val hopfV11 rfl (s2 0 1)) (F5Field.neg (b.val hopfV11 rfl (s2 0 1)))
                = F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 0 1))
                              (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 0 1))) := h01
              _ = F5Field.add (γ hopfV01 rfl (s1 0)) (F5Field.neg (γ hopfV10 rfl (s1 0))) := by rw [hs01_1, hs01_2]
          have h10' : F5Field.add (a.val hopfV11 rfl (s2 1 0)) (F5Field.neg (b.val hopfV11 rfl (s2 1 0))) =
                      F5Field.add (γ hopfV01 rfl (s1 0)) (F5Field.neg (γ hopfV10 rfl (s1 0))) := by
            calc F5Field.add (a.val hopfV11 rfl (s2 1 0)) (F5Field.neg (b.val hopfV11 rfl (s2 1 0)))
                = F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 1 0))
                              (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 1 0))) := h10
              _ = F5Field.add (γ hopfV01 rfl (s1 0)) (F5Field.neg (γ hopfV10 rfl (s1 0))) := by rw [hs10_1, hs10_2]
          have heq := h01'.trans h10'.symm
          apply (sub_eq_zero_iff F5Field _ _).mp
          dsimp only
          rw [neg_add, neg_neg]
          let A01 := a.val hopfV11 rfl (s2 0 1)
          let A10 := a.val hopfV11 rfl (s2 1 0)
          let B01 := b.val hopfV11 rfl (s2 0 1)
          let B10 := b.val hopfV11 rfl (s2 1 0)
          have hsub : F5Field.add (F5Field.add A01 (F5Field.neg B01))
                                  (F5Field.neg (F5Field.add A10 (F5Field.neg B10))) = F5Field.zero :=
            (sub_eq_zero_iff F5Field _ _).mpr heq
          rw [neg_add, neg_neg] at hsub
          calc F5Field.add (F5Field.add A01 (F5Field.neg A10)) (F5Field.add (F5Field.neg B01) B10)
              = F5Field.add A01 (F5Field.add (F5Field.neg A10) (F5Field.add (F5Field.neg B01) B10)) := F5Field.add_assoc _ _ _
            _ = F5Field.add A01 (F5Field.add (F5Field.add (F5Field.neg A10) (F5Field.neg B01)) B10) := by rw [F5Field.add_assoc]
            _ = F5Field.add A01 (F5Field.add (F5Field.add (F5Field.neg B01) (F5Field.neg A10)) B10) := by rw [F5Field.add_comm (F5Field.neg A10)]
            _ = F5Field.add A01 (F5Field.add (F5Field.neg B01) (F5Field.add (F5Field.neg A10) B10)) := by rw [F5Field.add_assoc]
            _ = F5Field.add (F5Field.add A01 (F5Field.neg B01)) (F5Field.add (F5Field.neg A10) B10) := (F5Field.add_assoc _ _ _).symm
            _ = F5Field.zero := hsub)
  let gCoc : (Fin 2 → Fin 5) → CubeCochain F5Field hopfCube 2 := fun v w hw =>
    have hw11 := hopf_wt2_eq w hw
    Eq.mp (congrArg (fun u => StateSpace F5Field (hopfCube.circles u)) hw11.symm)
      (fun s : Fin 2 → Fin 2 =>
        match s 0, s 1 with
        | ⟨0, _⟩, ⟨0, _⟩ => v 0
        | ⟨0, _⟩, ⟨1, _⟩ => v 1
        | ⟨1, _⟩, ⟨0, _⟩ => F5Field.zero
        | ⟨1, _⟩, ⟨1, _⟩ => F5Field.zero)
  let g : (Fin 2 → Fin 5) → CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1 := fun v =>
    Quot.mk _ ⟨gCoc v, by funext w hw _; exact False.elim (hopf_wt3_absurd w hw)⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with
    | _ a =>
    apply Quot.sound
    let γ : CubeCochain F5Field hopfCube 1 := fun (w : Fin 2 → Bool) _ =>
      if h01 : w 0 = false ∧ w 1 = true then
        have heq : w = hopfV01 := by
          funext i; match i with | ⟨0, _⟩ => exact h01.1 | ⟨1, _⟩ => exact h01.2
        Eq.mp (congrArg (fun u => StateSpace F5Field (hopfCube.circles u)) heq.symm)
          (fun s : Fin 1 → Fin 2 =>
            match s 0 with
            | ⟨0, _⟩ => F5Field.neg (a.val hopfV11 rfl (s2 1 0))
            | ⟨1, _⟩ => F5Field.neg (a.val hopfV11 rfl (s2 1 1)))
      else
        fun _ => F5Field.zero
    refine ⟨γ, ?_⟩
    funext w hw s
    have hw11 := hopf_wt2_eq w hw
    subst hw11
    let s' : Fin 2 → Fin 2 := s
    change F5Field.add (gCoc (f (Quot.mk _ a)) hopfV11 rfl s') (F5Field.neg (a.val hopfV11 rfl s')) =
           cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1 γ hopfV11 rfl s'
    rw [hopf_d1_eval_11, fin2_state_eq s']
    have hγ10 : γ hopfV10 rfl = fun _ => F5Field.zero := rfl
    have hγ01 : γ hopfV01 rfl = (fun s : Fin 1 → Fin 2 =>
        match s 0 with
        | ⟨0, _⟩ => F5Field.neg (a.val hopfV11 rfl (s2 1 0))
        | ⟨1, _⟩ => F5Field.neg (a.val hopfV11 rfl (s2 1 1))) := rfl
    match s' 0, s' 1 with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      have hs1 := kh_split_eval (γ hopfV01 rfl) 0 0
      have hs2 := kh_split_eval (γ hopfV10 rfl) 0 0
      change F5Field.add (a.val hopfV11 rfl (s2 0 0)) (F5Field.neg (a.val hopfV11 rfl (s2 0 0))) =
             F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 0 0))
                         (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 0 0)))
      rw [hs1, hs2, neg_zero, F5Field.zero_add]
      exact add_right_neg F5Field _
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hs1 := kh_split_eval (γ hopfV01 rfl) 0 1
      have hs2 := kh_split_eval (γ hopfV10 rfl) 0 1
      change F5Field.add (F5Field.add (a.val hopfV11 rfl (s2 0 1)) (F5Field.neg (a.val hopfV11 rfl (s2 1 0))))
                         (F5Field.neg (a.val hopfV11 rfl (s2 0 1))) =
             F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 0 1))
                         (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 0 1)))
      rw [hs1, hs2, hγ01, hγ10]
      change F5Field.add (F5Field.add (a.val hopfV11 rfl (s2 0 1)) (F5Field.neg (a.val hopfV11 rfl (s2 1 0))))
                         (F5Field.neg (a.val hopfV11 rfl (s2 0 1))) =
             F5Field.add (F5Field.neg (a.val hopfV11 rfl (s2 1 0))) (F5Field.neg F5Field.zero)
      rw [neg_zero, add_zero, F5Field.add_comm (a.val hopfV11 rfl (s2 0 1)),
          F5Field.add_assoc, add_right_neg, add_zero]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have hs1 := kh_split_eval (γ hopfV01 rfl) 1 0
      have hs2 := kh_split_eval (γ hopfV10 rfl) 1 0
      change F5Field.add F5Field.zero (F5Field.neg (a.val hopfV11 rfl (s2 1 0))) =
             F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 1 0))
                         (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 1 0)))
      rw [hs1, hs2, hγ01, hγ10]
      change F5Field.add F5Field.zero (F5Field.neg (a.val hopfV11 rfl (s2 1 0))) =
             F5Field.add (F5Field.neg (a.val hopfV11 rfl (s2 1 0))) (F5Field.neg F5Field.zero)
      rw [F5Field.zero_add, neg_zero, add_zero]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      have hs1 := kh_split_eval (γ hopfV01 rfl) 1 1
      have hs2 := kh_split_eval (γ hopfV10 rfl) 1 1
      change F5Field.add F5Field.zero (F5Field.neg (a.val hopfV11 rfl (s2 1 1))) =
             F5Field.add (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV01 rfl) (s2 1 1))
                         (F5Field.neg (splitMap F5Field (khFrobAlg F5Field) merge2to1 (γ hopfV10 rfl) (s2 1 1)))
      rw [hs1, hs2, hγ01, hγ10]
      change F5Field.add F5Field.zero (F5Field.neg (a.val hopfV11 rfl (s2 1 1))) =
             F5Field.add (F5Field.neg (a.val hopfV11 rfl (s2 1 1))) (F5Field.neg F5Field.zero)
      rw [F5Field.zero_add, neg_zero, add_zero]
  · intro v
    funext idx
    match idx with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      exact (congrArg (F5Field.add (v 1 : F5Field.Carrier)) (neg_zero F5Field)).trans
        (add_zero F5Field (v 1 : F5Field.Carrier))

/-! ## Section 6: Assembly of the Main Theorem -/

private theorem main_proof :
    (∀ k : FieldCharNe3,
      (∃ inv1 : (Fin 2 → k.Carrier) → MFH0 (krUnknotMF k),
        (∀ x, inv1 (krUnknotH0ToVec k x) = x) ∧
        (∀ v, krUnknotH0ToVec k (inv1 v) = v)) ∧
      (∀ x y : MFH1 (krUnknotMF k), x = y) ∧
      (∃ inv2 : (Fin 2 × Fin 2 → k.Carrier) → MFH0 (krTwoCircleMF k),
        (∀ x, inv2 (krTwoCircleH0ToVec k x) = x) ∧
        (∀ v, krTwoCircleH0ToVec k (inv2 v) = v)) ∧
      (∀ x y : MFH1 (krTwoCircleMF k), x = y)) ∧
    (∀ k : FieldCharNe3,
      (∀ p : Poly2 k,
        (fun idx : Fin 2 => (poly2Diag k p).val idx.val) =
        frobMulVec k (krFrobAlg k) (fun idx : Fin 2 × Fin 2 => p.val idx.1.val idx.2.val)) ∧
      (∀ p : Poly1 k,
        (fun idx : Fin 2 × Fin 2 => (poly1KRSplit k p).val idx.1.val idx.2.val) =
        frobComulVec k (krFrobAlg k) (fun idx : Fin 2 => p.val idx.val)) ∧
      IsCommFrobAlg2 k (krFrobAlg k) ∧
      IsCommFrobAlg2 k (khFrobAlg k) ∧
      Nonempty (FrobIso k (krFrobAlg k) (khFrobAlg k))) ∧
    (∀ (k : FieldCharNe3) (F1 F2 : FrobAlg2 k) (φ : FrobIso k F1 F2) (D : LinkCube),
      (∀ r α, cubeTensorMap k D φ.invMat r (cubeTensorMap k D φ.mat r α) = α) ∧
      (∀ r β, cubeTensorMap k D φ.mat r (cubeTensorMap k D φ.invMat r β) = β) ∧
      (∀ r α,
        cubeTensorMap k D φ.mat (r + 1) (cubeDiff k F1 D r α) =
        cubeDiff k F2 D r (cubeTensorMap k D φ.mat r α))) ∧
    ((∃ (f : CubeH0 F5Field (krFrobAlg F5Field) unknotCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (krFrobAlg F5Field) unknotCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∃ (f : CubeH0 F5Field (khFrobAlg F5Field) unknotCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) unknotCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∀ α : CubeCochain F5Field hopfCube 0,
        cubeDiff F5Field (krFrobAlg F5Field) hopfCube 1
          (cubeDiff F5Field (krFrobAlg F5Field) hopfCube 0 α) =
        cubeCochainZero F5Field hopfCube 2) ∧
     (∀ α : CubeCochain F5Field hopfCube 0,
        cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1
          (cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α) =
        cubeCochainZero F5Field hopfCube 2) ∧
     (∃ (f : CubeH0 F5Field (krFrobAlg F5Field) hopfCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (krFrobAlg F5Field) hopfCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∀ x y : CubeHSucc F5Field (krFrobAlg F5Field) hopfCube 0, x = y) ∧
     (∃ (f : CubeHSucc F5Field (krFrobAlg F5Field) hopfCube 1 → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeHSucc F5Field (krFrobAlg F5Field) hopfCube 1),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∃ (f : CubeH0 F5Field (khFrobAlg F5Field) hopfCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) hopfCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∀ x y : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 0, x = y) ∧
     (∃ (f : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1 → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro k
    exact ⟨⟨krUnknotH0FromVec k, krUnknotH0_left_inv k, krUnknotH0_right_inv k⟩,
           krUnknotH1_subsingleton k,
           ⟨krTwoCircleH0FromVec k, krTwoCircleH0_left_inv k, krTwoCircleH0_right_inv k⟩,
           krTwoCircleH1_subsingleton k⟩
  · -- Part 2
    intro k
    exact ⟨krMerge_matches_frobMul k,
           krSplit_matches_frobComul k,
           isCommFrob_kr k,
           isCommFrob_kh k,
           ⟨krToKhFrobIso k⟩⟩
  · -- Part 3
    intro k F1 F2 φ D
    refine ⟨fun r α => by funext v hv; exact tensorPower_left_inv k φ (D.circles v) (α v hv),
            fun r β => by funext v hv; exact tensorPower_right_inv k φ (D.circles v) (β v hv),
            cubeTensorMap_comm_diff k φ D⟩
  · -- Part 4
    let φ5 := krToKhFrobIso F5Field
    -- Unknot H^0 for KR via transport from Kh
    rcases unknot_kh_H0 with ⟨fu, gu, hgfu, hfgu⟩
    rcases cubeH0_iso_clean F5Field φ5 unknotCube with ⟨u12, u21, hu1, hu2⟩
    -- Hopf H^0, H^1, H^2 for KR via transport from Kh
    rcases hopf_kh_H0 with ⟨fh0, gh0, hgf0, hfg0⟩
    rcases cubeH0_iso_clean F5Field φ5 hopfCube with ⟨h0_12, h0_21, hh0_1, hh0_2⟩
    rcases cubeHSucc_iso_clean F5Field φ5 hopfCube 0 with ⟨h1_12, h1_21, hh1_1, _⟩
    rcases hopf_kh_H2 with ⟨fh2, gh2, hgf2, hfg2⟩
    rcases cubeHSucc_iso_clean F5Field φ5 hopfCube 1 with ⟨h2_12, h2_21, hh2_1, hh2_2⟩
    refine ⟨?_, unknot_kh_H0, ?_, hopf_kh_d1_d0, ?_, ?_, ?_, hopf_kh_H0, hopf_kh_H1_subsingleton, hopf_kh_H2⟩
    · exact ⟨fun x => fu (u12 x), fun v => u21 (gu v),
             fun x => by dsimp only; rw [hgfu, hu1], fun v => by dsimp only; rw [hu2, hfgu]⟩
    · intro α
      have h1 := cubeDiff_comm_inv F5Field φ5 hopfCube 1
        (cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 (cubeTensorMap F5Field hopfCube φ5.mat 0 α))
      rw [hopf_kh_d1_d0, cubeCochainZero_tensor] at h1
      rw [cubeDiff_comm_inv] at h1
      have hinv : cubeTensorMap F5Field hopfCube φ5.invMat 0
          (cubeTensorMap F5Field hopfCube φ5.mat 0 α) = α := by
        funext v hv; exact tensorPower_left_inv F5Field φ5 (hopfCube.circles v) (α v hv)
      rw [hinv] at h1
      exact h1.symm
    · exact ⟨fun x => fh0 (h0_12 x), fun v => h0_21 (gh0 v),
             fun x => by dsimp only; rw [hgf0, hh0_1], fun v => by dsimp only; rw [hh0_2, hfg0]⟩
    · intro x y
      have hxy := hopf_kh_H1_subsingleton (h1_12 x) (h1_12 y)
      calc x = h1_21 (h1_12 x) := (hh1_1 x).symm
        _ = h1_21 (h1_12 y) := by rw [hxy]
        _ = y := hh1_1 y
    · exact ⟨fun x => fh2 (h2_12 x), fun v => h2_21 (gh2 v),
             fun x => by dsimp only; rw [hgf2, hh2_1], fun v => by dsimp only; rw [hh2_2, hfg2]⟩

end OMA.S_mo_92307

theorem OMA.solution : type_of% @OMA.S_mo_92307.main :=
  OMA.S_mo_92307.main_proof
