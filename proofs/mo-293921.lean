import OMAStatements.S_mo_293921

open OMA.S_mo_293921

/-!
# First-Principles Proof for `mo-293921`
# (Picard Group of Quasi-Projective Varieties over a Finite Field)

Complete proof of all four parts of `OMA.S_mo_293921.main`:
1. Exact localization sequence for Weil divisor class groups of arbitrary (possibly singular)
   integral divisor systems `FreeAb(P_Z) → Cl(X') → Cl(X) → 0`.
2. Finite-generation propagation for abelian groups: quotients, full Noetherianity (subgroups),
   short exact extensions, degree-`d` alteration descent, and the master quasi-projective theorem.
3. Concrete singular projective curves over `F_p`: cuspidal cubic `y^2 z = x^3` and split nodal
   cubic `y^2 z = x^3 + x^2 z`, their normalizations, and finite generation of their Picard groups.
4. Non-finite-generation of `(Q, +)` showing the necessity of the finite ground field hypothesis.
-/

/-! ## Section 1: Abelian Group, Scalar Multiplication & Linear Combination Helpers -/

private theorem ab_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGrp) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h : A.add A.zero (A.neg A.zero) = A.add A.zero A.zero := by
    rw [ab_add_right_neg, A.zero_add]
  exact ab_add_left_cancel A h

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h : A.add (A.neg x) (A.neg (A.neg x)) = A.add (A.neg x) x := by
    rw [ab_add_right_neg, A.add_left_neg]
  exact ab_add_left_cancel A h

private theorem ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.neg (A.add x y)) =
      A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
    rw [ab_add_right_neg]
    calc A.zero = A.add A.zero A.zero := (A.zero_add A.zero).symm
      _ = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
            rw [ab_add_right_neg, ab_add_right_neg]
      _ = A.add x (A.add (A.neg x) (A.add y (A.neg y))) := A.add_assoc _ _ _
      _ = A.add x (A.add y (A.add (A.neg x) (A.neg y))) := by
            rw [← A.add_assoc (A.neg x) y, A.add_comm (A.neg x) y, A.add_assoc]
      _ = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := (A.add_assoc _ _ _).symm
  exact ab_add_left_cancel A h

private theorem ab_add_swap (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem hom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ab_add_zero]
  exact ab_add_left_cancel B h

private theorem hom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun x) (f.toFun (A.neg x)) = B.add (f.toFun x) (B.neg (f.toFun x)) := by
    rw [← f.map_add, ab_add_right_neg, hom_map_zero, ab_add_right_neg]
  exact ab_add_left_cancel B h

private theorem nsmul_zero_elem (A : AbGrp) (n : Nat) : nsmul A n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp only [nsmul]; rw [ih, A.zero_add]

private theorem nsmul_add_elem (A : AbGrp) (n : Nat) (x y : A.Carrier) :
    nsmul A n (A.add x y) = A.add (nsmul A n x) (nsmul A n y) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
      dsimp only [nsmul]
      rw [ih, ab_add_swap]

private theorem nsmul_neg_elem (A : AbGrp) (n : Nat) (x : A.Carrier) :
    nsmul A n (A.neg x) = A.neg (nsmul A n x) := by
  induction n with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
      dsimp only [nsmul]
      rw [ih, ab_neg_add]

private theorem nsmul_add_nat (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    nsmul A (m + n) x = A.add (nsmul A m x) (nsmul A n x) := by
  induction n with
  | zero => exact (ab_add_zero A _).symm
  | succ k ih =>
      rw [← Nat.add_assoc]
      dsimp only [nsmul]
      rw [ih, A.add_assoc]

private theorem nsmul_mul_nat (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    nsmul A (m * n) x = nsmul A m (nsmul A n x) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
      rw [Nat.succ_mul, nsmul_add_nat, ih]
      rfl

private theorem zsmul_zero_elem (A : AbGrp) (c : Int) : zsmul A c A.zero = A.zero := by
  cases c with
  | ofNat n => exact nsmul_zero_elem A n
  | negSucc n => dsimp only [zsmul]; rw [nsmul_zero_elem, ab_neg_zero]

private theorem zsmul_add_elem (A : AbGrp) (c : Int) (x y : A.Carrier) :
    zsmul A c (A.add x y) = A.add (zsmul A c x) (zsmul A c y) := by
  cases c with
  | ofNat n => exact nsmul_add_elem A n x y
  | negSucc n => dsimp only [zsmul]; rw [nsmul_add_elem, ab_neg_add]

private theorem zsmul_neg_elem (A : AbGrp) (c : Int) (x : A.Carrier) :
    zsmul A c (A.neg x) = A.neg (zsmul A c x) := by
  cases c with
  | ofNat n => exact nsmul_neg_elem A n x
  | negSucc n => dsimp only [zsmul]; rw [nsmul_neg_elem]

private theorem zsmul_neg_int (A : AbGrp) (c : Int) (x : A.Carrier) :
    zsmul A (-c) x = A.neg (zsmul A c x) := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => exact (ab_neg_zero A).symm
      | succ k => rfl
  | negSucc n =>
      change nsmul A (n + 1) x = A.neg (A.neg (nsmul A (n + 1) x))
      exact (ab_neg_neg A _).symm

private theorem zsmul_one (A : AbGrp) (x : A.Carrier) : zsmul A 1 x = x := by
  change A.add A.zero x = x
  exact A.zero_add x

private theorem nsmul_sub_add (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    zsmul A (Int.subNatNat m n) x = A.add (nsmul A m x) (A.neg (nsmul A n x)) := by
  unfold Int.subNatNat
  cases h : n - m with
  | zero =>
      have hle : n ≤ m := Nat.sub_eq_zero_iff_le.mp h
      have hm : (m - n) + n = m := Nat.sub_add_cancel hle
      change nsmul A (m - n) x = A.add (nsmul A m x) (A.neg (nsmul A n x))
      calc nsmul A (m - n) x
          = A.add (nsmul A (m - n) x) A.zero := (ab_add_zero A _).symm
        _ = A.add (nsmul A (m - n) x) (A.add (nsmul A n x) (A.neg (nsmul A n x))) := by
              rw [ab_add_right_neg]
        _ = A.add (A.add (nsmul A (m - n) x) (nsmul A n x)) (A.neg (nsmul A n x)) :=
              (A.add_assoc _ _ _).symm
        _ = A.add (nsmul A ((m - n) + n) x) (A.neg (nsmul A n x)) := by
              rw [nsmul_add_nat]
        _ = A.add (nsmul A m x) (A.neg (nsmul A n x)) := by rw [hm]
  | succ k =>
      have hn : m + (k + 1) = n := by omega
      change A.neg (nsmul A (k + 1) x) = A.add (nsmul A m x) (A.neg (nsmul A n x))
      calc A.neg (nsmul A (k + 1) x)
          = A.add A.zero (A.neg (nsmul A (k + 1) x)) := (A.zero_add _).symm
        _ = A.add (A.add (nsmul A m x) (A.neg (nsmul A m x))) (A.neg (nsmul A (k + 1) x)) := by
              rw [ab_add_right_neg]
        _ = A.add (nsmul A m x) (A.add (A.neg (nsmul A m x)) (A.neg (nsmul A (k + 1) x))) :=
              A.add_assoc _ _ _
        _ = A.add (nsmul A m x) (A.neg (nsmul A (m + (k + 1)) x)) := by
              rw [nsmul_add_nat A m (k + 1) x, ab_neg_add]
        _ = A.add (nsmul A m x) (A.neg (nsmul A n x)) := by rw [hn]

private theorem zsmul_add_int (A : AbGrp) (c d : Int) (x : A.Carrier) :
    zsmul A (c + d) x = A.add (zsmul A c x) (zsmul A d x) := by
  cases c with
  | ofNat m =>
      cases d with
      | ofNat n => exact nsmul_add_nat A m n x
      | negSucc n =>
          change zsmul A (Int.subNatNat m (n + 1)) x =
            A.add (nsmul A m x) (A.neg (nsmul A (n + 1) x))
          exact nsmul_sub_add A m (n + 1) x
  | negSucc m =>
      cases d with
      | ofNat n =>
          change zsmul A (Int.subNatNat n (m + 1)) x =
            A.add (A.neg (nsmul A (m + 1) x)) (nsmul A n x)
          rw [A.add_comm]
          exact nsmul_sub_add A n (m + 1) x
      | negSucc n =>
          change A.neg (nsmul A (m + n + 2) x) =
            A.add (A.neg (nsmul A (m + 1) x)) (A.neg (nsmul A (n + 1) x))
          have h1 : m + n + 2 = (m + 1) + (n + 1) := by omega
          rw [h1, nsmul_add_nat, ab_neg_add]

private theorem zsmul_mul_int (A : AbGrp) (c d : Int) (x : A.Carrier) :
    zsmul A (c * d) x = zsmul A c (zsmul A d x) := by
  cases c with
  | ofNat m =>
      cases d with
      | ofNat n => exact nsmul_mul_nat A m n x
      | negSucc n =>
          change zsmul A (-(Int.ofNat (m * (n + 1)))) x = nsmul A m (A.neg (nsmul A (n + 1) x))
          rw [zsmul_neg_int, nsmul_neg_elem]
          exact congrArg A.neg (nsmul_mul_nat A m (n + 1) x)
  | negSucc m =>
      cases d with
      | ofNat n =>
          change zsmul A (-(Int.ofNat ((m + 1) * n))) x = A.neg (nsmul A (m + 1) (nsmul A n x))
          rw [zsmul_neg_int]
          exact congrArg A.neg (nsmul_mul_nat A (m + 1) n x)
      | negSucc n =>
          change nsmul A ((m + 1) * (n + 1)) x = A.neg (nsmul A (m + 1) (A.neg (nsmul A (n + 1) x)))
          rw [nsmul_neg_elem, ab_neg_neg]
          exact nsmul_mul_nat A (m + 1) (n + 1) x

private theorem hom_map_nsmul {A B : AbGrp} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (nsmul A n x) = nsmul B n (f.toFun x) := by
  induction n with
  | zero => exact hom_map_zero f
  | succ k ih => dsimp only [nsmul]; rw [f.map_add, ih]

private theorem hom_map_zsmul {A B : AbGrp} (f : AbHom A B) (c : Int) (x : A.Carrier) :
    f.toFun (zsmul A c x) = zsmul B c (f.toFun x) := by
  cases c with
  | ofNat n => exact hom_map_nsmul f n x
  | negSucc n => dsimp only [zsmul]; rw [hom_map_neg, hom_map_nsmul]

private theorem hom_map_linComb {A B : AbGrp} (f : AbHom A B)
    (gs : List A.Carrier) (cs : List Int) :
    f.toFun (linComb A gs cs) = linComb B (gs.map f.toFun) cs := by
  induction gs generalizing cs with
  | nil => exact hom_map_zero f
  | cons g gs ih =>
      cases cs with
      | nil => exact hom_map_zero f
      | cons c cs =>
          dsimp only [List.map, linComb]
          rw [f.map_add, hom_map_zsmul, ih]

private def zipAdd : List Int → List Int → List Int
  | [], cs => cs
  | cs, [] => cs
  | a :: as, b :: bs => (a + b) :: zipAdd as bs

private theorem linComb_zipAdd (A : AbGrp) (gs : List A.Carrier) (cs1 cs2 : List Int) :
    A.add (linComb A gs cs1) (linComb A gs cs2) = linComb A gs (zipAdd cs1 cs2) := by
  induction gs generalizing cs1 cs2 with
  | nil => exact A.zero_add A.zero
  | cons g gs ih =>
      cases cs1 with
      | nil => exact A.zero_add _
      | cons a as =>
          cases cs2 with
          | nil => exact ab_add_zero A _
          | cons b bs =>
              dsimp only [zipAdd, linComb]
              rw [ab_add_swap, ← zsmul_add_int, ih]

private theorem linComb_nil_right (A : AbGrp) (gs : List A.Carrier) :
    linComb A gs [] = A.zero := by
  cases gs <;> rfl

private theorem linComb_neg (A : AbGrp) (gs : List A.Carrier) (cs : List Int) :
    A.neg (linComb A gs cs) = linComb A gs (cs.map Int.neg) := by
  induction gs generalizing cs with
  | nil => exact ab_neg_zero A
  | cons g gs ih =>
      cases cs with
      | nil => exact ab_neg_zero A
      | cons c cs =>
          dsimp only [List.map, linComb]
          rw [ab_neg_add, ← zsmul_neg_int, ih]
          rfl

private theorem linComb_scale (A : AbGrp) (k : Int) (gs : List A.Carrier) (cs : List Int) :
    zsmul A k (linComb A gs cs) = linComb A gs (cs.map (k * ·)) := by
  induction gs generalizing cs with
  | nil => exact zsmul_zero_elem A k
  | cons g gs ih =>
      cases cs with
      | nil => exact zsmul_zero_elem A k
      | cons c cs =>
          dsimp only [List.map, linComb]
          rw [zsmul_add_elem, ← zsmul_mul_int, ih]

private def padLen : Nat → List Int → List Int
  | 0, _ => []
  | n + 1, [] => 0 :: padLen n []
  | n + 1, c :: cs => c :: padLen n cs

private theorem linComb_append (A : AbGrp) (gs1 gs2 : List A.Carrier) (cs1 cs2 : List Int) :
    linComb A (gs1 ++ gs2) (padLen gs1.length cs1 ++ cs2) =
      A.add (linComb A gs1 cs1) (linComb A gs2 cs2) := by
  induction gs1 generalizing cs1 with
  | nil =>
      dsimp only [List.length, padLen, List.nil_append, linComb]
      exact (A.zero_add _).symm
  | cons g gs ih =>
      cases cs1 with
      | nil =>
          dsimp only [List.length, padLen, List.cons_append, linComb]
          rw [ih [], linComb_nil_right]
          exact A.zero_add _
      | cons c cs =>
          dsimp only [List.length, padLen, List.cons_append, linComb]
          rw [ih cs, A.add_assoc]

private theorem mem_list_linComb (A : AbGrp) (gs : List A.Carrier) (x : A.Carrier) (hx : x ∈ gs) :
    ∃ cs : List Int, x = linComb A gs cs := by
  induction gs with
  | nil => cases hx
  | cons g gs ih =>
      cases hx with
      | head =>
          refine ⟨[1], ?_⟩
          dsimp only [linComb]
          rw [zsmul_one, linComb_nil_right, ab_add_zero]
      | tail _ hmem =>
          rcases ih hmem with ⟨cs, hcs⟩
          refine ⟨0 :: cs, ?_⟩
          dsimp only [linComb]
          change x = A.add A.zero (linComb A gs cs)
          rw [A.zero_add, hcs]

/-! ## Section 2: Part 1 — Exact Localization Sequence for Weil Divisor Class Groups -/

private def freeAbZero (P : Type 0) : FreeAb P where
  coeff _ := 0
  supp := []
  vanish _ _ := rfl

private def freeAbAdd {P : Type 0} (d1 d2 : FreeAb P) : FreeAb P where
  coeff p := d1.coeff p + d2.coeff p
  supp := d1.supp ++ d2.supp
  vanish p hp := by
    have h1 : p ∉ d1.supp := fun h => hp (List.mem_append_left d2.supp h)
    have h2 : p ∉ d2.supp := fun h => hp (List.mem_append_right d1.supp h)
    rw [d1.vanish p h1, d2.vanish p h2]
    rfl

private def freeAbNeg {P : Type 0} (d : FreeAb P) : FreeAb P where
  coeff p := -d.coeff p
  supp := d.supp
  vanish p hp := by
    rw [d.vanish p hp]
    rfl

private theorem linEquiv_refl (D : DivisorSystem) (d : FreeAb D.Prime) :
    LinearlyEquiv D d d :=
  ⟨D.funOne, fun p => by rw [D.divRat_one, Int.sub_self]⟩

private theorem linEquiv_symm (D : DivisorSystem) {d1 d2 : FreeAb D.Prime}
    (h : LinearlyEquiv D d1 d2) : LinearlyEquiv D d2 d1 := by
  rcases h with ⟨f, hf⟩
  refine ⟨D.funInv f, fun p => ?_⟩
  rw [D.divRat_inv, ← hf p]
  omega

private theorem linEquiv_trans (D : DivisorSystem) {d1 d2 d3 : FreeAb D.Prime}
    (h1 : LinearlyEquiv D d1 d2) (h2 : LinearlyEquiv D d2 d3) :
    LinearlyEquiv D d1 d3 := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  refine ⟨D.funMul f g, fun p => ?_⟩
  rw [D.divRat_mul, ← hf p, ← hg p]
  omega

private theorem linEquiv_of_coeff_eq (D : DivisorSystem) {d1 d2 : FreeAb D.Prime}
    (h : ∀ p, d1.coeff p = d2.coeff p) : LinearlyEquiv D d1 d2 :=
  ⟨D.funOne, fun p => by rw [D.divRat_one, h p, Int.sub_self]⟩

private theorem linEquiv_add (D : DivisorSystem) {a1 a2 b1 b2 : FreeAb D.Prime}
    (ha : LinearlyEquiv D a1 a2) (hb : LinearlyEquiv D b1 b2) :
    LinearlyEquiv D (freeAbAdd a1 b1) (freeAbAdd a2 b2) := by
  rcases ha with ⟨f, hf⟩
  rcases hb with ⟨g, hg⟩
  refine ⟨D.funMul f g, fun p => ?_⟩
  dsimp only [freeAbAdd]
  rw [D.divRat_mul, ← hf p, ← hg p]
  omega

private theorem linEquiv_neg (D : DivisorSystem) {a1 a2 : FreeAb D.Prime}
    (ha : LinearlyEquiv D a1 a2) :
    LinearlyEquiv D (freeAbNeg a1) (freeAbNeg a2) := by
  rcases ha with ⟨f, hf⟩
  refine ⟨D.funInv f, fun p => ?_⟩
  dsimp only [freeAbNeg]
  rw [D.divRat_inv, ← hf p]
  omega

private theorem quot_mk_eq_iff (D : DivisorSystem) (d1 d2 : FreeAb D.Prime) :
    Quot.mk (LinearlyEquiv D) d1 = Quot.mk (LinearlyEquiv D) d2 ↔ LinearlyEquiv D d1 d2 := by
  constructor
  · intro heq
    let P : ClassGrp D → Prop :=
      Quot.lift (fun x => LinearlyEquiv D d1 x) (fun a b hab =>
        propext ⟨fun h => linEquiv_trans D h hab, fun h => linEquiv_trans D h (linEquiv_symm D hab)⟩)
    have h1 : P (Quot.mk (LinearlyEquiv D) d1) := linEquiv_refl D d1
    rw [heq] at h1
    exact h1
  · exact Quot.sound

private def clAbGrp (D : DivisorSystem) : AbGrp where
  Carrier := ClassGrp D
  zero := Quot.mk (LinearlyEquiv D) (freeAbZero D.Prime)
  add :=
    Quot.lift (fun a =>
      Quot.lift (fun b => Quot.mk (LinearlyEquiv D) (freeAbAdd a b))
        (fun _ _ hb => Quot.sound (linEquiv_add D (linEquiv_refl D a) hb)))
      (fun _ _ ha => by
        funext q
        induction q using Quot.ind with
        | _ b => exact Quot.sound (linEquiv_add D ha (linEquiv_refl D b)))
  neg :=
    Quot.lift (fun a => Quot.mk (LinearlyEquiv D) (freeAbNeg a))
      (fun _ _ ha => Quot.sound (linEquiv_neg D ha))
  add_assoc x y z := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          apply linEquiv_of_coeff_eq
          intro p; dsimp only [freeAbAdd]; omega
  zero_add x := by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      apply linEquiv_of_coeff_eq
      intro p; dsimp only [freeAbAdd, freeAbZero]; omega
  add_comm x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        apply Quot.sound
        apply linEquiv_of_coeff_eq
        intro p; dsimp only [freeAbAdd]; omega
  add_left_neg x := by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      apply linEquiv_of_coeff_eq
      intro p; dsimp only [freeAbAdd, freeAbNeg, freeAbZero]; omega

private def jPullHom (D : DivisorSystem) (inOpen : D.Prime → Bool) :
    AbHom (clAbGrp D) (clAbGrp (restrictOpen D inOpen)) where
  toFun :=
    Quot.lift (fun d => Quot.mk (LinearlyEquiv (restrictOpen D inOpen)) (pullOpen D inOpen d))
      (fun _ _ h => by
        apply Quot.sound
        rcases h with ⟨f, hf⟩
        exact ⟨f, fun p => hf p.val⟩)
  map_add x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        apply Quot.sound
        apply linEquiv_of_coeff_eq
        intro p; rfl

private theorem part2a_quotient_fg (A B : AbGrp) (f : AbHom A B)
    (hsurj : ∀ b, ∃ a, f.toFun a = b) (hA : IsFinitelyGenerated A) :
    IsFinitelyGenerated B := by
  rcases hA with ⟨gens, hgens⟩
  refine ⟨gens.map f.toFun, fun b => ?_⟩
  rcases hsurj b with ⟨a, rfl⟩
  rcases hgens a with ⟨cs, hcs⟩
  refine ⟨cs, ?_⟩
  rw [← hom_map_linComb, ← hcs]

private theorem part1_localization (D : DivisorSystem) (inOpen : D.Prime → Bool) :
    ∃ (clX' clX : AbGrp) (jPull : AbHom clX' clX)
      (hX' : clX'.Carrier = ClassGrp D)
      (hX : clX.Carrier = ClassGrp (restrictOpen D inOpen)),
      (∀ d : FreeAb D.Prime,
        jPull.toFun (cast hX'.symm (Quot.mk _ d)) =
          cast hX.symm (Quot.mk _ (pullOpen D inOpen d))) ∧
      (∀ c : clX.Carrier, ∃ c' : clX'.Carrier, jPull.toFun c' = c) ∧
      (∀ c' : clX'.Carrier,
        jPull.toFun c' = clX.zero ↔
          ∃ z : FreeAb { p : D.Prime // inOpen p = false },
            cast hX'.symm (Quot.mk _ (pushClosed D inOpen z)) = c') ∧
      (IsFinitelyGenerated clX' → IsFinitelyGenerated clX) := by
  refine ⟨clAbGrp D, clAbGrp (restrictOpen D inOpen), jPullHom D inOpen, rfl, rfl,
    fun _ => rfl, ?_, ?_, ?_⟩
  · -- Surjectivity of jPullHom
    intro c
    induction c using Quot.ind with
    | _ w =>
    let extW : FreeAb D.Prime :=
      { coeff := fun p => if h : inOpen p = true then w.coeff ⟨p, h⟩ else 0
        supp := w.supp.map Subtype.val
        vanish := fun p hp => by
          by_cases h : inOpen p = true
          · rw [dif_pos h]
            apply w.vanish ⟨p, h⟩
            intro hmem
            exact hp (List.mem_map.mpr ⟨⟨p, h⟩, hmem, rfl⟩)
          · rw [dif_neg h] }
    refine ⟨Quot.mk (LinearlyEquiv D) extW, ?_⟩
    apply Quot.sound
    apply linEquiv_of_coeff_eq
    intro p
    dsimp only [pullOpen, extW]
    rw [dif_pos p.property]
    rfl
  · -- Exactness: ker(jPull) = im(pushClosed)
    intro c'
    induction c' using Quot.ind with
    | _ d =>
    constructor
    · intro hker
      have heq : LinearlyEquiv (restrictOpen D inOpen)
          (pullOpen D inOpen d) (freeAbZero { p : D.Prime // inOpen p = true }) :=
        (quot_mk_eq_iff (restrictOpen D inOpen) _ _).mp hker
      rcases heq with ⟨f0, hf⟩
      let f : D.RatFun := f0
      let z : FreeAb { p : D.Prime // inOpen p = false } :=
        { coeff := fun p => d.coeff p.val - (D.divRat f).coeff p.val
          supp := (d.supp ++ (D.divRat f).supp).filterMap
            (fun p => if h : inOpen p = false then some ⟨p, h⟩ else none)
          vanish := fun p hp => by
            have hd0 : d.coeff p.val = 0 := by
              apply d.vanish p.val
              intro hmem
              apply hp
              exact List.mem_filterMap.mpr
                ⟨p.val, List.mem_append_left _ hmem, by simp [p.property]⟩
            have hf0 : (D.divRat f).coeff p.val = 0 := by
              apply (D.divRat f).vanish p.val
              intro hmem
              apply hp
              exact List.mem_filterMap.mpr
                ⟨p.val, List.mem_append_right _ hmem, by simp [p.property]⟩
            rw [hd0, hf0]
            rfl }
      refine ⟨z, ?_⟩
      apply Quot.sound
      refine ⟨D.funInv f, fun p => ?_⟩
      rw [D.divRat_inv]
      dsimp only [pushClosed, z]
      cases hb : inOpen p with
      | false =>
          rw [dif_pos rfl]
          omega
      | true =>
          rw [dif_neg (by decide)]
          have hfp : d.coeff p - 0 = (D.divRat f).coeff p := hf ⟨p, hb⟩
          omega
    · rintro ⟨z, hz⟩
      rw [← hz]
      apply Quot.sound
      apply linEquiv_of_coeff_eq
      intro p
      dsimp only [pullOpen, pushClosed, freeAbZero]
      have hne : ¬ inOpen p.val = false := by rw [p.property]; decide
      rw [dif_neg hne]
  · -- Finite generation descent
    intro hfg
    apply part2a_quotient_fg (clAbGrp D) (clAbGrp (restrictOpen D inOpen)) (jPullHom D inOpen)
    · intro c
      induction c using Quot.ind with
      | _ w =>
      let extW : FreeAb D.Prime :=
        { coeff := fun p => if h : inOpen p = true then w.coeff ⟨p, h⟩ else 0
          supp := w.supp.map Subtype.val
          vanish := fun p hp => by
            by_cases h : inOpen p = true
            · rw [dif_pos h]
              apply w.vanish ⟨p, h⟩
              intro hmem
              exact hp (List.mem_map.mpr ⟨⟨p, h⟩, hmem, rfl⟩)
            · rw [dif_neg h] }
      refine ⟨Quot.mk (LinearlyEquiv D) extW, ?_⟩
      apply Quot.sound
      apply linEquiv_of_coeff_eq
      intro p
      dsimp only [pullOpen, extW]
      rw [dif_pos p.property]
      rfl
    · exact hfg

/-! ## Section 3: Part 2 — Noetherianity, Extensions, Alteration Descent & Master Theorem -/

private theorem nat_exists_min {P : Nat → Prop} (hex : ∃ n : Nat, P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, k < m → ¬ P k := by
  rcases hex with ⟨n, hn⟩
  suffices h : ∀ N : Nat, ∀ k : Nat, k ≤ N → P k → ∃ m : Nat, P m ∧ ∀ j : Nat, j < m → ¬ P j from
    h n n (Nat.le_refl n) hn
  intro N
  induction N with
  | zero =>
      intro k hk hpk
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨0, hpk, fun j hj => by omega⟩
  | succ N ih =>
      intro k hk hpk
      by_cases hexle : ∃ t : Nat, t ≤ N ∧ P t
      · rcases hexle with ⟨t, ht, hpt⟩
        exact ih t ht hpt
      · refine ⟨N + 1, ?_, fun j hj hjp => hexle ⟨j, by omega, hjp⟩⟩
        have hkeq : k = N + 1 := by
          by_cases hle : k ≤ N
          · exact absurd ⟨k, hle, hpk⟩ hexle
          · omega
        subst hkeq
        exact hpk

private theorem subgroup_linComb_val {A : AbGrp} (S : AbSubgroup A)
    (sgens : List S.toAbGrp.Carrier) (cs : List Int) :
    (linComb S.toAbGrp sgens cs).val = linComb A (sgens.map Subtype.val) cs := by
  let incl : AbHom S.toAbGrp A := { toFun := Subtype.val, map_add := fun _ _ => rfl }
  exact hom_map_linComb incl sgens cs

private theorem fg_subgroup_aux (A : AbGrp) (gens : List A.Carrier) :
    ∀ (S : AbSubgroup A),
      (∀ x : A.Carrier, S.mem x → ∃ cs : List Int, x = linComb A gens cs) →
      IsFinitelyGenerated S.toAbGrp := by
  induction gens with
  | nil =>
      intro S hgen
      refine ⟨[], fun x => ⟨[], ?_⟩⟩
      rcases hgen x.val x.property with ⟨cs, hcs⟩
      apply Subtype.ext
      exact hcs
  | cons g gs ih =>
      intro S hgen
      let P : Nat → Prop :=
        fun n => 0 < n ∧ ∃ cs : List Int, S.mem (A.add (zsmul A (Int.ofNat n) g) (linComb A gs cs))
      by_cases hex : ∃ n : Nat, P n
      · rcases nat_exists_min hex with ⟨d, ⟨hd_pos, hcs0⟩, hmin⟩
        have hcs0' := Classical.choose_spec hcs0
        let cs0 : List Int := Classical.choose hcs0
        let y0 : A.Carrier := A.add (zsmul A (Int.ofNat d) g) (linComb A gs cs0)
        have hy0 : S.mem y0 := hcs0'
        let S' : AbSubgroup A :=
          { mem := fun x => S.mem x ∧ ∃ cs : List Int, x = linComb A gs cs
            zero_mem := ⟨S.zero_mem, ⟨[], (linComb_nil_right A gs).symm⟩⟩
            add_mem := fun {x y} hx hy =>
              ⟨S.add_mem hx.1 hy.1, by
                rcases hx.2 with ⟨cs1, h1⟩
                rcases hy.2 with ⟨cs2, h2⟩
                exact ⟨zipAdd cs1 cs2, by rw [h1, h2, linComb_zipAdd]⟩⟩
            neg_mem := fun {x} hx =>
              ⟨S.neg_mem hx.1, by
                rcases hx.2 with ⟨cs1, h1⟩
                exact ⟨cs1.map Int.neg, by rw [h1, linComb_neg]⟩⟩ }
        have hS'fg : IsFinitelyGenerated S'.toAbGrp :=
          ih S' (fun _ hx => hx.2)
        rcases hS'fg with ⟨sgens', hsgens'⟩
        let sgensTail : List S.toAbGrp.Carrier := sgens'.map (fun u => ⟨u.val, u.property.1⟩)
        refine ⟨⟨y0, hy0⟩ :: sgensTail, fun x => ?_⟩
        rcases hgen x.val x.property with ⟨cs, hcs⟩
        cases cs with
        | nil =>
            have hx0 : x.val = A.zero := hcs
            refine ⟨[], Subtype.ext hx0⟩
        | cons c cst =>
            let dI : Int := (d : Int)
            let q : Int := c / dI
            let r : Int := c % dI
            have hdI_pos : (0 : Int) < dI := by omega
            have hdiv : dI * q + r = c := Int.mul_ediv_add_emod c dI
            have hr_nonneg : 0 ≤ r := Int.emod_nonneg c (by omega)
            have hr_lt : r < dI := Int.emod_lt_of_pos c hdI_pos
            let xRem : A.Carrier := A.add x.val (A.neg (zsmul A q y0))
            let y0S : S.toAbGrp.Carrier := ⟨y0, hy0⟩
            let inclS : AbHom S.toAbGrp A := { toFun := Subtype.val, map_add := fun _ _ => rfl }
            have hqy0_val : (zsmul S.toAbGrp q y0S).val = zsmul A q y0 :=
              hom_map_zsmul inclS q y0S
            have hqy0_mem : S.mem (zsmul A q y0) := by
              rw [← hqy0_val]
              exact (zsmul S.toAbGrp q y0S).property
            have hxRem_mem : S.mem xRem := S.add_mem x.property (S.neg_mem hqy0_mem)
            have hxRem_eq :
                xRem = A.add (zsmul A r g)
                  (linComb A gs (zipAdd cst ((cs0.map (q * ·)).map Int.neg))) := by
              dsimp only [xRem, y0]
              rw [hcs]
              dsimp only [linComb]
              rw [zsmul_add_elem, ← zsmul_mul_int, linComb_scale, ab_neg_add,
                  ← zsmul_neg_int, linComb_neg, ab_add_swap, ← zsmul_add_int, linComb_zipAdd]
              have hc_eq : c + -(q * Int.ofNat d) = r := by
                have hcomm : q * dI = dI * q := Int.mul_comm q dI
                change c + -(q * dI) = r
                omega
              rw [hc_eq]
            have hr0 : r = 0 := by
              by_cases hr_zero : r = 0
              · exact hr_zero
              · exfalso
                let rn : Nat := r.toNat
                have hrn_eq : (rn : Int) = r := Int.toNat_of_nonneg hr_nonneg
                have hrn_pos : 0 < rn := by omega
                have hrn_lt : rn < d := by omega
                have hPrn : P rn := by
                  refine ⟨hrn_pos, zipAdd cst ((cs0.map (q * ·)).map Int.neg), ?_⟩
                  change S.mem (A.add (zsmul A (rn : Int) g)
                    (linComb A gs (zipAdd cst ((cs0.map (q * ·)).map Int.neg))))
                  rw [hrn_eq, ← hxRem_eq]
                  exact hxRem_mem
                exact hmin rn hrn_lt hPrn
            have hxRem_S' : S'.mem xRem := by
              refine ⟨hxRem_mem, zipAdd cst ((cs0.map (q * ·)).map Int.neg), ?_⟩
              rw [hxRem_eq, hr0]
              exact A.zero_add _
            rcases hsgens' ⟨xRem, hxRem_S'⟩ with ⟨csTail, hcsTail⟩
            refine ⟨q :: csTail, ?_⟩
            apply Subtype.ext
            dsimp only [linComb]
            have htail_val : (linComb S.toAbGrp sgensTail csTail).val = xRem := by
              have h1 := subgroup_linComb_val S sgensTail csTail
              have h2 := subgroup_linComb_val S' sgens' csTail
              have hmap_aux : ∀ l : List S'.toAbGrp.Carrier,
                  (l.map (fun u : S'.toAbGrp.Carrier => (⟨u.val, u.property.1⟩ : S.toAbGrp.Carrier))).map Subtype.val =
                  l.map Subtype.val := by
                intro l
                induction l with
                | nil => rfl
                | cons u us ihu =>
                    dsimp only [List.map]
                    rw [ihu]
              have hmap : sgensTail.map Subtype.val = sgens'.map Subtype.val := hmap_aux sgens'
              rw [h1, hmap, ← h2, ← hcsTail]
            change x.val = A.add (zsmul S.toAbGrp q y0S).val (linComb S.toAbGrp sgensTail csTail).val
            rw [hqy0_val, htail_val]
            dsimp only [xRem]
            rw [A.add_comm (zsmul A q y0), A.add_assoc, A.add_left_neg, ab_add_zero]
      · -- No element of S has nonzero g-coefficient
        apply ih S
        intro x hx
        rcases hgen x hx with ⟨cs, hcs⟩
        cases cs with
        | nil => exact ⟨[], by rw [linComb_nil_right] at hcs ⊢; exact hcs⟩
        | cons c cst =>
            have hc0 : c = 0 := by
              cases c with
              | ofNat n =>
                  cases n with
                  | zero => rfl
                  | succ k =>
                      exfalso
                      apply hex
                      refine ⟨k + 1, Nat.succ_pos k, cst, ?_⟩
                      dsimp only [linComb] at hcs
                      rw [← hcs]
                      exact hx
              | negSucc k =>
                  exfalso
                  apply hex
                  refine ⟨k + 1, Nat.succ_pos k, cst.map Int.neg, ?_⟩
                  have hneg : A.neg x = A.add (zsmul A (Int.ofNat (k + 1)) g)
                      (linComb A gs (cst.map Int.neg)) := by
                    rw [hcs]
                    dsimp only [linComb]
                    rw [ab_neg_add, ← zsmul_neg_int, linComb_neg]
                    rfl
                  rw [← hneg]
                  exact S.neg_mem hx
            rw [hc0] at hcs
            refine ⟨cst, ?_⟩
            rw [hcs]
            dsimp only [linComb]
            exact A.zero_add _

private theorem part2b_subgroup_fg (A : AbGrp) (S : AbSubgroup A)
    (hA : IsFinitelyGenerated A) : IsFinitelyGenerated S.toAbGrp := by
  rcases hA with ⟨gens, hgens⟩
  exact fg_subgroup_aux A gens S (fun x _ => hgens x)

private theorem part2c_extension_fg (K E Q : AbGrp) (i : AbHom K E) (p : AbHom E Q)
    (hex : IsShortExact i p) (hK : IsFinitelyGenerated K) (hQ : IsFinitelyGenerated Q) :
    IsFinitelyGenerated E := by
  rcases hK with ⟨gensK, hgensK⟩
  rcases hQ with ⟨gensQ, hgensQ⟩
  have hlift : ∀ l : List Q.Carrier, ∃ l' : List E.Carrier, l'.map p.toFun = l := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons q qs ih =>
        rcases hex.2.1 q with ⟨e, he⟩
        rcases ih with ⟨l', hl'⟩
        exact ⟨e :: l', by dsimp only [List.map]; rw [he, hl']⟩
  rcases hlift gensQ with ⟨liftedQ, hliftedQ⟩
  refine ⟨gensK.map i.toFun ++ liftedQ, fun e => ?_⟩
  rcases hgensQ (p.toFun e) with ⟨csQ, hcsQ⟩
  let eLift : E.Carrier := linComb E liftedQ csQ
  let eDiff : E.Carrier := E.add e (E.neg eLift)
  have hpDiff : p.toFun eDiff = Q.zero := by
    dsimp only [eDiff, eLift]
    rw [p.map_add, hom_map_neg, hom_map_linComb, hliftedQ, ← hcsQ, ab_add_right_neg]
  rcases (hex.2.2 eDiff).mp hpDiff with ⟨k, hk⟩
  rcases hgensK k with ⟨csK, hcsK⟩
  refine ⟨padLen (gensK.map i.toFun).length csK ++ csQ, ?_⟩
  rw [linComb_append, ← hom_map_linComb, ← hcsK, hk]
  dsimp only [eDiff, eLift]
  rw [E.add_assoc, E.add_left_neg, ab_add_zero]

private theorem part2d_alteration_descent (A B : AbGrp) (fPull : AbHom A B) (fPush : AbHom B A)
    (d : Nat) (hd : 0 < d)
    (hcomp : ∀ a : A.Carrier, fPush.toFun (fPull.toFun a) = zsmul A (Int.ofNat d) a)
    (hB : IsFinitelyGenerated B)
    (hTor : ∀ (T : AbSubgroup A), (∀ a, T.mem a ↔ zsmul A (Int.ofNat d) a = A.zero) →
      IsFinitelyGenerated T.toAbGrp) :
    IsFinitelyGenerated A := by
  let _ := hd
  let ImPush : AbSubgroup A :=
    { mem := fun x => ∃ b : B.Carrier, fPush.toFun b = x
      zero_mem := ⟨B.zero, hom_map_zero fPush⟩
      add_mem := fun ⟨b1, h1⟩ ⟨b2, h2⟩ => ⟨B.add b1 b2, by rw [fPush.map_add, h1, h2]⟩
      neg_mem := fun ⟨b, hb⟩ => ⟨B.neg b, by rw [hom_map_neg, hb]⟩ }
  let fPushToIm : AbHom B ImPush.toAbGrp :=
    { toFun := fun b => ⟨fPush.toFun b, ⟨b, rfl⟩⟩
      map_add := fun b1 b2 => Subtype.ext (fPush.map_add b1 b2) }
  have hImPushFG : IsFinitelyGenerated ImPush.toAbGrp :=
    part2a_quotient_fg B ImPush.toAbGrp fPushToIm (fun ⟨_, ⟨b, hb⟩⟩ => ⟨b, Subtype.ext hb⟩) hB
  let dImInPush : AbSubgroup ImPush.toAbGrp :=
    { mem := fun x => ∃ a : A.Carrier, zsmul A (Int.ofNat d) a = x.val
      zero_mem := ⟨A.zero, zsmul_zero_elem A (Int.ofNat d)⟩
      add_mem := fun ⟨a1, h1⟩ ⟨a2, h2⟩ =>
        ⟨A.add a1 a2, by rw [zsmul_add_elem, h1, h2]; rfl⟩
      neg_mem := fun ⟨a, ha⟩ => ⟨A.neg a, by rw [zsmul_neg_elem, ha]; rfl⟩ }
  have hdImFG : IsFinitelyGenerated dImInPush.toAbGrp :=
    part2b_subgroup_fg ImPush.toAbGrp dImInPush hImPushFG
  let Tor : AbSubgroup A :=
    { mem := fun a => zsmul A (Int.ofNat d) a = A.zero
      zero_mem := zsmul_zero_elem A (Int.ofNat d)
      add_mem := fun h1 h2 => by rw [zsmul_add_elem, h1, h2, A.zero_add]
      neg_mem := fun h1 => by rw [zsmul_neg_elem, h1, ab_neg_zero] }
  have hTorFG : IsFinitelyGenerated Tor.toAbGrp := hTor Tor (fun _ => Iff.rfl)
  let iTor : AbHom Tor.toAbGrp A :=
    { toFun := Subtype.val
      map_add := fun _ _ => rfl }
  let pMulD : AbHom A dImInPush.toAbGrp :=
    { toFun := fun a =>
        ⟨⟨zsmul A (Int.ofNat d) a, ⟨fPull.toFun a, hcomp a⟩⟩, ⟨a, rfl⟩⟩
      map_add := fun a1 a2 => Subtype.ext (Subtype.ext (zsmul_add_elem A (Int.ofNat d) a1 a2)) }
  have hEx : IsShortExact iTor pMulD := by
    refine ⟨fun x y h => Subtype.ext h, ?_, ?_⟩
    · rintro ⟨⟨x, _⟩, ⟨a, ha⟩⟩
      exact ⟨a, Subtype.ext (Subtype.ext ha)⟩
    · intro a
      constructor
      · intro h0
        have hz : zsmul A (Int.ofNat d) a = A.zero := congrArg (fun t => t.val.val) h0
        exact ⟨⟨a, hz⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        exact Subtype.ext (Subtype.ext hk)
  exact part2c_extension_fg Tor.toAbGrp A dImInPush.toAbGrp iTor pMulD hEx hTorFG hdImFG

private theorem part2e_master_quasiprojective
    (Pic0 PicTilde NS ClX' ClX : AbGrp)
    (i0 : AbHom Pic0 PicTilde) (pNS : AbHom PicTilde NS)
    (fPull : AbHom ClX' PicTilde) (fPush : AbHom PicTilde ClX')
    (jPull : AbHom ClX' ClX) (d : Nat)
    (hEx0 : IsShortExact i0 pNS)
    (hPic0 : IsFinitelyGenerated Pic0) (hNS : IsFinitelyGenerated NS)
    (hd : 0 < d)
    (hcomp : ∀ a : ClX'.Carrier, fPush.toFun (fPull.toFun a) = zsmul ClX' (Int.ofNat d) a)
    (hTor : ∀ (T : AbSubgroup ClX'), (∀ a, T.mem a ↔ zsmul ClX' (Int.ofNat d) a = ClX'.zero) →
      IsFinitelyGenerated T.toAbGrp)
    (hjSurj : ∀ c, ∃ c', jPull.toFun c' = c) :
    IsFinitelyGenerated ClX' ∧ IsFinitelyGenerated ClX := by
  have hPicTilde : IsFinitelyGenerated PicTilde :=
    part2c_extension_fg Pic0 PicTilde NS i0 pNS hEx0 hPic0 hNS
  have hClX' : IsFinitelyGenerated ClX' :=
    part2d_alteration_descent ClX' PicTilde fPull fPush d hd hcomp hPicTilde hTor
  exact ⟨hClX', part2a_quotient_fg ClX' ClX jPull hjSurj hClX'⟩

/-! ## Section 4: Part 3 — Concrete Singular Projective Curves over `F_p` -/

private theorem intAbGrp_fg : IsFinitelyGenerated intAbGrp := by
  let oneI : intAbGrp.Carrier := (1 : Int)
  have hns : ∀ k : Nat, nsmul intAbGrp k oneI = (Int.ofNat k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        dsimp only [nsmul]
        change Int.add (nsmul intAbGrp m oneI) 1 = Int.ofNat (m + 1)
        rw [ih]
        rfl
  refine ⟨[oneI], fun n => ⟨[n], ?_⟩⟩
  dsimp only [linComb]
  rw [ab_add_zero]
  cases n with
  | ofNat k => exact (hns k).symm
  | negSucc k =>
      dsimp only [zsmul]
      rw [hns (k + 1)]
      rfl

private theorem prod_short_exact (A B : AbGrp) :
    ∃ (i : AbHom B (prodAbGrp A B)) (pr : AbHom (prodAbGrp A B) A), IsShortExact i pr := by
  let i : AbHom B (prodAbGrp A B) :=
    { toFun := fun b => (A.zero, b)
      map_add := fun b1 b2 => Prod.ext (A.zero_add A.zero).symm rfl }
  let pr : AbHom (prodAbGrp A B) A :=
    { toFun := Prod.fst
      map_add := fun _ _ => rfl }
  refine ⟨i, pr, ?_, ?_, ?_⟩
  · intro x y h
    exact congrArg Prod.snd h
  · intro a
    exact ⟨(a, B.zero), rfl⟩
  · intro e
    constructor
    · intro h0
      exact ⟨e.2, Prod.ext h0.symm rfl⟩
    · rintro ⟨b, rfl⟩
      rfl

private theorem fpAddGrp_fg (p : Nat) (hp : 0 < p) : IsFinitelyGenerated (fpAddGrp p hp) := by
  let gen : Fin p := ⟨1 % p, Nat.mod_lt 1 hp⟩
  refine ⟨[gen], fun a => ⟨[Int.ofNat a.val], ?_⟩⟩
  dsimp only [linComb]
  rw [ab_add_zero]
  have hns : ∀ k : Nat, (nsmul (fpAddGrp p hp) k gen).val = k % p := by
    intro k
    induction k with
    | zero => exact (Nat.zero_mod p).symm
    | succ m ih =>
        change ((nsmul (fpAddGrp p hp) m gen).val + (1 % p)) % p = (m + 1) % p
        rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]
  apply Fin.ext
  change a.val = (nsmul (fpAddGrp p hp) a.val gen).val
  rw [hns a.val, Nat.mod_eq_of_lt a.isLt]

private theorem part3a_cuspidal (p : Nat) (hp : IsPrimeNat p) :
    let hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
    let pt0 : Fin p := ⟨0, hpos⟩
    let pt1 : Fin p := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1⟩
    onCuspidal p pt0 pt0 pt1 ∧
    cuspidalGradZero p pt0 pt0 pt1 ∧
    (∀ s t : Fin p,
      let q := normCusp p hpos s t
      onCuspidal p q.1 q.2.1 q.2.2) ∧
    (∃ (i : AbHom (fpAddGrp p hpos) (prodAbGrp intAbGrp (fpAddGrp p hpos)))
       (pr : AbHom (prodAbGrp intAbGrp (fpAddGrp p hpos)) intAbGrp),
      IsShortExact i pr ∧
      IsFinitelyGenerated (prodAbGrp intAbGrp (fpAddGrp p hpos))) := by
  intro hpos pt0 pt1
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfl
  · dsimp only [cuspidalGradZero, pt0, pt1]; exact ⟨rfl, rfl, rfl⟩
  · intro s t
    dsimp only [normCusp, onCuspidal]
    have hmod3 : ∀ a b c : Nat, (a % p * (b % p) * (c % p)) % p = (a * b * c) % p := by
      intro a b c
      calc (a % p * (b % p) * (c % p)) % p
          = (((a % p * (b % p)) % p) * ((c % p) % p)) % p := Nat.mul_mod _ _ p
        _ = ((a * b) % p * (c % p)) % p := by rw [← Nat.mul_mod a b p, Nat.mod_mod]
        _ = (a * b * c) % p := (Nat.mul_mod (a * b) c p).symm
    rw [hmod3, hmod3]
    congr 1
    ac_rfl
  · rcases prod_short_exact intAbGrp (fpAddGrp p hpos) with ⟨i, pr, hEx⟩
    exact ⟨i, pr, hEx, part2c_extension_fg _ _ _ i pr hEx (fpAddGrp_fg p hpos) intAbGrp_fg⟩

private theorem prime_gcd_eq_one {p a : Nat} (hp : IsPrimeNat p) (ha0 : a ≠ 0) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hdvd_p : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hdvd_a : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
  rcases hdvd_p with ⟨k, hk⟩
  have hdvd_mul : p ∣ Nat.gcd a p * k := ⟨1, by rw [Nat.mul_one]; exact hk.symm⟩
  rcases hp.2 (Nat.gcd a p) k hdvd_mul with h1 | h2
  · have hle : p ≤ Nat.gcd a p := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left p (Nat.pos_of_ne_zero ha0)) h1
    have hle_a : Nat.gcd a p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd_a
    omega
  · rcases h2 with ⟨m, hm⟩
    have hm1 : Nat.gcd a p * m = 1 := by
      have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
      have hmul : p * 1 = p * (Nat.gcd a p * m) := by
        calc p * 1 = p := Nat.mul_one p
          _ = Nat.gcd a p * k := hk
          _ = Nat.gcd a p * (p * m) := by rw [hm]
          _ = p * (Nat.gcd a p * m) := by ac_rfl
      exact (Nat.eq_of_mul_eq_mul_left hp_pos hmul).symm
    exact Nat.eq_one_of_mul_eq_one_right hm1

private theorem prime_mul_mod_ne_zero {p a b : Nat} (hp : IsPrimeNat p)
    (ha0 : a ≠ 0) (hap : a < p) (hb0 : b ≠ 0) (hbp : b < p) :
    (a * b) % p ≠ 0 := by
  intro h0
  have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h0
  rcases hp.2 a b hdvd with ha | hb
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha; omega
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hb; omega

private theorem nat_bezout : ∀ b a : Nat,
    ∃ u v : Int, (Int.ofNat (Nat.gcd a b) : Int) = u * Int.ofNat a + v * Int.ofNat b := by
  intro b
  suffices h : ∀ N : Nat, ∀ b' : Nat, b' ≤ N → ∀ a : Nat,
      ∃ u v : Int, (Int.ofNat (Nat.gcd a b') : Int) = u * Int.ofNat a + v * Int.ofNat b' from
    h b b (Nat.le_refl b)
  intro N
  induction N with
  | zero =>
      intro b' hb' a
      have hb0 : b' = 0 := by omega
      subst hb0
      refine ⟨1, 0, ?_⟩
      rw [Nat.gcd_zero_right, Int.one_mul, Int.zero_mul, Int.add_zero]
  | succ N ih =>
      intro b' hb' a
      cases b' with
      | zero =>
          refine ⟨1, 0, ?_⟩
          rw [Nat.gcd_zero_right, Int.one_mul, Int.zero_mul, Int.add_zero]
      | succ k =>
          have hlt : a % (k + 1) ≤ N := by
            have := Nat.mod_lt a (by omega : 0 < k + 1)
            omega
          rcases ih (a % (k + 1)) hlt (k + 1) with ⟨u, v, huv⟩
          refine ⟨v, u - v * ((a / (k + 1) : Nat) : Int), ?_⟩
          have hrec : Nat.gcd a (k + 1) = Nat.gcd (k + 1) (a % (k + 1)) := by
            rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
          rw [hrec, huv]
          have hdiv : ((a % (k + 1) : Nat) : Int) =
              (a : Int) - ((a / (k + 1) : Nat) : Int) * ((k + 1 : Nat) : Int) := by
            have hnat := Nat.div_add_mod a (k + 1)
            have h1 : (((k + 1) * (a / (k + 1)) + a % (k + 1) : Nat) : Int) = (a : Int) :=
              congrArg (fun n : Nat => (n : Int)) hnat
            rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm ((k + 1 : Nat) : Int)] at h1
            omega
          change (u * ((k + 1 : Nat) : Int) + v * ((a % (k + 1) : Nat) : Int)) =
            v * (a : Int) + (u - v * ((a / (k + 1) : Nat) : Int)) * ((k + 1 : Nat) : Int)
          rw [hdiv, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
          omega

private theorem fp_exists_inv {p a : Nat} (hp : IsPrimeNat p) (ha0 : a ≠ 0) (hap : a < p) :
    ∃ b : Nat, b < p ∧ b ≠ 0 ∧ (b * a) % p = 1 := by
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  rcases nat_bezout p a with ⟨u, v, huv⟩
  rw [prime_gcd_eq_one hp ha0 hap] at huv
  have huv' : (1 : Int) = u * (a : Int) + v * (p : Int) := huv
  have hpI : (0 : Int) < (p : Int) := by omega
  let bI : Int := (u % (p : Int) + (p : Int)) % (p : Int)
  have hbI_nn : 0 ≤ bI := Int.emod_nonneg _ (by omega)
  have hbI_lt : bI < (p : Int) := Int.emod_lt_of_pos _ hpI
  let b : Nat := bI.toNat
  have hb_eq : (b : Int) = bI := Int.toNat_of_nonneg hbI_nn
  have hb_lt : b < p := by omega
  have hmod_int : ((b : Int) * (a : Int)) % (p : Int) = 1 := by
    rw [hb_eq]
    have h1 : (bI * (a : Int)) % (p : Int) = (u * (a : Int)) % (p : Int) := by
      dsimp only [bI]
      rw [Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero,
          Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : u * (a : Int) = 1 + (p : Int) * (-v) := by
      have hcomm : (p : Int) * (-v) = -(v * (p : Int)) := by
        rw [Int.mul_neg, Int.mul_comm]
      rw [hcomm]
      omega
    have hp_ge2 : (1 : Int) < (p : Int) := by have := hp.1; omega
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hp_ge2]
  have hba : (b * a) % p = 1 := by
    have hcast : (((b * a) % p : Nat) : Int) = (1 : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul]
      exact hmod_int
    exact Int.ofNat.inj hcast
  have hb_ne0 : b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_mul, Nat.zero_mod] at hba
    exact absurd hba (by decide)
  exact ⟨b, hb_lt, hb_ne0, hba⟩

private noncomputable def fpUnitGrp (p : Nat) (hp : IsPrimeNat p) : AbGrp where
  Carrier := { x : Fin p // x.val ≠ 0 }
  zero := ⟨⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1⟩, by change 1 ≠ 0; decide⟩
  add a b :=
    ⟨⟨(a.val.val * b.val.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1)⟩,
     prime_mul_mod_ne_zero hp a.property a.val.isLt b.property b.val.isLt⟩
  neg a :=
    let h := fp_exists_inv hp a.property a.val.isLt
    ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩, (Classical.choose_spec h).2.1⟩
  add_assoc a b c := by
    apply Subtype.ext; apply Fin.ext
    dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod a.val.val, Nat.mod_mod,
        ← Nat.mul_mod, Nat.mul_assoc]
  zero_add a := by
    apply Subtype.ext; apply Fin.ext
    dsimp only
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.val.isLt]
  add_comm a b := by
    apply Subtype.ext; apply Fin.ext
    dsimp only
    rw [Nat.mul_comm]
  add_left_neg a := by
    apply Subtype.ext; apply Fin.ext
    dsimp only
    exact (Classical.choose_spec (fp_exists_inv hp a.property a.val.isLt)).2.2

private theorem fpUnitGrp_fg (p : Nat) (hp : IsPrimeNat p) :
    IsFinitelyGenerated (fpUnitGrp p hp) := by
  let gens : List (fpUnitGrp p hp).Carrier :=
    (List.range p).filterMap (fun n =>
      if h : n < p then
        if h0 : n ≠ 0 then some ⟨⟨n, h⟩, h0⟩ else none
      else none)
  refine ⟨gens, fun x => ?_⟩
  apply mem_list_linComb (fpUnitGrp p hp) gens x
  apply List.mem_filterMap.mpr
  refine ⟨x.val.val, List.mem_range.mpr x.val.isLt, ?_⟩
  rw [dif_pos x.val.isLt, dif_pos x.property]; rfl

private theorem part3b_nodal (p : Nat) (hp : IsPrimeNat p) (h3 : 3 ≤ p) :
    let hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) h3
    let pt0 : Fin p := ⟨0, hpos⟩
    let pt1 : Fin p := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) h3⟩
    let ptM1 : Fin p := ⟨p - 1, Nat.sub_lt hpos (by decide)⟩
    onNodal p pt0 pt0 pt1 ∧
    nodalGradZero p pt0 pt0 pt1 ∧
    (∀ s t : Fin p,
      let q := normNode p hpos s t
      onNodal p q.1 q.2.1 q.2.2) ∧
    normNode p hpos pt1 pt1 = (pt0, pt0, pt1) ∧
    normNode p hpos ptM1 pt1 = (pt0, pt0, pt1) ∧
    (∃ (U : AbGrp) (hU : U.Carrier = { x : Fin p // x.val ≠ 0 }),
      (∀ a b : { x : Fin p // x.val ≠ 0 },
        (cast hU (U.add (cast hU.symm a) (cast hU.symm b))).val.val =
          (a.val.val * b.val.val) % p) ∧
      ∃ (i : AbHom U (prodAbGrp intAbGrp U))
        (pr : AbHom (prodAbGrp intAbGrp U) intAbGrp),
        IsShortExact i pr ∧
        IsFinitelyGenerated (prodAbGrp intAbGrp U)) := by
  intro hpos pt0 pt1 ptM1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · dsimp only [nodalGradZero, pt0, pt1]; exact ⟨rfl, rfl, rfl⟩
  · intro s t
    dsimp only [normNode, onNodal]
    let s2 := (s.val * s.val) % p
    let t2 := (t.val * t.val) % p
    let diff := (s2 + p - t2) % p
    have ht2_le : t2 ≤ p := Nat.le_of_lt (Nat.mod_lt _ hpos)
    have hdiff_plus_t2 : (diff + t2) % p = s2 := by
      dsimp only [diff]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega : t2 ≤ s2 + p), Nat.add_mod_right,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hpos)]
    have hmod3 : ∀ a b c : Nat, (a % p * (b % p) * (c % p)) % p = (a * b * c) % p := by
      intro a b c
      calc (a % p * (b % p) * (c % p)) % p
          = (((a % p * (b % p)) % p) * ((c % p) % p)) % p := Nat.mul_mod _ _ p
        _ = ((a * b) % p * (c % p)) % p := by rw [← Nat.mul_mod a b p, Nat.mod_mod]
        _ = (a * b * c) % p := (Nat.mul_mod (a * b) c p).symm
    have hmod_r : ∀ a b : Nat, (a * (b % p)) % p = (a * b) % p := by
      intro a b
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hL : (s.val * diff % p * (s.val * diff % p) * (t.val * t.val * t.val % p)) % p =
        (diff * diff * (t.val * t.val * t.val) * s2) % p := by
      rw [hmod3]
      have h2 : s.val * diff * (s.val * diff) * (t.val * t.val * t.val) =
          diff * diff * (t.val * t.val * t.val) * (s.val * s.val) := by ac_rfl
      rw [h2]
      dsimp only [s2]
      exact (hmod_r (diff * diff * (t.val * t.val * t.val)) (s.val * s.val)).symm
    have hR : (diff * t.val % p * (diff * t.val % p) * (diff * t.val % p) +
        diff * t.val % p * (diff * t.val % p) * (t.val * t.val * t.val % p)) % p =
        (diff * diff * (t.val * t.val * t.val) * s2) % p := by
      have h1 : (diff * t.val % p * (diff * t.val % p) * (diff * t.val % p)) % p =
          (diff * diff * (t.val * t.val * t.val) * diff) % p := by
        rw [hmod3]; congr 1; ac_rfl
      have h2 : (diff * t.val % p * (diff * t.val % p) * (t.val * t.val * t.val % p)) % p =
          (diff * diff * (t.val * t.val * t.val) * t2) % p := by
        rw [hmod3]
        have h2b : diff * t.val * (diff * t.val) * (t.val * t.val * t.val) =
            diff * diff * (t.val * t.val * t.val) * (t.val * t.val) := by ac_rfl
        rw [h2b]
        dsimp only [t2]
        exact (hmod_r (diff * diff * (t.val * t.val * t.val)) (t.val * t.val)).symm
      rw [Nat.add_mod, h1, h2, ← Nat.add_mod, ← Nat.mul_add]
      rw [← hmod_r (diff * diff * (t.val * t.val * t.val)) (diff + t2), hdiff_plus_t2]
    exact hL.trans hR.symm
  · -- normNode (1, 1) = (0, 0, 1)
    dsimp only [normNode, pt0, pt1]
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have hdiff0 : (1 * 1 % p + p - 1 * 1 % p) % p = 0 := by
      rw [Nat.mul_one, h1p, Nat.add_sub_cancel_left, Nat.mod_self]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · dsimp only; rw [hdiff0, Nat.zero_mul, Nat.zero_mod]
    · dsimp only; rw [hdiff0, Nat.mul_zero, Nat.zero_mod]
    · dsimp only; rw [Nat.mul_one, Nat.mul_one, h1p]
  · -- normNode (p - 1, 1) = (0, 0, 1)
    dsimp only [normNode, pt0, pt1, ptM1]
    have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    have hsq : ((p - 1) * (p - 1)) % p = 1 := by
      have heq : (p - 1) * (p - 1) = (p - 2) * p + 1 := by
        have h1 : (p - 1) * (p - 1) + 2 * (p - 1) + 1 = p * p := by
          have hp1 : (p - 1) + 1 = p := by omega
          have hmul : ((p - 1) + 1) * ((p - 1) + 1) = p * p := by rw [hp1]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hmul
          omega
        have h2 : (p - 2) * p + 2 * p = p * p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ p)]
        omega
      rw [heq, Nat.mul_add_mod_self_right, h1p]
    have hdiff0 : ((p - 1) * (p - 1) % p + p - 1 * 1 % p) % p = 0 := by
      rw [hsq, Nat.mul_one, h1p, Nat.add_sub_cancel_left, Nat.mod_self]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · dsimp only; rw [hdiff0, Nat.zero_mul, Nat.zero_mod]
    · dsimp only; rw [hdiff0, Nat.mul_zero, Nat.zero_mod]
    · dsimp only; rw [Nat.mul_one, Nat.mul_one, h1p]
  · -- Unit group U and Pic(C_node) = Z × U
    rcases prod_short_exact intAbGrp (fpUnitGrp p hp) with ⟨i, pr, hEx⟩
    exact ⟨fpUnitGrp p hp, rfl, fun _ _ => rfl, i, pr, hEx,
      part2c_extension_fg _ _ _ i pr hEx (fpUnitGrp_fg p hp) intAbGrp_fg⟩

/-! ## Section 5: Part 4 — Necessity of Finite Ground Field: `(Q, +)` is Not Finitely Generated -/

private def prodDen : List Rat → Nat
  | [] => 1
  | q :: qs => q.den * prodDen qs

private theorem prodDen_pos (qs : List Rat) : 0 < prodDen qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
      dsimp only [prodDen]
      exact Nat.mul_pos (Nat.pos_of_ne_zero q.den_nz) ih

private def asRat (x : ratAddGrp.Carrier) : Rat := x

private theorem rat_zsmul_eq_mul (c : Int) (q : Rat) :
    asRat (zsmul ratAddGrp c q) = (c : Rat) * q := by
  have hns : ∀ n : Nat, asRat (nsmul ratAddGrp n q) = ((n : Int) : Rat) * q := by
    intro n
    induction n with
    | zero =>
        change (0 : Rat) = (0 : Rat) * q
        rw [Rat.zero_mul]
    | succ k ih =>
        have hstep : asRat (nsmul ratAddGrp (k + 1) q) = asRat (nsmul ratAddGrp k q) + q := rfl
        rw [hstep, ih]
        have hcast : (((k + 1 : Nat) : Int) : Rat) = ((k : Int) : Rat) + 1 := by
          have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
          rw [this, Rat.intCast_add]
          rfl
        rw [hcast, Rat.add_mul, Rat.one_mul]
  cases c with
  | ofNat n => exact hns n
  | negSucc n =>
      have hstep : asRat (zsmul ratAddGrp (Int.negSucc n) q) = -(asRat (nsmul ratAddGrp (n + 1) q)) := rfl
      rw [hstep, hns (n + 1)]
      have hcast : (Int.negSucc n : Rat) = -(((n + 1 : Nat) : Int) : Rat) := by
        have : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [this, Rat.intCast_neg]
      rw [hcast, Rat.neg_mul]

private theorem rat_mul_den_eq_num (q : Rat) : q * ((q.den : Int) : Rat) = (q.num : Rat) := by
  have hden_ne : ((q.den : Int) : Rat) ≠ 0 := by
    intro h0
    have hnum : (q.den : Int) = 0 := congrArg Rat.num h0
    exact q.den_nz (Int.ofNat.inj hnum)
  have hq : q * ((q.den : Int) : Rat) = Rat.divInt q.num (q.den : Int) * ((q.den : Int) : Rat) :=
    congrArg (fun t => t * ((q.den : Int) : Rat)) (Rat.num_divInt_den q).symm
  calc q * ((q.den : Int) : Rat)
      = Rat.divInt q.num (q.den : Int) * ((q.den : Int) : Rat) := hq
    _ = ((q.num : Rat) * ((q.den : Int) : Rat)⁻¹) * ((q.den : Int) : Rat) := by
          rw [Rat.divInt_eq_div, Rat.div_def]
    _ = (q.num : Rat) * (((q.den : Int) : Rat) * ((q.den : Int) : Rat)⁻¹) := by
          rw [Rat.mul_assoc, Rat.mul_comm ((q.den : Int) : Rat)⁻¹]
    _ = (q.num : Rat) := by rw [Rat.mul_inv_cancel _ hden_ne, Rat.mul_one]

private theorem linComb_rat_int_mul (gs : List Rat) (cs : List Int) :
    ∃ k : Int, asRat (linComb ratAddGrp gs cs) * ((prodDen gs : Int) : Rat) = (k : Rat) := by
  induction gs generalizing cs with
  | nil =>
      refine ⟨0, ?_⟩
      change (0 : Rat) * (1 : Rat) = 0
      rw [Rat.zero_mul]
  | cons g gs ih =>
      cases cs with
      | nil =>
          refine ⟨0, ?_⟩
          change (0 : Rat) * ((prodDen (g :: gs) : Int) : Rat) = 0
          rw [Rat.zero_mul]
      | cons c cs =>
          rcases ih cs with ⟨k2, hk2⟩
          refine ⟨c * g.num * (prodDen gs : Int) + (g.den : Int) * k2, ?_⟩
          change (asRat (zsmul ratAddGrp c g) + asRat (linComb ratAddGrp gs cs)) *
            (((g.den * prodDen gs : Nat) : Int) : Rat) = _
          have hmul : (((g.den * prodDen gs : Nat) : Int) : Rat) =
              ((g.den : Int) : Rat) * ((prodDen gs : Int) : Rat) := by
            rw [Int.natCast_mul, Rat.intCast_mul]
          rw [hmul, Rat.add_mul, rat_zsmul_eq_mul]
          have ht1 : (c : Rat) * g * (((g.den : Int) : Rat) * ((prodDen gs : Int) : Rat)) =
              ((c * g.num * (prodDen gs : Int) : Int) : Rat) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc g, rat_mul_den_eq_num, ← Rat.mul_assoc,
                Rat.intCast_mul, Rat.intCast_mul]
          have ht2 : asRat (linComb ratAddGrp gs cs) *
              (((g.den : Int) : Rat) * ((prodDen gs : Int) : Rat)) =
              (((g.den : Int) * k2 : Int) : Rat) := by
            rw [Rat.mul_comm ((g.den : Int) : Rat), ← Rat.mul_assoc, hk2,
                Rat.mul_comm, Rat.intCast_mul]
          rw [ht1, ht2, Rat.intCast_add]

private theorem part4_rat_not_fg : ¬ IsFinitelyGenerated ratAddGrp := by
  rintro ⟨gens, hgens⟩
  let D : Nat := prodDen gens
  have hDpos : 0 < D := prodDen_pos gens
  let target : Rat := Rat.divInt 1 ((2 * D : Nat) : Int)
  rcases hgens target with ⟨cs, hcs⟩
  rcases linComb_rat_int_mul gens cs with ⟨k, hk⟩
  have hcs' : asRat (linComb ratAddGrp gens cs) = target := hcs.symm
  rw [hcs'] at hk
  have h2D_ne : (((2 * D : Nat) : Int) : Rat) ≠ 0 := by
    intro h0
    have hnum : ((2 * D : Nat) : Int) = 0 := congrArg Rat.num h0
    have : 2 * D = 0 := Int.ofNat.inj hnum
    omega
  have hmul2 : target * (((2 * D : Nat) : Int) : Rat) = (1 : Rat) := by
    dsimp only [target]
    rw [Rat.divInt_eq_div, Rat.div_def, Rat.mul_assoc, Rat.mul_comm (((2 * D : Nat) : Int) : Rat)⁻¹,
        Rat.mul_inv_cancel _ h2D_ne, Rat.mul_one]
    rfl
  have h2eq : (((2 * D : Nat) : Int) : Rat) = (2 : Rat) * ((D : Int) : Rat) := by
    rw [Int.natCast_mul, Rat.intCast_mul]
    rfl
  have hcontra : ((2 * k : Int) : Rat) = (1 : Rat) := by
    rw [Rat.intCast_mul, ← hk]
    change (2 : Rat) * (target * ((D : Int) : Rat)) = 1
    rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) target, Rat.mul_assoc, ← h2eq, hmul2]
  have hint : 2 * k = 1 := congrArg Rat.num hcontra
  omega

/-! ## Main Theorem (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_293921.main := by
  exact ⟨part1_localization,
         ⟨part2a_quotient_fg,
          part2b_subgroup_fg,
          part2c_extension_fg,
          part2d_alteration_descent,
          part2e_master_quasiprojective⟩,
         ⟨part3a_cuspidal, part3b_nodal⟩,
         part4_rat_not_fg⟩
