import OMAStatements.S_mo_347375

namespace OMA.P_mo_347375

open OMA.S_mo_347375

/-! ### 0. Constructive Quotient Exactness for Equivalence Relations -/

private theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (fun x => r a x) (fun _ _ hxy =>
    propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  have hfa : f (Quot.mk r a) := hrefl a
  rw [h] at hfa
  exact hfa

/-! ### 1. First-Principles Abelian Group, `QVec`, and `finSum` Algebra -/

private theorem ab_add_zero (A : AbGrp) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (x : A.carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_cancel_left (A : AbGrp) {x y z : A.carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (x : A.carrier) : A.neg (A.neg x) = x := by
  have h : A.add (A.neg x) (A.neg (A.neg x)) = A.add (A.neg x) x := by
    rw [ab_add_right_neg, A.add_left_neg]
  exact ab_cancel_left A h

private theorem ab_neg_add (A : AbGrp) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h : A.add (A.add x y) (A.neg (A.add x y)) =
      A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
    rw [ab_add_right_neg]
    rw [A.add_assoc, ← A.add_assoc y (A.neg x) (A.neg y), A.add_comm y (A.neg x),
        A.add_assoc (A.neg x) y (A.neg y), ab_add_right_neg, ab_add_zero, ab_add_right_neg]
  exact ab_cancel_left A h

private theorem ab_eq_of_sub_zero (A : AbGrp) {x y : A.carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 := congrArg (fun t => A.add t y) h
  rw [A.zero_add, A.add_assoc, A.add_left_neg, ab_add_zero] at h1
  exact h1

private theorem ab_sub_trans (A : AbGrp) (x y z : A.carrier) :
    A.add (A.add x (A.neg y)) (A.add y (A.neg z)) = A.add x (A.neg z) := by
  rw [A.add_assoc, ← A.add_assoc (A.neg y) y (A.neg z), A.add_left_neg, A.zero_add]

private theorem hom_zero {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  have h1 : B.add (f A.zero) B.zero = B.add (f A.zero) (f A.zero) := by
    rw [ab_add_zero]
    exact h
  exact (ab_cancel_left B h1).symm

private theorem hom_neg {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.carrier) :
    f (A.neg x) = B.neg (f x) := by
  have h := hf (A.neg x) x
  rw [A.add_left_neg, hom_zero f hf] at h
  have h1 : B.add (f x) (f (A.neg x)) = B.add (f x) (B.neg (f x)) := by
    rw [B.add_comm, ← h, ab_add_right_neg]
  exact ab_cancel_left B h1

private theorem hom_nsmul {A B : AbGrp} (f : A.carrier → B.carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) :
    ∀ n x, f (nsmul A.zero A.add n x) = nsmul B.zero B.add n (f x)
  | 0, _ => hom_zero f hf
  | n + 1, x => by
    change f (A.add (nsmul A.zero A.add n x) x) = B.add (nsmul B.zero B.add n (f x)) (f x)
    rw [hf, hom_nsmul f hf n x]

private theorem hom_divPos {V W : QVec} (f : V.carrier → W.carrier)
    (hf : ∀ x y, f (V.add x y) = W.add (f x) (f y))
    (m : Nat) (hm : 0 < m) (x : V.carrier) :
    f (V.divPos m hm x) = W.divPos m hm (f x) := by
  have h1 : nsmul W.zero W.add m (f (V.divPos m hm x)) = f x := by
    rw [← hom_nsmul (A := V.toAbGrp) (B := W.toAbGrp) f hf m (V.divPos m hm x),
        V.nsmul_divPos m hm x]
  have h2 := congrArg (W.divPos m hm) h1
  rw [W.divPos_nsmul m hm] at h2
  exact h2

private theorem qvec_divPos_zero (V : QVec) (m : Nat) (hm : 0 < m) :
    V.divPos m hm V.zero = V.zero := by
  have h0 : ∀ k, nsmul V.zero V.add k V.zero = V.zero := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change V.add (nsmul V.zero V.add k V.zero) V.zero = V.zero
      rw [ih, V.zero_add]
  have h0m := h0 m
  have h1 := congrArg (V.divPos m hm) h0m
  rw [V.divPos_nsmul m hm] at h1
  exact h1.symm

private theorem qvec_divPos_add (V : QVec) (m : Nat) (hm : 0 < m) (x y : V.carrier) :
    V.divPos m hm (V.add x y) = V.add (V.divPos m hm x) (V.divPos m hm y) := by
  have hns : ∀ k (a b : V.carrier),
      nsmul V.zero V.add k (V.add a b) = V.add (nsmul V.zero V.add k a) (nsmul V.zero V.add k b) := by
    intro k a b
    induction k with
    | zero => exact (V.zero_add V.zero).symm
    | succ k ih =>
      change V.add (nsmul V.zero V.add k (V.add a b)) (V.add a b) =
        V.add (V.add (nsmul V.zero V.add k a) a) (V.add (nsmul V.zero V.add k b) b)
      rw [ih, V.add_assoc, ← V.add_assoc (nsmul V.zero V.add k b) a b,
          V.add_comm (nsmul V.zero V.add k b) a, V.add_assoc a (nsmul V.zero V.add k b) b,
          ← V.add_assoc]
  have h1 : nsmul V.zero V.add m (V.add (V.divPos m hm x) (V.divPos m hm y)) = V.add x y := by
    rw [hns, V.nsmul_divPos, V.nsmul_divPos]
  have h2 := congrArg (V.divPos m hm) h1
  rw [V.divPos_nsmul] at h2
  exact h2.symm

private theorem qvec_divPos_neg (V : QVec) (m : Nat) (hm : 0 < m) (x : V.carrier) :
    V.divPos m hm (V.neg x) = V.neg (V.divPos m hm x) :=
  hom_neg (A := V.toAbGrp) (B := V.toAbGrp) (V.divPos m hm) (qvec_divPos_add V m hm) x

private theorem finSum_congr (A : AbGrp) :
    ∀ {n : Nat} {f g : Fin n → A.carrier}, (∀ i, f i = g i) → finSum A f = finSum A g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    change A.add (finSum A (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩) =
      A.add (finSum A (fun i => g i.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩)
    rw [finSum_congr A (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero (A : AbGrp) :
    ∀ {n : Nat}, finSum A (fun _ : Fin n => A.zero) = A.zero
  | 0 => rfl
  | n + 1 => by
    change A.add (finSum A (fun _ : Fin n => A.zero)) A.zero = A.zero
    rw [finSum_zero A, A.zero_add]

private theorem finSum_const (A : AbGrp) (c : A.carrier) :
    ∀ {n : Nat}, finSum A (fun _ : Fin n => c) = nsmul A.zero A.add n c
  | 0 => rfl
  | n + 1 => by
    change A.add (finSum A (fun _ : Fin n => c)) c = A.add (nsmul A.zero A.add n c) c
    rw [finSum_const A c]

private theorem finSum_add (A : AbGrp) :
    ∀ {n : Nat} (f g : Fin n → A.carrier),
      finSum A (fun i => A.add (f i) (g i)) = A.add (finSum A f) (finSum A g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | n + 1, f, g => by
    change A.add (finSum A (fun i => A.add (f i.castSucc) (g i.castSucc)))
        (A.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)) =
      A.add (A.add (finSum A (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩))
        (A.add (finSum A (fun i => g i.castSucc)) (g ⟨n, Nat.lt_succ_self n⟩))
    rw [finSum_add A (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [A.add_assoc, ← A.add_assoc (finSum A (fun i => g i.castSucc)) (f ⟨n, _⟩) (g ⟨n, _⟩),
        A.add_comm (finSum A (fun i => g i.castSucc)) (f ⟨n, _⟩),
        A.add_assoc (f ⟨n, _⟩) (finSum A (fun i => g i.castSucc)) (g ⟨n, _⟩), ← A.add_assoc]

private theorem finSum_neg (A : AbGrp) :
    ∀ {n : Nat} (f : Fin n → A.carrier),
      finSum A (fun i => A.neg (f i)) = A.neg (finSum A f)
  | 0, _ => (ab_neg_zero A).symm
  | n + 1, f => by
    change A.add (finSum A (fun i => A.neg (f i.castSucc))) (A.neg (f ⟨n, Nat.lt_succ_self n⟩)) =
      A.neg (A.add (finSum A (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩))
    rw [finSum_neg A (fun i => f i.castSucc), ab_neg_add]

private theorem hom_finSum {A B : AbGrp} (h : A.carrier → B.carrier)
    (hh : ∀ x y, h (A.add x y) = B.add (h x) (h y)) :
    ∀ {n : Nat} (f : Fin n → A.carrier),
      h (finSum A f) = finSum B (fun i => h (f i))
  | 0, _ => hom_zero h hh
  | n + 1, f => by
    change h (A.add (finSum A (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)) =
      B.add (finSum B (fun i => h (f i.castSucc))) (h (f ⟨n, Nat.lt_succ_self n⟩))
    rw [hh, hom_finSum h hh (fun i => f i.castSucc)]

private theorem finSum_swap (A : AbGrp) :
    ∀ {m n : Nat} (f : Fin m → Fin n → A.carrier),
      finSum A (fun i => finSum A (fun j => f i j)) =
      finSum A (fun j => finSum A (fun i => f i j))
  | 0, _, _ => (finSum_zero A).symm
  | m + 1, n, f => by
    change A.add (finSum A (fun i : Fin m => finSum A (fun j : Fin n => f i.castSucc j)))
        (finSum A (fun j : Fin n => f ⟨m, Nat.lt_succ_self m⟩ j)) =
      finSum A (fun j : Fin n => A.add (finSum A (fun i : Fin m => f i.castSucc j))
        (f ⟨m, Nat.lt_succ_self m⟩ j))
    rw [finSum_swap A (fun i j => f i.castSucc j), ← finSum_add A]

private theorem finSum_ite_eq (A : AbGrp) :
    ∀ {n : Nat} (j : Fin n) (x : A.carrier),
      finSum A (fun i : Fin n => if i = j then x else A.zero) = x
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, x => by
    change A.add (finSum A (fun i : Fin n => if i.castSucc = j then x else A.zero))
      (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j then x else A.zero) = x
    cases Decidable.em (j.1 = n) with
    | inl hj =>
      have hjEq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
      have hleft : finSum A (fun i : Fin n => if i.castSucc = j then x else A.zero) = A.zero := by
        rw [finSum_congr A (g := fun _ => A.zero) (fun i => by
          have hne : i.castSucc ≠ j := fun h => by
            have hv : i.1 = j.1 := congrArg Fin.val h
            omega
          rw [if_neg hne]), finSum_zero A]
      rw [hleft, if_pos hjEq, A.zero_add]
    | inr hj =>
      have hjLt : j.1 < n := by omega
      let j' : Fin n := ⟨j.1, hjLt⟩
      have hneLast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := fun h =>
        hj (congrArg Fin.val h).symm
      have hleft : finSum A (fun i : Fin n => if i.castSucc = j then x else A.zero) =
          finSum A (fun i : Fin n => if i = j' then x else A.zero) := by
        apply finSum_congr A
        intro i
        cases Decidable.em (i = j') with
        | inl hi =>
          have hi' : i.castSucc = j := Fin.ext (show i.1 = j.1 from congrArg Fin.val hi)
          rw [if_pos hi', if_pos hi]
        | inr hi =>
          have hi' : i.castSucc ≠ j := fun h => by
            have hv : i.1 = j.1 := congrArg Fin.val h
            exact hi (Fin.ext hv)
          rw [if_neg hi', if_neg hi]
      rw [hleft, finSum_ite_eq A j' x, if_neg hneLast, ab_add_zero]

private theorem finSum_perm (A : AbGrp) {n : Nat} (f : Fin n → A.carrier)
    (σ τ : Fin n → Fin n) (hστ : ∀ j, σ (τ j) = j) (hτσ : ∀ i, τ (σ i) = i) :
    finSum A (fun i => f (σ i)) = finSum A f := by
  have h1 : finSum A (fun i => f (σ i)) =
      finSum A (fun i => finSum A (fun j => if j = σ i then f j else A.zero)) := by
    apply finSum_congr A
    intro i
    have hcongr : finSum A (fun j => if j = σ i then f j else A.zero) =
        finSum A (fun j => if j = σ i then f (σ i) else A.zero) := by
      apply finSum_congr A
      intro j
      cases Decidable.em (j = σ i) with
      | inl hj => rw [if_pos hj, if_pos hj, hj]
      | inr hj => rw [if_neg hj, if_neg hj]
    rw [hcongr, finSum_ite_eq A (σ i) (f (σ i))]
  rw [h1, finSum_swap A]
  apply finSum_congr A
  intro j
  have h2 : finSum A (fun i => if j = σ i then f j else A.zero) =
      finSum A (fun i => if i = τ j then f j else A.zero) := by
    apply finSum_congr A
    intro i
    cases Decidable.em (i = τ j) with
    | inl hi =>
      have hj : j = σ i := by rw [hi, hστ]
      rw [if_pos hj, if_pos hi]
    | inr hi =>
      have hj : j ≠ σ i := fun h => hi (by rw [← hτσ i, ← h])
      rw [if_neg hj, if_neg hi]
  rw [h2, finSum_ite_eq A (τ j) (f j)]

/-! ### 2. Reynolds Averaging Operator & Cohomology Exactness (Part 1) -/

private theorem reynolds_invariant {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier) :
    IsInvariant G V.toAbGrp α (reynolds G V α x) := by
  intro g
  unfold reynolds
  rw [hom_divPos (V := V) (W := V) (α.act g) (α.act_add g) m G.pos]
  apply congrArg (V.divPos m G.pos)
  rw [hom_finSum (A := V.toAbGrp) (B := V.toAbGrp) (α.act g) (α.act_add g)]
  have hmul : finSum V.toAbGrp (fun h => α.act g (α.act h x)) =
      finSum V.toAbGrp (fun h => α.act (G.mul g h) x) :=
    finSum_congr V.toAbGrp (fun h => (α.act_mul g h x).symm)
  rw [hmul]
  exact finSum_perm V.toAbGrp (fun h => α.act h x) (G.mul g) (G.mul (G.inv g))
    (fun j => by rw [← G.mul_assoc, G.mul_right_inv, G.one_mul])
    (fun i => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])

private theorem reynolds_of_invariant {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier)
    (hx : IsInvariant G V.toAbGrp α x) :
    reynolds G V α x = x := by
  unfold reynolds
  rw [finSum_congr V.toAbGrp (g := fun _ => x) hx, finSum_const V.toAbGrp x,
      V.divPos_nsmul m G.pos x]

private theorem reynolds_idem {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier) :
    reynolds G V α (reynolds G V α x) = reynolds G V α x :=
  reynolds_of_invariant G V α (reynolds G V α x) (reynolds_invariant G V α x)

private theorem reynolds_d {m : Nat} (G : FinGroup m) (C : GQCochain G) (i : Nat)
    (x : (C.obj i).carrier) :
    C.d i (reynolds G (C.obj i) (C.action i) x) =
      reynolds G (C.obj (i + 1)) (C.action (i + 1)) (C.d i x) := by
  unfold reynolds
  rw [hom_divPos (V := C.obj i) (W := C.obj (i + 1)) (C.d i) (C.d_add i) m G.pos]
  apply congrArg ((C.obj (i + 1)).divPos m G.pos)
  rw [hom_finSum (A := (C.obj i).toAbGrp) (B := (C.obj (i + 1)).toAbGrp) (C.d i) (C.d_add i)]
  exact finSum_congr (C.obj (i + 1)).toAbGrp (fun g => C.d_equiv i g x)

private theorem cohomRel_refl (C : AbCochain) (i : Nat) (x : Cocycle C i) :
    CohomRel C i x x := by
  unfold CohomRel
  rw [ab_add_right_neg]
  cases i with
  | zero => rfl
  | succ k => exact ⟨(C.obj k).zero, hom_zero (C.d k) (C.d_add k)⟩

private theorem cohomRel_symm (C : AbCochain) (i : Nat) {x y : Cocycle C i}
    (h : CohomRel C i x y) : CohomRel C i y x := by
  unfold CohomRel at h ⊢
  have hneg : (C.obj i).add y.1 ((C.obj i).neg x.1) =
      (C.obj i).neg ((C.obj i).add x.1 ((C.obj i).neg y.1)) := by
    rw [ab_neg_add, ab_neg_neg, (C.obj i).add_comm]
  rw [hneg]
  cases i with
  | zero =>
    change (C.obj 0).neg ((C.obj 0).add x.1 ((C.obj 0).neg y.1)) = (C.obj 0).zero
    rw [h, ab_neg_zero]
  | succ k =>
    rcases h with ⟨b, hb⟩
    exact ⟨(C.obj k).neg b, by rw [hom_neg (C.d k) (C.d_add k), hb]⟩

private theorem cohomRel_trans (C : AbCochain) (i : Nat) {x y z : Cocycle C i}
    (h1 : CohomRel C i x y) (h2 : CohomRel C i y z) : CohomRel C i x z := by
  unfold CohomRel at h1 h2 ⊢
  rw [← ab_sub_trans (C.obj i) x.1 y.1 z.1]
  cases i with
  | zero =>
    change (C.obj 0).add ((C.obj 0).add x.1 ((C.obj 0).neg y.1))
      ((C.obj 0).add y.1 ((C.obj 0).neg z.1)) = (C.obj 0).zero
    rw [h1, h2, (C.obj 0).zero_add]
  | succ k =>
    rcases h1 with ⟨b1, hb1⟩
    rcases h2 with ⟨b2, hb2⟩
    exact ⟨(C.obj k).add b1 b2, by rw [C.d_add, hb1, hb2]⟩

private theorem cohom_exact (C : AbCochain) (i : Nat) {x y : Cocycle C i}
    (h : cohomMk C i x = cohomMk C i y) : CohomRel C i x y :=
  quot_exact_of_equiv (cohomRel_refl C i) (cohomRel_symm C i) (cohomRel_trans C i) h

private theorem isCoboundary_inv_of_coboundary {m : Nat} (G : FinGroup m)
    (C : GQCochain G) (i : Nat) (x : (C.obj i).carrier)
    (hx : IsInvariant G (C.obj i).toAbGrp (C.action i) x)
    (hb : IsCoboundary C.toGAbCochain.toAbCochain i x) :
    IsCoboundary (invCochain C.toGAbCochain) i ⟨x, hx⟩ := by
  cases i with
  | zero => exact Subtype.ext hb
  | succ k =>
    rcases hb with ⟨b, hdb⟩
    let b0 : (C.obj k).carrier := b
    have hdb0 : C.d k b0 = x := hdb
    refine ⟨⟨reynolds G (C.obj k) (C.action k) b0,
             reynolds_invariant G (C.obj k) (C.action k) b0⟩, Subtype.ext ?_⟩
    change C.d k (reynolds G (C.obj k) (C.action k) b0) = x
    rw [reynolds_d G C k b0, hdb0, reynolds_of_invariant G (C.obj (k + 1)) (C.action (k + 1)) x hx]

private theorem exists_finSum_coboundary (C : AbCochain) (k : Nat) :
    ∀ {n : Nat} (f : Fin n → (C.obj (k + 1)).carrier),
      (∀ j, ∃ b : (C.obj k).carrier, C.d k b = f j) →
      ∃ B : (C.obj k).carrier, C.d k B = finSum (C.obj (k + 1)) f
  | 0, _, _ => ⟨(C.obj k).zero, hom_zero (C.d k) (C.d_add k)⟩
  | n + 1, f, hf => by
    rcases exists_finSum_coboundary C k (fun i : Fin n => f i.castSucc)
      (fun i => hf i.castSucc) with ⟨B1, hB1⟩
    rcases hf ⟨n, Nat.lt_succ_self n⟩ with ⟨B2, hB2⟩
    refine ⟨(C.obj k).add B1 B2, ?_⟩
    change C.d k ((C.obj k).add B1 B2) =
      (C.obj (k + 1)).add (finSum (C.obj (k + 1)) (fun i : Fin n => f i.castSucc))
        (f ⟨n, Nat.lt_succ_self n⟩)
    rw [C.d_add, hB1, hB2]

private theorem inclCohom_bijective {m : Nat} (G : FinGroup m) (C : GQCochain G) (i : Nat) :
    IsBijective (inclCohom C.toGAbCochain i) := by
  constructor
  · intro c1 c2
    induction c1 using Quot.ind with
    | _ x =>
      induction c2 using Quot.ind with
      | _ y =>
        intro hxy
        have hval : cohomMk C.toGAbCochain.toAbCochain i ⟨x.1.1, congrArg Subtype.val x.2⟩ =
            cohomMk C.toGAbCochain.toAbCochain i ⟨y.1.1, congrArg Subtype.val y.2⟩ :=
          congrArg Subtype.val hxy
        have hrel := cohom_exact C.toGAbCochain.toAbCochain i hval
        have hinv : IsInvariant G (C.obj i).toAbGrp (C.action i)
            ((C.obj i).add x.1.1 ((C.obj i).neg y.1.1)) :=
          ((invCochain C.toGAbCochain).obj i |>.add x.1 ((invCochain C.toGAbCochain).obj i |>.neg y.1)).2
        have hcob := isCoboundary_inv_of_coboundary G C i _ hinv hrel
        exact Quot.sound hcob
  · rintro ⟨c, hc⟩
    induction c using Quot.ind with
    | _ z =>
      let rz : (C.obj i).carrier := reynolds G (C.obj i) (C.action i) z.1
      have hrz_inv : IsInvariant G (C.obj i).toAbGrp (C.action i) rz :=
        reynolds_invariant G (C.obj i) (C.action i) z.1
      have hrz_coc : IsCocycle (invCochain C.toGAbCochain) i ⟨rz, hrz_inv⟩ := by
        apply Subtype.ext
        change C.d i rz = (C.obj (i + 1)).zero
        rw [reynolds_d G C i z.1]
        have hz0 : C.d i z.1 = (C.obj (i + 1)).zero := z.2
        rw [hz0]
        unfold reynolds
        rw [finSum_congr (C.obj (i + 1)).toAbGrp (g := fun _ => (C.obj (i + 1)).zero)
          (fun g => hom_zero ((C.action (i + 1)).act g) ((C.action (i + 1)).act_add g)),
          finSum_zero, qvec_divPos_zero]
      refine ⟨cohomMk (invCochain C.toGAbCochain) i ⟨⟨rz, hrz_inv⟩, hrz_coc⟩, Subtype.ext ?_⟩
      change cohomMk C.toGAbCochain.toAbCochain i ⟨rz, _⟩ = cohomMk C.toGAbCochain.toAbCochain i z
      apply Quot.sound
      cases i with
      | zero =>
        let z0 : (C.obj 0).carrier := z.1
        have hzin : IsInvariant G (C.obj 0).toAbGrp (C.action 0) z0 := by
          intro g
          have hrel := cohom_exact C.toGAbCochain.toAbCochain 0 (hc g)
          exact ab_eq_of_sub_zero (C.obj 0).toAbGrp hrel
        change (C.obj 0).add rz ((C.obj 0).neg z0) = (C.obj 0).zero
        have hrz_eq : rz = z0 := reynolds_of_invariant G (C.obj 0) (C.action 0) z0 hzin
        rw [hrz_eq, ab_add_right_neg (C.obj 0).toAbGrp z0]
      | succ k =>
        let z0 : (C.obj (k + 1)).carrier := z.1
        have hg_cob : ∀ g : Fin m, ∃ b : (C.obj k).carrier,
            C.d k b = (C.obj (k + 1)).add ((C.action (k + 1)).act g z0) ((C.obj (k + 1)).neg z0) :=
          fun g => cohom_exact C.toGAbCochain.toAbCochain (k + 1) (hc g)
        rcases exists_finSum_coboundary C.toGAbCochain.toAbCochain k
          (fun g => (C.obj (k + 1)).add ((C.action (k + 1)).act g z0) ((C.obj (k + 1)).neg z0))
          hg_cob with ⟨B, hB⟩
        let B0 : (C.obj k).carrier := B
        have hB0 : C.d k B0 = finSum (C.obj (k + 1)).toAbGrp
            (fun g => (C.obj (k + 1)).add ((C.action (k + 1)).act g z0) ((C.obj (k + 1)).neg z0)) := hB
        refine ⟨(C.obj k).divPos m G.pos B0, ?_⟩
        change C.d k ((C.obj k).divPos m G.pos B0) =
          (C.obj (k + 1)).add rz ((C.obj (k + 1)).neg z0)
        rw [hom_divPos (V := C.obj k) (W := C.obj (k + 1)) (C.d k) (C.d_add k) m G.pos B0, hB0]
        rw [finSum_add (C.obj (k + 1)).toAbGrp, finSum_neg (C.obj (k + 1)).toAbGrp,
            finSum_const (C.obj (k + 1)).toAbGrp z0,
            qvec_divPos_add (C.obj (k + 1)) m G.pos,
            qvec_divPos_neg (C.obj (k + 1)) m G.pos,
            (C.obj (k + 1)).divPos_nsmul m G.pos z0]
        rfl

/-! ### 3. Coarse Moduli & Morita Invariance for Groupoids (Part 2) -/

private theorem coarsePullback_bijective (G : Groupoid) (V : Type) :
    IsBijective (coarsePullback G V) := by
  constructor
  · intro φ1 φ2 h
    funext c
    induction c using Quot.ind with
    | _ x => exact congrFun (congrArg Subtype.val h) x
  · intro f
    refine ⟨Quot.lift f.1 (fun _ _ h => by rcases h with ⟨γ⟩; exact f.2 γ), ?_⟩
    exact Subtype.ext rfl

private theorem pullbackInvSection_bijective {H G : Groupoid} (F : MoritaEquiv H G) (V : Type) :
    IsBijective (pullbackInvSection F.toGroupoidFunctor V) := by
  constructor
  · intro f1 f2 h
    apply Subtype.ext
    funext x
    rcases F.essSurj x with ⟨y, γ⟩
    have hy : f1.1 (F.onObj y) = f2.1 (F.onObj y) := congrFun (congrArg Subtype.val h) y
    rw [← f1.2 γ, ← f2.2 γ, hy]
  · intro h
    refine ⟨⟨fun x => h.1 (F.essSurj x).1, fun {x1 x2} α => ?_⟩, Subtype.ext ?_⟩
    · exact h.2 (F.full (G.comp (F.essSurj x1).2 (G.comp α (G.inv (F.essSurj x2).2))))
    · funext y
      change h.1 (F.essSurj (F.onObj y)).1 = h.1 y
      exact h.2 (F.full (F.essSurj (F.onObj y)).2)

/-! ### 4. Equivariant Thom Isomorphism (Part 3a) -/

private def thomInvCohom {m : Nat} {G : FinGroup m} {r : Nat} {CX CE : GQCochain G}
    (T : ThomData G r CX CE) (i : Nat) :
    Cohom (invCochain CX.toGAbCochain) i →
    Cohom (invCochain CE.toGAbCochain) (r + i) :=
  Quot.lift
    (fun x => cohomMk (invCochain CE.toGAbCochain) (r + i)
      ⟨⟨T.thom i x.1.1, fun g => by
         let x0 : (CX.obj i).carrier := x.1.1
         have hxg : (CX.action i).act g x0 = x0 := x.1.2 g
         change (CE.action (r + i)).act g (T.thom i x0) = T.thom i x0
         rw [← T.thom_equiv i g x0, hxg]⟩,
       Subtype.ext (by
         let x0 : (CX.obj i).carrier := x.1.1
         change CE.d (r + i) (T.thom i x0) = (CE.obj (r + (i + 1))).zero
         rw [← T.thom_d i x0]
         have hx : CX.d i x0 = (CX.obj (i + 1)).zero := congrArg Subtype.val x.2
         rw [hx]
         exact hom_zero (A := (CX.obj (i + 1)).toAbGrp) (B := (CE.obj (r + (i + 1))).toAbGrp)
           (T.thom (i + 1)) (T.thom_add (i + 1)))⟩)
    (fun x y hxy => Quot.sound (by
      let x0 : (CX.obj i).carrier := x.1.1
      let y0 : (CX.obj i).carrier := y.1.1
      have hneg : ∀ z, T.thom i ((CX.obj i).neg z) = (CE.obj (r + i)).neg (T.thom i z) :=
        hom_neg (A := (CX.obj i).toAbGrp) (B := (CE.obj (r + i)).toAbGrp) (T.thom i) (T.thom_add i)
      cases i with
      | zero =>
        have hxy0 : x0 = y0 := ab_eq_of_sub_zero (CX.obj 0).toAbGrp (congrArg Subtype.val hxy)
        have hzero : (CE.obj (r + 0)).add (T.thom 0 x0) ((CE.obj (r + 0)).neg (T.thom 0 y0)) =
            (CE.obj (r + 0)).zero := by
          rw [hxy0, ab_add_right_neg]
        cases r with
        | zero => exact Subtype.ext hzero
        | succ r' =>
          refine ⟨((invCochain CE.toGAbCochain).obj r').zero, Subtype.ext ?_⟩
          change CE.d r' (CE.obj r').zero =
            (CE.obj (r' + 1)).add (T.thom 0 x0) ((CE.obj (r' + 1)).neg (T.thom 0 y0))
          rw [hom_zero (A := (CE.obj r').toAbGrp) (B := (CE.obj (r' + 1)).toAbGrp)
            (CE.d r') (CE.d_add r'), hzero]
      | succ k =>
        rcases hxy with ⟨b, hb⟩
        let b0 : (CX.obj k).carrier := b.1
        refine ⟨⟨T.thom k b0, fun g => by
          have hbg : (CX.action k).act g b0 = b0 := b.2 g
          change (CE.action (r + k)).act g (T.thom k b0) = T.thom k b0
          rw [← T.thom_equiv k g b0, hbg]⟩, Subtype.ext ?_⟩
        change CE.d (r + k) (T.thom k b0) =
          (CE.obj (r + (k + 1))).add (T.thom (k + 1) x0)
            ((CE.obj (r + (k + 1))).neg (T.thom (k + 1) y0))
        rw [← T.thom_d k b0]
        have hb' : CX.d k b0 = (CX.obj (k + 1)).add x0 ((CX.obj (k + 1)).neg y0) :=
          congrArg Subtype.val hb
        rw [hb', T.thom_add (k + 1) x0 ((CX.obj (k + 1)).neg y0), hneg y0]))

private theorem pushInvCohom_thom {m : Nat} {G : FinGroup m} {r : Nat}
    {CX CE : GQCochain G} (T : ThomData G r CX CE) (i : Nat)
    (c : Cohom (invCochain CX.toGAbCochain) i) :
    pushInvCohom T i (thomInvCohom T i c) = c := by
  induction c using Quot.ind with
  | _ x =>
    apply Quot.sound
    let x0 : (CX.obj i).carrier := x.1.1
    have hcoc : IsCocycle CX.toGAbCochain.toAbCochain i x0 := congrArg Subtype.val x.2
    have hcob := T.push_thom_cohom i ⟨x0, hcoc⟩
    have hinv : IsInvariant G (CX.obj i).toAbGrp (CX.action i)
        ((CX.obj i).add (T.push i (T.thom i x0)) ((CX.obj i).neg x0)) := by
      intro g
      have hxg : (CX.action i).act g x0 = x0 := x.1.2 g
      rw [(CX.action i).act_add, ← T.push_equiv i g (T.thom i x0), ← T.thom_equiv i g x0, hxg,
          hom_neg (A := (CX.obj i).toAbGrp) (B := (CX.obj i).toAbGrp)
            ((CX.action i).act g) ((CX.action i).act_add g), hxg]
    exact isCoboundary_inv_of_coboundary G CX i _ hinv hcob

private theorem thom_pushInvCohom {m : Nat} {G : FinGroup m} {r : Nat}
    {CX CE : GQCochain G} (T : ThomData G r CX CE) (i : Nat)
    (c : Cohom (invCochain CE.toGAbCochain) (r + i)) :
    thomInvCohom T i (pushInvCohom T i c) = c := by
  induction c using Quot.ind with
  | _ x =>
    apply Quot.sound
    let x0 : (CE.obj (r + i)).carrier := x.1.1
    have hcoc : IsCocycle CE.toGAbCochain.toAbCochain (r + i) x0 := congrArg Subtype.val x.2
    have hcob := T.thom_push_cohom i ⟨x0, hcoc⟩
    have hinv : IsInvariant G (CE.obj (r + i)).toAbGrp (CE.action (r + i))
        ((CE.obj (r + i)).add (T.thom i (T.push i x0)) ((CE.obj (r + i)).neg x0)) := by
      intro g
      have hxg : (CE.action (r + i)).act g x0 = x0 := x.1.2 g
      rw [(CE.action (r + i)).act_add, ← T.thom_equiv i g (T.push i x0), ← T.push_equiv i g x0, hxg,
          hom_neg (A := (CE.obj (r + i)).toAbGrp) (B := (CE.obj (r + i)).toAbGrp)
            ((CE.action (r + i)).act g) ((CE.action (r + i)).act_add g), hxg]
    exact isCoboundary_inv_of_coboundary G CE (r + i) _ hinv hcob

private theorem pushInvCohom_bijective {m : Nat} (G : FinGroup m) (r : Nat)
    (CX CE : GQCochain G) (T : ThomData G r CX CE) (i : Nat) :
    IsBijective (pushInvCohom T i) := by
  constructor
  · intro x y h
    have h1 := congrArg (thomInvCohom T i) h
    rw [thom_pushInvCohom T i x, thom_pushInvCohom T i y] at h1
    exact h1
  · intro y
    exact ⟨thomInvCohom T i y, pushInvCohom_thom T i y⟩

/-! ### 5. Concrete Construction of `Q` as a Non-Trivial `QVec` (Part 3b) -/

private structure RatPre where
  num : Int
  den : Nat
  pos : 0 < den

private def RatRel (a b : RatPre) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private def RatQ : Type := Quot RatRel

private def ratMk (p : Int) (q : Nat) (hq : 0 < q) : RatQ :=
  Quot.mk RatRel ⟨p, q, hq⟩

private theorem ratRel_refl (a : RatPre) : RatRel a a := rfl

private theorem ratRel_symm {a b : RatPre} (h : RatRel a b) : RatRel b a := h.symm

private theorem ratRel_trans {a b c : RatPre} (h1 : RatRel a b) (h2 : RatRel b c) :
    RatRel a c := by
  unfold RatRel at h1 h2 ⊢
  have hbpos : (b.den : Int) ≠ 0 := by
    have hbp := b.pos
    omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbpos hmul

private theorem rat_exact {a b : RatPre} (h : Quot.mk RatRel a = Quot.mk RatRel b) :
    RatRel a b :=
  quot_exact_of_equiv ratRel_refl ratRel_symm ratRel_trans h

private def ratAddPre (a b : RatPre) : RatPre :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.pos b.pos⟩

private theorem ratAddPre_congr_left {a1 a2 : RatPre} (b : RatPre) (h : RatRel a1 a2) :
    RatRel (ratAddPre a1 b) (ratAddPre a2 b) := by
  unfold RatRel at h
  unfold RatRel ratAddPre
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b.den : Int) * ((a2.den : Int) * (b.den : Int)) =
      a2.num * (b.den : Int) * ((a1.den : Int) * (b.den : Int)) := by
    calc a1.num * (b.den : Int) * ((a2.den : Int) * (b.den : Int))
        = (a1.num * (a2.den : Int)) * ((b.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (b.den : Int) (a2.den : Int),
                Int.mul_comm (b.den : Int) (a2.den : Int), Int.mul_assoc, ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b.den : Int) * (b.den : Int)) := by rw [h]
      _ = a2.num * (b.den : Int) * ((a1.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (a1.den : Int) (b.den : Int),
                Int.mul_comm (a1.den : Int) (b.den : Int), Int.mul_assoc, ← Int.mul_assoc,
                Int.mul_comm (b.den : Int) (a1.den : Int)]
  have h2 : b.num * (a1.den : Int) * ((a2.den : Int) * (b.den : Int)) =
      b.num * (a2.den : Int) * ((a1.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (a1.den : Int),
        Int.mul_comm (a1.den : Int) (a2.den : Int), Int.mul_assoc]
  rw [h1, h2]

private theorem ratAddPre_comm (a b : RatPre) : RatRel (ratAddPre a b) (ratAddPre b a) := by
  unfold RatRel ratAddPre
  dsimp only
  rw [Int.natCast_mul, Int.natCast_mul,
      Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int)),
      Int.mul_comm (b.den : Int) (a.den : Int)]

private def ratAdd (x y : RatQ) : RatQ :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk RatRel (ratAddPre a b))
      (fun b1 b2 hb => Quot.sound (ratRel_trans (ratAddPre_comm a b1)
        (ratRel_trans (ratAddPre_congr_left a hb) (ratAddPre_comm b2 a)))) y)
    (fun a1 a2 ha => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (ratAddPre_congr_left b ha)) x

private def ratNeg (x : RatQ) : RatQ :=
  Quot.lift (fun a => Quot.mk RatRel ⟨-a.num, a.den, a.pos⟩)
    (fun a1 a2 ha => Quot.sound (by
      unfold RatRel at ha ⊢
      dsimp only
      rw [Int.neg_mul, Int.neg_mul, ha])) x

private def ratDivPos (m : Nat) (hm : 0 < m) (x : RatQ) : RatQ :=
  Quot.lift (fun a => Quot.mk RatRel ⟨a.num, m * a.den, Nat.mul_pos hm a.pos⟩)
    (fun a1 a2 ha => Quot.sound (by
      unfold RatRel at ha ⊢
      dsimp only
      rw [Int.natCast_mul, Int.natCast_mul]
      calc a1.num * ((m : Int) * (a2.den : Int))
          = (m : Int) * (a1.num * (a2.den : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm a1.num (m : Int), Int.mul_assoc]
        _ = (m : Int) * (a2.num * (a1.den : Int)) := by rw [ha]
        _ = a2.num * ((m : Int) * (a1.den : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (m : Int) a2.num, Int.mul_assoc])) x

private theorem rat_nsmul_mk (k : Nat) (a : RatPre) :
    nsmul (ratMk 0 1 (by omega)) ratAdd k (Quot.mk RatRel a) =
      Quot.mk RatRel ⟨(k : Int) * a.num, a.den, a.pos⟩ := by
  induction k with
  | zero =>
    apply Quot.sound
    unfold RatRel
    simp
  | succ k ih =>
    change ratAdd (nsmul (ratMk 0 1 (by omega)) ratAdd k (Quot.mk RatRel a)) (Quot.mk RatRel a) =
      Quot.mk RatRel ⟨((k + 1 : Nat) : Int) * a.num, a.den, a.pos⟩
    rw [ih]
    apply Quot.sound
    unfold RatRel ratAddPre
    dsimp only
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_one,
        Int.add_mul ((k : Int) * a.num * (a.den : Int)),
        Int.add_mul (k : Int) 1 a.num, Int.one_mul,
        Int.add_mul ((k : Int) * a.num) a.num ((a.den : Int) * (a.den : Int)),
        Int.mul_assoc ((k : Int) * a.num), Int.mul_assoc a.num]

private def ratQVec : QVec where
  carrier := RatQ
  zero := ratMk 0 1 (by omega)
  add := ratAdd
  neg := ratNeg
  add_assoc x y z := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          unfold RatRel ratAddPre
          dsimp only
          rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
              Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
              Int.add_assoc]
          have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
            rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int),
                Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
          have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
            rw [Int.mul_assoc b.num (a.den : Int) (c.den : Int),
                Int.mul_comm (a.den : Int) (c.den : Int),
                ← Int.mul_assoc b.num (c.den : Int) (a.den : Int),
                Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
          have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
            rw [Int.mul_assoc c.num (b.den : Int) (a.den : Int),
                Int.mul_comm (b.den : Int) (a.den : Int),
                Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
          rw [h1, h2, h3]
  zero_add x := by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      unfold RatRel ratAddPre
      simp
  add_comm x y := by
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (ratAddPre_comm a b)
  add_left_neg x := by
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      unfold RatRel ratAddPre
      dsimp only
      rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  divPos := ratDivPos
  nsmul_divPos m hm x := by
    induction x using Quot.ind with
    | _ a =>
      change nsmul (ratMk 0 1 (by omega)) ratAdd m
        (Quot.mk RatRel ⟨a.num, m * a.den, Nat.mul_pos hm a.pos⟩) = Quot.mk RatRel a
      rw [rat_nsmul_mk]
      apply Quot.sound
      unfold RatRel
      dsimp only
      rw [Int.natCast_mul]
      calc (m : Int) * a.num * (a.den : Int)
          = a.num * (m : Int) * (a.den : Int) := by rw [Int.mul_comm (m : Int) a.num]
        _ = a.num * ((m : Int) * (a.den : Int)) := by rw [Int.mul_assoc]
  divPos_nsmul m hm x := by
    induction x using Quot.ind with
    | _ a =>
      change ratDivPos m hm (nsmul (ratMk 0 1 (by omega)) ratAdd m (Quot.mk RatRel a)) =
        Quot.mk RatRel a
      rw [rat_nsmul_mk]
      apply Quot.sound
      unfold RatRel
      dsimp only
      rw [Int.natCast_mul]
      calc (m : Int) * a.num * (a.den : Int)
          = a.num * (m : Int) * (a.den : Int) := by rw [Int.mul_comm (m : Int) a.num]
        _ = a.num * ((m : Int) * (a.den : Int)) := by rw [Int.mul_assoc]

private theorem exists_nontrivial_qvec : ∃ V : QVec, ∃ x : V.carrier, x ≠ V.zero := by
  refine ⟨ratQVec, ratMk 1 1 (by omega), fun h => ?_⟩
  have hr := rat_exact h
  simp [RatRel] at hr

/-! ### 6. Orientation Sharpness & Integral Coefficient Sharpness (Parts 3c & 4) -/

private theorem unorientedLine_no_bijection (V : QVec) (hV : ∃ x : V.carrier, x ≠ V.zero) :
    ¬ ∃ f : Cohom (invCochain (unorientedLineComplex V).toGAbCochain) 1 →
            Cohom (invCochain (pointComplex V).toGAbCochain) 0,
      IsBijective f := by
  rcases hV with ⟨v, hv⟩
  rintro ⟨f, _, hsurj⟩
  have hsub : ∀ c1 c2 : Cohom (invCochain (unorientedLineComplex V).toGAbCochain) 1, c1 = c2 := by
    intro c1 c2
    induction c1 using Quot.ind with
    | _ x =>
      induction c2 using Quot.ind with
      | _ y =>
        let xv0 : V.carrier := x.1.1
        let yv0 : V.carrier := y.1.1
        have hx0 : xv0 = V.zero := by
          have hact : V.neg xv0 = xv0 := x.1.2 ⟨1, by omega⟩
          have h2 : nsmul V.zero V.add 2 xv0 = V.zero := by
            calc V.add (V.add V.zero xv0) xv0 = V.add xv0 xv0 := by rw [V.zero_add]
              _ = V.add (V.neg xv0) xv0 := by rw [hact]
              _ = V.zero := V.add_left_neg xv0
          have h3 := congrArg (V.divPos 2 (by omega)) h2
          rw [V.divPos_nsmul, qvec_divPos_zero] at h3
          exact h3
        have hy0 : yv0 = V.zero := by
          have hact : V.neg yv0 = yv0 := y.1.2 ⟨1, by omega⟩
          have h2 : nsmul V.zero V.add 2 yv0 = V.zero := by
            calc V.add (V.add V.zero yv0) yv0 = V.add yv0 yv0 := by rw [V.zero_add]
              _ = V.add (V.neg yv0) yv0 := by rw [hact]
              _ = V.zero := V.add_left_neg yv0
          have h3 := congrArg (V.divPos 2 (by omega)) h2
          rw [V.divPos_nsmul, qvec_divPos_zero] at h3
          exact h3
        exact congrArg (cohomMk (invCochain (unorientedLineComplex V).toGAbCochain) 1)
          (Subtype.ext (Subtype.ext (hx0.trans hy0.symm)))
  let c0 : Cohom (invCochain (pointComplex V).toGAbCochain) 0 :=
    cohomMk (invCochain (pointComplex V).toGAbCochain) 0 ⟨⟨V.zero, fun _ => rfl⟩, rfl⟩
  let cv : Cohom (invCochain (pointComplex V).toGAbCochain) 0 :=
    cohomMk (invCochain (pointComplex V).toGAbCochain) 0 ⟨⟨v, fun _ => rfl⟩, rfl⟩
  rcases hsurj c0 with ⟨x0, hx0⟩
  rcases hsurj cv with ⟨xv, hxv⟩
  have hEq : cv = c0 := by
    rw [← hxv, ← hx0, hsub xv x0]
  have hrel := cohom_exact (invCochain (pointComplex V).toGAbCochain) 0 hEq
  have hv0 : V.add v (V.neg V.zero) = V.zero := congrArg Subtype.val hrel
  rw [ab_neg_zero V.toAbGrp, ab_add_zero V.toAbGrp] at hv0
  exact hv hv0

private theorem intSwap_cohomInv_subsingleton (c1 c2 : CohomInv intSwapComplex 1) : c1 = c2 := by
  apply Subtype.ext
  rcases c1 with ⟨a1, _⟩
  rcases c2 with ⟨a2, _⟩
  induction a1 using Quot.ind with
  | _ x =>
    induction a2 using Quot.ind with
    | _ y =>
      apply Quot.sound
      let x0 : Int := x.1
      let y0 : Int := y.1
      refine ⟨(x0 - y0, 0), ?_⟩
      change (x0 - y0) + 0 = x0 + (-y0)
      omega

private theorem intSwap_invCohom_nontrivial :
    ∃ a b : Cohom (invCochain intSwapComplex) 1, a ≠ b := by
  let a : Cohom (invCochain intSwapComplex) 1 :=
    cohomMk (invCochain intSwapComplex) 1 ⟨⟨(0 : Int), fun _ => rfl⟩, rfl⟩
  let b : Cohom (invCochain intSwapComplex) 1 :=
    cohomMk (invCochain intSwapComplex) 1 ⟨⟨(1 : Int), fun _ => rfl⟩, rfl⟩
  refine ⟨a, b, fun h => ?_⟩
  have hrel := cohom_exact (invCochain intSwapComplex) 1 h
  rcases hrel with ⟨⟨⟨p, q⟩, hpq⟩, hdpq⟩
  have hswap : (q, p) = (p, q) := hpq ⟨1, by omega⟩
  have hqp : q = p := congrArg Prod.fst hswap
  have hsum : p + q = (0 : Int) + (-(1 : Int)) := congrArg Subtype.val hdpq
  omega

private theorem intSwap_not_injective : ¬ IsInjective (inclCohom intSwapComplex 1) := by
  intro hinj
  rcases intSwap_invCohom_nontrivial with ⟨a, b, hab⟩
  exact hab (hinj a b (intSwap_cohomInv_subsingleton _ _))

private theorem intSwap_no_bijection :
    ¬ ∃ f : Cohom (invCochain intSwapComplex) 1 → CohomInv intSwapComplex 1, IsBijective f := by
  rintro ⟨f, hinj, _⟩
  rcases intSwap_invCohom_nontrivial with ⟨a, b, hab⟩
  exact hab (hinj a b (intSwap_cohomInv_subsingleton _ _))

end OMA.P_mo_347375

theorem OMA.solution : type_of% @OMA.S_mo_347375.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m G C
    exact ⟨fun i x => OMA.P_mo_347375.reynolds_invariant G (C.obj i) (C.action i) x,
           fun i x hx => OMA.P_mo_347375.reynolds_of_invariant G (C.obj i) (C.action i) x hx,
           fun i x => OMA.P_mo_347375.reynolds_idem G (C.obj i) (C.action i) x,
           fun i x => OMA.P_mo_347375.reynolds_d G C i x,
           fun i => OMA.P_mo_347375.inclCohom_bijective G C i⟩
  · intro G V
    exact OMA.P_mo_347375.coarsePullback_bijective G V
  · intro H G F V
    exact OMA.P_mo_347375.pullbackInvSection_bijective F V
  · intro m G r CX CE T i
    exact OMA.P_mo_347375.pushInvCohom_bijective G r CX CE T i
  · exact OMA.P_mo_347375.exists_nontrivial_qvec
  · intro V hV
    exact OMA.P_mo_347375.unorientedLine_no_bijection V hV
  · exact OMA.P_mo_347375.intSwap_not_injective
  · exact OMA.P_mo_347375.intSwap_no_bijection
