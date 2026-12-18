import OMAStatements.S_mo_416066

namespace OMA.S_mo_416066

/-! ## Section 1: Basic Field & Vector Space Lemmas -/

private lemma df_add_zero {K : Type} [DecField K] (a : K) :
    DecField.add a DecField.zero = a := by
  rw [DecField.add_comm, DecField.zero_add]

private lemma df_add_right_neg {K : Type} [DecField K] (a : K) :
    DecField.add a (DecField.neg a) = DecField.zero := by
  rw [DecField.add_comm, DecField.add_left_neg]

private lemma df_neg_zero {K : Type} [DecField K] :
    DecField.neg (DecField.zero (K := K)) = DecField.zero := by
  have h := DecField.add_left_neg (DecField.zero (K := K))
  rw [df_add_zero] at h
  exact h

private lemma df_neg_neg {K : Type} [DecField K] (a : K) :
    DecField.neg (DecField.neg a) = a := by
  have h := congrArg (DecField.add (DecField.neg (DecField.neg a))) (DecField.add_left_neg a)
  rw [← DecField.add_assoc, DecField.add_left_neg, DecField.zero_add, df_add_zero] at h
  exact h.symm

private lemma df_neg_add {K : Type} [DecField K] (a b : K) :
    DecField.neg (DecField.add a b) = DecField.add (DecField.neg a) (DecField.neg b) := by
  have hs : DecField.add (DecField.add (DecField.neg a) (DecField.neg b)) (DecField.add a b) =
      DecField.zero := by
    rw [DecField.add_assoc, ← DecField.add_assoc (DecField.neg b) a b,
        DecField.add_comm (DecField.neg b) a, DecField.add_assoc a (DecField.neg b) b,
        DecField.add_left_neg, df_add_zero, DecField.add_left_neg]
  have h := congrArg (DecField.add (DecField.neg (DecField.add a b))) hs
  rw [DecField.add_comm (DecField.neg (DecField.add a b)) (DecField.add _ _),
      DecField.add_assoc, df_add_right_neg, df_add_zero, df_add_zero] at h
  exact h.symm

private lemma df_mul_zero {K : Type} [DecField K] (a : K) :
    DecField.mul a DecField.zero = DecField.zero := by
  have h0 : DecField.mul a DecField.zero =
      DecField.add (DecField.mul a DecField.zero) (DecField.mul a DecField.zero) := by
    rw [← DecField.left_distrib, DecField.zero_add]
  have h1 := congrArg (DecField.add (DecField.neg (DecField.mul a DecField.zero))) h0
  rw [DecField.add_left_neg, ← DecField.add_assoc, DecField.add_left_neg, DecField.zero_add] at h1
  exact h1.symm

private lemma df_zero_mul {K : Type} [DecField K] (a : K) :
    DecField.mul DecField.zero a = DecField.zero := by
  rw [DecField.mul_comm, df_mul_zero]

private lemma df_mul_one {K : Type} [DecField K] (a : K) :
    DecField.mul a DecField.one = a := by
  rw [DecField.mul_comm, DecField.one_mul]

private lemma df_right_distrib {K : Type} [DecField K] (a b c : K) :
    DecField.mul (DecField.add a b) c = DecField.add (DecField.mul a c) (DecField.mul b c) := by
  rw [DecField.mul_comm, DecField.left_distrib, DecField.mul_comm c a, DecField.mul_comm c b]

private lemma df_neg_mul {K : Type} [DecField K] (a b : K) :
    DecField.mul (DecField.neg a) b = DecField.neg (DecField.mul a b) := by
  have h0 : DecField.add (DecField.mul (DecField.neg a) b) (DecField.mul a b) = DecField.zero := by
    rw [← df_right_distrib, DecField.add_left_neg, df_zero_mul]
  have h1 := congrArg (DecField.add (DecField.neg (DecField.mul a b))) h0
  rw [DecField.add_comm (DecField.neg (DecField.mul a b)) (DecField.add _ _),
      DecField.add_assoc, df_add_right_neg, df_add_zero, df_add_zero] at h1
  exact h1

private lemma df_mul_neg {K : Type} [DecField K] (a b : K) :
    DecField.mul a (DecField.neg b) = DecField.neg (DecField.mul a b) := by
  rw [DecField.mul_comm, df_neg_mul, DecField.mul_comm]

private lemma df_inv_mul_cancel {K : Type} [DecField K] (a : K) (ha : a ≠ DecField.zero) :
    DecField.mul (DecField.inv a) a = DecField.one := by
  rw [DecField.mul_comm, DecField.mul_inv_cancel a ha]

private def intCast {K : Type} [DecField K] : Int → K
  | Int.ofNat n => natCast n
  | Int.negSucc n => DecField.neg (natCast (n + 1))

private lemma natCast_add {K : Type} [DecField K] (m n : Nat) :
    natCast (K := K) (m + n) = DecField.add (natCast m) (natCast n) := by
  induction n with
  | zero => exact (df_add_zero _).symm
  | succ n ih =>
    change DecField.add (natCast (m + n)) DecField.one = DecField.add (natCast m) (DecField.add (natCast n) DecField.one)
    rw [ih, DecField.add_assoc]

private lemma intCast_neg {K : Type} [DecField K] (z : Int) :
    intCast (K := K) (-z) = DecField.neg (intCast z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact df_neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change natCast (n + 1) = DecField.neg (DecField.neg (natCast (n + 1)))
    exact (df_neg_neg _).symm

private lemma intCast_add {K : Type} [DecField K] (a b : Int) :
    intCast (K := K) (a + b) = DecField.add (intCast a) (intCast b) := by
  have hsub : ∀ m n : Nat,
      intCast (K := K) (Int.subNatNat m n) = DecField.add (natCast m) (DecField.neg (natCast n)) := by
    intro m n
    unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hle : n ≤ m := Nat.le_of_sub_eq_zero h
      have hmn : m = (m - n) + n := (Nat.sub_add_cancel hle).symm
      change natCast (m - n) = DecField.add (natCast m) (DecField.neg (natCast n))
      have hstep : DecField.add (natCast (K := K) m) (DecField.neg (natCast n)) =
          DecField.add (DecField.add (natCast (m - n)) (natCast n)) (DecField.neg (natCast n)) := by
        rw [← natCast_add, ← hmn]
      rw [hstep, DecField.add_assoc, df_add_right_neg, df_add_zero]
    | succ k =>
      have hlt : m < n := Nat.lt_of_sub_eq_succ h
      have hnm : n = (k + 1) + m := by omega
      change DecField.neg (natCast (k + 1)) = DecField.add (natCast m) (DecField.neg (natCast n))
      have hstep : DecField.add (natCast (K := K) m) (DecField.neg (natCast n)) =
          DecField.add (natCast m) (DecField.add (DecField.neg (natCast (k + 1))) (DecField.neg (natCast m))) := by
        rw [← df_neg_add, ← natCast_add, ← hnm]
      rw [hstep, DecField.add_comm (DecField.neg (natCast (k + 1))) (DecField.neg (natCast m)),
          ← DecField.add_assoc, df_add_right_neg, DecField.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact natCast_add m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, DecField.add_comm]
      exact hsub n (m + 1)
    | negSucc n =>
      change DecField.neg (natCast (K := K) (m + n + 1 + 1)) =
        DecField.add (DecField.neg (natCast (K := K) (m + 1))) (DecField.neg (natCast (K := K) (n + 1)))
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, natCast_add, df_neg_add]

private lemma vs_add_zero {K : Type} [DecField K] (V : VSpace K) (x : V.Carrier) :
    V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma vs_add_right_neg {K : Type} [DecField K] (V : VSpace K) (x : V.Carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private lemma vs_neg_add {K : Type} [DecField K] (V : VSpace K) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  have hs : V.add (V.add (V.neg x) (V.neg y)) (V.add x y) = V.zero := by
    rw [V.add_assoc, ← V.add_assoc (V.neg y) x y, V.add_comm (V.neg y) x,
        V.add_assoc x (V.neg y) y, V.add_left_neg, vs_add_zero, V.add_left_neg]
  have h := congrArg (V.add (V.neg (V.add x y))) hs
  rw [V.add_comm (V.neg (V.add x y)) (V.add _ _), V.add_assoc,
      vs_add_right_neg, vs_add_zero, vs_add_zero] at h
  exact h.symm

private lemma vs_smul_zero {K : Type} [DecField K] (V : VSpace K) (a : K) :
    V.smul a V.zero = V.zero := by
  have h0 : V.smul a V.zero = V.add (V.smul a V.zero) (V.smul a V.zero) := by
    rw [← V.smul_add, V.zero_add]
  have h1 := congrArg (V.add (V.neg (V.smul a V.zero))) h0
  rw [V.add_left_neg, ← V.add_assoc, V.add_left_neg, V.zero_add] at h1
  exact h1.symm

private lemma vs_zero_smul {K : Type} [DecField K] (V : VSpace K) (x : V.Carrier) :
    V.smul DecField.zero x = V.zero := by
  have h0 : V.smul DecField.zero x = V.add (V.smul DecField.zero x) (V.smul DecField.zero x) := by
    rw [← V.add_smul, DecField.zero_add]
  have h1 := congrArg (V.add (V.neg (V.smul DecField.zero x))) h0
  rw [V.add_left_neg, ← V.add_assoc, V.add_left_neg, V.zero_add] at h1
  exact h1.symm

private lemma vs_neg_smul {K : Type} [DecField K] (V : VSpace K) (a : K) (x : V.Carrier) :
    V.smul (DecField.neg a) x = V.neg (V.smul a x) := by
  have h0 : V.add (V.smul (DecField.neg a) x) (V.smul a x) = V.zero := by
    rw [← V.add_smul, DecField.add_left_neg, vs_zero_smul]
  have h1 := congrArg (V.add (V.neg (V.smul a x))) h0
  rw [V.add_comm (V.neg (V.smul a x)) (V.add _ _), V.add_assoc,
      vs_add_right_neg, vs_add_zero, vs_add_zero] at h1
  exact h1

private lemma vs_add_eq_zero_iff {K : Type} [DecField K] (V : VSpace K) (x y : V.Carrier) :
    V.add x (V.neg y) = V.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => V.add z y) h
    rw [V.add_assoc, V.add_left_neg, vs_add_zero, V.zero_add] at h1
    exact h1
  · intro h; rw [h, vs_add_right_neg]

private lemma linMap_zero {K : Type} [DecField K] {U V : VSpace K} (f : LinMap U V) :
    f.toFun U.zero = V.zero := by
  have h0 : f.toFun U.zero = V.add (f.toFun U.zero) (f.toFun U.zero) := by
    rw [← f.map_add, U.zero_add]
  have h1 := congrArg (V.add (V.neg (f.toFun U.zero))) h0
  rw [V.add_left_neg, ← V.add_assoc, V.add_left_neg, V.zero_add] at h1
  exact h1.symm

private lemma linMap_neg {K : Type} [DecField K] {U V : VSpace K} (f : LinMap U V) (x : U.Carrier) :
    f.toFun (U.neg x) = V.neg (f.toFun x) := by
  have h0 : V.add (f.toFun (U.neg x)) (f.toFun x) = V.zero := by
    rw [← f.map_add, U.add_left_neg, linMap_zero]
  have h1 := congrArg (V.add (V.neg (f.toFun x))) h0
  rw [V.add_comm (V.neg (f.toFun x)) (V.add _ _), V.add_assoc,
      vs_add_right_neg, vs_add_zero, vs_add_zero] at h1
  exact h1

private def linMapComp {K : Type} [DecField K] {U V W : VSpace K}
    (g : LinMap V W) (f : LinMap U V) : LinMap U W where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun a x => by rw [f.map_smul, g.map_smul]

private def linEquivRefl {K : Type} [DecField K] (U : VSpace K) : LinEquiv U U where
  toLinMap := { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def linEquivSymm {K : Type} [DecField K] {U V : VSpace K} (e : LinEquiv U V) : LinEquiv V U where
  toLinMap := {
    toFun := e.invFun
    map_add := fun x y => by
      have h : e.toLinMap.toFun (e.invFun (V.add x y)) =
          e.toLinMap.toFun (U.add (e.invFun x) (e.invFun y)) := by
        rw [e.right_inv, e.toLinMap.map_add, e.right_inv, e.right_inv]
      have h1 := congrArg e.invFun h
      rw [e.left_inv, e.left_inv] at h1
      exact h1
    map_smul := fun a x => by
      have h : e.toLinMap.toFun (e.invFun (V.smul a x)) =
          e.toLinMap.toFun (U.smul a (e.invFun x)) := by
        rw [e.right_inv, e.toLinMap.map_smul, e.right_inv]
      have h1 := congrArg e.invFun h
      rw [e.left_inv, e.left_inv] at h1
      exact h1
  }
  invFun := e.toLinMap.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def linEquivTrans {K : Type} [DecField K] {U V W : VSpace K}
    (e₁ : LinEquiv U V) (e₂ : LinEquiv V W) : LinEquiv U W where
  toLinMap := linMapComp e₂.toLinMap e₁.toLinMap
  invFun := fun z => e₁.invFun (e₂.invFun z)
  left_inv := fun x => by change e₁.invFun (e₂.invFun (e₂.toLinMap.toFun (e₁.toLinMap.toFun x))) = x; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by change e₂.toLinMap.toFun (e₁.toLinMap.toFun (e₁.invFun (e₂.invFun z))) = z; rw [e₁.right_inv, e₂.right_inv]

/-! ## Section 3: Constructive Linear Algebra Engine over DecField K -/

private def zeroSpaceEquiv {K : Type} [DecField K] : LinEquiv (zeroSpace K) (FinSpace K 0) where
  toLinMap := {
    toFun := fun _ i => Fin.elim0 i
    map_add := fun _ _ => funext fun i => Fin.elim0 i
    map_smul := fun _ _ => funext fun i => Fin.elim0 i
  }
  invFun := fun _ => PUnit.unit
  left_inv := fun _ => rfl
  right_inv := fun _ => funext fun i => Fin.elim0 i

private def scalarSpaceEquiv {K : Type} [DecField K] : LinEquiv (scalarSpace K) (FinSpace K 1) where
  toLinMap := {
    toFun := fun c _ => c
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invFun := fun f => f ⟨0, Nat.zero_lt_one⟩
  left_inv := fun _ => rfl
  right_inv := fun f => funext fun i => by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [hi]

private def prodFinSpaceEquiv {K : Type} [DecField K] (m n : Nat) :
    LinEquiv (vProd (FinSpace K m) (FinSpace K n)) (FinSpace K (m + n)) where
  toLinMap := {
    toFun := fun p i =>
      if h : i.val < m then p.1 ⟨i.val, h⟩
      else p.2 ⟨i.val - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩
    map_add := fun p q => funext fun i => by
      by_cases h : i.val < m <;> simp [h, FinSpace, vProd]
    map_smul := fun a p => funext fun i => by
      by_cases h : i.val < m <;> simp [h, FinSpace, vProd]
  }
  invFun := fun f =>
    (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩,
     fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)
  left_inv := fun p => Prod.ext
    (funext fun i => by simp [i.isLt])
    (funext fun j => by
      have hnot : ¬ (m + j.val < m) := Nat.not_lt.mpr (Nat.le_add_right m j.val)
      simp [hnot, Nat.add_sub_cancel_left])
  right_inv := fun f => funext fun i => by
    by_cases h : i.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1
      apply Fin.ext
      exact Nat.add_sub_cancel' (Nat.le_of_not_lt h)

private def prodCongrEquiv {K : Type} [DecField K] {U₁ U₂ V₁ V₂ : VSpace K}
    (e₁ : LinEquiv U₁ V₁) (e₂ : LinEquiv U₂ V₂) :
    LinEquiv (vProd U₁ U₂) (vProd V₁ V₂) where
  toLinMap := {
    toFun := fun p => (e₁.toLinMap.toFun p.1, e₂.toLinMap.toFun p.2)
    map_add := fun p q => Prod.ext (e₁.toLinMap.map_add p.1 q.1) (e₂.toLinMap.map_add p.2 q.2)
    map_smul := fun a p => Prod.ext (e₁.toLinMap.map_smul a p.1) (e₂.toLinMap.map_smul a p.2)
  }
  invFun := fun q => (e₁.invFun q.1, e₂.invFun q.2)
  left_inv := fun p => Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv := fun q => Prod.ext (e₁.right_inv q.1) (e₂.right_inv q.2)

private def vKerCongr {K : Type} [DecField K] {U₁ U₂ V₁ V₂ : VSpace K}
    (eU : LinEquiv U₁ U₂) (eV : LinEquiv V₁ V₂) (f : LinMap U₁ V₁) :
    LinEquiv (vKer f) (vKer (linMapComp eV.toLinMap (linMapComp f (linEquivSymm eU).toLinMap))) where
  toLinMap := {
    toFun := fun x => ⟨eU.toLinMap.toFun x.1, by
      change eV.toLinMap.toFun (f.toFun (eU.invFun (eU.toLinMap.toFun x.1))) = V₂.zero
      rw [eU.left_inv, x.2, linMap_zero]⟩
    map_add := fun x y => Subtype.ext (eU.toLinMap.map_add x.1 y.1)
    map_smul := fun a x => Subtype.ext (eU.toLinMap.map_smul a x.1)
  }
  invFun := fun y => ⟨eU.invFun y.1, by
    have hy : eV.toLinMap.toFun (f.toFun (eU.invFun y.1)) = V₂.zero := y.2
    have h1 := congrArg eV.invFun hy
    rw [eV.left_inv] at h1
    have h0 : eV.invFun V₂.zero = V₁.zero := linMap_zero (linEquivSymm eV).toLinMap
    rw [h0] at h1
    exact h1⟩
  left_inv := fun x => Subtype.ext (eU.left_inv x.1)
  right_inv := fun y => Subtype.ext (eU.right_inv y.1)

private def vCokerCongr {K : Type} [DecField K] {U₁ U₂ V₁ V₂ : VSpace K}
    (eU : LinEquiv U₁ U₂) (eV : LinEquiv V₁ V₂) (f : LinMap U₁ V₁) :
    LinEquiv (vCoker f) (vCoker (linMapComp eV.toLinMap (linMapComp f (linEquivSymm eU).toLinMap))) where
  toLinMap := {
    toFun := Quot.lift
      (fun y => Quot.mk _ (eV.toLinMap.toFun y))
      (fun y₁ y₂ ⟨x, hx⟩ => Quot.sound ⟨eU.toLinMap.toFun x, by
        change eV.toLinMap.toFun (f.toFun (eU.invFun (eU.toLinMap.toFun x))) =
          V₂.add (eV.toLinMap.toFun y₁) (V₂.neg (eV.toLinMap.toFun y₂))
        rw [eU.left_inv, hx, eV.toLinMap.map_add, linMap_neg]⟩)
    map_add := fun x y => by
      induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
      exact congrArg (Quot.mk _) (eV.toLinMap.map_add x y)
    map_smul := fun a x => by
      induction x using Quot.ind with | _ x =>
      exact congrArg (Quot.mk _) (eV.toLinMap.map_smul a x)
  }
  invFun := Quot.lift
    (fun y => Quot.mk _ (eV.invFun y))
    (fun y₁ y₂ ⟨x, hx⟩ => Quot.sound ⟨eU.invFun x, by
      have hx' : eV.toLinMap.toFun (f.toFun (eU.invFun x)) = V₂.add y₁ (V₂.neg y₂) := hx
      have h1 := congrArg eV.invFun hx'
      rw [eV.left_inv] at h1
      have hadd := (linEquivSymm eV).toLinMap.map_add y₁ (V₂.neg y₂)
      have hneg := linMap_neg (linEquivSymm eV).toLinMap y₂
      change f.toFun (eU.invFun x) = V₁.add (eV.invFun y₁) (V₁.neg (eV.invFun y₂))
      rw [h1]
      exact hadd.trans (congrArg (V₁.add (eV.invFun y₁)) hneg)⟩)
  left_inv := fun x => by
    induction x using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) (eV.left_inv x)
  right_inv := fun y => by
    induction y using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) (eV.right_inv y)

/-- Standard basis vector e_i in K^n. -/
private def stdBasis {K : Type} [DecField K] {n : Nat} (i : Fin n) : (FinSpace K n).Carrier :=
  fun j => if i = j then DecField.one else DecField.zero

/-- Prepend a scalar to a vector in K^m. -/
private def finCons {K : Type} {m : Nat} (a : K) (x : Fin m → K) : Fin (m + 1) → K :=
  fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, hk⟩ => x ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Drop the 0-th coordinate of a vector in K^(m+1). -/
private def finTail {K : Type} {m : Nat} (x : Fin (m + 1) → K) : Fin m → K :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private lemma finCons_decomp {K : Type} [DecField K] {m : Nat} (x : Fin (m + 1) → K) :
    x = (FinSpace K (m + 1)).add
          ((FinSpace K (m + 1)).smul (x ⟨0, Nat.zero_lt_succ m⟩) (stdBasis ⟨0, Nat.zero_lt_succ m⟩))
          (finCons DecField.zero (finTail x)) := by
  funext i
  cases i with | mk k hk =>
  cases k with
  | zero =>
    change x ⟨0, hk⟩ = DecField.add (DecField.mul (x ⟨0, _⟩) (if (⟨0, _⟩ : Fin (m + 1)) = ⟨0, hk⟩ then DecField.one else DecField.zero)) DecField.zero
    simp [df_mul_one, df_add_zero]
  | succ k =>
    change x ⟨k + 1, hk⟩ = DecField.add (DecField.mul (x ⟨0, _⟩) (if (⟨0, _⟩ : Fin (m + 1)) = ⟨k + 1, hk⟩ then DecField.one else DecField.zero)) (x ⟨k + 1, hk⟩)
    simp [df_mul_zero, DecField.zero_add]

private lemma finCons_zero_add {K : Type} [DecField K] {m : Nat} (x y : Fin m → K) :
    finCons DecField.zero ((FinSpace K m).add x y) =
      (FinSpace K (m + 1)).add (finCons DecField.zero x) (finCons DecField.zero y) := by
  funext i
  cases i with | mk k hk =>
  cases k with
  | zero => exact (DecField.zero_add DecField.zero).symm
  | succ k => rfl

private lemma finCons_zero_smul {K : Type} [DecField K] {m : Nat} (a : K) (x : Fin m → K) :
    finCons DecField.zero ((FinSpace K m).smul a x) =
      (FinSpace K (m + 1)).smul a (finCons DecField.zero x) := by
  funext i
  cases i with | mk k hk =>
  cases k with
  | zero => exact (df_mul_zero a).symm
  | succ k => rfl

/-- Constructive search for a nonzero coordinate of a vector in K^n. -/
private def findNonzero {K : Type} [DecField K] :
    ∀ {n : Nat} (v : Fin n → K), Option { j : Fin n // v j ≠ DecField.zero }
  | 0, _ => none
  | n + 1, v =>
    match DecField.decEq (v ⟨0, Nat.zero_lt_succ n⟩) DecField.zero with
    | isFalse hne => some ⟨⟨0, Nat.zero_lt_succ n⟩, hne⟩
    | isTrue _ =>
      match findNonzero (finTail v) with
      | none => none
      | some ⟨j, hj⟩ => some ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩

private lemma findNonzero_none {K : Type} [DecField K] :
    ∀ {n : Nat} (v : Fin n → K), findNonzero v = none → ∀ j : Fin n, v j = DecField.zero
  | 0, _, _, j => Fin.elim0 j
  | n + 1, v, hnone, j => by
    dsimp only [findNonzero] at hnone
    split at hnone
    · cases hnone
    · rename_i hz _
      split at hnone
      · rename_i htail
        cases j with | mk k hk =>
        cases k with
        | zero => exact hz
        | succ k => exact findNonzero_none (finTail v) htail ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · cases hnone

/-- Insert 0 at coordinate j in K^(n'+1) from a vector in K^n'. -/
private def insertZeroAt {K : Type} [DecField K] {n' : Nat} (j : Fin (n' + 1)) (z : Fin n' → K) :
    Fin (n' + 1) → K :=
  fun i =>
    if hlt : i.val < j.val then z ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩
    else if heq : i.val = j.val then DecField.zero
    else z ⟨i.val - 1, by omega⟩

/-- Skip coordinate j in Fin (n' + 1). -/
private def skipIdx {n' : Nat} (j : Fin (n' + 1)) (i : Fin n') : Fin (n' + 1) :=
  if i.val < j.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n')⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private lemma insertZeroAt_self {K : Type} [DecField K] {n' : Nat} (j : Fin (n' + 1)) (z : Fin n' → K) :
    insertZeroAt j z j = DecField.zero := by
  unfold insertZeroAt
  have hnot : ¬ (j.val < j.val) := Nat.lt_irrefl _
  simp [hnot]

private lemma insertZeroAt_skipIdx {K : Type} [DecField K] {n' : Nat} (j : Fin (n' + 1)) (z : Fin n' → K) (i : Fin n') :
    insertZeroAt j z (skipIdx j i) = z i := by
  unfold insertZeroAt skipIdx
  by_cases h : i.val < j.val
  · simp [h]
  · have h1 : ¬ (i.val + 1 < j.val) := by omega
    have h2 : ¬ (i.val + 1 = j.val) := by omega
    simp [h, h1, h2]

private lemma insertZeroAt_add {K : Type} [DecField K] {n' : Nat} (j : Fin (n' + 1)) (z₁ z₂ : Fin n' → K) :
    insertZeroAt j ((FinSpace K n').add z₁ z₂) =
      (FinSpace K (n' + 1)).add (insertZeroAt j z₁) (insertZeroAt j z₂) := by
  funext i
  unfold insertZeroAt FinSpace
  by_cases h1 : i.val < j.val
  · simp [h1]
  · by_cases h2 : i.val = j.val
    · simp [h2, DecField.zero_add]
    · simp [h1, h2]

/-- Core constructive rank-nullity theorem for K-linear maps K^m -> K^n. -/
private theorem rank_nullity_fin {K : Type} [DecField K] :
    ∀ (m n : Nat) (T : LinMap (FinSpace K m) (FinSpace K n)),
      ∃ k r : Nat, k + r = m ∧ r ≤ n ∧ FinDim (vKer T) k ∧ FinDim (vCoker T) (n - r)
  | 0, n, T => by
    refine ⟨0, 0, rfl, Nat.zero_le n, ?_, ?_⟩
    · refine ⟨{
        toLinMap := {
          toFun := fun _ i => Fin.elim0 i
          map_add := fun _ _ => funext fun i => Fin.elim0 i
          map_smul := fun _ _ => funext fun i => Fin.elim0 i
        }
        invFun := fun _ => (vKer T).zero
        left_inv := fun x => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun _ => funext fun i => Fin.elim0 i
      }⟩
    · refine ⟨{
        toLinMap := {
          toFun := Quot.lift id (fun y₁ y₂ ⟨x, hx⟩ => by
            have hx0 : x = (FinSpace K 0).zero := funext fun i => Fin.elim0 i
            rw [hx0, linMap_zero] at hx
            exact ((vs_add_eq_zero_iff (FinSpace K n) y₁ y₂).mp hx.symm))
          map_add := fun a b => by
            induction a using Quot.ind with | _ a =>
            induction b using Quot.ind with | _ b => rfl
          map_smul := fun a b => by
            induction b using Quot.ind with | _ b => rfl
        }
        invFun := Quot.mk _
        left_inv := fun q => by
          induction q using Quot.ind with | _ y => rfl
        right_inv := fun _ => rfl
      }⟩
  | m + 1, n, T => by
    let v₀ : Fin n → K := T.toFun (stdBasis ⟨0, Nat.zero_lt_succ m⟩)
    cases hfind : findNonzero v₀ with
    | none =>
      have hv0 : v₀ = (FinSpace K n).zero := funext (findNonzero_none v₀ hfind)
      let T' : LinMap (FinSpace K m) (FinSpace K n) := {
        toFun := fun x => T.toFun (finCons DecField.zero x)
        map_add := fun x y => (congrArg T.toFun (finCons_zero_add x y)).trans (T.map_add _ _)
        map_smul := fun a x => (congrArg T.toFun (finCons_zero_smul a x)).trans (T.map_smul a _)
      }
      have hT_eq : ∀ x : Fin (m + 1) → K, T.toFun x = T'.toFun (finTail x) := fun x => by
        have hstep : T.toFun x = T.toFun ((FinSpace K (m + 1)).add
            ((FinSpace K (m + 1)).smul (x ⟨0, Nat.zero_lt_succ m⟩) (stdBasis ⟨0, Nat.zero_lt_succ m⟩))
            (finCons DecField.zero (finTail x))) := congrArg T.toFun (finCons_decomp x)
        have hadd := T.map_add ((FinSpace K (m + 1)).smul (x ⟨0, Nat.zero_lt_succ m⟩) (stdBasis ⟨0, Nat.zero_lt_succ m⟩))
          (finCons DecField.zero (finTail x))
        have hsmul := T.map_smul (x ⟨0, Nat.zero_lt_succ m⟩) (stdBasis ⟨0, Nat.zero_lt_succ m⟩)
        rw [hstep, hadd, hsmul]
        change (FinSpace K n).add ((FinSpace K n).smul _ v₀) (T'.toFun (finTail x)) = _
        rw [hv0, vs_smul_zero, (FinSpace K n).zero_add]
      obtain ⟨k', r', hkr', hrn', ⟨eKer'⟩, ⟨eCok'⟩⟩ := rank_nullity_fin m n T'
      refine ⟨k' + 1, r', by omega, hrn', ?_, ?_⟩
      · let eKer1 : LinEquiv (vKer T) (vProd (FinSpace K 1) (vKer T')) := {
          toLinMap := {
            toFun := fun x => (fun _ => x.1 ⟨0, Nat.zero_lt_succ m⟩, ⟨finTail x.1, by
              rw [← hT_eq x.1]; exact x.2⟩)
            map_add := fun x y => Prod.ext rfl (Subtype.ext rfl)
            map_smul := fun a x => Prod.ext rfl (Subtype.ext rfl)
          }
          invFun := fun p => ⟨finCons (p.1 ⟨0, Nat.zero_lt_one⟩) p.2.1, by
            rw [hT_eq]
            have htail : finTail (finCons (p.1 ⟨0, Nat.zero_lt_one⟩) p.2.1) = p.2.1 := rfl
            rw [htail]; exact p.2.2⟩
          left_inv := fun x => Subtype.ext (funext fun i => by
            cases i with | mk k hk => cases k <;> rfl)
          right_inv := fun p => Prod.ext
            (funext fun i => by
              have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
              rw [hi]; rfl)
            (Subtype.ext rfl)
        }
        let eKer2 := linEquivTrans eKer1 (prodCongrEquiv (linEquivRefl (FinSpace K 1)) eKer')
        let eKer3 := linEquivTrans eKer2 (prodFinSpaceEquiv 1 k')
        have h1k : 1 + k' = k' + 1 := Nat.add_comm 1 k'
        exact ⟨h1k ▸ eKer3⟩
      · let eCok1 : LinEquiv (vCoker T) (vCoker T') := {
          toLinMap := {
            toFun := Quot.lift (Quot.mk _) (fun y₁ y₂ ⟨x, hx⟩ => Quot.sound ⟨finTail x, by
              rw [← hT_eq x]; exact hx⟩)
            map_add := fun a b => by
              induction a using Quot.ind with | _ a =>
              induction b using Quot.ind with | _ b => rfl
            map_smul := fun a b => by
              induction b using Quot.ind with | _ b => rfl
          }
          invFun := Quot.lift (Quot.mk _) (fun y₁ y₂ ⟨x, hx⟩ => Quot.sound ⟨finCons DecField.zero x, hx⟩)
          left_inv := fun q => by induction q using Quot.ind with | _ y => rfl
          right_inv := fun q => by induction q using Quot.ind with | _ y => rfl
        }
        exact ⟨linEquivTrans eCok1 eCok'⟩
    | some p =>
      let j := p.1
      have hj : v₀ j ≠ DecField.zero := p.2
      cases n with
      | zero => exact Fin.elim0 j
      | succ n' =>
        let c : K := v₀ j
        let cinv : K := DecField.inv c
        have hcinv : DecField.mul c cinv = DecField.one := DecField.mul_inv_cancel c hj
        have hcinv' : DecField.mul cinv c = DecField.one := df_inv_mul_cancel c hj
        let proj : LinMap (FinSpace K (n' + 1)) (FinSpace K n') := {
          toFun := fun y i =>
            DecField.add (y (skipIdx j i))
              (DecField.neg (DecField.mul (DecField.mul (y j) cinv) (v₀ (skipIdx j i))))
          map_add := fun y₁ y₂ => funext fun i => by
            change DecField.add (DecField.add (y₁ (skipIdx j i)) (y₂ (skipIdx j i)))
              (DecField.neg (DecField.mul (DecField.mul (DecField.add (y₁ j) (y₂ j)) cinv) (v₀ (skipIdx j i)))) =
              DecField.add
                (DecField.add (y₁ (skipIdx j i)) (DecField.neg (DecField.mul (DecField.mul (y₁ j) cinv) (v₀ (skipIdx j i)))))
                (DecField.add (y₂ (skipIdx j i)) (DecField.neg (DecField.mul (DecField.mul (y₂ j) cinv) (v₀ (skipIdx j i)))))
            rw [df_right_distrib, df_right_distrib, df_neg_add, DecField.add_assoc,
                ← DecField.add_assoc (y₂ (skipIdx j i)), DecField.add_comm (y₂ (skipIdx j i)),
                DecField.add_assoc (DecField.neg _), ← DecField.add_assoc]
          map_smul := fun a y => funext fun i => by
            change DecField.add (DecField.mul a (y (skipIdx j i)))
              (DecField.neg (DecField.mul (DecField.mul (DecField.mul a (y j)) cinv) (v₀ (skipIdx j i)))) =
              DecField.mul a (DecField.add (y (skipIdx j i))
                (DecField.neg (DecField.mul (DecField.mul (y j) cinv) (v₀ (skipIdx j i)))))
            rw [DecField.left_distrib, df_mul_neg, DecField.mul_assoc a (y j) cinv,
                DecField.mul_assoc a (DecField.mul (y j) cinv) (v₀ (skipIdx j i))]
        }
        have hproj_v0 : proj.toFun v₀ = (FinSpace K n').zero := funext fun i => by
          change DecField.add (v₀ (skipIdx j i)) (DecField.neg (DecField.mul (DecField.mul c cinv) (v₀ (skipIdx j i)))) = DecField.zero
          rw [hcinv, DecField.one_mul, df_add_right_neg]
        have hproj_ins : ∀ z : Fin n' → K, proj.toFun (insertZeroAt j z) = z := fun z => funext fun i => by
          change DecField.add (insertZeroAt j z (skipIdx j i))
            (DecField.neg (DecField.mul (DecField.mul (insertZeroAt j z j) cinv) (v₀ (skipIdx j i)))) = z i
          rw [insertZeroAt_skipIdx, insertZeroAt_self, df_zero_mul, df_zero_mul, df_neg_zero, df_add_zero]
        have hdecomp_y : ∀ y : Fin (n' + 1) → K,
            y = (FinSpace K (n' + 1)).add
                  ((FinSpace K (n' + 1)).smul (DecField.mul (y j) cinv) v₀)
                  (insertZeroAt j (proj.toFun y)) := fun y => funext fun i => by
          change y i = DecField.add (DecField.mul (DecField.mul (y j) cinv) (v₀ i))
            (insertZeroAt j (proj.toFun y) i)
          by_cases hlt : i.val < j.val
          · have hi_eq : i = skipIdx j ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩ := by
              apply Fin.ext; unfold skipIdx; simp [hlt]
            have hins : insertZeroAt j (proj.toFun y) i =
                proj.toFun y ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩ := by
              unfold insertZeroAt; simp [hlt]
            rw [hins]
            change y i = DecField.add (DecField.mul (DecField.mul (y j) cinv) (v₀ i))
              (DecField.add (y (skipIdx j _)) (DecField.neg (DecField.mul (DecField.mul (y j) cinv) (v₀ (skipIdx j _)))))
            rw [← hi_eq, DecField.add_comm (y i), ← DecField.add_assoc, df_add_right_neg, DecField.zero_add]
          · by_cases heq : i.val = j.val
            · have hi_eq : i = j := Fin.ext heq
              rw [hi_eq, insertZeroAt_self, df_add_zero, DecField.mul_assoc, hcinv', df_mul_one]
            · have hgt : j.val < i.val := by omega
              have hi_eq : i = skipIdx j ⟨i.val - 1, by omega⟩ := by
                apply Fin.ext; unfold skipIdx
                have hnot : ¬ (i.val - 1 < j.val) := by omega
                simp [hnot]; omega
              have hins : insertZeroAt j (proj.toFun y) i = proj.toFun y ⟨i.val - 1, by omega⟩ := by
                unfold insertZeroAt; simp [hlt, heq]
              rw [hins]
              change y i = DecField.add (DecField.mul (DecField.mul (y j) cinv) (v₀ i))
                (DecField.add (y (skipIdx j _)) (DecField.neg (DecField.mul (DecField.mul (y j) cinv) (v₀ (skipIdx j _)))))
              rw [← hi_eq, DecField.add_comm (y i), ← DecField.add_assoc, df_add_right_neg, DecField.zero_add]
        let T0 : LinMap (FinSpace K m) (FinSpace K (n' + 1)) := {
          toFun := fun x => T.toFun (finCons DecField.zero x)
          map_add := fun x y => (congrArg T.toFun (finCons_zero_add x y)).trans (T.map_add _ _)
          map_smul := fun a x => (congrArg T.toFun (finCons_zero_smul a x)).trans (T.map_smul a _)
        }
        let T' : LinMap (FinSpace K m) (FinSpace K n') := linMapComp proj T0
        have hT_split : ∀ x : Fin (m + 1) → K,
            T.toFun x = (FinSpace K (n' + 1)).add
              ((FinSpace K (n' + 1)).smul (x ⟨0, Nat.zero_lt_succ m⟩) v₀)
              (T0.toFun (finTail x)) := fun x => by
          have hstep := congrArg T.toFun (finCons_decomp x)
          have hadd := T.map_add ((FinSpace K (m + 1)).smul (x ⟨0, Nat.zero_lt_succ m⟩) (stdBasis ⟨0, Nat.zero_lt_succ m⟩))
            (finCons DecField.zero (finTail x))
          have hsmul := T.map_smul (x ⟨0, Nat.zero_lt_succ m⟩) (stdBasis ⟨0, Nat.zero_lt_succ m⟩)
          rw [hstep, hadd, hsmul]
        obtain ⟨k', r', hkr', hrn', ⟨eKer'⟩, ⟨eCok'⟩⟩ := rank_nullity_fin m n' T'
        refine ⟨k', r' + 1, by omega, Nat.succ_le_succ hrn', ?_, ?_⟩
        · let eKer1 : LinEquiv (vKer T) (vKer T') := {
            toLinMap := {
              toFun := fun x => ⟨finTail x.1, by
                have hx := congrArg proj.toFun x.2
                rw [linMap_zero, hT_split x.1, proj.map_add, proj.map_smul, hproj_v0,
                    vs_smul_zero, (FinSpace K n').zero_add] at hx
                exact hx⟩
              map_add := fun _ _ => Subtype.ext rfl
              map_smul := fun _ _ => Subtype.ext rfl
            }
            invFun := fun x => ⟨finCons (DecField.neg (DecField.mul (T0.toFun x.1 j) cinv)) x.1, by
              rw [hT_split]
              have htail : finTail (finCons (DecField.neg (DecField.mul (T0.toFun x.1 j) cinv)) x.1) = x.1 := rfl
              rw [htail]
              have hd := hdecomp_y (T0.toFun x.1)
              have hpx : proj.toFun (T0.toFun x.1) = (FinSpace K n').zero := x.2
              rw [hpx] at hd
              have hins0 : insertZeroAt j (FinSpace K n').zero = (FinSpace K (n' + 1)).zero := funext fun i => by
                unfold insertZeroAt FinSpace
                by_cases h1 : i.val < j.val
                · simp [h1]
                · by_cases h2 : i.val = j.val <;> simp [h1, h2]
              rw [hins0, vs_add_zero] at hd
              change (FinSpace K (n' + 1)).add
                ((FinSpace K (n' + 1)).smul (DecField.neg (DecField.mul (T0.toFun x.1 j) cinv)) v₀)
                (T0.toFun x.1) = (FinSpace K (n' + 1)).zero
              have hadd_hd := congrArg ((FinSpace K (n' + 1)).add ((FinSpace K (n' + 1)).smul (DecField.neg (DecField.mul (T0.toFun x.1 j) cinv)) v₀)) hd
              rw [hadd_hd, vs_neg_smul, (FinSpace K (n' + 1)).add_left_neg]⟩
            left_inv := fun x => Subtype.ext (funext fun i => by
              cases i with | mk k hk =>
              cases k with
              | zero =>
                have hxj := congrFun x.2 j
                rw [hT_split x.1] at hxj
                change DecField.add (DecField.mul (x.1 ⟨0, _⟩) c) (T0.toFun (finTail x.1) j) = DecField.zero at hxj
                have h1 := congrArg (fun z => DecField.mul z cinv) hxj
                rw [df_zero_mul, df_right_distrib, DecField.mul_assoc, hcinv, df_mul_one] at h1
                have h2 := congrArg (DecField.add (DecField.neg (DecField.mul (T0.toFun (finTail x.1) j) cinv))) h1
                rw [df_add_zero, DecField.add_comm _ (DecField.add _ _), DecField.add_assoc,
                    df_add_right_neg, df_add_zero] at h2
                exact h2.symm
              | succ k => rfl)
            right_inv := fun x => Subtype.ext rfl
          }
          exact ⟨linEquivTrans eKer1 eKer'⟩
        · have hsub_eq : n' + 1 - (r' + 1) = n' - r' := Nat.succ_sub_succ_eq_sub n' r'
          rw [hsub_eq]
          let eCok1 : LinEquiv (vCoker T) (vCoker T') := {
            toLinMap := {
              toFun := Quot.lift
                (fun y => Quot.mk _ (proj.toFun y))
                (fun y₁ y₂ ⟨x, hx⟩ => Quot.sound ⟨finTail x, by
                  have h1 := congrArg proj.toFun hx
                  rw [hT_split x, proj.map_add, proj.map_smul, hproj_v0, vs_smul_zero,
                      (FinSpace K n').zero_add, proj.map_add, linMap_neg] at h1
                  exact h1⟩)
              map_add := fun a b => by
                induction a using Quot.ind with | _ a =>
                induction b using Quot.ind with | _ b =>
                exact congrArg (Quot.mk _) (proj.map_add a b)
              map_smul := fun a b => by
                induction b using Quot.ind with | _ b =>
                exact congrArg (Quot.mk _) (proj.map_smul a b)
            }
            invFun := Quot.lift
              (fun z => Quot.mk _ (insertZeroAt j z))
              (fun z₁ z₂ ⟨x, hx⟩ => Quot.sound
                ⟨finCons (DecField.neg (DecField.mul (T0.toFun x j) cinv)) x, by
                  rw [hT_split]
                  have htail : finTail (finCons (DecField.neg (DecField.mul (T0.toFun x j) cinv)) x) = x := rfl
                  rw [htail]
                  have hd := hdecomp_y (T0.toFun x)
                  change (FinSpace K (n' + 1)).add
                    ((FinSpace K (n' + 1)).smul (DecField.neg (DecField.mul (T0.toFun x j) cinv)) v₀)
                    (T0.toFun x) =
                    (FinSpace K (n' + 1)).add (insertZeroAt j z₁) ((FinSpace K (n' + 1)).neg (insertZeroAt j z₂))
                  let s0 : K := DecField.mul (T0.toFun x j) cinv
                  let u1 : (FinSpace K (n' + 1)).Carrier := (FinSpace K (n' + 1)).smul (DecField.neg s0) v₀
                  let u2 : (FinSpace K (n' + 1)).Carrier := (FinSpace K (n' + 1)).smul s0 v₀
                  let u3 : (FinSpace K (n' + 1)).Carrier := insertZeroAt j (proj.toFun (T0.toFun x))
                  have hstep1 : (FinSpace K (n' + 1)).add u1 (T0.toFun x) = (FinSpace K (n' + 1)).add u1 ((FinSpace K (n' + 1)).add u2 u3) :=
                    congrArg ((FinSpace K (n' + 1)).add u1) hd
                  have hstep2 : (FinSpace K (n' + 1)).add u1 ((FinSpace K (n' + 1)).add u2 u3) = u3 := by
                    rw [← (FinSpace K (n' + 1)).add_assoc]
                    change (FinSpace K (n' + 1)).add ((FinSpace K (n' + 1)).add ((FinSpace K (n' + 1)).smul (DecField.neg s0) v₀) ((FinSpace K (n' + 1)).smul s0 v₀)) u3 = u3
                    rw [vs_neg_smul, (FinSpace K (n' + 1)).add_left_neg, (FinSpace K (n' + 1)).zero_add]
                  rw [hstep1.trans hstep2]
                  have hx' : proj.toFun (T0.toFun x) = (FinSpace K n').add z₁ ((FinSpace K n').neg z₂) := hx
                  change insertZeroAt j (proj.toFun (T0.toFun x)) = _
                  rw [hx']
                  refine (insertZeroAt_add j z₁ ((FinSpace K n').neg z₂)).trans (congrArg ((FinSpace K (n' + 1)).add (insertZeroAt j z₁)) ?_)
                  funext i
                  unfold insertZeroAt FinSpace
                  by_cases h1 : i.val < j.val
                  · simp [h1]
                  · by_cases h2 : i.val = j.val
                    · simp [h2, df_neg_zero]
                    · simp [h1, h2]⟩)
            left_inv := fun q => by
              induction q using Quot.ind with | _ y =>
              change Quot.mk (CokerRel T) (insertZeroAt j (proj.toFun y)) = Quot.mk (CokerRel T) y
              apply Quot.sound
              refine ⟨(FinSpace K (m + 1)).smul (DecField.neg (DecField.mul (y j) cinv)) (stdBasis ⟨0, Nat.zero_lt_succ m⟩), ?_⟩
              rw [T.map_smul]
              change (FinSpace K (n' + 1)).smul (DecField.neg (DecField.mul (y j) cinv)) v₀ =
                (FinSpace K (n' + 1)).add (insertZeroAt j (proj.toFun y)) ((FinSpace K (n' + 1)).neg y)
              let a : (FinSpace K (n' + 1)).Carrier := (FinSpace K (n' + 1)).smul (DecField.mul (y j) cinv) v₀
              let b : (FinSpace K (n' + 1)).Carrier := insertZeroAt j (proj.toFun y)
              have hny : (FinSpace K (n' + 1)).neg y = (FinSpace K (n' + 1)).add ((FinSpace K (n' + 1)).neg a) ((FinSpace K (n' + 1)).neg b) := by
                rw [← vs_neg_add]; exact congrArg (FinSpace K (n' + 1)).neg (hdecomp_y y)
              change (FinSpace K (n' + 1)).smul (DecField.neg (DecField.mul (y j) cinv)) v₀ =
                (FinSpace K (n' + 1)).add b ((FinSpace K (n' + 1)).neg y)
              rw [hny, (FinSpace K (n' + 1)).add_comm ((FinSpace K (n' + 1)).neg a) ((FinSpace K (n' + 1)).neg b),
                  ← (FinSpace K (n' + 1)).add_assoc, vs_add_right_neg, (FinSpace K (n' + 1)).zero_add, vs_neg_smul]
            right_inv := fun q => by
              induction q using Quot.ind with | _ z =>
              exact congrArg (Quot.mk _) (hproj_ins z)
          }
          exact ⟨linEquivTrans eCok1 eCok'⟩

private lemma finDim_zero_of_trivial {K : Type} [DecField K] {V : VSpace K} {k : Nat}
    (htriv : ∀ x : V.Carrier, x = V.zero) (hdim : FinDim V k) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    obtain ⟨e⟩ := hdim
    let v : (FinSpace K (k' + 1)).Carrier := stdBasis ⟨0, Nat.zero_lt_succ k'⟩
    have h1 : e.invFun v = V.zero := htriv (e.invFun v)
    have h2 : v = (FinSpace K (k' + 1)).zero := by
      rw [← e.right_inv v, h1, linMap_zero]
    have h3 := congrFun h2 ⟨0, Nat.zero_lt_succ k'⟩
    exact absurd h3.symm DecField.zero_ne_one

private lemma finDim_inj_le {K : Type} [DecField K] {m n : Nat}
    (T : LinMap (FinSpace K m) (FinSpace K n))
    (hinj : ∀ x y, T.toFun x = T.toFun y → x = y) : m ≤ n := by
  obtain ⟨k, r, hkr, hrn, hker, _⟩ := rank_nullity_fin m n T
  have hk0 : k = 0 := finDim_zero_of_trivial (fun (x : (vKer T).Carrier) => Subtype.ext (hinj x.1 (FinSpace K m).zero (by rw [x.2, linMap_zero]))) hker
  omega

private lemma finDim_unique {K : Type} [DecField K] {V : VSpace K} {m n : Nat}
    (hm : FinDim V m) (hn : FinDim V n) : m = n := by
  obtain ⟨em⟩ := hm
  obtain ⟨en⟩ := hn
  let e := linEquivTrans (linEquivSymm em) en
  have h1 : m ≤ n := finDim_inj_le e.toLinMap (fun x y h => by
    have h' := congrArg e.invFun h; rw [e.left_inv, e.left_inv] at h'; exact h')
  have h2 : n ≤ m := finDim_inj_le (linEquivSymm e).toLinMap (fun x y h => by
    have h' := congrArg e.toLinMap.toFun h; exact (e.right_inv x).symm.trans (h'.trans (e.right_inv y)))
  exact Nat.le_antisymm h1 h2

private lemma hasFinDim_ker_coker {K : Type} [DecField K] {U V : VSpace K}
    (hU : HasFinDim U) (hV : HasFinDim V) (f : LinMap U V) :
    HasFinDim (vKer f) ∧ HasFinDim (vCoker f) := by
  obtain ⟨m, ⟨eU⟩⟩ := hU
  obtain ⟨n, ⟨eV⟩⟩ := hV
  let T := linMapComp eV.toLinMap (linMapComp f (linEquivSymm eU).toLinMap)
  obtain ⟨k, r, _, _, ⟨eKerT⟩, ⟨eCokT⟩⟩ := rank_nullity_fin m n T
  exact ⟨⟨k, ⟨linEquivTrans (vKerCongr eU eV f) eKerT⟩⟩,
         ⟨n - r, ⟨linEquivTrans (vCokerCongr eU eV f) eCokT⟩⟩⟩

/-- Finite choice over Fin n into a Prop (constructive, zero Classical.choice). -/
private lemma fin_choice_prop {α : Type} {P : Nat → α → Prop} :
    ∀ n : Nat, (∀ i : Fin n, ∃ a : α, P i.val a) → ∃ f : Fin n → α, ∀ i : Fin n, P i.val (f i)
  | 0, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, h => by
    obtain ⟨a₀, ha₀⟩ := h ⟨0, Nat.zero_lt_succ n⟩
    obtain ⟨ft, hft⟩ := fin_choice_prop (P := fun k a => P (k + 1) a) n (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    refine ⟨fun i => match i with | ⟨0, _⟩ => a₀ | ⟨k + 1, hk⟩ => ft ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
    intro i
    cases i with | mk k hk =>
    cases k with
    | zero => exact ha₀
    | succ k => exact hft ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Sum of a finite family of vectors in V. -/
private def finSum {K : Type} [DecField K] (V : VSpace K) :
    ∀ {n : Nat}, (Fin n → V.Carrier) → V.Carrier
  | 0, _ => V.zero
  | n + 1, f => V.add (f ⟨0, Nat.zero_lt_succ n⟩) (finSum V (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private lemma finSum_add {K : Type} [DecField K] (V : VSpace K) :
    ∀ {n : Nat} (f g : Fin n → V.Carrier),
      finSum V (fun i => V.add (f i) (g i)) = V.add (finSum V f) (finSum V g)
  | 0, _, _ => (V.zero_add V.zero).symm
  | n + 1, f, g => by
    change V.add (V.add (f ⟨0, _⟩) (g ⟨0, _⟩)) (finSum V _) =
      V.add (V.add (f ⟨0, _⟩) (finSum V _)) (V.add (g ⟨0, _⟩) (finSum V _))
    rw [finSum_add V]
    rw [V.add_assoc, ← V.add_assoc (g ⟨0, _⟩), V.add_comm (g ⟨0, _⟩) (finSum V _),
        V.add_assoc (finSum V _), ← V.add_assoc]

private lemma finSum_smul {K : Type} [DecField K] (V : VSpace K) (a : K) :
    ∀ {n : Nat} (f : Fin n → V.Carrier),
      finSum V (fun i => V.smul a (f i)) = V.smul a (finSum V f)
  | 0, _ => (vs_smul_zero V a).symm
  | n + 1, f => by
    change V.add (V.smul a (f ⟨0, _⟩)) (finSum V _) = V.smul a (V.add (f ⟨0, _⟩) (finSum V _))
    rw [finSum_smul V a, V.smul_add]

private lemma linMap_finSum {K : Type} [DecField K] {U V : VSpace K} (φ : LinMap U V) :
    ∀ {n : Nat} (f : Fin n → U.Carrier),
      φ.toFun (finSum U f) = finSum V (fun i => φ.toFun (f i))
  | 0, _ => linMap_zero φ
  | n + 1, f => by
    change φ.toFun (U.add (f ⟨0, _⟩) (finSum U _)) = V.add (φ.toFun (f ⟨0, _⟩)) (finSum V _)
    rw [φ.map_add, linMap_finSum φ]

private lemma finSpace_basis_expansion {K : Type} [DecField K] :
    ∀ {n : Nat} (x : Fin n → K),
      finSum (FinSpace K n) (fun i => (FinSpace K n).smul (x i) (stdBasis i)) = x
  | 0, _ => funext fun i => Fin.elim0 i
  | n + 1, x => by
    funext j
    have ih := congrFun (finSpace_basis_expansion (finTail x))
    cases j with | mk k hk =>
    cases k with
    | zero =>
      change DecField.add (DecField.mul (x ⟨0, _⟩) (if (⟨0, _⟩ : Fin (n + 1)) = ⟨0, hk⟩ then DecField.one else DecField.zero))
        (finSum (FinSpace K (n + 1)) (fun i : Fin n => (FinSpace K (n + 1)).smul (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (stdBasis ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ⟨0, hk⟩) = x ⟨0, hk⟩
      have hzero : ∀ (m : Nat) (g : Fin m → Fin (n + 1) → K),
          (∀ i, g i ⟨0, hk⟩ = DecField.zero) → finSum (FinSpace K (n + 1)) g ⟨0, hk⟩ = DecField.zero := by
        intro m g hg
        induction m with
        | zero => rfl
        | succ m ihm =>
          change DecField.add (g ⟨0, _⟩ ⟨0, hk⟩) (finSum (FinSpace K (n + 1)) _ ⟨0, hk⟩) = DecField.zero
          rw [hg ⟨0, Nat.zero_lt_succ m⟩, ihm (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => hg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), DecField.zero_add]
      have hz := hzero n (fun i : Fin n => (FinSpace K (n + 1)).smul (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (stdBasis ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) (fun i => by
        change DecField.mul _ (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, hk⟩ then DecField.one else DecField.zero) = DecField.zero
        simp [df_mul_zero])
      rw [hz]
      simp [df_mul_one, df_add_zero]
    | succ k =>
      -- coordinate k + 1 > 0
      change DecField.add (DecField.mul (x ⟨0, _⟩) (if (⟨0, _⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ then DecField.one else DecField.zero))
        (finSum (FinSpace K (n + 1)) (fun i : Fin n => (FinSpace K (n + 1)).smul (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (stdBasis ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) ⟨k + 1, hk⟩) = x ⟨k + 1, hk⟩
      have htail_sum : ∀ (m : Nat) (f : Fin m → Fin n → K) (j' : Fin n),
          finSum (FinSpace K (n + 1)) (fun i => finCons DecField.zero (f i)) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ =
            finSum (FinSpace K n) f j' := by
        intro m f j'
        induction m with
        | zero => rfl
        | succ m ihm =>
          change DecField.add (f ⟨0, _⟩ j') (finSum (FinSpace K (n + 1)) _ _) =
            DecField.add (f ⟨0, _⟩ j') (finSum (FinSpace K n) _ j')
          rw [ihm]
      have hstd_eq : ∀ i : Fin n,
          (FinSpace K (n + 1)).smul (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (stdBasis ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            finCons DecField.zero ((FinSpace K n).smul (finTail x i) (stdBasis i)) := by
        intro i
        funext r
        cases r with | mk t ht =>
        cases t with
        | zero =>
          change DecField.mul _ (if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, ht⟩ then DecField.one else DecField.zero) = DecField.zero
          simp [df_mul_zero]
        | succ t =>
          change DecField.mul _ (if (⟨i.val + 1, _⟩ : Fin (n + 1)) = ⟨t + 1, ht⟩ then DecField.one else DecField.zero) =
            DecField.mul _ (if i = ⟨t, Nat.lt_of_succ_lt_succ ht⟩ then DecField.one else DecField.zero)
          have hiff : ((⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨t + 1, ht⟩) ↔
              (i = ⟨t, Nat.lt_of_succ_lt_succ ht⟩) := by
            constructor
            · intro h; apply Fin.ext; exact Nat.succ.inj (congrArg Fin.val h)
            · intro h; apply Fin.ext; exact congrArg Nat.succ (congrArg Fin.val h)
          by_cases he : i = ⟨t, Nat.lt_of_succ_lt_succ ht⟩
          · rw [if_pos (hiff.mpr he), if_pos he]; rfl
          · rw [if_neg (mt hiff.mp he), if_neg he]; rfl
      have hfun_eq : (fun i : Fin n => (FinSpace K (n + 1)).smul (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (stdBasis ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) =
          (fun i : Fin n => finCons DecField.zero ((FinSpace K n).smul (finTail x i) (stdBasis i))) :=
        funext hstd_eq
      have hts := htail_sum n (fun i => (FinSpace K n).smul (finTail x i) (stdBasis i)) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      rw [hfun_eq, hts, ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
      simp [df_mul_zero, DecField.zero_add]
      rfl

/-- Extension lemma: in a short exact sequence 0 -> A -> B -> C -> 0, FinDim A nA and FinDim C nC imply FinDim B (nA + nC). -/
private lemma finDim_extension {K : Type} [DecField K] {A B C : VSpace K}
    (i : LinMap A B) (p : LinMap B C)
    (hinj : ∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂)
    (hsurj : ∀ c, ∃ b, p.toFun b = c)
    (hexact : ∀ b, p.toFun b = C.zero ↔ ∃ a, i.toFun a = b)
    {nA nC : Nat} (hA : FinDim A nA) (hC : FinDim C nC) :
    FinDim B (nA + nC) := by
  obtain ⟨eA⟩ := hA
  obtain ⟨eC⟩ := hC
  obtain ⟨liftB, hliftB⟩ := fin_choice_prop (P := fun idx b =>
    ∃ h : idx < nC, p.toFun b = eC.invFun (stdBasis ⟨idx, h⟩)) nC (fun j => by
    obtain ⟨b, hb⟩ := hsurj (eC.invFun (stdBasis j))
    exact ⟨b, j.isLt, hb⟩)
  have hp_lift : ∀ j : Fin nC, p.toFun (liftB j) = eC.invFun (stdBasis j) := fun j => by
    obtain ⟨_, h⟩ := hliftB j; exact h
  let sectionMap : LinMap (FinSpace K nC) B := {
    toFun := fun y => finSum B (fun j => B.smul (y j) (liftB j))
    map_add := fun y₁ y₂ => by
      have h : (fun j => B.smul (DecField.add (y₁ j) (y₂ j)) (liftB j)) =
          (fun j => B.add (B.smul (y₁ j) (liftB j)) (B.smul (y₂ j) (liftB j))) :=
        funext fun j => B.add_smul (y₁ j) (y₂ j) (liftB j)
      change finSum B (fun j => B.smul (DecField.add (y₁ j) (y₂ j)) (liftB j)) = _
      rw [h, finSum_add]
    map_smul := fun a y => by
      have h : (fun j => B.smul (DecField.mul a (y j)) (liftB j)) =
          (fun j => B.smul a (B.smul (y j) (liftB j))) :=
        funext fun j => B.mul_smul a (y j) (liftB j)
      change finSum B (fun j => B.smul (DecField.mul a (y j)) (liftB j)) = _
      rw [h, finSum_smul]
  }
  have hp_sec : ∀ y : Fin nC → K, p.toFun (sectionMap.toFun y) = eC.invFun y := fun y => by
    change p.toFun (finSum B (fun j => B.smul (y j) (liftB j))) = eC.invFun y
    rw [linMap_finSum]
    have h1 : (fun j => p.toFun (B.smul (y j) (liftB j))) =
        (fun j => (linEquivSymm eC).toLinMap.toFun ((FinSpace K nC).smul (y j) (stdBasis j))) :=
      funext fun j => by
        rw [p.map_smul, hp_lift j, (linEquivSymm eC).toLinMap.map_smul]
        rfl
    rw [h1, ← linMap_finSum (linEquivSymm eC).toLinMap, finSpace_basis_expansion]
    rfl
  let fwd : LinMap (vProd (FinSpace K nA) (FinSpace K nC)) B := {
    toFun := fun q => B.add (i.toFun (eA.invFun q.1)) (sectionMap.toFun q.2)
    map_add := fun q₁ q₂ => by
      change B.add (i.toFun (eA.invFun ((FinSpace K nA).add q₁.1 q₂.1)))
        (sectionMap.toFun ((FinSpace K nC).add q₁.2 q₂.2)) = _
      have heA_add : eA.invFun ((FinSpace K nA).add q₁.1 q₂.1) = A.add (eA.invFun q₁.1) (eA.invFun q₂.1) :=
        (linEquivSymm eA).toLinMap.map_add q₁.1 q₂.1
      rw [heA_add, i.map_add, sectionMap.map_add]
      rw [B.add_assoc, ← B.add_assoc (i.toFun (eA.invFun q₂.1)),
          B.add_comm (i.toFun (eA.invFun q₂.1)) (sectionMap.toFun q₁.2),
          B.add_assoc (sectionMap.toFun q₁.2), ← B.add_assoc]
    map_smul := fun a q => by
      change B.add (i.toFun (eA.invFun ((FinSpace K nA).smul a q.1)))
        (sectionMap.toFun ((FinSpace K nC).smul a q.2)) = _
      have heA_smul : eA.invFun ((FinSpace K nA).smul a q.1) = A.smul a (eA.invFun q.1) :=
        (linEquivSymm eA).toLinMap.map_smul a q.1
      rw [heA_smul, i.map_smul, sectionMap.map_smul, B.smul_add]
  }
  -- Note: to define inverse of fwd without Classical.choice?
  -- Wait: for b : B, b - sectionMap (eC (p b)) lies in ker p = im i, so ∃ a, i a = b - sectionMap (eC (p b)).
  -- We can conjugate fwd with prodFinSpaceEquiv to get Φ : FinSpace K (nA + nC) →ₗ B!
  -- Actually, proving Φ is bijective gives FinDim B (nA + nC) iff we have invFun : B → FinSpace K (nA + nC).
  -- Extracting `a` from `∃ a, i a = ...` for arbitrary B uses `Classical.choose` (allowed by RL1).
  have hdiff_ker : ∀ b : B.Carrier,
      ∃ a : A.Carrier, i.toFun a = B.add b (B.neg (sectionMap.toFun (eC.toLinMap.toFun (p.toFun b)))) := by
    intro b
    apply (hexact _).mp
    rw [p.map_add, linMap_neg, hp_sec (eC.toLinMap.toFun (p.toFun b)), eC.left_inv, vs_add_right_neg]
  let invA : B.Carrier → A.Carrier := fun b => Classical.choose (hdiff_ker b)
  have hinvA : ∀ b : B.Carrier,
      i.toFun (invA b) = B.add b (B.neg (sectionMap.toFun (eC.toLinMap.toFun (p.toFun b)))) :=
    fun b => Classical.choose_spec (hdiff_ker b)
  let eqProd : LinEquiv (vProd (FinSpace K nA) (FinSpace K nC)) B := {
    toLinMap := fwd
    invFun := fun b => (eA.toLinMap.toFun (invA b), eC.toLinMap.toFun (p.toFun b))
    left_inv := fun q => by
      have hpq : p.toFun (fwd.toFun q) = eC.invFun q.2 := by
        change p.toFun (B.add (i.toFun (eA.invFun q.1)) (sectionMap.toFun q.2)) = eC.invFun q.2
        rw [p.map_add, (hexact _).mpr ⟨eA.invFun q.1, rfl⟩, C.zero_add, hp_sec q.2]
      have h2 : eC.toLinMap.toFun (p.toFun (fwd.toFun q)) = q.2 := by
        rw [hpq, eC.right_inv]
      have h1 : i.toFun (invA (fwd.toFun q)) = i.toFun (eA.invFun q.1) := by
        rw [hinvA, h2]
        change B.add (B.add (i.toFun (eA.invFun q.1)) (sectionMap.toFun q.2))
          (B.neg (sectionMap.toFun q.2)) = i.toFun (eA.invFun q.1)
        rw [B.add_assoc, vs_add_right_neg, vs_add_zero]
      exact Prod.ext (by rw [hinj _ _ h1, eA.right_inv]) h2
    right_inv := fun b => by
      change B.add (i.toFun (eA.invFun (eA.toLinMap.toFun (invA b))))
        (sectionMap.toFun (eC.toLinMap.toFun (p.toFun b))) = b
      rw [eA.left_inv, hinvA, B.add_assoc, B.add_left_neg, vs_add_zero]
  }
  exact ⟨linEquivTrans (linEquivSymm eqProd) (prodFinSpaceEquiv nA nC)⟩

private lemma finDim_ses_add {K : Type} [DecField K] {A B C : VSpace K}
    (i : LinMap A B) (p : LinMap B C)
    (hinj : ∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂)
    (hsurj : ∀ c, ∃ b, p.toFun b = c)
    (hexact : ∀ b, p.toFun b = C.zero ↔ ∃ a, i.toFun a = b)
    {nA nB nC : Nat} (hA : FinDim A nA) (hB : FinDim B nB) (hC : FinDim C nC) :
    nB = nA + nC :=
  finDim_unique hB (finDim_extension i p hinj hsurj hexact hA hC)

/-! ## Section 4: Part 1 (Abelian Subcategory W_fin) & Part 2 (Formal Character on K0) -/

private lemma part1_proof {K W : Type} [DecField K] [WeightGroup W] (L : GradedLieAlg K W) :
    IsWeightFin (gtZero L) ∧
    (∀ M N : GTMod L, IsWeightFin M → IsWeightFin N → IsWeightFin (gtDirectSum M N)) ∧
    (∀ (M N : GTMod L) (f : GTMap M N),
      IsWeightFin M → IsWeightFin N → IsWeightFin (gtKer f) ∧ IsWeightFin (gtCoker f)) ∧
    (∀ (A B C : GTMod L) (i : GTMap A B) (p : GTMap B C),
      IsWeightFin A → IsWeightFin C → IsSES i p → IsWeightFin B) ∧
    (∀ M : GTMod L, IsFinDimMod M → IsWeightFin M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨0, ⟨zeroSpaceEquiv⟩⟩
  · intro M N hM hN w
    obtain ⟨m, ⟨eM⟩⟩ := hM w
    obtain ⟨n, ⟨eN⟩⟩ := hN w
    exact ⟨m + n, ⟨linEquivTrans (prodCongrEquiv eM eN) (prodFinSpaceEquiv m n)⟩⟩
  · intro M N f hM hN
    exact ⟨fun w => (hasFinDim_ker_coker (hM w) (hN w) (f.map w)).1,
           fun w => (hasFinDim_ker_coker (hM w) (hN w) (f.map w)).2⟩
  · intro A B C i p hA hC hses w
    obtain ⟨nA, hAn⟩ := hA w
    obtain ⟨nC, hCn⟩ := hC w
    obtain ⟨hinj, hsurj, hexact⟩ := hses w
    exact ⟨nA + nC, finDim_extension (i.map w) (p.map w) hinj hsurj hexact hAn hCn⟩
  · intro M hM; exact hM.2

private lemma hasCharExpr_exists {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    (e : K0Expr (IsWeightFin (L := L))) : ∃ χ : W → Int, HasCharExpr e χ := by
  induction e with
  | gen M hM =>
    refine ⟨fun w => Int.ofNat (Classical.choose (hM w)), HasCharExpr.gen M hM _ fun w => ?_⟩
    exact ⟨Classical.choose (hM w), Classical.choose_spec (hM w), rfl⟩
  | zero => exact ⟨fun _ => 0, HasCharExpr.zero⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨χ₁, h₁⟩ := ih₁
    obtain ⟨χ₂, h₂⟩ := ih₂
    exact ⟨fun w => χ₁ w + χ₂ w, HasCharExpr.add h₁ h₂⟩
  | neg _ ih =>
    obtain ⟨χ, h⟩ := ih
    exact ⟨fun w => -χ w, HasCharExpr.neg h⟩

private lemma hasCharExpr_unique {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    {e : K0Expr (IsWeightFin (L := L))} {χ₁ χ₂ : W → Int}
    (h₁ : HasCharExpr e χ₁) (h₂ : HasCharExpr e χ₂) : χ₁ = χ₂ := by
  induction h₁ generalizing χ₂ with
  | gen M _ _ hgen₁ =>
    cases h₂ with | gen _ _ _ hgen₂ =>
    funext w
    obtain ⟨n₁, hd₁, he₁⟩ := hgen₁ w
    obtain ⟨n₂, hd₂, he₂⟩ := hgen₂ w
    rw [he₁, he₂, finDim_unique hd₁ hd₂]
  | zero =>
    cases h₂; rfl
  | add _ _ ih₁ ih₂ =>
    cases h₂ with | add h₂a h₂b =>
    rw [ih₁ h₂a, ih₂ h₂b]
  | neg _ ih =>
    cases h₂ with | neg h₂a =>
    rw [ih h₂a]

private lemma hasCharExpr_rel {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    {e₁ e₂ : K0Expr (IsWeightFin (L := L))} (hr : K0Rel (IsWeightFin (L := L)) e₁ e₂) :
    ∀ χ : W → Int, HasCharExpr e₁ χ ↔ HasCharExpr e₂ χ := by
  induction hr with
  | refl _ => intro _; exact Iff.rfl
  | symm _ ih => intro χ; exact (ih χ).symm
  | trans _ _ ih₁ ih₂ => intro χ; exact (ih₁ χ).trans (ih₂ χ)
  | add_congr _ _ ih₁ ih₂ =>
    intro χ
    constructor
    · intro h; cases h with | add ha hb => exact HasCharExpr.add ((ih₁ _).mp ha) ((ih₂ _).mp hb)
    · intro h; cases h with | add ha hb => exact HasCharExpr.add ((ih₁ _).mpr ha) ((ih₂ _).mpr hb)
  | neg_congr _ ih =>
    intro χ
    constructor
    · intro h; cases h with | neg ha => exact HasCharExpr.neg ((ih _).mp ha)
    · intro h; cases h with | neg ha => exact HasCharExpr.neg ((ih _).mpr ha)
  | add_assoc a b c =>
    intro χ
    constructor
    · intro h
      cases h with | @add _ _ _ χ₃ hab hc =>
      cases hab with | @add _ _ χ₁ χ₂ ha hb =>
      have heq : (fun w => (χ₁ w + χ₂ w) + χ₃ w) = (fun w => χ₁ w + (χ₂ w + χ₃ w)) :=
        funext fun w => Int.add_assoc _ _ _
      rw [heq]
      exact HasCharExpr.add ha (HasCharExpr.add hb hc)
    · intro h
      cases h with | @add _ _ χ₁ _ ha hbc =>
      cases hbc with | @add _ _ χ₂ χ₃ hb hc =>
      have heq : (fun w => χ₁ w + (χ₂ w + χ₃ w)) = (fun w => (χ₁ w + χ₂ w) + χ₃ w) :=
        funext fun w => (Int.add_assoc _ _ _).symm
      rw [heq]
      exact HasCharExpr.add (HasCharExpr.add ha hb) hc
  | add_comm a b =>
    intro χ
    constructor
    · intro h; cases h with | @add _ _ χ₁ χ₂ ha hb =>
      have heq : (fun w => χ₁ w + χ₂ w) = (fun w => χ₂ w + χ₁ w) := funext fun w => Int.add_comm _ _
      rw [heq]; exact HasCharExpr.add hb ha
    · intro h; cases h with | @add _ _ χ₁ χ₂ hb ha =>
      have heq : (fun w => χ₁ w + χ₂ w) = (fun w => χ₂ w + χ₁ w) := funext fun w => Int.add_comm _ _
      rw [heq]; exact HasCharExpr.add ha hb
  | zero_add a =>
    intro χ
    constructor
    · intro h; cases h with | @add _ _ _ χ₂ hz ha =>
      cases hz
      have heq : (fun w => (0 : Int) + χ₂ w) = χ₂ := funext fun w => Int.zero_add _
      rw [heq]; exact ha
    · intro ha
      have heq : χ = (fun w => (0 : Int) + χ w) := funext fun w => (Int.zero_add _).symm
      rw [heq]; exact HasCharExpr.add HasCharExpr.zero ha
  | add_left_neg a =>
    intro χ
    constructor
    · intro h; cases h with | @add _ _ _ χ₂ hna ha =>
      cases hna with | neg ha' =>
      rw [hasCharExpr_unique ha' ha]
      have heq : (fun w => -χ₂ w + χ₂ w) = (fun _ => 0) := funext fun w => Int.add_left_neg _
      rw [heq]; exact HasCharExpr.zero
    · intro h; cases h
      obtain ⟨χa, ha⟩ := hasCharExpr_exists a
      have heq : (fun _ : W => (0 : Int)) = (fun w => -χa w + χa w) :=
        funext fun w => (Int.add_left_neg _).symm
      rw [heq]; exact HasCharExpr.add (HasCharExpr.neg ha) ha
  | ses hA hB hC i p hses =>
    intro χ
    constructor
    · intro h
      cases h with | gen _ _ _ hgenB =>
      obtain ⟨χA, hχA⟩ := hasCharExpr_exists (.gen _ hA)
      obtain ⟨χC, hχC⟩ := hasCharExpr_exists (.gen _ hC)
      cases hχA with | gen _ _ _ hgenA =>
      cases hχC with | gen _ _ _ hgenC =>
      have heq : χ = (fun w => χA w + χC w) := funext fun w => by
        obtain ⟨nA, hdA, heA⟩ := hgenA w
        obtain ⟨nB, hdB, heB⟩ := hgenB w
        obtain ⟨nC, hdC, heC⟩ := hgenC w
        obtain ⟨hinj, hsurj, hexact⟩ := hses w
        have hadd := finDim_ses_add (i.map w) (p.map w) hinj hsurj hexact hdA hdB hdC
        rw [heA, heB, heC, hadd]; rfl
      rw [heq]
      exact HasCharExpr.add (HasCharExpr.gen _ hA _ hgenA) (HasCharExpr.gen _ hC _ hgenC)
    · intro h
      cases h with | add hχA hχC =>
      cases hχA with | gen _ _ _ hgenA =>
      cases hχC with | gen _ _ _ hgenC =>
      refine HasCharExpr.gen _ hB _ fun w => ?_
      obtain ⟨nA, hdA, heA⟩ := hgenA w
      obtain ⟨nC, hdC, heC⟩ := hgenC w
      obtain ⟨hinj, hsurj, hexact⟩ := hses w
      refine ⟨nA + nC, finDim_extension (i.map w) (p.map w) hinj hsurj hexact hdA hdC, ?_⟩
      rw [heA, heC]; rfl

private lemma hasChar_eq_mk {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    {e : K0Expr (IsWeightFin (L := L))} {χ : W → Int} :
    HasChar (Quot.mk (K0Rel _) e) χ ↔ HasCharExpr e χ := by
  let P : K0 (IsWeightFin (L := L)) → Prop :=
    Quot.lift (fun e' => HasCharExpr e' χ)
      (fun _ _ hr => propext (hasCharExpr_rel hr χ))
  constructor
  · intro ⟨e', heq, hχ⟩
    have hP : P (Quot.mk (K0Rel _) e') := hχ
    rw [heq] at hP
    exact hP
  · intro hχ
    exact ⟨e, rfl, hχ⟩

private lemma part2_proof {K W : Type} [DecField K] [WeightGroup W] (L : GradedLieAlg K W) :
    (∀ x : K0 (IsWeightFin (L := L)),
      ∃ χ : W → Int, HasChar x χ ∧ ∀ χ', HasChar x χ' → χ' = χ) ∧
    HasChar (L := L) K0.zero (fun _ => 0) ∧
    (∀ x y : K0 (IsWeightFin (L := L)), ∀ χ₁ χ₂,
      HasChar x χ₁ → HasChar y χ₂ → HasChar (K0.add x y) (fun w => χ₁ w + χ₂ w)) ∧
    (∀ x : K0 (IsWeightFin (L := L)), ∀ χ,
      HasChar x χ → HasChar (K0.neg x) (fun w => -χ w)) ∧
    (∀ (M : GTMod L) (hM : IsWeightFin M) (χ : W → Int) (w : W) (n : Nat),
      HasChar (K0.of M hM) χ → FinDim (M.space w) n → χ w = Int.ofNat n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quot.ind with | _ e =>
    obtain ⟨χ, hχ⟩ := hasCharExpr_exists e
    refine ⟨χ, hasChar_eq_mk.mpr hχ, fun χ' hχ' => hasCharExpr_unique (hasChar_eq_mk.mp hχ') hχ⟩
  · exact hasChar_eq_mk.mpr HasCharExpr.zero
  · intro x y χ₁ χ₂ h₁ h₂
    induction x using Quot.ind with | _ e₁ =>
    induction y using Quot.ind with | _ e₂ =>
    exact hasChar_eq_mk.mpr (HasCharExpr.add (hasChar_eq_mk.mp h₁) (hasChar_eq_mk.mp h₂))
  · intro x χ h
    induction x using Quot.ind with | _ e =>
    exact hasChar_eq_mk.mpr (HasCharExpr.neg (hasChar_eq_mk.mp h))
  · intro M hM χ w n hχ hdim
    have he := hasChar_eq_mk.mp hχ
    cases he with | gen _ _ _ hgen =>
    obtain ⟨n', hdim', hEq⟩ := hgen w
    rw [hEq, finDim_unique hdim' hdim]

/-! ## Section 5: Part 3 (sl_2 Simple Modules V(d) & Unconditional K0 Injectivity) -/

/-- Generic builder for an (sl_2, T)-module whose weight spaces are 0- or 1-dimensional,
    given a weight predicate `hasWt : Int → Bool` and scalar action functions `actH, actE, actF`. -/
private def mkSl2ScalarMod (K : Type) [DecField K]
    (hasWt : Int → Bool)
    (cH cE cF : Int → K)
    (hHE : ∀ w : Int, hasWt w = true → hasWt (w + 2) = true →
      DecField.add (DecField.mul (cH (w + 2)) (cE w)) (DecField.neg (DecField.mul (cE w) (cH w))) =
        DecField.mul (natCast 2) (cE w))
    (hHF : ∀ w : Int, hasWt w = true → hasWt (w - 2) = true →
      DecField.add (DecField.mul (cH (w - 2)) (cF w)) (DecField.neg (DecField.mul (cF w) (cH w))) =
        DecField.neg (DecField.mul (natCast 2) (cF w)))
    (hEF : ∀ w : Int, hasWt w = true →
      DecField.add
        (if hasWt (w - 2) then DecField.mul (cE (w - 2)) (cF w) else DecField.zero)
        (DecField.neg (if hasWt (w + 2) then DecField.mul (cF (w + 2)) (cE w) else DecField.zero)) =
      cH w) :
    GTMod (sl2LieAlg K) where
  space := fun w => sl2SpaceB K (hasWt w)
  act := fun α w x v =>
    let s := sl2Read α x
    let c := if α == 0 then cH w else if α == 2 then cE w else if α == -2 then cF w else DecField.zero
    sl2WriteB (hasWt (Int.add α w)) (DecField.mul s (DecField.mul c (sl2ReadB (hasWt w) v)))
  act_add_left := fun α w x₁ x₂ v => by
    have hreadB : ∀ b (u₁ u₂ : (sl2SpaceB K b).Carrier),
        sl2ReadB b ((sl2SpaceB K b).add u₁ u₂) = DecField.add (sl2ReadB b u₁) (sl2ReadB b u₂) := fun b _ _ => by
      cases b with | true => rfl | false => exact (DecField.zero_add DecField.zero).symm
    have hwrite : ∀ b a₁ a₂, sl2WriteB (K := K) b (DecField.add a₁ a₂) =
        (sl2SpaceB K b).add (sl2WriteB b a₁) (sl2WriteB b a₂) := fun b _ _ => by cases b <;> rfl
    have hr : sl2Read α (((sl2LieAlg K).space α).add x₁ x₂) = DecField.add (sl2Read α x₁) (sl2Read α x₂) :=
      hreadB (isSl2Root α) x₁ x₂
    dsimp only
    rw [hr, df_right_distrib, hwrite]
    rfl
  act_smul_left := fun α w a x v => by
    have hreadB : ∀ b s (u : (sl2SpaceB K b).Carrier),
        sl2ReadB b ((sl2SpaceB K b).smul s u) = DecField.mul s (sl2ReadB b u) := fun b s _ => by
      cases b with | true => rfl | false => exact (df_mul_zero s).symm
    have hwrite : ∀ b s c, sl2WriteB (K := K) b (DecField.mul s c) =
        (sl2SpaceB K b).smul s (sl2WriteB b c) := fun b _ _ => by cases b <;> rfl
    have hr : sl2Read α (((sl2LieAlg K).space α).smul a x) = DecField.mul a (sl2Read α x) :=
      hreadB (isSl2Root α) a x
    dsimp only
    rw [hr, DecField.mul_assoc, hwrite]
    rfl
  act_add_right := fun α w x v₁ v₂ => by
    have hread : ∀ b (u₁ u₂ : (sl2SpaceB K b).Carrier),
        sl2ReadB b ((sl2SpaceB K b).add u₁ u₂) = DecField.add (sl2ReadB b u₁) (sl2ReadB b u₂) := fun b _ _ => by
      cases b with | true => rfl | false => exact (DecField.zero_add DecField.zero).symm
    have hwrite : ∀ b a₁ a₂, sl2WriteB (K := K) b (DecField.add a₁ a₂) =
        (sl2SpaceB K b).add (sl2WriteB b a₁) (sl2WriteB b a₂) := fun b _ _ => by cases b <;> rfl
    dsimp only
    rw [hread (hasWt w) v₁ v₂, DecField.left_distrib, DecField.left_distrib, hwrite]
    rfl
  act_smul_right := fun α w a x v => by
    have hread : ∀ b (s : K) (u : (sl2SpaceB K b).Carrier),
        sl2ReadB b ((sl2SpaceB K b).smul s u) = DecField.mul s (sl2ReadB b u) := fun b s _ => by
      cases b with | true => rfl | false => exact (df_mul_zero s).symm
    have hwrite : ∀ b s c, sl2WriteB (K := K) b (DecField.mul s c) =
        (sl2SpaceB K b).smul s (sl2WriteB b c) := fun b _ _ => by cases b <;> rfl
    dsimp only
    rw [hread (hasWt w) a v, ← DecField.mul_assoc _ a _, DecField.mul_comm _ a, DecField.mul_assoc a,
        ← DecField.mul_assoc _ a _, DecField.mul_comm _ a, DecField.mul_assoc a, hwrite]
    rfl
  act_bracket := fun α β w x y v => by
    have hcast : ∀ {w₁ w₂ : Int} (h : w₁ = w₂) (c : K),
        castW (fun t => sl2SpaceB K (hasWt t)) h (sl2WriteB (hasWt w₁) c) = sl2WriteB (hasWt w₂) c := by
      intro w₁ w₂ h c; cases h; rfl
    have hreadW : ∀ (b : Bool) (c : K), sl2ReadB b (sl2WriteB b c) = if b then c else DecField.zero := by
      intro b c; cases b <;> rfl
    have hwrite_add : ∀ b a₁ a₂, sl2WriteB (K := K) b (DecField.add a₁ a₂) =
        (sl2SpaceB K b).add (sl2WriteB b a₁) (sl2WriteB b a₂) := fun b _ _ => by cases b <;> rfl
    have hwrite_neg : ∀ b a, sl2WriteB (K := K) b (DecField.neg a) =
        (sl2SpaceB K b).neg (sl2WriteB b a) := fun b _ => by cases b <;> rfl
    have hread_sl2 : ∀ (γ : Int) (c : K), sl2Read γ (sl2Write γ c) = if isSl2Root γ then c else DecField.zero := by
      intro γ c; unfold sl2Read sl2Write; cases isSl2Root γ <;> rfl
    have hreadF : ∀ b, b = false → ∀ u : (sl2SpaceB K b).Carrier, sl2ReadB b u = DecField.zero := by
      intro b hb u; subst hb; rfl
    let sx : K := sl2Read α x
    let sy : K := sl2Read β y
    let sv : K := sl2ReadB (hasWt w) v
    let cOp : Int → Int → K := fun γ t =>
      if γ == 0 then cH t else if γ == 2 then cE t else if γ == -2 then cF t else DecField.zero
    have hcomm4 : ∀ a b c d e : K,
        DecField.mul a (DecField.mul b (DecField.mul c (DecField.mul d e))) =
          DecField.mul (DecField.mul a c) (DecField.mul (DecField.mul b d) e) := fun a b c d e => by
      calc DecField.mul a (DecField.mul b (DecField.mul c (DecField.mul d e)))
        _ = DecField.mul a (DecField.mul (DecField.mul b c) (DecField.mul d e)) := by rw [DecField.mul_assoc b c]
        _ = DecField.mul a (DecField.mul (DecField.mul c b) (DecField.mul d e)) := by rw [DecField.mul_comm b c]
        _ = DecField.mul a (DecField.mul c (DecField.mul b (DecField.mul d e))) := by rw [DecField.mul_assoc c b]
        _ = DecField.mul (DecField.mul a c) (DecField.mul b (DecField.mul d e)) := by rw [DecField.mul_assoc a c]
        _ = DecField.mul (DecField.mul a c) (DecField.mul (DecField.mul b d) e) := by rw [DecField.mul_assoc b d e]
    have hmain : ∀ (a b c : K),
        DecField.add b (DecField.neg c) = a →
        DecField.mul (DecField.mul sx sy) (DecField.mul a sv) =
          DecField.add (DecField.mul (DecField.mul sx sy) (DecField.mul b sv))
            (DecField.neg (DecField.mul (DecField.mul sx sy) (DecField.mul c sv))) := fun a b c h => by
      rw [← h, df_right_distrib, df_neg_mul, DecField.left_distrib, df_mul_neg]
    have hL_coeff : ∀ (k a : K),
        DecField.mul (DecField.mul k (DecField.mul sx sy)) (DecField.mul a sv) =
          DecField.mul (DecField.mul sx sy) (DecField.mul (DecField.mul k a) sv) := fun k a => by
      rw [DecField.mul_comm k (DecField.mul sx sy), DecField.mul_assoc (DecField.mul sx sy) k (DecField.mul a sv),
          ← DecField.mul_assoc k a sv]
    change sl2WriteB (hasWt (Int.add (Int.add α β) w))
        (DecField.mul (sl2Read (Int.add α β) (sl2Bracket K α β x y)) (DecField.mul (cOp (Int.add α β) w) sv)) =
      (sl2SpaceB K (hasWt (Int.add (Int.add α β) w))).add
        (castW (fun t => sl2SpaceB K (hasWt t)) _ (sl2WriteB (hasWt (Int.add α (Int.add β w)))
          (DecField.mul sx (DecField.mul (cOp α (Int.add β w))
            (sl2ReadB (hasWt (Int.add β w)) (sl2WriteB (hasWt (Int.add β w)) (DecField.mul sy (DecField.mul (cOp β w) sv))))))))
        ((sl2SpaceB K (hasWt (Int.add (Int.add α β) w))).neg
          (castW (fun t => sl2SpaceB K (hasWt t)) _ (sl2WriteB (hasWt (Int.add β (Int.add α w)))
            (DecField.mul sy (DecField.mul (cOp β (Int.add α w))
              (sl2ReadB (hasWt (Int.add α w)) (sl2WriteB (hasWt (Int.add α w)) (DecField.mul sx (DecField.mul (cOp α w) sv)))))))))
    rw [hcast, hcast, ← hwrite_neg, ← hwrite_add, hreadW, hreadW]
    have hbr : sl2Read (Int.add α β) (sl2Bracket K α β x y) =
        if isSl2Root (Int.add α β) then DecField.mul (sl2Coeff K α β) (DecField.mul sx sy) else DecField.zero :=
      hread_sl2 (Int.add α β) _
    rw [hbr]
    by_cases hw_neg : hasWt w = false
    · have hv0 : sv = DecField.zero := hreadF (hasWt w) hw_neg v
      rw [hv0]
      cases hasWt (Int.add β w) <;> cases hasWt (Int.add α w) <;>
        simp [df_mul_zero, df_neg_zero, DecField.zero_add]
    · have hw : hasWt w = true := by
        cases h : hasWt w with | true => rfl | false => exact absurd h hw_neg
      cases ht : hasWt (Int.add (Int.add α β) w) with
      | false => rfl
      | true =>
        congr 1
        by_cases hα : α = 0 ∨ α = 2 ∨ α = -2
        · by_cases hβ : β = 0 ∨ β = 2 ∨ β = -2
          · rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl
            · -- (0, 0)
              have h0w : Int.add 0 w = w := Int.zero_add w
              rw [h0w, hw]
              have hr0 : isSl2Root (Int.add 0 0) = true := rfl
              have hc0 : sl2Coeff K 0 0 = DecField.zero := rfl
              rw [hr0, hc0]
              simp only [↓reduceIte, df_zero_mul]
              have hcH : cOp 0 w = cH w := rfl
              rw [hcH, hcomm4 sx (cH w) sy (cH w) sv, hcomm4 sy (cH w) sx (cH w) sv,
                  DecField.mul_comm sy sx, df_add_right_neg]
            · -- (0, 2)
              have h0w : Int.add 0 w = w := Int.zero_add w
              have h2w : Int.add 2 w = w + 2 := Int.add_comm 2 w
              have h02w : Int.add (Int.add 0 2) w = w + 2 := Int.add_comm 2 w
              rw [h02w] at ht
              rw [h0w, h2w, hw, ht]
              have hr : isSl2Root (Int.add 0 2) = true := rfl
              have hc : sl2Coeff K 0 2 = natCast 2 := rfl
              have hop1 : cOp (Int.add 0 2) w = cE w := rfl
              have hop2 : cOp 0 (w + 2) = cH (w + 2) := rfl
              have hop3 : cOp 2 w = cE w := rfl
              have hop4 : cOp 0 w = cH w := rfl
              rw [hr, hc, hop1, hop2, hop3, hop4]
              simp only [↓reduceIte]
              rw [hL_coeff (natCast 2) (cE w), hcomm4 sx (cH (w + 2)) sy (cE w) sv,
                  hcomm4 sy (cE w) sx (cH w) sv, DecField.mul_comm sy sx]
              exact hmain _ _ _ (hHE w hw ht)
            · -- (0, -2)
              have h0w : Int.add 0 w = w := Int.zero_add w
              have hm2w : Int.add (-2) w = w - 2 := by
                change -2 + w = w - 2; omega
              have h0m2w : Int.add (Int.add 0 (-2)) w = w - 2 := by
                change -2 + w = w - 2; omega
              rw [h0m2w] at ht
              rw [h0w, hm2w, hw, ht]
              have hr : isSl2Root (Int.add 0 (-2)) = true := rfl
              have hc : sl2Coeff K 0 (-2) = DecField.neg (natCast 2) := rfl
              have hop1 : cOp (Int.add 0 (-2)) w = cF w := rfl
              have hop2 : cOp 0 (w - 2) = cH (w - 2) := rfl
              have hop3 : cOp (-2) w = cF w := rfl
              have hop4 : cOp 0 w = cH w := rfl
              rw [hr, hc, hop1, hop2, hop3, hop4]
              simp only [↓reduceIte]
              rw [hL_coeff (DecField.neg (natCast 2)) (cF w), df_neg_mul,
                  hcomm4 sx (cH (w - 2)) sy (cF w) sv,
                  hcomm4 sy (cF w) sx (cH w) sv, DecField.mul_comm sy sx]
              exact hmain _ _ _ (hHF w hw ht)
            · -- (2, 0)
              have h0w : Int.add 0 w = w := Int.zero_add w
              have h2w : Int.add 2 w = w + 2 := Int.add_comm 2 w
              have h20w : Int.add (Int.add 2 0) w = w + 2 := Int.add_comm 2 w
              rw [h20w] at ht
              rw [h0w, h2w, hw, ht]
              have hr : isSl2Root (Int.add 2 0) = true := rfl
              have hc : sl2Coeff K 2 0 = DecField.neg (natCast 2) := rfl
              have hop1 : cOp (Int.add 2 0) w = cE w := rfl
              have hop2 : cOp 2 w = cE w := rfl
              have hop3 : cOp 0 w = cH w := rfl
              have hop4 : cOp 0 (w + 2) = cH (w + 2) := rfl
              rw [hr, hc, hop1, hop2, hop3, hop4]
              simp only [↓reduceIte]
              rw [hL_coeff (DecField.neg (natCast 2)) (cE w), df_neg_mul,
                  hcomm4 sx (cE w) sy (cH w) sv,
                  hcomm4 sy (cH (w + 2)) sx (cE w) sv, DecField.mul_comm sy sx]
              have heq : DecField.add (DecField.mul (cE w) (cH w)) (DecField.neg (DecField.mul (cH (w + 2)) (cE w))) =
                  DecField.neg (DecField.mul (natCast 2) (cE w)) := by
                have h1 := congrArg DecField.neg (hHE w hw ht)
                rw [df_neg_add, df_neg_neg, DecField.add_comm] at h1; exact h1
              exact hmain _ _ _ heq
            · -- (2, 2)
              have hr : isSl2Root (Int.add 2 2) = false := rfl
              rw [hr]
              simp only [Bool.false_eq_true, ↓reduceIte, df_zero_mul]
              cases hasWt (Int.add 2 w) with
              | false => simp [df_mul_zero, df_neg_zero, DecField.zero_add]
              | true =>
                simp only [↓reduceIte]
                have hop1 : cOp 2 (Int.add 2 w) = cE (Int.add 2 w) := rfl
                have hop2 : cOp 2 w = cE w := rfl
                rw [hop1, hop2, hcomm4 sx (cE (Int.add 2 w)) sy (cE w) sv,
                    hcomm4 sy (cE (Int.add 2 w)) sx (cE w) sv, DecField.mul_comm sy sx, df_add_right_neg]
            · -- (2, -2)
              have h2w : Int.add 2 w = w + 2 := Int.add_comm 2 w
              have hm2w : Int.add (-2) w = w - 2 := by change -2 + w = w - 2; omega
              rw [h2w, hm2w]
              have hr : isSl2Root (Int.add 2 (-2)) = true := rfl
              have hc : sl2Coeff K 2 (-2) = DecField.one := rfl
              have hop1 : cOp (Int.add 2 (-2)) w = cH w := rfl
              have hop2 : cOp 2 (w - 2) = cE (w - 2) := rfl
              have hop3 : cOp (-2) w = cF w := rfl
              have hop4 : cOp (-2) (w + 2) = cF (w + 2) := rfl
              have hop5 : cOp 2 w = cE w := rfl
              rw [hr, hc, hop1, hop2, hop3, hop4, hop5]
              simp only [↓reduceIte, DecField.one_mul]
              have hR1 : DecField.mul sx (DecField.mul (cE (w - 2)) (if hasWt (w - 2) = true then DecField.mul sy (DecField.mul (cF w) sv) else DecField.zero)) =
                  DecField.mul (DecField.mul sx sy) (DecField.mul (if hasWt (w - 2) = true then DecField.mul (cE (w - 2)) (cF w) else DecField.zero) sv) := by
                cases hasWt (w - 2) with
                | false => simp [df_mul_zero, df_zero_mul]
                | true => simp only [↓reduceIte]; exact hcomm4 sx (cE (w - 2)) sy (cF w) sv
              have hR2 : DecField.mul sy (DecField.mul (cF (w + 2)) (if hasWt (w + 2) = true then DecField.mul sx (DecField.mul (cE w) sv) else DecField.zero)) =
                  DecField.mul (DecField.mul sx sy) (DecField.mul (if hasWt (w + 2) = true then DecField.mul (cF (w + 2)) (cE w) else DecField.zero) sv) := by
                cases hasWt (w + 2) with
                | false => simp [df_mul_zero, df_zero_mul]
                | true => simp only [↓reduceIte]; rw [hcomm4 sy (cF (w + 2)) sx (cE w) sv, DecField.mul_comm sy sx]
              rw [hR1, hR2]
              exact hmain _ _ _ (hEF w hw)
            · -- (-2, 0)
              have h0w : Int.add 0 w = w := Int.zero_add w
              have hm2w : Int.add (-2) w = w - 2 := by change -2 + w = w - 2; omega
              have hm20w : Int.add (Int.add (-2) 0) w = w - 2 := by change -2 + w = w - 2; omega
              rw [hm20w] at ht
              rw [h0w, hm2w, hw, ht]
              have hr : isSl2Root (Int.add (-2) 0) = true := rfl
              have hc : sl2Coeff K (-2) 0 = natCast 2 := rfl
              have hop1 : cOp (Int.add (-2) 0) w = cF w := rfl
              have hop2 : cOp (-2) w = cF w := rfl
              have hop3 : cOp 0 w = cH w := rfl
              have hop4 : cOp 0 (w - 2) = cH (w - 2) := rfl
              rw [hr, hc, hop1, hop2, hop3, hop4]
              simp only [↓reduceIte]
              rw [hL_coeff (natCast 2) (cF w), hcomm4 sx (cF w) sy (cH w) sv,
                  hcomm4 sy (cH (w - 2)) sx (cF w) sv, DecField.mul_comm sy sx]
              have heq : DecField.add (DecField.mul (cF w) (cH w)) (DecField.neg (DecField.mul (cH (w - 2)) (cF w))) =
                  DecField.mul (natCast 2) (cF w) := by
                have h1 := congrArg DecField.neg (hHF w hw ht)
                rw [df_neg_add, df_neg_neg, df_neg_neg, DecField.add_comm] at h1; exact h1
              exact hmain _ _ _ heq
            · -- (-2, 2)
              have h2w : Int.add 2 w = w + 2 := Int.add_comm 2 w
              have hm2w : Int.add (-2) w = w - 2 := by change -2 + w = w - 2; omega
              rw [h2w, hm2w]
              have hr : isSl2Root (Int.add (-2) 2) = true := rfl
              have hc : sl2Coeff K (-2) 2 = DecField.neg DecField.one := rfl
              have hop1 : cOp (Int.add (-2) 2) w = cH w := rfl
              have hop2 : cOp (-2) (w + 2) = cF (w + 2) := rfl
              have hop3 : cOp 2 w = cE w := rfl
              have hop4 : cOp 2 (w - 2) = cE (w - 2) := rfl
              have hop5 : cOp (-2) w = cF w := rfl
              rw [hr, hc, hop1, hop2, hop3, hop4, hop5]
              simp only [↓reduceIte]
              rw [hL_coeff (DecField.neg DecField.one) (cH w), df_neg_mul, DecField.one_mul]
              have hR1 : DecField.mul sx (DecField.mul (cF (w + 2)) (if hasWt (w + 2) = true then DecField.mul sy (DecField.mul (cE w) sv) else DecField.zero)) =
                  DecField.mul (DecField.mul sx sy) (DecField.mul (if hasWt (w + 2) = true then DecField.mul (cF (w + 2)) (cE w) else DecField.zero) sv) := by
                cases hasWt (w + 2) with
                | false => simp [df_mul_zero, df_zero_mul]
                | true => simp only [↓reduceIte]; exact hcomm4 sx (cF (w + 2)) sy (cE w) sv
              have hR2 : DecField.mul sy (DecField.mul (cE (w - 2)) (if hasWt (w - 2) = true then DecField.mul sx (DecField.mul (cF w) sv) else DecField.zero)) =
                  DecField.mul (DecField.mul sx sy) (DecField.mul (if hasWt (w - 2) = true then DecField.mul (cE (w - 2)) (cF w) else DecField.zero) sv) := by
                cases hasWt (w - 2) with
                | false => simp [df_mul_zero, df_zero_mul]
                | true => simp only [↓reduceIte]; rw [hcomm4 sy (cE (w - 2)) sx (cF w) sv, DecField.mul_comm sy sx]
              rw [hR1, hR2]
              have heq : DecField.add (if hasWt (w + 2) = true then DecField.mul (cF (w + 2)) (cE w) else DecField.zero)
                  (DecField.neg (if hasWt (w - 2) = true then DecField.mul (cE (w - 2)) (cF w) else DecField.zero)) =
                  DecField.neg (cH w) := by
                have h1 := congrArg DecField.neg (hEF w hw)
                rw [df_neg_add, df_neg_neg, DecField.add_comm] at h1; exact h1
              exact hmain _ _ _ heq
            · -- (-2, -2)
              have hr : isSl2Root (Int.add (-2) (-2)) = false := rfl
              rw [hr]
              simp only [Bool.false_eq_true, ↓reduceIte, df_zero_mul]
              cases hasWt (Int.add (-2) w) with
              | false => simp [df_mul_zero, df_neg_zero, DecField.zero_add]
              | true =>
                simp only [↓reduceIte]
                have hop1 : cOp (-2) (Int.add (-2) w) = cF (Int.add (-2) w) := rfl
                have hop2 : cOp (-2) w = cF w := rfl
                rw [hop1, hop2, hcomm4 sx (cF (Int.add (-2) w)) sy (cF w) sv,
                    hcomm4 sy (cF (Int.add (-2) w)) sx (cF w) sv, DecField.mul_comm sy sx, df_add_right_neg]
          · have hsy : sy = DecField.zero := by
              have hrb : isSl2Root β = false := by
                unfold isSl2Root
                have h0 : β ≠ 0 := fun h => hβ (Or.inl h)
                have h2 : β ≠ 2 := fun h => hβ (Or.inr (Or.inl h))
                have hm : β ≠ -2 := fun h => hβ (Or.inr (Or.inr h))
                simp [h0, h2, hm]
              exact hreadF (isSl2Root β) hrb y
            rw [hsy]
            cases isSl2Root (Int.add α β) <;> cases hasWt (Int.add β w) <;> cases hasWt (Int.add α w) <;>
              simp [df_mul_zero, df_zero_mul, df_neg_zero, DecField.zero_add]
        · have hsx : sx = DecField.zero := by
            have hra : isSl2Root α = false := by
              unfold isSl2Root
              have h0 : α ≠ 0 := fun h => hα (Or.inl h)
              have h2 : α ≠ 2 := fun h => hα (Or.inr (Or.inl h))
              have hm : α ≠ -2 := fun h => hα (Or.inr (Or.inr h))
              simp [h0, h2, hm]
            exact hreadF (isSl2Root α) hra x
          rw [hsx]
          cases isSl2Root (Int.add α β) <;> cases hasWt (Int.add β w) <;> cases hasWt (Int.add α w) <;>
            simp [df_mul_zero, df_zero_mul, df_neg_zero, DecField.zero_add]

/-- Weight predicate for the (d+1)-dimensional irreducible sl_2-module V(d). -/
private def isSimpleWt (d : Nat) (w : Int) : Bool :=
  decide (w ≤ Int.ofNat d ∧ -Int.ofNat d ≤ w ∧ (Int.ofNat d - w) % 2 = 0)

/-- The (d+1)-dimensional highest-weight sl_2-module V(d). -/
private def sl2Simple (K : Type) [DecField K] (d : Nat) : GTMod (sl2LieAlg K) :=
  mkSl2ScalarMod K
    (isSimpleWt d)
    (fun w => intCast w)
    (fun w =>
      let k : Nat := ((Int.ofNat d - w) / 2).toNat
      natCast (k * (d - k + 1)))
    (fun _ => DecField.one)
    (fun w _ _ => by
      dsimp only
      rw [intCast_add w 2, DecField.mul_comm _ (intCast w), ← df_neg_mul, ← df_right_distrib,
          DecField.add_comm (intCast w), DecField.add_assoc, df_add_right_neg, df_add_zero]
      rfl)
    (fun w _ _ => by
      have hm : w - 2 = w + (-2) := rfl
      rw [hm, intCast_add w (-2), df_mul_one, DecField.one_mul, DecField.add_comm (intCast w),
          DecField.add_assoc, df_add_right_neg, df_add_zero, df_mul_one]
      rfl)
    (fun w hw => by
      have hwb : w ≤ Int.ofNat d ∧ -Int.ofNat d ≤ w ∧ (Int.ofNat d - w) % 2 = 0 :=
        of_decide_eq_true hw
      obtain ⟨k, hk_def⟩ : ∃ k : Nat, k = ((Int.ofNat d - w) / 2).toNat := ⟨_, rfl⟩
      have hd_eq : Int.ofNat d = (d : Int) := rfl
      have hk_eq : Int.ofNat k = (k : Int) := rfl
      have hk_le : k ≤ d := by omega
      have hw_eq : w = Int.ofNat d - 2 * Int.ofNat k := by omega
      have hterm1 : (if isSimpleWt d (w - 2) = true then
          DecField.mul (natCast (((Int.ofNat d - (w - 2)) / 2).toNat * (d - ((Int.ofNat d - (w - 2)) / 2).toNat + 1))) DecField.one
          else DecField.zero) =
          natCast (K := K) ((k + 1) * (d - k)) := by
        by_cases hlt : k < d
        · have hwm : isSimpleWt d (w - 2) = true := by unfold isSimpleWt; exact decide_eq_true (by omega)
          have hkm : ((Int.ofNat d - (w - 2)) / 2).toNat = k + 1 := by omega
          have hsub : d - (k + 1) + 1 = d - k := by omega
          simp only [hwm, ↓reduceIte, df_mul_one, hkm, hsub]
        · have hkeq : k = d := by omega
          have hwm : isSimpleWt d (w - 2) = false := by unfold isSimpleWt; exact decide_eq_false (by omega)
          simp only [hwm, Bool.false_eq_true, ↓reduceIte, hkeq, Nat.sub_self, Nat.mul_zero]
          rfl
      have hterm2 : (if isSimpleWt d (w + 2) = true then
          DecField.mul DecField.one (natCast (((Int.ofNat d - w) / 2).toNat * (d - ((Int.ofNat d - w) / 2).toNat + 1)))
          else DecField.zero) =
          natCast (K := K) (k * (d - k + 1)) := by
        by_cases hk0 : k = 0
        · have hwp : isSimpleWt d (w + 2) = false := by unfold isSimpleWt; exact decide_eq_false (by omega)
          simp only [hwp, Bool.false_eq_true, ↓reduceIte, hk0, Nat.zero_mul]
          rfl
        · have hwp : isSimpleWt d (w + 2) = true := by unfold isSimpleWt; exact decide_eq_true (by omega)
          simp only [hwp, ↓reduceIte, DecField.one_mul, ← hk_def]
      rw [hterm1, hterm2]
      have hint : Int.ofNat ((k + 1) * (d - k)) + (-Int.ofNat (k * (d - k + 1))) = w := by
        have hnat : (k + 1) * (d - k) + 2 * k = k * (d - k + 1) + d := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
        have ha : Int.ofNat ((k + 1) * (d - k)) = (((k + 1) * (d - k) : Nat) : Int) := rfl
        have hb : Int.ofNat (k * (d - k + 1)) = ((k * (d - k + 1) : Nat) : Int) := rfl
        omega
      rw [← hint, intCast_add, intCast_neg]
      rfl)

private lemma sl2Simple_isFinDim {K : Type} [DecField K] (d : Nat) :
    IsFinDimMod (sl2Simple K d) := by
  constructor
  · refine ⟨(List.range (d + 1)).map (fun k => Int.ofNat d - 2 * Int.ofNat k), fun w ⟨v, hv⟩ => ?_⟩
    have hfalse_zero : ∀ (b : Bool), b = false → ∀ u : (sl2SpaceB K b).Carrier, u = (sl2SpaceB K b).zero := by
      intro b hb u; subst hb; cases u; rfl
    cases hw : isSimpleWt d w with
    | false =>
      exact absurd (hfalse_zero (isSimpleWt d w) hw v) hv
    | true =>
      have hwb : w ≤ Int.ofNat d ∧ -Int.ofNat d ≤ w ∧ (Int.ofNat d - w) % 2 = 0 :=
        of_decide_eq_true hw
      obtain ⟨k, hk_def⟩ : ∃ k : Nat, k = ((Int.ofNat d - w) / 2).toNat := ⟨_, rfl⟩
      have hd_eq : Int.ofNat d = (d : Int) := rfl
      have hk_eq : Int.ofNat k = (k : Int) := rfl
      have hk : k ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
      exact List.mem_map.mpr ⟨k, hk, by omega⟩
  · intro w
    change HasFinDim (sl2SpaceB K (isSimpleWt d w))
    cases isSimpleWt d w with
    | true => exact ⟨1, ⟨scalarSpaceEquiv⟩⟩
    | false => exact ⟨0, ⟨zeroSpaceEquiv⟩⟩

private lemma sl2Simple_hw {K : Type} [DecField K] (d : Nat) :
    FinDim ((sl2Simple K d).space (Int.ofNat d)) 1 ∧
    ∀ w : Int, w > Int.ofNat d → ∀ v : ((sl2Simple K d).space w).Carrier, v = ((sl2Simple K d).space w).zero := by
  constructor
  · have h1 : isSimpleWt d (Int.ofNat d) = true := by
      unfold isSimpleWt; have hd_eq : Int.ofNat d = (d : Int) := rfl; exact decide_eq_true (by omega)
    change FinDim (sl2SpaceB K (isSimpleWt d (Int.ofNat d))) 1
    rw [h1]; exact ⟨scalarSpaceEquiv⟩
  · intro w hw v
    have h0 : isSimpleWt d w = false := by unfold isSimpleWt; exact decide_eq_false (by omega)
    have hfalse_zero : ∀ (b : Bool), b = false → ∀ u : (sl2SpaceB K b).Carrier, u = (sl2SpaceB K b).zero := by
      intro b hb u; subst hb; cases u; rfl
    exact hfalse_zero (isSimpleWt d w) h0 v

private lemma hasChar_k0NSmul {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    (n : Nat) (x : K0 (IsWeightFin (L := L))) (χ : W → Int) (hχ : HasChar x χ) :
    HasChar (k0NSmul n x) (fun w => Int.ofNat n * χ w) := by
  induction n with
  | zero =>
    have heq : (fun w => Int.ofNat 0 * χ w) = (fun _ => 0) := funext fun w => Int.zero_mul _
    rw [heq]; exact (part2_proof L).2.1
  | succ n ih =>
    have heq : (fun w => Int.ofNat (n + 1) * χ w) = (fun w => Int.ofNat n * χ w + χ w) :=
      funext fun w => by
        change (Int.ofNat n + 1) * χ w = _
        rw [Int.add_mul, Int.one_mul]
    rw [heq]
    exact (part2_proof L).2.2.1 _ _ _ _ ih hχ

private lemma hasChar_k0ZSmul {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    (z : Int) (x : K0 (IsWeightFin (L := L))) (χ : W → Int) (hχ : HasChar x χ) :
    HasChar (k0ZSmul z x) (fun w => z * χ w) := by
  cases z with
  | ofNat n => exact hasChar_k0NSmul n x χ hχ
  | negSucc n =>
    have heq : (fun w => Int.negSucc n * χ w) = (fun w => -(Int.ofNat (n + 1) * χ w)) :=
      funext fun w => by
        change (-Int.ofNat (n + 1)) * χ w = _
        rw [Int.neg_mul]
    rw [heq]
    exact (part2_proof L).2.2.2.1 _ _ (hasChar_k0NSmul (n + 1) x χ hχ)

private lemma k0Map_add {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    {Sub₁ Sub₂ : GTMod L → Prop} (h : ∀ M, Sub₁ M → Sub₂ M) (x y : K0 Sub₁) :
    K0.map h (K0.add x y) = K0.add (K0.map h x) (K0.map h y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b => rfl

private lemma k0Map_neg {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    {Sub₁ Sub₂ : GTMod L → Prop} (h : ∀ M, Sub₁ M → Sub₂ M) (x : K0 Sub₁) :
    K0.map h (K0.neg x) = K0.neg (K0.map h x) := by
  induction x using Quot.ind with | _ a => rfl

private lemma k0Map_zsmul {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    {Sub₁ Sub₂ : GTMod L → Prop} (h : ∀ M, Sub₁ M → Sub₂ M) (z : Int) (x : K0 Sub₁) :
    K0.map h (k0ZSmul z x) = k0ZSmul z (K0.map h x) := by
  have hns : ∀ n : Nat, K0.map h (k0NSmul n x) = k0NSmul n (K0.map h x) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold k0NSmul
      rw [k0Map_add, ih]
  cases z with
  | ofNat n => exact hns n
  | negSucc n =>
    unfold k0ZSmul
    rw [k0Map_neg, hns]

private lemma sl2Simple_char {K : Type} [DecField K] (d : Nat) :
    HasChar (K0.of (sl2Simple K d) (sl2Simple_isFinDim d).2)
      (fun w => if isSimpleWt d w then 1 else 0) := by
  apply hasChar_eq_mk.mpr
  refine HasCharExpr.gen _ _ _ fun w => ?_
  change ∃ n, FinDim (sl2SpaceB K (isSimpleWt d w)) n ∧ (if isSimpleWt d w then (1 : Int) else 0) = Int.ofNat n
  cases isSimpleWt d w with
  | true => exact ⟨1, ⟨scalarSpaceEquiv⟩, rfl⟩
  | false => exact ⟨0, ⟨zeroSpaceEquiv⟩, rfl⟩

private def foldSumChar (N : Nat) (c : Nat → Int) (w : Int) : Int :=
  (List.range N).foldl (fun acc d => acc + c d * (if isSimpleWt d w then 1 else 0)) 0

private lemma hasChar_foldl_simple {K : Type} [DecField K] (N : Nat) (c : Nat → Int) :
    HasChar
      (K0.map (Sub₁ := IsFinDimMod (L := sl2LieAlg K)) (Sub₂ := IsWeightFin (L := sl2LieAlg K))
        (fun _ h => h.2)
        ((List.range N).foldl
          (fun acc d => K0.add acc (k0ZSmul (c d) (K0.of (sl2Simple K d) (sl2Simple_isFinDim d))))
          K0.zero))
      (foldSumChar N c) := by
  induction N with
  | zero => exact (part2_proof (sl2LieAlg K)).2.1
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [k0Map_add, k0Map_zsmul]
    have hlast : HasChar
        (k0ZSmul (c N) (K0.of (sl2Simple K N) (sl2Simple_isFinDim N).2))
        (fun w => c N * (if isSimpleWt N w then 1 else 0)) :=
      hasChar_k0ZSmul (c N) _ _ (sl2Simple_char N)
    have hsum := (part2_proof (sl2LieAlg K)).2.2.1 _ _ _ _ ih hlast
    have hchar_eq : (fun w => foldSumChar N c w + c N * (if isSimpleWt N w then 1 else 0)) =
        foldSumChar (N + 1) c := funext fun w => by
      unfold foldSumChar
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← hchar_eq]
    exact hsum

private lemma foldSumChar_above (N : Nat) (c : Nat → Int) (w : Int) (hw : ∀ d < N, isSimpleWt d w = false) :
    foldSumChar N c w = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold foldSumChar
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : foldSumChar N c w = 0 := ih (fun d hd => hw d (Nat.lt_succ_of_lt hd))
    change foldSumChar N c w + c N * (if isSimpleWt N w then 1 else 0) = 0
    rw [h1, hw N (Nat.lt_succ_self N)]
    simp

private lemma foldSumChar_zero_imp (N : Nat) (c : Nat → Int)
    (h : foldSumChar N c = fun _ => 0) : ∀ d < N, c d = 0 := by
  induction N with
  | zero => intro d hd; exact absurd hd (Nat.not_lt_zero d)
  | succ N ih =>
    have hN : foldSumChar (N + 1) c (Int.ofNat N) = 0 := congrFun h (Int.ofNat N)
    unfold foldSumChar at hN
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hN
    have habove : foldSumChar N c (Int.ofNat N) = 0 :=
      foldSumChar_above N c (Int.ofNat N) (fun d hd => by
        unfold isSimpleWt
        have hN_eq : Int.ofNat N = (N : Int) := rfl
        have hd_eq : Int.ofNat d = (d : Int) := rfl
        exact decide_eq_false (by omega))
    have hself : isSimpleWt N (Int.ofNat N) = true := by
      unfold isSimpleWt
      have hN_eq : Int.ofNat N = (N : Int) := rfl
      exact decide_eq_true (by omega)
    change foldSumChar N c (Int.ofNat N) + c N * (if isSimpleWt N (Int.ofNat N) then 1 else 0) = 0 at hN
    rw [habove, hself] at hN
    simp only [↓reduceIte, Int.mul_one, Int.zero_add] at hN
    have hcN : c N = 0 := hN
    have hprev : foldSumChar N c = fun _ => 0 := funext fun w => by
      have hw := congrFun h w
      unfold foldSumChar at hw
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hw
      change foldSumChar N c w + c N * (if isSimpleWt N w then 1 else 0) = 0 at hw
      rw [hcN, Int.zero_mul, Int.add_zero] at hw
      exact hw
    intro d hd
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with
    | inl hlt => exact ih hprev d hlt
    | inr heq => rw [heq]; exact hcN

/-! ## Section 6: Part 4 (Big-Cell Intersection Coordinate Ring K[z, z^{-1}] in W_fin \ O) -/

private def isEvenInt (w : Int) : Bool :=
  decide (w % 2 = 0)

/-- The (sl_2, T)-module O(U_0 ∩ U_∞) = K[z, z^{-1}] with H(z^n)=2nz^n, E(z^n)=nz^{n+1}, F(z^n)=-nz^{n-1}. -/
private def sl2Laurent (K : Type) [DecField K] : GTMod (sl2LieAlg K) :=
  mkSl2ScalarMod K
    isEvenInt
    (fun w => intCast w)
    (fun w => intCast (w / 2))
    (fun w => DecField.neg (intCast (w / 2)))
    (fun w _ _ => by
      rw [intCast_add w 2, DecField.mul_comm (intCast (w / 2)) (intCast w),
          ← df_neg_mul, ← df_right_distrib,
          DecField.add_comm (intCast w) (intCast 2), DecField.add_assoc, df_add_right_neg, df_add_zero]
      rfl)
    (fun w _ _ => by
      have hm : w - 2 = w + (-2) := rfl
      rw [hm, intCast_add w (-2), DecField.mul_comm (DecField.neg (intCast (w / 2))) (intCast w),
          ← df_neg_mul, ← df_right_distrib, DecField.add_comm (intCast w) (intCast (-2)),
          DecField.add_assoc, df_add_right_neg, df_add_zero]
      change DecField.mul (DecField.neg (natCast 2)) (DecField.neg (intCast (w / 2))) =
        DecField.neg (DecField.mul (natCast 2) (DecField.neg (intCast (w / 2))))
      rw [df_neg_mul])
    (fun w hw => by
      have hev : w % 2 = 0 := of_decide_eq_true hw
      have hwm : isEvenInt (w - 2) = true := decide_eq_true (by omega)
      have hwp : isEvenInt (w + 2) = true := decide_eq_true (by omega)
      simp only [hwm, hwp, ↓reduceIte]
      have hdm : (w - 2) / 2 = w / 2 - 1 := by omega
      have hdp : (w + 2) / 2 = w / 2 + 1 := by omega
      rw [hdm, hdp, df_mul_neg, df_neg_mul, df_neg_neg]
      have hsub : w / 2 - 1 = w / 2 + (-1) := rfl
      rw [hsub, intCast_add (w / 2) (-1), intCast_add (w / 2) 1, df_right_distrib, df_right_distrib, df_neg_add]
      have h1 : intCast (K := K) (-1) = DecField.neg DecField.one := by
        change DecField.neg (DecField.add DecField.zero DecField.one) = DecField.neg DecField.one
        rw [DecField.zero_add]
      have h2 : intCast (K := K) 1 = DecField.one := DecField.zero_add DecField.one
      rw [h1, h2, df_neg_mul, df_neg_neg, DecField.one_mul,
          DecField.add_assoc, ← DecField.add_assoc (intCast (w / 2)),
          DecField.add_comm (intCast (w / 2)) (DecField.mul (intCast (w / 2)) (intCast (w / 2))),
          ← DecField.add_assoc (DecField.neg (DecField.mul (intCast (w / 2)) (intCast (w / 2)))),
          ← DecField.add_assoc (DecField.neg (DecField.mul (intCast (w / 2)) (intCast (w / 2)))),
          DecField.add_left_neg, DecField.zero_add, ← intCast_add]
      congr 1; omega)

private lemma sl2Laurent_props (K : Type) [DecField K] :
    IsWeightFin (sl2Laurent K) ∧
    ¬ IsInCatO (sl2Laurent K) ∧
    ∀ n : Int, FinDim ((sl2Laurent K).space (2 * n)) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    change HasFinDim (sl2SpaceB K (isEvenInt w))
    cases isEvenInt w with
    | true => exact ⟨1, ⟨scalarSpaceEquiv⟩⟩
    | false => exact ⟨0, ⟨zeroSpaceEquiv⟩⟩
  · intro ⟨_, N, hN⟩
    obtain ⟨w, hw_def⟩ : ∃ w : Int, w = 2 * (Int.ofNat N.toNat + 1) := ⟨_, rfl⟩
    have hnt : Int.ofNat N.toNat = (N.toNat : Int) := rfl
    have hgt : w > N := by omega
    have hev : isEvenInt w = true := by unfold isEvenInt; exact decide_eq_true (by omega)
    have h0 := hN w hgt (sl2WriteB (isEvenInt w) DecField.one)
    have h1 : sl2ReadB (isEvenInt w) (sl2WriteB (isEvenInt w) DecField.one) =
        sl2ReadB (isEvenInt w) ((sl2Laurent K).space w).zero :=
      congrArg (sl2ReadB (isEvenInt w)) h0
    have hL : sl2ReadB (isEvenInt w) (sl2WriteB (isEvenInt w) (DecField.one (K := K))) = DecField.one := by
      rw [hev]; rfl
    have hR : sl2ReadB (isEvenInt w) ((sl2Laurent K).space w).zero = DecField.zero := by
      change sl2ReadB (isEvenInt w) (sl2SpaceB K (isEvenInt w)).zero = DecField.zero
      rw [hev]; rfl
    rw [hL, hR] at h1
    exact DecField.zero_ne_one h1.symm
  · intro n
    have hev : isEvenInt (2 * n) = true := decide_eq_true (by omega)
    change FinDim (sl2SpaceB K (isEvenInt (2 * n))) 1
    rw [hev]; exact ⟨scalarSpaceEquiv⟩

/-! ## Section 7: Part 5a (Eilenberg Swindle in Mod(g, T)) -/

/-- Countable direct product of a (g, T)-module M. -/
private def gtCountableProd {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    (M : GTMod L) : GTMod L where
  space := fun w =>
    { Carrier := Nat → (M.space w).Carrier
      zero := fun _ => (M.space w).zero
      add := fun f g n => (M.space w).add (f n) (g n)
      neg := fun f n => (M.space w).neg (f n)
      smul := fun a f n => (M.space w).smul a (f n)
      add_assoc := fun f g h => funext fun n => (M.space w).add_assoc (f n) (g n) (h n)
      add_comm := fun f g => funext fun n => (M.space w).add_comm (f n) (g n)
      zero_add := fun f => funext fun n => (M.space w).zero_add (f n)
      add_left_neg := fun f => funext fun n => (M.space w).add_left_neg (f n)
      smul_add := fun a f g => funext fun n => (M.space w).smul_add a (f n) (g n)
      add_smul := fun a b f => funext fun n => (M.space w).add_smul a b (f n)
      mul_smul := fun a b f => funext fun n => (M.space w).mul_smul a b (f n)
      one_smul := fun f => funext fun n => (M.space w).one_smul (f n) }
  act := fun α w x f n => M.act α w x (f n)
  act_add_left := fun α w x₁ x₂ f => funext fun n => M.act_add_left α w x₁ x₂ (f n)
  act_smul_left := fun α w a x f => funext fun n => M.act_smul_left α w a x (f n)
  act_add_right := fun α w x f g => funext fun n => M.act_add_right α w x (f n) (g n)
  act_smul_right := fun α w a x f => funext fun n => M.act_smul_right α w a x (f n)
  act_bracket := fun α β w x y f => by
    funext n
    have hcast : ∀ {w₁ w₂ : W} (h : w₁ = w₂) (g : Nat → (M.space w₁).Carrier),
        castW (fun t => {
          Carrier := Nat → (M.space t).Carrier
          zero := fun _ => (M.space t).zero
          add := fun f g n => (M.space t).add (f n) (g n)
          neg := fun f n => (M.space t).neg (f n)
          smul := fun a f n => (M.space t).smul a (f n)
          add_assoc := fun f g h => funext fun n => (M.space t).add_assoc (f n) (g n) (h n)
          add_comm := fun f g => funext fun n => (M.space t).add_comm (f n) (g n)
          zero_add := fun f => funext fun n => (M.space t).zero_add (f n)
          add_left_neg := fun f => funext fun n => (M.space t).add_left_neg (f n)
          smul_add := fun a f g => funext fun n => (M.space t).smul_add a (f n) (g n)
          add_smul := fun a b f => funext fun n => (M.space t).add_smul a b (f n)
          mul_smul := fun a b f => funext fun n => (M.space t).mul_smul a b (f n)
          one_smul := fun f => funext fun n => (M.space t).one_smul (f n) }) h g n =
          castW M.space h (g n) := by
      intro w₁ w₂ h g; cases h; rfl
    dsimp only
    rw [hcast, hcast]
    exact M.act_bracket α β w x y (f n)

private lemma gt_act_zero_right {K W : Type} [DecField K] [WeightGroup W] {L : GradedLieAlg K W}
    (M : GTMod L) (α w : W) (x : (L.space α).Carrier) :
    M.act α w x (M.space w).zero = (M.space (WeightGroup.add α w)).zero := by
  have h0 : M.act α w x (M.space w).zero =
      (M.space (WeightGroup.add α w)).add (M.act α w x (M.space w).zero) (M.act α w x (M.space w).zero) := by
    rw [← M.act_add_right, (M.space w).zero_add]
  have h1 := congrArg ((M.space _).add ((M.space _).neg (M.act α w x (M.space w).zero))) h0
  rw [(M.space _).add_left_neg, ← (M.space _).add_assoc,
      (M.space _).add_left_neg, (M.space _).zero_add] at h1
  exact h1.symm

private lemma eilenberg_swindle {K W : Type} [DecField K] [WeightGroup W]
    (L : GradedLieAlg K W) (M : GTMod L) :
    K0.of (Sub := IsAllMod (L := L)) M trivial = K0.zero := by
  let P := gtCountableProd M
  let i : GTMap M P := {
    map := fun w => {
      toFun := fun v n => match n with | 0 => v | _ + 1 => (M.space w).zero
      map_add := fun x y => funext fun n => by
        cases n with
        | zero => rfl
        | succ _ => exact ((M.space w).zero_add (M.space w).zero).symm
      map_smul := fun a x => funext fun n => by
        cases n with
        | zero => rfl
        | succ _ => exact (vs_smul_zero (M.space w) a).symm
    }
    act_comm := fun α w x v => funext fun n => by
      cases n with
      | zero => rfl
      | succ _ => exact (gt_act_zero_right M α w x).symm
  }
  let p : GTMap P P := {
    map := fun _ => {
      toFun := fun f n => f (n + 1)
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    act_comm := fun _ _ _ _ => rfl
  }
  have hses : IsSES i p := fun w => by
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ a₂ h; exact congrFun h 0
    · intro g
      refine ⟨fun n => match n with | 0 => (M.space w).zero | k + 1 => g k, funext fun _ => rfl⟩
    · intro f
      constructor
      · intro hf
        refine ⟨f 0, funext fun n => ?_⟩
        cases n with
        | zero => rfl
        | succ k => exact (congrFun hf k).symm
      · intro ⟨a, ha⟩
        funext n
        rw [← ha]; rfl
  have h1 : K0.of (Sub := IsAllMod (L := L)) P trivial =
      K0.add (K0.of (Sub := IsAllMod (L := L)) M trivial) (K0.of (Sub := IsAllMod (L := L)) P trivial) :=
    Quot.sound (K0Rel.ses trivial trivial trivial i p hses)
  have h2 := congrArg (fun z => K0.add z (K0.neg (K0.of (Sub := IsAllMod (L := L)) P trivial))) h1
  have hadd_assoc : ∀ a b c : K0 (IsAllMod (L := L)), K0.add (K0.add a b) c = K0.add a (K0.add b c) := fun a b c => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b =>
    induction c using Quot.ind with | _ c => exact Quot.sound (K0Rel.add_assoc a b c)
  have hadd_comm : ∀ a b : K0 (IsAllMod (L := L)), K0.add a b = K0.add b a := fun a b => by
    induction a using Quot.ind with | _ a =>
    induction b using Quot.ind with | _ b => exact Quot.sound (K0Rel.add_comm a b)
  have hzero_add : ∀ a : K0 (IsAllMod (L := L)), K0.add K0.zero a = a := fun a => by
    induction a using Quot.ind with | _ a => exact Quot.sound (K0Rel.zero_add a)
  have hadd_left_neg : ∀ a : K0 (IsAllMod (L := L)), K0.add (K0.neg a) a = K0.zero := fun a => by
    induction a using Quot.ind with | _ a => exact Quot.sound (K0Rel.add_left_neg a)
  rw [hadd_assoc, hadd_comm (K0.of P trivial) (K0.neg (K0.of P trivial)), hadd_left_neg,
      hadd_comm (K0.of M trivial) K0.zero, hzero_add] at h2
  exact h2.symm

/-! ## Section 8: Part 5b (Quotient Failure of Finite-Dimensional b-Eigenspaces) -/

private def isEvenNonneg (w : Int) : Bool :=
  decide (w ≥ 0 ∧ w % 2 = 0)

private def isEvenPos (w : Int) : Bool :=
  decide (w ≥ 2 ∧ w % 2 = 0)

/-- The lowest-weight Verma module M^-(0) of weight 0: E(e_n) = e_{n+1}, F(e_n) = -n(n-1)e_{n-1}, H(e_n) = 2ne_n. -/
private def sl2AntiVerma (K : Type) [DecField K] : GTMod (sl2LieAlg K) :=
  mkSl2ScalarMod K
    isEvenNonneg
    (fun w => intCast w)
    (fun _ => DecField.one)
    (fun w =>
      let n : Nat := (w / 2).toNat
      DecField.neg (natCast (n * (n - 1))))
    (fun w _ _ => by
      rw [intCast_add w 2, df_mul_one, DecField.one_mul, DecField.add_comm (intCast w),
          DecField.add_assoc, df_add_right_neg, df_add_zero, df_mul_one]
      rfl)
    (fun w _ _ => by
      have hm : w - 2 = w + (-2) := rfl
      rw [hm, intCast_add w (-2), DecField.mul_comm (DecField.neg (natCast ((w / 2).toNat * ((w / 2).toNat - 1)))) (intCast w),
          ← df_neg_mul, ← df_right_distrib,
          DecField.add_comm (intCast w), DecField.add_assoc, df_add_right_neg, df_add_zero]
      change DecField.mul (DecField.neg (natCast 2)) (DecField.neg _) =
        DecField.neg (DecField.mul (natCast 2) (DecField.neg _))
      rw [df_neg_mul])
    (fun w hw => by
      have hwb : w ≥ 0 ∧ w % 2 = 0 := of_decide_eq_true hw
      obtain ⟨n, hn_def⟩ : ∃ n : Nat, n = (w / 2).toNat := ⟨_, rfl⟩
      have hwp : isEvenNonneg (w + 2) = true := by unfold isEvenNonneg; exact decide_eq_true (by omega)
      have hnp : ((w + 2) / 2).toNat = n + 1 := by omega
      have ht1 : (if isEvenNonneg (w - 2) = true then
          DecField.mul DecField.one (DecField.neg (natCast (n * (n - 1)))) else DecField.zero) =
          DecField.neg (natCast (K := K) (n * (n - 1))) := by
        cases hn : n with
        | zero =>
          have hwm : isEvenNonneg (w - 2) = false := by unfold isEvenNonneg; exact decide_eq_false (by omega)
          simp only [hwm, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
          exact df_neg_zero.symm
        | succ n' =>
          have hwm : isEvenNonneg (w - 2) = true := by unfold isEvenNonneg; exact decide_eq_true (by omega)
          simp only [hwm, ↓reduceIte, DecField.one_mul]
      dsimp only
      rw [← hn_def, ht1, hwp]
      simp only [↓reduceIte, hnp, Nat.add_sub_cancel, df_mul_one, df_neg_neg]
      have hint : (-Int.ofNat (n * (n - 1))) + Int.ofNat ((n + 1) * n) = w := by
        have hnat : n * (n - 1) + 2 * n = (n + 1) * n := by
          cases n with
          | zero => rfl
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
        have ha : Int.ofNat (n * (n - 1)) = ((n * (n - 1) : Nat) : Int) := rfl
        have hb : Int.ofNat ((n + 1) * n) = (((n + 1) * n : Nat) : Int) := rfl
        omega
      rw [← hint, intCast_add, intCast_neg]
      rfl)

/-- The submodule N_0 = ⊕_{n ≥ 1} K e_n of M^-(0) (closed under F because F(e_1) = 0). -/
private def sl2AntiVermaSubSingle (K : Type) [DecField K] : GTMod (sl2LieAlg K) :=
  mkSl2ScalarMod K
    isEvenPos
    (fun w => intCast w)
    (fun _ => DecField.one)
    (fun w =>
      let n : Nat := (w / 2).toNat
      DecField.neg (natCast (n * (n - 1))))
    (fun w _ _ => by
      rw [intCast_add w 2, df_mul_one, DecField.one_mul, DecField.add_comm (intCast w),
          DecField.add_assoc, df_add_right_neg, df_add_zero, df_mul_one]
      rfl)
    (fun w _ _ => by
      have hm : w - 2 = w + (-2) := rfl
      rw [hm, intCast_add w (-2), DecField.mul_comm (DecField.neg (natCast ((w / 2).toNat * ((w / 2).toNat - 1)))) (intCast w),
          ← df_neg_mul, ← df_right_distrib,
          DecField.add_comm (intCast w), DecField.add_assoc, df_add_right_neg, df_add_zero]
      change DecField.mul (DecField.neg (natCast 2)) (DecField.neg _) =
        DecField.neg (DecField.mul (natCast 2) (DecField.neg _))
      rw [df_neg_mul])
    (fun w hw => by
      have hwb : w ≥ 2 ∧ w % 2 = 0 := of_decide_eq_true hw
      obtain ⟨n, hn_def⟩ : ∃ n : Nat, n = (w / 2).toNat := ⟨_, rfl⟩
      have hn1 : n ≥ 1 := by omega
      have hwp : isEvenPos (w + 2) = true := by unfold isEvenPos; exact decide_eq_true (by omega)
      have hnp : ((w + 2) / 2).toNat = n + 1 := by omega
      have ht1 : (if isEvenPos (w - 2) = true then
          DecField.mul DecField.one (DecField.neg (natCast (n * (n - 1)))) else DecField.zero) =
          DecField.neg (natCast (K := K) (n * (n - 1))) := by
        by_cases h1 : n = 1
        · have hwm : isEvenPos (w - 2) = false := by unfold isEvenPos; exact decide_eq_false (by omega)
          simp only [hwm, Bool.false_eq_true, ↓reduceIte, h1, Nat.sub_self, Nat.mul_zero]
          exact df_neg_zero.symm
        · have hwm : isEvenPos (w - 2) = true := by unfold isEvenPos; exact decide_eq_true (by omega)
          simp only [hwm, ↓reduceIte, DecField.one_mul]
      dsimp only
      rw [← hn_def, ht1, hwp]
      simp only [↓reduceIte, hnp, Nat.add_sub_cancel, df_mul_one, df_neg_neg]
      have hint : (-Int.ofNat (n * (n - 1))) + Int.ofNat ((n + 1) * n) = w := by
        have hnat : n * (n - 1) + 2 * n = (n + 1) * n := by
          cases n with
          | zero => rfl
          | succ m =>
            simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
        have ha : Int.ofNat (n * (n - 1)) = ((n * (n - 1) : Nat) : Int) := rfl
        have hb : Int.ofNat ((n + 1) * n) = (((n + 1) * n : Nat) : Int) := rfl
        omega
      rw [← hint, intCast_add, intCast_neg]
      rfl)

/-- Inclusion N_0 -> M^-(0). -/
private def sl2AntiVermaInclSingle (K : Type) [DecField K] :
    GTMap (sl2AntiVermaSubSingle K) (sl2AntiVerma K) where
  map := fun w => {
    toFun := fun v => sl2WriteB (isEvenNonneg w) (sl2ReadB (isEvenPos w) v)
    map_add := fun x y => by
      have hr : ∀ b (u v : (sl2SpaceB K b).Carrier),
          sl2ReadB b ((sl2SpaceB K b).add u v) = DecField.add (sl2ReadB b u) (sl2ReadB b v) := fun b u v => by
        cases b with | true => rfl | false => exact (DecField.zero_add DecField.zero).symm
      have hw : ∀ b a c, sl2WriteB (K := K) b (DecField.add a c) =
          (sl2SpaceB K b).add (sl2WriteB b a) (sl2WriteB b c) := fun b _ _ => by cases b <;> rfl
      change sl2WriteB (isEvenNonneg w) (sl2ReadB (isEvenPos w) ((sl2SpaceB K (isEvenPos w)).add x y)) = _
      rw [hr (isEvenPos w) x y, hw (isEvenNonneg w)]; rfl
    map_smul := fun a x => by
      have hr : ∀ b s (u : (sl2SpaceB K b).Carrier),
          sl2ReadB b ((sl2SpaceB K b).smul s u) = DecField.mul s (sl2ReadB b u) := fun b s u => by
        cases b with | true => rfl | false => exact (df_mul_zero s).symm
      have hw : ∀ b s c, sl2WriteB (K := K) b (DecField.mul s c) =
          (sl2SpaceB K b).smul s (sl2WriteB b c) := fun b _ _ => by cases b <;> rfl
      change sl2WriteB (isEvenNonneg w) (sl2ReadB (isEvenPos w) ((sl2SpaceB K (isEvenPos w)).smul a x)) = _
      rw [hr (isEvenPos w) a x, hw (isEvenNonneg w)]; rfl
  }
  act_comm := fun α w x v => by
    have hreadW : ∀ b c, sl2ReadB (K := K) b (sl2WriteB b c) = if b then c else DecField.zero := by
      intro b c; cases b <;> rfl
    have hreadF : ∀ b, b = false → ∀ u : (sl2SpaceB K b).Carrier, sl2ReadB b u = DecField.zero := by
      intro b hb u; subst hb; rfl
    change sl2WriteB (isEvenNonneg (Int.add α w)) (sl2ReadB (isEvenPos (Int.add α w)) (sl2WriteB (isEvenPos (Int.add α w)) _)) =
      sl2WriteB (isEvenNonneg (Int.add α w)) (DecField.mul (sl2Read α x) (DecField.mul _ (sl2ReadB (isEvenNonneg w) (sl2WriteB (isEvenNonneg w) (sl2ReadB (isEvenPos w) v)))))
    rw [hreadW, hreadW]
    by_cases hp : isEvenPos w = true
    · have hwb : w ≥ 2 ∧ w % 2 = 0 := of_decide_eq_true hp
      have hnn : isEvenNonneg w = true := by unfold isEvenNonneg; exact decide_eq_true (by omega)
      rw [hnn]
      simp only [↓reduceIte]
      cases hpt : isEvenPos (Int.add α w) with
      | true => rfl
      | false =>
        cases hnt : isEvenNonneg (Int.add α w) with
        | false => rfl
        | true =>
          have hadd_eq : Int.add α w = α + w := rfl
          have hawt : α + w ≥ 0 ∧ (α + w) % 2 = 0 := by rw [← hadd_eq]; exact of_decide_eq_true hnt
          have haw0 : α + w = 0 := by
            have hnot : ¬ (α + w ≥ 2 ∧ (α + w) % 2 = 0) := by rw [← hadd_eq]; exact of_decide_eq_false hpt
            omega
          by_cases hαm : α = -2
          · have hw2 : w = 2 := by omega
            subst hαm; subst hw2
            have hne0 : ((-2 : Int) == 0) = false := by decide
            have hne2 : ((-2 : Int) == 2) = false := by decide
            have heqm : ((-2 : Int) == -2) = true := by decide
            simp only [hne0, hne2, heqm, Bool.false_eq_true, ↓reduceIte]
            have hcoeff : ((2 : Int) / 2).toNat * (((2 : Int) / 2).toNat - 1) = 0 := rfl
            rw [hcoeff]
            change sl2WriteB (isEvenNonneg (Int.add (-2) 2)) DecField.zero =
              sl2WriteB (isEvenNonneg (Int.add (-2) 2)) (DecField.mul _ (DecField.mul (DecField.neg DecField.zero) _))
            rw [df_neg_zero, df_zero_mul, df_mul_zero]
          · have hα0 : α ≠ 0 := by omega
            have hα2 : α ≠ 2 := by omega
            have hne0 : (α == 0) = false := beq_false_of_ne hα0
            have hne2 : (α == 2) = false := beq_false_of_ne hα2
            have hnem : (α == -2) = false := beq_false_of_ne hαm
            simp only [hne0, hne2, hnem, Bool.false_eq_true, ↓reduceIte, df_zero_mul, df_mul_zero]
    · have hpf : isEvenPos w = false := Bool.eq_false_iff.mpr hp
      have hv0 : sl2ReadB (isEvenPos w) v = DecField.zero := hreadF (isEvenPos w) hpf v
      rw [hv0]
      cases isEvenPos (Int.add α w) <;> cases isEvenNonneg w <;> simp [df_mul_zero]

/-- Countable product of the inclusion N_0 -> M^-(0). -/
private def sl2AntiVermaInclProd (K : Type) [DecField K] :
    GTMap (gtCountableProd (sl2AntiVermaSubSingle K)) (gtCountableProd (sl2AntiVerma K)) where
  map := fun w => {
    toFun := fun f n => ((sl2AntiVermaInclSingle K).map w).toFun (f n)
    map_add := fun f g => funext fun n => ((sl2AntiVermaInclSingle K).map w).map_add (f n) (g n)
    map_smul := fun a f => funext fun n => ((sl2AntiVermaInclSingle K).map w).map_smul a (f n)
  }
  act_comm := fun α w x f => funext fun n => (sl2AntiVermaInclSingle K).act_comm α w x (f n)

private lemma quotient_failure_proof (K : Type) [DecField K] :
    HasFinDimBEigenspace (gtCountableProd (sl2AntiVermaSubSingle K)) ∧
    HasFinDimBEigenspace (gtCountableProd (sl2AntiVerma K)) ∧
    ¬ HasFinDimBEigenspace (gtCoker (sl2AntiVermaInclProd K)) := by
  have htriv_equiv : ∀ (V : VSpace K), (∀ x : V.Carrier, x = V.zero) → HasFinDim V := fun V h =>
    ⟨0, ⟨{
      toLinMap := {
        toFun := fun _ i => Fin.elim0 i
        map_add := fun _ _ => funext fun i => Fin.elim0 i
        map_smul := fun _ _ => funext fun i => Fin.elim0 i
      }
      invFun := fun _ => V.zero
      left_inv := fun x => (h x).symm
      right_inv := fun _ => funext fun i => Fin.elim0 i
    }⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w
    apply htriv_equiv
    intro ⟨f, hf⟩
    apply Subtype.ext
    funext i
    have hzero_of_read : ∀ (b : Bool) (u : (sl2SpaceB K b).Carrier),
        sl2ReadB b u = DecField.zero → u = (sl2SpaceB K b).zero := by
      intro b u hu; cases b with | true => exact hu | false => cases u; rfl
    apply hzero_of_read (isEvenPos w) (f i)
    by_cases hp : isEvenPos w = true
    · have hwb : w ≥ 2 ∧ w % 2 = 0 := of_decide_eq_true hp
      have hwp : isEvenPos (Int.add 2 w) = true := by
        unfold isEvenPos; change decide (2 + w ≥ 2 ∧ (2 + w) % 2 = 0) = true; exact decide_eq_true (by omega)
      have hfi := congrFun hf i
      have hread_eq : sl2ReadB (isEvenPos (Int.add 2 w)) ((sl2AntiVermaSubSingle K).act 2 w (sl2Write 2 DecField.one) (f i)) =
          sl2ReadB (isEvenPos (Int.add 2 w)) ((sl2AntiVermaSubSingle K).space (Int.add 2 w)).zero :=
        congrArg (sl2ReadB (isEvenPos (Int.add 2 w))) hfi
      have hL : sl2ReadB (isEvenPos (Int.add 2 w)) ((sl2AntiVermaSubSingle K).act 2 w (sl2Write 2 DecField.one) (f i)) =
          sl2ReadB (isEvenPos w) (f i) := by
        change sl2ReadB (isEvenPos (Int.add 2 w)) (sl2WriteB (isEvenPos (Int.add 2 w)) _) = _
        have hr2 : sl2Read 2 (sl2Write 2 (DecField.one (K := K))) = DecField.one := rfl
        have hne20 : ((2 : Int) == 0) = false := by decide
        have heq22 : ((2 : Int) == 2) = true := by decide
        rw [hwp, hr2]
        simp only [hne20, heq22, Bool.false_eq_true, ↓reduceIte, DecField.one_mul]
        rfl
      have hR : sl2ReadB (isEvenPos (Int.add 2 w)) ((sl2AntiVermaSubSingle K).space (Int.add 2 w)).zero = DecField.zero := by
        change sl2ReadB (isEvenPos (Int.add 2 w)) (sl2SpaceB K (isEvenPos (Int.add 2 w))).zero = DecField.zero
        rw [hwp]; rfl
      rw [hL, hR] at hread_eq
      exact hread_eq
    · have hpf : isEvenPos w = false := Bool.eq_false_iff.mpr hp
      have hreadF : ∀ b, b = false → ∀ u : (sl2SpaceB K b).Carrier, sl2ReadB b u = DecField.zero := by
        intro b hb u; subst hb; rfl
      exact hreadF (isEvenPos w) hpf (f i)
  · intro w
    apply htriv_equiv
    intro ⟨f, hf⟩
    apply Subtype.ext
    funext i
    have hzero_of_read : ∀ (b : Bool) (u : (sl2SpaceB K b).Carrier),
        sl2ReadB b u = DecField.zero → u = (sl2SpaceB K b).zero := by
      intro b u hu; cases b with | true => exact hu | false => cases u; rfl
    apply hzero_of_read (isEvenNonneg w) (f i)
    by_cases hp : isEvenNonneg w = true
    · have hwb : w ≥ 0 ∧ w % 2 = 0 := of_decide_eq_true hp
      have hwp : isEvenNonneg (Int.add 2 w) = true := by
        unfold isEvenNonneg; change decide (2 + w ≥ 0 ∧ (2 + w) % 2 = 0) = true; exact decide_eq_true (by omega)
      have hfi := congrFun hf i
      have hread_eq : sl2ReadB (isEvenNonneg (Int.add 2 w)) ((sl2AntiVerma K).act 2 w (sl2Write 2 DecField.one) (f i)) =
          sl2ReadB (isEvenNonneg (Int.add 2 w)) ((sl2AntiVerma K).space (Int.add 2 w)).zero :=
        congrArg (sl2ReadB (isEvenNonneg (Int.add 2 w))) hfi
      have hL : sl2ReadB (isEvenNonneg (Int.add 2 w)) ((sl2AntiVerma K).act 2 w (sl2Write 2 DecField.one) (f i)) =
          sl2ReadB (isEvenNonneg w) (f i) := by
        change sl2ReadB (isEvenNonneg (Int.add 2 w)) (sl2WriteB (isEvenNonneg (Int.add 2 w)) _) = _
        have hr2 : sl2Read 2 (sl2Write 2 (DecField.one (K := K))) = DecField.one := rfl
        have hne20 : ((2 : Int) == 0) = false := by decide
        have heq22 : ((2 : Int) == 2) = true := by decide
        rw [hwp, hr2]
        simp only [hne20, heq22, Bool.false_eq_true, ↓reduceIte, DecField.one_mul]
        rfl
      have hR : sl2ReadB (isEvenNonneg (Int.add 2 w)) ((sl2AntiVerma K).space (Int.add 2 w)).zero = DecField.zero := by
        change sl2ReadB (isEvenNonneg (Int.add 2 w)) (sl2SpaceB K (isEvenNonneg (Int.add 2 w))).zero = DecField.zero
        rw [hwp]; rfl
      rw [hL, hR] at hread_eq
      exact hread_eq
    · have hpf : isEvenNonneg w = false := Bool.eq_false_iff.mpr hp
      have hreadF : ∀ b, b = false → ∀ u : (sl2SpaceB K b).Carrier, sl2ReadB b u = DecField.zero := by
        intro b hb u; subst hb; rfl
      exact hreadF (isEvenNonneg w) hpf (f i)
  · intro hfin
    obtain ⟨n, ⟨e⟩⟩ := hfin 0
    -- In weight 2, sl2AntiVermaInclProd is surjective (in fact identity on Nat → K), so coker at weight 2 is trivial!
    have hcok2_zero : ∀ q : ((gtCoker (sl2AntiVermaInclProd K)).space (Int.add 2 0)).Carrier,
        q = ((gtCoker (sl2AntiVermaInclProd K)).space (Int.add 2 0)).zero := by
      intro q
      induction q using Quot.ind with | _ g =>
      apply Quot.sound
      refine ⟨g, funext fun i => ?_⟩
      let gi : K := g i
      have hgi : gi = DecField.add gi (DecField.neg DecField.zero) := by
        rw [df_neg_zero, df_add_zero]
      exact hgi
    -- Embed FinSpace K (n + 1) injectively into sl2BEigenspace (gtCoker incl) 0
    let emb : LinMap (FinSpace K (n + 1)) (sl2BEigenspace (gtCoker (sl2AntiVermaInclProd K)) 0) := {
      toFun := fun x =>
        ⟨Quot.mk _ (fun i : Nat => (if h : i < n + 1 then x ⟨i, h⟩ else DecField.zero (K := K) : K)),
         hcok2_zero _⟩
      map_add := fun x y => Subtype.ext (congrArg (Quot.mk _) (funext fun i => by
        by_cases h : i < n + 1
        · change (if h' : i < n + 1 then DecField.add (x ⟨i, h'⟩) (y ⟨i, h'⟩) else DecField.zero (K := K)) =
            DecField.add (if h' : i < n + 1 then x ⟨i, h'⟩ else DecField.zero (K := K))
              (if h' : i < n + 1 then y ⟨i, h'⟩ else DecField.zero (K := K))
          simp only [h, ↓reduceDIte]
        · change (if h' : i < n + 1 then DecField.add (x ⟨i, h'⟩) (y ⟨i, h'⟩) else DecField.zero (K := K)) =
            DecField.add (if h' : i < n + 1 then x ⟨i, h'⟩ else DecField.zero (K := K))
              (if h' : i < n + 1 then y ⟨i, h'⟩ else DecField.zero (K := K))
          simp only [h, ↓reduceDIte, DecField.zero_add]))
      map_smul := fun a x => Subtype.ext (congrArg (Quot.mk _) (funext fun i => by
        by_cases h : i < n + 1
        · change (if h' : i < n + 1 then DecField.mul a (x ⟨i, h'⟩) else DecField.zero (K := K)) =
            DecField.mul a (if h' : i < n + 1 then x ⟨i, h'⟩ else DecField.zero (K := K))
          simp only [h, ↓reduceDIte]
        · change (if h' : i < n + 1 then DecField.mul a (x ⟨i, h'⟩) else DecField.zero (K := K)) =
            DecField.mul a (if h' : i < n + 1 then x ⟨i, h'⟩ else DecField.zero (K := K))
          simp only [h, ↓reduceDIte, df_mul_zero]))
    }
    -- Show emb is injective (at weight 0, N_0 has 0-dim space so CokerRel is equality)
    have hemb_inj : ∀ x y : (FinSpace K (n + 1)).Carrier, emb.toFun x = emb.toFun y → x = y := by
      intro x y hxy
      have hq : Quot.mk (CokerRel ((sl2AntiVermaInclProd K).map 0))
          (fun i : Nat => (if h : i < n + 1 then x ⟨i, h⟩ else DecField.zero (K := K) : K)) =
          Quot.mk (CokerRel ((sl2AntiVermaInclProd K).map 0))
          (fun i : Nat => (if h : i < n + 1 then y ⟨i, h⟩ else DecField.zero (K := K) : K)) :=
        congrArg Subtype.val hxy
      let unq : ((gtCoker (sl2AntiVermaInclProd K)).space 0).Carrier → (Nat → K) :=
        Quot.lift (fun (f : Nat → K) => f) (fun f₁ f₂ ⟨u, hu⟩ => funext fun i => by
          let f1i : K := f₁ i
          let f2i : K := f₂ i
          have hui : (((sl2AntiVermaInclProd K).map 0).toFun u i : K) = DecField.zero (K := K) := rfl
          have h1 : (((sl2AntiVermaInclProd K).map 0).toFun u i : K) =
              DecField.add f1i (DecField.neg f2i) := congrFun hu i
          rw [hui] at h1
          exact (vs_add_eq_zero_iff (scalarSpace K) f1i f2i).mp h1.symm)
      have hfun := congrArg unq hq
      funext j
      have hj : (if h : j.val < n + 1 then x ⟨j.val, h⟩ else DecField.zero (K := K)) =
          (if h : j.val < n + 1 then y ⟨j.val, h⟩ else DecField.zero (K := K)) := congrFun hfun j.val
      rw [dif_pos j.isLt, dif_pos j.isLt] at hj
      exact hj
    let T := linMapComp e.toLinMap emb
    have hT_inj : ∀ x y, T.toFun x = T.toFun y → x = y := fun x y h => by
      have h1 : e.invFun (e.toLinMap.toFun (emb.toFun x)) = e.invFun (e.toLinMap.toFun (emb.toFun y)) :=
        congrArg e.invFun h
      rw [e.left_inv, e.left_inv] at h1
      exact hemb_inj x y h1
    have hle : n + 1 ≤ n := finDim_inj_le T hT_inj
    exact Nat.not_succ_le_self n hle

end OMA.S_mo_416066

theorem OMA.solution : type_of% @OMA.S_mo_416066.main := by
  refine ⟨⟨Bool, ⟨{
    zero := false
    one := true
    add := xor
    neg := id
    mul := and
    inv := id
    decEq := inferInstance
    add_assoc := by decide
    add_comm := by decide
    zero_add := by decide
    add_left_neg := by decide
    mul_assoc := by decide
    mul_comm := by decide
    one_mul := by decide
    left_distrib := by decide
    zero_ne_one := by decide
    mul_inv_cancel := by decide
  }⟩⟩, ?_⟩
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W _ L
    exact OMA.S_mo_416066.part1_proof L
  · intro W _ L
    exact OMA.S_mo_416066.part2_proof L
  · refine ⟨OMA.S_mo_416066.sl2Simple K, OMA.S_mo_416066.sl2Simple_isFinDim,
      OMA.S_mo_416066.sl2Simple_hw, ?_⟩
    intro N c hzero
    have hch := OMA.S_mo_416066.hasChar_foldl_simple (K := K) N c
    rw [hzero] at hch
    have h0 := (OMA.S_mo_416066.part2_proof (OMA.S_mo_416066.sl2LieAlg K)).2.1
    have huniq := ((OMA.S_mo_416066.part2_proof (OMA.S_mo_416066.sl2LieAlg K)).1 OMA.S_mo_416066.K0.zero)
    obtain ⟨χ, _, hχu⟩ := huniq
    have heq : OMA.S_mo_416066.foldSumChar N c = fun _ => 0 :=
      (hχu _ hch).trans (hχu _ h0).symm
    exact OMA.S_mo_416066.foldSumChar_zero_imp N c heq
  · exact ⟨OMA.S_mo_416066.sl2Laurent K, OMA.S_mo_416066.sl2Laurent_props K⟩
  · intro W _ L M
    exact OMA.S_mo_416066.eilenberg_swindle L M
  · exact ⟨OMA.S_mo_416066.gtCountableProd (OMA.S_mo_416066.sl2AntiVermaSubSingle K),
      OMA.S_mo_416066.gtCountableProd (OMA.S_mo_416066.sl2AntiVerma K),
      OMA.S_mo_416066.sl2AntiVermaInclProd K,
      OMA.S_mo_416066.quotient_failure_proof K⟩
