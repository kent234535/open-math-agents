import OMAStatements.S_mo_321228

/-!
# Proof of MathOverflow 321228: Making the Group Completion in Homology Sense Unique via the Plus Construction

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of the main theorem:
1. Eckmann–Hilton argument showing that any group with `EckmannHiltonData` is abelian and hypoabelian.
2. Universal uniqueness of McDuff–Segal homological localizations.
3. Full first-principles algebraic verification of the dyadic rationals `ℤ[1/2]` (`Dyadic`) and
   the Baumslag–Solitar group `BS(1, 2) = ℤ[1/2] ⋊₂ ℤ`, establishing its non-abelianness,
   exact commutator subgroup `ℤ[1/2] × {0}`, abelianization isomorphism `ℤ ≃ BS(1, 2)ᵃᵇ`,
   bijectivity of `u ↦ 2u - u` on `ℤ[1/2]`, hypoabelianness (trivial Quillen plus construction),
   and non-isomorphism with `ℤ`.
-/

namespace OMA.P_mo_321228

open OMA.S_mo_321228

/-! ## Section 1: Eckmann–Hilton rigidity and abelian/hypoabelian groups -/

private theorem grp_inv_one {G : Type} (gG : GrpStruct G) : gG.inv gG.one = gG.one := by
  have h := gG.inv_mul_cancel gG.one
  rw [gG.mul_one] at h
  exact h

private theorem eh_e_eq_one {G : Type} {gG : GrpStruct G} (eh : EckmannHiltonData gG) :
    eh.e = gG.one := by
  calc
    eh.e = eh.op eh.e eh.e := (eh.e_op eh.e).symm
    _ = eh.op (gG.mul eh.e gG.one) (gG.mul gG.one eh.e) := by
          rw [gG.mul_one, gG.one_mul]
    _ = gG.mul (eh.op eh.e gG.one) (eh.op gG.one eh.e) := eh.interchange eh.e gG.one gG.one eh.e
    _ = gG.mul gG.one gG.one := by rw [eh.e_op, eh.op_e]
    _ = gG.one := gG.one_mul gG.one

private theorem eh_isAbelian {G : Type} {gG : GrpStruct G} (eh : EckmannHiltonData gG) :
    IsAbelian gG := by
  intro a b
  have he : eh.e = gG.one := eh_e_eq_one eh
  have h1 : eh.op a b = gG.mul a b := by
    calc
      eh.op a b = eh.op (gG.mul a gG.one) (gG.mul gG.one b) := by
            rw [gG.mul_one, gG.one_mul]
      _ = gG.mul (eh.op a gG.one) (eh.op gG.one b) := eh.interchange a gG.one gG.one b
      _ = gG.mul (eh.op a eh.e) (eh.op eh.e b) := by rw [he]
      _ = gG.mul a b := by rw [eh.op_e, eh.e_op]
  have h2 : eh.op a b = gG.mul b a := by
    calc
      eh.op a b = eh.op (gG.mul gG.one a) (gG.mul b gG.one) := by
            rw [gG.one_mul, gG.mul_one]
      _ = gG.mul (eh.op gG.one b) (eh.op a gG.one) := eh.interchange gG.one a b gG.one
      _ = gG.mul (eh.op eh.e b) (eh.op a eh.e) := by rw [he]
      _ = gG.mul b a := by rw [eh.e_op, eh.op_e]
  exact h1.symm.trans h2

private theorem abelian_comm_eq_one {G : Type} {gG : GrpStruct G} (hab : IsAbelian gG)
    (P : Subgrp gG) {x : G} (hx : InCommSubgrp gG P x) : x = gG.one := by
  induction hx with
  | comm a b _ _ =>
    rw [hab a b, gG.mul_assoc b a (gG.inv a), gG.mul_inv_cancel, gG.mul_one, gG.mul_inv_cancel]
  | one => rfl
  | mul _ _ ih1 ih2 => rw [ih1, ih2, gG.one_mul]
  | inv _ ih => rw [ih, grp_inv_one]

private theorem abelian_isHypoabelian {G : Type} {gG : GrpStruct G} (hab : IsAbelian gG) :
    IsHypoabelian gG := by
  intro P hP x hx
  exact abelian_comm_eq_one hab P (hP x hx)

/-! ## Section 2: Universal uniqueness of homological localization -/

private theorem localization_unique (M : CommMon) (R L₁ L₂ : MMod M)
    (φ₁ : MModHom R L₁) (φ₂ : MModHom R L₂)
    (h₁ : IsHomologyLocalization φ₁) (h₂ : IsHomologyLocalization φ₂) :
    ∃ (α : MModHom L₁ L₂) (β : MModHom L₂ L₁),
      (∀ x : R.A, α.toFun (φ₁.toFun x) = φ₂.toFun x) ∧
      (∀ y : L₁.A, β.toFun (α.toFun y) = y) ∧
      (∀ z : L₂.A, α.toFun (β.toFun z) = z) ∧
      (∀ α' : MModHom L₁ L₂, (∀ x : R.A, α'.toFun (φ₁.toFun x) = φ₂.toFun x) →
        ∀ y : L₁.A, α'.toFun y = α.toFun y) := by
  rcases h₁.2 L₂ h₂.1 φ₂ with ⟨α, hα_comm, hα_uniq⟩
  rcases h₂.2 L₁ h₁.1 φ₁ with ⟨β, hβ_comm, _⟩
  let ba : MModHom L₁ L₁ :=
    { toFun := fun y => β.toFun (α.toFun y)
      map_act := fun m y => by rw [α.map_act, β.map_act] }
  let idL₁ : MModHom L₁ L₁ :=
    { toFun := fun y => y
      map_act := fun _ _ => rfl }
  rcases h₁.2 L₁ h₁.1 φ₁ with ⟨χ₁, _, hχ₁_uniq⟩
  have hba_eq : ∀ y : L₁.A, ba.toFun y = idL₁.toFun y := by
    have h1 := hχ₁_uniq ba (fun x => by change β.toFun (α.toFun (φ₁.toFun x)) = φ₁.toFun x; rw [hα_comm, hβ_comm])
    have h2 := hχ₁_uniq idL₁ (fun _ => rfl)
    intro y
    exact (h1 y).trans (h2 y).symm
  let ab : MModHom L₂ L₂ :=
    { toFun := fun z => α.toFun (β.toFun z)
      map_act := fun m z => by rw [β.map_act, α.map_act] }
  let idL₂ : MModHom L₂ L₂ :=
    { toFun := fun z => z
      map_act := fun _ _ => rfl }
  rcases h₂.2 L₂ h₂.1 φ₂ with ⟨χ₂, _, hχ₂_uniq⟩
  have hab_eq : ∀ z : L₂.A, ab.toFun z = idL₂.toFun z := by
    have h1 := hχ₂_uniq ab (fun x => by change α.toFun (β.toFun (φ₂.toFun x)) = φ₂.toFun x; rw [hβ_comm, hα_comm])
    have h2 := hχ₂_uniq idL₂ (fun _ => rfl)
    intro z
    exact (h1 z).trans (h2 z).symm
  exact ⟨α, β, hα_comm, hba_eq, hab_eq, hα_uniq⟩

/-! ## Section 3: Algebraic properties of the dyadic rationals `ℤ[1/2]` -/

private theorem pow2Int_add (a b : Nat) : pow2Int (a + b) = pow2Int a * pow2Int b := by
  induction a with
  | zero => simp [pow2Int]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [pow2Int]
    rw [ih, Int.mul_assoc]

private theorem pow2Int_pos (n : Nat) : 0 < pow2Int n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [pow2Int]
    omega

private theorem pow2Int_ne_zero (n : Nat) : pow2Int n ≠ 0 := by
  have h := pow2Int_pos n
  omega

private theorem dyadicAdd_zero (u : S_mo_321228.Dyadic) : dyadicAdd u dyadicZero = u := by
  refine Quot.inductionOn u (fun p => ?_)
  apply Quot.sound
  show (p.1 * pow2Int 0 + 0 * pow2Int p.2) * pow2Int p.2 = p.1 * pow2Int (p.2 + 0)
  simp [pow2Int]

private theorem dyadicZero_add (u : S_mo_321228.Dyadic) : dyadicAdd dyadicZero u = u := by
  refine Quot.inductionOn u (fun p => ?_)
  apply Quot.sound
  show (0 * pow2Int p.2 + p.1 * pow2Int 0) * pow2Int p.2 = p.1 * pow2Int (0 + p.2)
  simp [pow2Int]

private theorem dyadicAdd_comm (u v : S_mo_321228.Dyadic) : dyadicAdd u v = dyadicAdd v u := by
  refine Quot.inductionOn u (fun p => ?_)
  refine Quot.inductionOn v (fun q => ?_)
  apply Quot.sound
  show (p.1 * pow2Int q.2 + q.1 * pow2Int p.2) * pow2Int (q.2 + p.2) =
       (q.1 * pow2Int p.2 + p.1 * pow2Int q.2) * pow2Int (p.2 + q.2)
  rw [Int.add_comm (p.1 * pow2Int q.2), Nat.add_comm q.2 p.2]

private theorem dyadicAdd_assoc (u v w : S_mo_321228.Dyadic) :
    dyadicAdd (dyadicAdd u v) w = dyadicAdd u (dyadicAdd v w) := by
  refine Quot.inductionOn u (fun p => ?_)
  refine Quot.inductionOn v (fun q => ?_)
  refine Quot.inductionOn w (fun r => ?_)
  apply Quot.sound
  show ((p.1 * pow2Int q.2 + q.1 * pow2Int p.2) * pow2Int r.2 + r.1 * pow2Int (p.2 + q.2)) *
         pow2Int (p.2 + (q.2 + r.2)) =
       (p.1 * pow2Int (q.2 + r.2) + (q.1 * pow2Int r.2 + r.1 * pow2Int q.2) * pow2Int p.2) *
         pow2Int (p.2 + q.2 + r.2)
  rw [Nat.add_assoc p.2 q.2 r.2]
  apply congrArg (· * pow2Int (p.2 + (q.2 + r.2)))
  rw [pow2Int_add p.2 q.2, pow2Int_add q.2 r.2, Int.add_mul, Int.add_mul, Int.add_assoc]
  have h1 : p.1 * pow2Int q.2 * pow2Int r.2 = p.1 * (pow2Int q.2 * pow2Int r.2) :=
    Int.mul_assoc _ _ _
  have h2 : q.1 * pow2Int p.2 * pow2Int r.2 = q.1 * pow2Int r.2 * pow2Int p.2 := by
    rw [Int.mul_assoc, Int.mul_comm (pow2Int p.2) (pow2Int r.2), ← Int.mul_assoc]
  have h3 : r.1 * (pow2Int p.2 * pow2Int q.2) = r.1 * pow2Int q.2 * pow2Int p.2 := by
    rw [Int.mul_comm (pow2Int p.2) (pow2Int q.2), ← Int.mul_assoc]
  rw [h1, h2, h3]

private theorem dyadicAdd_neg (u : S_mo_321228.Dyadic) : dyadicAdd u (dyadicNeg u) = dyadicZero := by
  refine Quot.inductionOn u (fun p => ?_)
  apply Quot.sound
  show (p.1 * pow2Int p.2 + (-p.1) * pow2Int p.2) * pow2Int 0 = 0 * pow2Int (p.2 + p.2)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

private theorem dyadicNeg_add (u : S_mo_321228.Dyadic) : dyadicAdd (dyadicNeg u) u = dyadicZero := by
  rw [dyadicAdd_comm, dyadicAdd_neg]

private theorem dyadicDouble_eq_add_self (u : S_mo_321228.Dyadic) : dyadicDouble u = dyadicAdd u u := by
  refine Quot.inductionOn u (fun p => ?_)
  apply Quot.sound
  show (2 * p.1) * pow2Int (p.2 + p.2) =
       (p.1 * pow2Int p.2 + p.1 * pow2Int p.2) * pow2Int p.2
  rw [pow2Int_add p.2 p.2]
  have h2 : (2 : Int) * p.1 = p.1 + p.1 := by omega
  rw [h2, Int.add_mul, Int.add_mul, Int.mul_assoc]

private theorem dyadicDiff_eq_id (u : S_mo_321228.Dyadic) :
    dyadicAdd (dyadicDouble u) (dyadicNeg u) = u := by
  rw [dyadicDouble_eq_add_self, dyadicAdd_assoc, dyadicAdd_neg, dyadicAdd_zero]

private theorem dyadicDouble_zero : dyadicDouble dyadicZero = dyadicZero := by
  apply Quot.sound
  show (2 * 0 : Int) * pow2Int 0 = 0 * pow2Int 0
  rfl

private theorem dyadicHalf_zero : dyadicHalf dyadicZero = dyadicZero := by
  apply Quot.sound
  show (0 : Int) * pow2Int 0 = 0 * pow2Int 1
  rfl

private theorem dyadicDouble_half (u : S_mo_321228.Dyadic) : dyadicDouble (dyadicHalf u) = u := by
  refine Quot.inductionOn u (fun p => ?_)
  apply Quot.sound
  show (2 * p.1) * pow2Int p.2 = p.1 * pow2Int (p.2 + 1)
  simp only [pow2Int]
  rw [Int.mul_assoc 2 p.1 (pow2Int p.2), Int.mul_comm p.1 (2 * pow2Int p.2),
      Int.mul_assoc 2 (pow2Int p.2) p.1, Int.mul_comm (pow2Int p.2) p.1]

private theorem dyadicHalf_double (u : S_mo_321228.Dyadic) : dyadicHalf (dyadicDouble u) = u := by
  refine Quot.inductionOn u (fun p => ?_)
  apply Quot.sound
  show (2 * p.1) * pow2Int p.2 = p.1 * pow2Int (p.2 + 1)
  simp only [pow2Int]
  rw [Int.mul_assoc 2 p.1 (pow2Int p.2), Int.mul_comm p.1 (2 * pow2Int p.2),
      Int.mul_assoc 2 (pow2Int p.2) p.1, Int.mul_comm (pow2Int p.2) p.1]

private theorem dyadicDouble_add (u v : S_mo_321228.Dyadic) :
    dyadicDouble (dyadicAdd u v) = dyadicAdd (dyadicDouble u) (dyadicDouble v) := by
  rw [dyadicDouble_eq_add_self, dyadicDouble_eq_add_self, dyadicDouble_eq_add_self]
  rw [dyadicAdd_assoc, ← dyadicAdd_assoc v u v, dyadicAdd_comm v u,
      dyadicAdd_assoc u v v, ← dyadicAdd_assoc]

private theorem dyadicHalf_add (u v : S_mo_321228.Dyadic) :
    dyadicHalf (dyadicAdd u v) = dyadicAdd (dyadicHalf u) (dyadicHalf v) := by
  have h : dyadicDouble (dyadicHalf (dyadicAdd u v)) =
           dyadicDouble (dyadicAdd (dyadicHalf u) (dyadicHalf v)) := by
    rw [dyadicDouble_half, dyadicDouble_add, dyadicDouble_half, dyadicDouble_half]
  have h' := congrArg dyadicHalf h
  rw [dyadicHalf_double, dyadicHalf_double] at h'
  exact h'

private theorem iterFn_double_zero (n : Nat) : iterFn dyadicDouble n dyadicZero = dyadicZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterFn, ih, dyadicDouble_zero]

private theorem iterFn_half_zero (n : Nat) : iterFn dyadicHalf n dyadicZero = dyadicZero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterFn, ih, dyadicHalf_zero]

private theorem iterFn_double_add (n : Nat) (u v : S_mo_321228.Dyadic) :
    iterFn dyadicDouble n (dyadicAdd u v) =
    dyadicAdd (iterFn dyadicDouble n u) (iterFn dyadicDouble n v) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterFn, ih, dyadicDouble_add]

private theorem iterFn_half_add (n : Nat) (u v : S_mo_321228.Dyadic) :
    iterFn dyadicHalf n (dyadicAdd u v) =
    dyadicAdd (iterFn dyadicHalf n u) (iterFn dyadicHalf n v) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterFn, ih, dyadicHalf_add]

private theorem dyadicScalePow2_zero (u : S_mo_321228.Dyadic) : dyadicScalePow2 0 u = u := rfl

private theorem dyadicScalePow2_zero_val (k : Int) : dyadicScalePow2 k dyadicZero = dyadicZero := by
  cases k with
  | ofNat n => exact iterFn_double_zero n
  | negSucc n => exact iterFn_half_zero (n + 1)

private theorem dyadicScalePow2_add_val (k : Int) (u v : S_mo_321228.Dyadic) :
    dyadicScalePow2 k (dyadicAdd u v) =
    dyadicAdd (dyadicScalePow2 k u) (dyadicScalePow2 k v) := by
  cases k with
  | ofNat n => exact iterFn_double_add n u v
  | negSucc n => exact iterFn_half_add (n + 1) u v

private theorem dyadicScalePow2_neg_val (k : Int) (u : S_mo_321228.Dyadic) :
    dyadicScalePow2 k (dyadicNeg u) = dyadicNeg (dyadicScalePow2 k u) := by
  have h1 : dyadicAdd (dyadicScalePow2 k u) (dyadicScalePow2 k (dyadicNeg u)) = dyadicZero := by
    rw [← dyadicScalePow2_add_val, dyadicAdd_neg, dyadicScalePow2_zero_val]
  calc
    dyadicScalePow2 k (dyadicNeg u)
        = dyadicAdd dyadicZero (dyadicScalePow2 k (dyadicNeg u)) := (dyadicZero_add _).symm
    _ = dyadicAdd (dyadicAdd (dyadicNeg (dyadicScalePow2 k u)) (dyadicScalePow2 k u))
          (dyadicScalePow2 k (dyadicNeg u)) := by rw [dyadicNeg_add]
    _ = dyadicAdd (dyadicNeg (dyadicScalePow2 k u))
          (dyadicAdd (dyadicScalePow2 k u) (dyadicScalePow2 k (dyadicNeg u))) := dyadicAdd_assoc _ _ _
    _ = dyadicAdd (dyadicNeg (dyadicScalePow2 k u)) dyadicZero := by rw [h1]
    _ = dyadicNeg (dyadicScalePow2 k u) := dyadicAdd_zero _

private theorem dyadicScalePow2_succ (k : Int) (u : S_mo_321228.Dyadic) :
    dyadicScalePow2 (k + 1) u = dyadicDouble (dyadicScalePow2 k u) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change dyadicScalePow2 0 u = dyadicDouble (dyadicHalf u)
      exact (dyadicDouble_half u).symm
    | succ m =>
      have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h]
      change iterFn dyadicHalf (m + 1) u = dyadicDouble (dyadicHalf (iterFn dyadicHalf (m + 1) u))
      exact (dyadicDouble_half _).symm

private theorem dyadicScalePow2_pred (k : Int) (u : S_mo_321228.Dyadic) :
    dyadicScalePow2 (k - 1) u = dyadicHalf (dyadicScalePow2 k u) := by
  have h := dyadicScalePow2_succ (k - 1) u
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  have h' := congrArg dyadicHalf h
  rw [dyadicHalf_double] at h'
  exact h'.symm

private theorem dyadicScalePow2_add (m n : Int) (u : S_mo_321228.Dyadic) :
    dyadicScalePow2 (m + n) u = dyadicScalePow2 m (dyadicScalePow2 n u) := by
  cases m with
  | ofNat k =>
    induction k with
    | zero =>
      change dyadicScalePow2 (0 + n) u = dyadicScalePow2 0 (dyadicScalePow2 n u)
      rw [Int.zero_add, dyadicScalePow2_zero]
    | succ k ih =>
      have h2 : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
      have h1 : Int.ofNat (k + 1) + n = (Int.ofNat k + n) + 1 := by
        rw [h2]
        omega
      rw [h1, h2, dyadicScalePow2_succ, dyadicScalePow2_succ, ih]
  | negSucc k =>
    induction k with
    | zero =>
      have h1 : Int.negSucc 0 + n = n - 1 := by omega
      have h2 : Int.negSucc 0 = (0 : Int) - 1 := by omega
      rw [h1, h2, dyadicScalePow2_pred, dyadicScalePow2_pred, dyadicScalePow2_zero]
    | succ k ih =>
      have h1 : Int.negSucc (k + 1) + n = (Int.negSucc k + n) - 1 := by omega
      have h2 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
      rw [h1, h2, dyadicScalePow2_pred, dyadicScalePow2_pred, ih]

private def dyadicEqInt (c : Int) : S_mo_321228.Dyadic → Prop :=
  Quot.lift (fun p => p.1 = c * pow2Int p.2) (by
    intro p q h
    apply propext
    constructor
    · intro hp
      have h1 : (c * pow2Int p.2) * pow2Int q.2 = q.1 * pow2Int p.2 := by rw [← hp]; exact h
      have h2 : (c * pow2Int q.2) * pow2Int p.2 = q.1 * pow2Int p.2 := by
        rw [Int.mul_assoc, Int.mul_comm (pow2Int q.2) (pow2Int p.2), ← Int.mul_assoc]
        exact h1
      exact (Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero p.2) h2).symm
    · intro hq
      have h1 : p.1 * pow2Int q.2 = (c * pow2Int q.2) * pow2Int p.2 := by rw [← hq]; exact h
      have h2 : p.1 * pow2Int q.2 = (c * pow2Int p.2) * pow2Int q.2 := by
        rw [Int.mul_assoc, Int.mul_comm (pow2Int p.2) (pow2Int q.2), ← Int.mul_assoc]
        exact h1
      exact Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero q.2) h2)

/-! ## Section 4: The Baumslag–Solitar group `BS(1, 2) = ℤ[1/2] ⋊₂ ℤ` -/

private def bs12Grp : GrpStruct (S_mo_321228.Dyadic × Int) where
  mul := bs12Mul
  one := bs12One
  inv := bs12Inv
  mul_assoc := fun a b c => by
    apply Prod.ext
    · change dyadicAdd (dyadicAdd a.1 (dyadicScalePow2 a.2 b.1))
        (dyadicScalePow2 (a.2 + b.2) c.1) =
        dyadicAdd a.1 (dyadicScalePow2 a.2 (dyadicAdd b.1 (dyadicScalePow2 b.2 c.1)))
      rw [dyadicScalePow2_add, dyadicScalePow2_add_val, dyadicAdd_assoc]
    · exact Int.add_assoc a.2 b.2 c.2
  one_mul := fun a => by
    apply Prod.ext
    · change dyadicAdd dyadicZero (dyadicScalePow2 0 a.1) = a.1
      rw [dyadicScalePow2_zero, dyadicZero_add]
    · exact Int.zero_add a.2
  mul_one := fun a => by
    apply Prod.ext
    · change dyadicAdd a.1 (dyadicScalePow2 a.2 dyadicZero) = a.1
      rw [dyadicScalePow2_zero_val, dyadicAdd_zero]
    · exact Int.add_zero a.2
  inv_mul_cancel := fun a => by
    apply Prod.ext
    · change dyadicAdd (dyadicNeg (dyadicScalePow2 (-a.2) a.1)) (dyadicScalePow2 (-a.2) a.1) = dyadicZero
      exact dyadicNeg_add _
    · exact Int.add_left_neg a.2
  mul_inv_cancel := fun a => by
    apply Prod.ext
    · change dyadicAdd a.1 (dyadicScalePow2 a.2 (dyadicNeg (dyadicScalePow2 (-a.2) a.1))) = dyadicZero
      rw [dyadicScalePow2_neg_val, ← dyadicScalePow2_add, Int.add_right_neg,
          dyadicScalePow2_zero, dyadicAdd_neg]
    · exact Int.add_right_neg a.2

private def bs12Incl : GrpHom intGrp bs12Grp where
  toFun := fun n => (dyadicZero, n)
  map_mul := fun m n => by
    apply Prod.ext
    · change dyadicZero = dyadicAdd dyadicZero (dyadicScalePow2 m dyadicZero)
      rw [dyadicScalePow2_zero_val, dyadicZero_add]
    · rfl

private def bs12Proj : GrpHom bs12Grp intGrp where
  toFun := fun x => x.2
  map_mul := fun _ _ => rfl

private theorem bs12_not_abelian : ¬ IsAbelian bs12Grp := by
  intro hab
  let d1 : S_mo_321228.Dyadic := Quot.mk DyadicRel (1, 0)
  let a : S_mo_321228.Dyadic × Int := (dyadicZero, 1)
  let b : S_mo_321228.Dyadic × Int := (d1, 0)
  have h := congrArg Prod.fst (hab a b)
  change dyadicAdd dyadicZero (dyadicScalePow2 1 d1) =
         dyadicAdd d1 (dyadicScalePow2 0 dyadicZero) at h
  rw [dyadicZero_add, dyadicScalePow2_zero, dyadicAdd_zero] at h
  have h2 : dyadicEqInt 2 (dyadicScalePow2 1 d1) := by
    change (2 * 1 : Int) = 2 * pow2Int 0
    rfl
  rw [h] at h2
  have h1 : (1 : Int) = 2 * pow2Int 0 := h2
  have hcontra : (1 : Int) = 2 := h1
  omega

private theorem bs12_comm_snd_zero (P : Subgrp bs12Grp) {x : S_mo_321228.Dyadic × Int}
    (hx : InCommSubgrp bs12Grp P x) : x.2 = 0 := by
  induction hx with
  | comm a b _ _ =>
    change ((a.2 + b.2) + (-a.2)) + (-b.2) = 0
    omega
  | one => rfl
  | mul _ _ ih1 ih2 =>
    change _ + _ = 0
    omega
  | inv _ ih =>
    change -_ = 0
    omega

private theorem bs12_comm_iff (x : S_mo_321228.Dyadic × Int) :
    InCommSubgrp bs12Grp (topSubgrp bs12Grp) x ↔ x.2 = 0 := by
  constructor
  · exact bs12_comm_snd_zero (topSubgrp bs12Grp)
  · intro hx
    rcases x with ⟨u, n⟩
    simp only at hx
    subst hx
    let a : S_mo_321228.Dyadic × Int := (dyadicZero, 1)
    let b : S_mo_321228.Dyadic × Int := (u, 0)
    have hcomm := InCommSubgrp.comm (gG := bs12Grp) (P := topSubgrp bs12Grp) a b trivial trivial
    have heq : bs12Grp.mul (bs12Grp.mul (bs12Grp.mul a b) (bs12Grp.inv a)) (bs12Grp.inv b) = (u, 0) := by
      apply Prod.ext
      · change dyadicAdd
          (dyadicAdd (dyadicAdd dyadicZero (dyadicScalePow2 1 u))
            (dyadicScalePow2 (1 + 0) (dyadicNeg (dyadicScalePow2 (-1) dyadicZero))))
          (dyadicScalePow2 ((1 + 0) + (-1)) (dyadicNeg (dyadicScalePow2 (-0) u))) = u
        rw [dyadicZero_add, dyadicScalePow2_zero_val]
        have hneg0 : dyadicNeg dyadicZero = dyadicZero := by
          apply Quot.sound
          show (-(0 : Int)) * pow2Int 0 = 0 * pow2Int 0
          rfl
        rw [hneg0, dyadicScalePow2_zero_val, dyadicAdd_zero]
        have h0a : (1 + 0 : Int) + (-1) = 0 := by omega
        have h0b : (-0 : Int) = 0 := by omega
        rw [h0a, h0b, dyadicScalePow2_zero, dyadicScalePow2_zero]
        exact dyadicDiff_eq_id u
      · change ((1 + 0) + (-1)) + (-0) = 0
        omega
    rw [heq] at hcomm
    exact hcomm

private def bs12AbIso (n : Int) : Abelianization bs12Grp :=
  Quot.mk (AbelianizationRel bs12Grp) (bs12Incl.toFun n)

private def bs12AbInv : Abelianization bs12Grp → Int :=
  Quot.lift (fun x => x.2) (by
    intro x y h
    have h0 := (bs12_comm_iff (bs12Grp.mul x (bs12Grp.inv y))).mp h
    change x.2 + (-y.2) = 0 at h0
    omega)

private theorem bs12_isHypoabelian : IsHypoabelian bs12Grp := by
  intro P hP x hx
  have hP_zero : ∀ y : S_mo_321228.Dyadic × Int, P.mem y → y.2 = 0 :=
    fun y hy => bs12_comm_snd_zero P (hP y hy)
  have hcomm_one : ∀ y : S_mo_321228.Dyadic × Int, InCommSubgrp bs12Grp P y → y = bs12One := by
    intro y hy
    induction hy with
    | comm a b ha hb =>
      have ha0 : a.2 = 0 := hP_zero a ha
      have hb0 : b.2 = 0 := hP_zero b hb
      have hcomm_ab : bs12Grp.mul a b = bs12Grp.mul b a := by
        apply Prod.ext
        · change dyadicAdd a.1 (dyadicScalePow2 a.2 b.1) = dyadicAdd b.1 (dyadicScalePow2 b.2 a.1)
          rw [ha0, hb0, dyadicScalePow2_zero, dyadicScalePow2_zero, dyadicAdd_comm]
        · change a.2 + b.2 = b.2 + a.2
          exact Int.add_comm a.2 b.2
      rw [hcomm_ab, bs12Grp.mul_assoc b a (bs12Grp.inv a), bs12Grp.mul_inv_cancel,
          bs12Grp.mul_one, bs12Grp.mul_inv_cancel]
      rfl
    | one => rfl
    | mul _ _ ih1 ih2 =>
      rw [ih1, ih2]
      exact bs12Grp.one_mul bs12One
    | inv _ ih =>
      rw [ih]
      exact grp_inv_one bs12Grp
  exact hcomm_one x (hP x hx)

private theorem bs12_not_iso_int : ¬ Nonempty (GrpIso intGrp bs12Grp) := by
  intro ⟨iso⟩
  apply bs12_not_abelian
  intro a b
  calc
    bs12Grp.mul a b
        = bs12Grp.mul (iso.toHom.toFun (iso.invHom.toFun a))
                      (iso.toHom.toFun (iso.invHom.toFun b)) := by
            rw [iso.right_inv, iso.right_inv]
    _ = iso.toHom.toFun (intGrp.mul (iso.invHom.toFun a) (iso.invHom.toFun b)) :=
          (iso.toHom.map_mul _ _).symm
    _ = iso.toHom.toFun (intGrp.mul (iso.invHom.toFun b) (iso.invHom.toFun a)) := by
          rw [show intGrp.mul (iso.invHom.toFun a) (iso.invHom.toFun b) =
                   intGrp.mul (iso.invHom.toFun b) (iso.invHom.toFun a) from Int.add_comm _ _]
    _ = bs12Grp.mul (iso.toHom.toFun (iso.invHom.toFun b))
                    (iso.toHom.toFun (iso.invHom.toFun a)) := iso.toHom.map_mul _ _
    _ = bs12Grp.mul b a := by rw [iso.right_inv, iso.right_inv]

end OMA.P_mo_321228

/-- Complete constructive proof of the main theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_321228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ eh
    have hab := OMA.P_mo_321228.eh_isAbelian eh
    exact ⟨hab, OMA.P_mo_321228.abelian_isHypoabelian hab⟩
  · exact OMA.P_mo_321228.localization_unique
  · refine ⟨OMA.P_mo_321228.bs12Grp, OMA.P_mo_321228.bs12Incl, OMA.P_mo_321228.bs12Proj,
      fun _ _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      OMA.P_mo_321228.bs12_not_abelian,
      fun ⟨eh⟩ => OMA.P_mo_321228.bs12_not_abelian (OMA.P_mo_321228.eh_isAbelian eh),
      OMA.P_mo_321228.bs12_comm_iff,
      ⟨OMA.P_mo_321228.bs12AbIso, OMA.P_mo_321228.bs12AbInv,
        fun _ => rfl,
        fun _ => rfl,
        fun q => Quot.inductionOn q (fun x => Quot.sound ((OMA.P_mo_321228.bs12_comm_iff _).mpr
          (by change x.2 + (-x.2) = 0; omega)))⟩,
      ⟨fun u v h => by rw [OMA.P_mo_321228.dyadicDiff_eq_id, OMA.P_mo_321228.dyadicDiff_eq_id] at h; exact h,
       fun w => ⟨w, OMA.P_mo_321228.dyadicDiff_eq_id w⟩⟩,
      OMA.P_mo_321228.bs12_isHypoabelian,
      OMA.P_mo_321228.bs12_not_iso_int⟩
