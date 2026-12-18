import OMAStatements.S_mo_387233

open OMA.S_mo_387233

/-!
# Proof of `mo-387233`: (Higher) Flat Connections and the Grothendieck Construction

Completely constructive (zero `Classical.choice`, axioms `[propext, Quot.sound]`).
-/

/-! ### 1. Basic `RMod`, `DGAlg`, `signBool`, and `finSum` algebra helpers -/

private theorem rmod_add_right_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (x : M) :
    mM.add x (mM.neg x) = mM.zero := by
  rw [mM.add_comm, mM.add_left_neg]

private theorem rmod_cancel_left {R M : Type} {rR : CRing R} (mM : RMod rR M) {a b c : M}
    (h : mM.add a b = mM.add a c) : b = c := by
  calc b = mM.add mM.zero b := (mM.zero_add b).symm
    _ = mM.add (mM.add (mM.neg a) a) b := by rw [mM.add_left_neg]
    _ = mM.add (mM.neg a) (mM.add a b) := mM.add_assoc _ _ _
    _ = mM.add (mM.neg a) (mM.add a c) := by rw [h]
    _ = mM.add (mM.add (mM.neg a) a) c := (mM.add_assoc _ _ _).symm
    _ = mM.add mM.zero c := by rw [mM.add_left_neg]
    _ = c := mM.zero_add c

private theorem rmod_neg_unique {R M : Type} {rR : CRing R} (mM : RMod rR M) {x y : M}
    (h : mM.add x y = mM.zero) : y = mM.neg x := by
  apply rmod_cancel_left mM (a := x)
  rw [h, rmod_add_right_neg]

private theorem rmod_neg_zero {R M : Type} {rR : CRing R} (mM : RMod rR M) :
    mM.neg mM.zero = mM.zero :=
  (rmod_neg_unique mM (mM.zero_add mM.zero)).symm

private theorem rmod_neg_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (x : M) :
    mM.neg (mM.neg x) = x :=
  (rmod_neg_unique mM (mM.add_left_neg x)).symm

private theorem rmod_neg_add {R M : Type} {rR : CRing R} (mM : RMod rR M) (x y : M) :
    mM.neg (mM.add x y) = mM.add (mM.neg x) (mM.neg y) := by
  symm
  apply rmod_neg_unique mM
  calc mM.add (mM.add x y) (mM.add (mM.neg x) (mM.neg y))
      = mM.add x (mM.add y (mM.add (mM.neg x) (mM.neg y))) := mM.add_assoc _ _ _
    _ = mM.add x (mM.add (mM.neg x) (mM.add y (mM.neg y))) := by
          rw [← mM.add_assoc y, mM.add_comm y (mM.neg x), mM.add_assoc]
    _ = mM.add x (mM.add (mM.neg x) mM.zero) := by rw [rmod_add_right_neg]
    _ = mM.add x (mM.neg x) := by rw [mM.add_zero]
    _ = mM.zero := rmod_add_right_neg mM x

private theorem rmod_smul_zero {R M : Type} {rR : CRing R} (mM : RMod rR M) (r : R) :
    mM.smul r mM.zero = mM.zero := by
  apply rmod_cancel_left mM (a := mM.smul r mM.zero)
  rw [← mM.smul_add, mM.zero_add, mM.add_zero]

private theorem rmod_smul_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (r : R) (x : M) :
    mM.smul r (mM.neg x) = mM.neg (mM.smul r x) := by
  apply rmod_neg_unique mM
  rw [← mM.smul_add, rmod_add_right_neg, rmod_smul_zero]

private theorem dgalg_zero_mul {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    dA.mul dA.mod.zero a = dA.mod.zero := by
  apply rmod_cancel_left dA.mod (a := dA.mul dA.mod.zero a)
  rw [← dA.right_distrib, dA.mod.zero_add, dA.mod.add_zero]

private theorem dgalg_mul_zero {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    dA.mul a dA.mod.zero = dA.mod.zero := by
  apply rmod_cancel_left dA.mod (a := dA.mul a dA.mod.zero)
  rw [← dA.left_distrib, dA.mod.zero_add, dA.mod.add_zero]

private theorem dgalg_neg_mul {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a b : A) :
    dA.mul (dA.mod.neg a) b = dA.mod.neg (dA.mul a b) := by
  apply rmod_neg_unique dA.mod
  rw [← dA.right_distrib, rmod_add_right_neg, dgalg_zero_mul]

private theorem dgalg_mul_neg {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a b : A) :
    dA.mul a (dA.mod.neg b) = dA.mod.neg (dA.mul a b) := by
  apply rmod_neg_unique dA.mod
  rw [← dA.left_distrib, rmod_add_right_neg, dgalg_mul_zero]

private theorem dgalg_d_zero {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    dA.d dA.mod.zero = dA.mod.zero := by
  apply rmod_cancel_left dA.mod (a := dA.d dA.mod.zero)
  rw [← dA.d_add, dA.mod.zero_add, dA.mod.add_zero]

private theorem dgalg_d_neg {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    dA.d (dA.mod.neg a) = dA.mod.neg (dA.d a) := by
  apply rmod_neg_unique dA.mod
  rw [← dA.d_add, rmod_add_right_neg, dgalg_d_zero]

private theorem dgalg_parity_zero {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    dA.parity dA.mod.zero = dA.mod.zero := by
  apply rmod_cancel_left dA.mod (a := dA.parity dA.mod.zero)
  rw [← dA.parity_add, dA.mod.zero_add, dA.mod.add_zero]

private theorem dgalg_parity_neg {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    dA.parity (dA.mod.neg a) = dA.mod.neg (dA.parity a) := by
  apply rmod_neg_unique dA.mod
  rw [← dA.parity_add, rmod_add_right_neg, dgalg_parity_zero]

private theorem dgalg_d_parity_swap {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    dA.d (dA.parity a) = dA.mod.neg (dA.parity (dA.d a)) := by
  rw [dA.d_parity, rmod_neg_neg]

private theorem signBool_add {R M : Type} {rR : CRing R} (mM : RMod rR M) (b : Bool) (x y : M) :
    signBool mM b (mM.add x y) = mM.add (signBool mM b x) (signBool mM b y) := by
  cases b with
  | false => rfl
  | true => exact rmod_neg_add mM x y

private theorem signBool_smul {R M : Type} {rR : CRing R} (mM : RMod rR M) (b : Bool) (r : R) (x : M) :
    signBool mM b (mM.smul r x) = mM.smul r (signBool mM b x) := by
  cases b with
  | false => rfl
  | true => exact (rmod_smul_neg mM r x).symm

private theorem signBool_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) (b : Bool) (x : M) :
    signBool mM b (mM.neg x) = mM.neg (signBool mM b x) := by
  cases b <;> rfl

private theorem signBool_invol {R M : Type} {rR : CRing R} (mM : RMod rR M) (b : Bool) (x : M) :
    signBool mM b (signBool mM b x) = x := by
  cases b with
  | false => rfl
  | true => exact rmod_neg_neg mM x

private theorem signBool_compose {R M : Type} {rR : CRing R} (mM : RMod rR M) (b1 b2 : Bool) (x : M) :
    signBool mM b1 (signBool mM b2 x) = signBool mM (xor b1 b2) x := by
  cases b1 <;> cases b2 <;> simp [signBool, rmod_neg_neg]

private theorem signBool_mul_left {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (b : Bool) (a c : A) :
    dA.mul (signBool dA.mod b a) c = signBool dA.mod b (dA.mul a c) := by
  cases b with
  | false => rfl
  | true => exact dgalg_neg_mul dA a c

private theorem signBool_mul_right {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (b : Bool) (a c : A) :
    dA.mul a (signBool dA.mod b c) = signBool dA.mod b (dA.mul a c) := by
  cases b with
  | false => rfl
  | true => exact dgalg_mul_neg dA a c

private theorem signBool_d {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (b : Bool) (a : A) :
    dA.d (signBool dA.mod b a) = signBool dA.mod b (dA.d a) := by
  cases b with
  | false => rfl
  | true => exact dgalg_d_neg dA a

private theorem signBool_parity {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (b : Bool) (a : A) :
    dA.parity (signBool dA.mod b a) = signBool dA.mod b (dA.parity a) := by
  cases b with
  | false => rfl
  | true => exact dgalg_parity_neg dA a

private theorem finSum_zero {R M : Type} {rR : CRing R} (mM : RMod rR M) :
    ∀ {n : Nat}, finSum mM (fun _ : Fin n => mM.zero) = mM.zero
  | 0 => rfl
  | _ + 1 => by
    dsimp only [finSum]
    rw [finSum_zero mM, mM.zero_add]

private theorem finSum_congr {R M : Type} {rR : CRing R} (mM : RMod rR M) :
    ∀ {n : Nat} {f g : Fin n → M}, (∀ i, f i = g i) → finSum mM f = finSum mM g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    dsimp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, finSum_congr mM (fun i => h i.succ)]

private theorem finSum_add {R M : Type} {rR : CRing R} (mM : RMod rR M) :
    ∀ {n : Nat} (f g : Fin n → M),
      finSum mM (fun i => mM.add (f i) (g i)) = mM.add (finSum mM f) (finSum mM g)
  | 0, _, _ => (mM.zero_add mM.zero).symm
  | _ + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add mM (fun i => f i.succ) (fun i => g i.succ)]
    calc mM.add (mM.add (f ⟨0, Nat.zero_lt_succ _⟩) (g ⟨0, Nat.zero_lt_succ _⟩))
          (mM.add (finSum mM (fun i => f i.succ)) (finSum mM (fun i => g i.succ)))
        = mM.add (f ⟨0, Nat.zero_lt_succ _⟩)
            (mM.add (g ⟨0, Nat.zero_lt_succ _⟩)
              (mM.add (finSum mM (fun i => f i.succ)) (finSum mM (fun i => g i.succ)))) :=
              mM.add_assoc _ _ _
      _ = mM.add (f ⟨0, Nat.zero_lt_succ _⟩)
            (mM.add (finSum mM (fun i => f i.succ))
              (mM.add (g ⟨0, Nat.zero_lt_succ _⟩) (finSum mM (fun i => g i.succ)))) := by
              rw [← mM.add_assoc (g _), mM.add_comm (g _) (finSum mM _), mM.add_assoc]
      _ = mM.add (mM.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum mM (fun i => f i.succ)))
            (mM.add (g ⟨0, Nat.zero_lt_succ _⟩) (finSum mM (fun i => g i.succ))) :=
              (mM.add_assoc _ _ _).symm

private theorem finSum_neg {R M : Type} {rR : CRing R} (mM : RMod rR M) :
    ∀ {n : Nat} (f : Fin n → M),
      finSum mM (fun i => mM.neg (f i)) = mM.neg (finSum mM f)
  | 0, _ => (rmod_neg_zero mM).symm
  | _ + 1, f => by
    dsimp only [finSum]
    rw [finSum_neg mM (fun i => f i.succ), rmod_neg_add]

private theorem finSum_smul {R M : Type} {rR : CRing R} (mM : RMod rR M) (r : R) :
    ∀ {n : Nat} (f : Fin n → M),
      finSum mM (fun i => mM.smul r (f i)) = mM.smul r (finSum mM f)
  | 0, _ => (rmod_smul_zero mM r).symm
  | _ + 1, f => by
    dsimp only [finSum]
    rw [finSum_smul mM r (fun i => f i.succ), mM.smul_add]

private theorem finSum_mul_left {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    ∀ {n : Nat} (f : Fin n → A),
      finSum dA.mod (fun i => dA.mul a (f i)) = dA.mul a (finSum dA.mod f)
  | 0, _ => (dgalg_mul_zero dA a).symm
  | _ + 1, f => by
    dsimp only [finSum]
    rw [finSum_mul_left dA a (fun i => f i.succ), dA.left_distrib]

private theorem finSum_mul_right {R A : Type} {rR : CRing R} (dA : DGAlg rR A) (a : A) :
    ∀ {n : Nat} (f : Fin n → A),
      finSum dA.mod (fun i => dA.mul (f i) a) = dA.mul (finSum dA.mod f) a
  | 0, _ => (dgalg_zero_mul dA a).symm
  | _ + 1, f => by
    dsimp only [finSum]
    rw [finSum_mul_right dA a (fun i => f i.succ), dA.right_distrib]

private theorem finSum_d {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    ∀ {n : Nat} (f : Fin n → A),
      dA.d (finSum dA.mod f) = finSum dA.mod (fun i => dA.d (f i))
  | 0, _ => dgalg_d_zero dA
  | _ + 1, f => by
    dsimp only [finSum]
    rw [dA.d_add, finSum_d dA (fun i => f i.succ)]

private theorem finSum_parity {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    ∀ {n : Nat} (f : Fin n → A),
      dA.parity (finSum dA.mod f) = finSum dA.mod (fun i => dA.parity (f i))
  | 0, _ => dgalg_parity_zero dA
  | _ + 1, f => by
    dsimp only [finSum]
    rw [dA.parity_add, finSum_parity dA (fun i => f i.succ)]

private theorem finSum_signBool {R M : Type} {rR : CRing R} (mM : RMod rR M) (b : Bool)
    {n : Nat} (f : Fin n → M) :
    signBool mM b (finSum mM f) = finSum mM (fun i => signBool mM b (f i)) := by
  cases b with
  | false => rfl
  | true => exact (finSum_neg mM f).symm

private theorem finSum_comm {R M : Type} {rR : CRing R} (mM : RMod rR M) :
    ∀ {m n : Nat} (f : Fin m → Fin n → M),
      finSum mM (fun i => finSum mM (fun j => f i j)) =
        finSum mM (fun j => finSum mM (fun i => f i j))
  | 0, _, _ => (finSum_zero mM).symm
  | _ + 1, _, f => by
    dsimp only [finSum]
    rw [finSum_comm mM (fun i j => f i.succ j), ← finSum_add mM]

private theorem finSum_kronDelta_left {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    ∀ {n : Nat} (j : Fin n) (f : Fin n → A),
      finSum dA.mod (fun k => dA.mul (kronDelta dA j k) (f k)) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      dsimp only [finSum]
      have h0 : kronDelta dA ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = dA.one := rfl
      rw [h0, dA.one_mul]
      have hrest : finSum dA.mod (fun i : Fin n => dA.mul (kronDelta dA ⟨0, Nat.zero_lt_succ n⟩ i.succ) (f i.succ)) =
          dA.mod.zero := by
        rw [finSum_congr dA.mod (g := fun _ => dA.mod.zero)]
        · exact finSum_zero dA.mod
        · intro i
          have hne : ¬ (0 = i.succ.val) := Nat.zero_ne_add_one i.val
          unfold kronDelta
          simp only [hne, ite_false]
          exact dgalg_zero_mul dA _
      rw [hrest, dA.mod.add_zero]
    | succ r =>
      dsimp only [finSum]
      have hne0 : ¬ (r + 1 = 0) := Nat.succ_ne_zero r
      have h0 : kronDelta dA ⟨r + 1, hjv⟩ ⟨0, Nat.zero_lt_succ n⟩ = dA.mod.zero := by
        unfold kronDelta; simp only [hne0, ite_false]
      rw [h0, dgalg_zero_mul, dA.mod.zero_add]
      have hstep : finSum dA.mod (fun i : Fin n => dA.mul (kronDelta dA ⟨r + 1, hjv⟩ i.succ) (f i.succ)) =
          finSum dA.mod (fun i : Fin n => dA.mul (kronDelta dA ⟨r, Nat.lt_of_succ_lt_succ hjv⟩ i) (f i.succ)) := by
        apply finSum_congr dA.mod
        intro i
        unfold kronDelta
        dsimp only [Fin.succ]
        match Nat.decEq r i.val with
        | isTrue heq =>
          simp only [heq, ite_true]
        | isFalse hne =>
          have hne' : ¬ (r + 1 = i.val + 1) := fun h => hne (Nat.succ.inj h)
          simp only [hne, hne', ite_false]
      rw [hstep, finSum_kronDelta_left dA ⟨r, Nat.lt_of_succ_lt_succ hjv⟩ (fun i => f i.succ)]
      rfl

private theorem finSum_kronDelta_right {R A : Type} {rR : CRing R} (dA : DGAlg rR A) :
    ∀ {n : Nat} (i : Fin n) (f : Fin n → A),
      finSum dA.mod (fun j => dA.mul (f j) (kronDelta dA j i)) = f i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
      dsimp only [finSum]
      have h0 : kronDelta dA ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ = dA.one := rfl
      rw [h0, dA.mul_one]
      have hrest : finSum dA.mod (fun j : Fin n => dA.mul (f j.succ) (kronDelta dA j.succ ⟨0, Nat.zero_lt_succ n⟩)) =
          dA.mod.zero := by
        rw [finSum_congr dA.mod (g := fun _ => dA.mod.zero)]
        · exact finSum_zero dA.mod
        · intro j
          have hne : ¬ (j.succ.val = 0) := Nat.succ_ne_zero j.val
          unfold kronDelta
          simp only [hne, ite_false]
          exact dgalg_mul_zero dA _
      rw [hrest, dA.mod.add_zero]
    | succ r =>
      dsimp only [finSum]
      have hne0 : ¬ (0 = r + 1) := Nat.zero_ne_add_one r
      have h0 : kronDelta dA ⟨0, Nat.zero_lt_succ n⟩ ⟨r + 1, hiv⟩ = dA.mod.zero := by
        unfold kronDelta; simp only [hne0, ite_false]
      rw [h0, dgalg_mul_zero, dA.mod.zero_add]
      have hstep : finSum dA.mod (fun j : Fin n => dA.mul (f j.succ) (kronDelta dA j.succ ⟨r + 1, hiv⟩)) =
          finSum dA.mod (fun j : Fin n => dA.mul (f j.succ) (kronDelta dA j ⟨r, Nat.lt_of_succ_lt_succ hiv⟩)) := by
        apply finSum_congr dA.mod
        intro j
        unfold kronDelta
        dsimp only [Fin.succ]
        match Nat.decEq j.val r with
        | isTrue heq =>
          simp only [heq, ite_true]
        | isFalse hne =>
          have hne' : ¬ (j.val + 1 = r + 1) := fun h => hne (Nat.succ.inj h)
          simp only [hne, hne', ite_false]
      rw [hstep, finSum_kronDelta_right dA ⟨r, Nat.lt_of_succ_lt_succ hiv⟩ (fun j => f j.succ)]
      rfl

/-! ### 2. Pillar 1: Level-1 linear Grothendieck equivalence -/

private theorem pillar1_grothendieck1_equiv {R : Type} (rR : CRing R) (Γ : Grpd) :
    (∀ (F : LinLocalSys rR Γ) (x : Γ.Obj) (v : F.fiber x),
      ((localSysHomComp (unit1Inv F) (unit1 F)).comp x).toFun v = v) ∧
    (∀ (F : LinLocalSys rR Γ) (x : Γ.Obj) (u : (straighten1 (grothendieck1 F)).fiber x),
      ((localSysHomComp (unit1 F) (unit1Inv F)).comp x).toFun u = u) ∧
    (∀ (E : LinOpFib rR Γ) (e : E.Total),
      (opFibHomComp (counit1 E) (counit1Inv E)).toFun e = e) ∧
    (∀ (E : LinOpFib rR Γ) (u : (grothendieck1 (straighten1 E)).Total),
      (opFibHomComp (counit1Inv E) (counit1 E)).toFun u = u) ∧
    (∀ (F G : LinLocalSys rR Γ) (α : LocalSysHom F G) (x : Γ.Obj) (v : F.fiber x),
      ((localSysHomComp (straighten1Hom (grothendieck1Hom α)) (unit1 F)).comp x).toFun v =
        ((localSysHomComp (unit1 G) α).comp x).toFun v) ∧
    (∀ (E1 E2 : LinOpFib rR Γ) (φ : OpFibHom E1 E2) (u : (grothendieck1 (straighten1 E1)).Total),
      (opFibHomComp φ (counit1 E1)).toFun u =
        (opFibHomComp (counit1 E2) (grothendieck1Hom (straighten1Hom φ))).toFun u) ∧
    (∀ (F : LinLocalSys rR Γ) (e : (grothendieck1 F).Total),
      (grothendieck1Hom (localSysHomId F)).toFun e = (opFibHomId (grothendieck1 F)).toFun e) ∧
    (∀ (F G H : LinLocalSys rR Γ) (β : LocalSysHom G H) (α : LocalSysHom F G)
      (e : (grothendieck1 F).Total),
      (grothendieck1Hom (localSysHomComp β α)).toFun e =
        (opFibHomComp (grothendieck1Hom β) (grothendieck1Hom α)).toFun e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F x v; rfl
  · intro F x u
    rcases u with ⟨⟨x', v⟩, h⟩
    dsimp only [straighten1, grothendieck1] at h
    subst h
    rfl
  · intro E e; rfl
  · intro E u
    rcases u with ⟨x, ⟨e, he⟩⟩
    dsimp only [opFibHomComp, counit1Inv, counit1]
    cases he
    rfl
  · intro F G α x v; rfl
  · intro E1 E2 φ u; rfl
  · intro F e; rfl
  · intro F G H β α e; rfl

/-! ### 3. Pillar 2: Block–Smith superconnections, Maurer–Cartan flatness & higher Grothendieck DGMod -/

private theorem nabla_add {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (u v : Fin n → A) :
    nabla dA Ω ((freeVecMod dA n).add u v) =
      (freeVecMod dA n).add (nabla dA Ω u) (nabla dA Ω v) := by
  funext i
  dsimp only [nabla, freeVecMod]
  rw [dA.d_add]
  have hsum : finSum dA.mod (fun j => dA.mul (dA.parity (dA.mod.add (u j) (v j))) (Ω.entry i j)) =
      dA.mod.add
        (finSum dA.mod (fun j => dA.mul (dA.parity (u j)) (Ω.entry i j)))
        (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry i j))) := by
    rw [← finSum_add dA.mod]
    apply finSum_congr dA.mod
    intro j
    rw [dA.parity_add, dA.right_distrib]
  rw [hsum]
  calc dA.mod.add (dA.mod.add (dA.d (u i)) (dA.d (v i)))
        (dA.mod.add (finSum dA.mod (fun j => dA.mul (dA.parity (u j)) (Ω.entry i j)))
                    (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry i j))))
      = dA.mod.add (dA.d (u i))
          (dA.mod.add (dA.d (v i))
            (dA.mod.add (finSum dA.mod (fun j => dA.mul (dA.parity (u j)) (Ω.entry i j)))
                        (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry i j))))) :=
            dA.mod.add_assoc _ _ _
    _ = dA.mod.add (dA.d (u i))
          (dA.mod.add (finSum dA.mod (fun j => dA.mul (dA.parity (u j)) (Ω.entry i j)))
            (dA.mod.add (dA.d (v i))
                        (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry i j))))) := by
            rw [← dA.mod.add_assoc (dA.d (v i)), dA.mod.add_comm (dA.d (v i)), dA.mod.add_assoc]
    _ = dA.mod.add (dA.mod.add (dA.d (u i)) (finSum dA.mod (fun j => dA.mul (dA.parity (u j)) (Ω.entry i j))))
          (dA.mod.add (dA.d (v i)) (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry i j)))) :=
            (dA.mod.add_assoc _ _ _).symm

private theorem nabla_smul {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (r : R) (v : Fin n → A) :
    nabla dA Ω ((freeVecMod dA n).smul r v) = (freeVecMod dA n).smul r (nabla dA Ω v) := by
  funext i
  dsimp only [nabla, freeVecMod]
  rw [dA.d_smul, dA.mod.smul_add, ← finSum_smul dA.mod r]
  congr 1
  apply finSum_congr dA.mod
  intro j
  rw [dA.parity_smul, dA.smul_mul]

private theorem nabla_act {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (a : A) (v : Fin n → A) :
    nabla dA Ω (fun i => dA.mul a (v i)) =
      (freeVecMod dA n).add (fun i => dA.mul (dA.d a) (v i))
        (fun i => dA.mul (dA.parity a) (nabla dA Ω v i)) := by
  funext i
  dsimp only [nabla, freeVecMod]
  rw [dA.d_mul, dA.left_distrib, dA.mod.add_assoc]
  congr 1
  congr 1
  rw [← finSum_mul_left dA (dA.parity a)]
  apply finSum_congr dA.mod
  intro j
  rw [dA.parity_mul, dA.mul_assoc]

private theorem nabla_parity {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (v : Fin n → A) :
    freeParity dA σ (nabla dA Ω v) = (freeVecMod dA n).neg (nabla dA Ω (freeParity dA σ v)) := by
  funext i
  dsimp only [freeParity, nabla, freeVecMod]
  rw [dA.parity_add, signBool_add, rmod_neg_add]
  congr 1
  · rw [dA.d_parity, signBool_neg, signBool_d]
  · rw [finSum_parity, finSum_signBool, ← finSum_neg]
    apply finSum_congr dA.mod
    intro j
    rw [dA.parity_mul, dA.parity_invol, Ω.odd_entry, signBool_mul_right, signBool_compose,
        signBool_parity, dA.parity_invol, signBool_mul_left, ← signBool_neg]
    have hb : xor (σ i) (!(xor (σ i) (σ j))) = !(σ j) := by
      cases σ i <;> cases σ j <;> rfl
    rw [hb]
    cases σ j with
    | false => rfl
    | true => exact (rmod_neg_neg dA.mod _).symm

private theorem nabla_sq_formula {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat} {σ : Fin n → Bool}
    (Ω : SuperConn dA n σ) (v : Fin n → A) (i : Fin n) :
    nabla dA Ω (nabla dA Ω v) i = finSum dA.mod (fun j => dA.mul (v j) (mcCurv dA Ω i j)) := by
  dsimp only [nabla]
  rw [dA.d_add, dA.d_sq, dA.mod.zero_add, finSum_d]
  have h1 : finSum dA.mod (fun j => dA.d (dA.mul (dA.parity (v j)) (Ω.entry i j))) =
      dA.mod.add
        (finSum dA.mod (fun j => dA.mod.neg (dA.mul (dA.parity (dA.d (v j))) (Ω.entry i j))))
        (finSum dA.mod (fun j => dA.mul (v j) (dA.d (Ω.entry i j)))) := by
    rw [← finSum_add dA.mod]
    apply finSum_congr dA.mod
    intro j
    rw [dA.d_mul, dA.parity_invol, dgalg_d_parity_swap, dgalg_neg_mul]
  have h2 : finSum dA.mod (fun k => dA.mul (dA.parity (dA.mod.add (dA.d (v k))
      (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω.entry k j))))) (Ω.entry i k)) =
      dA.mod.add
        (finSum dA.mod (fun k => dA.mul (dA.parity (dA.d (v k))) (Ω.entry i k)))
        (finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (v j) (dA.parity (Ω.entry k j)))) (Ω.entry i k))) := by
    rw [← finSum_add dA.mod]
    apply finSum_congr dA.mod
    intro k
    rw [dA.parity_add, dA.right_distrib, finSum_parity]
    congr 1
    congr 1
    apply finSum_congr dA.mod
    intro j
    rw [dA.parity_mul, dA.parity_invol]
  rw [h1, h2]
  have hcancel : dA.mod.add
      (finSum dA.mod (fun j => dA.mod.neg (dA.mul (dA.parity (dA.d (v j))) (Ω.entry i j))))
      (finSum dA.mod (fun k => dA.mul (dA.parity (dA.d (v k))) (Ω.entry i k))) = dA.mod.zero := by
    rw [finSum_neg, dA.mod.add_left_neg]
  have hswap : finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (v j) (dA.parity (Ω.entry k j)))) (Ω.entry i k)) =
      finSum dA.mod (fun j => dA.mul (v j) (finSum dA.mod (fun k => dA.mul (dA.parity (Ω.entry k j)) (Ω.entry i k)))) := by
    calc finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (v j) (dA.parity (Ω.entry k j)))) (Ω.entry i k))
        = finSum dA.mod (fun k => finSum dA.mod (fun j => dA.mul (dA.mul (v j) (dA.parity (Ω.entry k j))) (Ω.entry i k))) := by
            apply finSum_congr dA.mod
            intro k
            exact (finSum_mul_right dA (Ω.entry i k) _).symm
      _ = finSum dA.mod (fun j => finSum dA.mod (fun k => dA.mul (v j) (dA.mul (dA.parity (Ω.entry k j)) (Ω.entry i k)))) := by
            rw [finSum_comm dA.mod]
            apply finSum_congr dA.mod
            intro j
            apply finSum_congr dA.mod
            intro k
            exact dA.mul_assoc _ _ _
      _ = finSum dA.mod (fun j => dA.mul (v j) (finSum dA.mod (fun k => dA.mul (dA.parity (Ω.entry k j)) (Ω.entry i k)))) := by
            apply finSum_congr dA.mod
            intro j
            exact finSum_mul_left dA (v j) _
  rw [hswap]
  set A1 := finSum dA.mod (fun j => dA.mod.neg (dA.mul (dA.parity (dA.d (v j))) (Ω.entry i j)))
  set B1 := finSum dA.mod (fun j => dA.mul (v j) (dA.d (Ω.entry i j)))
  set A2 := finSum dA.mod (fun k => dA.mul (dA.parity (dA.d (v k))) (Ω.entry i k))
  set B2 := finSum dA.mod (fun j => dA.mul (v j) (finSum dA.mod (fun k => dA.mul (dA.parity (Ω.entry k j)) (Ω.entry i k))))
  have hrearr : dA.mod.add (dA.mod.add A1 B1) (dA.mod.add A2 B2) = dA.mod.add B1 B2 := by
    calc dA.mod.add (dA.mod.add A1 B1) (dA.mod.add A2 B2)
        = dA.mod.add A1 (dA.mod.add B1 (dA.mod.add A2 B2)) := dA.mod.add_assoc _ _ _
      _ = dA.mod.add A1 (dA.mod.add A2 (dA.mod.add B1 B2)) := by
            rw [← dA.mod.add_assoc B1 A2 B2, dA.mod.add_comm B1 A2, dA.mod.add_assoc]
      _ = dA.mod.add (dA.mod.add A1 A2) (dA.mod.add B1 B2) := (dA.mod.add_assoc _ _ _).symm
      _ = dA.mod.add dA.mod.zero (dA.mod.add B1 B2) := by rw [hcancel]
      _ = dA.mod.add B1 B2 := dA.mod.zero_add _
  rw [hrearr]
  dsimp only [B1, B2, mcCurv]
  rw [← finSum_add dA.mod]
  apply finSum_congr dA.mod
  intro j
  exact (dA.left_distrib _ _ _).symm

private theorem pillar2_superconn {R A : Type} {rR : CRing R} (dA : DGAlg rR A)
    (n : Nat) (σ : Fin n → Bool) (Ω : SuperConn dA n σ) :
    (∀ a v, nabla dA Ω (fun i => dA.mul a (v i)) =
      (freeVecMod dA n).add (fun i => dA.mul (dA.d a) (v i))
        (fun i => dA.mul (dA.parity a) (nabla dA Ω v i))) ∧
    (∀ v, freeParity dA σ (nabla dA Ω v) = (freeVecMod dA n).neg (nabla dA Ω (freeParity dA σ v))) ∧
    ((∀ v, nabla dA Ω (nabla dA Ω v) = (freeVecMod dA n).zero) ↔ IsFlat dA Ω) ∧
    (IsFlat dA Ω →
      ∃ dM : DGMod dA (Fin n → A),
        dM.mod = freeVecMod dA n ∧
        (∀ a v i, dM.act a v i = dA.mul a (v i)) ∧
        dM.parity = freeParity dA σ ∧
        dM.diff = nabla dA Ω) := by
  refine ⟨nabla_act dA Ω, nabla_parity dA Ω, ?_, ?_⟩
  · constructor
    · intro hsq i j
      have hv := congrFun (hsq (fun k => kronDelta dA j k)) i
      rw [nabla_sq_formula dA Ω _ i, finSum_kronDelta_left dA j (fun k => mcCurv dA Ω i k)] at hv
      exact hv
    · intro hflat v
      funext i
      rw [nabla_sq_formula dA Ω v i]
      rw [finSum_congr dA.mod (g := fun _ => dA.mod.zero)]
      · exact finSum_zero dA.mod
      · intro j
        rw [hflat i j, dgalg_mul_zero]
  · intro hflat
    refine ⟨{
      mod := freeVecMod dA n
      act := fun a v i => dA.mul a (v i)
      act_one := fun v => funext fun i => dA.one_mul (v i)
      act_mul := fun a b v => funext fun i => dA.mul_assoc a b (v i)
      act_add_left := fun a b v => funext fun i => dA.right_distrib a b (v i)
      act_add_right := fun a u v => funext fun i => dA.left_distrib a (u i) (v i)
      act_smul_left := fun r a v => funext fun i => dA.smul_mul r a (v i)
      act_smul_right := fun r a v => funext fun i => dA.mul_smul r a (v i)
      parity := freeParity dA σ
      parity_add := fun u v => funext fun i => by
        dsimp only [freeParity, freeVecMod]
        rw [dA.parity_add, signBool_add]
      parity_smul := fun r v => funext fun i => by
        dsimp only [freeParity, freeVecMod]
        rw [dA.parity_smul, signBool_smul]
      parity_invol := fun v => funext fun i => by
        dsimp only [freeParity]
        rw [signBool_parity, dA.parity_invol, signBool_invol]
      parity_act := fun a v => funext fun i => by
        dsimp only [freeParity]
        rw [dA.parity_mul, signBool_mul_right]
      diff := nabla dA Ω
      diff_add := nabla_add dA Ω
      diff_smul := nabla_smul dA Ω
      diff_parity := nabla_parity dA Ω
      diff_act := nabla_act dA Ω
      diff_sq := fun v => by
        funext i
        rw [nabla_sq_formula dA Ω v i]
        rw [finSum_congr dA.mod (g := fun _ => dA.mod.zero)]
        · exact finSum_zero dA.mod
        · intro j
          rw [hflat i j, dgalg_mul_zero]
    }, rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-! ### 4. Pillar 3: Functorial descent along `DGAlgHom` & gauge equivalence -/

private theorem dgAlgHom_map_zero {R A B : Type} {rR : CRing R} {dA : DGAlg rR A} {dB : DGAlg rR B}
    (φ : DGAlgHom dA dB) : φ.toFun dA.mod.zero = dB.mod.zero := by
  apply rmod_cancel_left dB.mod (a := φ.toFun dA.mod.zero)
  rw [← φ.map_add, dA.mod.zero_add, dB.mod.add_zero]

private theorem finSum_dgAlgHom {R A B : Type} {rR : CRing R} {dA : DGAlg rR A} {dB : DGAlg rR B}
    (φ : DGAlgHom dA dB) :
    ∀ {n : Nat} (f : Fin n → A),
      φ.toFun (finSum dA.mod f) = finSum dB.mod (fun i => φ.toFun (f i))
  | 0, _ => dgAlgHom_map_zero φ
  | _ + 1, f => by
    dsimp only [finSum]
    rw [φ.map_add, finSum_dgAlgHom φ (fun i => f i.succ)]

private theorem pillar3_descent {R A B : Type} {rR : CRing R} {dA : DGAlg rR A} {dB : DGAlg rR B}
    (φ : DGAlgHom dA dB) (n : Nat) (σ : Fin n → Bool) (Ω : SuperConn dA n σ) :
    (∀ i j, mcCurv dB (pushConn φ Ω) i j = φ.toFun (mcCurv dA Ω i j)) ∧
    (IsFlat dA Ω → IsFlat dB (pushConn φ Ω)) ∧
    (∀ v i, nabla dB (pushConn φ Ω) (fun j => φ.toFun (v j)) i = φ.toFun (nabla dA Ω v i)) := by
  have hcurv : ∀ i j, mcCurv dB (pushConn φ Ω) i j = φ.toFun (mcCurv dA Ω i j) := by
    intro i j
    dsimp only [mcCurv, pushConn]
    rw [φ.map_add, φ.map_d, finSum_dgAlgHom φ]
    congr 1
    apply finSum_congr dB.mod
    intro k
    rw [φ.map_mul, φ.map_parity]
  refine ⟨hcurv, ?_, ?_⟩
  · intro hflat i j
    rw [hcurv i j, hflat i j, dgAlgHom_map_zero φ]
  · intro v i
    dsimp only [nabla, pushConn]
    rw [φ.map_add, φ.map_d, finSum_dgAlgHom φ]
    congr 1
    apply finSum_congr dB.mod
    intro j
    rw [φ.map_mul, φ.map_parity]

private theorem vecMatMul_assoc {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (v : Fin n → A) (M1 M2 : Fin n → Fin n → A) :
    vecMatMul dA (vecMatMul dA v M1) M2 =
      vecMatMul dA v (fun j i => finSum dA.mod (fun k => dA.mul (M1 j k) (M2 k i))) := by
  funext i
  dsimp only [vecMatMul]
  calc finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (v j) (M1 j k))) (M2 k i))
      = finSum dA.mod (fun k => finSum dA.mod (fun j => dA.mul (dA.mul (v j) (M1 j k)) (M2 k i))) := by
          apply finSum_congr dA.mod
          intro k
          exact (finSum_mul_right dA (M2 k i) _).symm
    _ = finSum dA.mod (fun j => finSum dA.mod (fun k => dA.mul (v j) (dA.mul (M1 j k) (M2 k i)))) := by
          rw [finSum_comm dA.mod]
          apply finSum_congr dA.mod
          intro j
          apply finSum_congr dA.mod
          intro k
          exact dA.mul_assoc _ _ _
    _ = finSum dA.mod (fun j => dA.mul (v j) (finSum dA.mod (fun k => dA.mul (M1 j k) (M2 k i)))) := by
          apply finSum_congr dA.mod
          intro j
          exact finSum_mul_left dA (v j) _

private theorem vecMatMul_kronDelta {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (v : Fin n → A) :
    vecMatMul dA v (kronDelta dA) = v := by
  funext i
  exact finSum_kronDelta_right dA i v

private theorem vecMatMul_add {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (M : Fin n → Fin n → A) (u v : Fin n → A) :
    vecMatMul dA ((freeVecMod dA n).add u v) M =
      (freeVecMod dA n).add (vecMatMul dA u M) (vecMatMul dA v M) := by
  funext i
  dsimp only [vecMatMul, freeVecMod]
  rw [← finSum_add dA.mod]
  apply finSum_congr dA.mod
  intro j
  exact dA.right_distrib _ _ _

private theorem vecMatMul_smul {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (M : Fin n → Fin n → A) (r : R) (v : Fin n → A) :
    vecMatMul dA ((freeVecMod dA n).smul r v) M = (freeVecMod dA n).smul r (vecMatMul dA v M) := by
  funext i
  dsimp only [vecMatMul, freeVecMod]
  rw [← finSum_smul dA.mod r]
  apply finSum_congr dA.mod
  intro j
  exact dA.smul_mul r (v j) (M j i)

private theorem vecMatMul_act {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    (M : Fin n → Fin n → A) (a : A) (v : Fin n → A) :
    vecMatMul dA (fun j => dA.mul a (v j)) M = fun i => dA.mul a (vecMatMul dA v M i) := by
  funext i
  dsimp only [vecMatMul]
  rw [← finSum_mul_left dA a]
  apply finSum_congr dA.mod
  intro j
  exact dA.mul_assoc a (v j) (M j i)

private theorem vecMatMul_parity {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    {σ : Fin n → Bool} (M : Fin n → Fin n → A)
    (heven : ∀ j i, dA.parity (M j i) = signBool dA.mod (xor (σ j) (σ i)) (M j i))
    (v : Fin n → A) :
    vecMatMul dA (freeParity dA σ v) M = freeParity dA σ (vecMatMul dA v M) := by
  funext i
  dsimp only [vecMatMul, freeParity]
  rw [finSum_parity, finSum_signBool]
  apply finSum_congr dA.mod
  intro j
  rw [dA.parity_mul, heven j i, signBool_mul_right, signBool_compose, signBool_mul_left]
  have hb : xor (σ i) (xor (σ j) (σ i)) = σ j := by
    cases σ i <;> cases σ j <;> rfl
  rw [hb]

private theorem vecMatMul_diff {R A : Type} {rR : CRing R} (dA : DGAlg rR A) {n : Nat}
    {σ : Fin n → Bool} (g : GaugeMat dA n σ) (Ω1 Ω2 : SuperConn dA n σ)
    (hg : IsGaugeEquiv dA g Ω1 Ω2) (v : Fin n → A) :
    vecMatMul dA (nabla dA Ω1 v) g.mat = nabla dA Ω2 (vecMatMul dA v g.mat) := by
  funext i
  dsimp only [vecMatMul, nabla]
  rw [finSum_d]
  have hL : finSum dA.mod (fun k => dA.mul (dA.mod.add (dA.d (v k))
      (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω1.entry k j)))) (g.mat k i)) =
      dA.mod.add
        (finSum dA.mod (fun j => dA.mul (dA.d (v j)) (g.mat j i)))
        (finSum dA.mod (fun j => dA.mul (dA.parity (v j))
          (finSum dA.mod (fun k => dA.mul (Ω1.entry k j) (g.mat k i))))) := by
    have hsplit : finSum dA.mod (fun k => dA.mul (dA.mod.add (dA.d (v k))
        (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω1.entry k j)))) (g.mat k i)) =
        dA.mod.add
          (finSum dA.mod (fun k => dA.mul (dA.d (v k)) (g.mat k i)))
          (finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω1.entry k j))) (g.mat k i))) := by
      rw [← finSum_add dA.mod]
      apply finSum_congr dA.mod
      intro k
      exact dA.right_distrib _ _ _
    have hswap : finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω1.entry k j))) (g.mat k i)) =
        finSum dA.mod (fun j => dA.mul (dA.parity (v j))
          (finSum dA.mod (fun k => dA.mul (Ω1.entry k j) (g.mat k i)))) := by
      calc finSum dA.mod (fun k => dA.mul (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (Ω1.entry k j))) (g.mat k i))
          = finSum dA.mod (fun k => finSum dA.mod (fun j => dA.mul (dA.mul (dA.parity (v j)) (Ω1.entry k j)) (g.mat k i))) := by
              apply finSum_congr dA.mod; intro k; exact (finSum_mul_right dA (g.mat k i) _).symm
        _ = finSum dA.mod (fun j => finSum dA.mod (fun k => dA.mul (dA.parity (v j)) (dA.mul (Ω1.entry k j) (g.mat k i)))) := by
              rw [finSum_comm dA.mod]
              apply finSum_congr dA.mod; intro j; apply finSum_congr dA.mod; intro k
              exact dA.mul_assoc _ _ _
        _ = finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (finSum dA.mod (fun k => dA.mul (Ω1.entry k j) (g.mat k i)))) := by
              apply finSum_congr dA.mod; intro j; exact finSum_mul_left dA (dA.parity (v j)) _
    rw [hsplit, hswap]
  have hR : dA.mod.add (finSum dA.mod (fun j => dA.d (dA.mul (v j) (g.mat j i))))
      (finSum dA.mod (fun k => dA.mul (dA.parity (finSum dA.mod (fun j => dA.mul (v j) (g.mat j k)))) (Ω2.entry i k))) =
      dA.mod.add
        (finSum dA.mod (fun j => dA.mul (dA.d (v j)) (g.mat j i)))
        (finSum dA.mod (fun j => dA.mul (dA.parity (v j))
          (dA.mod.add (dA.d (g.mat j i))
            (finSum dA.mod (fun k => dA.mul (dA.parity (g.mat j k)) (Ω2.entry i k)))))) := by
    have hR1 : finSum dA.mod (fun j => dA.d (dA.mul (v j) (g.mat j i))) =
        dA.mod.add
          (finSum dA.mod (fun j => dA.mul (dA.d (v j)) (g.mat j i)))
          (finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (dA.d (g.mat j i)))) := by
      rw [← finSum_add dA.mod]
      apply finSum_congr dA.mod; intro j; exact dA.d_mul _ _
    have hR2 : finSum dA.mod (fun k => dA.mul (dA.parity (finSum dA.mod (fun j => dA.mul (v j) (g.mat j k)))) (Ω2.entry i k)) =
        finSum dA.mod (fun j => dA.mul (dA.parity (v j))
          (finSum dA.mod (fun k => dA.mul (dA.parity (g.mat j k)) (Ω2.entry i k)))) := by
      calc finSum dA.mod (fun k => dA.mul (dA.parity (finSum dA.mod (fun j => dA.mul (v j) (g.mat j k)))) (Ω2.entry i k))
          = finSum dA.mod (fun k => finSum dA.mod (fun j => dA.mul (dA.mul (dA.parity (v j)) (dA.parity (g.mat j k))) (Ω2.entry i k))) := by
              apply finSum_congr dA.mod; intro k
              rw [finSum_parity, ← finSum_mul_right dA (Ω2.entry i k)]
              apply finSum_congr dA.mod; intro j; rw [dA.parity_mul]
        _ = finSum dA.mod (fun j => finSum dA.mod (fun k => dA.mul (dA.parity (v j)) (dA.mul (dA.parity (g.mat j k)) (Ω2.entry i k)))) := by
              rw [finSum_comm dA.mod]
              apply finSum_congr dA.mod; intro j; apply finSum_congr dA.mod; intro k
              exact dA.mul_assoc _ _ _
        _ = finSum dA.mod (fun j => dA.mul (dA.parity (v j)) (finSum dA.mod (fun k => dA.mul (dA.parity (g.mat j k)) (Ω2.entry i k)))) := by
              apply finSum_congr dA.mod; intro j; exact finSum_mul_left dA (dA.parity (v j)) _
    rw [hR1, hR2, dA.mod.add_assoc]
    congr 1
    rw [← finSum_add dA.mod]
    apply finSum_congr dA.mod
    intro j
    exact (dA.left_distrib _ _ _).symm
  rw [hL, hR]
  congr 1
  apply finSum_congr dA.mod
  intro j
  rw [hg j i]

private theorem pillar3_gauge {R A : Type} {rR : CRing R} (dA : DGAlg rR A)
    (n : Nat) (σ : Fin n → Bool) (g : GaugeMat dA n σ) (Ω1 Ω2 : SuperConn dA n σ)
    (dM1 dM2 : DGMod dA (Fin n → A))
    (hm1 : dM1.mod = freeVecMod dA n) (ha1 : ∀ a v i, dM1.act a v i = dA.mul a (v i))
    (hp1 : dM1.parity = freeParity dA σ) (hd1 : dM1.diff = nabla dA Ω1)
    (hm2 : dM2.mod = freeVecMod dA n) (ha2 : ∀ a v i, dM2.act a v i = dA.mul a (v i))
    (hp2 : dM2.parity = freeParity dA σ) (hd2 : dM2.diff = nabla dA Ω2)
    (hg : IsGaugeEquiv dA g Ω1 Ω2) :
    ∃ (Φ : DGModHom dM1 dM2) (Ψ : DGModHom dM2 dM1),
      (∀ v, Φ.toFun v = vecMatMul dA v g.mat) ∧
      (∀ v, Ψ.toFun (Φ.toFun v) = v) ∧
      (∀ w, Φ.toFun (Ψ.toFun w) = w) := by
  have hinv_left : ∀ v, vecMatMul dA (vecMatMul dA v g.mat) g.invMat = v := by
    intro v
    rw [vecMatMul_assoc]
    have hmat : (fun j i => finSum dA.mod (fun k => dA.mul (g.mat j k) (g.invMat k i))) = kronDelta dA :=
      funext fun j => funext fun i => g.mul_inv j i
    rw [hmat, vecMatMul_kronDelta]
  have hinv_right : ∀ w, vecMatMul dA (vecMatMul dA w g.invMat) g.mat = w := by
    intro w
    rw [vecMatMul_assoc]
    have hmat : (fun j i => finSum dA.mod (fun k => dA.mul (g.invMat j k) (g.mat k i))) = kronDelta dA :=
      funext fun j => funext fun i => g.inv_mul j i
    rw [hmat, vecMatMul_kronDelta]
  let Φ : DGModHom dM1 dM2 := {
    toFun := fun v => vecMatMul dA v g.mat
    map_add := fun u v => by rw [hm1, hm2]; exact vecMatMul_add dA g.mat u v
    map_smul := fun r v => by rw [hm1, hm2]; exact vecMatMul_smul dA g.mat r v
    map_act := fun a v => by
      have ha1' : dM1.act a v = fun i => dA.mul a (v i) := funext (ha1 a v)
      have ha2' : dM2.act a (vecMatMul dA v g.mat) = fun i => dA.mul a (vecMatMul dA v g.mat i) :=
        funext (ha2 a (vecMatMul dA v g.mat))
      rw [ha1', ha2']
      exact vecMatMul_act dA g.mat a v
    map_parity := fun v => by rw [hp1, hp2]; exact vecMatMul_parity dA g.mat g.even_mat v
    map_diff := fun v => by rw [hd1, hd2]; exact vecMatMul_diff dA g Ω1 Ω2 hg v
  }
  let Ψ : DGModHom dM2 dM1 := {
    toFun := fun w => vecMatMul dA w g.invMat
    map_add := fun u v => by rw [hm1, hm2]; exact vecMatMul_add dA g.invMat u v
    map_smul := fun r w => by rw [hm1, hm2]; exact vecMatMul_smul dA g.invMat r w
    map_act := fun a w => by
      have ha2' : dM2.act a w = fun i => dA.mul a (w i) := funext (ha2 a w)
      have ha1' : dM1.act a (vecMatMul dA w g.invMat) = fun i => dA.mul a (vecMatMul dA w g.invMat i) :=
        funext (ha1 a (vecMatMul dA w g.invMat))
      rw [ha2', ha1']
      exact vecMatMul_act dA g.invMat a w
    map_parity := fun w => by rw [hp1, hp2]; exact vecMatMul_parity dA g.invMat g.even_inv w
    map_diff := fun w => by
      rw [hd1, hd2]
      have hΦ := vecMatMul_diff dA g Ω1 Ω2 hg (vecMatMul dA w g.invMat)
      rw [hinv_right w] at hΦ
      have happly := congrArg (fun u => vecMatMul dA u g.invMat) hΦ.symm
      rw [hinv_left] at happly
      exact happly
  }
  exact ⟨Φ, Ψ, fun _ => rfl, hinv_left, hinv_right⟩

/-! ### 5. Pillar 4: Concrete witnesses & strict separation ($\Pi_{\le \infty}$ vs. $\Pi_{\le 1}$) -/

private theorem pillar4_witnesses :
    (grothendieck1 unipotentLocalSys).lift (y := ()) ((1 : Int) : bzGrpd.Hom () ()) ⟨(), (0, 1)⟩ rfl = ⟨(), (1, 1)⟩ ∧
    (⟨(), (1, 1)⟩ : (grothendieck1 unipotentLocalSys).Total) ≠ ⟨(), (0, 1)⟩ ∧
    (∀ (n : Nat) (Ω : SuperConn s2DGAlg n (fun _ => false)) (i j : Fin n),
      Ω.entry i j = (0, 0)) ∧
    IsFlat s2DGAlg s2ZeroConn ∧
    IsFlat s2DGAlg s2HigherConn ∧
    (∀ (dM0 dM1 : DGMod s2DGAlg (Fin 2 → Int × Int)),
      dM0.mod = freeVecMod s2DGAlg 2 → dM0.diff = nabla s2DGAlg s2ZeroConn →
      dM1.mod = freeVecMod s2DGAlg 2 → dM1.diff = nabla s2DGAlg s2HigherConn →
      ∀ (f : DGModHom dM0 dM1),
        ¬ ∃ v : Fin 2 → Int × Int, f.toFun v = (fun i => if i.val = 1 then (1, 0) else (0, 0))) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : ((1 : Int), (1 : Int)) = (0, 1) := by
      injection h
    have h1 : (1 : Int) = 0 := congrArg Prod.fst h2
    exact absurd h1 (by decide)
  · intro n Ω i j
    have hodd := Ω.odd_entry i j
    dsimp only [s2DGAlg, signBool, int2Mod, xor] at hodd
    rcases heq : Ω.entry i j with ⟨a, b⟩
    rw [heq] at hodd
    have ha : a = -a := congrArg Prod.fst hodd
    have hb : b = -b := congrArg Prod.snd hodd
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    exact Prod.ext ha0 hb0
  · intro i j
    rfl
  · intro i j
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    cases iv with
    | zero =>
      cases jv with
      | zero => rfl
      | succ jv' =>
        cases jv' with
        | zero => rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
    | succ iv' =>
      cases iv' with
      | zero =>
        cases jv with
        | zero => rfl
        | succ jv' =>
          cases jv' with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hjv)))
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))
  · intro dM0 dM1 hm0 hd0 hm1 hd1 f ⟨v, hv⟩
    have hf0 : f.toFun dM0.mod.zero = dM1.mod.zero := by
      apply rmod_cancel_left dM1.mod (a := f.toFun dM0.mod.zero)
      rw [← f.map_add, dM0.mod.zero_add, dM1.mod.add_zero]
    have hdiff0 : dM0.diff v = dM0.mod.zero := by
      rw [hd0, hm0]
      funext i
      dsimp only [nabla, s2ZeroConn, s2DGAlg, freeVecMod, finSum, int2Mod]
      exact Prod.ext (by simp) (by simp)
    have hcom := f.map_diff v
    rw [hdiff0, hf0, hv, hd1, hm1] at hcom
    have h0 := congrFun hcom ⟨0, by decide⟩
    dsimp only [nabla, s2HigherConn, s2DGAlg, freeVecMod, finSum, int2Mod] at h0
    have hbad : (0 : Int) = 1 := congrArg Prod.snd h0
    exact absurd hbad (by decide)

/-- Complete constructive proof of `OMA.S_mo_387233.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_387233.main :=
  ⟨fun rR Γ => pillar1_grothendieck1_equiv rR Γ,
   fun dA n σ Ω => pillar2_superconn dA n σ Ω,
   fun φ n σ Ω => pillar3_descent φ n σ Ω,
   fun dA n σ g Ω1 Ω2 dM1 dM2 hm1 ha1 hp1 hd1 hm2 ha2 hp2 hd2 hg =>
     pillar3_gauge dA n σ g Ω1 Ω2 dM1 dM2 hm1 ha1 hp1 hd1 hm2 ha2 hp2 hd2 hg,
   pillar4_witnesses⟩
