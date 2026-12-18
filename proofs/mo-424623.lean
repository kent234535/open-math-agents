import OMAStatements.S_mo_424623

namespace OMA.P_mo_424623

open OMA.S_mo_424623

/-! ### Section 1: Automatic Faithfulness (Deligne-Milne Prop. 1.19) & `f2LineCat` -/

private theorem ev_zero_implies_id_zero (C : PreTannakianCat) (X : C.Obj)
    (hev : C.ev X = C.zeroHom) : C.id X = C.zeroHom := by
  have hz := C.zigzag X
  rw [hev, C.tensorHom_zero_right, C.zero_comp, C.comp_zero] at hz
  exact hz.symm

private theorem iso_zero_left (D : PreTannakianCat) {X Y : D.Obj}
    (e : CatIso D X Y) (hY : D.id Y = D.zeroHom) : D.id X = D.zeroHom := by
  have h1 : D.id X = D.comp e.inv e.hom := e.inv_hom.symm
  have h2 : D.comp e.inv e.hom = D.comp e.inv (D.comp (D.id Y) e.hom) := by
    rw [D.id_comp]
  rw [h1, h2, hY, D.zero_comp, D.comp_zero]

private theorem iso_zero_right (D : PreTannakianCat) {X Y : D.Obj}
    (e : CatIso D X Y) (hX : D.id X = D.zeroHom) : D.id Y = D.zeroHom := by
  have h1 : D.id Y = D.comp e.hom e.inv := e.hom_inv.symm
  have h2 : D.comp e.hom e.inv = D.comp e.hom (D.comp (D.id X) e.inv) := by
    rw [D.id_comp]
  rw [h1, h2, hX, D.zero_comp, D.comp_zero]

private theorem functor_conservative_zero (C D : PreTannakianCat)
    (F : TensorExactFunctor C D) (X : C.Obj)
    (hFX : D.id (F.obj X) = D.zeroHom) : C.id X = C.zeroHom := by
  have hTenId : D.id (D.tensor (F.obj (C.dual X)) (F.obj X)) = D.zeroHom := by
    rw [← D.tensorHom_id, hFX, D.tensorHom_zero_right]
  have hObjTen : D.id (F.obj (C.tensor (C.dual X) X)) = D.zeroHom :=
    iso_zero_left D (F.mapTensorIso (C.dual X) X) hTenId
  have hFev : F.map (C.ev X) = D.zeroHom := by
    have h1 : F.map (C.ev X) = D.comp (F.map (C.ev X)) (D.id (F.obj (C.tensor (C.dual X) X))) :=
      (D.comp_id _).symm
    rw [h1, hObjTen, D.comp_zero]
  rcases C.unit_simple (C.ev X) with hev | hepi
  · exact ev_zero_implies_id_zero C X hev
  · have hFEpi : IsEpi D (F.map (C.ev X)) := F.map_epi hepi
    have hEq : D.comp (D.id (F.obj C.unit)) (F.map (C.ev X)) =
        D.comp (D.zeroHom (X := F.obj C.unit) (Y := F.obj C.unit)) (F.map (C.ev X)) := by
      rw [hFev, D.comp_zero, D.comp_zero]
    have hFUnit : D.id (F.obj C.unit) = D.zeroHom := hFEpi _ _ hEq
    have hDUnit : D.id D.unit = D.zeroHom := iso_zero_right D F.mapUnitIso hFUnit
    exact False.elim (D.unit_nonzero hDUnit)

private theorem functor_faithful (C D : PreTannakianCat)
    (F : TensorExactFunctor C D) (X Y : C.Obj) (u v : C.Hom X Y)
    (hEq : F.map u = F.map v) : u = v := by
  let w : C.Hom X Y := C.sub u v
  have hFw : F.map w = D.zeroHom := by
    change F.map (C.sub u v) = D.zeroHom
    rw [F.map_sub, hEq, D.sub_self]
  obtain ⟨I, e, m, hme, heEpi, hmMono⟩ := C.image_factor w
  have hComp : D.comp (F.map m) (F.map e) =
      D.comp (F.map m) (D.zeroHom (X := F.obj X) (Y := F.obj I)) := by
    rw [← F.map_comp, hme, hFw, D.comp_zero]
  have hFe : F.map e = D.zeroHom := F.map_mono hmMono _ _ hComp
  have hEpiEq : D.comp (D.id (F.obj I)) (F.map e) =
      D.comp (D.zeroHom (X := F.obj I) (Y := F.obj I)) (F.map e) := by
    rw [hFe, D.comp_zero, D.comp_zero]
  have hFI : D.id (F.obj I) = D.zeroHom := F.map_epi heEpi _ _ hEpiEq
  have hCI : C.id I = C.zeroHom := functor_conservative_zero C D F I hFI
  have hw0 : w = C.zeroHom := by
    rw [← hme, ← C.id_comp e, hCI, C.zero_comp, C.comp_zero]
  exact C.eq_of_sub_eq_zero hw0

private def f2LineHom (a b : Bool) : Type :=
  if a && b then Bool else PUnit

private def f2LineZero (a b : Bool) : f2LineHom a b :=
  match a, b with
  | true, true => false
  | false, _ => PUnit.unit
  | true, false => PUnit.unit

private def f2LineId (a : Bool) : f2LineHom a a :=
  match a with
  | true => true
  | false => PUnit.unit

private def f2LineComp {a b c : Bool} (g : f2LineHom b c) (f : f2LineHom a b) : f2LineHom a c :=
  match a, b, c, g, f with
  | true, true, true, g, f => and g f
  | true, false, true, _, _ => false
  | false, _, _, _, _ => PUnit.unit
  | true, _, false, _, _ => PUnit.unit

private def f2LineSub {a b : Bool} (f g : f2LineHom a b) : f2LineHom a b :=
  match a, b, f, g with
  | true, true, f, g => xor f g
  | false, _, _, _ => PUnit.unit
  | true, false, _, _ => PUnit.unit

private def f2LineTensorHom {a₁ b₁ a₂ b₂ : Bool}
    (f : f2LineHom a₁ b₁) (g : f2LineHom a₂ b₂) : f2LineHom (a₁ && a₂) (b₁ && b₂) :=
  match a₁, b₁, a₂, b₂, f, g with
  | true, true, true, true, f, g => and f g
  | false, _, _, _, _, _ => PUnit.unit
  | true, false, false, _, _, _ => PUnit.unit
  | true, false, true, false, _, _ => PUnit.unit
  | true, false, true, true, _, _ => PUnit.unit
  | true, true, false, _, _, _ => PUnit.unit
  | true, true, true, false, _, _ => PUnit.unit

private def f2LineCat : PreTannakianCat where
  Obj := Bool
  Hom := f2LineHom
  id := f2LineId
  comp := f2LineComp
  id_comp := by
    intro X Y f
    cases X <;> cases Y <;> cases f <;> rfl
  comp_id := by
    intro X Y f
    cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc := by
    intro W X Y Z h g f
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases h <;> cases g <;> cases f <;> rfl
  zeroHom := fun {X Y} => f2LineZero X Y
  comp_zero := by
    intro X Y Z f
    cases X <;> cases Y <;> cases Z <;> cases f <;> rfl
  zero_comp := by
    intro X Y Z f
    cases X <;> cases Y <;> cases Z <;> cases f <;> rfl
  sub := f2LineSub
  sub_self := by
    intro X Y f
    cases X <;> cases Y <;> cases f <;> rfl
  eq_of_sub_eq_zero := by
    intro X Y f g h
    cases X <;> cases Y <;> cases f <;> cases g <;> first | rfl | cases h
  image_factor := by
    intro X Y f
    cases X with
    | false =>
      refine ⟨false, PUnit.unit, f2LineZero false Y, ?_, ?_, ?_⟩
      · cases Y <;> cases f <;> rfl
      · intro Z u v _; cases Z <;> cases u <;> cases v <;> rfl
      · intro W u v _; cases W <;> cases u <;> cases v <;> rfl
    | true =>
      cases Y with
      | false =>
        refine ⟨false, PUnit.unit, PUnit.unit, ?_, ?_, ?_⟩
        · cases f; rfl
        · intro Z u v _; cases Z <;> cases u <;> cases v <;> rfl
        · intro W u v _; cases W <;> cases u <;> cases v <;> rfl
      | true =>
        cases f with
        | false =>
          refine ⟨false, PUnit.unit, PUnit.unit, rfl, ?_, ?_⟩
          · intro Z u v _; cases Z <;> cases u <;> cases v <;> rfl
          · intro W u v _; cases W <;> cases u <;> cases v <;> rfl
        | true =>
          refine ⟨true, true, true, rfl, ?_, ?_⟩
          · intro Z u v h; cases Z <;> cases u <;> cases v <;> first | rfl | cases h
          · intro W u v h; cases W <;> cases u <;> cases v <;> first | rfl | cases h
  unit := true
  tensor := and
  tensorHom := f2LineTensorHom
  tensorHom_id := by
    intro X Y
    cases X <;> cases Y <;> rfl
  tensorHom_zero_right := by
    intro X₁ Y₁ X₂ Y₂ f
    cases X₁ <;> cases Y₁ <;> cases X₂ <;> cases Y₂ <;> cases f <;> rfl
  dual := fun X => X
  ev := fun X =>
    match X with
    | true => true
    | false => PUnit.unit
  coev := fun X =>
    match X with
    | true => true
    | false => PUnit.unit
  lUnitorInv := fun X =>
    match X with
    | true => true
    | false => PUnit.unit
  rUnitor := fun X =>
    match X with
    | true => true
    | false => PUnit.unit
  assoc := fun X Y Z =>
    match X, Y, Z with
    | true, true, true => true
    | false, _, _ => PUnit.unit
    | true, false, _ => PUnit.unit
    | true, true, false => PUnit.unit
  zigzag := by
    intro X
    cases X <;> rfl
  unit_nonzero := by
    intro h
    cases h
  unit_simple := by
    intro X f
    cases X with
    | false =>
      left; cases f; rfl
    | true =>
      cases f with
      | false => left; rfl
      | true =>
        right
        intro Z u v h
        cases Z <;> cases u <;> cases v <;> first | rfl | cases h

private theorem f2LineCat_nondegenerate :
    ∃ (C : PreTannakianCat), ∃ (f g : C.Hom C.unit C.unit), f ≠ g :=
  ⟨f2LineCat, true, false, fun h => Bool.noConfusion h⟩

/-! ### Section 2: Basic Field, Group, and Finite Search Helpers -/

private theorem field_mul_zero (K : FieldData) (c : K.K) : K.mul c K.zero = K.zero := by
  have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

private theorem field_zero_mul (K : FieldData) (c : K.K) : K.mul K.zero c = K.zero := by
  rw [K.mul_comm]
  exact field_mul_zero K c

private theorem group_mul_inv_cancel {n : Nat} (G : FinGroup n) (a : Fin n) :
    G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.inv (G.inv a) := by
    rw [G.inv_mul_cancel, G.mul_one]
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h1
  have h2 := G.inv_mul_cancel (G.inv a)
  rw [← h1] at h2
  exact h2

private theorem group_inv_one {n : Nat} (G : FinGroup n) : G.inv G.one = G.one := by
  have h := G.inv_mul_cancel G.one
  rw [G.mul_one] at h
  exact h

private theorem group_inv_mul {n : Nat} (G : FinGroup n) (a b : Fin n) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul_cancel, G.one_mul, G.inv_mul_cancel]
  have h2 : G.mul (G.inv (G.mul a b)) (G.mul a b) = G.one := G.inv_mul_cancel (G.mul a b)
  have h3 := congrArg (fun x => G.mul x (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, group_mul_inv_cancel G (G.mul a b), G.mul_one, G.one_mul] at h3
  exact h3.symm

private theorem group_inv_inv {n : Nat} (G : FinGroup n) (a : Fin n) :
    G.inv (G.inv a) = a := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.inv (G.inv a) := by
    rw [G.inv_mul_cancel, G.mul_one]
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] at h1
  exact h1.symm

private theorem group_hom_inv {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (a : Fin m) :
    φ.toFun (H.inv a) = G.inv (φ.toFun a) := by
  have h1 : G.mul (φ.toFun (H.inv a)) (φ.toFun a) = G.one := by
    rw [← φ.map_mul, H.inv_mul_cancel, φ.map_one]
  have h2 := congrArg (fun x => G.mul x (G.inv (φ.toFun a))) h1
  rw [G.mul_assoc, group_mul_inv_cancel G (φ.toFun a), G.mul_one, G.one_mul] at h2
  exact h2

private def finFind : ∀ {m : Nat}, (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | m + 1, p =>
    match finFind (fun i : Fin m => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | some x => some ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
    | none => if p ⟨m, Nat.lt_succ_self m⟩ then some ⟨m, Nat.lt_succ_self m⟩ else none

private theorem finFind_some {m : Nat} (p : Fin m → Bool) (x : Fin m)
    (h : finFind p = some x) : p x = true := by
  induction m with
  | zero => exact Fin.elim0 x
  | succ m ih =>
    unfold finFind at h
    cases hRec : finFind (fun i : Fin m => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | some y =>
      rw [hRec] at h
      cases h
      exact ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) y hRec
    | none =>
      rw [hRec] at h
      cases hLast : p ⟨m, Nat.lt_succ_self m⟩ with
      | false =>
        rw [hLast] at h
        cases h
      | true =>
        rw [hLast] at h
        cases h
        exact hLast

private theorem finFind_none {m : Nat} (p : Fin m → Bool)
    (h : finFind p = none) (x : Fin m) : p x = false := by
  induction m with
  | zero => exact Fin.elim0 x
  | succ m ih =>
    unfold finFind at h
    cases hRec : finFind (fun i : Fin m => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
    | some y =>
      rw [hRec] at h
      cases h
    | none =>
      rw [hRec] at h
      cases hLast : p ⟨m, Nat.lt_succ_self m⟩ with
      | true =>
        rw [hLast] at h
        cases h
      | false =>
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ x.isLt) with
        | inl heq =>
          have hx : x = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
          rw [hx]
          exact hLast
        | inr hlt =>
          have hSub := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) hRec ⟨x.val, hlt⟩
          exact hSub

private def inImg {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (x : Fin n) : Bool :=
  (finFind (fun h : Fin m => decide (φ.toFun h = x))).isSome

private theorem inImg_true_iff {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (x : Fin n) :
    inImg φ x = true ↔ ∃ h : Fin m, φ.toFun h = x := by
  unfold inImg
  cases hF : finFind (fun h : Fin m => decide (φ.toFun h = x)) with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨h, hh⟩
      have hFalse := finFind_none _ hF h
      have hTrue : decide (φ.toFun h = x) = true := decide_eq_true hh
      rw [hTrue] at hFalse
      cases hFalse
  | some h =>
    constructor
    · intro _
      have hTrue := finFind_some _ h hF
      exact ⟨h, of_decide_eq_true hTrue⟩
    · intro _; rfl

private theorem inImg_one {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) : inImg φ G.one = true :=
  (inImg_true_iff φ G.one).2 ⟨H.one, φ.map_one⟩

private theorem inImg_mul_left {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (h : Fin m) (x : Fin n) :
    inImg φ (G.mul (G.inv (φ.toFun h)) x) = inImg φ x := by
  cases hL : inImg φ (G.mul (G.inv (φ.toFun h)) x) with
  | true =>
    obtain ⟨k, hk⟩ := (inImg_true_iff φ _).1 hL
    have hx : φ.toFun (H.mul h k) = x := by
      rw [φ.map_mul, hk, ← G.mul_assoc, group_mul_inv_cancel G (φ.toFun h), G.one_mul]
    exact ((inImg_true_iff φ x).2 ⟨H.mul h k, hx⟩).symm
  | false =>
    cases hR : inImg φ x with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := (inImg_true_iff φ x).1 hR
      have hkx : φ.toFun (H.mul (H.inv h) k) = G.mul (G.inv (φ.toFun h)) x := by
        rw [φ.map_mul, group_hom_inv φ h, hk]
      have hTrue := (inImg_true_iff φ _).2 ⟨H.mul (H.inv h) k, hkx⟩
      rw [hTrue] at hL
      cases hL

private def regRep (K : FieldData) {n : Nat} (G : FinGroup n) : FinRep K G where
  dim := n
  act := fun g f x => f (G.mul (G.inv g) x)
  act_add := fun _ _ _ _ => rfl
  act_smul := fun _ _ _ _ => rfl
  act_one := fun f x => by rw [group_inv_one G, G.one_mul]
  act_mul := fun g h f x => by rw [group_inv_mul G g h, G.mul_assoc]

private def deltaOne (K : FieldData) {n : Nat} (G : FinGroup n) : Fin n → K.K :=
  fun x => if x = G.one then K.one else K.zero

/-! ### Section 3: Part 2 (Definition 1 for `resRep φ`) -/

private theorem part2_def1 (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G) :
    (∀ (V W : FinRep K G) (f₁ f₂ : RepHom K V W),
      (resHom φ f₁).toFun = (resHom φ f₂).toFun → f₁.toFun = f₂.toFun) ∧
    (∀ (U V W : FinRep K G) (f : RepHom K U V) (g : RepHom K V W),
      IsExactPair f g ↔ IsExactPair (resHom φ f) (resHom φ g)) ∧
    (resRep φ (repOne K G) = repOne K H) ∧
    (∀ (V W : FinRep K G), resRep φ (repTensor V W) = repTensor (resRep φ V) (resRep φ W)) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ _ => Iff.rfl, rfl, fun _ _ => rfl⟩

/-! ### Section 4: Part 3 (Deligne-Milne Prop. 2.21(b) — Surjectivity & Def. 2) -/

private theorem surj_iff_full (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G) :
    (∀ g : Fin n, ∃ h : Fin m, φ.toFun h = g) ↔
    (∀ (V W : FinRep K G) (f : RepHom K (resRep φ V) (resRep φ W)),
      ∃ f' : RepHom K V W, (resHom φ f').toFun = f.toFun) := by
  constructor
  · intro hSurj V W f
    refine ⟨{
      toFun := f.toFun
      map_add := f.map_add
      map_smul := f.map_smul
      map_act := fun g v i => by
        obtain ⟨h, hh⟩ := hSurj g
        rw [← hh]
        exact f.map_act h v i
    }, rfl⟩
  · intro hFull g
    let T : RepHom K (resRep φ (regRep K G)) (resRep φ (regRep K G)) := {
      toFun := fun f x => if inImg φ x then f x else K.zero
      map_add := fun f₁ f₂ x => by
        cases inImg φ x
        · exact (K.zero_add K.zero).symm
        · rfl
      map_smul := fun c f x => by
        cases inImg φ x
        · exact (field_mul_zero K c).symm
        · rfl
      map_act := fun h f x => by
        dsimp only [resRep, regRep]
        rw [inImg_mul_left φ h x]
    }
    obtain ⟨T', hT'⟩ := hFull (regRep K G) (regRep K G) T
    have hAct := T'.map_act g (deltaOne K G) g
    change T'.toFun ((regRep K G).act g (deltaOne K G)) g =
      T'.toFun (deltaOne K G) (G.mul (G.inv g) g) at hAct
    have hEq1 : T'.toFun = T.toFun := hT'
    rw [hEq1] at hAct
    dsimp only [T, regRep, deltaOne] at hAct
    rw [G.inv_mul_cancel, if_pos rfl, inImg_one φ] at hAct
    cases hImg : inImg φ g with
    | true => exact (inImg_true_iff φ g).1 hImg
    | false =>
      rw [hImg] at hAct
      exact False.elim (K.zero_ne_one hAct)

private theorem surj_iff_subrep_inv (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G) :
    (∀ g : Fin n, ∃ h : Fin m, φ.toFun h = g) ↔
    (∀ (V : FinRep K G) (S : SubRep K (resRep φ V)),
      ∃ S' : SubRep K V, S'.carrier = S.carrier) := by
  constructor
  · intro hSurj V S
    refine ⟨{
      carrier := S.carrier
      zero_mem := S.zero_mem
      add_mem := S.add_mem
      smul_mem := S.smul_mem
      act_mem := fun g _ hv => by
        obtain ⟨h, hh⟩ := hSurj g
        rw [← hh]
        exact S.act_mem h hv
    }, rfl⟩
  · intro hSub g
    let S : SubRep K (resRep φ (regRep K G)) := {
      carrier := fun f => ∀ x, inImg φ x = false → f x = K.zero
      zero_mem := fun _ _ => rfl
      add_mem := fun {_ _} hv hw x hx => by dsimp only; rw [hv x hx, hw x hx, K.zero_add]
      smul_mem := fun c {_} hv x hx => by dsimp only; rw [hv x hx, field_mul_zero K c]
      act_mem := fun h {_} hv x hx => by
        dsimp only [resRep, regRep]
        apply hv
        rw [inImg_mul_left φ h x]
        exact hx
    }
    obtain ⟨S', hS'⟩ := hSub (regRep K G) S
    have hDeltaMem : S'.carrier (deltaOne K G) := by
      rw [hS']
      intro x hx
      dsimp only [deltaOne]
      cases hEq : decide (x = G.one) with
      | true =>
        have h1 : x = G.one := of_decide_eq_true hEq
        rw [h1, inImg_one φ] at hx
        cases hx
      | false =>
        have hne : x ≠ G.one := of_decide_eq_false hEq
        exact if_neg hne
    have hActMem : S.carrier ((regRep K G).act g (deltaOne K G)) := by
      rw [← hS']
      exact S'.act_mem g hDeltaMem
    cases hImg : inImg φ g with
    | true => exact (inImg_true_iff φ g).1 hImg
    | false =>
      have h0 := hActMem g hImg
      dsimp only [regRep, deltaOne] at h0
      rw [G.inv_mul_cancel, if_pos rfl] at h0
      exact False.elim (K.zero_ne_one h0.symm)

private theorem surj_implies_def2 (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G)
    (hSurj : ∀ g : Fin n, ∃ h : Fin m, φ.toFun h = g)
    (V : FinRep K G) (Y : SubRep K (resRep φ V)) :
    ∃ Y' : SubRep K V, Nonempty (SubRepIso K (resSubRep φ Y') Y) := by
  let Y' : SubRep K V := {
    carrier := Y.carrier
    zero_mem := Y.zero_mem
    add_mem := Y.add_mem
    smul_mem := Y.smul_mem
    act_mem := fun g _ hv => by
      obtain ⟨h, hh⟩ := hSurj g
      rw [← hh]
      exact Y.act_mem h hv
  }
  exact ⟨Y', ⟨{
    toFun := fun x => x
    invFun := fun y => y
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add := fun _ _ _ => rfl
    map_smul := fun _ _ _ => rfl
    map_act := fun _ _ _ => rfl
  }⟩⟩

/-! ### Section 5: Part 4 (Deligne-Milne Prop. 2.21(a) — Injectivity & Subquotients) -/

private def coindRep (K : FieldData) {n : Nat} (G : FinGroup n) (d : Nat) : FinRep K G where
  dim := n * d
  act := fun g F idx =>
    if hd : 0 < d then
      let x : Fin n := ⟨idx.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n d))⟩
      let j : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val hd⟩
      F (finProdIdx (G.mul (G.inv g) x) j)
    else K.zero
  act_add := fun _ _ _ _ => by
    cases (Nat.decLt 0 d) with
    | isTrue hd => simp only [dif_pos hd]
    | isFalse hd => simp only [dif_neg hd]; exact (K.zero_add K.zero).symm
  act_smul := fun _ c _ _ => by
    cases (Nat.decLt 0 d) with
    | isTrue hd => simp only [dif_pos hd]
    | isFalse hd => simp only [dif_neg hd]; exact (field_mul_zero K c).symm
  act_one := fun F idx => by
    cases (Nat.decLt 0 d) with
    | isTrue hd =>
      simp only [dif_pos hd, group_inv_one G, G.one_mul]
      have hEq : (idx.val / d) * d + idx.val % d = idx.val := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx.val d
      exact congrArg F (Fin.ext hEq)
    | isFalse hd =>
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
      have hlt : idx.val < 0 := by
        have h0 : n * d = 0 := by rw [hd0, Nat.mul_zero]
        have h1 := idx.isLt
        omega
      exact False.elim (Nat.not_lt_zero _ hlt)
  act_mul := fun g h F idx => by
    cases (Nat.decLt 0 d) with
    | isTrue hd =>
      simp only [dif_pos hd, group_inv_mul G g h, G.mul_assoc]
      let x : Fin n := ⟨idx.val / d, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n d))⟩
      let j : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val hd⟩
      have hDiv : (finProdIdx (G.mul (G.inv g) x) j).val / d = (G.mul (G.inv g) x).val := by
        dsimp only [finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hMod : (finProdIdx (G.mul (G.inv g) x) j).val % d = j.val := by
        dsimp only [finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hF1 : (⟨(finProdIdx (G.mul (G.inv g) x) j).val / d,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (finProdIdx (G.mul (G.inv g) x) j).isLt (Nat.mul_comm n d))⟩ : Fin n) =
          G.mul (G.inv g) x := Fin.ext hDiv
      have hF2 : (⟨(finProdIdx (G.mul (G.inv g) x) j).val % d, Nat.mod_lt _ hd⟩ : Fin d) = j :=
        Fin.ext hMod
      change F (finProdIdx (G.mul (G.inv h) (G.mul (G.inv g) x)) j) =
        F (finProdIdx (G.mul (G.inv h) ⟨(finProdIdx (G.mul (G.inv g) x) j).val / d, _⟩)
          ⟨(finProdIdx (G.mul (G.inv g) x) j).val % d, _⟩)
      rw [hF1, hF2]
    | isFalse hd =>
      simp only [dif_neg hd]

private def coindEmbed {K : FieldData} {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (φ : FinGroupHom H G) (hInj : ∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂)
    (W : FinRep K H) : RepHom K W (resRep φ (coindRep K G W.dim)) where
  toFun := fun w idx =>
    if hd : 0 < W.dim then
      let x : Fin n := ⟨idx.val / W.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n W.dim))⟩
      let j : Fin W.dim := ⟨idx.val % W.dim, Nat.mod_lt idx.val hd⟩
      match finFind (fun h : Fin m => decide (φ.toFun h = x)) with
      | some h => W.act (H.inv h) w j
      | none => K.zero
    else K.zero
  map_add := fun v w idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hd =>
      simp only [dif_pos hd]
      cases finFind (fun h : Fin m => decide (φ.toFun h = ⟨idx.val / W.dim, _⟩)) with
      | none => exact (K.zero_add K.zero).symm
      | some h => exact W.act_add (H.inv h) v w _
    | isFalse hd =>
      simp only [dif_neg hd]
      exact (K.zero_add K.zero).symm
  map_smul := fun c v idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hd =>
      simp only [dif_pos hd]
      cases finFind (fun h : Fin m => decide (φ.toFun h = ⟨idx.val / W.dim, _⟩)) with
      | none => exact (field_mul_zero K c).symm
      | some h => exact W.act_smul (H.inv h) c v _
    | isFalse hd =>
      simp only [dif_neg hd]
      exact (field_mul_zero K c).symm
  map_act := fun h₀ w idx => by
    cases (Nat.decLt 0 W.dim) with
    | isTrue hd =>
      simp only [dif_pos hd, resRep, coindRep]
      let x : Fin n := ⟨idx.val / W.dim, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n W.dim))⟩
      let j : Fin W.dim := ⟨idx.val % W.dim, Nat.mod_lt idx.val hd⟩
      have hDiv : (finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).val / W.dim = (G.mul (G.inv (φ.toFun h₀)) x).val := by
        dsimp only [finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hMod : (finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).val % W.dim = j.val := by
        dsimp only [finProdIdx]
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hF1 : (⟨(finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).val / W.dim,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).isLt (Nat.mul_comm n W.dim))⟩ : Fin n) =
          G.mul (G.inv (φ.toFun h₀)) x := Fin.ext hDiv
      have hF2 : (⟨(finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).val % W.dim, Nat.mod_lt _ hd⟩ : Fin W.dim) = j :=
        Fin.ext hMod
      change (match finFind (fun h : Fin m => decide (φ.toFun h = x)) with
        | some h => W.act (H.inv h) (W.act h₀ w) j
        | none => K.zero) =
        (match finFind (fun h : Fin m => decide (φ.toFun h =
            ⟨(finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).val / W.dim, _⟩)) with
        | some h => W.act (H.inv h) w ⟨(finProdIdx (G.mul (G.inv (φ.toFun h₀)) x) j).val % W.dim, _⟩
        | none => K.zero)
      rw [hF1, hF2]
      cases hFind1 : finFind (fun h : Fin m => decide (φ.toFun h = x)) with
      | some h₁ =>
        have hh1 : φ.toFun h₁ = x := of_decide_eq_true (finFind_some _ h₁ hFind1)
        cases hFind2 : finFind (fun h : Fin m => decide (φ.toFun h = G.mul (G.inv (φ.toFun h₀)) x)) with
        | some h₂ =>
          have hh2 : φ.toFun h₂ = G.mul (G.inv (φ.toFun h₀)) x := of_decide_eq_true (finFind_some _ h₂ hFind2)
          have hPre : φ.toFun (H.mul (H.inv h₀) h₁) = G.mul (G.inv (φ.toFun h₀)) x := by
            rw [φ.map_mul, group_hom_inv φ h₀, hh1]
          have hEqH : h₂ = H.mul (H.inv h₀) h₁ := hInj _ _ (hh2.trans hPre.symm)
          dsimp only; rw [hEqH, group_inv_mul H (H.inv h₀) h₁, group_inv_inv H h₀, W.act_mul]
        | none =>
          have hFalse := finFind_none _ hFind2 (H.mul (H.inv h₀) h₁)
          have hPre : φ.toFun (H.mul (H.inv h₀) h₁) = G.mul (G.inv (φ.toFun h₀)) x := by
            rw [φ.map_mul, group_hom_inv φ h₀, hh1]
          rw [decide_eq_true hPre] at hFalse
          cases hFalse
      | none =>
        cases hFind2 : finFind (fun h : Fin m => decide (φ.toFun h = G.mul (G.inv (φ.toFun h₀)) x)) with
        | none => rfl
        | some h₂ =>
          have hh2 : φ.toFun h₂ = G.mul (G.inv (φ.toFun h₀)) x := of_decide_eq_true (finFind_some _ h₂ hFind2)
          have hPre : φ.toFun (H.mul h₀ h₂) = x := by
            rw [φ.map_mul, hh2, ← G.mul_assoc, group_mul_inv_cancel G (φ.toFun h₀), G.one_mul]
          have hFalse := finFind_none _ hFind1 (H.mul h₀ h₂)
          rw [decide_eq_true hPre] at hFalse
          cases hFalse
    | isFalse hd =>
      simp only [dif_neg hd, resRep, coindRep]

private theorem coindEmbed_eval_one {K : FieldData} {m n : Nat}
    {H : FinGroup m} {G : FinGroup n} (φ : FinGroupHom H G)
    (hInj : ∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂)
    (W : FinRep K H) (w : Fin W.dim → K.K) (j : Fin W.dim) :
    (coindEmbed φ hInj W).toFun w (finProdIdx G.one j) = w j := by
  have hd : 0 < W.dim := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  dsimp only [coindEmbed]
  rw [dif_pos hd]
  have hDiv : (finProdIdx G.one j).val / W.dim = G.one.val := by
    dsimp only [finProdIdx]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hMod : (finProdIdx G.one j).val % W.dim = j.val := by
    dsimp only [finProdIdx]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hF1 : (⟨(finProdIdx G.one j).val / W.dim,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (finProdIdx G.one j).isLt (Nat.mul_comm n W.dim))⟩ : Fin n) =
      G.one := Fin.ext hDiv
  have hF2 : (⟨(finProdIdx G.one j).val % W.dim, Nat.mod_lt _ hd⟩ : Fin W.dim) = j :=
    Fin.ext hMod
  change (match finFind (fun h : Fin m => decide (φ.toFun h =
      ⟨(finProdIdx G.one j).val / W.dim, _⟩)) with
    | some h => W.act (H.inv h) w ⟨(finProdIdx G.one j).val % W.dim, _⟩
    | none => K.zero) = w j
  rw [hF1, hF2]
  cases hFind : finFind (fun h : Fin m => decide (φ.toFun h = G.one)) with
  | some h =>
    have hh : φ.toFun h = G.one := of_decide_eq_true (finFind_some _ h hFind)
    have h1 : h = H.one := hInj h H.one (hh.trans φ.map_one.symm)
    dsimp only; rw [h1, group_inv_one H, W.act_one]
  | none =>
    have hFalse := finFind_none _ hFind H.one
    rw [decide_eq_true φ.map_one] at hFalse
    cases hFalse

private theorem inj_implies_subquotient (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G)
    (hInj : ∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂)
    (W : FinRep K H) :
    ∃ (X : FinRep K G), IsSubquotient W (resRep φ X) := by
  let X := coindRep K G W.dim
  let ι := coindEmbed φ hInj W
  let U : SubRep K (resRep φ X) := {
    carrier := fun u => ∃ w, ι.toFun w = u
    zero_mem := ⟨fun _ => K.zero, by
      funext idx
      have h0 := ι.map_smul K.zero (fun _ => K.zero) idx
      have hEq : (fun _ : Fin W.dim => K.mul K.zero K.zero) = (fun _ => K.zero) := by
        funext _; exact field_mul_zero K K.zero
      exact (congrArg (fun v => ι.toFun v idx) hEq.symm).trans (h0.trans (field_zero_mul K _))⟩
    add_mem := by
      rintro u₁ u₂ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      refine ⟨fun j => K.add (w₁ j) (w₂ j), ?_⟩
      funext idx
      rw [ι.map_add, hw₁, hw₂]
    smul_mem := by
      rintro c u ⟨w, hw⟩
      refine ⟨fun j => K.mul c (w j), ?_⟩
      funext idx
      rw [ι.map_smul, hw]
    act_mem := by
      rintro h u ⟨w, hw⟩
      refine ⟨W.act h w, ?_⟩
      funext idx
      rw [ι.map_act, hw]
  }
  refine ⟨X, U, fun x j => x.1 (finProdIdx G.one j), ?_, ?_, ?_, ?_⟩
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · intro h x j
    obtain ⟨w, hw⟩ := x.2
    have hL : (resRep φ X).act h x.1 (finProdIdx G.one j) = W.act h w j := by
      rw [← hw]
      exact (ι.map_act h w (finProdIdx G.one j)).symm.trans (coindEmbed_eval_one φ hInj W (W.act h w) j)
    have hR : (fun k => x.1 (finProdIdx G.one k)) = w := by
      funext k
      rw [← hw, coindEmbed_eval_one φ hInj W w k]
    exact hL.trans (congrArg (fun u => W.act h u j) hR.symm)
  · intro w
    refine ⟨⟨ι.toFun w, ⟨w, rfl⟩⟩, ?_⟩
    funext j
    exact coindEmbed_eval_one φ hInj W w j

private theorem subquotient_implies_inj (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G)
    (hSubq : ∀ (W : FinRep K H), ∃ (X : FinRep K G), IsSubquotient W (resRep φ X)) :
    ∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂ := by
  obtain ⟨X, U, π, _, _, hAct, hSurj⟩ := hSubq (regRep K H)
  intro h₁ h₂ hEq
  let h : Fin m := H.mul (H.inv h₁) h₂
  have hPhiOne : φ.toFun h = G.one := by
    dsimp only [h]
    rw [φ.map_mul, group_hom_inv φ h₁, hEq, G.inv_mul_cancel]
  obtain ⟨x, hx⟩ := hSurj (deltaOne K H)
  have hActX : (resRep φ X).act h x.1 = x.1 := by
    funext i
    change X.act (φ.toFun h) x.1 i = x.1 i
    rw [hPhiOne]
    exact X.act_one x.1 i
  have hSubEq : (⟨(resRep φ X).act h x.1, U.act_mem h x.2⟩ : {u // U.carrier u}) = x :=
    Subtype.ext hActX
  have hPiEq : (regRep K H).act h (deltaOne K H) h = deltaOne K H h := by
    have h1 := hAct h x h
    rw [hSubEq, hx] at h1
    exact h1.symm
  dsimp only [regRep, deltaOne] at hPiEq
  rw [H.inv_mul_cancel, if_pos rfl] at hPiEq
  cases hDec : decide (h = H.one) with
  | true =>
    have hOne : H.mul (H.inv h₁) h₂ = H.one := of_decide_eq_true hDec
    have hStep := congrArg (H.mul h₁) hOne
    rw [← H.mul_assoc, group_mul_inv_cancel H h₁, H.one_mul, H.mul_one] at hStep
    exact hStep.symm
  | false =>
    have hne : h ≠ H.one := of_decide_eq_false hDec
    rw [if_neg hne] at hPiEq
    exact False.elim (K.zero_ne_one hPiEq.symm)

private theorem part4_injectivity (K : FieldData) {m n : Nat}
    (H : FinGroup m) (G : FinGroup n) (φ : FinGroupHom H G) :
    ((∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂) ↔
      (∀ (W : FinRep K H), ∃ (X : FinRep K G) (ι : RepHom K W (resRep φ X)),
        ∀ w₁ w₂, ι.toFun w₁ = ι.toFun w₂ → w₁ = w₂)) ∧
    ((∀ h₁ h₂ : Fin m, φ.toFun h₁ = φ.toFun h₂ → h₁ = h₂) ↔
      (∀ (W : FinRep K H), ∃ (X : FinRep K G), IsSubquotient W (resRep φ X))) := by
  constructor
  · constructor
    · intro hInj W
      refine ⟨coindRep K G W.dim, coindEmbed φ hInj W, ?_⟩
      intro w₁ w₂ hEq
      funext j
      have h1 := coindEmbed_eval_one φ hInj W w₁ j
      have h2 := coindEmbed_eval_one φ hInj W w₂ j
      rw [← h1, ← h2, hEq]
    · intro hEmb h₁ h₂ hEq
      obtain ⟨X, ι, hιInj⟩ := hEmb (regRep K H)
      let h : Fin m := H.mul (H.inv h₁) h₂
      have hPhiOne : φ.toFun h = G.one := by
        dsimp only [h]
        rw [φ.map_mul, group_hom_inv φ h₁, hEq, G.inv_mul_cancel]
      have hImgEq : ι.toFun ((regRep K H).act h (deltaOne K H)) = ι.toFun (deltaOne K H) := by
        funext i
        rw [ι.map_act]
        change X.act (φ.toFun h) (ι.toFun (deltaOne K H)) i = ι.toFun (deltaOne K H) i
        rw [hPhiOne]
        exact X.act_one (ι.toFun (deltaOne K H)) i
      have hActEq : (regRep K H).act h (deltaOne K H) = deltaOne K H := hιInj _ _ hImgEq
      have hEval := congrArg (fun f => f h) hActEq
      dsimp only [regRep, deltaOne] at hEval
      rw [H.inv_mul_cancel, if_pos rfl] at hEval
      cases hDec : decide (h = H.one) with
      | true =>
        have hOne : H.mul (H.inv h₁) h₂ = H.one := of_decide_eq_true hDec
        have hStep := congrArg (H.mul h₁) hOne
        rw [← H.mul_assoc, group_mul_inv_cancel H h₁, H.one_mul, H.mul_one] at hStep
        exact hStep.symm
      | false =>
        have hne : h ≠ H.one := of_decide_eq_false hDec
        rw [if_neg hne] at hEval
        exact False.elim (K.zero_ne_one hEval.symm)
  · exact ⟨inj_implies_subquotient K H G φ, subquotient_implies_inj K H G φ⟩

/-! ### Section 6: Part 5 (Strict Separation of Def. 1 vs Def. 2 on `c1ToC3` & `c3Irred2`) -/

private def idx0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
private def idx1 : Fin 2 := ⟨1, Nat.one_lt_two⟩

private def c1SubY : SubRep f2Field (resRep c1ToC3 c3Irred2) where
  carrier := fun v => v idx1 = false
  zero_mem := rfl
  add_mem := fun {_ _} hv hw => by dsimp only [f2Field]; rw [hv, hw]; rfl
  smul_mem := fun c {_} hv => by dsimp only [f2Field]; rw [hv]; cases c <;> rfl
  act_mem := fun _ {_} hv => hv

private def vec2 (a b : Bool) : Fin 2 → Bool :=
  fun i => match i.val with
    | 0 => a
    | _ => b

private theorem vec2_ext (v : Fin 2 → Bool) :
    v = vec2 (v idx0) (v idx1) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem c3Irred2_dichotomy (Y' : SubRep f2Field c3Irred2) :
    (∀ v, Y'.carrier v → v = vec2 false false) ∨
    (∀ v, Y'.carrier v) := by
  have hAct1 : ∀ a b : Bool, c3Irred2.act ⟨1, by omega⟩ (vec2 a b) = vec2 b (xor a b) := by
    intro a b
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  have hAllFrom10 : Y'.carrier (vec2 true false) → ∀ v, Y'.carrier v := by
    intro h10 v
    have h01 : Y'.carrier (vec2 false true) := by
      have h := Y'.act_mem ⟨1, by omega⟩ h10
      rw [hAct1] at h
      exact h
    have h11 : Y'.carrier (vec2 true true) := by
      have h := Y'.act_mem ⟨1, by omega⟩ h01
      rw [hAct1] at h
      exact h
    have h00 : Y'.carrier (vec2 false false) := by
      have h := Y'.zero_mem
      have hEq : (fun _ : Fin c3Irred2.dim => f2Field.zero) = vec2 false false := by
        funext ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => rfl
      rw [hEq] at h
      exact h
    rw [vec2_ext v]
    cases v idx0 <;> cases v idx1
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hAllFrom01 : Y'.carrier (vec2 false true) → ∀ v, Y'.carrier v := by
    intro h01
    have h11 : Y'.carrier (vec2 true true) := by
      have h := Y'.act_mem ⟨1, by omega⟩ h01
      rw [hAct1] at h
      exact h
    have h10 : Y'.carrier (vec2 true false) := by
      have h := Y'.act_mem ⟨1, by omega⟩ h11
      rw [hAct1] at h
      exact h
    exact hAllFrom10 h10
  have hAllFrom11 : Y'.carrier (vec2 true true) → ∀ v, Y'.carrier v := by
    intro h11
    have h10 : Y'.carrier (vec2 true false) := by
      have h := Y'.act_mem ⟨1, by omega⟩ h11
      rw [hAct1] at h
      exact h
    exact hAllFrom10 h10
  by_cases h10 : Y'.carrier (vec2 true false)
  · exact Or.inr (hAllFrom10 h10)
  · by_cases h01 : Y'.carrier (vec2 false true)
    · exact Or.inr (hAllFrom01 h01)
    · by_cases h11 : Y'.carrier (vec2 true true)
      · exact Or.inr (hAllFrom11 h11)
      · left
        intro v hv
        rw [vec2_ext v] at hv ⊢
        cases h0 : v idx0 <;> cases h1 : v idx1
        · rfl
        · rw [h0, h1] at hv; exact False.elim (h01 hv)
        · rw [h0, h1] at hv; exact False.elim (h10 hv)
        · rw [h0, h1] at hv; exact False.elim (h11 hv)

private theorem part5_strict_separation :
    ∃ (Y : SubRep f2Field (resRep c1ToC3 c3Irred2)),
      ∀ (Y' : SubRep f2Field c3Irred2),
        ¬ Nonempty (SubRepIso f2Field (resSubRep c1ToC3 Y') Y) := by
  refine ⟨c1SubY, fun Y' ⟨iso⟩ => ?_⟩
  rcases c3Irred2_dichotomy Y' with hTriv | hAll
  · have hy0 : c1SubY.carrier (vec2 false false) := rfl
    have hy1 : c1SubY.carrier (vec2 true false) := rfl
    let a : {v // c1SubY.carrier v} := ⟨vec2 false false, hy0⟩
    let b : {v // c1SubY.carrier v} := ⟨vec2 true false, hy1⟩
    have hEqInv : iso.invFun a = iso.invFun b := by
      apply Subtype.ext
      rw [hTriv _ (iso.invFun a).2, hTriv _ (iso.invFun b).2]
    have hEqAB : a = b := by
      rw [← iso.right_inv a, ← iso.right_inv b, hEqInv]
    have h0 := congrArg (fun x : {v // c1SubY.carrier v} => x.1 idx0) hEqAB
    cases h0
  · let x0 : {v // (resSubRep c1ToC3 Y').carrier v} := ⟨vec2 false false, hAll _⟩
    let x1 : {v // (resSubRep c1ToC3 Y').carrier v} := ⟨vec2 true false, hAll _⟩
    let x2 : {v // (resSubRep c1ToC3 Y').carrier v} := ⟨vec2 false true, hAll _⟩
    have hInj : ∀ p q : {v // (resSubRep c1ToC3 Y').carrier v},
        (iso.toFun p).1 idx0 = (iso.toFun q).1 idx0 → p = q := by
      intro p q h0
      have hVal : (iso.toFun p).1 = (iso.toFun q).1 := by
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => exact h0
        | 1, _ => exact (iso.toFun p).2.trans (iso.toFun q).2.symm
      have hTo : iso.toFun p = iso.toFun q := Subtype.ext hVal
      rw [← iso.left_inv p, ← iso.left_inv q, hTo]
    cases hb0 : (iso.toFun x0).1 idx0 <;>
      cases hb1 : (iso.toFun x1).1 idx0 <;>
      cases hb2 : (iso.toFun x2).1 idx0
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx0) (hInj x0 x1 (hb0.trans hb1.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx0) (hInj x0 x1 (hb0.trans hb1.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx1) (hInj x0 x2 (hb0.trans hb2.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx0) (hInj x1 x2 (hb1.trans hb2.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx0) (hInj x1 x2 (hb1.trans hb2.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx1) (hInj x0 x2 (hb0.trans hb2.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx0) (hInj x0 x1 (hb0.trans hb1.symm)); cases h
    · have h := congrArg (fun x : {v // (resSubRep c1ToC3 Y').carrier v} => x.1 idx0) (hInj x0 x1 (hb0.trans hb1.symm)); cases h

end OMA.P_mo_424623

theorem OMA.solution : type_of% @OMA.S_mo_424623.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun C D F => ⟨OMA.P_mo_424623.functor_conservative_zero C D F,
      OMA.P_mo_424623.functor_faithful C D F⟩,
      OMA.P_mo_424623.f2LineCat_nondegenerate⟩
  · intro K _ _ H G φ
    exact OMA.P_mo_424623.part2_def1 K H G φ
  · intro K _ _ H G φ
    exact ⟨OMA.P_mo_424623.surj_iff_full K H G φ,
      OMA.P_mo_424623.surj_iff_subrep_inv K H G φ,
      OMA.P_mo_424623.surj_implies_def2 K H G φ⟩
  · intro K _ _ H G φ
    exact OMA.P_mo_424623.part4_injectivity K H G φ
  · exact OMA.P_mo_424623.part5_strict_separation
