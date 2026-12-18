import OMAStatements.S_mo_460698

open OMA.S_mo_460698

/-!
# Proof of MathOverflow 460698: Stable James Construction and Smash-Nilpotence

All helper definitions and lemmas are `private` and constructively proved without
`Classical.choice`.
-/

private lemma jamesStageMap_zero (C : MonoidalZeroCat) {Xx : E0Ring C}
    (J : FreeE1Ring C Xx) :
    jamesStageMap C J 0 = J.ring.unit := by
  dsimp only [jamesStageMap, mulPow, tensorMorPow, tensorPow]
  exact C.comp_id J.ring.unit

private lemma jamesStageMap_succ (C : MonoidalZeroCat) {Xx : E0Ring C}
    (J : FreeE1Ring C Xx) (n : Nat) :
    jamesStageMap C J (n + 1) =
      C.comp J.ring.mul (C.tensorMor J.inc (jamesStageMap C J n)) := by
  dsimp only [jamesStageMap, mulPow, tensorMorPow, tensorPow]
  rw [C.comp_assoc, C.tensorMor_comp, C.id_comp]

private lemma cofaceMap_zero (C : MonoidalZeroCat) (Xx : E0Ring C) (n : Nat) (h : 0 < n + 1) :
    cofaceMap C Xx n ⟨0, h⟩ =
      C.comp (C.tensorMor Xx.unitMap (C.id (tensorPow C Xx.carrier n)))
        (C.leftUnitorInv (tensorPow C Xx.carrier n)) := by
  cases n <;> rfl

private lemma jamesStageMap_coface (C : MonoidalZeroCat) (Xx : E0Ring C)
    (J : FreeE1Ring C Xx) :
    ∀ (n : Nat) (i : Fin (n + 1)),
      C.comp (jamesStageMap C J (n + 1)) (cofaceMap C Xx n i) = jamesStageMap C J n
  | n, ⟨0, h⟩ => by
      rw [cofaceMap_zero C Xx n h, jamesStageMap_succ]
      dsimp only [tensorPow]
      rw [← C.comp_assoc, C.comp_assoc J.ring.mul, C.tensorMor_comp, J.inc_unit, C.comp_id]
      have hsplit :
          C.tensorMor J.ring.unit (jamesStageMap C J n) =
            C.comp (C.tensorMor J.ring.unit (C.id J.ring.carrier))
              (C.tensorMor (C.id C.unit) (jamesStageMap C J n)) := by
        rw [C.tensorMor_comp, C.comp_id, C.id_comp]
      rw [hsplit, ← C.comp_assoc J.ring.mul, J.ring.mul_unit_left,
        ← C.leftUnitor_nat (jamesStageMap C J n), C.comp_assoc, C.leftUnitor_inv, C.comp_id]
  | n + 1, ⟨i + 1, hi⟩ => by
      have hcf :
          cofaceMap C Xx (n + 1) ⟨i + 1, hi⟩ =
            C.tensorMor (C.id Xx.carrier) (cofaceMap C Xx n ⟨i, Nat.lt_of_succ_lt_succ hi⟩) := rfl
      rw [hcf, jamesStageMap_succ C J (n + 1)]
      change C.comp (C.comp J.ring.mul (C.tensorMor J.inc (jamesStageMap C J (n + 1))))
          (C.tensorMor (C.id Xx.carrier) (cofaceMap C Xx n ⟨i, Nat.lt_of_succ_lt_succ hi⟩)) =
        jamesStageMap C J (n + 1)
      rw [C.comp_assoc, C.tensorMor_comp, C.comp_id,
        jamesStageMap_coface C Xx J n ⟨i, Nat.lt_of_succ_lt_succ hi⟩, ← jamesStageMap_succ]

private lemma jamesStageMap_mapPow (C : MonoidalZeroCat) (Xx : E0Ring C)
    (J : FreeE1Ring C Xx) :
    ∀ n : Nat, C.comp (jamesStageMap C J n) (mapPow C Xx n) = J.ring.unit
  | 0 => by
      rw [jamesStageMap_zero]
      dsimp only [mapPow]
      exact C.comp_id J.ring.unit
  | n + 1 => by
      dsimp only [mapPow, tensorPow]
      rw [jamesStageMap_succ]
      rw [← C.comp_assoc, C.comp_assoc J.ring.mul, C.tensorMor_comp, J.inc_unit,
        jamesStageMap_mapPow C Xx J n]
      have hsplit :
          C.tensorMor J.ring.unit J.ring.unit =
            C.comp (C.tensorMor J.ring.unit (C.id J.ring.carrier))
              (C.tensorMor (C.id C.unit) J.ring.unit) := by
        rw [C.tensorMor_comp, C.comp_id, C.id_comp]
      rw [hsplit, ← C.comp_assoc J.ring.mul, J.ring.mul_unit_left,
        ← C.leftUnitor_nat J.ring.unit, C.comp_assoc, C.leftUnitor_inv, C.comp_id]

private lemma isZeroObj_tensor_of_unit_tensor_zero (C : MonoidalZeroCat)
    (A : E1Ring C) (Y : C.Obj)
    (hunit : C.tensorMor A.unit (C.id Y) =
      C.zero (C.tensor C.unit Y) (C.tensor A.carrier Y)) :
    IsZeroObj C (C.tensor A.carrier Y) := by
  unfold IsZeroObj
  have h1 :
      C.id (C.tensor A.carrier Y) =
        C.comp (C.tensorMor (C.rightUnitor A.carrier) (C.id Y))
          (C.tensorMor (C.rightUnitorInv A.carrier) (C.id Y)) := by
    rw [C.tensorMor_comp, C.rightUnitor_inv, C.id_comp, C.tensorMor_id]
  rw [h1, ← A.mul_unit_right]
  have h2 :
      C.tensorMor (C.comp A.mul (C.tensorMor (C.id A.carrier) A.unit)) (C.id Y) =
        C.comp (C.tensorMor A.mul (C.id Y))
          (C.tensorMor (C.tensorMor (C.id A.carrier) A.unit) (C.id Y)) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [h2]
  have h3 :
      C.tensorMor (C.tensorMor (C.id A.carrier) A.unit) (C.id Y) =
        C.comp (C.assocInv A.carrier A.carrier Y)
          (C.comp (C.tensorMor (C.id A.carrier) (C.tensorMor A.unit (C.id Y)))
            (C.assoc A.carrier C.unit Y)) := by
    rw [← C.assoc_nat (C.id A.carrier) A.unit (C.id Y), ← C.comp_assoc,
      C.assoc_inv_left, C.id_comp]
  rw [h3, hunit, C.tensorMor_zero_right, C.zero_comp, C.comp_zero, C.comp_zero, C.zero_comp]

private lemma isZeroObj_of_smashNilpotent (C : MonoidalZeroCat) (Xx : E0Ring C)
    (J : FreeE1Ring C Xx) (Y : C.Obj) (hnil : SmashNilpotent C Xx Y) :
    IsZeroObj C (C.tensor J.ring.carrier Y) := by
  rcases hnil with ⟨n, hn⟩
  apply isZeroObj_tensor_of_unit_tensor_zero C J.ring Y
  rw [← jamesStageMap_mapPow C Xx J n]
  have hfact :
      C.tensorMor (C.comp (jamesStageMap C J n) (mapPow C Xx n)) (C.id Y) =
        C.comp (C.tensorMor (jamesStageMap C J n) (C.id Y))
          (C.tensorMor (mapPow C Xx n) (C.id Y)) := by
    rw [C.tensorMor_comp, C.id_comp]
  rw [hfact, hn, C.comp_zero]

private lemma obstruction_of_retracts (C : MonoidalZeroCat) (Xx : E0Ring C)
    (J : FreeE1Ring C Xx) (E : E1Ring C) (Y : C.Obj)
    (hret : RetractsAt C Xx E) (hzero : IsZeroObj C (C.tensor J.ring.carrier Y)) :
    IsZeroObj C (C.tensor E.carrier Y) := by
  rcases hret with ⟨r, hr⟩
  let ext := J.extend E r hr
  apply isZeroObj_tensor_of_unit_tensor_zero C E Y
  rw [← ext.1.map_unit]
  have h1 :
      C.tensorMor (C.comp ext.1.toHom J.ring.unit) (C.id Y) =
        C.comp (C.tensorMor ext.1.toHom (C.id Y))
          (C.tensorMor J.ring.unit (C.id Y)) := by
    rw [C.tensorMor_comp, C.id_comp]
  have h2 :
      C.tensorMor J.ring.unit (C.id Y) =
        C.zero (C.tensor C.unit Y) (C.tensor J.ring.carrier Y) := by
    rw [← C.id_comp (C.tensorMor J.ring.unit (C.id Y)), hzero, C.zero_comp]
  rw [h1, h2, C.comp_zero]

private lemma iff_of_nilpotenceDetection (C : MonoidalZeroCat) (Xx : E0Ring C)
    (J : FreeE1Ring C Xx) (Y : C.Obj) (hdet : HasNilpotenceDetection C Y) :
    IsZeroObj C (C.tensor J.ring.carrier Y) ↔ SmashNilpotent C Xx Y := by
  constructor
  · intro hzero
    apply hdet.detect Xx
    intro α hne hret
    exact hne (obstruction_of_retracts C Xx J (hdet.fieldObj α) Y hret hzero)
  · exact isZeroObj_of_smashNilpotent C Xx J Y

/-! ### Concrete Model: The Monoidal Category `Mod4Cat` of Cyclic `ℤ/4ℤ`-Modules -/

private inductive Mod4Obj : Type
  | zero : Mod4Obj
  | mod4 : Mod4Obj
  | mod2 : Mod4Obj

private def mod4Order : Mod4Obj → Nat
  | .zero => 1
  | .mod4 => 4
  | .mod2 => 2

private lemma mod4Order_pos (X : Mod4Obj) : 0 < mod4Order X := by
  cases X <;> decide

private def mod4Tensor : Mod4Obj → Mod4Obj → Mod4Obj
  | .zero, _ => .zero
  | _, .zero => .zero
  | .mod4, y => y
  | x, .mod4 => x
  | .mod2, .mod2 => .mod2

private structure Mod4Hom (X Y : Mod4Obj) where
  val : Nat
  lt : val < mod4Order Y
  zero_src : X = .zero → val = 0
  even_two_four : X = .mod2 → Y = .mod4 → val % 2 = 0

private lemma mod4Hom_ext {X Y : Mod4Obj} {f g : Mod4Hom X Y} (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def mod4Id : (X : Mod4Obj) → Mod4Hom X X
  | .zero => ⟨0, by decide, fun _ => rfl, fun h _ => by cases h⟩
  | .mod4 => ⟨1, by decide, (fun h => by cases h), (fun h _ => by cases h)⟩
  | .mod2 => ⟨1, by decide, (fun h => by cases h), (fun _ h => by cases h)⟩

private def mod4Zero (X Y : Mod4Obj) : Mod4Hom X Y where
  val := 0
  lt := mod4Order_pos Y
  zero_src := fun _ => rfl
  even_two_four := fun _ _ => rfl

private lemma even_mul_mod2 (a b : Nat) (ha : a % 2 = 0) : (a * b) % 2 = 0 := by
  rw [Nat.mul_mod, ha]
  simp

private lemma mul_even_mod2 (a b : Nat) (hb : b % 2 = 0) : (a * b) % 2 = 0 := by
  rw [Nat.mul_mod, hb]
  simp

private lemma even_mul_mod4 (a b : Nat) (ha : a % 2 = 0) : (a * b) % 4 % 2 = 0 := by
  rw [Nat.mod_mod_of_dvd (a * b) (by decide : 2 ∣ 4)]
  exact even_mul_mod2 a b ha

private lemma mul_even_mod4 (a b : Nat) (hb : b % 2 = 0) : (a * b) % 4 % 2 = 0 := by
  rw [Nat.mod_mod_of_dvd (a * b) (by decide : 2 ∣ 4)]
  exact mul_even_mod2 a b hb

private lemma even_mul_mod2_mod4 (a b : Nat) (ha : a % 2 = 0) :
    (a * (b % 2)) % 4 = (a * b) % 4 := by
  have hk : a = 2 * (a / 2) := by omega
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  have h4 : a * b = 4 * ((a / 2) * (b / 2)) + a * (b % 2) := by
    calc a * b = a * (2 * (b / 2) + b % 2) := congrArg (a * ·) hb
      _ = a * (2 * (b / 2)) + a * (b % 2) := Nat.mul_add a _ _
      _ = 2 * (a / 2) * (2 * (b / 2)) + a * (b % 2) := by rw [← hk]
      _ = 4 * ((a / 2) * (b / 2)) + a * (b % 2) := by
          congr 1
          rw [Nat.mul_assoc 2, ← Nat.mul_assoc (a / 2), Nat.mul_comm (a / 2) 2,
            Nat.mul_assoc 2, ← Nat.mul_assoc 2]
  rw [h4, Nat.mul_add_mod]

private def mod4Comp {X Y Z : Mod4Obj} (g : Mod4Hom Y Z) (f : Mod4Hom X Y) : Mod4Hom X Z where
  val := (g.val * f.val) % mod4Order Z
  lt := Nat.mod_lt _ (mod4Order_pos Z)
  zero_src := by
    intro hX
    rw [f.zero_src hX]
    simp
  even_two_four := by
    intro hX hZ
    subst hX
    subst hZ
    cases Y with
    | zero =>
        rw [g.zero_src rfl]
        simp
    | mod4 =>
        exact mul_even_mod4 g.val f.val (f.even_two_four rfl rfl)
    | mod2 =>
        exact even_mul_mod4 g.val f.val (g.even_two_four rfl rfl)

private def mod4TensorMor {X₁ Y₁ X₂ Y₂ : Mod4Obj}
    (f : Mod4Hom X₁ Y₁) (g : Mod4Hom X₂ Y₂) :
    Mod4Hom (mod4Tensor X₁ X₂) (mod4Tensor Y₁ Y₂) where
  val := (f.val * g.val) % mod4Order (mod4Tensor Y₁ Y₂)
  lt := Nat.mod_lt _ (mod4Order_pos (mod4Tensor Y₁ Y₂))
  zero_src := by
    intro hX
    cases X₁ <;> cases X₂ <;> simp [mod4Tensor] at hX
    · rw [f.zero_src rfl]; simp
    · rw [f.zero_src rfl]; simp
    · rw [f.zero_src rfl]; simp
    · rw [g.zero_src rfl]; simp
    · rw [g.zero_src rfl]; simp
  even_two_four := by
    intro hX hY
    cases Y₁ <;> cases Y₂ <;> simp [mod4Tensor] at hY
    cases X₁ <;> cases X₂ <;> simp [mod4Tensor] at hX
    · exact mul_even_mod4 f.val g.val (g.even_two_four rfl rfl)
    · exact even_mul_mod4 f.val g.val (f.even_two_four rfl rfl)
    · exact even_mul_mod4 f.val g.val (f.even_two_four rfl rfl)

private lemma mod4_mul_mod_left (a b : Nat) (Y Z : Mod4Obj)
    (h : (Y = .zero → a = 0) ∧ (Y = .mod2 → Z = .mod4 → a % 2 = 0)) :
    (a * (b % mod4Order Y)) % mod4Order Z = (a * b) % mod4Order Z := by
  cases Y with
  | zero =>
      rw [h.1 rfl]
      simp
  | mod4 =>
      cases Z with
      | zero => simp [mod4Order, Nat.mod_one]
      | mod4 => exact Nat.mul_mod_mod a b 4
      | mod2 =>
          simp only [mod4Order]
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4), ← Nat.mul_mod]
  | mod2 =>
      cases Z with
      | zero => simp [mod4Order, Nat.mod_one]
      | mod4 => exact even_mul_mod2_mod4 a b (h.2 rfl rfl)
      | mod2 => exact Nat.mul_mod_mod a b 2

private lemma mod4_mod_tensor_left (a b : Nat) (Z₁ Z₂ : Mod4Obj) :
    ((a % mod4Order Z₁) * b) % mod4Order (mod4Tensor Z₁ Z₂) =
      (a * b) % mod4Order (mod4Tensor Z₁ Z₂) := by
  cases Z₁ <;> cases Z₂ <;> simp only [mod4Tensor, mod4Order]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · exact Nat.mod_mul_mod a b 4
  · rw [Nat.mul_mod, Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4), ← Nat.mul_mod]
  · simp [Nat.mod_one]
  · exact Nat.mod_mul_mod a b 2
  · exact Nat.mod_mul_mod a b 2

private lemma mod4_mod_tensor_right (a b : Nat) (Z₁ Z₂ : Mod4Obj) :
    (a * (b % mod4Order Z₂)) % mod4Order (mod4Tensor Z₁ Z₂) =
      (a * b) % mod4Order (mod4Tensor Z₁ Z₂) := by
  cases Z₁ <;> cases Z₂ <;> simp only [mod4Tensor, mod4Order]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · simp [Nat.mod_one]
  · exact Nat.mul_mod_mod a b 4
  · exact Nat.mul_mod_mod a b 2
  · simp [Nat.mod_one]
  · rw [Nat.mul_mod, Nat.mod_mod_of_dvd b (by decide : 2 ∣ 4), ← Nat.mul_mod]
  · exact Nat.mul_mod_mod a b 2

private lemma mod4_tensorMor_comp_val {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Mod4Obj}
    (g₁ : Mod4Hom Y₁ Z₁) (f₁ : Mod4Hom X₁ Y₁)
    (g₂ : Mod4Hom Y₂ Z₂) (f₂ : Mod4Hom X₂ Y₂) :
    ((g₁.val * g₂.val) % mod4Order (mod4Tensor Z₁ Z₂) *
      ((f₁.val * f₂.val) % mod4Order (mod4Tensor Y₁ Y₂))) % mod4Order (mod4Tensor Z₁ Z₂) =
    (((g₁.val * f₁.val) % mod4Order Z₁) * ((g₂.val * f₂.val) % mod4Order Z₂)) %
      mod4Order (mod4Tensor Z₁ Z₂) := by
  have hL :
      ((g₁.val * g₂.val) % mod4Order (mod4Tensor Z₁ Z₂) *
        ((f₁.val * f₂.val) % mod4Order (mod4Tensor Y₁ Y₂))) % mod4Order (mod4Tensor Z₁ Z₂) =
      ((g₁.val * g₂.val) * (f₁.val * f₂.val)) % mod4Order (mod4Tensor Z₁ Z₂) := by
    rw [Nat.mod_mul_mod]
    apply mod4_mul_mod_left (g₁.val * g₂.val) (f₁.val * f₂.val)
      (mod4Tensor Y₁ Y₂) (mod4Tensor Z₁ Z₂)
    constructor
    · intro hY
      cases Y₁ <;> cases Y₂ <;> simp [mod4Tensor] at hY
      · rw [g₁.zero_src rfl]; simp
      · rw [g₁.zero_src rfl]; simp
      · rw [g₁.zero_src rfl]; simp
      · rw [g₂.zero_src rfl]; simp
      · rw [g₂.zero_src rfl]; simp
    · intro hY hZ
      cases Z₁ <;> cases Z₂ <;> simp [mod4Tensor] at hZ
      cases Y₁ <;> cases Y₂ <;> simp [mod4Tensor] at hY
      · exact mul_even_mod2 g₁.val g₂.val (g₂.even_two_four rfl rfl)
      · exact even_mul_mod2 g₁.val g₂.val (g₁.even_two_four rfl rfl)
      · exact even_mul_mod2 g₁.val g₂.val (g₁.even_two_four rfl rfl)
  rw [hL, mod4_mod_tensor_left, mod4_mod_tensor_right]
  have hcomm : (g₁.val * g₂.val) * (f₁.val * f₂.val) = (g₁.val * f₁.val) * (g₂.val * f₂.val) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc g₂.val, Nat.mul_comm g₂.val f₁.val,
      Nat.mul_assoc f₁.val, ← Nat.mul_assoc]
  rw [hcomm]

private lemma mod4Tensor_unit_left (X : Mod4Obj) : mod4Tensor .mod4 X = X := by
  cases X <;> rfl

private lemma mod4Tensor_unit_right (X : Mod4Obj) : mod4Tensor X .mod4 = X := by
  cases X <;> rfl

private lemma mod4Tensor_assoc (X Y Z : Mod4Obj) :
    mod4Tensor (mod4Tensor X Y) Z = mod4Tensor X (mod4Tensor Y Z) := by
  cases X <;> cases Y <;> cases Z <;> rfl

private def mod4Cast {X₁ X₂ Y₁ Y₂ : Mod4Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : Mod4Hom X₁ Y₁) : Mod4Hom X₂ Y₂ where
  val := f.val
  lt := hY ▸ f.lt
  zero_src := fun h => f.zero_src (hX.trans h)
  even_two_four := fun h1 h2 => f.even_two_four (hX.trans h1) (hY.trans h2)

private def Mod4Cat : MonoidalZeroCat where
  Obj := Mod4Obj
  Hom := Mod4Hom
  id := mod4Id
  comp := mod4Comp
  id_comp := by
    intro X Y f
    apply mod4Hom_ext
    cases Y with
    | zero =>
        have hlt := f.lt
        simp [mod4Comp, mod4Id, mod4Order] at hlt ⊢
        omega
    | mod4 =>
        have hlt := f.lt
        simp [mod4Comp, mod4Id, mod4Order] at hlt ⊢
        exact hlt
    | mod2 =>
        have hlt := f.lt
        simp [mod4Comp, mod4Id, mod4Order] at hlt ⊢
        exact hlt
  comp_id := by
    intro X Y f
    apply mod4Hom_ext
    cases X with
    | zero =>
        have hz := f.zero_src rfl
        simp [mod4Comp, mod4Id, hz]
    | mod4 =>
        simp [mod4Comp, mod4Id]
        exact Nat.mod_eq_of_lt f.lt
    | mod2 =>
        simp [mod4Comp, mod4Id]
        exact Nat.mod_eq_of_lt f.lt
  comp_assoc := by
    intro W X Y Z h g f
    apply mod4Hom_ext
    simp only [mod4Comp]
    rw [Nat.mod_mul_mod, Nat.mul_assoc]
    symm
    exact mod4_mul_mod_left h.val (g.val * f.val) Y Z ⟨h.zero_src, h.even_two_four⟩
  zero := mod4Zero
  zero_comp := by
    intro X Y Z f
    apply mod4Hom_ext
    simp [mod4Comp, mod4Zero]
  comp_zero := by
    intro X Y Z g
    apply mod4Hom_ext
    simp [mod4Comp, mod4Zero]
  unit := .mod4
  tensor := mod4Tensor
  tensorMor := mod4TensorMor
  tensorMor_id := by
    intro X Y
    apply mod4Hom_ext
    cases X <;> cases Y <;> rfl
  tensorMor_comp := by
    intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ g₁ f₁ g₂ f₂
    apply mod4Hom_ext
    exact mod4_tensorMor_comp_val g₁ f₁ g₂ f₂
  tensorMor_zero_left := by
    intro X₁ Y₁ X₂ Y₂ f₂
    apply mod4Hom_ext
    simp [mod4TensorMor, mod4Zero]
  tensorMor_zero_right := by
    intro X₁ Y₁ X₂ Y₂ f₁
    apply mod4Hom_ext
    simp [mod4TensorMor, mod4Zero]
  leftUnitor := fun X => mod4Cast (mod4Tensor_unit_left X).symm rfl (mod4Id X)
  leftUnitorInv := fun X => mod4Cast rfl (mod4Tensor_unit_left X).symm (mod4Id X)
  leftUnitor_inv := by
    intro X
    apply mod4Hom_ext
    simp only [mod4Comp, mod4Cast]
    cases X <;> rfl
  leftUnitor_nat := by
    intro X Y f
    apply mod4Hom_ext
    simp only [mod4Comp, mod4TensorMor, mod4Cast]
    cases Y with
    | zero =>
        simp [mod4Id, mod4Tensor, mod4Order, Nat.mod_one]
    | mod4 =>
        cases X with
        | zero =>
            rw [f.zero_src rfl]
            simp [mod4Id, mod4Tensor, mod4Order]
        | mod4 =>
            simp [mod4Id, mod4Tensor, mod4Order]
        | mod2 =>
            simp [mod4Id, mod4Tensor, mod4Order]
    | mod2 =>
        cases X with
        | zero =>
            rw [f.zero_src rfl]
            simp [mod4Id, mod4Tensor, mod4Order]
        | mod4 =>
            simp [mod4Id, mod4Tensor, mod4Order]
        | mod2 =>
            simp [mod4Id, mod4Tensor, mod4Order]
  rightUnitor := fun X => mod4Cast (mod4Tensor_unit_right X).symm rfl (mod4Id X)
  rightUnitorInv := fun X => mod4Cast rfl (mod4Tensor_unit_right X).symm (mod4Id X)
  rightUnitor_inv := by
    intro X
    apply mod4Hom_ext
    simp only [mod4Comp, mod4Cast]
    cases X <;> rfl
  assoc := fun X Y Z =>
    mod4Cast (mod4Tensor_assoc X Y Z).symm rfl (mod4Id (mod4Tensor X (mod4Tensor Y Z)))
  assocInv := fun X Y Z =>
    mod4Cast rfl (mod4Tensor_assoc X Y Z).symm (mod4Id (mod4Tensor X (mod4Tensor Y Z)))
  assoc_inv_left := by
    intro X Y Z
    apply mod4Hom_ext
    simp only [mod4Comp, mod4Cast]
    cases X <;> cases Y <;> cases Z <;> rfl
  assoc_nat := by
    intro X₁ Y₁ X₂ Y₂ X₃ Y₃ f₁ f₂ f₃
    apply mod4Hom_ext
    simp only [mod4Comp, mod4TensorMor, mod4Cast]
    have hL :
        ((mod4Id (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃))).val *
          (((f₁.val * f₂.val) % mod4Order (mod4Tensor Y₁ Y₂) * f₃.val) %
            mod4Order (mod4Tensor (mod4Tensor Y₁ Y₂) Y₃))) %
          mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) =
        ((f₁.val * f₂.val) * f₃.val) % mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) := by
      rw [mod4Tensor_assoc Y₁ Y₂ Y₃, Nat.mul_mod_mod]
      have h1 :
          ((mod4Id (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃))).val *
            ((f₁.val * f₂.val) % mod4Order (mod4Tensor Y₁ Y₂) * f₃.val)) %
            mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) =
          ((f₁.val * f₂.val) % mod4Order (mod4Tensor Y₁ Y₂) * f₃.val) %
            mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) := by
        cases hY : mod4Tensor Y₁ (mod4Tensor Y₂ Y₃) <;> simp [mod4Id, mod4Order, Nat.mod_one]
      rw [h1, ← mod4Tensor_assoc Y₁ Y₂ Y₃, mod4_mod_tensor_left, mod4Tensor_assoc Y₁ Y₂ Y₃]
    have hR :
        (((f₁.val * ((f₂.val * f₃.val) % mod4Order (mod4Tensor Y₂ Y₃))) %
            mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃))) *
          (mod4Id (mod4Tensor X₁ (mod4Tensor X₂ X₃))).val) %
          mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) =
        (f₁.val * (f₂.val * f₃.val)) % mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) := by
      have h2 :
          (((f₁.val * ((f₂.val * f₃.val) % mod4Order (mod4Tensor Y₂ Y₃))) %
              mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃))) *
            (mod4Id (mod4Tensor X₁ (mod4Tensor X₂ X₃))).val) %
            mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) =
          (f₁.val * ((f₂.val * f₃.val) % mod4Order (mod4Tensor Y₂ Y₃))) %
            mod4Order (mod4Tensor Y₁ (mod4Tensor Y₂ Y₃)) := by
        cases hX : mod4Tensor X₁ (mod4Tensor X₂ X₃) with
        | mod4 => simp [mod4Id]
        | mod2 => simp [mod4Id]
        | zero =>
            simp only [mod4Id, Nat.mul_zero, Nat.zero_mod]
            cases X₁ <;> cases X₂ <;> cases X₃ <;> simp [mod4Tensor] at hX
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₁.zero_src rfl]; simp
            · rw [f₂.zero_src rfl]; simp
            · rw [f₂.zero_src rfl]; simp
            · rw [f₂.zero_src rfl]; simp
            · rw [f₃.zero_src rfl]; simp
            · rw [f₃.zero_src rfl]; simp
            · rw [f₂.zero_src rfl]; simp
            · rw [f₂.zero_src rfl]; simp
            · rw [f₂.zero_src rfl]; simp
            · rw [f₃.zero_src rfl]; simp
            · rw [f₃.zero_src rfl]; simp
      rw [h2, mod4_mod_tensor_right]
    rw [hL, hR, Nat.mul_assoc]

private def mod4ZeroRing : E1Ring Mod4Cat where
  carrier := .zero
  unit := mod4Zero .mod4 .zero
  mul := mod4Zero .zero .zero
  mul_unit_left := mod4Hom_ext rfl
  mul_unit_right := mod4Hom_ext rfl
  mul_assoc := mod4Hom_ext rfl

private def mod4Mod4Ring : E1Ring Mod4Cat where
  carrier := .mod4
  unit := mod4Id .mod4
  mul := mod4Id .mod4
  mul_unit_left := mod4Hom_ext rfl
  mul_unit_right := mod4Hom_ext rfl
  mul_assoc := mod4Hom_ext rfl

private def mod4Mod2Ring : E1Ring Mod4Cat where
  carrier := .mod2
  unit := ⟨1, by decide, (fun h => by cases h), (fun h _ => by cases h)⟩
  mul := mod4Id .mod2
  mul_unit_left := mod4Hom_ext rfl
  mul_unit_right := mod4Hom_ext rfl
  mul_assoc := mod4Hom_ext rfl

private def mod4TwoE0 : E0Ring Mod4Cat where
  carrier := .mod4
  unitMap := ⟨2, by decide, (fun h => by cases h), (fun h _ => by cases h)⟩

private def mod4OneE0 : E0Ring Mod4Cat where
  carrier := .mod4
  unitMap := mod4Id .mod4

private def mod4HasDetection : HasNilpotenceDetection Mod4Cat .mod4 where
  Idx := Unit
  fieldObj := fun _ => mod4Mod2Ring
  detect := by
    intro Xx hdet
    have hmod2_nz : ¬ IsZeroObj Mod4Cat (Mod4Cat.tensor mod4Mod2Ring.carrier .mod4) := by
      intro h
      have hv := congrArg Mod4Hom.val h
      simp [Mod4Cat, mod4Mod2Ring, mod4Tensor, mod4Id, mod4Zero] at hv
    have hno := hdet () hmod2_nz
    rcases Xx with ⟨X, x⟩
    cases X with
    | zero =>
        refine ⟨1, ?_⟩
        apply mod4Hom_ext
        simp [Mod4Cat, mapPow, tensorPow, mod4Tensor, mod4Comp, mod4TensorMor, mod4Zero,
          mod4Order, Nat.mod_one]
    | mod2 =>
        have h0 : x.val = 0 := by
          have hlt := x.lt
          simp [mod4Order] at hlt
          by_cases hx : x.val = 0
          · exact hx
          · exfalso
            apply hno
            refine ⟨mod4Id .mod2, ?_⟩
            apply mod4Hom_ext
            simp [Mod4Cat, mod4Comp, mod4Id, mod4Mod2Ring, mod4Order]
            omega
        refine ⟨1, ?_⟩
        apply mod4Hom_ext
        simp [Mod4Cat, mapPow, tensorPow, mod4Tensor, mod4Comp, mod4TensorMor, mod4Zero, h0]
    | mod4 =>
        have heven : x.val % 2 = 0 := by
          have hlt := x.lt
          simp [mod4Order] at hlt
          by_cases hx : x.val % 2 = 0
          · exact hx
          · exfalso
            apply hno
            refine ⟨⟨1, by decide, (fun h => by cases h), (fun h _ => by cases h)⟩, ?_⟩
            apply mod4Hom_ext
            simp [Mod4Cat, mod4Comp, mod4Mod2Ring, mod4Order]
            omega
        refine ⟨2, ?_⟩
        apply mod4Hom_ext
        simp [Mod4Cat, mapPow, tensorPow, mod4Tensor, mod4Comp, mod4TensorMor, mod4Cast,
          mod4Id, mod4Zero, mod4Order]
        have hlt := x.lt
        simp [mod4Order] at hlt
        have hcases : x.val = 0 ∨ x.val = 2 := by omega
        rcases hcases with hx | hx <;> simp [hx]

private def mod4TwoFree : FreeE1Ring Mod4Cat mod4TwoE0 where
  ring := mod4ZeroRing
  inc := mod4Zero .mod4 .zero
  inc_unit := mod4Hom_ext rfl
  extend := by
    intro E f hf
    rcases E with ⟨Ec, Eu, Em, hml, hmr, hma⟩
    cases Ec with
    | zero =>
        refine ⟨⟨mod4Zero .zero .zero, ?_, ?_⟩, ?_⟩
        · apply mod4Hom_ext
          have hlt := Eu.lt
          simp [Mod4Cat, mod4Comp, mod4Zero, mod4Order] at hlt ⊢
          omega
        · apply mod4Hom_ext
          simp [Mod4Cat, mod4Comp, mod4TensorMor, mod4Zero]
        · apply mod4Hom_ext
          have hlt := f.lt
          simp [Mod4Cat, mod4Comp, mod4Zero, mod4Order] at hlt ⊢
          omega
    | mod4 =>
        exfalso
        have hmul := congrArg Mod4Hom.val hml
        have hfv := congrArg Mod4Hom.val hf
        simp [Mod4Cat, mod4Comp, mod4TensorMor, mod4Cast, mod4Id, mod4TwoE0,
          mod4Tensor, mod4Order] at hmul hfv
        have h1 : (Em.val * (f.val * 2 % 4)) % 4 = 1 := by
          rw [← hfv] at hmul
          exact hmul
        have h2 : (Em.val * (f.val * 2 % 4)) % 4 % 2 = 0 := by
          apply mul_even_mod4
          omega
        omega
    | mod2 =>
        exfalso
        have hmul := congrArg Mod4Hom.val hml
        have hfv := congrArg Mod4Hom.val hf
        simp [Mod4Cat, mod4Comp, mod4TensorMor, mod4Cast, mod4Id, mod4TwoE0,
          mod4Tensor, mod4Order] at hmul hfv
        rw [← hfv] at hmul
        simp at hmul

private def mod4OneFree : FreeE1Ring Mod4Cat mod4OneE0 where
  ring := mod4Mod4Ring
  inc := mod4Id .mod4
  inc_unit := mod4Hom_ext rfl
  extend := by
    intro E f hf
    have hfeq : f = E.unit := by
      have h1 := Mod4Cat.comp_id f
      exact h1.symm.trans hf
    refine ⟨⟨E.unit, ?_, ?_⟩, ?_⟩
    · exact Mod4Cat.comp_id E.unit
    · refine Eq.trans (b := E.unit) ?_ ?_
      · apply mod4Hom_ext
        simp [Mod4Cat, mod4Mod4Ring, mod4Comp, mod4Id]
        exact Nat.mod_eq_of_lt E.unit.lt
      · symm
        have hsplit :
            Mod4Cat.tensorMor E.unit E.unit =
              Mod4Cat.comp (Mod4Cat.tensorMor E.unit (Mod4Cat.id E.carrier))
                (Mod4Cat.tensorMor (Mod4Cat.id Mod4Cat.unit) E.unit) := by
          rw [Mod4Cat.tensorMor_comp, Mod4Cat.comp_id, Mod4Cat.id_comp]
        change Mod4Cat.comp E.mul (Mod4Cat.tensorMor E.unit E.unit) = E.unit
        rw [hsplit, ← Mod4Cat.comp_assoc, E.mul_unit_left, ← Mod4Cat.leftUnitor_nat E.unit]
        apply mod4Hom_ext
        simp only [Mod4Cat, mod4Comp, mod4Cast, mod4Id, Nat.mul_one]
        exact Nat.mod_eq_of_lt E.unit.lt
    · exact (Mod4Cat.comp_id E.unit).trans hfeq.symm

private lemma mod4One_not_nilpotent : ¬ SmashNilpotent Mod4Cat mod4OneE0 .mod4 := by
  intro hnil
  have h0 : IsZeroObj Mod4Cat (Mod4Cat.tensor mod4OneFree.ring.carrier .mod4) :=
    isZeroObj_of_smashNilpotent Mod4Cat mod4OneE0 mod4OneFree .mod4 hnil
  have hv := congrArg Mod4Hom.val h0
  simp [Mod4Cat, mod4OneFree, mod4Mod4Ring, mod4Tensor, mod4Id, mod4Zero] at hv

theorem OMA.solution : type_of% @OMA.S_mo_460698.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun C Xx J n i => jamesStageMap_coface C Xx J n i
  · exact fun C Xx J Y hnil => isZeroObj_of_smashNilpotent C Xx J Y hnil
  · exact fun C Xx J E Y hret hzero => obstruction_of_retracts C Xx J E Y hret hzero
  · exact fun C Xx J Y hdet => iff_of_nilpotenceDetection C Xx J Y hdet
  · refine ⟨Mod4Cat, .mod4, mod4TwoE0, mod4OneE0, ⟨mod4HasDetection⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hv := congrArg Mod4Hom.val h
      simp [Mod4Cat, mapPow, tensorPow, mod4Tensor, mod4TwoE0, mod4Comp, mod4TensorMor,
        mod4Cast, mod4Id, mod4Zero, mod4Order] at hv
    · apply mod4Hom_ext
      simp [Mod4Cat, mapPow, tensorPow, mod4Tensor, mod4TwoE0, mod4Comp, mod4TensorMor,
        mod4Cast, mod4Id, mod4Zero, mod4Order]
    · refine ⟨mod4TwoFree, ?_⟩
      exact mod4Hom_ext rfl
    · exact mod4One_not_nilpotent
    · refine ⟨mod4OneFree, ?_⟩
      intro h
      have hv := congrArg Mod4Hom.val h
      simp [Mod4Cat, mod4OneFree, mod4Mod4Ring, mod4Tensor, mod4Id, mod4Zero] at hv
