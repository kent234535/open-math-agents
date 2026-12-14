import OMAStatements.S_mo_453368

namespace OMA.S_mo_453368

universe u

/-! ## Section 1: Transport (`castEq`) and Strict Monoidal Helpers -/

private theorem congr2 {α β γ : Type u} (f : α → β → γ)
    {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by
  cases ha; cases hb; rfl

private theorem castEq_rfl {α : Type u} {P : α → α → Type u} {x y : α} (v : P x y) :
    castEq rfl rfl v = v := rfl

private theorem castEq_trans {α : Type u} {P : α → α → Type u}
    {x₁ x₂ x₃ y₁ y₂ y₃ : α}
    (hx₁ : x₁ = x₂) (hy₁ : y₁ = y₂) (hx₂ : x₂ = x₃) (hy₂ : y₂ = y₃) (v : P x₁ y₁) :
    castEq hx₂ hy₂ (castEq hx₁ hy₁ v) = castEq (hx₁.trans hx₂) (hy₁.trans hy₂) v := by
  cases hx₁; cases hy₁; cases hx₂; cases hy₂; rfl

private theorem castEq_inj {α : Type u} {P : α → α → Type u}
    {x x' y y' : α} (hx : x = x') (hy : y = y') {v w : P x y}
    (h : castEq hx hy v = castEq hx hy w) : v = w := by
  cases hx; cases hy; exact h

private theorem eq_castEq_of_castEq_eq {α : Type u} {P : α → α → Type u}
    {x x' y y' : α} {hx : x = x'} {hy : y = y'} {v : P x y} {w : P x' y'}
    (h : castEq hx hy v = w) : v = castEq hx.symm hy.symm w := by
  cases hx; cases hy; exact h

private theorem castEq_id (M : StrictMonCat.{u}) {a b : M.Obj} (h : a = b) :
    castEq h h (M.id a) = M.id b := by
  cases h; rfl

private theorem castEq_comp (M : StrictMonCat.{u}) {a a' b b' c c' : M.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : M.Hom b c) (f : M.Hom a b) :
    castEq ha hc (M.comp g f) = M.comp (castEq hb hc g) (castEq ha hb f) := by
  cases ha; cases hb; cases hc; rfl

private theorem comp_castEq_right (M : StrictMonCat.{u}) {a a' b c : M.Obj}
    (ha : a = a') (g : M.Hom b c) (f : M.Hom a b) :
    M.comp g (castEq ha rfl f) = castEq ha rfl (M.comp g f) := by
  cases ha; rfl

private theorem tensorHom_castEq (M : StrictMonCat.{u})
    {a a' b b' c c' d d' : M.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    (f : M.Hom a b) (g : M.Hom c d) :
    M.tensorHom (castEq ha hb f) (castEq hc hd g) =
      castEq (congr2 M.tensorObj ha hc) (congr2 M.tensorObj hb hd) (M.tensorHom f g) := by
  cases ha; cases hb; cases hc; cases hd; rfl

private theorem tensorHom_castEq_left (M : StrictMonCat.{u})
    {a a' b b' c d : M.Obj}
    (ha : a = a') (hb : b = b') (f : M.Hom a b) (g : M.Hom c d) :
    M.tensorHom (castEq ha hb f) g =
      castEq (congrArg (fun z => M.tensorObj z c) ha) (congrArg (fun z => M.tensorObj z d) hb)
        (M.tensorHom f g) := by
  cases ha; cases hb; rfl

private theorem tensorHom_castEq_right (M : StrictMonCat.{u})
    {a b c c' d d' : M.Obj}
    (hc : c = c') (hd : d = d') (f : M.Hom a b) (g : M.Hom c d) :
    M.tensorHom f (castEq hc hd g) =
      castEq (congrArg (M.tensorObj a) hc) (congrArg (M.tensorObj b) hd) (M.tensorHom f g) := by
  cases hc; cases hd; rfl

private theorem castEq_braid_right (B : BraidedMonCat.{u}) (X : B.toMon.Obj)
    {Y Y' : B.toMon.Obj} (h : Y = Y') :
    castEq (congrArg (B.toMon.tensorObj X) h) (congrArg (fun z => B.toMon.tensorObj z X) h)
      (B.braid X Y) = B.braid X Y' := by
  cases h; rfl

private theorem castEq_braid_left (B : BraidedMonCat.{u}) {X X' : B.toMon.Obj}
    (h : X = X') (Y : B.toMon.Obj) :
    castEq (congrArg (fun z => B.toMon.tensorObj z Y) h) (congrArg (B.toMon.tensorObj Y) h)
      (B.braid X Y) = B.braid X' Y := by
  cases h; rfl

private theorem tensorHom_interchange_lr (M : StrictMonCat.{u}) {a₁ a₂ b₁ b₂ : M.Obj}
    (f : M.Hom a₁ a₂) (g : M.Hom b₁ b₂) :
    M.comp (M.tensorHom f (M.id b₂)) (M.tensorHom (M.id a₁) g) = M.tensorHom f g := by
  rw [← M.tensorHom_comp, M.comp_id, M.id_comp]

private theorem tensorHom_id_left_comp (M : StrictMonCat.{u}) (X : M.Obj) {a b c : M.Obj}
    (g : M.Hom b c) (f : M.Hom a b) :
    M.tensorHom (M.id X) (M.comp g f) = M.comp (M.tensorHom (M.id X) g) (M.tensorHom (M.id X) f) := by
  rw [← M.tensorHom_comp, M.id_comp]

private theorem tensorHom_id_right_comp (M : StrictMonCat.{u}) {a b c : M.Obj}
    (g : M.Hom b c) (f : M.Hom a b) (Y : M.Obj) :
    M.tensorHom (M.comp g f) (M.id Y) = M.comp (M.tensorHom g (M.id Y)) (M.tensorHom f (M.id Y)) := by
  rw [← M.tensorHom_comp, M.id_comp]

private theorem tensorHom_interchange_rl (M : StrictMonCat.{u}) {a₁ a₂ b₁ b₂ : M.Obj}
    (f : M.Hom a₁ a₂) (g : M.Hom b₁ b₂) :
    M.comp (M.tensorHom (M.id a₂) g) (M.tensorHom f (M.id b₁)) = M.tensorHom f g := by
  rw [← M.tensorHom_comp, M.id_comp, M.comp_id]

/-! ## Section 2: Joyal–Street Unit-Braiding Coherence -/

private theorem braid_unit_right (B : BraidedMonCat.{u}) (X : B.toMon.Obj) :
    castEq (B.toMon.tensor_unit_right X) (B.toMon.tensor_unit_left X)
      (B.braid X B.toMon.unit) = B.toMon.id X := by
  let M := B.toMon
  let h11 : M.tensorObj M.unit M.unit = M.unit := M.tensor_unit_left M.unit
  let b : M.Hom X X :=
    castEq (M.tensor_unit_right X) (M.tensor_unit_left X) (B.braid X M.unit)
  let bInv : M.Hom X X :=
    castEq (M.tensor_unit_left X) (M.tensor_unit_right X) (B.braidInv X M.unit)
  have hInv : M.comp bInv b = M.id X := by
    have hc := castEq_comp M (M.tensor_unit_right X) (M.tensor_unit_left X)
      (M.tensor_unit_right X) (B.braidInv X M.unit) (B.braid X M.unit)
    rw [← hc, B.braid_inv_left, castEq_id]
  have hidemp : b = M.comp b b := by
    have hhex := B.hexagon1 X M.unit M.unit
    have h1 := congrArg (castEq ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X))
      ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X))) hhex
    have hL : castEq ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X))
        ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X))
        (B.braid X (M.tensorObj M.unit M.unit)) = b := by
      rw [← castEq_trans (congrArg (M.tensorObj X) h11)
        (congrArg (fun z => M.tensorObj z X) h11)
        (M.tensor_unit_right X) (M.tensor_unit_left X)]
      rw [castEq_braid_right B X h11]
    have hR : castEq ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X))
        ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X))
        (castEq rfl (M.tensor_assoc M.unit M.unit X).symm
          (M.comp
            (M.tensorHom (M.id M.unit) (B.braid X M.unit))
            (castEq (M.tensor_assoc X M.unit M.unit) (M.tensor_assoc M.unit X M.unit)
              (M.tensorHom (B.braid X M.unit) (M.id M.unit))))) = M.comp b b := by
      rw [castEq_trans]
      rw [castEq_comp M _ ((M.tensor_unit_left (M.tensorObj X M.unit)).trans (M.tensor_unit_right X)) _]
      have hA : castEq
          ((M.tensor_unit_left (M.tensorObj X M.unit)).trans (M.tensor_unit_right X))
          ((M.tensor_assoc M.unit M.unit X).symm.trans
            ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X)))
          (M.tensorHom (M.id M.unit) (B.braid X M.unit)) = b := by
        rw [← castEq_trans (M.tensor_unit_left (M.tensorObj X M.unit))
          (M.tensor_unit_left (M.tensorObj M.unit X))
          (M.tensor_unit_right X) (M.tensor_unit_left X)]
        rw [M.tensorHom_unit_left]
      have hB : castEq
          (rfl.trans ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X)))
          ((M.tensor_unit_left (M.tensorObj X M.unit)).trans (M.tensor_unit_right X))
          (castEq (M.tensor_assoc X M.unit M.unit) (M.tensor_assoc M.unit X M.unit)
            (M.tensorHom (B.braid X M.unit) (M.id M.unit))) = b := by
        rw [castEq_trans]
        rw [← castEq_trans (M.tensor_unit_right (M.tensorObj X M.unit))
          (M.tensor_unit_right (M.tensorObj M.unit X))
          (M.tensor_unit_right X) (M.tensor_unit_left X)]
        rw [M.tensorHom_unit_right]
      rw [hA, hB]
    exact hL.symm.trans (h1.trans hR)
  calc
    b = M.comp (M.id X) b := (M.id_comp b).symm
    _ = M.comp (M.comp bInv b) b := by rw [hInv]
    _ = M.comp bInv (M.comp b b) := M.comp_assoc bInv b b
    _ = M.comp bInv b := by rw [← hidemp]
    _ = M.id X := hInv

private theorem braid_unit_left (B : BraidedMonCat.{u}) (X : B.toMon.Obj) :
    castEq (B.toMon.tensor_unit_left X) (B.toMon.tensor_unit_right X)
      (B.braid B.toMon.unit X) = B.toMon.id X := by
  let M := B.toMon
  let h11 : M.tensorObj M.unit M.unit = M.unit := M.tensor_unit_left M.unit
  let b : M.Hom X X :=
    castEq (M.tensor_unit_left X) (M.tensor_unit_right X) (B.braid M.unit X)
  let bInv : M.Hom X X :=
    castEq (M.tensor_unit_right X) (M.tensor_unit_left X) (B.braidInv M.unit X)
  have hInv : M.comp bInv b = M.id X := by
    have hc := castEq_comp M (M.tensor_unit_left X) (M.tensor_unit_right X)
      (M.tensor_unit_left X) (B.braidInv M.unit X) (B.braid M.unit X)
    rw [← hc, B.braid_inv_left, castEq_id]
  have hidemp : b = M.comp b b := by
    have hhex := B.hexagon2 M.unit M.unit X
    have h1 := congrArg (castEq ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X))
      ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X))) hhex
    have hL : castEq ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X))
        ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X))
        (B.braid (M.tensorObj M.unit M.unit) X) = b := by
      rw [← castEq_trans (congrArg (fun z => M.tensorObj z X) h11)
        (congrArg (M.tensorObj X) h11)
        (M.tensor_unit_left X) (M.tensor_unit_right X)]
      rw [castEq_braid_left B h11 X]
    have hR : castEq ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X))
        ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X))
        (castEq rfl (M.tensor_assoc X M.unit M.unit)
          (M.comp
            (M.tensorHom (B.braid M.unit X) (M.id M.unit))
            (castEq (M.tensor_assoc M.unit M.unit X).symm (M.tensor_assoc M.unit X M.unit).symm
              (M.tensorHom (M.id M.unit) (B.braid M.unit X))))) = M.comp b b := by
      rw [castEq_trans]
      rw [castEq_comp M _ ((M.tensor_unit_right (M.tensorObj M.unit X)).trans (M.tensor_unit_left X)) _]
      have hA : castEq
          ((M.tensor_unit_right (M.tensorObj M.unit X)).trans (M.tensor_unit_left X))
          ((M.tensor_assoc X M.unit M.unit).trans
            ((congrArg (M.tensorObj X) h11).trans (M.tensor_unit_right X)))
          (M.tensorHom (B.braid M.unit X) (M.id M.unit)) = b := by
        rw [← castEq_trans (M.tensor_unit_right (M.tensorObj M.unit X))
          (M.tensor_unit_right (M.tensorObj X M.unit))
          (M.tensor_unit_left X) (M.tensor_unit_right X)]
        rw [M.tensorHom_unit_right]
      have hB : castEq
          (rfl.trans ((congrArg (fun z => M.tensorObj z X) h11).trans (M.tensor_unit_left X)))
          ((M.tensor_unit_right (M.tensorObj M.unit X)).trans (M.tensor_unit_left X))
          (castEq (M.tensor_assoc M.unit M.unit X).symm (M.tensor_assoc M.unit X M.unit).symm
            (M.tensorHom (M.id M.unit) (B.braid M.unit X))) = b := by
        rw [castEq_trans]
        rw [← castEq_trans (M.tensor_unit_left (M.tensorObj M.unit X))
          (M.tensor_unit_left (M.tensorObj X M.unit))
          (M.tensor_unit_left X) (M.tensor_unit_right X)]
        rw [M.tensorHom_unit_left]
      rw [hA, hB]
    exact hL.symm.trans (h1.trans hR)
  calc
    b = M.comp (M.id X) b := (M.id_comp b).symm
    _ = M.comp (M.comp bInv b) b := by rw [hInv]
    _ = M.comp bInv (M.comp b b) := M.comp_assoc bInv b b
    _ = M.comp bInv b := by rw [← hidemp]
    _ = M.id X := hInv

/-! ## Section 3: Yang–Baxter / Braid Group `B₃` Relation -/

private theorem yang_baxter (B : BraidedMonCat.{u}) (X Y Z : B.toMon.Obj) :
    B.toMon.comp
      (B.toMon.tensorHom (B.braid Y Z) (B.toMon.id X))
      (castEq (B.toMon.tensor_assoc X Y Z).symm (B.toMon.tensor_assoc Y Z X).symm
        (B.toMon.comp
          (B.toMon.tensorHom (B.toMon.id Y) (B.braid X Z))
          (castEq (B.toMon.tensor_assoc X Y Z) (B.toMon.tensor_assoc Y X Z)
            (B.toMon.tensorHom (B.braid X Y) (B.toMon.id Z))))) =
    B.toMon.comp
      (castEq (B.toMon.tensor_assoc Z X Y).symm (B.toMon.tensor_assoc Z Y X).symm
        (B.toMon.tensorHom (B.toMon.id Z) (B.braid X Y)))
      (B.toMon.comp
        (B.toMon.tensorHom (B.braid X Z) (B.toMon.id Y))
        (castEq (B.toMon.tensor_assoc X Y Z).symm (B.toMon.tensor_assoc X Z Y).symm
          (B.toMon.tensorHom (B.toMon.id X) (B.braid Y Z)))) := by
  let M := B.toMon
  have hnat := B.braid_nat (M.id X) (B.braid Y Z)
  have h1 := congrArg (castEq (M.tensor_assoc X Y Z).symm rfl) hnat
  have hR : castEq (M.tensor_assoc X Y Z).symm rfl
      (M.comp (M.tensorHom (B.braid Y Z) (M.id X)) (B.braid X (M.tensorObj Y Z))) =
      M.comp
        (M.tensorHom (B.braid Y Z) (M.id X))
        (castEq (M.tensor_assoc X Y Z).symm (M.tensor_assoc Y Z X).symm
          (M.comp
            (M.tensorHom (M.id Y) (B.braid X Z))
            (castEq (M.tensor_assoc X Y Z) (M.tensor_assoc Y X Z)
              (M.tensorHom (B.braid X Y) (M.id Z))))) := by
    rw [← comp_castEq_right, B.hexagon1 X Y Z, castEq_trans]
  have hL : castEq (M.tensor_assoc X Y Z).symm rfl
      (M.comp (B.braid X (M.tensorObj Z Y)) (M.tensorHom (M.id X) (B.braid Y Z))) =
      M.comp
        (castEq (M.tensor_assoc Z X Y).symm (M.tensor_assoc Z Y X).symm
          (M.tensorHom (M.id Z) (B.braid X Y)))
        (M.comp
          (M.tensorHom (B.braid X Z) (M.id Y))
          (castEq (M.tensor_assoc X Y Z).symm (M.tensor_assoc X Z Y).symm
            (M.tensorHom (M.id X) (B.braid Y Z)))) := by
    rw [castEq_comp M (M.tensor_assoc X Y Z).symm (M.tensor_assoc X Z Y).symm rfl]
    rw [B.hexagon1 X Z Y, castEq_trans]
    rw [castEq_comp M _ (M.tensor_assoc Z X Y).symm _]
    rw [castEq_trans]
    rw [castEq_rfl]
    exact M.comp_assoc _ _ _
  exact hR.symm.trans (h1.symm.trans hL)

/-! ## Section 4: Braided Tensor Product of Algebras & Symmetric Closure -/

private theorem middleSwap_nat (B : BraidedMonCat.{u})
    {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : B.toMon.Obj}
    (f₁ : B.toMon.Hom X₁ X₁') (f₂ : B.toMon.Hom X₂ X₂')
    (g₁ : B.toMon.Hom Y₁ Y₁') (g₂ : B.toMon.Hom Y₂ Y₂') :
    B.toMon.comp (middleSwap B X₁' X₂' Y₁' Y₂')
      (B.toMon.tensorHom (B.toMon.tensorHom f₁ f₂) (B.toMon.tensorHom g₁ g₂)) =
    B.toMon.comp (B.toMon.tensorHom (B.toMon.tensorHom f₁ g₁) (B.toMon.tensorHom f₂ g₂))
      (middleSwap B X₁ X₂ Y₁ Y₂) := by
  let M := B.toMon
  apply castEq_inj (M.tensor_assoc X₁ X₂ (M.tensorObj Y₁ Y₂))
    (M.tensor_assoc X₁' Y₁' (M.tensorObj X₂' Y₂'))
  rw [castEq_comp M (M.tensor_assoc X₁ X₂ (M.tensorObj Y₁ Y₂))
    (M.tensor_assoc X₁' X₂' (M.tensorObj Y₁' Y₂'))
    (M.tensor_assoc X₁' Y₁' (M.tensorObj X₂' Y₂'))]
  rw [castEq_comp M (M.tensor_assoc X₁ X₂ (M.tensorObj Y₁ Y₂))
    (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂))
    (M.tensor_assoc X₁' Y₁' (M.tensorObj X₂' Y₂'))]
  simp only [middleSwap, castEq_trans, castEq_rfl]
  rw [M.tensorHom_assoc f₁ f₂ (M.tensorHom g₁ g₂)]
  rw [M.tensorHom_assoc f₁ g₁ (M.tensorHom f₂ g₂)]
  rw [← M.tensorHom_comp, ← M.tensorHom_comp, M.id_comp, M.comp_id]
  apply congrArg (M.tensorHom f₁)
  apply castEq_inj (M.tensor_assoc X₂ Y₁ Y₂).symm (M.tensor_assoc Y₁' X₂' Y₂').symm
  rw [castEq_comp M (M.tensor_assoc X₂ Y₁ Y₂).symm (M.tensor_assoc X₂' Y₁' Y₂').symm
    (M.tensor_assoc Y₁' X₂' Y₂').symm]
  rw [castEq_comp M (M.tensor_assoc X₂ Y₁ Y₂).symm (M.tensor_assoc Y₁ X₂ Y₂).symm
    (M.tensor_assoc Y₁' X₂' Y₂').symm]
  simp only [castEq_trans, castEq_rfl]
  rw [← eq_castEq_of_castEq_eq (M.tensorHom_assoc f₂ g₁ g₂)]
  rw [← eq_castEq_of_castEq_eq (M.tensorHom_assoc g₁ f₂ g₂)]
  rw [← M.tensorHom_comp, ← M.tensorHom_comp, M.id_comp, M.comp_id, B.braid_nat f₂ g₁]

private theorem middleSwap_unit_left (B : BraidedMonCat.{u}) (X Y : B.toMon.Obj) :
    castEq
      (congrArg (fun z => B.toMon.tensorObj z (B.toMon.tensorObj X Y)) (B.toMon.tensor_unit_left B.toMon.unit) |>.trans
        (B.toMon.tensor_unit_left (B.toMon.tensorObj X Y)))
      (congr2 B.toMon.tensorObj (B.toMon.tensor_unit_left X) (B.toMon.tensor_unit_left Y))
      (middleSwap B B.toMon.unit B.toMon.unit X Y) =
    B.toMon.id (B.toMon.tensorObj X Y) := by
  let M := B.toMon
  unfold middleSwap
  rw [castEq_trans]
  rw [← castEq_trans (M.tensor_unit_left (M.tensorObj M.unit (M.tensorObj X Y)))
    (M.tensor_unit_left (M.tensorObj X (M.tensorObj M.unit Y)))
    (M.tensor_unit_left (M.tensorObj X Y))
    (congrArg (M.tensorObj X) (M.tensor_unit_left Y))]
  rw [M.tensorHom_unit_left]
  rw [castEq_trans]
  have h1 := tensorHom_castEq_left M (M.tensor_unit_left X) (M.tensor_unit_right X)
    (B.braid M.unit X) (M.id Y)
  rw [braid_unit_left, M.tensorHom_id] at h1
  exact h1.symm

private theorem middleSwap_unit_right (B : BraidedMonCat.{u}) (X Y : B.toMon.Obj) :
    castEq
      (congrArg (B.toMon.tensorObj (B.toMon.tensorObj X Y)) (B.toMon.tensor_unit_left B.toMon.unit) |>.trans
        (B.toMon.tensor_unit_right (B.toMon.tensorObj X Y)))
      (congr2 B.toMon.tensorObj (B.toMon.tensor_unit_right X) (B.toMon.tensor_unit_right Y))
      (middleSwap B X Y B.toMon.unit B.toMon.unit) =
    B.toMon.id (B.toMon.tensorObj X Y) := by
  let M := B.toMon
  unfold middleSwap
  rw [castEq_trans]
  have hinner : castEq
      (M.tensor_assoc Y M.unit M.unit |>.trans
        (congrArg (M.tensorObj Y) (M.tensor_unit_left M.unit) |>.trans (M.tensor_unit_right Y)))
      (M.tensor_assoc M.unit Y M.unit |>.trans
        (M.tensor_unit_left (M.tensorObj Y M.unit) |>.trans (M.tensor_unit_right Y)))
      (M.tensorHom (B.braid Y M.unit) (M.id M.unit)) = M.id Y := by
    rw [← castEq_trans (M.tensor_unit_right (M.tensorObj Y M.unit))
      (M.tensor_unit_right (M.tensorObj M.unit Y))
      (M.tensor_unit_right Y) (M.tensor_unit_left Y)]
    rw [M.tensorHom_unit_right]
    exact braid_unit_right B Y
  have hten := tensorHom_castEq_right M
    (congrArg (M.tensorObj Y) (M.tensor_unit_left M.unit) |>.trans (M.tensor_unit_right Y))
    (M.tensor_unit_left (M.tensorObj Y M.unit) |>.trans (M.tensor_unit_right Y))
    (M.id X)
    (castEq (M.tensor_assoc Y M.unit M.unit) (M.tensor_assoc M.unit Y M.unit)
      (M.tensorHom (B.braid Y M.unit) (M.id M.unit)))
  rw [castEq_trans] at hten
  rw [hinner, M.tensorHom_id] at hten
  exact hten.symm

/-- Core 4-object braiding coherence on `(Y₁ ⊗ X₂) ⊗ (Y₂ ⊗ X₃) → (X₂ ⊗ X₃) ⊗ (Y₁ ⊗ Y₂)`. -/
private theorem braid_four_assoc (B : BraidedMonCat.{u}) (Y₁ X₂ Y₂ X₃ : B.toMon.Obj) :
    B.toMon.comp
      (castEq
        ((congrArg (B.toMon.tensorObj X₂) (B.toMon.tensor_assoc Y₁ Y₂ X₃)).trans
          (B.toMon.tensor_assoc X₂ Y₁ (B.toMon.tensorObj Y₂ X₃)).symm)
        (B.toMon.tensor_assoc X₂ X₃ (B.toMon.tensorObj Y₁ Y₂)).symm
        (B.toMon.tensorHom (B.toMon.id X₂) (B.braid (B.toMon.tensorObj Y₁ Y₂) X₃)))
      (B.toMon.tensorHom (B.braid Y₁ X₂) (B.toMon.id (B.toMon.tensorObj Y₂ X₃))) =
    B.toMon.comp
      (castEq
        ((congrArg (fun z => B.toMon.tensorObj z Y₂) (B.toMon.tensor_assoc Y₁ X₂ X₃).symm).trans
          (B.toMon.tensor_assoc (B.toMon.tensorObj Y₁ X₂) X₃ Y₂))
        (B.toMon.tensor_assoc (B.toMon.tensorObj X₂ X₃) Y₁ Y₂)
        (B.toMon.tensorHom (B.braid Y₁ (B.toMon.tensorObj X₂ X₃)) (B.toMon.id Y₂)))
      (B.toMon.tensorHom (B.toMon.id (B.toMon.tensorObj Y₁ X₂)) (B.braid Y₂ X₃)) := by
  let M := B.toMon
  let eMid : M.tensorObj X₂ (M.tensorObj (M.tensorObj Y₁ X₃) Y₂) =
      M.tensorObj (M.tensorObj X₂ Y₁) (M.tensorObj X₃ Y₂) :=
    (congrArg (M.tensorObj X₂) (M.tensor_assoc Y₁ X₃ Y₂)).trans
      (M.tensor_assoc X₂ Y₁ (M.tensorObj X₃ Y₂)).symm
  let eOut : M.tensorObj X₂ (M.tensorObj (M.tensorObj X₃ Y₁) Y₂) =
      M.tensorObj (M.tensorObj X₂ X₃) (M.tensorObj Y₁ Y₂) :=
    (congrArg (M.tensorObj X₂) (M.tensor_assoc X₃ Y₁ Y₂)).trans
      (M.tensor_assoc X₂ X₃ (M.tensorObj Y₁ Y₂)).symm
  have hLHS :
      M.comp
        (castEq
          ((congrArg (M.tensorObj X₂) (M.tensor_assoc Y₁ Y₂ X₃)).trans
            (M.tensor_assoc X₂ Y₁ (M.tensorObj Y₂ X₃)).symm)
          (M.tensor_assoc X₂ X₃ (M.tensorObj Y₁ Y₂)).symm
          (M.tensorHom (M.id X₂) (B.braid (M.tensorObj Y₁ Y₂) X₃)))
        (M.tensorHom (B.braid Y₁ X₂) (M.id (M.tensorObj Y₂ X₃))) =
      M.comp
        (castEq eMid eOut (M.tensorHom (M.id X₂) (M.tensorHom (B.braid Y₁ X₃) (M.id Y₂))))
        (M.tensorHom (B.braid Y₁ X₂) (B.braid Y₂ X₃)) := by
    rw [B.hexagon2 Y₁ Y₂ X₃]
    rw [tensorHom_castEq_right M rfl (M.tensor_assoc X₃ Y₁ Y₂), castEq_trans]
    rw [tensorHom_id_left_comp]
    rw [castEq_comp M _ eMid _]
    rw [M.comp_assoc]
    apply congrArg (M.comp _)
    have hbot :
        castEq
          ((congrArg (M.tensorObj X₂) (M.tensor_assoc Y₁ Y₂ X₃)).trans
            (M.tensor_assoc X₂ Y₁ (M.tensorObj Y₂ X₃)).symm)
          eMid
          (M.tensorHom (M.id X₂)
            (castEq (M.tensor_assoc Y₁ Y₂ X₃).symm (M.tensor_assoc Y₁ X₃ Y₂).symm
              (M.tensorHom (M.id Y₁) (B.braid Y₂ X₃)))) =
        M.tensorHom (M.id (M.tensorObj X₂ Y₁)) (B.braid Y₂ X₃) := by
      rw [tensorHom_castEq_right M (M.tensor_assoc Y₁ Y₂ X₃).symm (M.tensor_assoc Y₁ X₃ Y₂).symm]
      rw [castEq_trans, ← M.tensorHom_id X₂ Y₁]
      exact (eq_castEq_of_castEq_eq (M.tensorHom_assoc (M.id X₂) (M.id Y₁) (B.braid Y₂ X₃))).symm
    rw [hbot, tensorHom_interchange_rl]
  have hRHS :
      M.comp
        (castEq
          ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc Y₁ X₂ X₃).symm).trans
            (M.tensor_assoc (M.tensorObj Y₁ X₂) X₃ Y₂))
          (M.tensor_assoc (M.tensorObj X₂ X₃) Y₁ Y₂)
          (M.tensorHom (B.braid Y₁ (M.tensorObj X₂ X₃)) (M.id Y₂)))
        (M.tensorHom (M.id (M.tensorObj Y₁ X₂)) (B.braid Y₂ X₃)) =
      M.comp
        (castEq eMid eOut (M.tensorHom (M.id X₂) (M.tensorHom (B.braid Y₁ X₃) (M.id Y₂))))
        (M.tensorHom (B.braid Y₁ X₂) (B.braid Y₂ X₃)) := by
    rw [B.hexagon1 Y₁ X₂ X₃]
    rw [tensorHom_castEq_left M rfl (M.tensor_assoc X₂ X₃ Y₁).symm, castEq_trans]
    rw [tensorHom_id_right_comp]
    rw [castEq_comp M _
      ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc X₂ Y₁ X₃).symm).trans
        (M.tensor_assoc (M.tensorObj X₂ Y₁) X₃ Y₂)) _]
    rw [M.comp_assoc]
    have htop :
        castEq
          ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc X₂ Y₁ X₃).symm).trans
            (M.tensor_assoc (M.tensorObj X₂ Y₁) X₃ Y₂))
          ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc X₂ X₃ Y₁).symm).trans
            (M.tensor_assoc (M.tensorObj X₂ X₃) Y₁ Y₂))
          (M.tensorHom (M.tensorHom (M.id X₂) (B.braid Y₁ X₃)) (M.id Y₂)) =
        castEq eMid eOut (M.tensorHom (M.id X₂) (M.tensorHom (B.braid Y₁ X₃) (M.id Y₂))) := by
      rw [← M.tensorHom_assoc (M.id X₂) (B.braid Y₁ X₃) (M.id Y₂), castEq_trans]
    have hbot :
        castEq
          ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc Y₁ X₂ X₃).symm).trans
            (M.tensor_assoc (M.tensorObj Y₁ X₂) X₃ Y₂))
          ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc X₂ Y₁ X₃).symm).trans
            (M.tensor_assoc (M.tensorObj X₂ Y₁) X₃ Y₂))
          (M.tensorHom
            (castEq (M.tensor_assoc Y₁ X₂ X₃) (M.tensor_assoc X₂ Y₁ X₃)
              (M.tensorHom (B.braid Y₁ X₂) (M.id X₃)))
            (M.id Y₂)) =
        M.tensorHom (B.braid Y₁ X₂) (M.id (M.tensorObj X₃ Y₂)) := by
      rw [tensorHom_castEq_left M (M.tensor_assoc Y₁ X₂ X₃) (M.tensor_assoc X₂ Y₁ X₃)]
      rw [castEq_trans, ← M.tensorHom_id X₃ Y₂]
      exact M.tensorHom_assoc (B.braid Y₁ X₂) (M.id X₃) (M.id Y₂)
    rw [htop, hbot, tensorHom_interchange_lr]
  exact hLHS.trans hRHS.symm

private theorem middleSwap_assoc (B : BraidedMonCat.{u})
    (X₁ Y₁ X₂ Y₂ X₃ Y₃ : B.toMon.Obj) :
    B.toMon.comp
      (middleSwap B (B.toMon.tensorObj X₁ X₂) (B.toMon.tensorObj Y₁ Y₂) X₃ Y₃)
      (B.toMon.tensorHom (middleSwap B X₁ Y₁ X₂ Y₂) (B.toMon.id (B.toMon.tensorObj X₃ Y₃))) =
    castEq
      (B.toMon.tensor_assoc (B.toMon.tensorObj X₁ Y₁) (B.toMon.tensorObj X₂ Y₂) (B.toMon.tensorObj X₃ Y₃)).symm
      (congr2 B.toMon.tensorObj (B.toMon.tensor_assoc X₁ X₂ X₃).symm (B.toMon.tensor_assoc Y₁ Y₂ Y₃).symm)
      (B.toMon.comp
        (middleSwap B X₁ Y₁ (B.toMon.tensorObj X₂ X₃) (B.toMon.tensorObj Y₂ Y₃))
        (B.toMon.tensorHom (B.toMon.id (B.toMon.tensorObj X₁ Y₁)) (middleSwap B X₂ Y₂ X₃ Y₃))) := by
  let M := B.toMon
  let eSrc : M.tensorObj (M.tensorObj (M.tensorObj X₁ Y₁) (M.tensorObj X₂ Y₂)) (M.tensorObj X₃ Y₃) =
      M.tensorObj X₁ (M.tensorObj (M.tensorObj (M.tensorObj Y₁ X₂) (M.tensorObj Y₂ X₃)) Y₃) :=
    ((congrArg (fun z => M.tensorObj z (M.tensorObj X₃ Y₃)) (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂))).trans
      (M.tensor_assoc X₁ (M.tensorObj Y₁ (M.tensorObj X₂ Y₂)) (M.tensorObj X₃ Y₃))).trans
      (congrArg (M.tensorObj X₁)
        (((congrArg (fun z => M.tensorObj z (M.tensorObj X₃ Y₃)) (M.tensor_assoc Y₁ X₂ Y₂).symm).trans
          (M.tensor_assoc (M.tensorObj Y₁ X₂) Y₂ (M.tensorObj X₃ Y₃))).trans
          (congrArg (M.tensorObj (M.tensorObj Y₁ X₂)) (M.tensor_assoc Y₂ X₃ Y₃).symm) |>.trans
          (M.tensor_assoc (M.tensorObj Y₁ X₂) (M.tensorObj Y₂ X₃) Y₃).symm))
  let eTgt : M.tensorObj (M.tensorObj (M.tensorObj X₁ X₂) X₃) (M.tensorObj (M.tensorObj Y₁ Y₂) Y₃) =
      M.tensorObj X₁ (M.tensorObj (M.tensorObj (M.tensorObj X₂ X₃) (M.tensorObj Y₁ Y₂)) Y₃) :=
    ((congrArg (fun z => M.tensorObj z (M.tensorObj (M.tensorObj Y₁ Y₂) Y₃)) (M.tensor_assoc X₁ X₂ X₃)).trans
      (M.tensor_assoc X₁ (M.tensorObj X₂ X₃) (M.tensorObj (M.tensorObj Y₁ Y₂) Y₃))).trans
      (congrArg (M.tensorObj X₁) (M.tensor_assoc (M.tensorObj X₂ X₃) (M.tensorObj Y₁ Y₂) Y₃).symm)
  apply castEq_inj eSrc eTgt
  have hLHS :
      castEq eSrc eTgt
        (M.comp
          (middleSwap B (M.tensorObj X₁ X₂) (M.tensorObj Y₁ Y₂) X₃ Y₃)
          (M.tensorHom (middleSwap B X₁ Y₁ X₂ Y₂) (M.id (M.tensorObj X₃ Y₃)))) =
      M.tensorHom (M.id X₁)
        (M.tensorHom
          (M.comp
            (castEq
              ((congrArg (M.tensorObj X₂) (M.tensor_assoc Y₁ Y₂ X₃)).trans
                (M.tensor_assoc X₂ Y₁ (M.tensorObj Y₂ X₃)).symm)
              (M.tensor_assoc X₂ X₃ (M.tensorObj Y₁ Y₂)).symm
              (M.tensorHom (M.id X₂) (B.braid (M.tensorObj Y₁ Y₂) X₃)))
            (M.tensorHom (B.braid Y₁ X₂) (M.id (M.tensorObj Y₂ X₃))))
          (M.id Y₃)) := by
    let eMid : M.tensorObj (M.tensorObj (M.tensorObj X₁ X₂) (M.tensorObj Y₁ Y₂)) (M.tensorObj X₃ Y₃) =
        M.tensorObj X₁ (M.tensorObj (M.tensorObj (M.tensorObj X₂ Y₁) (M.tensorObj Y₂ X₃)) Y₃) :=
      ((congrArg (fun z => M.tensorObj z (M.tensorObj X₃ Y₃)) (M.tensor_assoc X₁ X₂ (M.tensorObj Y₁ Y₂))).trans
        (M.tensor_assoc X₁ (M.tensorObj X₂ (M.tensorObj Y₁ Y₂)) (M.tensorObj X₃ Y₃))).trans
        (congrArg (M.tensorObj X₁)
          (((congrArg (fun z => M.tensorObj z (M.tensorObj X₃ Y₃)) (M.tensor_assoc X₂ Y₁ Y₂).symm).trans
            (M.tensor_assoc (M.tensorObj X₂ Y₁) Y₂ (M.tensorObj X₃ Y₃))).trans
            (congrArg (M.tensorObj (M.tensorObj X₂ Y₁)) (M.tensor_assoc Y₂ X₃ Y₃).symm) |>.trans
            (M.tensor_assoc (M.tensorObj X₂ Y₁) (M.tensorObj Y₂ X₃) Y₃).symm))
    rw [castEq_comp M eSrc eMid eTgt]
    have hL1 : castEq eMid eTgt
        (middleSwap B (M.tensorObj X₁ X₂) (M.tensorObj Y₁ Y₂) X₃ Y₃) =
        M.tensorHom (M.id X₁)
          (M.tensorHom
            (castEq
              ((congrArg (M.tensorObj X₂) (M.tensor_assoc Y₁ Y₂ X₃)).trans
                (M.tensor_assoc X₂ Y₁ (M.tensorObj Y₂ X₃)).symm)
              (M.tensor_assoc X₂ X₃ (M.tensorObj Y₁ Y₂)).symm
              (M.tensorHom (M.id X₂) (B.braid (M.tensorObj Y₁ Y₂) X₃)))
            (M.id Y₃)) := by
      unfold middleSwap
      rw [castEq_trans]
      rw [tensorHom_castEq_left M
        ((congrArg (M.tensorObj X₂) (M.tensor_assoc Y₁ Y₂ X₃)).trans
          (M.tensor_assoc X₂ Y₁ (M.tensorObj Y₂ X₃)).symm)
        (M.tensor_assoc X₂ X₃ (M.tensorObj Y₁ Y₂)).symm]
      rw [tensorHom_castEq_right M _ _, tensorHom_castEq_right M _ _, castEq_trans]
      rw [← M.tensorHom_id X₁ X₂]
      have ha1 := M.tensorHom_assoc (M.id X₁) (M.id X₂)
        (M.tensorHom (B.braid (M.tensorObj Y₁ Y₂) X₃) (M.id Y₃))
      have ha2 := M.tensorHom_assoc (M.id X₂) (B.braid (M.tensorObj Y₁ Y₂) X₃) (M.id Y₃)
      rw [← ha2, tensorHom_castEq_right M _ _] at ha1
      rw [eq_castEq_of_castEq_eq ha1, castEq_trans, castEq_trans]
    have hL2 : castEq eSrc eMid
        (M.tensorHom (middleSwap B X₁ Y₁ X₂ Y₂) (M.id (M.tensorObj X₃ Y₃))) =
        M.tensorHom (M.id X₁)
          (M.tensorHom (M.tensorHom (B.braid Y₁ X₂) (M.id (M.tensorObj Y₂ X₃))) (M.id Y₃)) := by
      unfold middleSwap
      rw [tensorHom_castEq_left M _ _, castEq_trans]
      rw [← M.tensorHom_id X₃ Y₃, ← M.tensorHom_id Y₂ X₃]
      rw [← M.tensorHom_assoc (B.braid Y₁ X₂) (M.id Y₂) (M.id X₃)]
      rw [tensorHom_castEq_left M _ _]
      rw [tensorHom_castEq_right M _ _, tensorHom_castEq_left M _ _, castEq_trans]
      have ha2 := M.tensorHom_assoc (M.tensorHom (B.braid Y₁ X₂) (M.id Y₂)) (M.id X₃) (M.id Y₃)
      have ha1 := M.tensorHom_assoc (M.id X₁)
        (M.tensorHom (B.braid Y₁ X₂) (M.id Y₂))
        (M.tensorHom (M.id X₃) (M.id Y₃))
      rw [← ha2] at ha1
      rw [eq_castEq_of_castEq_eq ha1, castEq_trans]
      rw [tensorHom_castEq_right M _ _, castEq_trans]
      exact (tensorHom_castEq_right M _ _ _ _).symm
    rw [hL1, hL2, ← M.tensorHom_comp, ← M.tensorHom_comp, M.id_comp, M.id_comp]
  have hRHS :
      castEq eSrc eTgt
        (castEq
          (M.tensor_assoc (M.tensorObj X₁ Y₁) (M.tensorObj X₂ Y₂) (M.tensorObj X₃ Y₃)).symm
          (congr2 M.tensorObj (M.tensor_assoc X₁ X₂ X₃).symm (M.tensor_assoc Y₁ Y₂ Y₃).symm)
          (M.comp
            (middleSwap B X₁ Y₁ (M.tensorObj X₂ X₃) (M.tensorObj Y₂ Y₃))
            (M.tensorHom (M.id (M.tensorObj X₁ Y₁)) (middleSwap B X₂ Y₂ X₃ Y₃)))) =
      M.tensorHom (M.id X₁)
        (M.tensorHom
          (M.comp
            (castEq
              ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc Y₁ X₂ X₃).symm).trans
                (M.tensor_assoc (M.tensorObj Y₁ X₂) X₃ Y₂))
              (M.tensor_assoc (M.tensorObj X₂ X₃) Y₁ Y₂)
              (M.tensorHom (B.braid Y₁ (M.tensorObj X₂ X₃)) (M.id Y₂)))
            (M.tensorHom (M.id (M.tensorObj Y₁ X₂)) (B.braid Y₂ X₃)))
          (M.id Y₃)) := by
    let eMid : M.tensorObj (M.tensorObj X₁ Y₁) (M.tensorObj (M.tensorObj X₂ X₃) (M.tensorObj Y₂ Y₃)) =
        M.tensorObj X₁ (M.tensorObj (M.tensorObj (M.tensorObj Y₁ X₂) (M.tensorObj X₃ Y₂)) Y₃) :=
      (M.tensor_assoc X₁ Y₁ (M.tensorObj (M.tensorObj X₂ X₃) (M.tensorObj Y₂ Y₃))).trans
        (congrArg (M.tensorObj X₁)
          (((M.tensor_assoc Y₁ (M.tensorObj X₂ X₃) (M.tensorObj Y₂ Y₃)).symm.trans
            (congrArg (fun z => M.tensorObj z (M.tensorObj Y₂ Y₃)) (M.tensor_assoc Y₁ X₂ X₃).symm)).trans
            (M.tensor_assoc (M.tensorObj Y₁ X₂) X₃ (M.tensorObj Y₂ Y₃)) |>.trans
            (congrArg (M.tensorObj (M.tensorObj Y₁ X₂)) (M.tensor_assoc X₃ Y₂ Y₃).symm) |>.trans
            (M.tensor_assoc (M.tensorObj Y₁ X₂) (M.tensorObj X₃ Y₂) Y₃).symm))
    rw [castEq_trans]
    rw [castEq_comp M _ eMid _]
    have hR1 : castEq eMid
        ((congr2 M.tensorObj (M.tensor_assoc X₁ X₂ X₃).symm (M.tensor_assoc Y₁ Y₂ Y₃).symm).trans eTgt)
        (middleSwap B X₁ Y₁ (M.tensorObj X₂ X₃) (M.tensorObj Y₂ Y₃)) =
        M.tensorHom (M.id X₁)
          (M.tensorHom
            (castEq
              ((congrArg (fun z => M.tensorObj z Y₂) (M.tensor_assoc Y₁ X₂ X₃).symm).trans
                (M.tensor_assoc (M.tensorObj Y₁ X₂) X₃ Y₂))
              (M.tensor_assoc (M.tensorObj X₂ X₃) Y₁ Y₂)
              (M.tensorHom (B.braid Y₁ (M.tensorObj X₂ X₃)) (M.id Y₂)))
            (M.id Y₃)) := by
      unfold middleSwap
      rw [castEq_trans]
      rw [← M.tensorHom_id Y₂ Y₃]
      rw [tensorHom_castEq_left M _ _]
      rw [tensorHom_castEq_right M _ _]
      rw [← M.tensorHom_assoc (B.braid Y₁ (M.tensorObj X₂ X₃)) (M.id Y₂) (M.id Y₃)]
      rw [tensorHom_castEq_right M _ _, castEq_trans, castEq_trans]
      exact (tensorHom_castEq_right M _ _ _ _).symm
    have hR2 : castEq
        ((M.tensor_assoc (M.tensorObj X₁ Y₁) (M.tensorObj X₂ Y₂) (M.tensorObj X₃ Y₃)).symm.trans eSrc)
        eMid
        (M.tensorHom (M.id (M.tensorObj X₁ Y₁)) (middleSwap B X₂ Y₂ X₃ Y₃)) =
        M.tensorHom (M.id X₁)
          (M.tensorHom (M.tensorHom (M.id (M.tensorObj Y₁ X₂)) (B.braid Y₂ X₃)) (M.id Y₃)) := by
      unfold middleSwap
      rw [← M.tensorHom_id X₁ Y₁, ← M.tensorHom_id Y₁ X₂]
      rw [tensorHom_castEq_right M _ _, castEq_trans]
      rw [tensorHom_castEq_right M _ _, tensorHom_castEq_right M _ _, castEq_trans]
      have ha3 := M.tensorHom_assoc (M.tensorHom (M.id Y₁) (M.id X₂)) (B.braid Y₂ X₃) (M.id Y₃)
      have ha2 := M.tensorHom_assoc (M.id Y₁) (M.id X₂) (M.tensorHom (B.braid Y₂ X₃) (M.id Y₃))
      have ha1 := M.tensorHom_assoc (M.id X₁) (M.id Y₁)
        (M.tensorHom (M.id X₂) (M.tensorHom (B.braid Y₂ X₃) (M.id Y₃)))
      rw [← ha2, ← ha3, castEq_trans, tensorHom_castEq_right M _ _] at ha1
      have hres := (eq_castEq_of_castEq_eq ha1.symm).symm
      rw [castEq_trans] at hres
      exact hres
    rw [hR1, hR2, ← M.tensorHom_comp, ← M.tensorHom_comp, M.id_comp, M.id_comp]
  rw [hLHS, hRHS, braid_four_assoc]

/-- The braided tensor product `A₁ ⊗_β A₂` of two algebras in a braided monoidal category. -/
private def braidedTensorAlg (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    AlgObj B.toMon where
  car := B.toMon.tensorObj A₁.car A₂.car
  mul := braidedTensorMul B A₁ A₂
  eta := braidedTensorEta B A₁ A₂
  mul_assoc := by
    let M := B.toMon
    unfold braidedTensorMul
    rw [← M.id_comp (M.id (M.tensorObj A₁.car A₂.car)), M.tensorHom_comp]
    rw [← M.comp_assoc, M.comp_assoc (M.tensorHom A₁.mul A₂.mul)]
    rw [← M.tensorHom_id A₁.car A₂.car]
    rw [middleSwap_nat B A₁.mul A₂.mul (M.id A₁.car) (M.id A₂.car)]
    rw [← M.comp_assoc, ← M.tensorHom_comp]
    rw [A₁.mul_assoc, A₂.mul_assoc]
    rw [M.tensorHom_comp A₁.mul _ A₂.mul _]
    rw [tensorHom_castEq M (M.tensor_assoc A₁.car A₁.car A₁.car).symm rfl
      (M.tensor_assoc A₂.car A₂.car A₂.car).symm rfl]
    rw [M.comp_assoc (M.tensorHom A₁.mul A₂.mul), M.comp_assoc (M.tensorHom A₁.mul A₂.mul)]
    rw [M.comp_assoc (castEq _ rfl _)]
    rw [M.tensorHom_id A₁.car A₂.car]
    rw [middleSwap_assoc B A₁.car A₂.car A₁.car A₂.car A₁.car A₂.car]
    have hfold :
        M.comp
          (castEq (congr2 M.tensorObj (M.tensor_assoc A₁.car A₁.car A₁.car).symm
            (M.tensor_assoc A₂.car A₂.car A₂.car).symm) rfl
            (M.tensorHom (M.tensorHom (M.id A₁.car) A₁.mul) (M.tensorHom (M.id A₂.car) A₂.mul)))
          (castEq
            (M.tensor_assoc (M.tensorObj A₁.car A₂.car) (M.tensorObj A₁.car A₂.car)
              (M.tensorObj A₁.car A₂.car)).symm
            (congr2 M.tensorObj (M.tensor_assoc A₁.car A₁.car A₁.car).symm
              (M.tensor_assoc A₂.car A₂.car A₂.car).symm)
            (M.comp
              (middleSwap B A₁.car A₂.car (M.tensorObj A₁.car A₁.car) (M.tensorObj A₂.car A₂.car))
              (M.tensorHom (M.id (M.tensorObj A₁.car A₂.car))
                (middleSwap B A₁.car A₂.car A₁.car A₂.car)))) =
        castEq
          (M.tensor_assoc (M.tensorObj A₁.car A₂.car) (M.tensorObj A₁.car A₂.car)
            (M.tensorObj A₁.car A₂.car)).symm rfl
          (M.comp
            (M.tensorHom (M.tensorHom (M.id A₁.car) A₁.mul) (M.tensorHom (M.id A₂.car) A₂.mul))
            (M.comp
              (middleSwap B A₁.car A₂.car (M.tensorObj A₁.car A₁.car) (M.tensorObj A₂.car A₂.car))
              (M.tensorHom (M.id (M.tensorObj A₁.car A₂.car))
                (middleSwap B A₁.car A₂.car A₁.car A₂.car)))) := by
      exact (castEq_comp M _ _ rfl _ _).symm
    rw [hfold, comp_castEq_right, comp_castEq_right]
    apply congrArg (castEq _ rfl)
    rw [← M.comp_assoc (M.tensorHom (M.tensorHom (M.id A₁.car) A₁.mul) (M.tensorHom (M.id A₂.car) A₂.mul))]
    rw [← middleSwap_nat B (M.id A₁.car) (M.id A₂.car) A₁.mul A₂.mul]
    rw [M.comp_assoc (middleSwap B A₁.car A₂.car A₁.car A₂.car)]
    rw [M.tensorHom_id A₁.car A₂.car]
    rw [← M.tensorHom_comp (M.id (M.tensorObj A₁.car A₂.car)) (M.id (M.tensorObj A₁.car A₂.car))]
    rw [M.id_comp, M.comp_assoc]
  mul_unit_left := by
    let M := B.toMon
    unfold braidedTensorMul braidedTensorEta
    rw [← M.tensorHom_id A₁.car A₂.car]
    rw [tensorHom_castEq_left M (M.tensor_unit_left M.unit) rfl]
    rw [comp_castEq_right]
    rw [M.comp_assoc, middleSwap_nat B A₁.eta A₂.eta (M.id A₁.car) (M.id A₂.car)]
    rw [← M.comp_assoc, ← M.tensorHom_comp]
    rw [A₁.mul_unit_left, A₂.mul_unit_left]
    rw [tensorHom_castEq M (M.tensor_unit_left A₁.car).symm rfl (M.tensor_unit_left A₂.car).symm rfl]
    rw [M.tensorHom_id A₁.car A₂.car]
    have hcomp := castEq_comp M
      ((congrArg (fun z => M.tensorObj z (M.tensorObj A₁.car A₂.car)) (M.tensor_unit_left M.unit)).trans
        (M.tensor_unit_left (M.tensorObj A₁.car A₂.car)))
      (congr2 M.tensorObj (M.tensor_unit_left A₁.car) (M.tensor_unit_left A₂.car))
      rfl
      (castEq (congr2 M.tensorObj (M.tensor_unit_left A₁.car).symm (M.tensor_unit_left A₂.car).symm) rfl
        (M.id (M.tensorObj A₁.car A₂.car)))
      (middleSwap B M.unit M.unit A₁.car A₂.car)
    rw [castEq_trans, castEq_rfl, middleSwap_unit_left, M.id_comp] at hcomp
    have h3 := congrArg (castEq (M.tensor_unit_left (M.tensorObj A₁.car A₂.car)).symm rfl) hcomp
    rw [castEq_trans] at h3
    exact h3
  mul_unit_right := by
    let M := B.toMon
    unfold braidedTensorMul braidedTensorEta
    rw [← M.tensorHom_id A₁.car A₂.car]
    rw [tensorHom_castEq_right M (M.tensor_unit_left M.unit) rfl]
    rw [comp_castEq_right]
    rw [M.comp_assoc, middleSwap_nat B (M.id A₁.car) (M.id A₂.car) A₁.eta A₂.eta]
    rw [← M.comp_assoc, ← M.tensorHom_comp]
    rw [A₁.mul_unit_right, A₂.mul_unit_right]
    rw [tensorHom_castEq M (M.tensor_unit_right A₁.car).symm rfl (M.tensor_unit_right A₂.car).symm rfl]
    rw [M.tensorHom_id A₁.car A₂.car]
    have hcomp := castEq_comp M
      ((congrArg (M.tensorObj (M.tensorObj A₁.car A₂.car)) (M.tensor_unit_left M.unit)).trans
        (M.tensor_unit_right (M.tensorObj A₁.car A₂.car)))
      (congr2 M.tensorObj (M.tensor_unit_right A₁.car) (M.tensor_unit_right A₂.car))
      rfl
      (castEq (congr2 M.tensorObj (M.tensor_unit_right A₁.car).symm (M.tensor_unit_right A₂.car).symm) rfl
        (M.id (M.tensorObj A₁.car A₂.car)))
      (middleSwap B A₁.car A₂.car M.unit M.unit)
    rw [castEq_trans, castEq_rfl, middleSwap_unit_right, M.id_comp] at hcomp
    have h3 := congrArg (castEq (M.tensor_unit_right (M.tensorObj A₁.car A₂.car)).symm rfl) hcomp
    rw [castEq_trans] at h3
    exact h3

private theorem middleSwap_unit_mid_l (B : BraidedMonCat.{u}) (X Y : B.toMon.Obj) :
    castEq
      (congr2 B.toMon.tensorObj (B.toMon.tensor_unit_right X) (B.toMon.tensor_unit_right Y))
      ((congrArg (B.toMon.tensorObj (B.toMon.tensorObj X Y)) (B.toMon.tensor_unit_left B.toMon.unit)).trans
        (B.toMon.tensor_unit_right (B.toMon.tensorObj X Y)))
      (middleSwap B X B.toMon.unit Y B.toMon.unit) =
    B.toMon.id (B.toMon.tensorObj X Y) := by
  let M := B.toMon
  unfold middleSwap
  rw [castEq_trans]
  have hinner : castEq
      (M.tensor_assoc M.unit Y M.unit |>.trans
        (M.tensor_unit_left (M.tensorObj Y M.unit) |>.trans (M.tensor_unit_right Y)))
      (M.tensor_assoc Y M.unit M.unit |>.trans
        (congrArg (M.tensorObj Y) (M.tensor_unit_left M.unit) |>.trans (M.tensor_unit_right Y)))
      (M.tensorHom (B.braid M.unit Y) (M.id M.unit)) = M.id Y := by
    rw [← castEq_trans (M.tensor_unit_right (M.tensorObj M.unit Y))
      (M.tensor_unit_right (M.tensorObj Y M.unit))
      (M.tensor_unit_left Y) (M.tensor_unit_right Y)]
    rw [M.tensorHom_unit_right]
    exact braid_unit_left B Y
  have hten := tensorHom_castEq_right M
    (M.tensor_unit_left (M.tensorObj Y M.unit) |>.trans (M.tensor_unit_right Y))
    (congrArg (M.tensorObj Y) (M.tensor_unit_left M.unit) |>.trans (M.tensor_unit_right Y))
    (M.id X)
    (castEq (M.tensor_assoc M.unit Y M.unit) (M.tensor_assoc Y M.unit M.unit)
      (M.tensorHom (B.braid M.unit Y) (M.id M.unit)))
  rw [castEq_trans] at hten
  rw [hinner, M.tensorHom_id] at hten
  exact hten.symm

private theorem middleSwap_unit_mid_r (B : BraidedMonCat.{u}) (X Y : B.toMon.Obj) :
    castEq
      (congr2 B.toMon.tensorObj (B.toMon.tensor_unit_left X) (B.toMon.tensor_unit_left Y))
      ((congrArg (fun z => B.toMon.tensorObj z (B.toMon.tensorObj X Y)) (B.toMon.tensor_unit_left B.toMon.unit)).trans
        (B.toMon.tensor_unit_left (B.toMon.tensorObj X Y)))
      (middleSwap B B.toMon.unit X B.toMon.unit Y) =
    B.toMon.id (B.toMon.tensorObj X Y) := by
  let M := B.toMon
  unfold middleSwap
  rw [castEq_trans]
  rw [← castEq_trans (M.tensor_unit_left (M.tensorObj X (M.tensorObj M.unit Y)))
    (M.tensor_unit_left (M.tensorObj M.unit (M.tensorObj X Y)))
    (congrArg (M.tensorObj X) (M.tensor_unit_left Y))
    (M.tensor_unit_left (M.tensorObj X Y))]
  rw [M.tensorHom_unit_left]
  rw [castEq_trans]
  have h1 := tensorHom_castEq_left M (M.tensor_unit_right X) (M.tensor_unit_left X)
    (B.braid X M.unit) (M.id Y)
  rw [braid_unit_right, M.tensorHom_id] at h1
  exact h1.symm

private theorem alg_mul_eta_eta {M : StrictMonCat.{u}} (A : AlgObj M) :
    M.comp A.mul (M.tensorHom A.eta A.eta) =
      castEq (M.tensor_unit_left M.unit).symm rfl A.eta := by
  rw [← tensorHom_interchange_lr M A.eta A.eta]
  rw [← M.comp_assoc, A.mul_unit_left]
  have h1 := castEq_comp M (M.tensor_unit_left M.unit) (M.tensor_unit_left A.car) rfl
    (castEq (M.tensor_unit_left A.car).symm rfl (M.id A.car))
    (M.tensorHom (M.id M.unit) A.eta)
  rw [castEq_trans, castEq_rfl, M.tensorHom_unit_left, M.id_comp] at h1
  exact eq_castEq_of_castEq_eq h1

private def braidedInlHom (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    AlgHom A₁ (braidedTensorAlg B A₁ A₂) where
  hom := braidedInl B A₁ A₂
  map_mul := by
    let M := B.toMon
    unfold braidedTensorAlg braidedTensorMul braidedInl
    simp only
    rw [tensorHom_castEq M (M.tensor_unit_right A₁.car) rfl (M.tensor_unit_right A₁.car) rfl]
    rw [comp_castEq_right]
    rw [M.comp_assoc, middleSwap_nat B (M.id A₁.car) A₂.eta (M.id A₁.car) A₂.eta]
    rw [← M.comp_assoc, ← M.tensorHom_comp]
    rw [M.tensorHom_id A₁.car A₁.car, M.comp_id, alg_mul_eta_eta A₂]
    rw [tensorHom_castEq_right M (M.tensor_unit_left M.unit).symm rfl]
    have hL : M.comp (castEq (M.tensor_unit_right A₁.car) rfl (M.tensorHom (M.id A₁.car) A₂.eta)) A₁.mul =
        castEq (M.tensor_unit_right (M.tensorObj A₁.car A₁.car)) rfl (M.tensorHom A₁.mul A₂.eta) := by
      have h1 : M.comp (M.tensorHom (M.id A₁.car) A₂.eta) (M.tensorHom A₁.mul (M.id M.unit)) =
          M.tensorHom A₁.mul A₂.eta := by
        rw [← M.tensorHom_comp, M.id_comp, M.comp_id]
      have h2 := congrArg (castEq (M.tensor_unit_right (M.tensorObj A₁.car A₁.car)) rfl) h1
      rw [castEq_comp M (M.tensor_unit_right (M.tensorObj A₁.car A₁.car))
        (M.tensor_unit_right A₁.car) rfl] at h2
      rw [M.tensorHom_unit_right] at h2
      exact h2
    rw [hL]
    have hcomp := castEq_comp M
      (congr2 M.tensorObj (M.tensor_unit_right A₁.car) (M.tensor_unit_right A₁.car))
      ((congrArg (M.tensorObj (M.tensorObj A₁.car A₁.car)) (M.tensor_unit_left M.unit)).trans
        (M.tensor_unit_right (M.tensorObj A₁.car A₁.car)))
      rfl
      (castEq (congrArg (M.tensorObj (M.tensorObj A₁.car A₁.car)) (M.tensor_unit_left M.unit).symm) rfl
        (M.tensorHom A₁.mul A₂.eta))
      (middleSwap B A₁.car M.unit A₁.car M.unit)
    rw [castEq_trans, middleSwap_unit_mid_l, M.comp_id] at hcomp
    exact hcomp.symm
  map_eta := by
    let M := B.toMon
    unfold braidedTensorAlg braidedTensorEta braidedInl
    simp only
    have h1 : M.comp (M.tensorHom (M.id A₁.car) A₂.eta) (M.tensorHom A₁.eta (M.id M.unit)) =
        M.tensorHom A₁.eta A₂.eta := by
      rw [← M.tensorHom_comp, M.id_comp, M.comp_id]
    have h2 := congrArg (castEq (M.tensor_unit_left M.unit) rfl) h1
    rw [castEq_comp M (M.tensor_unit_left M.unit) (M.tensor_unit_right A₁.car) rfl] at h2
    have h3 : castEq (M.tensor_unit_left M.unit) (M.tensor_unit_right A₁.car)
        (M.tensorHom A₁.eta (M.id M.unit)) = A₁.eta := M.tensorHom_unit_right A₁.eta
    rw [h3] at h2
    exact h2

private def braidedInrHom (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    AlgHom A₂ (braidedTensorAlg B A₁ A₂) where
  hom := braidedInr B A₁ A₂
  map_mul := by
    let M := B.toMon
    unfold braidedTensorAlg braidedTensorMul braidedInr
    simp only
    rw [tensorHom_castEq M (M.tensor_unit_left A₂.car) rfl (M.tensor_unit_left A₂.car) rfl]
    rw [comp_castEq_right]
    rw [M.comp_assoc, middleSwap_nat B A₁.eta (M.id A₂.car) A₁.eta (M.id A₂.car)]
    rw [← M.comp_assoc, ← M.tensorHom_comp]
    rw [M.tensorHom_id A₂.car A₂.car, M.comp_id, alg_mul_eta_eta A₁]
    rw [tensorHom_castEq_left M (M.tensor_unit_left M.unit).symm rfl]
    have hL : M.comp (castEq (M.tensor_unit_left A₂.car) rfl (M.tensorHom A₁.eta (M.id A₂.car))) A₂.mul =
        castEq (M.tensor_unit_left (M.tensorObj A₂.car A₂.car)) rfl (M.tensorHom A₁.eta A₂.mul) := by
      have h1 : M.comp (M.tensorHom A₁.eta (M.id A₂.car)) (M.tensorHom (M.id M.unit) A₂.mul) =
          M.tensorHom A₁.eta A₂.mul := by
        rw [← M.tensorHom_comp, M.comp_id, M.id_comp]
      have h2 := congrArg (castEq (M.tensor_unit_left (M.tensorObj A₂.car A₂.car)) rfl) h1
      rw [castEq_comp M (M.tensor_unit_left (M.tensorObj A₂.car A₂.car))
        (M.tensor_unit_left A₂.car) rfl] at h2
      rw [M.tensorHom_unit_left] at h2
      exact h2
    rw [hL]
    have hcomp := castEq_comp M
      (congr2 M.tensorObj (M.tensor_unit_left A₂.car) (M.tensor_unit_left A₂.car))
      ((congrArg (fun z => M.tensorObj z (M.tensorObj A₂.car A₂.car)) (M.tensor_unit_left M.unit)).trans
        (M.tensor_unit_left (M.tensorObj A₂.car A₂.car)))
      rfl
      (castEq (congrArg (fun z => M.tensorObj z (M.tensorObj A₂.car A₂.car)) (M.tensor_unit_left M.unit).symm) rfl
        (M.tensorHom A₁.eta A₂.mul))
      (middleSwap B M.unit A₂.car M.unit A₂.car)
    rw [castEq_trans, middleSwap_unit_mid_r, M.comp_id] at hcomp
    exact hcomp.symm
  map_eta := by
    let M := B.toMon
    unfold braidedTensorAlg braidedTensorEta braidedInr
    simp only
    have h1 : M.comp (M.tensorHom A₁.eta (M.id A₂.car)) (M.tensorHom (M.id M.unit) A₂.eta) =
        M.tensorHom A₁.eta A₂.eta := by
      rw [← M.tensorHom_comp, M.comp_id, M.id_comp]
    have h2 := congrArg (castEq (M.tensor_unit_left M.unit) rfl) h1
    rw [castEq_comp M (M.tensor_unit_left M.unit) (M.tensor_unit_left A₂.car) rfl] at h2
    rw [M.tensorHom_unit_left] at h2
    exact h2

private theorem braidedTensor_inl_inr (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    B.toMon.comp (braidedTensorMul B A₁ A₂)
      (B.toMon.tensorHom (braidedInl B A₁ A₂) (braidedInr B A₁ A₂)) =
    B.toMon.id (B.toMon.tensorObj A₁.car A₂.car) := by
  let M := B.toMon
  unfold braidedTensorMul braidedInl braidedInr
  rw [tensorHom_castEq M (M.tensor_unit_right A₁.car) rfl (M.tensor_unit_left A₂.car) rfl]
  rw [comp_castEq_right]
  rw [M.comp_assoc, middleSwap_nat B (M.id A₁.car) A₂.eta A₁.eta (M.id A₂.car)]
  rw [← M.comp_assoc, ← M.tensorHom_comp]
  rw [A₁.mul_unit_right, A₂.mul_unit_left]
  rw [tensorHom_castEq M (M.tensor_unit_right A₁.car).symm rfl (M.tensor_unit_left A₂.car).symm rfl]
  rw [M.tensorHom_id A₁.car A₂.car]
  have hms : castEq
      (congr2 M.tensorObj (M.tensor_unit_right A₁.car) (M.tensor_unit_left A₂.car))
      (congr2 M.tensorObj (M.tensor_unit_right A₁.car) (M.tensor_unit_left A₂.car))
      (middleSwap B A₁.car M.unit M.unit A₂.car) = M.id (M.tensorObj A₁.car A₂.car) := by
    unfold middleSwap
    rw [castEq_trans]
    have hinner : castEq
        (M.tensor_assoc M.unit M.unit A₂.car |>.trans
          (M.tensor_unit_left (M.tensorObj M.unit A₂.car) |>.trans (M.tensor_unit_left A₂.car)))
        (M.tensor_assoc M.unit M.unit A₂.car |>.trans
          (M.tensor_unit_left (M.tensorObj M.unit A₂.car) |>.trans (M.tensor_unit_left A₂.car)))
        (M.tensorHom (B.braid M.unit M.unit) (M.id A₂.car)) = M.id A₂.car := by
      have h1 := tensorHom_castEq_left M (M.tensor_unit_left M.unit) (M.tensor_unit_right M.unit)
        (B.braid M.unit M.unit) (M.id A₂.car)
      rw [braid_unit_left, M.tensorHom_id] at h1
      rw [← castEq_trans (congrArg (fun z => M.tensorObj z A₂.car) (M.tensor_unit_left M.unit))
        (congrArg (fun z => M.tensorObj z A₂.car) (M.tensor_unit_right M.unit))
        (M.tensor_unit_left A₂.car) (M.tensor_unit_left A₂.car)]
      rw [← h1, castEq_id]
    have hten := tensorHom_castEq_right M
      (M.tensor_unit_left (M.tensorObj M.unit A₂.car) |>.trans (M.tensor_unit_left A₂.car))
      (M.tensor_unit_left (M.tensorObj M.unit A₂.car) |>.trans (M.tensor_unit_left A₂.car))
      (M.id A₁.car)
      (castEq (M.tensor_assoc M.unit M.unit A₂.car) (M.tensor_assoc M.unit M.unit A₂.car)
        (M.tensorHom (B.braid M.unit M.unit) (M.id A₂.car)))
    rw [castEq_trans] at hten
    rw [hinner, M.tensorHom_id] at hten
    exact hten.symm
  have hcomp := castEq_comp M
    (congr2 M.tensorObj (M.tensor_unit_right A₁.car) (M.tensor_unit_left A₂.car))
    (congr2 M.tensorObj (M.tensor_unit_right A₁.car) (M.tensor_unit_left A₂.car))
    rfl
    (castEq (congr2 M.tensorObj (M.tensor_unit_right A₁.car).symm (M.tensor_unit_left A₂.car).symm) rfl
      (M.id (M.tensorObj A₁.car A₂.car)))
    (middleSwap B A₁.car M.unit M.unit A₂.car)
  rw [castEq_trans, castEq_rfl, hms, M.id_comp] at hcomp
  exact hcomp

private theorem braidedTensor_inr_inl (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    B.toMon.comp (braidedTensorMul B A₁ A₂)
      (B.toMon.tensorHom (braidedInr B A₁ A₂) (braidedInl B A₁ A₂)) =
    B.braid A₂.car A₁.car := by
  let M := B.toMon
  unfold braidedTensorMul braidedInl braidedInr
  rw [tensorHom_castEq M (M.tensor_unit_left A₂.car) rfl (M.tensor_unit_right A₁.car) rfl]
  rw [comp_castEq_right]
  rw [M.comp_assoc, middleSwap_nat B A₁.eta (M.id A₂.car) (M.id A₁.car) A₂.eta]
  rw [← M.comp_assoc, ← M.tensorHom_comp]
  rw [A₁.mul_unit_left, A₂.mul_unit_right]
  rw [tensorHom_castEq M (M.tensor_unit_left A₁.car).symm rfl (M.tensor_unit_right A₂.car).symm rfl]
  rw [M.tensorHom_id A₁.car A₂.car]
  have hms : castEq
      (congr2 M.tensorObj (M.tensor_unit_left A₂.car) (M.tensor_unit_right A₁.car))
      (congr2 M.tensorObj (M.tensor_unit_left A₁.car) (M.tensor_unit_right A₂.car))
      (middleSwap B M.unit A₂.car A₁.car M.unit) = B.braid A₂.car A₁.car := by
    unfold middleSwap
    rw [castEq_trans]
    rw [← castEq_trans
      (M.tensor_unit_left (M.tensorObj A₂.car (M.tensorObj A₁.car M.unit)))
      (M.tensor_unit_left (M.tensorObj A₁.car (M.tensorObj A₂.car M.unit)))
      (congrArg (M.tensorObj A₂.car) (M.tensor_unit_right A₁.car))
      (congrArg (M.tensorObj A₁.car) (M.tensor_unit_right A₂.car))]
    rw [M.tensorHom_unit_left, castEq_trans]
    exact M.tensorHom_unit_right (B.braid A₂.car A₁.car)
  have hcomp := castEq_comp M
    (congr2 M.tensorObj (M.tensor_unit_left A₂.car) (M.tensor_unit_right A₁.car))
    (congr2 M.tensorObj (M.tensor_unit_left A₁.car) (M.tensor_unit_right A₂.car))
    rfl
    (castEq (congr2 M.tensorObj (M.tensor_unit_left A₁.car).symm (M.tensor_unit_right A₂.car).symm) rfl
      (M.id (M.tensorObj A₁.car A₂.car)))
    (middleSwap B M.unit A₂.car A₁.car M.unit)
  rw [castEq_trans, castEq_rfl, hms, M.id_comp] at hcomp
  exact hcomp

private theorem braid_tensor_tensor (B : BraidedMonCat.{u}) (X₁ X₂ Y₁ Y₂ : B.toMon.Obj) :
    B.braid (B.toMon.tensorObj X₁ X₂) (B.toMon.tensorObj Y₁ Y₂) =
      B.toMon.comp (middleSwap B Y₁ X₁ Y₂ X₂)
        (B.toMon.comp
          (B.toMon.tensorHom (B.braid X₁ Y₁) (B.braid X₂ Y₂))
          (middleSwap B X₁ X₂ Y₁ Y₂)) := by
  let M := B.toMon
  rw [B.hexagon2 X₁ X₂ (M.tensorObj Y₁ Y₂)]
  rw [B.hexagon1 X₁ Y₁ Y₂, B.hexagon1 X₂ Y₁ Y₂]
  rw [tensorHom_castEq_left M rfl (M.tensor_assoc Y₁ Y₂ X₁).symm]
  rw [tensorHom_castEq_right M rfl (M.tensor_assoc Y₁ Y₂ X₂).symm]
  rw [castEq_trans]
  rw [castEq_comp M rfl
    (congrArg (fun z => M.tensorObj z X₂) (M.tensor_assoc X₁ Y₁ Y₂).symm)
    (M.tensor_assoc (M.tensorObj Y₁ Y₂) X₁ X₂)]
  rw [castEq_trans, castEq_trans]
  rw [tensorHom_id_right_comp, tensorHom_id_left_comp]
  rw [castEq_comp M _
    ((congrArg (fun z => M.tensorObj z X₂) (M.tensor_assoc Y₁ X₁ Y₂).symm).trans
      (M.tensor_assoc (M.tensorObj Y₁ X₁) Y₂ X₂)) _]
  rw [castEq_comp M _ (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂)).symm _]
  have hL4 : castEq
      ((congrArg (fun z => M.tensorObj z X₂) (M.tensor_assoc Y₁ X₁ Y₂).symm).trans
        (M.tensor_assoc (M.tensorObj Y₁ X₁) Y₂ X₂))
      ((congrArg (fun z => M.tensorObj z X₂) (M.tensor_assoc Y₁ Y₂ X₁).symm).trans
        (M.tensor_assoc (M.tensorObj Y₁ Y₂) X₁ X₂))
      (M.tensorHom (M.tensorHom (M.id Y₁) (B.braid X₁ Y₂)) (M.id X₂)) =
      middleSwap B Y₁ X₁ Y₂ X₂ := by
    unfold middleSwap
    rw [tensorHom_castEq_right M (M.tensor_assoc X₁ Y₂ X₂) (M.tensor_assoc Y₂ X₁ X₂)]
    rw [castEq_trans]
    rw [← M.tensorHom_assoc (M.id Y₁) (B.braid X₁ Y₂) (M.id X₂), castEq_trans]
  have hL1 : castEq
      (M.tensor_assoc X₁ X₂ (M.tensorObj Y₁ Y₂)).symm
      (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂)).symm
      (M.tensorHom (M.id X₁)
        (castEq (M.tensor_assoc X₂ Y₁ Y₂) (M.tensor_assoc Y₁ X₂ Y₂)
          (M.tensorHom (B.braid X₂ Y₁) (M.id Y₂)))) =
      middleSwap B X₁ X₂ Y₁ Y₂ := rfl
  rw [hL4, hL1, M.comp_assoc (middleSwap B Y₁ X₁ Y₂ X₂)]
  apply congrArg (M.comp (middleSwap B Y₁ X₁ Y₂ X₂))
  rw [← M.comp_assoc]
  apply congrArg (fun f => M.comp f (middleSwap B X₁ X₂ Y₁ Y₂))
  have h3 : castEq
      (congrArg (fun z => M.tensorObj z X₂) (M.tensor_assoc X₁ Y₁ Y₂).symm)
      ((congrArg (fun z => M.tensorObj z X₂) (M.tensor_assoc Y₁ X₁ Y₂).symm).trans
        (M.tensor_assoc (M.tensorObj Y₁ X₁) Y₂ X₂))
      (M.tensorHom
        (castEq (M.tensor_assoc X₁ Y₁ Y₂) (M.tensor_assoc Y₁ X₁ Y₂)
          (M.tensorHom (B.braid X₁ Y₁) (M.id Y₂)))
        (M.id X₂)) =
      castEq
        (M.tensor_assoc (M.tensorObj X₁ Y₁) Y₂ X₂).symm
        rfl
        (M.tensorHom (B.braid X₁ Y₁) (M.id (M.tensorObj Y₂ X₂))) := by
    rw [tensorHom_castEq_left M (M.tensor_assoc X₁ Y₁ Y₂) (M.tensor_assoc Y₁ X₁ Y₂)]
    rw [castEq_trans, ← M.tensorHom_id Y₂ X₂]
    rw [← M.tensorHom_assoc (B.braid X₁ Y₁) (M.id Y₂) (M.id X₂), castEq_trans]
  have h2 : castEq
      (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂)).symm
      ((M.tensor_assoc X₁ Y₁ (M.tensorObj Y₂ X₂)).symm.trans
        (M.tensor_assoc (M.tensorObj X₁ Y₁) Y₂ X₂).symm)
      (M.tensorHom (M.id X₁) (M.tensorHom (M.id Y₁) (B.braid X₂ Y₂))) =
      castEq
        rfl
        (M.tensor_assoc (M.tensorObj X₁ Y₁) Y₂ X₂).symm
        (M.tensorHom (M.id (M.tensorObj X₁ Y₁)) (B.braid X₂ Y₂)) := by
    rw [← M.tensorHom_id X₁ Y₁]
    rw [← M.tensorHom_assoc (M.id X₁) (M.id Y₁) (B.braid X₂ Y₂), castEq_trans]
  rw [h3, h2]
  have hc1 := castEq_comp M
    rfl
    (M.tensor_assoc (M.tensorObj X₁ Y₁) Y₂ X₂).symm
    rfl
    (M.tensorHom (B.braid X₁ Y₁) (M.id (M.tensorObj Y₂ X₂)))
    (M.tensorHom (M.id (M.tensorObj X₁ Y₁)) (B.braid X₂ Y₂))
  rw [castEq_rfl, tensorHom_interchange_lr] at hc1
  exact hc1.symm

private theorem middleSwap_symm_cancel (B : BraidedMonCat.{u}) (hS : IsSymmetric B)
    (X₁ X₂ Y₁ Y₂ : B.toMon.Obj) :
    B.toMon.comp (middleSwap B X₁ X₂ Y₁ Y₂) (middleSwap B X₁ Y₁ X₂ Y₂) =
      B.toMon.id (B.toMon.tensorObj (B.toMon.tensorObj X₁ Y₁) (B.toMon.tensorObj X₂ Y₂)) := by
  let M := B.toMon
  apply castEq_inj (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂))
    (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂))
  rw [castEq_comp M (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂))
    (M.tensor_assoc X₁ X₂ (M.tensorObj Y₁ Y₂))
    (M.tensor_assoc X₁ Y₁ (M.tensorObj X₂ Y₂))]
  simp only [middleSwap, castEq_trans, castEq_rfl]
  rw [← M.tensorHom_comp, M.id_comp, castEq_id]
  rw [← M.tensorHom_id X₁ (M.tensorObj Y₁ (M.tensorObj X₂ Y₂))]
  apply congrArg (M.tensorHom (M.id X₁))
  apply castEq_inj (M.tensor_assoc Y₁ X₂ Y₂).symm (M.tensor_assoc Y₁ X₂ Y₂).symm
  rw [castEq_comp M (M.tensor_assoc Y₁ X₂ Y₂).symm (M.tensor_assoc X₂ Y₁ Y₂).symm
    (M.tensor_assoc Y₁ X₂ Y₂).symm]
  simp only [castEq_trans, castEq_rfl]
  rw [← M.tensorHom_comp, M.id_comp, hS Y₁ X₂, M.tensorHom_id, castEq_id]

private theorem braidedTensor_isBraidedComm (B : BraidedMonCat.{u})
    (A₁ A₂ : AlgObj B.toMon)
    (hS : IsSymmetric B) (hC₁ : IsBraidedComm A₁) (hC₂ : IsBraidedComm A₂) :
    IsBraidedComm (braidedTensorAlg B A₁ A₂) := by
  let M := B.toMon
  unfold IsBraidedComm braidedTensorAlg braidedTensorMul
  simp only
  rw [braid_tensor_tensor B A₁.car A₂.car A₁.car A₂.car]
  rw [M.comp_assoc (M.tensorHom A₁.mul A₂.mul)]
  rw [← M.comp_assoc (middleSwap B A₁.car A₂.car A₁.car A₂.car)]
  rw [middleSwap_symm_cancel B hS A₁.car A₂.car A₁.car A₂.car]
  rw [M.id_comp]
  rw [← M.comp_assoc (M.tensorHom A₁.mul A₂.mul), ← M.tensorHom_comp]
  rw [hC₁, hC₂]

/-! ## Section 5: Concrete Non-Symmetric and Symmetric Witnesses -/

/-- Multiplication in the ring of Gaussian integers `ℤ[i]`. -/
private def gMul (z w : Int × Int) : Int × Int :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private theorem gMul_one_left (z : Int × Int) : gMul (1, 0) z = z := by
  cases z with | mk a b => simp only [gMul, Prod.mk.injEq]; constructor <;> omega

private theorem gMul_one_right (z : Int × Int) : gMul z (1, 0) = z := by
  cases z with | mk a b => simp only [gMul, Prod.mk.injEq]; constructor <;> omega

private theorem gMul_comm (z w : Int × Int) : gMul z w = gMul w z := by
  cases z with | mk a b =>
  cases w with | mk c d =>
  simp only [gMul, Prod.mk.injEq]
  constructor
  · rw [Int.mul_comm a c, Int.mul_comm b d]
  · rw [Int.mul_comm a d, Int.mul_comm b c, Int.add_comm]

private theorem gMul_assoc (z w u : Int × Int) : gMul (gMul z w) u = gMul z (gMul w u) := by
  cases z with | mk a b =>
  cases w with | mk c d =>
  cases u with | mk e f =>
  simp only [gMul, Prod.mk.injEq]
  constructor
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    omega

/-- The `k`-th power of the imaginary unit `i ∈ ℤ[i]`. -/
private def iPow (k : Int) : Int × Int :=
  match k % 4 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

private theorem iPow_add (a b : Int) : iPow (a + b) = gMul (iPow a) (iPow b) := by
  have ha0 : 0 ≤ a % 4 := Int.emod_nonneg a (by decide)
  have ha4 : a % 4 < 4 := Int.emod_lt_of_pos a (by decide)
  have hb0 : 0 ≤ b % 4 := Int.emod_nonneg b (by decide)
  have hb4 : b % 4 < 4 := Int.emod_lt_of_pos b (by decide)
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Int.add_emod a b 4
  unfold iPow
  rw [hab]
  have hcaseA : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hcaseB : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases hcaseA with ha | ha | ha | ha <;>
    rcases hcaseB with hb | hb | hb | hb <;>
    rw [ha, hb] <;> decide

private theorem castEq_gHom {a a' b b' : Int} (ha : a = a') (hb : b = b')
    (h : a = b) (z : Int × Int) :
    castEq (P := fun m n => PLift (m = n) × (Int × Int)) ha hb (PLift.up h, z) =
      (PLift.up (ha.symm.trans (h.trans hb)), z) := by
  cases ha; cases hb; rfl

/-- Strict monoidal category of rank-1 `ℤ`-graded `ℤ[i]`-modules. -/
private abbrev gaussianMonCat : StrictMonCat.{0} where
  Obj := Int
  Hom m n := PLift (m = n) × (Int × Int)
  id _ := (PLift.up rfl, (1, 0))
  comp g f := (PLift.up (f.1.down.trans g.1.down), gMul g.2 f.2)
  id_comp f := by cases f; simp only [gMul_one_left]
  comp_id f := by cases f; simp only [gMul_one_right]
  comp_assoc h g f := by
    cases h; cases g; cases f
    simp only [gMul_assoc]
  unit := 0
  tensorObj m n := m + n
  tensor_unit_left a := Int.zero_add a
  tensor_unit_right a := Int.add_zero a
  tensor_assoc a b c := Int.add_assoc a b c
  tensorHom f g := (PLift.up (congr2 (· + ·) f.1.down g.1.down), gMul f.2 g.2)
  tensorHom_id _ _ := by simp only [gMul_one_left]
  tensorHom_comp f₂ f₁ g₂ g₁ := by
    cases f₂ with | mk _ z₂ =>
    cases f₁ with | mk _ z₁ =>
    cases g₂ with | mk _ w₂ =>
    cases g₁ with | mk _ w₁ =>
    simp only [Prod.mk.injEq, true_and]
    calc
      gMul (gMul z₂ z₁) (gMul w₂ w₁)
        = gMul z₂ (gMul z₁ (gMul w₂ w₁)) := gMul_assoc z₂ z₁ (gMul w₂ w₁)
      _ = gMul z₂ (gMul (gMul z₁ w₂) w₁) := by rw [← gMul_assoc z₁ w₂ w₁]
      _ = gMul z₂ (gMul (gMul w₂ z₁) w₁) := by rw [gMul_comm z₁ w₂]
      _ = gMul z₂ (gMul w₂ (gMul z₁ w₁)) := by rw [gMul_assoc w₂ z₁ w₁]
      _ = gMul (gMul z₂ w₂) (gMul z₁ w₁) := (gMul_assoc z₂ w₂ (gMul z₁ w₁)).symm
  tensorHom_unit_left f := by
    cases f with | mk h z =>
    cases h with | up h =>
    rw [castEq_gHom, gMul_one_left]
  tensorHom_unit_right f := by
    cases f with | mk h z =>
    cases h with | up h =>
    rw [castEq_gHom, gMul_one_right]
  tensorHom_assoc f g h := by
    cases f with | mk hf zf =>
    cases g with | mk hg zg =>
    cases h with | mk hh zh =>
    cases hf with | up hf =>
    cases hg with | up hg =>
    cases hh with | up hh =>
    rw [castEq_gHom, gMul_assoc]

/-- Non-symmetric braided monoidal category: `ℤ`-graded `ℤ[i]`-modules with `β_{m,n} = i^(mn)`. -/
private def gaussianBraidedCat : BraidedMonCat.{0} where
  toMon := gaussianMonCat
  braid m n := (PLift.up (Int.add_comm m n), iPow (m * n))
  braidInv m n := (PLift.up (Int.add_comm n m), iPow (-(m * n)))
  braid_inv_left m n := by
    simp only [gaussianMonCat, Prod.mk.injEq, true_and]
    rw [← iPow_add, Int.add_left_neg]
    decide
  braid_inv_right m n := by
    simp only [gaussianMonCat, Prod.mk.injEq, true_and]
    rw [← iPow_add, Int.add_right_neg]
    decide
  braid_nat f g := by
    cases f with | mk hf zf =>
    cases g with | mk hg zg =>
    cases hf with | up hf =>
    cases hg with | up hg =>
    cases hf; cases hg
    simp only [gaussianMonCat, Prod.mk.injEq, true_and]
    rw [gMul_comm (iPow _) (gMul zf zg), gMul_comm zf zg]
  hexagon1 X Y Z := by
    dsimp only [gaussianMonCat]
    rw [castEq_gHom, castEq_gHom]
    simp only [Prod.mk.injEq, true_and]
    rw [gMul_one_left, gMul_one_right, ← iPow_add, Int.mul_add, Int.add_comm]
  hexagon2 X Y Z := by
    dsimp only [gaussianMonCat]
    rw [castEq_gHom, castEq_gHom]
    simp only [Prod.mk.injEq, true_and]
    rw [gMul_one_left, gMul_one_right, ← iPow_add, Int.add_mul]

/-- The Koszul sign `(-1)^k`. -/
private def signPow (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

private theorem signPow_double (k : Int) : signPow (k + k) = 1 := by
  have h2 : (k + k) % 2 = 0 := by omega
  unfold signPow; rw [h2]; rfl

private theorem signPow_add (a b : Int) : signPow (a + b) = signPow a * signPow b := by
  have ha0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have ha2 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  have hb0 : 0 ≤ b % 2 := Int.emod_nonneg b (by decide)
  have hb2 : b % 2 < 2 := Int.emod_lt_of_pos b (by decide)
  have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  unfold signPow
  rw [hab]
  have hcaseA : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hcaseB : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hcaseA with ha | ha <;> rcases hcaseB with hb | hb <;> rw [ha, hb] <;> decide

private theorem castEq_sHom {a a' b b' : Int} (ha : a = a') (hb : b = b')
    (h : a = b) (z : Int) :
    castEq (P := fun m n => PLift (m = n) × Int) ha hb (PLift.up h, z) =
      (PLift.up (ha.symm.trans (h.trans hb)), z) := by
  cases ha; cases hb; rfl

/-- Strict monoidal category of rank-1 `ℤ`-graded `ℤ`-modules. -/
private abbrev superMonCat : StrictMonCat.{0} where
  Obj := Int
  Hom m n := PLift (m = n) × Int
  id _ := (PLift.up rfl, 1)
  comp g f := (PLift.up (f.1.down.trans g.1.down), g.2 * f.2)
  id_comp f := by cases f; simp only [Int.one_mul]
  comp_id f := by cases f; simp only [Int.mul_one]
  comp_assoc h g f := by cases h; cases g; cases f; simp only [Int.mul_assoc]
  unit := 0
  tensorObj m n := m + n
  tensor_unit_left a := Int.zero_add a
  tensor_unit_right a := Int.add_zero a
  tensor_assoc a b c := Int.add_assoc a b c
  tensorHom f g := (PLift.up (congr2 (· + ·) f.1.down g.1.down), f.2 * g.2)
  tensorHom_id _ _ := by simp only [Int.one_mul]
  tensorHom_comp f₂ f₁ g₂ g₁ := by
    cases f₂ with | mk _ z₂ =>
    cases f₁ with | mk _ z₁ =>
    cases g₂ with | mk _ w₂ =>
    cases g₁ with | mk _ w₁ =>
    simp only [Prod.mk.injEq, true_and]
    calc
      (z₂ * z₁) * (w₂ * w₁) = z₂ * (z₁ * (w₂ * w₁)) := Int.mul_assoc z₂ z₁ (w₂ * w₁)
      _ = z₂ * ((z₁ * w₂) * w₁) := by rw [← Int.mul_assoc z₁ w₂ w₁]
      _ = z₂ * ((w₂ * z₁) * w₁) := by rw [Int.mul_comm z₁ w₂]
      _ = z₂ * (w₂ * (z₁ * w₁)) := by rw [Int.mul_assoc w₂ z₁ w₁]
      _ = (z₂ * w₂) * (z₁ * w₁) := (Int.mul_assoc z₂ w₂ (z₁ * w₁)).symm
  tensorHom_unit_left f := by
    cases f with | mk h z =>
    cases h with | up h =>
    rw [castEq_sHom, Int.one_mul]
  tensorHom_unit_right f := by
    cases f with | mk h z =>
    cases h with | up h =>
    rw [castEq_sHom, Int.mul_one]
  tensorHom_assoc f g h := by
    cases f with | mk hf zf =>
    cases g with | mk hg zg =>
    cases h with | mk hh zh =>
    cases hf with | up hf =>
    cases hg with | up hg =>
    cases hh with | up hh =>
    rw [castEq_sHom, Int.mul_assoc]

/-- Non-trivially braided symmetric monoidal category: `ℤ`-graded `ℤ`-modules with Koszul sign. -/
private def superSymmetricCat : BraidedMonCat.{0} where
  toMon := superMonCat
  braid m n := (PLift.up (Int.add_comm m n), signPow (m * n))
  braidInv m n := (PLift.up (Int.add_comm n m), signPow (n * m))
  braid_inv_left m n := by
    simp only [superMonCat, Prod.mk.injEq, true_and]
    rw [← signPow_add, Int.mul_comm n m, signPow_double]
  braid_inv_right m n := by
    simp only [superMonCat, Prod.mk.injEq, true_and]
    rw [← signPow_add, Int.mul_comm n m, signPow_double]
  braid_nat f g := by
    cases f with | mk hf zf =>
    cases g with | mk hg zg =>
    cases hf with | up hf =>
    cases hg with | up hg =>
    cases hf; cases hg
    simp only [superMonCat, Prod.mk.injEq, true_and]
    rw [Int.mul_comm (signPow _) (zf * zg), Int.mul_comm zf zg]
  hexagon1 X Y Z := by
    dsimp only [superMonCat]
    rw [castEq_sHom, castEq_sHom]
    simp only [Prod.mk.injEq, true_and]
    rw [Int.one_mul, Int.mul_one, ← signPow_add, Int.mul_add, Int.add_comm]
  hexagon2 X Y Z := by
    dsimp only [superMonCat]
    rw [castEq_sHom, castEq_sHom]
    simp only [Prod.mk.injEq, true_and]
    rw [Int.one_mul, Int.mul_one, ← signPow_add, Int.add_mul]

private theorem gaussian_witness :
    ∃ (B : BraidedMonCat.{0}) (X : B.toMon.Obj),
      ¬ IsSymmetric B ∧
      let d := B.toMon.comp (B.braid X X) (B.braid X X)
      d ≠ B.toMon.id (B.toMon.tensorObj X X) ∧
      B.toMon.comp d d = B.toMon.id (B.toMon.tensorObj X X) := by
  refine ⟨gaussianBraidedCat, (1 : Int), ?_, ?_, ?_⟩
  · intro hS
    have h1 := congrArg Prod.snd (hS (1 : Int) (1 : Int))
    dsimp only [gaussianBraidedCat, gaussianMonCat, gMul, iPow] at h1
    exact absurd h1 (by decide)
  · intro hd
    have h1 := congrArg Prod.snd hd
    dsimp only [gaussianBraidedCat, gaussianMonCat, gMul, iPow] at h1
    exact absurd h1 (by decide)
  · simp only [gaussianBraidedCat, gaussianMonCat, Prod.mk.injEq, true_and]
    decide

private theorem super_witness :
    ∃ (B : BraidedMonCat.{0}) (X : B.toMon.Obj),
      IsSymmetric B ∧
      B.braid X X ≠ B.toMon.id (B.toMon.tensorObj X X) := by
  refine ⟨superSymmetricCat, (1 : Int), ?_, ?_⟩
  · intro X Y
    simp only [superSymmetricCat, superMonCat, Prod.mk.injEq, true_and]
    rw [← signPow_add, Int.mul_comm Y X, signPow_double]
  · intro h
    have h1 := congrArg Prod.snd h
    dsimp only [superSymmetricCat, superMonCat, signPow] at h1
    exact absurd h1 (by decide)

end OMA.S_mo_453368

theorem OMA.solution : type_of% @OMA.S_mo_453368.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B X
    exact ⟨OMA.S_mo_453368.braid_unit_right B X, OMA.S_mo_453368.braid_unit_left B X⟩
  · intro B X Y Z
    exact OMA.S_mo_453368.yang_baxter B X Y Z
  · intro B A₁ A₂
    refine ⟨OMA.S_mo_453368.braidedTensorAlg B A₁ A₂, rfl, ?_, HEq.rfl, HEq.rfl, ?_⟩
    · refine ⟨OMA.S_mo_453368.braidedInlHom B A₁ A₂, OMA.S_mo_453368.braidedInrHom B A₁ A₂,
        HEq.rfl, HEq.rfl, ?_⟩
      change B.toMon.comp (OMA.S_mo_453368.braidedTensorMul B A₁ A₂)
          (B.toMon.tensorHom (OMA.S_mo_453368.braidedInr B A₁ A₂)
            (OMA.S_mo_453368.braidedInl B A₁ A₂)) =
        B.toMon.comp
          (B.toMon.comp (OMA.S_mo_453368.braidedTensorMul B A₁ A₂)
            (B.toMon.tensorHom (OMA.S_mo_453368.braidedInl B A₁ A₂)
              (OMA.S_mo_453368.braidedInr B A₁ A₂)))
          (B.braid A₂.car A₁.car)
      rw [OMA.S_mo_453368.braidedTensor_inr_inl, OMA.S_mo_453368.braidedTensor_inl_inr,
        B.toMon.id_comp]
    · intro hS hC₁ hC₂
      exact OMA.S_mo_453368.braidedTensor_isBraidedComm B A₁ A₂ hS hC₁ hC₂
  · exact OMA.S_mo_453368.gaussian_witness
  · exact OMA.S_mo_453368.super_witness
