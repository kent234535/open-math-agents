import OMAStatements.S_mo_364739

namespace OMA.P_mo_364739

open OMA.S_mo_364739

/-! ### Section 1: Derived Bicategory Coherence & Naturality Lemmas -/

private theorem hcomp2_vcomp_left {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj}
    (g : Hom1 Y Z) {f₁ f₂ f₃ : Hom1 X Y} (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂) :
    B.vcomp (B.hcomp2 (B.id2 g) α₂) (B.hcomp2 (B.id2 g) α₁) =
      B.hcomp2 (B.id2 g) (B.vcomp α₂ α₁) := by
  rw [B.interchange, B.vcomp_id_left]

private theorem hcomp2_vcomp_right {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj}
    {g₁ g₂ g₃ : Hom1 Y Z} (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (f : Hom1 X Y) :
    B.vcomp (B.hcomp2 β₂ (B.id2 f)) (B.hcomp2 β₁ (B.id2 f)) =
      B.hcomp2 (B.vcomp β₂ β₁) (B.id2 f) := by
  rw [B.interchange, B.vcomp_id_left]

private theorem hcomp2_swap {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj}
    {g₁ g₂ : Hom1 Y Z} {f₁ f₂ : Hom1 X Y} (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂) :
    B.vcomp (B.hcomp2 β (B.id2 f₂)) (B.hcomp2 (B.id2 g₁) α) =
      B.vcomp (B.hcomp2 (B.id2 g₂) α) (B.hcomp2 β (B.id2 f₁)) := by
  rw [B.interchange, B.interchange, B.vcomp_id_left, B.vcomp_id_right,
      B.vcomp_id_left, B.vcomp_id_right]

private theorem assocInv_nat {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {W X Y Z : Obj}
    {h₁ h₂ : Hom1 Y Z} {g₁ g₂ : Hom1 X Y} {f₁ f₂ : Hom1 W X}
    (γ : Hom2 h₁ h₂) (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂) :
    B.vcomp (B.assocInv h₂ g₂ f₂) (B.hcomp2 γ (B.hcomp2 β α)) =
      B.vcomp (B.hcomp2 (B.hcomp2 γ β) α) (B.assocInv h₁ g₁ f₁) := by
  calc
    B.vcomp (B.assocInv h₂ g₂ f₂) (B.hcomp2 γ (B.hcomp2 β α))
        = B.vcomp (B.assocInv h₂ g₂ f₂)
            (B.vcomp (B.hcomp2 γ (B.hcomp2 β α))
              (B.vcomp (B.assoc h₁ g₁ f₁) (B.assocInv h₁ g₁ f₁))) := by
          rw [B.assoc_inv_right, B.vcomp_id_right]
    _ = B.vcomp (B.assocInv h₂ g₂ f₂)
          (B.vcomp (B.vcomp (B.hcomp2 γ (B.hcomp2 β α)) (B.assoc h₁ g₁ f₁))
            (B.assocInv h₁ g₁ f₁)) := by
          rw [B.vcomp_assoc]
    _ = B.vcomp (B.assocInv h₂ g₂ f₂)
          (B.vcomp (B.vcomp (B.assoc h₂ g₂ f₂) (B.hcomp2 (B.hcomp2 γ β) α))
            (B.assocInv h₁ g₁ f₁)) := by
          rw [B.assoc_nat]
    _ = B.vcomp (B.vcomp (B.assocInv h₂ g₂ f₂) (B.assoc h₂ g₂ f₂))
          (B.vcomp (B.hcomp2 (B.hcomp2 γ β) α) (B.assocInv h₁ g₁ f₁)) := by
          rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.hcomp2 (B.hcomp2 γ β) α) (B.assocInv h₁ g₁ f₁) := by
          rw [B.assoc_inv_left, B.vcomp_id_left]

private theorem leftUnitorInv_nat {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} {f₁ f₂ : Hom1 X Y} (α : Hom2 f₁ f₂) :
    B.vcomp (B.leftUnitorInv f₂) α =
      B.vcomp (B.hcomp2 (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f₁) := by
  calc
    B.vcomp (B.leftUnitorInv f₂) α
        = B.vcomp (B.leftUnitorInv f₂)
            (B.vcomp α (B.vcomp (B.leftUnitor f₁) (B.leftUnitorInv f₁))) := by
          rw [B.leftUnitor_inv_right, B.vcomp_id_right]
    _ = B.vcomp (B.leftUnitorInv f₂)
          (B.vcomp (B.vcomp α (B.leftUnitor f₁)) (B.leftUnitorInv f₁)) := by
          rw [B.vcomp_assoc]
    _ = B.vcomp (B.leftUnitorInv f₂)
          (B.vcomp (B.vcomp (B.leftUnitor f₂) (B.hcomp2 (B.id2 (B.id1 Y)) α))
            (B.leftUnitorInv f₁)) := by
          rw [B.leftUnitor_nat]
    _ = B.vcomp (B.vcomp (B.leftUnitorInv f₂) (B.leftUnitor f₂))
          (B.vcomp (B.hcomp2 (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f₁)) := by
          rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.hcomp2 (B.id2 (B.id1 Y)) α) (B.leftUnitorInv f₁) := by
          rw [B.leftUnitor_inv_left, B.vcomp_id_left]

private theorem rightUnitorInv_nat {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} {f₁ f₂ : Hom1 X Y} (α : Hom2 f₁ f₂) :
    B.vcomp (B.rightUnitorInv f₂) α =
      B.vcomp (B.hcomp2 α (B.id2 (B.id1 X))) (B.rightUnitorInv f₁) := by
  calc
    B.vcomp (B.rightUnitorInv f₂) α
        = B.vcomp (B.rightUnitorInv f₂)
            (B.vcomp α (B.vcomp (B.rightUnitor f₁) (B.rightUnitorInv f₁))) := by
          rw [B.rightUnitor_inv_right, B.vcomp_id_right]
    _ = B.vcomp (B.rightUnitorInv f₂)
          (B.vcomp (B.vcomp α (B.rightUnitor f₁)) (B.rightUnitorInv f₁)) := by
          rw [B.vcomp_assoc]
    _ = B.vcomp (B.rightUnitorInv f₂)
          (B.vcomp (B.vcomp (B.rightUnitor f₂) (B.hcomp2 α (B.id2 (B.id1 X))))
            (B.rightUnitorInv f₁)) := by
          rw [B.rightUnitor_nat]
    _ = B.vcomp (B.vcomp (B.rightUnitorInv f₂) (B.rightUnitor f₂))
          (B.vcomp (B.hcomp2 α (B.id2 (B.id1 X))) (B.rightUnitorInv f₁)) := by
          rw [B.vcomp_assoc, B.vcomp_assoc]
    _ = B.vcomp (B.hcomp2 α (B.id2 (B.id1 X))) (B.rightUnitorInv f₁) := by
          rw [B.rightUnitor_inv_left, B.vcomp_id_left]

private theorem pentagon_inv {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {V W X Y Z : Obj}
    (k : Hom1 Y Z) (h : Hom1 X Y) (g : Hom1 W X) (f : Hom1 V W) :
    B.vcomp (B.hcomp2 (B.assocInv k h g) (B.id2 f))
      (B.vcomp (B.assocInv k (B.hcomp h g) f) (B.hcomp2 (B.id2 k) (B.assocInv h g f))) =
      B.vcomp (B.assocInv (B.hcomp k h) g f) (B.assocInv k h (B.hcomp g f)) := by
  let lhs := B.vcomp (B.hcomp2 (B.assocInv k h g) (B.id2 f))
    (B.vcomp (B.assocInv k (B.hcomp h g) f) (B.hcomp2 (B.id2 k) (B.assocInv h g f)))
  let midL := B.vcomp (B.hcomp2 (B.id2 k) (B.assoc h g f))
    (B.vcomp (B.assoc k (B.hcomp h g) f) (B.hcomp2 (B.assoc k h g) (B.id2 f)))
  let midR := B.vcomp (B.assoc k h (B.hcomp g f)) (B.assoc (B.hcomp k h) g f)
  let rhs := B.vcomp (B.assocInv (B.hcomp k h) g f) (B.assocInv k h (B.hcomp g f))
  have hL : B.vcomp lhs midL = B.id2 (B.hcomp (B.hcomp (B.hcomp k h) g) f) := by
    dsimp only [lhs, midL]
    rw [B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp2 (B.id2 k) (B.assocInv h g f)),
        hcomp2_vcomp_left, B.assoc_inv_left, B.hcomp2_id, B.vcomp_id_left,
        ← B.vcomp_assoc (B.assocInv k (B.hcomp h g) f), B.assoc_inv_left, B.vcomp_id_left,
        hcomp2_vcomp_right, B.assoc_inv_left, B.hcomp2_id]
  have hR : B.vcomp midR rhs = B.id2 (B.hcomp k (B.hcomp h (B.hcomp g f))) := by
    dsimp only [midR, rhs]
    rw [B.vcomp_assoc, ← B.vcomp_assoc (B.assoc (B.hcomp k h) g f),
        B.assoc_inv_right, B.vcomp_id_left, B.assoc_inv_right]
  have hPent : midL = midR := B.pentagon k h g f
  calc
    lhs = B.vcomp lhs (B.vcomp midR rhs) := by rw [hR, B.vcomp_id_right]
    _ = B.vcomp lhs (B.vcomp midL rhs) := by rw [← hPent]
    _ = B.vcomp (B.vcomp lhs midL) rhs := (B.vcomp_assoc lhs midL rhs).symm
    _ = rhs := by rw [hL, B.vcomp_id_left]

private theorem triangle_inv {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y) :
    B.vcomp (B.assocInv g (B.id1 Y) f) (B.hcomp2 (B.id2 g) (B.leftUnitorInv f)) =
      B.hcomp2 (B.rightUnitorInv g) (B.id2 f) := by
  have h1 :
      B.vcomp (B.hcomp2 (B.rightUnitor g) (B.id2 f))
        (B.vcomp (B.assocInv g (B.id1 Y) f) (B.hcomp2 (B.id2 g) (B.leftUnitorInv f))) =
        B.id2 (B.hcomp g f) := by
    rw [← B.triangle, B.vcomp_assoc, ← B.vcomp_assoc (B.assoc g (B.id1 Y) f),
        B.assoc_inv_right, B.vcomp_id_left, hcomp2_vcomp_left,
        B.leftUnitor_inv_right, B.hcomp2_id]
  calc
    B.vcomp (B.assocInv g (B.id1 Y) f) (B.hcomp2 (B.id2 g) (B.leftUnitorInv f))
        = B.vcomp (B.hcomp2 (B.rightUnitorInv g) (B.id2 f))
            (B.vcomp (B.hcomp2 (B.rightUnitor g) (B.id2 f))
              (B.vcomp (B.assocInv g (B.id1 Y) f) (B.hcomp2 (B.id2 g) (B.leftUnitorInv f)))) := by
          rw [← B.vcomp_assoc, hcomp2_vcomp_right, B.rightUnitor_inv_left,
              B.hcomp2_id, B.vcomp_id_left]
    _ = B.hcomp2 (B.rightUnitorInv g) (B.id2 f) := by
          rw [h1, B.vcomp_id_right]

private theorem leftUnitor_hcomp {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y) :
    B.vcomp (B.leftUnitor (B.hcomp g f)) (B.assoc (B.id1 Z) g f) =
      B.hcomp2 (B.leftUnitor g) (B.id2 f) := by
  have hStep :
      B.vcomp (B.hcomp2 (B.id2 (B.id1 Z)) (B.hcomp2 (B.leftUnitor g) (B.id2 f)))
        (B.vcomp (B.assoc (B.id1 Z) (B.hcomp (B.id1 Z) g) f)
          (B.hcomp2 (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) =
      B.vcomp (B.hcomp2 (B.id2 (B.id1 Z))
          (B.vcomp (B.leftUnitor (B.hcomp g f)) (B.assoc (B.id1 Z) g f)))
        (B.vcomp (B.assoc (B.id1 Z) (B.hcomp (B.id1 Z) g) f)
          (B.hcomp2 (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) := by
    have hL :
        B.vcomp (B.hcomp2 (B.id2 (B.id1 Z)) (B.hcomp2 (B.leftUnitor g) (B.id2 f)))
          (B.vcomp (B.assoc (B.id1 Z) (B.hcomp (B.id1 Z) g) f)
            (B.hcomp2 (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) =
        B.vcomp (B.assoc (B.id1 Z) g f)
          (B.hcomp2 (B.hcomp2 (B.rightUnitor (B.id1 Z)) (B.id2 g)) (B.id2 f)) := by
      rw [← B.vcomp_assoc, ← B.assoc_nat (B.id2 (B.id1 Z)) (B.leftUnitor g) (B.id2 f),
          B.vcomp_assoc, hcomp2_vcomp_right, B.triangle (B.id1 Z) g]
    have hR :
        B.vcomp (B.hcomp2 (B.id2 (B.id1 Z))
            (B.vcomp (B.leftUnitor (B.hcomp g f)) (B.assoc (B.id1 Z) g f)))
          (B.vcomp (B.assoc (B.id1 Z) (B.hcomp (B.id1 Z) g) f)
            (B.hcomp2 (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f))) =
        B.vcomp (B.assoc (B.id1 Z) g f)
          (B.hcomp2 (B.hcomp2 (B.rightUnitor (B.id1 Z)) (B.id2 g)) (B.id2 f)) := by
      rw [← hcomp2_vcomp_left, B.vcomp_assoc, B.pentagon (B.id1 Z) (B.id1 Z) g f,
          ← B.vcomp_assoc, B.triangle (B.id1 Z) (B.hcomp g f)]
      have hNat := B.assoc_nat (B.rightUnitor (B.id1 Z)) (B.id2 g) (B.id2 f)
      rw [B.hcomp2_id] at hNat
      exact hNat.symm
    rw [hL, hR]
  have hMid :
      B.hcomp2 (B.id2 (B.id1 Z)) (B.hcomp2 (B.leftUnitor g) (B.id2 f)) =
        B.hcomp2 (B.id2 (B.id1 Z))
          (B.vcomp (B.leftUnitor (B.hcomp g f)) (B.assoc (B.id1 Z) g f)) := by
    let invM :=
      B.vcomp (B.hcomp2 (B.assocInv (B.id1 Z) (B.id1 Z) g) (B.id2 f))
        (B.assocInv (B.id1 Z) (B.hcomp (B.id1 Z) g) f)
    have hCancel :
        B.vcomp
          (B.vcomp (B.assoc (B.id1 Z) (B.hcomp (B.id1 Z) g) f)
            (B.hcomp2 (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)))
          invM = B.id2 _ := by
      dsimp only [invM]
      rw [B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp2 (B.assoc (B.id1 Z) (B.id1 Z) g) (B.id2 f)),
          hcomp2_vcomp_right, B.assoc_inv_right, B.hcomp2_id, B.vcomp_id_left,
          B.assoc_inv_right]
    have hEq := congrArg (fun x => B.vcomp x invM) hStep
    rw [B.vcomp_assoc (B.hcomp2 (B.id2 (B.id1 Z)) (B.hcomp2 (B.leftUnitor g) (B.id2 f))),
        B.vcomp_assoc (B.hcomp2 (B.id2 (B.id1 Z)) (B.vcomp (B.leftUnitor (B.hcomp g f)) (B.assoc (B.id1 Z) g f))),
        hCancel, B.vcomp_id_right, B.vcomp_id_right] at hEq
    exact hEq
  have hFinal := congrArg (fun x => B.vcomp (B.leftUnitor (B.hcomp g f)) x) hMid
  rw [B.leftUnitor_nat, B.leftUnitor_nat] at hFinal
  have hFinal2 := congrArg (fun x => B.vcomp x (B.leftUnitorInv (B.hcomp (B.hcomp (B.id1 Z) g) f))) hFinal
  rw [B.vcomp_assoc, B.vcomp_assoc, B.leftUnitor_inv_right, B.vcomp_id_right, B.vcomp_id_right] at hFinal2
  exact hFinal2.symm

private theorem leftUnitorInv_hcomp {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y) :
    B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp2 (B.leftUnitorInv g) (B.id2 f)) =
      B.leftUnitorInv (B.hcomp g f) := by
  have h1 :
      B.vcomp (B.leftUnitor (B.hcomp g f))
        (B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp2 (B.leftUnitorInv g) (B.id2 f))) =
        B.id2 (B.hcomp g f) := by
    rw [← B.vcomp_assoc, leftUnitor_hcomp, hcomp2_vcomp_right,
        B.leftUnitor_inv_right, B.hcomp2_id]
  calc
    B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp2 (B.leftUnitorInv g) (B.id2 f))
        = B.vcomp (B.leftUnitorInv (B.hcomp g f))
            (B.vcomp (B.leftUnitor (B.hcomp g f))
              (B.vcomp (B.assoc (B.id1 Z) g f) (B.hcomp2 (B.leftUnitorInv g) (B.id2 f)))) := by
          rw [← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left]
    _ = B.leftUnitorInv (B.hcomp g f) := by
          rw [h1, B.vcomp_id_right]

private theorem rightUnitor_hcomp {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y) :
    B.vcomp (B.hcomp2 (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X)) =
      B.rightUnitor (B.hcomp g f) := by
  have hStep :
      B.vcomp (B.hcomp2 (B.vcomp (B.hcomp2 (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X))) (B.id2 (B.id1 X)))
        (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)) =
      B.vcomp (B.hcomp2 (B.rightUnitor (B.hcomp g f)) (B.id2 (B.id1 X)))
        (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)) := by
    have hR :
        B.vcomp (B.hcomp2 (B.rightUnitor (B.hcomp g f)) (B.id2 (B.id1 X)))
          (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)) =
        B.hcomp2 (B.id2 (B.hcomp g f)) (B.leftUnitor (B.id1 X)) := by
      rw [← B.triangle (B.hcomp g f) (B.id1 X), B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
    have hL :
        B.vcomp (B.hcomp2 (B.vcomp (B.hcomp2 (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X))) (B.id2 (B.id1 X)))
          (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)) =
        B.hcomp2 (B.id2 (B.hcomp g f)) (B.leftUnitor (B.id1 X)) := by
      rw [← hcomp2_vcomp_right, B.vcomp_assoc]
      have hPent := B.pentagon g f (B.id1 X) (B.id1 X)
      have hP2 :
          B.vcomp (B.hcomp2 (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
            (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)) =
          B.vcomp (B.assocInv g (B.hcomp f (B.id1 X)) (B.id1 X))
            (B.vcomp (B.hcomp2 (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
              (B.assoc g f (B.hcomp (B.id1 X) (B.id1 X)))) := by
        have h1 :
            B.vcomp (B.hcomp2 (B.id2 g) (B.assoc f (B.id1 X) (B.id1 X)))
              (B.vcomp (B.assoc g (B.hcomp f (B.id1 X)) (B.id1 X))
                (B.vcomp (B.hcomp2 (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
                  (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)))) =
            B.assoc g f (B.hcomp (B.id1 X) (B.id1 X)) := by
          rw [← B.vcomp_assoc (B.assoc g (B.hcomp f (B.id1 X)) (B.id1 X)),
              ← B.vcomp_assoc (B.hcomp2 (B.id2 g) (B.assoc f (B.id1 X) (B.id1 X))),
              hPent, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
        calc
          B.vcomp (B.hcomp2 (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
              (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X))
              = B.vcomp (B.assocInv g (B.hcomp f (B.id1 X)) (B.id1 X))
                  (B.vcomp (B.hcomp2 (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
                    (B.vcomp (B.hcomp2 (B.id2 g) (B.assoc f (B.id1 X) (B.id1 X)))
                      (B.vcomp (B.assoc g (B.hcomp f (B.id1 X)) (B.id1 X))
                        (B.vcomp (B.hcomp2 (B.assoc g f (B.id1 X)) (B.id2 (B.id1 X)))
                          (B.assocInv (B.hcomp g f) (B.id1 X) (B.id1 X)))))) := by
                rw [← B.vcomp_assoc (B.hcomp2 (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X))),
                    hcomp2_vcomp_left, B.assoc_inv_left, B.hcomp2_id, B.vcomp_id_left,
                    ← B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_left]
          _ = B.vcomp (B.assocInv g (B.hcomp f (B.id1 X)) (B.id1 X))
                (B.vcomp (B.hcomp2 (B.id2 g) (B.assocInv f (B.id1 X) (B.id1 X)))
                  (B.assoc g f (B.hcomp (B.id1 X) (B.id1 X)))) := by
                rw [h1]
      rw [hP2, ← B.vcomp_assoc]
      have hNat1 := assocInv_nat B (B.id2 g) (B.rightUnitor f) (B.id2 (B.id1 X))
      rw [← hNat1, B.vcomp_assoc,
          ← B.vcomp_assoc (B.hcomp2 (B.id2 g) (B.hcomp2 (B.rightUnitor f) (B.id2 (B.id1 X)))),
          hcomp2_vcomp_left, ← B.triangle f (B.id1 X), B.vcomp_assoc, B.assoc_inv_right,
          B.vcomp_id_right]
      have hNat2 := assocInv_nat B (B.id2 g) (B.id2 f) (B.leftUnitor (B.id1 X))
      rw [B.hcomp2_id] at hNat2
      rw [← B.vcomp_assoc, hNat2, B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_right]
    rw [hL, hR]
  have hMid := congrArg (fun x => B.vcomp x (B.assoc (B.hcomp g f) (B.id1 X) (B.id1 X))) hStep
  rw [B.vcomp_assoc, B.vcomp_assoc, B.assoc_inv_left, B.vcomp_id_right, B.vcomp_id_right] at hMid
  have hFin := congrArg (fun x => B.vcomp (B.rightUnitor (B.hcomp g f)) x) hMid
  rw [B.rightUnitor_nat, B.rightUnitor_nat] at hFin
  have hFin2 := congrArg (fun x => B.vcomp x (B.rightUnitorInv (B.hcomp (B.hcomp g f) (B.id1 X)))) hFin
  rw [B.vcomp_assoc (B.vcomp (B.hcomp2 (B.id2 g) (B.rightUnitor f)) (B.assoc g f (B.id1 X))),
      B.vcomp_assoc (B.rightUnitor (B.hcomp g f)),
      B.rightUnitor_inv_right, B.vcomp_id_right, B.vcomp_id_right] at hFin2
  exact hFin2

private theorem leftUnitor_id1_eq_rightUnitor_id1 {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) (Y : Obj) :
    B.leftUnitor (B.id1 Y) = B.rightUnitor (B.id1 Y) := by
  have h1 :
      B.hcomp2 (B.rightUnitor (B.id1 Y)) (B.id2 (B.id1 Y)) =
      B.hcomp2 (B.leftUnitor (B.id1 Y)) (B.id2 (B.id1 Y)) := by
    rw [← B.triangle (B.id1 Y) (B.id1 Y), ← leftUnitor_hcomp B (B.id1 Y) (B.id1 Y)]
    have hNat := B.leftUnitor_nat (B.leftUnitor (B.id1 Y))
    -- Wait: compare leftUnitor (1 o 1) with id_1 * leftUnitor 1 via leftUnitor_nat!
    have h2 : B.leftUnitor (B.hcomp (B.id1 Y) (B.id1 Y)) =
        B.hcomp2 (B.id2 (B.id1 Y)) (B.leftUnitor (B.id1 Y)) := by
      have hEq := B.leftUnitor_nat (B.leftUnitor (B.id1 Y))
      have h5 := congrArg (fun x => B.vcomp (B.leftUnitorInv (B.id1 Y)) x) hEq
      rw [← B.vcomp_assoc, ← B.vcomp_assoc, B.leftUnitor_inv_left, B.vcomp_id_left, B.vcomp_id_left] at h5
      exact h5.symm
    rw [h2]
  have hFin := congrArg (fun x => B.vcomp (B.rightUnitor (B.id1 Y)) x) h1
  rw [B.rightUnitor_nat, B.rightUnitor_nat] at hFin
  have hFin2 := congrArg (fun x => B.vcomp x (B.rightUnitorInv (B.hcomp (B.id1 Y) (B.id1 Y)))) hFin
  rw [B.vcomp_assoc, B.vcomp_assoc, B.rightUnitor_inv_right, B.vcomp_id_right, B.vcomp_id_right] at hFin2
  exact hFin2.symm

/-- Shared zig-zag reduction lemma: given unit and counit, the whiskered zig-zag reduces
    to (triangle_left_expr * id_h). -/
private theorem zigzag_whisker_left {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    (f : Hom1 X Y) (u : Hom1 Y X) (h : Hom1 A X)
    (unit : Hom2 (B.id1 X) (B.hcomp u f)) (counit : Hom2 (B.hcomp f u) (B.id1 Y)) :
    B.vcomp
      (B.vcomp (B.leftUnitor (B.hcomp f h))
        (B.vcomp (B.hcomp2 counit (B.id2 (B.hcomp f h)))
          (B.assocInv f u (B.hcomp f h))))
      (B.hcomp2 (B.id2 f)
        (B.vcomp (B.assoc u f h)
          (B.vcomp (B.hcomp2 unit (B.id2 h)) (B.leftUnitorInv h)))) =
    B.hcomp2
      (B.vcomp (B.leftUnitor f)
        (B.vcomp (B.hcomp2 counit (B.id2 f))
          (B.vcomp (B.assocInv f u f)
            (B.vcomp (B.hcomp2 (B.id2 f) unit) (B.rightUnitorInv f)))))
      (B.id2 h) := by
  rw [← hcomp2_vcomp_left, ← hcomp2_vcomp_left]
  have hPentRearr :
      B.vcomp (B.assocInv f u (B.hcomp f h)) (B.hcomp2 (B.id2 f) (B.assoc u f h)) =
      B.vcomp (B.assoc (B.hcomp f u) f h)
        (B.vcomp (B.hcomp2 (B.assocInv f u f) (B.id2 h))
          (B.assocInv f (B.hcomp u f) h)) := by
    have hPI := pentagon_inv B f u f h
    have h2 := congrArg (fun x => B.vcomp (B.assoc (B.hcomp f u) f h)
      (B.vcomp x (B.hcomp2 (B.id2 f) (B.assoc u f h)))) hPI
    rw [B.vcomp_assoc (B.hcomp2 (B.assocInv f u f) (B.id2 h)),
        B.vcomp_assoc (B.assocInv f (B.hcomp u f) h),
        hcomp2_vcomp_left, B.assoc_inv_left, B.hcomp2_id, B.vcomp_id_right,
        B.vcomp_assoc (B.assocInv (B.hcomp f u) f h),
        ← B.vcomp_assoc (B.assoc (B.hcomp f u) f h) (B.assocInv (B.hcomp f u) f h),
        B.assoc_inv_right, B.vcomp_id_left] at h2
    exact h2.symm
  rw [B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv f u (B.hcomp f h)),
      hPentRearr]
  have hCounitNat := B.assoc_nat counit (B.id2 f) (B.id2 h)
  rw [B.hcomp2_id] at hCounitNat
  rw [← B.vcomp_assoc (B.hcomp2 counit (B.id2 (B.hcomp f h))),
      ← B.vcomp_assoc (B.hcomp2 counit (B.id2 (B.hcomp f h))),
      ← hCounitNat, ← B.vcomp_assoc (B.leftUnitor (B.hcomp f h)),
      ← B.vcomp_assoc (B.leftUnitor (B.hcomp f h)),
      ← B.vcomp_assoc (B.leftUnitor (B.hcomp f h)),
      leftUnitor_hcomp B f h]
  rw [B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc,
      ← B.vcomp_assoc (B.assocInv f (B.hcomp u f) h),
      assocInv_nat B (B.id2 f) unit (B.id2 h),
      B.vcomp_assoc, triangle_inv B f h]
  rw [hcomp2_vcomp_right, hcomp2_vcomp_right, hcomp2_vcomp_right, hcomp2_vcomp_right]

/-! ### Section 2: Right Adjoint -> Absolute Right Kan Lifting & Uniqueness -/

private def riftOfRightAdj {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    {f : Hom1 X Y} {fR : Hom1 Y X} (adj : Adjunction B f fR) (g : Hom1 A Y) :
    RightKanLifting B f g (B.hcomp fR g) where
  eps := B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp2 adj.counit (B.id2 g)) (B.assocInv f fR g))
  factor := fun {h} γ =>
    B.vcomp (B.hcomp2 (B.id2 fR) γ)
      (B.vcomp (B.assoc fR f h)
        (B.vcomp (B.hcomp2 adj.unit (B.id2 h)) (B.leftUnitorInv h)))
  fac_eq := fun {h} γ => by
    have hPush :
        B.vcomp
          (B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp2 adj.counit (B.id2 g)) (B.assocInv f fR g)))
          (B.hcomp2 (B.id2 f) (B.hcomp2 (B.id2 fR) γ)) =
        B.vcomp γ
          (B.vcomp (B.leftUnitor (B.hcomp f h))
            (B.vcomp (B.hcomp2 adj.counit (B.id2 (B.hcomp f h)))
              (B.assocInv f fR (B.hcomp f h)))) := by
      rw [B.vcomp_assoc, B.vcomp_assoc]
      have h1 := assocInv_nat B (B.id2 f) (B.id2 fR) γ
      rw [B.hcomp2_id] at h1
      rw [h1, ← B.vcomp_assoc (B.hcomp2 adj.counit (B.id2 g)),
          hcomp2_swap B adj.counit γ, B.vcomp_assoc,
          ← B.vcomp_assoc (B.leftUnitor g), B.leftUnitor_nat γ,
          B.vcomp_assoc]
    rw [← hcomp2_vcomp_left, ← B.vcomp_assoc, hPush, B.vcomp_assoc,
        zigzag_whisker_left B f fR h adj.unit adj.counit,
        adj.triangle_left, B.hcomp2_id, B.vcomp_id_right]
  fac_uniq := fun {h} γ β hβ => by
    subst hβ
    have hPush :
        B.vcomp (B.hcomp2 (B.id2 fR) (B.hcomp2 (B.id2 f) β))
          (B.vcomp (B.assoc fR f h)
            (B.vcomp (B.hcomp2 adj.unit (B.id2 h)) (B.leftUnitorInv h))) =
        B.vcomp
          (B.vcomp (B.assoc fR f (B.hcomp fR g))
            (B.vcomp (B.hcomp2 adj.unit (B.id2 (B.hcomp fR g))) (B.leftUnitorInv (B.hcomp fR g))))
          β := by
      rw [← B.vcomp_assoc, ← B.assoc_nat (B.id2 fR) (B.id2 f) β, B.hcomp2_id,
          B.vcomp_assoc, ← B.vcomp_assoc (B.hcomp2 (B.id2 (B.hcomp fR f)) β),
          ← hcomp2_swap B adj.unit β, B.vcomp_assoc,
          ← leftUnitorInv_nat B β, B.vcomp_assoc, B.vcomp_assoc]
    have hRed :
        B.vcomp
          (B.hcomp2 (B.id2 fR)
            (B.vcomp (B.leftUnitor g) (B.vcomp (B.hcomp2 adj.counit (B.id2 g)) (B.assocInv f fR g))))
          (B.vcomp (B.assoc fR f (B.hcomp fR g))
            (B.vcomp (B.hcomp2 adj.unit (B.id2 (B.hcomp fR g))) (B.leftUnitorInv (B.hcomp fR g)))) =
        B.id2 (B.hcomp fR g) := by
      rw [← hcomp2_vcomp_left, ← hcomp2_vcomp_left]
      have hPentRearr :
          B.vcomp (B.hcomp2 (B.id2 fR) (B.assocInv f fR g)) (B.assoc fR f (B.hcomp fR g)) =
          B.vcomp (B.assoc fR (B.hcomp f fR) g)
            (B.vcomp (B.hcomp2 (B.assoc fR f fR) (B.id2 g))
              (B.assocInv (B.hcomp fR f) fR g)) := by
        have hP := B.pentagon fR f fR g
        have h1 := congrArg (fun x => B.vcomp (B.hcomp2 (B.id2 fR) (B.assocInv f fR g))
          (B.vcomp x (B.assocInv (B.hcomp fR f) fR g))) hP
        rw [B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.assoc f fR g)),
            ← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.assocInv f fR g)) (B.hcomp2 (B.id2 fR) (B.assoc f fR g)),
            hcomp2_vcomp_left, B.assoc_inv_left, B.hcomp2_id, B.vcomp_id_left,
            B.vcomp_assoc (B.assoc fR f (B.hcomp fR g)), B.assoc_inv_right, B.vcomp_id_right,
            B.vcomp_assoc] at h1
        exact h1.symm
      rw [B.vcomp_assoc, B.vcomp_assoc,
          ← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.assocInv f fR g)), hPentRearr]
      rw [← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.hcomp2 adj.counit (B.id2 g))),
          ← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.hcomp2 adj.counit (B.id2 g))),
          ← B.assoc_nat (B.id2 fR) adj.counit (B.id2 g),
          ← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.leftUnitor g)),
          ← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.leftUnitor g)),
          ← B.vcomp_assoc (B.hcomp2 (B.id2 fR) (B.leftUnitor g)),
          B.triangle fR g]
      rw [B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc,
          ← B.vcomp_assoc (B.assocInv (B.hcomp fR f) fR g)]
      have hUnitNat := assocInv_nat B adj.unit (B.id2 fR) (B.id2 g)
      rw [B.hcomp2_id] at hUnitNat
      rw [hUnitNat, B.vcomp_assoc, ← leftUnitorInv_hcomp B fR g,
          ← B.vcomp_assoc (B.assocInv (B.id1 X) fR g), B.assoc_inv_left, B.vcomp_id_left]
      rw [hcomp2_vcomp_right, hcomp2_vcomp_right, hcomp2_vcomp_right, hcomp2_vcomp_right,
          adj.triangle_right, B.hcomp2_id]
    rw [← hcomp2_vcomp_left, B.vcomp_assoc, hPush, ← B.vcomp_assoc, hRed, B.vcomp_id_left]

private def riftTransportIso {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    {f : Hom1 X Y} {g : Hom1 A Y} {r₁ r₂ : Hom1 A X}
    (K : RightKanLifting B f g r₁) (e : Iso2 B r₂ r₁) :
    RightKanLifting B f g r₂ where
  eps := B.vcomp K.eps (B.hcomp2 (B.id2 f) e.hom)
  factor := fun {h} γ => B.vcomp e.inv (K.factor γ)
  fac_eq := fun {h} γ => by
    rw [← hcomp2_vcomp_left, ← B.vcomp_assoc, B.vcomp_assoc K.eps,
        hcomp2_vcomp_left, e.hom_inv, B.hcomp2_id, B.vcomp_id_right, K.fac_eq]
  fac_uniq := fun {h} γ β hβ => by
    have h1 : B.vcomp K.eps (B.hcomp2 (B.id2 f) (B.vcomp e.hom β)) = γ := by
      rw [← hcomp2_vcomp_left, ← B.vcomp_assoc]
      exact hβ
    have h2 := K.fac_uniq γ (B.vcomp e.hom β) h1
    calc
      β = B.vcomp (B.vcomp e.inv e.hom) β := by rw [e.inv_hom, B.vcomp_id_left]
      _ = B.vcomp e.inv (B.vcomp e.hom β) := by rw [B.vcomp_assoc]
      _ = B.vcomp e.inv (K.factor γ) := by rw [h2]

private theorem riftOfRightAdj_abs {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    {f : Hom1 X Y} {fR : Hom1 Y X} (adj : Adjunction B f fR) (g : Hom1 A Y) :
    IsAbsRightKanLifting B f g (B.hcomp fR g) (riftOfRightAdj B adj g).eps := by
  intro Z k
  let K := riftOfRightAdj B adj (B.hcomp g k)
  let e : Iso2 B (B.hcomp (B.hcomp fR g) k) (B.hcomp fR (B.hcomp g k)) :=
    ⟨B.assoc fR g k, B.assocInv fR g k, B.assoc_inv_left fR g k, B.assoc_inv_right fR g k⟩
  refine ⟨riftTransportIso B K e, ?_⟩
  dsimp only [riftTransportIso, K, e, riftOfRightAdj]
  have hPentRearr :
      B.vcomp (B.assocInv f fR (B.hcomp g k)) (B.hcomp2 (B.id2 f) (B.assoc fR g k)) =
      B.vcomp (B.assoc (B.hcomp f fR) g k)
        (B.vcomp (B.hcomp2 (B.assocInv f fR g) (B.id2 k))
          (B.assocInv f (B.hcomp fR g) k)) := by
    have hPI := pentagon_inv B f fR g k
    have h1 := congrArg (fun x => B.vcomp (B.assoc (B.hcomp f fR) g k)
      (B.vcomp x (B.hcomp2 (B.id2 f) (B.assoc fR g k)))) hPI
    rw [B.vcomp_assoc (B.hcomp2 (B.assocInv f fR g) (B.id2 k)),
        B.vcomp_assoc (B.assocInv f (B.hcomp fR g) k),
        hcomp2_vcomp_left, B.assoc_inv_left, B.hcomp2_id, B.vcomp_id_right,
        B.vcomp_assoc (B.assocInv (B.hcomp f fR) g k),
        ← B.vcomp_assoc (B.assoc (B.hcomp f fR) g k) (B.assocInv (B.hcomp f fR) g k),
        B.assoc_inv_right, B.vcomp_id_left] at h1
    exact h1.symm
  rw [B.vcomp_assoc, B.vcomp_assoc, hPentRearr]
  have hCounitNat := B.assoc_nat adj.counit (B.id2 g) (B.id2 k)
  rw [B.hcomp2_id] at hCounitNat
  rw [← B.vcomp_assoc (B.hcomp2 adj.counit (B.id2 (B.hcomp g k))),
      ← hCounitNat, ← B.vcomp_assoc (B.leftUnitor (B.hcomp g k)),
      ← B.vcomp_assoc (B.leftUnitor (B.hcomp g k)),
      leftUnitor_hcomp B g k, ← B.vcomp_assoc, ← B.vcomp_assoc,
      hcomp2_vcomp_right, hcomp2_vcomp_right]

private theorem rift_unique {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj} (f : Hom1 X Y) (g : Hom1 A Y)
    (r₁ r₂ : Hom1 A X) (K₁ : RightKanLifting B f g r₁) (K₂ : RightKanLifting B f g r₂) :
    ∃ (iso : Iso2 B r₁ r₂),
      B.vcomp K₂.eps (B.hcomp2 (B.id2 f) iso.hom) = K₁.eps ∧
      ∀ (φ : Hom2 r₁ r₂), B.vcomp K₂.eps (B.hcomp2 (B.id2 f) φ) = K₁.eps → φ = iso.hom := by
  let hom := K₂.factor K₁.eps
  let inv := K₁.factor K₂.eps
  have hInvHom : B.vcomp inv hom = B.id2 r₁ := by
    have h1 : B.vcomp K₁.eps (B.hcomp2 (B.id2 f) (B.vcomp inv hom)) = K₁.eps := by
      rw [← hcomp2_vcomp_left, ← B.vcomp_assoc, K₁.fac_eq, K₂.fac_eq]
    have h2 : B.vcomp K₁.eps (B.hcomp2 (B.id2 f) (B.id2 r₁)) = K₁.eps := by
      rw [B.hcomp2_id, B.vcomp_id_right]
    rw [K₁.fac_uniq K₁.eps (B.vcomp inv hom) h1, K₁.fac_uniq K₁.eps (B.id2 r₁) h2]
  have hHomInv : B.vcomp hom inv = B.id2 r₂ := by
    have h1 : B.vcomp K₂.eps (B.hcomp2 (B.id2 f) (B.vcomp hom inv)) = K₂.eps := by
      rw [← hcomp2_vcomp_left, ← B.vcomp_assoc, K₂.fac_eq, K₁.fac_eq]
    have h2 : B.vcomp K₂.eps (B.hcomp2 (B.id2 f) (B.id2 r₂)) = K₂.eps := by
      rw [B.hcomp2_id, B.vcomp_id_right]
    rw [K₂.fac_uniq K₂.eps (B.vcomp hom inv) h1, K₂.fac_uniq K₂.eps (B.id2 r₂) h2]
  refine ⟨⟨hom, inv, hInvHom, hHomInv⟩, K₂.fac_eq K₁.eps, ?_⟩
  intro φ hφ
  exact K₂.fac_uniq K₁.eps φ hφ

/-! ### Section 3: Opposite Bicategories (co / op / coop) for Lift, Ran, Lan -/

private abbrev bicatCo {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) :
    Bicategory Obj Hom1 (fun f g => Hom2 g f) where
  id2 := fun f => B.id2 f
  vcomp := fun β α => B.vcomp α β
  vcomp_id_left := fun α => B.vcomp_id_right α
  vcomp_id_right := fun α => B.vcomp_id_left α
  vcomp_assoc := fun γ β α => (B.vcomp_assoc α β γ).symm
  id1 := B.id1
  hcomp := B.hcomp
  hcomp2 := fun β α => B.hcomp2 β α
  hcomp2_id := B.hcomp2_id
  interchange := fun β₂ β₁ α₂ α₁ => B.interchange β₁ β₂ α₁ α₂
  assoc := B.assocInv
  assocInv := B.assoc
  assoc_inv_left := B.assoc_inv_left
  assoc_inv_right := B.assoc_inv_right
  assoc_nat := fun γ β α => (assocInv_nat B γ β α).symm
  leftUnitor := B.leftUnitorInv
  leftUnitorInv := B.leftUnitor
  leftUnitor_inv_left := B.leftUnitor_inv_left
  leftUnitor_inv_right := B.leftUnitor_inv_right
  leftUnitor_nat := fun α => (leftUnitorInv_nat B α).symm
  rightUnitor := B.rightUnitorInv
  rightUnitorInv := B.rightUnitor
  rightUnitor_inv_left := B.rightUnitor_inv_left
  rightUnitor_inv_right := B.rightUnitor_inv_right
  rightUnitor_nat := fun α => (rightUnitorInv_nat B α).symm
  pentagon := fun k h g f => by
    rw [B.vcomp_assoc]
    exact pentagon_inv B k h g f
  triangle := fun g f => triangle_inv B g f

private abbrev bicatOp {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) :
    Bicategory Obj (fun X Y => Hom1 Y X) (fun f g => Hom2 f g) where
  id2 := fun f => B.id2 f
  vcomp := fun β α => B.vcomp β α
  vcomp_id_left := B.vcomp_id_left
  vcomp_id_right := B.vcomp_id_right
  vcomp_assoc := B.vcomp_assoc
  id1 := B.id1
  hcomp := fun g f => B.hcomp f g
  hcomp2 := fun β α => B.hcomp2 α β
  hcomp2_id := fun g f => B.hcomp2_id f g
  interchange := fun β₂ β₁ α₂ α₁ => B.interchange α₂ α₁ β₂ β₁
  assoc := fun h g f => B.assocInv f g h
  assocInv := fun h g f => B.assoc f g h
  assoc_inv_left := fun h g f => B.assoc_inv_right f g h
  assoc_inv_right := fun h g f => B.assoc_inv_left f g h
  assoc_nat := fun γ β α => assocInv_nat B α β γ
  leftUnitor := B.rightUnitor
  leftUnitorInv := B.rightUnitorInv
  leftUnitor_inv_left := B.rightUnitor_inv_left
  leftUnitor_inv_right := B.rightUnitor_inv_right
  leftUnitor_nat := fun α => B.rightUnitor_nat α
  rightUnitor := B.leftUnitor
  rightUnitorInv := B.leftUnitorInv
  rightUnitor_inv_left := B.leftUnitor_inv_left
  rightUnitor_inv_right := B.leftUnitor_inv_right
  rightUnitor_nat := fun α => B.leftUnitor_nat α
  pentagon := fun k h g f => pentagon_inv B f g h k
  triangle := fun g f => by
    have hT := B.triangle f g
    have h1 := congrArg (fun x => B.vcomp x (B.assocInv f (B.id1 _) g)) hT
    rw [B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right] at h1
    exact h1.symm

private def adjToCo {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} {fL : Hom1 Y X} {f : Hom1 X Y}
    (adj : Adjunction B fL f) : Adjunction (bicatCo B) f fL where
  unit := adj.counit
  counit := adj.unit
  triangle_left := by
    rw [B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc]
    exact adj.triangle_right
  triangle_right := by
    rw [B.vcomp_assoc, B.vcomp_assoc, B.vcomp_assoc]
    exact adj.triangle_left

private def adjToOp {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj} {fL : Hom1 Y X} {f : Hom1 X Y}
    (adj : Adjunction B fL f) : Adjunction (bicatOp B) f fL where
  unit := adj.unit
  counit := adj.counit
  triangle_left := adj.triangle_right
  triangle_right := adj.triangle_left

private def liftOfLeftAdj {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    {f : Hom1 X Y} {fL : Hom1 Y X} (adj : Adjunction B fL f) (g : Hom1 A Y) :
    LeftKanLifting B f g (B.hcomp fL g) :=
  let K := riftOfRightAdj (bicatCo B) (adjToCo B adj) g
  { eta := K.eps
    factor := K.factor
    fac_eq := K.fac_eq
    fac_uniq := K.fac_uniq }

private def ranOfLeftAdj {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    {j : Hom1 X Y} {jL : Hom1 Y X} (adj : Adjunction B jL j) (g : Hom1 X A) :
    RightKanExtension B j g (B.hcomp g jL) :=
  let K := riftOfRightAdj (bicatOp B) (adjToOp B adj) g
  { eps := K.eps
    factor := K.factor
    fac_eq := K.fac_eq
    fac_uniq := K.fac_uniq }

private def lanOfRightAdj {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {A X Y : Obj}
    {j : Hom1 X Y} {jR : Hom1 Y X} (adj : Adjunction B j jR) (g : Hom1 X A) :
    LeftKanExtension B j g (B.hcomp g jR) :=
  let K := riftOfRightAdj (bicatCo (bicatOp B)) (adjToCo (bicatOp B) (adjToOp B adj)) g
  { eta := K.eps
    factor := K.factor
    fac_eq := K.fac_eq
    fac_uniq := K.fac_uniq }

/-! ### Section 4: Exact Converse (Street's Theorem: Abs Rift_f(id) -> Right Adjoint) -/

private def adjOfAbsRiftData {Obj : Type} {Hom1 : Obj → Obj → Type}
    {Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type}
    (B : Bicategory Obj Hom1 Hom2) {X Y : Obj}
    (f : Hom1 X Y) (r : Hom1 Y X)
    (K : RightKanLifting B f (B.id1 Y) r)
    (Kf : RightKanLifting B f (B.hcomp (B.id1 Y) f) (B.hcomp r f))
    (hKf : Kf.eps = B.vcomp (B.hcomp2 K.eps (B.id2 f)) (B.assocInv f r f)) :
    Adjunction B f r :=
  let η : Hom2 (B.id1 X) (B.hcomp r f) := Kf.factor (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
  have hTriL :
      B.vcomp (B.leftUnitor f)
        (B.vcomp (B.hcomp2 K.eps (B.id2 f))
          (B.vcomp (B.assocInv f r f)
            (B.vcomp (B.hcomp2 (B.id2 f) η) (B.rightUnitorInv f)))) = B.id2 f := by
    have hFac : B.vcomp (B.hcomp2 K.eps (B.id2 f))
        (B.vcomp (B.assocInv f r f) (B.hcomp2 (B.id2 f) η)) =
        B.vcomp (B.leftUnitorInv f) (B.rightUnitor f) := by
      rw [← B.vcomp_assoc, ← hKf]
      exact Kf.fac_eq (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f))
    calc
      B.vcomp (B.leftUnitor f)
          (B.vcomp (B.hcomp2 K.eps (B.id2 f))
            (B.vcomp (B.assocInv f r f)
              (B.vcomp (B.hcomp2 (B.id2 f) η) (B.rightUnitorInv f))))
          = B.vcomp (B.leftUnitor f)
              (B.vcomp
                (B.vcomp (B.hcomp2 K.eps (B.id2 f))
                  (B.vcomp (B.assocInv f r f) (B.hcomp2 (B.id2 f) η)))
                (B.rightUnitorInv f)) := by
            rw [B.vcomp_assoc, B.vcomp_assoc]
      _ = B.vcomp (B.leftUnitor f)
            (B.vcomp (B.vcomp (B.leftUnitorInv f) (B.rightUnitor f)) (B.rightUnitorInv f)) := by
            rw [hFac]
      _ = B.id2 f := by
            rw [B.vcomp_assoc, B.rightUnitor_inv_right, B.vcomp_id_right, B.leftUnitor_inv_right]
  have hTriR :
      B.vcomp (B.rightUnitor r)
        (B.vcomp (B.hcomp2 (B.id2 r) K.eps)
          (B.vcomp (B.assoc r f r)
            (B.vcomp (B.hcomp2 η (B.id2 r)) (B.leftUnitorInv r)))) = B.id2 r := by
    let lhs := B.vcomp (B.rightUnitor r)
      (B.vcomp (B.hcomp2 (B.id2 r) K.eps)
        (B.vcomp (B.assoc r f r)
          (B.vcomp (B.hcomp2 η (B.id2 r)) (B.leftUnitorInv r))))
    have hId : B.vcomp K.eps (B.hcomp2 (B.id2 f) (B.id2 r)) = K.eps := by
      rw [B.hcomp2_id, B.vcomp_id_right]
    have hLhs : B.vcomp K.eps (B.hcomp2 (B.id2 f) lhs) = K.eps := by
      dsimp only [lhs]
      rw [← hcomp2_vcomp_left, ← hcomp2_vcomp_left]
      have hRU : B.hcomp2 (B.id2 f) (B.rightUnitor r) =
          B.vcomp (B.rightUnitor (B.hcomp f r)) (B.assocInv f r (B.id1 Y)) := by
        rw [← rightUnitor_hcomp B f r, B.vcomp_assoc, B.assoc_inv_right, B.vcomp_id_right]
      rw [hRU, ← B.vcomp_assoc, ← B.vcomp_assoc, ← B.vcomp_assoc K.eps, ← B.rightUnitor_nat K.eps]
      rw [B.vcomp_assoc, B.vcomp_assoc, ← B.vcomp_assoc (B.assocInv f r (B.id1 Y))]
      have hAN := assocInv_nat B (B.id2 f) (B.id2 r) K.eps
      rw [B.hcomp2_id] at hAN
      rw [hAN, B.vcomp_assoc (B.rightUnitor (B.id1 Y)), ← B.vcomp_assoc (B.hcomp2 K.eps (B.id2 (B.id1 Y))),
          ← B.vcomp_assoc (B.hcomp2 K.eps (B.id2 (B.id1 Y))),
          hcomp2_swap B K.eps K.eps, B.vcomp_assoc,
          ← B.vcomp_assoc (B.rightUnitor (B.id1 Y)),
          ← leftUnitor_id1_eq_rightUnitor_id1 B Y,
          ← B.vcomp_assoc (B.leftUnitor (B.id1 Y)),
          B.leftUnitor_nat K.eps, B.vcomp_assoc, B.vcomp_assoc]
      -- Apply zigzag_whisker_left on (f, r, r, η, K.eps)
      have hZZ := zigzag_whisker_left B f r r η K.eps
      rw [hTriL, B.hcomp2_id] at hZZ
      rw [← B.vcomp_assoc (B.leftUnitor (B.hcomp f r))] at hZZ
      -- Match the exact parenthesization
      calc
        B.vcomp K.eps
            (B.vcomp (B.leftUnitor (B.hcomp f r))
              (B.vcomp (B.hcomp2 K.eps (B.id2 (B.hcomp f r)))
                (B.vcomp (B.assocInv f r (B.hcomp f r))
                  (B.hcomp2 (B.id2 f) (B.vcomp (B.assoc r f r)
                    (B.vcomp (B.hcomp2 η (B.id2 r)) (B.leftUnitorInv r)))))))
            = B.vcomp K.eps
                (B.vcomp
                  (B.vcomp (B.leftUnitor (B.hcomp f r))
                    (B.vcomp (B.hcomp2 K.eps (B.id2 (B.hcomp f r))) (B.assocInv f r (B.hcomp f r))))
                  (B.hcomp2 (B.id2 f) (B.vcomp (B.assoc r f r)
                    (B.vcomp (B.hcomp2 η (B.id2 r)) (B.leftUnitorInv r))))) := by
              rw [B.vcomp_assoc, B.vcomp_assoc]
        _ = B.vcomp K.eps (B.id2 (B.hcomp f r)) := by
              rw [zigzag_whisker_left B f r r η K.eps, hTriL, B.hcomp2_id]
        _ = K.eps := B.vcomp_id_right K.eps
    change lhs = B.id2 r
    rw [K.fac_uniq K.eps lhs hLhs, K.fac_uniq K.eps (B.id2 r) hId]
  { unit := η, counit := K.eps, triangle_left := hTriL, triangle_right := hTriR }

/-! ### Section 5: Concrete Serre Bicategory on FMKernel (Z-Matrices & Kronecker Product) -/

private theorem finSumInt_zero (n : Nat) : finSumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumInt
    rw [ih]
    exact Int.add_zero 0

private theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumInt
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSumInt_add (n : Nat) (f g : Fin n → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSumInt
    dsimp only
    rw [ih]
    omega

private theorem finSumInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSumInt n (fun i => c * f i) = c * finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih =>
    unfold finSumInt
    rw [ih, Int.mul_add]

private theorem finSumInt_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSumInt n (fun i => f i * c) = finSumInt n f * c := by
  induction n with
  | zero => simp [finSumInt]
  | succ k ih =>
    unfold finSumInt
    rw [ih, Int.add_mul]

private theorem finSumInt_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
      finSumInt n (fun j => finSumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = finSumInt n (fun _ => 0)
    exact (finSumInt_zero n).symm
  | succ k ih =>
    change finSumInt k (fun i => finSumInt n (fun j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
        finSumInt n (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) =
      finSumInt n (fun j => finSumInt k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) + f ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih, ← finSumInt_add]

private theorem finSumInt_single_eq (n : Nat) (j : Fin n) (f : Fin n → Int) :
    finSumInt n (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    unfold finSumInt
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hprev : finSumInt k (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) = j then f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) = 0 := by
        rw [finSumInt_congr (g := fun _ => 0)]
        · exact finSumInt_zero k
        · intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := by
            intro heq
            have hv : i.val = j.val := congrArg Fin.val heq
            omega
          simp [hne]
      rw [hprev, hj]
      simp
    · have hlt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjk
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq
        exact hjk (congrArg Fin.val heq).symm
      dsimp only
      rw [if_neg hne, Int.add_zero]
      have hih := ih ⟨j.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [← hih]
      apply finSumInt_congr
      intro i
      by_cases h1 : i = ⟨j.val, hlt⟩
      · subst h1; simp
      · have h2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ j := by
          intro heq
          apply h1
          apply Fin.ext
          exact congrArg (@Fin.val (k + 1)) heq
        simp only [h1, h2, ite_false]

private theorem finSumInt_single_eq' (n : Nat) (j : Fin n) (f : Fin n → Int) :
    finSumInt n (fun i => if j = i then f i else 0) = f j := by
  rw [← finSumInt_single_eq n j f]
  apply finSumInt_congr
  intro i
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun e => h e.symm
    simp [h, h']

private theorem finSumInt_split (a b : Nat) (f : Fin (a + b) → Int) :
    finSumInt (a + b) f =
      finSumInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      finSumInt b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    unfold finSumInt
    rw [Int.add_zero]
    rfl
  | succ k ih =>
    change finSumInt (a + k) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨a + k, Nat.lt_succ_self (a + k)⟩ =
      finSumInt a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (k + 1))⟩) +
      (finSumInt k (fun j => f ⟨a + j.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩) +
        f ⟨a + k, Nat.lt_succ_self (a + k)⟩)
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_assoc]

private theorem finSumInt_prod (a b : Nat) (f : Fin (a * b) → Int) :
    finSumInt (a * b) f =
      finSumInt a (fun i => finSumInt b (fun j =>
        f ⟨i.val * b + j.val, by
          have hi : i.val + 1 ≤ a := i.isLt
          have h1 : i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt (i.val * b)
          have h2 : i.val * b + b = (i.val + 1) * b := by rw [Nat.succ_mul]
          have h3 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
          omega⟩)) := by
  induction a with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    have hcast0 : ∀ (n : Nat) (h : n = 0) (g : Fin n → Int), finSumInt n g = 0 := by
      intro n h g; subst h; rfl
    exact hcast0 (0 * b) h0 f
  | succ k ih =>
    have hmul : (k + 1) * b = k * b + b := Nat.succ_mul k b
    have hcast : ∀ (n m : Nat) (h : n = m) (g : Fin n → Int),
        finSumInt n g = finSumInt m (fun x => g (Fin.cast h.symm x)) := by
      intro n m h g; subst h; rfl
    rw [hcast ((k + 1) * b) (k * b + b) hmul f, finSumInt_split (k * b) b]
    change finSumInt (k * b) _ + finSumInt b _ =
      finSumInt k (fun i => finSumInt b (fun j => f ⟨i.val * b + j.val, _⟩)) +
      finSumInt b (fun j => f ⟨k * b + j.val, _⟩)
    rw [ih]; rfl

private def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

private def matZero (m n : Nat) : Fin m → Fin n → Int :=
  fun _ _ => 0

private theorem matMul_id_left {a b : Nat} (M : Fin b → Fin a → Int) :
    matMul (matId b) M = M := by
  funext i k
  unfold matMul matId
  have h1 : finSumInt b (fun j => (if i = j then (1 : Int) else 0) * M j k) =
      finSumInt b (fun j => if i = j then M j k else 0) := by
    apply finSumInt_congr
    intro j
    by_cases h : i = j <;> simp [h]
  rw [h1, finSumInt_single_eq' b i (fun j => M j k)]

private theorem matMul_id_right {a b : Nat} (M : Fin b → Fin a → Int) :
    matMul M (matId a) = M := by
  funext i k
  unfold matMul matId
  have h1 : finSumInt a (fun j => M i j * (if j = k then (1 : Int) else 0)) =
      finSumInt a (fun j => if j = k then M i j else 0) := by
    apply finSumInt_congr
    intro j
    by_cases h : j = k <;> simp [h]
  rw [h1, finSumInt_single_eq a k (fun j => M i j)]

private theorem matMul_zero_left {a b c : Nat} (M : Fin b → Fin a → Int) :
    matMul (matZero c b) M = matZero c a := by
  funext i k
  unfold matMul matZero
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero b
  · intro j; simp

private theorem matMul_zero_right {a b c : Nat} (M : Fin c → Fin b → Int) :
    matMul M (matZero b a) = matZero c a := by
  funext i k
  unfold matMul matZero
  rw [finSumInt_congr (g := fun _ => 0)]
  · exact finSumInt_zero b
  · intro j; simp

private theorem matMul_assoc {a b c d : Nat}
    (L : Fin d → Fin c → Int) (M : Fin c → Fin b → Int) (N : Fin b → Fin a → Int) :
    matMul (matMul L M) N = matMul L (matMul M N) := by
  funext i l
  unfold matMul
  have h1 : finSumInt b (fun j => finSumInt c (fun k => L i k * M k j) * N j l) =
      finSumInt b (fun j => finSumInt c (fun k => L i k * (M k j * N j l))) := by
    apply finSumInt_congr
    intro j
    rw [← finSumInt_mul_right]
    apply finSumInt_congr
    intro k
    exact Int.mul_assoc (L i k) (M k j) (N j l)
  rw [h1, finSumInt_swap]
  apply finSumInt_congr
  intro k
  rw [finSumInt_mul_left]

private def matKron {a₁ b₁ a₂ b₂ : Nat}
    (M : Fin b₁ → Fin a₁ → Int) (N : Fin b₂ → Fin a₂ → Int) :
    Fin (b₁ * b₂) → Fin (a₁ * a₂) → Int :=
  fun i j =>
    have hb2 : 0 < b₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
    have ha2 : 0 < a₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
    M ⟨i.val / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr i.isLt⟩
      ⟨j.val / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr j.isLt⟩ *
    N ⟨i.val % b₂, Nat.mod_lt i.val hb2⟩
      ⟨j.val % a₂, Nat.mod_lt j.val ha2⟩

private theorem matKron_id (a b : Nat) : matKron (matId a) (matId b) = matId (a * b) := by
  funext i j
  unfold matKron matId
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hq : i.val / b = j.val / b
    · have hr : i.val % b ≠ j.val % b := by
        intro hr
        apply hne
        have hi := Nat.div_add_mod i.val b
        have hj := Nat.div_add_mod j.val b
        rw [hq] at hi
        omega
      have hr' : (⟨i.val % b, Nat.mod_lt i.val hb⟩ : Fin b) ≠ ⟨j.val % b, Nat.mod_lt j.val hb⟩ :=
        fun h => hr (congrArg Fin.val h)
      simp [hij, hr']
    · have hq' : (⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).mpr i.isLt⟩ : Fin a) ≠
          ⟨j.val / b, (Nat.div_lt_iff_lt_mul hb).mpr j.isLt⟩ :=
        fun h => hq (congrArg Fin.val h)
      simp [hij, hq']

private theorem matKron_zero_left {a₁ b₁ a₂ b₂ : Nat} (N : Fin b₂ → Fin a₂ → Int) :
    matKron (matZero b₁ a₁) N = matZero (b₁ * b₂) (a₁ * a₂) := by
  funext i j
  unfold matKron matZero
  simp

private theorem matKron_zero_right {a₁ b₁ a₂ b₂ : Nat} (M : Fin b₁ → Fin a₁ → Int) :
    matKron M (matZero b₂ a₂) = matZero (b₁ * b₂) (a₁ * a₂) := by
  funext i j
  unfold matKron matZero
  simp

private theorem matKron_mul {a₁ b₁ c₁ a₂ b₂ c₂ : Nat}
    (M₂ : Fin c₁ → Fin b₁ → Int) (M₁ : Fin b₁ → Fin a₁ → Int)
    (N₂ : Fin c₂ → Fin b₂ → Int) (N₁ : Fin b₂ → Fin a₂ → Int) :
    matMul (matKron M₂ N₂) (matKron M₁ N₁) = matKron (matMul M₂ M₁) (matMul N₂ N₁) := by
  funext i l
  unfold matMul matKron
  rw [finSumInt_prod b₁ b₂]
  have hc2 : 0 < c₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
  have ha2 : 0 < a₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at l; exact Nat.not_lt_zero _ l.isLt)
  have h1 :
      finSumInt b₁ (fun p => finSumInt b₂ (fun q =>
        let hb2 : 0 < b₂ := Nat.zero_lt_of_lt q.isLt
        let idx := p.val * b₂ + q.val
        (M₂ ⟨i.val / c₂, (Nat.div_lt_iff_lt_mul hc2).mpr i.isLt⟩
            ⟨idx / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr (by
              have hp : p.val + 1 ≤ b₁ := p.isLt
              have hlt1 : p.val * b₂ + q.val < p.val * b₂ + b₂ := Nat.add_lt_add_left q.isLt _
              have hlt2 : p.val * b₂ + b₂ = (p.val + 1) * b₂ := by rw [Nat.succ_mul]
              have hlt3 : (p.val + 1) * b₂ ≤ b₁ * b₂ := Nat.mul_le_mul_right b₂ hp
              omega)⟩ *
          N₂ ⟨i.val % c₂, Nat.mod_lt i.val hc2⟩ ⟨idx % b₂, Nat.mod_lt idx hb2⟩) *
        (M₁ ⟨idx / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr (by
              have hp : p.val + 1 ≤ b₁ := p.isLt
              have hlt1 : p.val * b₂ + q.val < p.val * b₂ + b₂ := Nat.add_lt_add_left q.isLt _
              have hlt2 : p.val * b₂ + b₂ = (p.val + 1) * b₂ := by rw [Nat.succ_mul]
              have hlt3 : (p.val + 1) * b₂ ≤ b₁ * b₂ := Nat.mul_le_mul_right b₂ hp
              omega)⟩
            ⟨l.val / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr l.isLt⟩ *
          N₁ ⟨idx % b₂, Nat.mod_lt idx hb2⟩ ⟨l.val % a₂, Nat.mod_lt l.val ha2⟩))) =
      finSumInt b₁ (fun p =>
        (M₂ ⟨i.val / c₂, (Nat.div_lt_iff_lt_mul hc2).mpr i.isLt⟩ p *
         M₁ p ⟨l.val / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr l.isLt⟩) *
        finSumInt b₂ (fun q =>
          N₂ ⟨i.val % c₂, Nat.mod_lt i.val hc2⟩ q *
          N₁ q ⟨l.val % a₂, Nat.mod_lt l.val ha2⟩)) := by
    apply finSumInt_congr
    intro p
    rw [← finSumInt_mul_left]
    apply finSumInt_congr
    intro q
    have hb2 : 0 < b₂ := Nat.zero_lt_of_lt q.isLt
    have hdiv : (p.val * b₂ + q.val) / b₂ = p.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hb2, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hmod : (p.val * b₂ + q.val) % b₂ = q.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    have hpEq : (⟨(p.val * b₂ + q.val) / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr (by
        have hp : p.val + 1 ≤ b₁ := p.isLt
        have hlt1 : p.val * b₂ + q.val < p.val * b₂ + b₂ := Nat.add_lt_add_left q.isLt _
        have hlt2 : p.val * b₂ + b₂ = (p.val + 1) * b₂ := by rw [Nat.succ_mul]
        have hlt3 : (p.val + 1) * b₂ ≤ b₁ * b₂ := Nat.mul_le_mul_right b₂ hp
        omega)⟩ : Fin b₁) = p := Fin.ext hdiv
    have hqEq : (⟨(p.val * b₂ + q.val) % b₂, Nat.mod_lt _ hb2⟩ : Fin b₂) = q := Fin.ext hmod
    simp only [hpEq, hqEq]
    have hring : ∀ (x y z w : Int), (x * y) * (z * w) = (x * z) * (y * w) := by
      intro x y z w
      rw [Int.mul_assoc, ← Int.mul_assoc y z w, Int.mul_comm y z, Int.mul_assoc z y w, ← Int.mul_assoc]
    exact hring _ _ _ _
  rw [h1, finSumInt_mul_right]

/-- Cast-identity matrix between Fin m and Fin n when m = n (value-preserving). -/
private def matCast {m n : Nat} (_h : m = n) : Fin n → Fin m → Int :=
  fun i j => if i.val = j.val then 1 else 0

private theorem matMul_cast_cast {a b c : Nat} (h1 : a = b) (h2 : b = c) :
    matMul (matCast h2) (matCast h1) = matCast (h1.trans h2) := by
  subst h1; subst h2
  funext i k
  unfold matMul matCast
  have h : finSumInt a (fun j => (if i.val = j.val then (1 : Int) else 0) * (if j.val = k.val then 1 else 0)) =
      finSumInt a (fun j => if i = j then (if j.val = k.val then (1 : Int) else 0) else 0) := by
    apply finSumInt_congr
    intro j
    by_cases heq : i = j
    · subst heq; simp
    · have hne : i.val ≠ j.val := fun e => heq (Fin.ext e)
      simp [heq, hne]
  rw [h, finSumInt_single_eq' a i]

private theorem matCast_rfl (n : Nat) : matCast (rfl : n = n) = matId n := by
  funext i j
  unfold matCast matId
  by_cases h : i = j
  · subst h; simp
  · have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h, hne]

private theorem matKron_cast {a₁ b₁ a₂ b₂ : Nat} (h1 : a₁ = b₁) (h2 : a₂ = b₂) :
    matKron (matCast h1) (matCast h2) = matCast (by rw [h1, h2] : a₁ * a₂ = b₁ * b₂) := by
  subst h1; subst h2
  rw [matCast_rfl, matCast_rfl, matCast_rfl, matKron_id]

private theorem matCast_nat_assoc {a₁ b₁ a₂ b₂ a₃ b₃ : Nat}
    (L : Fin b₃ → Fin a₃ → Int) (M : Fin b₂ → Fin a₂ → Int) (N : Fin b₁ → Fin a₁ → Int) :
    matMul (matCast (Nat.mul_assoc b₃ b₂ b₁)) (matKron (matKron L M) N) =
      matMul (matKron L (matKron M N)) (matCast (Nat.mul_assoc a₃ a₂ a₁)) := by
  funext i j
  unfold matMul matCast matKron
  have hL :
      finSumInt ((b₃ * b₂) * b₁) (fun k =>
        (if i.val = k.val then (1 : Int) else 0) *
          (let hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k; exact Nat.not_lt_zero _ k.isLt)
           let ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
           let k1 : Fin (b₃ * b₂) := ⟨k.val / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr k.isLt⟩
           let j1 : Fin (a₃ * a₂) := ⟨j.val / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr j.isLt⟩
           let hb2 : 0 < b₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k1; exact Nat.not_lt_zero _ k1.isLt)
           let ha2 : 0 < a₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j1; exact Nat.not_lt_zero _ j1.isLt)
           (L ⟨k1.val / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr k1.isLt⟩
              ⟨j1.val / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr j1.isLt⟩ *
            M ⟨k1.val % b₂, Nat.mod_lt k1.val hb2⟩
              ⟨j1.val % a₂, Nat.mod_lt j1.val ha2⟩) *
           N ⟨k.val % b₁, Nat.mod_lt k.val hb1⟩
             ⟨j.val % a₁, Nat.mod_lt j.val ha1⟩)) =
      let i' : Fin ((b₃ * b₂) * b₁) := ⟨i.val, by rw [Nat.mul_assoc]; exact i.isLt⟩
      let hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i'; exact Nat.not_lt_zero _ i'.isLt)
      let ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
      let i1 : Fin (b₃ * b₂) := ⟨i'.val / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr i'.isLt⟩
      let j1 : Fin (a₃ * a₂) := ⟨j.val / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr j.isLt⟩
      let hb2 : 0 < b₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i1; exact Nat.not_lt_zero _ i1.isLt)
      let ha2 : 0 < a₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j1; exact Nat.not_lt_zero _ j1.isLt)
      (L ⟨i1.val / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr i1.isLt⟩
         ⟨j1.val / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr j1.isLt⟩ *
       M ⟨i1.val % b₂, Nat.mod_lt i1.val hb2⟩
         ⟨j1.val % a₂, Nat.mod_lt j1.val ha2⟩) *
      N ⟨i'.val % b₁, Nat.mod_lt i'.val hb1⟩
        ⟨j.val % a₁, Nat.mod_lt j.val ha1⟩ := by
    let i' : Fin ((b₃ * b₂) * b₁) := ⟨i.val, by rw [Nat.mul_assoc]; exact i.isLt⟩
    let fn : Fin ((b₃ * b₂) * b₁) → Int := fun k =>
      let hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k; exact Nat.not_lt_zero _ k.isLt)
      let ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
      let k1 : Fin (b₃ * b₂) := ⟨k.val / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr k.isLt⟩
      let j1 : Fin (a₃ * a₂) := ⟨j.val / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr j.isLt⟩
      let hb2 : 0 < b₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k1; exact Nat.not_lt_zero _ k1.isLt)
      let ha2 : 0 < a₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j1; exact Nat.not_lt_zero _ j1.isLt)
      (L ⟨k1.val / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr k1.isLt⟩
         ⟨j1.val / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr j1.isLt⟩ *
       M ⟨k1.val % b₂, Nat.mod_lt k1.val hb2⟩
         ⟨j1.val % a₂, Nat.mod_lt j1.val ha2⟩) *
      N ⟨k.val % b₁, Nat.mod_lt k.val hb1⟩
        ⟨j.val % a₁, Nat.mod_lt j.val ha1⟩
    refine Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' ((b₃ * b₂) * b₁) i' fn)
    intro k
    by_cases hk : i' = k
    · subst hk; simp [i', fn]
    · have hne : i.val ≠ k.val := fun e => hk (Fin.ext e)
      simp [hk, hne]
  have hR :
      finSumInt (a₃ * (a₂ * a₁)) (fun k =>
        (let hb21 : 0 < b₂ * b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
         let ha21 : 0 < a₂ * a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k; exact Nat.not_lt_zero _ k.isLt)
         let i2 : Fin (b₂ * b₁) := ⟨i.val % (b₂ * b₁), Nat.mod_lt i.val hb21⟩
         let k2 : Fin (a₂ * a₁) := ⟨k.val % (a₂ * a₁), Nat.mod_lt k.val ha21⟩
         let hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i2; exact Nat.not_lt_zero _ i2.isLt)
         let ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k2; exact Nat.not_lt_zero _ k2.isLt)
         L ⟨i.val / (b₂ * b₁), (Nat.div_lt_iff_lt_mul hb21).mpr i.isLt⟩
           ⟨k.val / (a₂ * a₁), (Nat.div_lt_iff_lt_mul ha21).mpr k.isLt⟩ *
         (M ⟨i2.val / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr i2.isLt⟩
            ⟨k2.val / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr k2.isLt⟩ *
          N ⟨i2.val % b₁, Nat.mod_lt i2.val hb1⟩
            ⟨k2.val % a₁, Nat.mod_lt k2.val ha1⟩)) *
        (if k.val = j.val then (1 : Int) else 0)) =
      let j' : Fin (a₃ * (a₂ * a₁)) := ⟨j.val, by rw [← Nat.mul_assoc]; exact j.isLt⟩
      let hb21 : 0 < b₂ * b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
      let ha21 : 0 < a₂ * a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j'; exact Nat.not_lt_zero _ j'.isLt)
      let i2 : Fin (b₂ * b₁) := ⟨i.val % (b₂ * b₁), Nat.mod_lt i.val hb21⟩
      let j2 : Fin (a₂ * a₁) := ⟨j'.val % (a₂ * a₁), Nat.mod_lt j'.val ha21⟩
      let hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i2; exact Nat.not_lt_zero _ i2.isLt)
      let ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j2; exact Nat.not_lt_zero _ j2.isLt)
      L ⟨i.val / (b₂ * b₁), (Nat.div_lt_iff_lt_mul hb21).mpr i.isLt⟩
        ⟨j'.val / (a₂ * a₁), (Nat.div_lt_iff_lt_mul ha21).mpr j'.isLt⟩ *
      (M ⟨i2.val / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr i2.isLt⟩
         ⟨j2.val / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr j2.isLt⟩ *
       N ⟨i2.val % b₁, Nat.mod_lt i2.val hb1⟩
         ⟨j2.val % a₁, Nat.mod_lt j2.val ha1⟩) := by
    let j' : Fin (a₃ * (a₂ * a₁)) := ⟨j.val, by rw [← Nat.mul_assoc]; exact j.isLt⟩
    let fn : Fin (a₃ * (a₂ * a₁)) → Int := fun k =>
      let hb21 : 0 < b₂ * b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
      let ha21 : 0 < a₂ * a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k; exact Nat.not_lt_zero _ k.isLt)
      let i2 : Fin (b₂ * b₁) := ⟨i.val % (b₂ * b₁), Nat.mod_lt i.val hb21⟩
      let k2 : Fin (a₂ * a₁) := ⟨k.val % (a₂ * a₁), Nat.mod_lt k.val ha21⟩
      let hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i2; exact Nat.not_lt_zero _ i2.isLt)
      let ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k2; exact Nat.not_lt_zero _ k2.isLt)
      L ⟨i.val / (b₂ * b₁), (Nat.div_lt_iff_lt_mul hb21).mpr i.isLt⟩
        ⟨k.val / (a₂ * a₁), (Nat.div_lt_iff_lt_mul ha21).mpr k.isLt⟩ *
      (M ⟨i2.val / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr i2.isLt⟩
         ⟨k2.val / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr k2.isLt⟩ *
       N ⟨i2.val % b₁, Nat.mod_lt i2.val hb1⟩
         ⟨k2.val % a₁, Nat.mod_lt k2.val ha1⟩)
    refine Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq (a₃ * (a₂ * a₁)) j' fn)
    intro k
    by_cases hk : k = j'
    · subst hk; simp [j', fn]
    · have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
      simp [hk, hne]
  rw [hL, hR]
  -- Now compare the div/mod arithmetic identities!
  have hdiv_div : ∀ (x y z : Nat), (x / z) / y = x / (y * z) := fun x y z => by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hmod_div : ∀ (x y z : Nat), 0 < y → 0 < z → (x % (y * z)) / z = (x / z) % y := by
    intro x y z hy hz
    have h1 : x = (x / (y * z)) * (y * z) + x % (y * z) := by
      have hm := Nat.div_add_mod x (y * z)
      rw [Nat.mul_comm] at hm
      exact hm.symm
    have h2 : x / z = (x / (y * z)) * y + (x % (y * z)) / z := by
      conv => lhs; rw [h1]
      rw [← Nat.mul_assoc, Nat.mul_comm _ z, Nat.mul_add_div hz]
    have hlt : (x % (y * z)) / z < y :=
      (Nat.div_lt_iff_lt_mul hz).mpr (Nat.mod_lt x (Nat.mul_pos hy hz))
    rw [h2, Nat.mul_comm _ y, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hmod_mod : ∀ (x y z : Nat), (x % (y * z)) % z = x % z :=
    fun x y z => Nat.mod_mul_left_mod x y z
  have hb1 : 0 < b₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
  have ha1 : 0 < a₁ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
  have hb2 : 0 < b₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
  have ha2 : 0 < a₂ := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero, Nat.zero_mul] at j; exact Nat.not_lt_zero _ j.isLt)
  have hL1 : (⟨(i.val / b₁) / b₂, (Nat.div_lt_iff_lt_mul hb2).mpr ((Nat.div_lt_iff_lt_mul hb1).mpr (by rw [Nat.mul_assoc]; exact i.isLt))⟩ : Fin b₃) =
      ⟨i.val / (b₂ * b₁), (Nat.div_lt_iff_lt_mul (Nat.mul_pos hb2 hb1)).mpr i.isLt⟩ :=
    Fin.ext (hdiv_div i.val b₂ b₁)
  have hL2 : (⟨(j.val / a₁) / a₂, (Nat.div_lt_iff_lt_mul ha2).mpr ((Nat.div_lt_iff_lt_mul ha1).mpr j.isLt)⟩ : Fin a₃) =
      ⟨j.val / (a₂ * a₁), (Nat.div_lt_iff_lt_mul (Nat.mul_pos ha2 ha1)).mpr (by rw [← Nat.mul_assoc]; exact j.isLt)⟩ :=
    Fin.ext (hdiv_div j.val a₂ a₁)
  have hM1 : (⟨(i.val / b₁) % b₂, Nat.mod_lt _ hb2⟩ : Fin b₂) =
      ⟨(i.val % (b₂ * b₁)) / b₁, (Nat.div_lt_iff_lt_mul hb1).mpr (Nat.mod_lt _ (Nat.mul_pos hb2 hb1))⟩ :=
    Fin.ext (hmod_div i.val b₂ b₁ hb2 hb1).symm
  have hM2 : (⟨(j.val / a₁) % a₂, Nat.mod_lt _ ha2⟩ : Fin a₂) =
      ⟨(j.val % (a₂ * a₁)) / a₁, (Nat.div_lt_iff_lt_mul ha1).mpr (Nat.mod_lt _ (Nat.mul_pos ha2 ha1))⟩ :=
    Fin.ext (hmod_div j.val a₂ a₁ ha2 ha1).symm
  have hN1 : (⟨i.val % b₁, Nat.mod_lt _ hb1⟩ : Fin b₁) =
      ⟨(i.val % (b₂ * b₁)) % b₁, Nat.mod_lt _ hb1⟩ :=
    Fin.ext (hmod_mod i.val b₂ b₁).symm
  have hN2 : (⟨j.val % a₁, Nat.mod_lt _ ha1⟩ : Fin a₁) =
      ⟨(j.val % (a₂ * a₁)) % a₁, Nat.mod_lt _ ha1⟩ :=
    Fin.ext (hmod_mod j.val a₂ a₁).symm
  simp only [hL1, hL2, hM1, hM2, hN1, hN2]
  exact Int.mul_assoc _ _ _

private theorem matCast_nat_leftUnitor {a b : Nat} (M : Fin b → Fin a → Int) :
    matMul (matCast (Nat.one_mul b)) (matKron (matId 1) M) =
      matMul M (matCast (Nat.one_mul a)) := by
  funext i j
  unfold matMul matCast matKron matId
  have hjLt : j.val < a := Nat.lt_of_lt_of_eq j.isLt (Nat.one_mul a)
  have hL :
      finSumInt (1 * b) (fun k =>
        (if i.val = k.val then (1 : Int) else 0) *
          (let hb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k; exact Nat.not_lt_zero _ k.isLt)
           let ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
           (if (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb).mpr k.isLt⟩ : Fin 1) =
               ⟨j.val / a, (Nat.div_lt_iff_lt_mul ha).mpr j.isLt⟩ then (1 : Int) else 0) *
           M ⟨k.val % b, Nat.mod_lt k.val hb⟩ ⟨j.val % a, Nat.mod_lt j.val ha⟩)) =
      M i ⟨j.val, hjLt⟩ := by
    let i' : Fin (1 * b) := ⟨i.val, by rw [Nat.one_mul]; exact i.isLt⟩
    refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' (1 * b) i'
      (fun k =>
        let hb : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at k; exact Nat.not_lt_zero _ k.isLt)
        let ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
        (if (⟨k.val / b, (Nat.div_lt_iff_lt_mul hb).mpr k.isLt⟩ : Fin 1) =
            ⟨j.val / a, (Nat.div_lt_iff_lt_mul ha).mpr j.isLt⟩ then (1 : Int) else 0) *
        M ⟨k.val % b, Nat.mod_lt k.val hb⟩ ⟨j.val % a, Nat.mod_lt j.val ha⟩))) ?_
    · intro k
      by_cases hk : i' = k
      · subst hk; simp [i']
      · have hne : i.val ≠ k.val := fun e => hk (Fin.ext e)
        simp [hk, hne]
    · simp only [i']
      have hb : 0 < b := Nat.zero_lt_of_lt i.isLt
      have ha : 0 < a := Nat.zero_lt_of_lt hjLt
      have h1 : (⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.one_mul]; exact i.isLt)⟩ : Fin 1) =
          ⟨j.val / a, (Nat.div_lt_iff_lt_mul ha).mpr j.isLt⟩ := by
        apply Fin.ext
        have hia : i.val / b < 1 := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.one_mul]; exact i.isLt)
        have hja : j.val / a < 1 := (Nat.div_lt_iff_lt_mul ha).mpr j.isLt
        omega
      have hiMod : (⟨i.val % b, Nat.mod_lt i.val hb⟩ : Fin b) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hjMod : (⟨j.val % a, Nat.mod_lt j.val ha⟩ : Fin a) = ⟨j.val, hjLt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hjLt)
      simp [h1, hiMod, hjMod]
  have hR :
      finSumInt a (fun k => M i k * (if k.val = j.val then (1 : Int) else 0)) =
      M i ⟨j.val, hjLt⟩ := by
    let j' : Fin a := ⟨j.val, hjLt⟩
    refine Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq a j' (fun k => M i k))
    intro k
    by_cases hk : k = j'
    · subst hk; simp [j']
    · have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
      simp [hk, hne]
  rw [hL, hR]

private theorem matCast_nat_rightUnitor {a b : Nat} (M : Fin b → Fin a → Int) :
    matMul (matCast (Nat.mul_one b)) (matKron M (matId 1)) =
      matMul M (matCast (Nat.mul_one a)) := by
  funext i j
  unfold matMul matCast matKron matId
  have hjLt : j.val < a := Nat.lt_of_lt_of_eq j.isLt (Nat.mul_one a)
  have hL :
      finSumInt (b * 1) (fun k =>
        (if i.val = k.val then (1 : Int) else 0) *
          (M ⟨k.val / 1, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_one)).mpr k.isLt⟩
             ⟨j.val / 1, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_one)).mpr j.isLt⟩ *
           (if (⟨k.val % 1, Nat.mod_lt k.val Nat.zero_lt_one⟩ : Fin 1) =
               ⟨j.val % 1, Nat.mod_lt j.val Nat.zero_lt_one⟩ then (1 : Int) else 0))) =
      M i ⟨j.val, hjLt⟩ := by
    let i' : Fin (b * 1) := ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩
    refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' (b * 1) i'
      (fun k =>
        M ⟨k.val / 1, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_one)).mpr k.isLt⟩
          ⟨j.val / 1, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_one)).mpr j.isLt⟩ *
        (if (⟨k.val % 1, Nat.mod_lt k.val Nat.zero_lt_one⟩ : Fin 1) =
            ⟨j.val % 1, Nat.mod_lt j.val Nat.zero_lt_one⟩ then (1 : Int) else 0)))) ?_
    · intro k
      by_cases hk : i' = k
      · subst hk; simp [i']
      · have hne : i.val ≠ k.val := fun e => hk (Fin.ext e)
        simp [hk, hne]
    · simp only [i']
      have hMod : (⟨i.val % 1, Nat.mod_lt i.val Nat.zero_lt_one⟩ : Fin 1) =
          ⟨j.val % 1, Nat.mod_lt j.val Nat.zero_lt_one⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_one, Nat.mod_one]
      simp [hMod]
  have hR :
      finSumInt a (fun k => M i k * (if k.val = j.val then (1 : Int) else 0)) =
      M i ⟨j.val, hjLt⟩ := by
    let j' : Fin a := ⟨j.val, hjLt⟩
    refine Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq a j' (fun k => M i k))
    intro k
    by_cases hk : k = j'
    · subst hk; simp [j']
    · have hne : k.val ≠ j.val := fun e => hk (Fin.ext e)
      simp [hk, hne]
  rw [hL, hR]

/-! ### FMHom2 Casting Helpers & Concrete Serre Bicategory Construction -/

private def fmHom2OfMat {P Q : FMKernel} (h : P.shift = Q.shift)
    (M : Fin Q.rank → Fin P.rank → Int) : FMHom2 P Q := by
  unfold FMHom2
  rw [if_pos h]
  exact M

private def matOfFMHom2 {P Q : FMKernel} (h : P.shift = Q.shift)
    (α : FMHom2 P Q) : Fin Q.rank → Fin P.rank → Int := by
  unfold FMHom2 at α
  rw [if_pos h] at α
  exact α

private theorem matOfFMHom2_fmHom2OfMat {P Q : FMKernel} (h : P.shift = Q.shift)
    (M : Fin Q.rank → Fin P.rank → Int) :
    matOfFMHom2 h (fmHom2OfMat h M) = M := by
  unfold matOfFMHom2 fmHom2OfMat
  have h1 : ∀ (T : Type) (heq : T = (Fin Q.rank → Fin P.rank → Int)),
      Eq.mp heq (Eq.mpr heq M) = M := by
    intro T heq; subst heq; rfl
  exact h1 _ _

private theorem fmHom2_ext_eq {P Q : FMKernel} (h : P.shift = Q.shift)
    {α β : FMHom2 P Q} (hM : matOfFMHom2 h α = matOfFMHom2 h β) : α = β := by
  unfold matOfFMHom2 at hM
  unfold FMHom2 at α β
  have h1 : ∀ (T : Type) (heq : T = (Fin Q.rank → Fin P.rank → Int)) (x y : T),
      Eq.mp heq x = Eq.mp heq y → x = y := by
    intro T heq x y hxy; subst heq; exact hxy
  exact h1 _ _ α β hM

private theorem fmHom2_ext_ne {P Q : FMKernel} (h : P.shift ≠ Q.shift)
    (α β : FMHom2 P Q) : α = β := by
  unfold FMHom2 at α β
  have h1 : ∀ (T : Type) (heq : T = PUnit) (x y : T), x = y := by
    intro T heq x y; subst heq; cases x; cases y; rfl
  exact h1 _ (if_neg h) α β

private theorem matOfFMHom2_id2 (P : FMKernel) :
    matOfFMHom2 (rfl : P.shift = P.shift) (fmId2 P) = matId P.rank := by
  unfold matOfFMHom2 fmId2 matId
  have h1 : ∀ (T : Type) (heq : T = (Fin P.rank → Fin P.rank → Int))
      (M : Fin P.rank → Fin P.rank → Int), Eq.mp heq (Eq.mpr heq M) = M := by
    intro T heq M; subst heq; rfl
  exact h1 _ _ _

private theorem matOfFMHom2_vcomp_eq {P Q R : FMKernel}
    (hpq : P.shift = Q.shift) (hqr : Q.shift = R.shift)
    (β : FMHom2 Q R) (α : FMHom2 P Q) :
    matOfFMHom2 (hpq.trans hqr) (fmVcomp β α) =
      matMul (matOfFMHom2 hqr β) (matOfFMHom2 hpq α) := by
  unfold fmVcomp matOfFMHom2
  simp only [hpq, hqr, dite_true]
  have h1 : ∀ (T : Type) (heq : T = (Fin R.rank → Fin P.rank → Int))
      (M : Fin R.rank → Fin P.rank → Int), Eq.mp heq (Eq.mpr heq M) = M := by
    intro T heq M; subst heq; rfl
  exact h1 _ _ _

private theorem matOfFMHom2_vcomp_ne {P Q R : FMKernel}
    (hpq : P.shift ≠ Q.shift) (hpr : P.shift = R.shift)
    (β : FMHom2 Q R) (α : FMHom2 P Q) :
    matOfFMHom2 hpr (fmVcomp β α) = matZero R.rank P.rank := by
  unfold fmVcomp matOfFMHom2 matZero
  rw [dif_neg hpq, dif_pos hpr]
  have h1 : ∀ (T : Type) (heq : T = (Fin R.rank → Fin P.rank → Int))
      (M : Fin R.rank → Fin P.rank → Int), Eq.mp heq (Eq.mpr heq M) = M := by
    intro T heq M; subst heq; rfl
  exact h1 _ _ _

private def fmHcomp2 (dY : Int) {Q₁ Q₂ P₁ P₂ : FMKernel}
    (β : FMHom2 Q₁ Q₂) (α : FMHom2 P₁ P₂) : FMHom2 (fmHcomp dY Q₁ P₁) (fmHcomp dY Q₂ P₂) :=
  if h : Q₁.shift = Q₂.shift ∧ P₁.shift = P₂.shift then
    fmHom2OfMat (by unfold fmHcomp; dsimp only; rw [h.1, h.2])
      (matKron (matOfFMHom2 h.1 β) (matOfFMHom2 h.2 α))
  else
    if hEq : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift then
      fmHom2OfMat hEq (matZero _ _)
    else by
      unfold FMHom2
      rw [if_neg hEq]
      exact PUnit.unit

private theorem matOfFMHom2_hcomp2_eq (dY : Int) {Q₁ Q₂ P₁ P₂ : FMKernel}
    (hq : Q₁.shift = Q₂.shift) (hp : P₁.shift = P₂.shift)
    (β : FMHom2 Q₁ Q₂) (α : FMHom2 P₁ P₂) :
    matOfFMHom2 (by unfold fmHcomp; dsimp only; rw [hq, hp] : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift)
      (fmHcomp2 dY β α) = matKron (matOfFMHom2 hq β) (matOfFMHom2 hp α) := by
  unfold fmHcomp2
  have h : Q₁.shift = Q₂.shift ∧ P₁.shift = P₂.shift := ⟨hq, hp⟩
  rw [dif_pos h]
  exact matOfFMHom2_fmHom2OfMat _ _

private theorem matOfFMHom2_hcomp2_ne (dY : Int) {Q₁ Q₂ P₁ P₂ : FMKernel}
    (hne : ¬(Q₁.shift = Q₂.shift ∧ P₁.shift = P₂.shift))
    (hEq : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift)
    (β : FMHom2 Q₁ Q₂) (α : FMHom2 P₁ P₂) :
    matOfFMHom2 hEq (fmHcomp2 dY β α) = matZero _ _ := by
  unfold fmHcomp2
  rw [dif_neg hne, dif_pos hEq]
  exact matOfFMHom2_fmHom2OfMat _ _

private def fmCast2 {P Q : FMKernel} (hr : P.rank = Q.rank) (hs : P.shift = Q.shift) :
    FMHom2 P Q :=
  fmHom2OfMat hs (matCast hr)

private theorem fmVcomp_id_left_aux {P Q : FMKernel} (α : FMHom2 P Q) :
    fmVcomp (fmId2 Q) α = α := by
  by_cases hpq : P.shift = Q.shift
  · apply fmHom2_ext_eq hpq
    rw [matOfFMHom2_vcomp_eq hpq rfl, matOfFMHom2_id2, matMul_id_left]
  · exact fmHom2_ext_ne hpq _ _

private theorem fmVcomp_id_right_aux {P Q : FMKernel} (α : FMHom2 P Q) :
    fmVcomp α (fmId2 P) = α := by
  by_cases hpq : P.shift = Q.shift
  · apply fmHom2_ext_eq hpq
    rw [matOfFMHom2_vcomp_eq rfl hpq, matOfFMHom2_id2, matMul_id_right]
  · exact fmHom2_ext_ne hpq _ _

private theorem fmVcomp_assoc_aux {P Q R S : FMKernel}
    (γ : FMHom2 R S) (β : FMHom2 Q R) (α : FMHom2 P Q) :
    fmVcomp (fmVcomp γ β) α = fmVcomp γ (fmVcomp β α) := by
  by_cases hps : P.shift = S.shift
  · apply fmHom2_ext_eq hps
    by_cases hpq : P.shift = Q.shift
    · by_cases hqr : Q.shift = R.shift
      · have hrs : R.shift = S.shift := (hpq.trans hqr).symm.trans hps
        rw [matOfFMHom2_vcomp_eq hpq (hqr.trans hrs), matOfFMHom2_vcomp_eq hqr hrs,
            matOfFMHom2_vcomp_eq (hpq.trans hqr) hrs, matOfFMHom2_vcomp_eq hpq hqr,
            matMul_assoc]
      · have hqs : Q.shift = S.shift := hpq.symm.trans hps
        have hpr : P.shift ≠ R.shift := fun h => hqr (hpq.symm.trans h)
        rw [matOfFMHom2_vcomp_eq hpq hqs, matOfFMHom2_vcomp_ne hqr hqs,
            matOfFMHom2_vcomp_ne hpr hps, matMul_zero_left]
    · rw [matOfFMHom2_vcomp_ne hpq hps]
      by_cases hpr : P.shift = R.shift
      · have hrs : R.shift = S.shift := hpr.symm.trans hps
        rw [matOfFMHom2_vcomp_eq hpr hrs, matOfFMHom2_vcomp_ne hpq hpr, matMul_zero_right]
      · rw [matOfFMHom2_vcomp_ne hpr hps]
  · exact fmHom2_ext_ne hps _ _

private theorem fmInterchange_aux (dY : Int)
    {Q₁ Q₂ Q₃ P₁ P₂ P₃ : FMKernel}
    (β₂ : FMHom2 Q₂ Q₃) (β₁ : FMHom2 Q₁ Q₂) (α₂ : FMHom2 P₂ P₃) (α₁ : FMHom2 P₁ P₂) :
    fmVcomp (fmHcomp2 dY β₂ α₂) (fmHcomp2 dY β₁ α₁) =
      fmHcomp2 dY (fmVcomp β₂ β₁) (fmVcomp α₂ α₁) := by
  by_cases h13 : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₃ P₃).shift
  · apply fmHom2_ext_eq h13
    by_cases hq12 : Q₁.shift = Q₂.shift
    · by_cases hq23 : Q₂.shift = Q₃.shift
      · by_cases hp12 : P₁.shift = P₂.shift
        · by_cases hp23 : P₂.shift = P₃.shift
          · have h12 : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift := by
              unfold fmHcomp; dsimp only; rw [hq12, hp12]
            have h23 : (fmHcomp dY Q₂ P₂).shift = (fmHcomp dY Q₃ P₃).shift := by
              unfold fmHcomp; dsimp only; rw [hq23, hp23]
            rw [matOfFMHom2_vcomp_eq h12 h23,
                matOfFMHom2_hcomp2_eq dY hq23 hp23, matOfFMHom2_hcomp2_eq dY hq12 hp12,
                matOfFMHom2_hcomp2_eq dY (hq12.trans hq23) (hp12.trans hp23),
                matOfFMHom2_vcomp_eq hq12 hq23, matOfFMHom2_vcomp_eq hp12 hp23]
            dsimp only [fmHcomp]
            exact matKron_mul _ _ _ _
          · -- hp23 false, hq12, hq23, hp12 true => h13 forces P₁ = P₃, contradicting hp23
            have hp13 : P₁.shift = P₃.shift := by unfold fmHcomp at h13; dsimp only at h13; omega
            exact False.elim (hp23 (hp12.symm.trans hp13))
        · -- hp12 false
          have hne1 : ¬(Q₁.shift = Q₂.shift ∧ P₁.shift = P₂.shift) := fun h => hp12 h.2
          have hL : matOfFMHom2 h13 (fmVcomp (fmHcomp2 dY β₂ α₂) (fmHcomp2 dY β₁ α₁)) = matZero _ _ := by
            by_cases h12 : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift
            · have h23 : (fmHcomp dY Q₂ P₂).shift = (fmHcomp dY Q₃ P₃).shift := h12.symm.trans h13
              rw [matOfFMHom2_vcomp_eq h12 h23, matOfFMHom2_hcomp2_ne dY hne1 h12, matMul_zero_right]
            · rw [matOfFMHom2_vcomp_ne h12 h13]
          have hR : matOfFMHom2 h13 (fmHcomp2 dY (fmVcomp β₂ β₁) (fmVcomp α₂ α₁)) = matZero _ _ := by
            by_cases hboth : Q₁.shift = Q₃.shift ∧ P₁.shift = P₃.shift
            · rw [matOfFMHom2_hcomp2_eq dY hboth.1 hboth.2, matOfFMHom2_vcomp_ne hp12 hboth.2,
                  matKron_zero_right]
              rfl
            · rw [matOfFMHom2_hcomp2_ne dY hboth h13]
          rw [hL, hR]
      · -- hq23 false
        have hne2 : ¬(Q₂.shift = Q₃.shift ∧ P₂.shift = P₃.shift) := fun h => hq23 h.1
        have hL : matOfFMHom2 h13 (fmVcomp (fmHcomp2 dY β₂ α₂) (fmHcomp2 dY β₁ α₁)) = matZero _ _ := by
          by_cases h12 : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift
          · have h23 : (fmHcomp dY Q₂ P₂).shift = (fmHcomp dY Q₃ P₃).shift := h12.symm.trans h13
            rw [matOfFMHom2_vcomp_eq h12 h23, matOfFMHom2_hcomp2_ne dY hne2 h23, matMul_zero_left]
          · rw [matOfFMHom2_vcomp_ne h12 h13]
        have hR : matOfFMHom2 h13 (fmHcomp2 dY (fmVcomp β₂ β₁) (fmVcomp α₂ α₁)) = matZero _ _ := by
          have hq13 : Q₁.shift ≠ Q₃.shift := fun h => hq23 (hq12.symm.trans h)
          have hne : ¬(Q₁.shift = Q₃.shift ∧ P₁.shift = P₃.shift) := fun h => hq13 h.1
          rw [matOfFMHom2_hcomp2_ne dY hne h13]
        rw [hL, hR]
    · -- hq12 false
      have hne1 : ¬(Q₁.shift = Q₂.shift ∧ P₁.shift = P₂.shift) := fun h => hq12 h.1
      have hL : matOfFMHom2 h13 (fmVcomp (fmHcomp2 dY β₂ α₂) (fmHcomp2 dY β₁ α₁)) = matZero _ _ := by
        by_cases h12 : (fmHcomp dY Q₁ P₁).shift = (fmHcomp dY Q₂ P₂).shift
        · have h23 : (fmHcomp dY Q₂ P₂).shift = (fmHcomp dY Q₃ P₃).shift := h12.symm.trans h13
          rw [matOfFMHom2_vcomp_eq h12 h23, matOfFMHom2_hcomp2_ne dY hne1 h12, matMul_zero_right]
        · rw [matOfFMHom2_vcomp_ne h12 h13]
      have hR : matOfFMHom2 h13 (fmHcomp2 dY (fmVcomp β₂ β₁) (fmVcomp α₂ α₁)) = matZero _ _ := by
        by_cases hboth : Q₁.shift = Q₃.shift ∧ P₁.shift = P₃.shift
        · rw [matOfFMHom2_hcomp2_eq dY hboth.1 hboth.2, matOfFMHom2_vcomp_ne hq12 hboth.1,
              matKron_zero_left]
          rfl
        · rw [matOfFMHom2_hcomp2_ne dY hboth h13]
      rw [hL, hR]
  · exact fmHom2_ext_ne h13 _ _

private def fmBicat : Bicategory Int (fun _ _ => FMKernel) (fun P Q => FMHom2 P Q) where
  id2 := fun P => fmId2 P
  vcomp := fun β α => fmVcomp β α
  vcomp_id_left := fun α => fmVcomp_id_left_aux α
  vcomp_id_right := fun α => fmVcomp_id_right_aux α
  vcomp_assoc := fun γ β α => fmVcomp_assoc_aux γ β α
  id1 := fun dX => fmId1 dX
  hcomp := fun {_ dY _} Q P => fmHcomp dY Q P
  hcomp2 := fun {_ dY _ _ _ _ _} β α => fmHcomp2 dY β α
  hcomp2_id := fun {_ dY _} Q P => by
    apply fmHom2_ext_eq rfl
    rw [matOfFMHom2_hcomp2_eq dY rfl rfl, matOfFMHom2_id2, matOfFMHom2_id2,
        matOfFMHom2_id2, matKron_id]
    rfl
  interchange := fun {_ dY _ _ _ _ _ _ _} β₂ β₁ α₂ α₁ => fmInterchange_aux dY β₂ β₁ α₂ α₁
  assoc := fun {_ dX dY _} H G F =>
    fmCast2 (Nat.mul_assoc H.rank G.rank F.rank) (by unfold fmHcomp; dsimp only; omega)
  assocInv := fun {_ dX dY _} H G F =>
    fmCast2 (Nat.mul_assoc H.rank G.rank F.rank).symm (by unfold fmHcomp; dsimp only; omega)
  assoc_inv_left := fun {_ dX dY _} H G F => by
    apply fmHom2_ext_eq rfl
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by dsimp only [fmHcomp]; omega) (by dsimp only [fmHcomp]; omega),
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_id2]
    dsimp only [fmHcomp]
    rw [matMul_cast_cast, matCast_rfl]
  assoc_inv_right := fun {_ dX dY _} H G F => by
    apply fmHom2_ext_eq rfl
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by dsimp only [fmHcomp]; omega) (by dsimp only [fmHcomp]; omega),
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_id2]
    dsimp only [fmHcomp]
    rw [matMul_cast_cast, matCast_rfl]
  assoc_nat := fun {_ dX dY _ H₁ H₂ G₁ G₂ F₁ F₂} γ β α => by
    by_cases h12 : (fmHcomp dX (fmHcomp dY H₁ G₁) F₁).shift = (fmHcomp dY H₂ (fmHcomp dX G₂ F₂)).shift
    · apply fmHom2_ext_eq h12
      by_cases hAll : H₁.shift = H₂.shift ∧ G₁.shift = G₂.shift ∧ F₁.shift = F₂.shift
      · rcases hAll with ⟨hH, hG, hF⟩
        have hHG : (fmHcomp dY H₁ G₁).shift = (fmHcomp dY H₂ G₂).shift := by unfold fmHcomp; dsimp only; omega
        have hGF : (fmHcomp dX G₁ F₁).shift = (fmHcomp dX G₂ F₂).shift := by unfold fmHcomp; dsimp only; omega
        have hS1 : (fmHcomp dX (fmHcomp dY H₁ G₁) F₁).shift = (fmHcomp dX (fmHcomp dY H₂ G₂) F₂).shift := by
          unfold fmHcomp; dsimp only; omega
        have hS2 : (fmHcomp dX (fmHcomp dY H₂ G₂) F₂).shift = (fmHcomp dY H₂ (fmHcomp dX G₂ F₂)).shift := by
          unfold fmHcomp; dsimp only; omega
        have hS3 : (fmHcomp dX (fmHcomp dY H₁ G₁) F₁).shift = (fmHcomp dY H₁ (fmHcomp dX G₁ F₁)).shift := by
          unfold fmHcomp; dsimp only; omega
        have hS4 : (fmHcomp dY H₁ (fmHcomp dX G₁ F₁)).shift = (fmHcomp dY H₂ (fmHcomp dX G₂ F₂)).shift := by
          unfold fmHcomp; dsimp only; omega
        unfold fmCast2
        rw [matOfFMHom2_vcomp_eq hS1 hS2, matOfFMHom2_fmHom2OfMat,
            matOfFMHom2_hcomp2_eq dX hHG hF, matOfFMHom2_hcomp2_eq dY hH hG,
            matOfFMHom2_vcomp_eq hS3 hS4, matOfFMHom2_fmHom2OfMat,
            matOfFMHom2_hcomp2_eq dY hH hGF, matOfFMHom2_hcomp2_eq dX hG hF]
        exact matCast_nat_assoc _ _ _
      · -- At least one of hH, hG, hF is false => both sides are zero!
        have hS1 : (fmHcomp dX (fmHcomp dY H₁ G₁) F₁).shift = (fmHcomp dX (fmHcomp dY H₂ G₂) F₂).shift := by
          unfold fmHcomp at h12 ⊢; dsimp only at h12 ⊢; omega
        have hS2 : (fmHcomp dX (fmHcomp dY H₂ G₂) F₂).shift = (fmHcomp dY H₂ (fmHcomp dX G₂ F₂)).shift := by
          unfold fmHcomp; dsimp only; omega
        have hS3 : (fmHcomp dX (fmHcomp dY H₁ G₁) F₁).shift = (fmHcomp dY H₁ (fmHcomp dX G₁ F₁)).shift := by
          unfold fmHcomp; dsimp only; omega
        have hS4 : (fmHcomp dY H₁ (fmHcomp dX G₁ F₁)).shift = (fmHcomp dY H₂ (fmHcomp dX G₂ F₂)).shift := by
          unfold fmHcomp at h12 ⊢; dsimp only at h12 ⊢; omega
        unfold fmCast2
        rw [matOfFMHom2_vcomp_eq hS1 hS2, matOfFMHom2_fmHom2OfMat,
            matOfFMHom2_vcomp_eq hS3 hS4, matOfFMHom2_fmHom2OfMat]
        have hL0 : matOfFMHom2 hS1 (fmHcomp2 dX (fmHcomp2 dY γ β) α) = matZero _ _ := by
          by_cases h1 : (fmHcomp dY H₁ G₁).shift = (fmHcomp dY H₂ G₂).shift ∧ F₁.shift = F₂.shift
          · have hneHG : ¬(H₁.shift = H₂.shift ∧ G₁.shift = G₂.shift) := fun h => hAll ⟨h.1, h.2, h1.2⟩
            rw [matOfFMHom2_hcomp2_eq dX h1.1 h1.2, matOfFMHom2_hcomp2_ne dY hneHG h1.1, matKron_zero_left]; rfl
          · rw [matOfFMHom2_hcomp2_ne dX h1 hS1]
        have hR0 : matOfFMHom2 hS4 (fmHcomp2 dY γ (fmHcomp2 dX β α)) = matZero _ _ := by
          by_cases h1 : H₁.shift = H₂.shift ∧ (fmHcomp dX G₁ F₁).shift = (fmHcomp dX G₂ F₂).shift
          · have hneGF : ¬(G₁.shift = G₂.shift ∧ F₁.shift = F₂.shift) := fun h => hAll ⟨h1.1, h.1, h.2⟩
            rw [matOfFMHom2_hcomp2_eq dY h1.1 h1.2, matOfFMHom2_hcomp2_ne dX hneGF h1.2, matKron_zero_right]; rfl
          · rw [matOfFMHom2_hcomp2_ne dY h1 hS4]
        rw [hL0, hR0, matMul_zero_right, matMul_zero_left]
    · exact fmHom2_ext_ne h12 _ _
  leftUnitor := fun {_ dY} F =>
    fmCast2 (Nat.one_mul F.rank) (by unfold fmHcomp fmId1; dsimp only; omega)
  leftUnitorInv := fun {_ dY} F =>
    fmCast2 (Nat.one_mul F.rank).symm (by unfold fmHcomp fmId1; dsimp only; omega)
  leftUnitor_inv_left := fun {_ dY} F => by
    apply fmHom2_ext_eq rfl
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by dsimp only [fmHcomp, fmId1]; omega) (by dsimp only [fmHcomp, fmId1]; omega),
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_id2]
    dsimp only [fmHcomp, fmId1]
    rw [matMul_cast_cast, matCast_rfl]
  leftUnitor_inv_right := fun {_ dY} F => by
    apply fmHom2_ext_eq rfl
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by dsimp only [fmHcomp, fmId1]; omega) (by dsimp only [fmHcomp, fmId1]; omega),
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_id2]
    dsimp only [fmHcomp, fmId1]
    rw [matMul_cast_cast, matCast_rfl]
  leftUnitor_nat := fun {_ dY F₁ F₂} α => by
    by_cases hF : F₁.shift = F₂.shift
    · have hS : (fmHcomp dY (fmId1 dY) F₁).shift = F₂.shift := by unfold fmHcomp fmId1; dsimp only; omega
      apply fmHom2_ext_eq hS
      unfold fmCast2
      rw [matOfFMHom2_vcomp_eq (by unfold fmHcomp fmId1; dsimp only; omega) (by unfold fmHcomp fmId1; dsimp only; omega),
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_hcomp2_eq dY rfl hF, matOfFMHom2_id2,
          matOfFMHom2_vcomp_eq (by unfold fmHcomp fmId1; dsimp only; omega) hF, matOfFMHom2_fmHom2OfMat]
      exact matCast_nat_leftUnitor _
    · have hS : (fmHcomp dY (fmId1 dY) F₁).shift ≠ F₂.shift := by unfold fmHcomp fmId1; dsimp only; omega
      exact fmHom2_ext_ne hS _ _
  rightUnitor := fun {dX _} F =>
    fmCast2 (Nat.mul_one F.rank) (by unfold fmHcomp fmId1; dsimp only; omega)
  rightUnitorInv := fun {dX _} F =>
    fmCast2 (Nat.mul_one F.rank).symm (by unfold fmHcomp fmId1; dsimp only; omega)
  rightUnitor_inv_left := fun {dX _} F => by
    apply fmHom2_ext_eq rfl
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by dsimp only [fmHcomp, fmId1]; omega) (by dsimp only [fmHcomp, fmId1]; omega),
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_id2]
    dsimp only [fmHcomp, fmId1]
    rw [matMul_cast_cast, matCast_rfl]
  rightUnitor_inv_right := fun {dX _} F => by
    apply fmHom2_ext_eq rfl
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by dsimp only [fmHcomp, fmId1]; omega) (by dsimp only [fmHcomp, fmId1]; omega),
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_id2]
    dsimp only [fmHcomp, fmId1]
    rw [matMul_cast_cast, matCast_rfl]
  rightUnitor_nat := fun {dX _ F₁ F₂} α => by
    by_cases hF : F₁.shift = F₂.shift
    · have hS : (fmHcomp dX F₁ (fmId1 dX)).shift = F₂.shift := by unfold fmHcomp fmId1; dsimp only; omega
      apply fmHom2_ext_eq hS
      unfold fmCast2
      rw [matOfFMHom2_vcomp_eq (by unfold fmHcomp fmId1; dsimp only; omega) (by unfold fmHcomp fmId1; dsimp only; omega),
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_hcomp2_eq dX hF rfl, matOfFMHom2_id2,
          matOfFMHom2_vcomp_eq (by unfold fmHcomp fmId1; dsimp only; omega) hF, matOfFMHom2_fmHom2OfMat]
      exact matCast_nat_rightUnitor _
    · have hS : (fmHcomp dX F₁ (fmId1 dX)).shift ≠ F₂.shift := by unfold fmHcomp fmId1; dsimp only; omega
      exact fmHom2_ext_ne hS _ _
  pentagon := fun {_ dW dX dY _} K H G F => by
    have hS : (fmHcomp dW (fmHcomp dX (fmHcomp dY K H) G) F).shift =
        (fmHcomp dY K (fmHcomp dX H (fmHcomp dW G F))).shift := by
      unfold fmHcomp; dsimp only; omega
    apply fmHom2_ext_eq hS
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by unfold fmHcomp; dsimp only; omega) (by unfold fmHcomp; dsimp only; omega),
        matOfFMHom2_vcomp_eq (by unfold fmHcomp; dsimp only; omega) (by unfold fmHcomp; dsimp only; omega),
        matOfFMHom2_vcomp_eq (by unfold fmHcomp; dsimp only; omega) (by unfold fmHcomp; dsimp only; omega),
        matOfFMHom2_hcomp2_eq dY rfl (by unfold fmHcomp; dsimp only; omega),
        matOfFMHom2_hcomp2_eq dW (by unfold fmHcomp; dsimp only; omega) rfl,
        matOfFMHom2_id2, matOfFMHom2_id2,
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat,
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat]
    dsimp only [fmHcomp, fmId1]
    rw [← matCast_rfl K.rank, ← matCast_rfl F.rank, matKron_cast, matKron_cast]
    erw [matMul_cast_cast, matMul_cast_cast, matMul_cast_cast]
  triangle := fun {_ dY _} G F => by
    have hS : (fmHcomp dY (fmHcomp dY G (fmId1 dY)) F).shift = (fmHcomp dY G F).shift := by
      unfold fmHcomp fmId1; dsimp only; omega
    apply fmHom2_ext_eq hS
    unfold fmCast2
    rw [matOfFMHom2_vcomp_eq (by unfold fmHcomp fmId1; dsimp only; omega) (by unfold fmHcomp fmId1; dsimp only; omega),
        matOfFMHom2_hcomp2_eq dY rfl (by unfold fmHcomp fmId1; dsimp only; omega),
        matOfFMHom2_hcomp2_eq dY (by unfold fmHcomp fmId1; dsimp only; omega) rfl,
        matOfFMHom2_id2, matOfFMHom2_id2,
        matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat]
    dsimp only [fmHcomp, fmId1]
    rw [← matCast_rfl G.rank, ← matCast_rfl F.rank, matKron_cast, matKron_cast]
    erw [matMul_cast_cast]

/-- Coevaluation matrix 1 -> r * r for an integer-matrix adjunction. -/
private def matCoev (r : Nat) : Fin (r * r) → Fin 1 → Int :=
  fun i _ =>
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at i; exact Nat.not_lt_zero _ i.isLt)
    if i.val / r = i.val % r then 1 else 0

/-- Evaluation (trace) matrix r * r -> 1 for an integer-matrix adjunction. -/
private def matEv (r : Nat) : Fin 1 → Fin (r * r) → Int :=
  fun _ j =>
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at j; exact Nat.not_lt_zero _ j.isLt)
    if j.val / r = j.val % r then 1 else 0

private theorem nat_mod_mul_div (x r : Nat) (hr : 0 < r) :
    (x % (r * r)) / r = (x / r) % r := by
  have hrr : 0 < r * r := Nat.mul_pos hr hr
  have h1 : x = (x / (r * r)) * (r * r) + x % (r * r) := by
    have hm := Nat.div_add_mod x (r * r); rw [Nat.mul_comm] at hm; exact hm.symm
  have h2 : x / r = (x / (r * r)) * r + (x % (r * r)) / r := by
    conv => lhs; rw [h1]
    rw [← Nat.mul_assoc, Nat.mul_comm _ r, Nat.mul_add_div hr]
  have hlt : (x % (r * r)) / r < r := (Nat.div_lt_iff_lt_mul hr).mpr (Nat.mod_lt x hrr)
  rw [h2, Nat.mul_comm (x / (r * r)) r, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Core matrix zig-zag identity for coevaluation and evaluation on rank r. -/
private theorem mat_zigzag (r : Nat) :
    matMul (matCast (Nat.one_mul r))
      (matMul (matKron (matEv r) (matId r))
        (matMul (matCast (Nat.mul_assoc r r r).symm)
          (matMul (matKron (matId r) (matCoev r))
            (matCast (Nat.mul_one r).symm)))) = matId r := by
  -- Evaluate directly at (i, j) : Fin r x Fin r
  funext i j
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  -- Step 1: Simplify the rightmost two factors: (id_r ⊗ coev_r) * cast(r -> r*1)
  have hStep1 : ∀ (k : Fin (r * (r * r))),
      matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm) k j =
        if k.val / (r * r) = j.val ∧ (k.val % (r * r)) / r = (k.val % (r * r)) % r then 1 else 0 := by
    intro k
    unfold matMul matCast
    let j' : Fin (r * 1) := ⟨j.val, by rw [Nat.mul_one]; exact j.isLt⟩
    refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq (r * 1) j' (fun l => matKron (matId r) (matCoev r) k l))) ?_
    · intro l
      by_cases hl : l = j'
      · subst hl; simp [j']
      · have hne : l.val ≠ j.val := fun e => hl (Fin.ext e)
        simp [hl, hne]
    · unfold matKron matId matCoev
      simp only [j']
      have hrr : 0 < r * r := Nat.mul_pos hr hr
      have hjDiv : (⟨j.val / 1, (Nat.div_lt_iff_lt_mul Nat.zero_lt_one).mpr (by rw [Nat.mul_one]; exact j.isLt)⟩ : Fin r) = j :=
        Fin.ext (Nat.div_one j.val)
      rw [hjDiv]
      by_cases h1 : k.val / (r * r) = j.val
      · by_cases h2 : (k.val % (r * r)) / r = (k.val % (r * r)) % r
        · simp [h1, h2]
        · simp [h1]
      · have h1' : (⟨k.val / (r * r), (Nat.div_lt_iff_lt_mul hrr).mpr k.isLt⟩ : Fin r) ≠ j :=
          fun e => h1 (congrArg Fin.val e)
        simp [h1, h1']
  -- Step 2: Compose with cast(r*(r*r) -> (r*r)*r)
  have hStep2 : ∀ (k : Fin ((r * r) * r)),
      matMul (matCast (Nat.mul_assoc r r r).symm)
        (matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm)) k j =
        if k.val / (r * r) = j.val ∧ (k.val % (r * r)) / r = (k.val % (r * r)) % r then 1 else 0 := by
    intro k
    unfold matMul matCast
    let k' : Fin (r * (r * r)) := ⟨k.val, by rw [← Nat.mul_assoc]; exact k.isLt⟩
    refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' (r * (r * r)) k'
      (fun l => matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm) l j))) (hStep1 k')
    intro l
    by_cases hl : k' = l
    · subst hl; simp [k']; rfl
    · have hne : k.val ≠ l.val := fun e => hl (Fin.ext e)
      simp [hl, hne]
  -- Step 3: Compose with (ev_r ⊗ id_r) and cast(1*r -> r)
  have hStep3 :
      matMul (matKron (matEv r) (matId r))
        (matMul (matCast (Nat.mul_assoc r r r).symm)
          (matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm)))
        ⟨i.val, by rw [Nat.one_mul]; exact i.isLt⟩ j =
      if i = j then 1 else 0 := by
    unfold matMul
    -- Only k with k.val = j.val * (r * r) + i.val * r + i.val (wait: k / r has /r = %r, and k % r = i!)
    -- Actually: let target = (i.val * r + i.val) * r + i.val? No:
    -- In (ev_r ⊗ id_r): row i', col k -> ev_r(0, k/r) * id_r(i, k%r)
    --   = 1 iff (k/r)/r = (k/r)%r AND i = k%r!
    -- In hStep2: 1 iff k/(r*r) = j AND (k%(r*r))/r = (k%(r*r))%r!
    -- Combined:
    --   k % r = i
    --   (k / r) % r = (k % (r*r)) / r = (k % (r*r)) % r = k % r = i
    --   k / (r*r) = (k / r) / r = (k / r) % r = i
    --   AND k / (r*r) = j  ==>  i = j, and unique k = (i * r + i) * r + i!
    let tgtVal := (i.val * r + i.val) * r + i.val
    have hTgtLt : tgtVal < (r * r) * r := by
      have hi1 : i.val + 1 ≤ r := i.isLt
      have h1 : i.val * r + i.val < r * r := by
        have ha : i.val * r + i.val < i.val * r + r := Nat.add_lt_add_left i.isLt _
        have hb : i.val * r + r = (i.val + 1) * r := by rw [Nat.succ_mul]
        have hc : (i.val + 1) * r ≤ r * r := Nat.mul_le_mul_right r hi1
        omega
      have h2 : (i.val * r + i.val) * r + i.val < (i.val * r + i.val) * r + r := Nat.add_lt_add_left i.isLt _
      have h3 : (i.val * r + i.val) * r + r = (i.val * r + i.val + 1) * r := by rw [Nat.succ_mul]
      have h4 : (i.val * r + i.val + 1) * r ≤ (r * r) * r := Nat.mul_le_mul_right r h1
      omega
    let tgt : Fin ((r * r) * r) := ⟨tgtVal, hTgtLt⟩
    have hTerm : ∀ (k : Fin ((r * r) * r)),
        matKron (matEv r) (matId r) ⟨i.val, by rw [Nat.one_mul]; exact i.isLt⟩ k *
          matMul (matCast (Nat.mul_assoc r r r).symm)
            (matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm)) k j =
        if k = tgt then (if i = j then 1 else 0) else 0 := by
      intro k
      rw [hStep2 k]
      unfold matKron matEv matId
      have hrr : 0 < r * r := Nat.mul_pos hr hr
      dsimp only
      have hiMod : (⟨i.val % r, Nat.mod_lt i.val hr⟩ : Fin r) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [hiMod]
      have hdiv_div : (k.val / r) / r = k.val / (r * r) := Nat.div_div_eq_div_mul k.val r r
      have hmod_mod : (k.val % (r * r)) % r = k.val % r := by
        have := Nat.mod_mul_left_mod k.val r r
        exact this
      have hmod_div : (k.val % (r * r)) / r = (k.val / r) % r := nat_mod_mul_div k.val r hr
      by_cases hk : k = tgt
      · subst hk
        have hkr : tgtVal % r = i.val := by
          dsimp only [tgtVal]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hkdiv : tgtVal / r = i.val * r + i.val := by
          dsimp only [tgtVal]
          rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hkdiv_mod : (tgtVal / r) % r = i.val := by
          rw [hkdiv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hkdiv_div : (tgtVal / r) / r = i.val := by
          rw [hkdiv, Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hkrr : tgtVal / (r * r) = i.val := by rw [← hdiv_div, hkdiv_div]
        have hEqMod : (⟨tgtVal % r, Nat.mod_lt tgtVal hr⟩ : Fin r) = i := Fin.ext hkr
        have hCond2 : (tgtVal % (r * r)) / r = (tgtVal % (r * r)) % r := by
          rw [hmod_div, hmod_mod, hkdiv_mod, hkr]
        by_cases hij : i = j
        · subst hij
          simp [tgt, hEqMod, hkdiv_div, hkdiv_mod, hkrr, hCond2]
        · have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
          simp [tgt, hEqMod, hkdiv_div, hkdiv_mod, hkrr, hij, hijv]
      · simp only [if_neg hk]
        by_cases hA : (k.val / r) / r = (k.val / r) % r ∧ i = ⟨k.val % r, Nat.mod_lt k.val hr⟩ ∧
            k.val / (r * r) = j.val ∧ (k.val % (r * r)) / r = (k.val % (r * r)) % r
        · exfalso
          rcases hA with ⟨hA1, hA2, _, hA4⟩
          have hkr : k.val % r = i.val := (congrArg Fin.val hA2).symm
          have hkdiv_mod : (k.val / r) % r = i.val := by rw [← hmod_div, hA4, hmod_mod, hkr]
          have hkdiv_div : (k.val / r) / r = i.val := by rw [hA1, hkdiv_mod]
          have hkdiv : k.val / r = i.val * r + i.val := by
            have := Nat.div_add_mod (k.val / r) r
            rw [hkdiv_div, hkdiv_mod, Nat.mul_comm] at this
            omega
          have hkval : k.val = tgtVal := by
            have := Nat.div_add_mod k.val r
            rw [hkdiv, hkr, Nat.mul_comm] at this
            dsimp only [tgtVal]
            omega
          exact hk (Fin.ext hkval)
        · by_cases c1 : (k.val / r) / r = (k.val / r) % r
          · by_cases c2 : i = ⟨k.val % r, Nat.mod_lt k.val hr⟩
            · by_cases c3 : k.val / (r * r) = j.val ∧ (k.val % (r * r)) / r = (k.val % (r * r)) % r
              · exact False.elim (hA ⟨c1, c2, c3.1, c3.2⟩)
              · simp only [c1, c2, c3, ite_true, ite_false, Int.mul_zero]
            · simp [c1, c2]
          · simp [c1]
    change finSumInt ((r * r) * r) (fun k =>
      matKron (matEv r) (matId r) ⟨i.val, by rw [Nat.one_mul]; exact i.isLt⟩ k *
        matMul (matCast (Nat.mul_assoc r r r).symm)
          (matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm)) k j) =
      if i = j then 1 else 0
    rw [finSumInt_congr hTerm, finSumInt_single_eq ((r * r) * r) tgt]
  -- Finish by composing with matCast (Nat.one_mul r) on the left
  unfold matMul matCast matId
  let i' : Fin (1 * r) := ⟨i.val, by rw [Nat.one_mul]; exact i.isLt⟩
  refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' (1 * r) i'
    (fun l => matMul (matKron (matEv r) (matId r))
      (matMul (matCast (Nat.mul_assoc r r r).symm)
        (matMul (matKron (matId r) (matCoev r)) (matCast (Nat.mul_one r).symm))) l j))) hStep3
  intro l
  by_cases hl : i' = l
  · subst hl; simp [i']; rfl
  · have hne : i.val ≠ l.val := fun e => hl (Fin.ext e)
    simp [hl, hne]

/-- Dual matrix zig-zag identity: (id_r ⊗ ev_r) * assoc * (coev_r ⊗ id_r) = id_r. -/
private theorem mat_zigzag_right (r : Nat) :
    matMul (matCast (Nat.mul_one r))
      (matMul (matKron (matId r) (matEv r))
        (matMul (matCast (Nat.mul_assoc r r r))
          (matMul (matKron (matCoev r) (matId r))
            (matCast (Nat.one_mul r).symm)))) = matId r := by
  funext i j
  have hr : 0 < r := Nat.zero_lt_of_lt i.isLt
  have hrr : 0 < r * r := Nat.mul_pos hr hr
  have hS1 : ∀ (k : Fin ((r * r) * r)),
      matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm) k j =
        if (k.val / r) / r = (k.val / r) % r ∧ k.val % r = j.val then 1 else 0 := by
    intro k
    unfold matMul matCast
    let j' : Fin (1 * r) := ⟨j.val, by rw [Nat.one_mul]; exact j.isLt⟩
    refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq (1 * r) j' (fun l => matKron (matCoev r) (matId r) k l))) ?_
    · intro l
      by_cases hl : l = j'
      · subst hl; simp [j']
      · have hne : l.val ≠ j.val := fun e => hl (Fin.ext e)
        simp [hl, hne]
    · unfold matKron matId matCoev
      simp only [j']
      have hjMod : (⟨j.val % r, Nat.mod_lt j.val hr⟩ : Fin r) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [hjMod]
      by_cases h1 : (k.val / r) / r = (k.val / r) % r
      · by_cases h2 : k.val % r = j.val
        · simp [h1, h2]
        · have h2' : (⟨k.val % r, Nat.mod_lt k.val hr⟩ : Fin r) ≠ j := fun e => h2 (congrArg Fin.val e)
          simp [h1, h2, h2']
      · simp [h1]
  have hS2 : ∀ (k : Fin (r * (r * r))),
      matMul (matCast (Nat.mul_assoc r r r))
        (matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm)) k j =
        if (k.val / r) / r = (k.val / r) % r ∧ k.val % r = j.val then 1 else 0 := by
    intro k
    unfold matMul matCast
    let k' : Fin ((r * r) * r) := ⟨k.val, by rw [Nat.mul_assoc]; exact k.isLt⟩
    refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' ((r * r) * r) k'
      (fun l => matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm) l j))) (hS1 k')
    intro l
    by_cases hl : k' = l
    · subst hl; simp [k']; rfl
    · have hne : k.val ≠ l.val := fun e => hl (Fin.ext e)
      simp [hl, hne]
  have hS3 :
      matMul (matKron (matId r) (matEv r))
        (matMul (matCast (Nat.mul_assoc r r r))
          (matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm)))
        ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩ j =
      if i = j then 1 else 0 := by
    unfold matMul
    let tgtVal := (i.val * r + i.val) * r + i.val
    have hTgtLt : tgtVal < r * (r * r) := by
      rw [← Nat.mul_assoc]
      have hi1 : i.val + 1 ≤ r := i.isLt
      have h1 : i.val * r + i.val < r * r := by
        have ha : i.val * r + i.val < i.val * r + r := Nat.add_lt_add_left i.isLt _
        have hb : i.val * r + r = (i.val + 1) * r := by rw [Nat.succ_mul]
        have hc : (i.val + 1) * r ≤ r * r := Nat.mul_le_mul_right r hi1
        omega
      have h2 : (i.val * r + i.val) * r + i.val < (i.val * r + i.val) * r + r := Nat.add_lt_add_left i.isLt _
      have h3 : (i.val * r + i.val) * r + r = (i.val * r + i.val + 1) * r := by rw [Nat.succ_mul]
      have h4 : (i.val * r + i.val + 1) * r ≤ (r * r) * r := Nat.mul_le_mul_right r h1
      omega
    let tgt : Fin (r * (r * r)) := ⟨tgtVal, hTgtLt⟩
    have hTerm : ∀ (k : Fin (r * (r * r))),
        matKron (matId r) (matEv r) ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩ k *
          matMul (matCast (Nat.mul_assoc r r r))
            (matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm)) k j =
        if k = tgt then (if i = j then 1 else 0) else 0 := by
      intro k
      rw [hS2 k]
      unfold matKron matId matEv
      dsimp only
      have hiDiv : (⟨i.val / 1, (Nat.div_lt_iff_lt_mul Nat.zero_lt_one).mpr (by rw [Nat.mul_one]; exact i.isLt)⟩ : Fin r) = i :=
        Fin.ext (Nat.div_one i.val)
      rw [hiDiv]
      have hdiv_div : (k.val / r) / r = k.val / (r * r) := Nat.div_div_eq_div_mul k.val r r
      have hmod_mod : (k.val % (r * r)) % r = k.val % r := Nat.mod_mul_left_mod k.val r r
      have hmod_div : (k.val % (r * r)) / r = (k.val / r) % r := nat_mod_mul_div k.val r hr
      by_cases hk : k = tgt
      · subst hk
        have hkr : tgtVal % r = i.val := by
          dsimp only [tgtVal]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hkdiv : tgtVal / r = i.val * r + i.val := by
          dsimp only [tgtVal]
          rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hkdiv_mod : (tgtVal / r) % r = i.val := by
          rw [hkdiv, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have hkdiv_div : (tgtVal / r) / r = i.val := by
          rw [hkdiv, Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
        have hkrr : tgtVal / (r * r) = i.val := by rw [← hdiv_div, hkdiv_div]
        have hEqDiv : (⟨tgtVal / (r * r), (Nat.div_lt_iff_lt_mul hrr).mpr hTgtLt⟩ : Fin r) = i := Fin.ext hkrr
        have hCond1 : (tgtVal % (r * r)) / r = (tgtVal % (r * r)) % r := by
          rw [hmod_div, hmod_mod, hkdiv_mod, hkr]
        by_cases hij : i = j
        · subst hij
          simp [tgt, hEqDiv, hkdiv_div, hkdiv_mod, hkr, hCond1]
        · have hijv : i.val ≠ j.val := fun e => hij (Fin.ext e)
          simp [tgt, hEqDiv, hkdiv_div, hkdiv_mod, hkr, hij, hijv]
      · simp only [if_neg hk]
        by_cases hA : i = ⟨k.val / (r * r), (Nat.div_lt_iff_lt_mul hrr).mpr k.isLt⟩ ∧
            (k.val % (r * r)) / r = (k.val % (r * r)) % r ∧
            (k.val / r) / r = (k.val / r) % r ∧ k.val % r = j.val
        · exfalso
          rcases hA with ⟨hA1, hA2, hA3, _⟩
          have hkrr : k.val / (r * r) = i.val := (congrArg Fin.val hA1).symm
          have hkdiv_div : (k.val / r) / r = i.val := by rw [hdiv_div, hkrr]
          have hkdiv_mod : (k.val / r) % r = i.val := by rw [← hA3, hkdiv_div]
          have hkr : k.val % r = i.val := by rw [← hmod_mod, ← hA2, hmod_div, hkdiv_mod]
          have hkdiv : k.val / r = i.val * r + i.val := by
            have := Nat.div_add_mod (k.val / r) r
            rw [hkdiv_div, hkdiv_mod, Nat.mul_comm] at this
            omega
          have hkval : k.val = tgtVal := by
            have := Nat.div_add_mod k.val r
            rw [hkdiv, hkr, Nat.mul_comm] at this
            dsimp only [tgtVal]
            omega
          exact hk (Fin.ext hkval)
        · by_cases c1 : i = ⟨k.val / (r * r), (Nat.div_lt_iff_lt_mul hrr).mpr k.isLt⟩
          · by_cases c2 : (k.val % (r * r)) / r = (k.val % (r * r)) % r
            · by_cases c3 : (k.val / r) / r = (k.val / r) % r ∧ k.val % r = j.val
              · exact False.elim (hA ⟨c1, c2, c3.1, c3.2⟩)
              · simp only [c1, c2, c3, ite_true, ite_false, Int.mul_zero]
            · simp only [c1, c2, ite_true, ite_false, Int.mul_zero, Int.zero_mul]
          · simp [c1]
    change finSumInt (r * (r * r)) (fun k =>
      matKron (matId r) (matEv r) ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩ k *
        matMul (matCast (Nat.mul_assoc r r r))
          (matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm)) k j) =
      if i = j then 1 else 0
    rw [finSumInt_congr hTerm, finSumInt_single_eq (r * (r * r)) tgt]
  unfold matMul matCast matId
  let i' : Fin (r * 1) := ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩
  refine Eq.trans (Eq.trans (finSumInt_congr ?_) (finSumInt_single_eq' (r * 1) i'
    (fun l => matMul (matKron (matId r) (matEv r))
      (matMul (matCast (Nat.mul_assoc r r r))
        (matMul (matKron (matCoev r) (matId r)) (matCast (Nat.one_mul r).symm))) l j))) hS3
  intro l
  by_cases hl : i' = l
  · subst hl; simp [i']; rfl
  · have hne : i.val ≠ l.val := fun e => hl (Fin.ext e)
    simp [hl, hne]

private def fmRightAdj (dY dZ : Int) (P : FMKernel) :
    Adjunction fmBicat (X := dY) (Y := dZ) P (fmHcomp dY (fmSerre dY) (fmDual dY dZ P)) :=
  let u := fmHcomp dY (fmSerre dY) (fmDual dY dZ P)
  let r := P.rank
  let η : FMHom2 (fmId1 dY) (fmHcomp dZ u P) :=
    fmHom2OfMat (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
      (matMul (matCast (by rw [Nat.one_mul] : r * r = (1 * r) * r)) (matCoev r))
  let ε : FMHom2 (fmHcomp dY P u) (fmId1 dZ) :=
    fmHom2OfMat (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
      (matMul (matEv r) (matCast (by rw [Nat.one_mul] : r * (1 * r) = r * r)))
  { unit := η
    counit := ε
    triangle_left := by
      apply fmHom2_ext_eq rfl
      dsimp only [fmBicat, η, ε]
      unfold fmCast2
      rw [matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_hcomp2_eq dZ (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega) rfl,
          matOfFMHom2_hcomp2_eq dY rfl (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_id2,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat]
      dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]
      have h1 : matKron (matMul (matEv r) (matCast (by rw [Nat.one_mul] : r * (1 * r) = r * r))) (matId r) =
          matMul (matKron (matEv r) (matId r)) (matCast (by rw [Nat.one_mul] : (r * (1 * r)) * r = (r * r) * r)) := by
        rw [← matMul_id_left (matId r), ← matKron_mul, matMul_id_left, ← matCast_rfl r, matKron_cast]
      have h2 : matKron (matId r) (matMul (matCast (by rw [Nat.one_mul] : r * r = (1 * r) * r)) (matCoev r)) =
          matMul (matCast (by rw [Nat.one_mul] : r * (r * r) = r * ((1 * r) * r))) (matKron (matId r) (matCoev r)) := by
        rw [← matMul_id_left (matId r), ← matKron_mul, matMul_id_left, ← matCast_rfl r, matKron_cast]
      erw [h1, h2]
      erw [matMul_assoc (matKron (matEv r) (matId r)) (matCast _)]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matCast _) (matKron (matId r) (matCoev r))]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      exact mat_zigzag r
    triangle_right := by
      apply fmHom2_ext_eq rfl
      dsimp only [fmBicat, η, ε]
      unfold fmCast2
      rw [matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_hcomp2_eq dZ rfl (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_hcomp2_eq dY (by dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]; omega) rfl,
          matOfFMHom2_id2,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat]
      dsimp only [u, fmId1, fmHcomp, fmSerre, fmDual]
      have h1 : matKron (matId (1 * r)) (matMul (matEv r) (matCast (by rw [Nat.one_mul] : r * (1 * r) = r * r))) =
          matMul (matCast (by rw [Nat.one_mul] : r * 1 = (1 * r) * 1))
            (matMul (matKron (matId r) (matEv r)) (matCast (by rw [Nat.one_mul] : (1 * r) * (r * (1 * r)) = r * (r * r)))) := by
        have ha : matKron (matCast (Nat.one_mul r).symm) (matEv r) =
            matMul (matCast (by rw [Nat.one_mul] : r * 1 = (1 * r) * 1)) (matKron (matId r) (matEv r)) := by
          calc matKron (matCast (Nat.one_mul r).symm) (matEv r)
              = matKron (matMul (matCast (Nat.one_mul r).symm) (matId r)) (matMul (matId 1) (matEv r)) := by
                  rw [matMul_id_right, matMul_id_left]
            _ = matMul (matKron (matCast (Nat.one_mul r).symm) (matId 1)) (matKron (matId r) (matEv r)) :=
                  (matKron_mul _ _ _ _).symm
            _ = matMul (matCast (by rw [Nat.one_mul] : r * 1 = (1 * r) * 1)) (matKron (matId r) (matEv r)) := by
                  rw [← matCast_rfl 1, matKron_cast]
        calc matKron (matId (1 * r)) (matMul (matEv r) (matCast (by rw [Nat.one_mul] : r * (1 * r) = r * r)))
            = matKron (matMul (matCast (Nat.one_mul r).symm) (matCast (Nat.one_mul r)))
                (matMul (matEv r) (matCast (by rw [Nat.one_mul] : r * (1 * r) = r * r))) := by
                rw [matMul_cast_cast, matCast_rfl]
          _ = matMul (matKron (matCast (Nat.one_mul r).symm) (matEv r))
                (matKron (matCast (Nat.one_mul r)) (matCast (by rw [Nat.one_mul] : r * (1 * r) = r * r))) :=
                (matKron_mul _ _ _ _).symm
          _ = matMul (matMul (matCast (by rw [Nat.one_mul] : r * 1 = (1 * r) * 1)) (matKron (matId r) (matEv r)))
                (matCast (by rw [Nat.one_mul] : (1 * r) * (r * (1 * r)) = r * (r * r))) := by
                rw [ha, matKron_cast]
          _ = _ := matMul_assoc _ _ _
      have h2 : matKron (matMul (matCast (by rw [Nat.one_mul] : r * r = (1 * r) * r)) (matCoev r)) (matId (1 * r)) =
          matMul (matCast (by rw [Nat.one_mul] : (r * r) * r = ((1 * r) * r) * (1 * r)))
            (matMul (matKron (matCoev r) (matId r)) (matCast (by rw [Nat.one_mul] : 1 * (1 * r) = 1 * r))) := by
        have hb : matKron (matCoev r) (matCast (Nat.one_mul r)) =
            matMul (matKron (matCoev r) (matId r)) (matCast (by rw [Nat.one_mul] : 1 * (1 * r) = 1 * r)) := by
          calc matKron (matCoev r) (matCast (Nat.one_mul r))
              = matKron (matMul (matCoev r) (matId 1)) (matMul (matId r) (matCast (Nat.one_mul r))) := by
                  rw [matMul_id_right, matMul_id_left]
            _ = matMul (matKron (matCoev r) (matId r)) (matKron (matId 1) (matCast (Nat.one_mul r))) :=
                  (matKron_mul _ _ _ _).symm
            _ = matMul (matKron (matCoev r) (matId r)) (matCast (by rw [Nat.one_mul] : 1 * (1 * r) = 1 * r)) := by
                  rw [← matCast_rfl 1, matKron_cast]
        calc matKron (matMul (matCast (by rw [Nat.one_mul] : r * r = (1 * r) * r)) (matCoev r)) (matId (1 * r))
            = matKron (matMul (matCast (by rw [Nat.one_mul] : r * r = (1 * r) * r)) (matCoev r))
                (matMul (matCast (Nat.one_mul r).symm) (matCast (Nat.one_mul r))) := by
                rw [matMul_cast_cast, matCast_rfl]
          _ = matMul (matKron (matCast (by rw [Nat.one_mul] : r * r = (1 * r) * r)) (matCast (Nat.one_mul r).symm))
                (matKron (matCoev r) (matCast (Nat.one_mul r))) :=
                (matKron_mul _ _ _ _).symm
          _ = _ := by rw [matKron_cast, hb]
      erw [h1, h2]
      erw [matMul_assoc (matCast (by rw [Nat.one_mul] : r * 1 = (1 * r) * 1))]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matKron (matId r) (matEv r)) (matCast _)]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matCast _) (matMul (matKron (matCoev r) (matId r)) _)]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matKron (matCoev r) (matId r)) (matCast _), matMul_cast_cast]
      have hLeft : matCast (by rw [Nat.one_mul, Nat.mul_one] : r * 1 = 1 * r) =
          matMul (matCast (Nat.one_mul r).symm) (matCast (Nat.mul_one r)) := by
        rw [matMul_cast_cast]
      have hRight : matCast (by rfl : 1 * r = 1 * r) =
          matMul (matCast (Nat.one_mul r).symm) (matCast (Nat.one_mul r)) := by
        rw [matMul_cast_cast]
      erw [hLeft, matMul_assoc (matCast (Nat.one_mul r).symm),
           hRight, ← matMul_assoc (matKron (matCoev r) (matId r)),
           ← matMul_assoc (matCast (Nat.mul_assoc r r r)),
           ← matMul_assoc (matKron (matId r) (matEv r)),
           ← matMul_assoc (matCast (Nat.mul_one r))]
      rw [mat_zigzag_right r, matMul_id_left, matMul_cast_cast, matCast_rfl] }

private def fmLeftAdj (dY dZ : Int) (P : FMKernel) :
    Adjunction fmBicat (X := dZ) (Y := dY) (fmHcomp dZ (fmDual dY dZ P) (fmSerre dZ)) P :=
  let v := fmHcomp dZ (fmDual dY dZ P) (fmSerre dZ)
  let r := P.rank
  let η : FMHom2 (fmId1 dZ) (fmHcomp dY P v) :=
    fmHom2OfMat (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
      (matMul (matCast (by rw [Nat.mul_one] : r * r = r * (r * 1))) (matCoev r))
  let ε : FMHom2 (fmHcomp dZ v P) (fmId1 dY) :=
    fmHom2OfMat (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
      (matMul (matEv r) (matCast (by rw [Nat.mul_one] : (r * 1) * r = r * r)))
  { unit := η
    counit := ε
    triangle_left := by
      apply fmHom2_ext_eq rfl
      dsimp only [fmBicat, η, ε]
      unfold fmCast2
      rw [matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_hcomp2_eq dY (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega) rfl,
          matOfFMHom2_hcomp2_eq dZ rfl (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_id2,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat]
      dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]
      have h1 : matKron (matMul (matEv r) (matCast (by rw [Nat.mul_one] : (r * 1) * r = r * r))) (matId (r * 1)) =
          matMul (matCast (by rw [Nat.mul_one] : 1 * r = 1 * (r * 1)))
            (matMul (matKron (matEv r) (matId r)) (matCast (by rw [Nat.mul_one] : ((r * 1) * r) * (r * 1) = (r * r) * r))) := by
        have ha : matKron (matEv r) (matCast (Nat.mul_one r).symm) =
            matMul (matCast (by rw [Nat.mul_one] : 1 * r = 1 * (r * 1))) (matKron (matEv r) (matId r)) := by
          calc matKron (matEv r) (matCast (Nat.mul_one r).symm)
              = matKron (matMul (matId 1) (matEv r)) (matMul (matCast (Nat.mul_one r).symm) (matId r)) := by
                  rw [matMul_id_left, matMul_id_right]
            _ = matMul (matKron (matId 1) (matCast (Nat.mul_one r).symm)) (matKron (matEv r) (matId r)) :=
                  (matKron_mul _ _ _ _).symm
            _ = matMul (matCast (by rw [Nat.mul_one] : 1 * r = 1 * (r * 1))) (matKron (matEv r) (matId r)) := by
                  rw [← matCast_rfl 1, matKron_cast]
        calc matKron (matMul (matEv r) (matCast (by rw [Nat.mul_one] : (r * 1) * r = r * r))) (matId (r * 1))
            = matKron (matMul (matEv r) (matCast (by rw [Nat.mul_one] : (r * 1) * r = r * r)))
                (matMul (matCast (Nat.mul_one r).symm) (matCast (Nat.mul_one r))) := by
                rw [matMul_cast_cast, matCast_rfl]
          _ = matMul (matKron (matEv r) (matCast (Nat.mul_one r).symm))
                (matKron (matCast (by rw [Nat.mul_one] : (r * 1) * r = r * r)) (matCast (Nat.mul_one r))) :=
                (matKron_mul _ _ _ _).symm
          _ = matMul (matMul (matCast (by rw [Nat.mul_one] : 1 * r = 1 * (r * 1))) (matKron (matEv r) (matId r)))
                (matCast (by rw [Nat.mul_one] : ((r * 1) * r) * (r * 1) = (r * r) * r)) := by
                rw [ha, matKron_cast]
          _ = _ := matMul_assoc _ _ _
      have h2 : matKron (matId (r * 1)) (matMul (matCast (by rw [Nat.mul_one] : r * r = r * (r * 1))) (matCoev r)) =
          matMul (matCast (by rw [Nat.mul_one] : r * (r * r) = (r * 1) * (r * (r * 1))))
            (matMul (matKron (matId r) (matCoev r)) (matCast (by rw [Nat.mul_one] : (r * 1) * 1 = r * 1))) := by
        have hb : matKron (matCast (Nat.mul_one r)) (matCoev r) =
            matMul (matKron (matId r) (matCoev r)) (matCast (by rw [Nat.mul_one] : (r * 1) * 1 = r * 1)) := by
          calc matKron (matCast (Nat.mul_one r)) (matCoev r)
              = matKron (matMul (matId r) (matCast (Nat.mul_one r))) (matMul (matCoev r) (matId 1)) := by
                  rw [matMul_id_left, matMul_id_right]
            _ = matMul (matKron (matId r) (matCoev r)) (matKron (matCast (Nat.mul_one r)) (matId 1)) :=
                  (matKron_mul _ _ _ _).symm
            _ = matMul (matKron (matId r) (matCoev r)) (matCast (by rw [Nat.mul_one] : (r * 1) * 1 = r * 1)) := by
                  rw [← matCast_rfl 1, matKron_cast]
        calc matKron (matId (r * 1)) (matMul (matCast (by rw [Nat.mul_one] : r * r = r * (r * 1))) (matCoev r))
            = matKron (matMul (matCast (Nat.mul_one r).symm) (matCast (Nat.mul_one r)))
                (matMul (matCast (by rw [Nat.mul_one] : r * r = r * (r * 1))) (matCoev r)) := by
                rw [matMul_cast_cast, matCast_rfl]
          _ = matMul (matKron (matCast (Nat.mul_one r).symm) (matCast (by rw [Nat.mul_one] : r * r = r * (r * 1))))
                (matKron (matCast (Nat.mul_one r)) (matCoev r)) :=
                (matKron_mul _ _ _ _).symm
          _ = _ := by rw [matKron_cast, hb]
      erw [h1, h2]
      erw [matMul_assoc (matCast (by rw [Nat.mul_one] : 1 * r = 1 * (r * 1)))]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matKron (matEv r) (matId r)) (matCast _)]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matCast _) (matMul (matKron (matId r) (matCoev r)) _)]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matKron (matId r) (matCoev r)) (matCast _), matMul_cast_cast]
      have hLeft : matCast (by rw [Nat.one_mul, Nat.mul_one] : 1 * r = r * 1) =
          matMul (matCast (Nat.mul_one r).symm) (matCast (Nat.one_mul r)) := by
        rw [matMul_cast_cast]
      have hRight : matCast (by rfl : r * 1 = r * 1) =
          matMul (matCast (Nat.mul_one r).symm) (matCast (Nat.mul_one r)) := by
        rw [matMul_cast_cast]
      erw [hLeft, matMul_assoc (matCast (Nat.mul_one r).symm),
           hRight, ← matMul_assoc (matKron (matId r) (matCoev r)),
           ← matMul_assoc (matCast (Nat.mul_assoc r r r).symm),
           ← matMul_assoc (matKron (matEv r) (matId r)),
           ← matMul_assoc (matCast (Nat.one_mul r))]
      rw [mat_zigzag r, matMul_id_left, matMul_cast_cast, matCast_rfl]
    triangle_right := by
      apply fmHom2_ext_eq rfl
      dsimp only [fmBicat, η, ε]
      unfold fmCast2
      rw [matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_vcomp_eq (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega)
            (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_hcomp2_eq dY rfl (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega),
          matOfFMHom2_hcomp2_eq dZ (by dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]; omega) rfl,
          matOfFMHom2_id2,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat,
          matOfFMHom2_fmHom2OfMat, matOfFMHom2_fmHom2OfMat]
      dsimp only [v, fmId1, fmHcomp, fmSerre, fmDual]
      have h1 : matKron (matId r) (matMul (matEv r) (matCast (by rw [Nat.mul_one] : (r * 1) * r = r * r))) =
          matMul (matKron (matId r) (matEv r)) (matCast (by rw [Nat.mul_one] : r * ((r * 1) * r) = r * (r * r))) := by
        rw [← matMul_id_left (matId r), ← matKron_mul, matMul_id_left, ← matCast_rfl r, matKron_cast]
      have h2 : matKron (matMul (matCast (by rw [Nat.mul_one] : r * r = r * (r * 1))) (matCoev r)) (matId r) =
          matMul (matCast (by rw [Nat.mul_one] : (r * r) * r = (r * (r * 1)) * r)) (matKron (matCoev r) (matId r)) := by
        rw [← matMul_id_left (matId r), ← matKron_mul, matMul_id_left, ← matCast_rfl r, matKron_cast]
      erw [h1, h2]
      erw [matMul_assoc (matKron (matId r) (matEv r)) (matCast _)]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      erw [matMul_assoc (matCast _) (matKron (matCoev r) (matId r))]
      erw [← matMul_assoc (matCast _) (matCast _), matMul_cast_cast]
      exact mat_zigzag_right r }

private def fmSerreBicat :
    SerreBicategory Int (fun _ _ => FMKernel) (fun P Q => FMHom2 P Q) where
  toBicategory := fmBicat
  serre := fun dX => fmSerre dX
  dual := fun {dY dZ} P => fmDual dY dZ P
  rightAdj := fun {dY dZ} P => fmRightAdj dY dZ P
  leftAdj := fun {dY dZ} P => fmLeftAdj dY dZ P

private theorem fm_distinct_2cells :
    ∃ (α β : FMHom2 ⟨2, 1⟩ ⟨2, 1⟩), α ≠ β := by
  refine ⟨fmId2 ⟨2, 1⟩, fmHom2OfMat rfl (matZero 2 2), ?_⟩
  intro h
  have hM := congrArg (matOfFMHom2 (rfl : (⟨2, 1⟩ : FMKernel).shift = (⟨2, 1⟩ : FMKernel).shift)) h
  rw [matOfFMHom2_id2, matOfFMHom2_fmHom2OfMat] at hM
  have h00 := congrArg (fun M => M ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_two⟩) hM
  dsimp only [matId, matZero] at h00
  simp at h00

/-! ### Section 6: Concrete Witnesses on intOrderBicat (Lift != Rift & Non-Existence) -/

private def adjDoubleFloor :
    Adjunction intOrderBicat (X := PUnit.unit) (Y := PUnit.unit) doubleMap floorDiv2 where
  unit := ⟨fun x => by dsimp only [intOrderBicat, doubleMap, floorDiv2]; omega⟩
  counit := ⟨fun y => by dsimp only [intOrderBicat, doubleMap, floorDiv2]; omega⟩
  triangle_left := rfl
  triangle_right := rfl

private def adjCeilDouble :
    Adjunction intOrderBicat (X := PUnit.unit) (Y := PUnit.unit) ceilDiv2 doubleMap where
  unit := ⟨fun x => by dsimp only [intOrderBicat, doubleMap, ceilDiv2]; omega⟩
  counit := ⟨fun y => by dsimp only [intOrderBicat, doubleMap, ceilDiv2]; omega⟩
  triangle_left := rfl
  triangle_right := rfl

private theorem floor_ne_ceil : floorDiv2.fn 1 ≠ ceilDiv2.fn 1 := by
  dsimp only [floorDiv2, ceilDiv2]
  omega

private theorem zeroMap_no_rift (r : IntMono)
    (K : RightKanLifting intOrderBicat (A := PUnit.unit) (X := PUnit.unit) (Y := PUnit.unit)
      zeroMap (intOrderBicat.id1 PUnit.unit) r) : False := by
  have h := K.eps.down (-1)
  dsimp only [intOrderBicat, zeroMap] at h
  omega

end OMA.P_mo_364739

theorem OMA.solution : type_of% @OMA.S_mo_364739.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Right adjoint yields absolute right Kan lifting fR o g
    intro _ _ _ B _ _ _ f fR adj g
    exact ⟨OMA.P_mo_364739.riftOfRightAdj B adj g, OMA.P_mo_364739.riftOfRightAdj_abs B adj g⟩
  · -- (1b) Uniqueness of right Kan liftings up to unique 2-isomorphism
    intro _ _ _ B _ _ _ f g r₁ r₂ K₁ K₂
    exact OMA.P_mo_364739.rift_unique B f g r₁ r₂ K₁ K₂
  · -- (2a) Left adjoint yields Lift_f(g) and Ran_f(g)
    intro _ _ _ B _ _ _ f fL adj
    exact ⟨fun g => ⟨OMA.P_mo_364739.liftOfLeftAdj B adj g⟩,
           fun g => ⟨OMA.P_mo_364739.ranOfLeftAdj B adj g⟩⟩
  · -- (2b) Right adjoint yields Lan_f(g)
    intro _ _ _ B _ _ _ f fR adj g
    exact ⟨OMA.P_mo_364739.lanOfRightAdj B adj g⟩
  · -- (3) Exact converse characterization: right adjoint <-> absolute Rift_f(id_Y)
    intro _ _ _ B _ _ f
    constructor
    · rintro ⟨fR, ⟨adj⟩⟩
      let K0 := OMA.P_mo_364739.riftOfRightAdj B adj (B.id1 _)
      let e : OMA.S_mo_364739.Iso2 B fR (B.hcomp fR (B.id1 _)) :=
        ⟨B.rightUnitorInv fR, B.rightUnitor fR, B.rightUnitor_inv_right fR, B.rightUnitor_inv_left fR⟩
      let K := OMA.P_mo_364739.riftTransportIso B K0 e
      refine ⟨fR, K, ?_⟩
      intro Z k
      obtain ⟨Kk, hKk⟩ := OMA.P_mo_364739.riftOfRightAdj_abs B adj (B.id1 _) k
      let e2 : OMA.S_mo_364739.Iso2 B (B.hcomp fR k) (B.hcomp (B.hcomp fR (B.id1 _)) k) :=
        ⟨B.hcomp2 (B.rightUnitorInv fR) (B.id2 k), B.hcomp2 (B.rightUnitor fR) (B.id2 k),
         by rw [OMA.P_mo_364739.hcomp2_vcomp_right, B.rightUnitor_inv_right, B.hcomp2_id],
         by rw [OMA.P_mo_364739.hcomp2_vcomp_right, B.rightUnitor_inv_left, B.hcomp2_id]⟩
      refine ⟨OMA.P_mo_364739.riftTransportIso B Kk e2, ?_⟩
      dsimp only [OMA.P_mo_364739.riftTransportIso, K, e, e2]
      rw [hKk, B.vcomp_assoc]
      have hNat := OMA.P_mo_364739.assocInv_nat B (B.id2 f) (B.rightUnitorInv fR) (B.id2 k)
      rw [hNat, ← B.vcomp_assoc, OMA.P_mo_364739.hcomp2_vcomp_right]
    · rintro ⟨r, K, hAbs⟩
      obtain ⟨Kf, hKf⟩ := hAbs f
      exact ⟨r, ⟨OMA.P_mo_364739.adjOfAbsRiftData B f r K Kf hKf⟩⟩
  · -- (4) Explicit Serre-kernel bicategory formula
    intro _ _ _ S _ _ _ P Q
    exact ⟨⟨OMA.P_mo_364739.riftOfRightAdj S.toBicategory (S.rightAdj P) Q,
            OMA.P_mo_364739.riftOfRightAdj_abs S.toBicategory (S.rightAdj P) Q⟩,
           ⟨OMA.P_mo_364739.liftOfLeftAdj S.toBicategory (S.leftAdj P) Q⟩⟩
  · -- (5) Concrete non-degenerate Serre bicategory on FMKernel
    refine ⟨OMA.P_mo_364739.fmSerreBicat,
      fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      OMA.P_mo_364739.fm_distinct_2cells⟩
  · -- (6) Concrete non-symmetric Lift != Rift and non-existence witness on intOrderBicat
    refine ⟨?_, ?_, OMA.P_mo_364739.floor_ne_ceil, OMA.P_mo_364739.zeroMap_no_rift⟩
    · exact ⟨OMA.P_mo_364739.riftOfRightAdj OMA.S_mo_364739.intOrderBicat
        OMA.P_mo_364739.adjDoubleFloor (OMA.S_mo_364739.intOrderBicat.id1 PUnit.unit)⟩
    · exact ⟨OMA.P_mo_364739.liftOfLeftAdj OMA.S_mo_364739.intOrderBicat
        OMA.P_mo_364739.adjCeilDouble (OMA.S_mo_364739.intOrderBicat.id1 PUnit.unit)⟩
