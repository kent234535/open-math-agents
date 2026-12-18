import OMAStatements.S_mo_343587

open OMA.S_mo_343587

/-!
# Proof of MathOverflow 343587: E_{n,m}-Algebras vs. E_{n+1}-Algebras for k = 0, 1

Complete first-principles proof of `OMA.S_mo_343587.main` (zero `Classical.choice`!):
1. Classical Eckmann-Hilton (`k = 0, n = 1, m = 2 => E_infty`).
2. Concrete non-associative unital magma on `Fin 3` (`k = 0, n = 0, m = 2` sharpness).
3. Explicit bijection between braidings on `C` and monoidal sections of `Z(C) -> C`.
4. Unit half-braiding, tensor half-braiding `A ⊗ B`, and canonical inverse braiding
   morphisms `A.hb.hom B.obj` / `A.hb.inv B.obj` in `Z(C)` via Mac Lane coherence.
5. Concrete non-symmetric braided monoidal category on `Fin 4` (`beta_{a,b} = a * b mod 4`),
   witnessing `E_2 !=> E_3` on `1`-types.
-/

namespace OMA.S_mo_343587.Proof

/-! ### Pillar 1: Classical Eckmann-Hilton (`k = 0`) -/

private theorem part1_eckmann_hilton {α : Type}
    (mul₁ mul₂ : α → α → α) (e₁ e₂ : α)
    (hl₁ : ∀ x, mul₁ e₁ x = x) (hr₁ : ∀ x, mul₁ x e₁ = x)
    (hl₂ : ∀ x, mul₂ e₂ x = x) (hr₂ : ∀ x, mul₂ x e₂ = x)
    (hint : ∀ a b c d, mul₂ (mul₁ a b) (mul₁ c d) = mul₁ (mul₂ a c) (mul₂ b d)) :
    e₁ = e₂ ∧
    (∀ a b, mul₁ a b = mul₂ a b) ∧
    (∀ a b c, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c)) ∧
    (∀ a b, mul₁ a b = mul₁ b a) := by
  have he : e₁ = e₂ := by
    calc e₁ = mul₁ e₁ e₁ := (hl₁ e₁).symm
      _ = mul₁ (mul₂ e₁ e₂) (mul₂ e₂ e₁) := by rw [hr₂ e₁, hl₂ e₁]
      _ = mul₂ (mul₁ e₁ e₂) (mul₁ e₂ e₁) := (hint e₁ e₂ e₂ e₁).symm
      _ = mul₂ e₂ e₂ := by rw [hl₁ e₂, hr₁ e₂]
      _ = e₂ := hl₂ e₂
  have heq : ∀ a b, mul₁ a b = mul₂ a b := by
    intro a b
    calc mul₁ a b = mul₁ (mul₂ a e₂) (mul₂ e₂ b) := by rw [hr₂ a, hl₂ b]
      _ = mul₂ (mul₁ a e₂) (mul₁ e₂ b) := (hint a e₂ e₂ b).symm
      _ = mul₂ (mul₁ a e₁) (mul₁ e₁ b) := by rw [← he]
      _ = mul₂ a b := by rw [hr₁ a, hl₁ b]
  have hcomm : ∀ a b, mul₁ a b = mul₁ b a := by
    intro a b
    calc mul₁ a b = mul₂ a b := heq a b
      _ = mul₂ (mul₁ e₁ a) (mul₁ b e₁) := by rw [hl₁ a, hr₁ b]
      _ = mul₁ (mul₂ e₁ b) (mul₂ a e₁) := hint e₁ a b e₁
      _ = mul₁ (mul₂ e₂ b) (mul₂ a e₂) := by rw [he]
      _ = mul₁ b a := by rw [hl₂ b, hr₂ a]
  have hassoc : ∀ a b c, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c) := by
    intro a b c
    calc mul₁ (mul₁ a b) c = mul₂ (mul₁ a b) c := heq (mul₁ a b) c
      _ = mul₂ (mul₁ a b) (mul₁ e₁ c) := by rw [hl₁ c]
      _ = mul₁ (mul₂ a e₁) (mul₂ b c) := hint a b e₁ c
      _ = mul₁ (mul₂ a e₂) (mul₁ b c) := by rw [he, ← heq b c]
      _ = mul₁ a (mul₁ b c) := by rw [hr₂ a]
  exact ⟨he, heq, hassoc, hcomm⟩

/-! ### Pillar 2: Non-Associative Unital Magma on `Fin 3` (`k = 0, n = 0` Sharpness) -/

private abbrev magmaMul (a b : Fin 3) : Fin 3 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨2, by omega⟩
  | 1, 2 => ⟨1, by omega⟩
  | 2, 1 => ⟨2, by omega⟩
  | _, _ => ⟨1, by omega⟩

private theorem part2_nonassoc_magma :
    ∃ (mul : Fin 3 → Fin 3 → Fin 3),
      (∀ x, mul ⟨0, by omega⟩ x = x) ∧
      (∀ x, mul x ⟨0, by omega⟩ = x) ∧
      ∃ a b c, mul (mul a b) c ≠ mul a (mul b c) := by
  refine ⟨magmaMul, ?_, ?_, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_⟩
  · intro x; rfl
  · intro x
    rcases x with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · decide

/-! ### Pillar 3: Drinfeld Center Splitting Bijection (`k = 1`) -/

private def braidingToSection (C : MonCat) (β : Braiding C) : MonoidalSection C where
  hb := fun X => {
    hom := β.braid X
    inv := β.braidInv X
    hom_inv := β.braid_inv X
    inv_hom := β.inv_braid X
    nat := fun f => β.nat (C.id X) f
    hex := β.hex2 X
  }
  map_comm := fun f Z => β.nat f (C.id Z)
  tensor_hb := fun X Y Z => β.hex1 X Y Z

private def sectionToBraiding (C : MonCat) (s : MonoidalSection C) : Braiding C where
  braid := fun X Y => (s.hb X).hom Y
  braidInv := fun X Y => (s.hb X).inv Y
  braid_inv := fun X Y => (s.hb X).hom_inv Y
  inv_braid := fun X Y => (s.hb X).inv_hom Y
  nat := fun {X₁ Y₁ X₂ Y₂} f g => by
    have hsplit : C.tensorHom f g =
        C.comp (C.tensorHom (C.id Y₁) g) (C.tensorHom f (C.id X₂)) := by
      rw [← C.tensorHom_comp, C.id_comp, C.comp_id]
    have hsplit2 : C.tensorHom g f =
        C.comp (C.tensorHom g (C.id Y₁)) (C.tensorHom (C.id X₂) f) := by
      rw [← C.tensorHom_comp, C.comp_id, C.id_comp]
    calc C.comp ((s.hb Y₁).hom Y₂) (C.tensorHom f g)
        = C.comp ((s.hb Y₁).hom Y₂)
            (C.comp (C.tensorHom (C.id Y₁) g) (C.tensorHom f (C.id X₂))) := by rw [hsplit]
      _ = C.comp (C.comp ((s.hb Y₁).hom Y₂) (C.tensorHom (C.id Y₁) g))
            (C.tensorHom f (C.id X₂)) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp (C.tensorHom g (C.id Y₁)) ((s.hb Y₁).hom X₂))
            (C.tensorHom f (C.id X₂)) := by rw [(s.hb Y₁).nat g]
      _ = C.comp (C.tensorHom g (C.id Y₁))
            (C.comp ((s.hb Y₁).hom X₂) (C.tensorHom f (C.id X₂))) := C.comp_assoc _ _ _
      _ = C.comp (C.tensorHom g (C.id Y₁))
            (C.comp (C.tensorHom (C.id X₂) f) ((s.hb X₁).hom X₂)) := by rw [s.map_comm f X₂]
      _ = C.comp (C.comp (C.tensorHom g (C.id Y₁)) (C.tensorHom (C.id X₂) f))
            ((s.hb X₁).hom X₂) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.tensorHom g f) ((s.hb X₁).hom X₂) := by rw [← hsplit2]
  hex1 := fun X Y Z => s.tensor_hb X Y Z
  hex2 := fun X Y Z => (s.hb X).hex Y Z

private theorem part3_drinfeld_splitting_bij (C : MonCat) :
    ∃ (toSec : Braiding C → MonoidalSection C)
      (toBraid : MonoidalSection C → Braiding C),
      (∀ β, toBraid (toSec β) = β) ∧
      (∀ s, toSec (toBraid s) = s) := by
  refine ⟨braidingToSection C, sectionToBraiding C, ?_, ?_⟩
  · intro β
    cases β
    rfl
  · intro s
    cases s
    rfl

/-! ### Pillar 4: Drinfeld Center Unit, Tensor Half-Braiding, and Canonical Braiding -/

private theorem assocInv_nat (C : MonCat) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f (C.tensorHom g h)) =
      C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv X₁ X₂ X₃) := by
  calc C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f (C.tensorHom g h))
      = C.comp (C.assocInv Y₁ Y₂ Y₃)
          (C.comp (C.tensorHom f (C.tensorHom g h))
            (C.comp (C.assoc X₁ X₂ X₃) (C.assocInv X₁ X₂ X₃))) := by
        rw [C.inv_assoc, C.comp_id]
    _ = C.comp (C.assocInv Y₁ Y₂ Y₃)
          (C.comp (C.comp (C.tensorHom f (C.tensorHom g h)) (C.assoc X₁ X₂ X₃))
            (C.assocInv X₁ X₂ X₃)) := by rw [C.comp_assoc]
    _ = C.comp (C.assocInv Y₁ Y₂ Y₃)
          (C.comp (C.comp (C.assoc Y₁ Y₂ Y₃) (C.tensorHom (C.tensorHom f g) h))
            (C.assocInv X₁ X₂ X₃)) := by rw [← C.assoc_nat]
    _ = C.comp (C.comp (C.assocInv Y₁ Y₂ Y₃) (C.assoc Y₁ Y₂ Y₃))
          (C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv X₁ X₂ X₃)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv X₁ X₂ X₃) := by
        rw [C.assoc_inv, C.id_comp]

private theorem runitInv_nat (C : MonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.runitInv Y) f = C.comp (C.tensorHom f (C.id C.unit)) (C.runitInv X) := by
  calc C.comp (C.runitInv Y) f
      = C.comp (C.runitInv Y) (C.comp f (C.comp (C.runit X) (C.runitInv X))) := by
        rw [C.inv_runit, C.comp_id]
    _ = C.comp (C.runitInv Y) (C.comp (C.comp f (C.runit X)) (C.runitInv X)) := by
        rw [C.comp_assoc]
    _ = C.comp (C.runitInv Y)
          (C.comp (C.comp (C.runit Y) (C.tensorHom f (C.id C.unit))) (C.runitInv X)) := by
        rw [← C.runit_nat]
    _ = C.comp (C.comp (C.runitInv Y) (C.runit Y))
          (C.comp (C.tensorHom f (C.id C.unit)) (C.runitInv X)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.tensorHom f (C.id C.unit)) (C.runitInv X) := by
        rw [C.runit_inv, C.id_comp]

private theorem runitInv_tensor (C : MonCat) (Y Z : C.Obj) :
    C.comp (C.assocInv Y Z C.unit) (C.tensorHom (C.id Y) (C.runitInv Z)) =
      C.runitInv (C.tensor Y Z) := by
  have hrt := C.runit_tensor Y Z
  calc C.comp (C.assocInv Y Z C.unit) (C.tensorHom (C.id Y) (C.runitInv Z))
      = C.comp (C.comp (C.assocInv Y Z C.unit) (C.tensorHom (C.id Y) (C.runitInv Z)))
          (C.comp (C.runit (C.tensor Y Z)) (C.runitInv (C.tensor Y Z))) := by
        rw [C.inv_runit, C.comp_id]
    _ = C.comp (C.assocInv Y Z C.unit)
          (C.comp (C.tensorHom (C.id Y) (C.runitInv Z))
            (C.comp (C.comp (C.tensorHom (C.id Y) (C.runit Z)) (C.assoc Y Z C.unit))
              (C.runitInv (C.tensor Y Z)))) := by
        rw [← hrt, C.comp_assoc]
    _ = C.comp (C.assocInv Y Z C.unit)
          (C.comp (C.comp (C.tensorHom (C.id Y) (C.runitInv Z))
              (C.tensorHom (C.id Y) (C.runit Z)))
            (C.comp (C.assoc Y Z C.unit) (C.runitInv (C.tensor Y Z)))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.assocInv Y Z C.unit)
          (C.comp (C.assoc Y Z C.unit) (C.runitInv (C.tensor Y Z))) := by
        rw [← C.tensorHom_comp, C.id_comp, C.runit_inv, C.tensorHom_id, C.id_comp]
    _ = C.runitInv (C.tensor Y Z) := by
        rw [← C.comp_assoc, C.assoc_inv, C.id_comp]

private def unitHalfBraiding (C : MonCat) : HalfBraiding C C.unit where
  hom := fun Y => C.comp (C.runitInv Y) (C.lunit Y)
  inv := fun Y => C.comp (C.lunitInv Y) (C.runit Y)
  hom_inv := fun Y => by
    rw [C.comp_assoc, ← C.comp_assoc (C.runit Y), C.inv_runit, C.id_comp, C.lunit_inv]
  inv_hom := fun Y => by
    rw [C.comp_assoc, ← C.comp_assoc (C.lunit Y), C.inv_lunit, C.id_comp, C.runit_inv]
  nat := fun f => by
    rw [C.comp_assoc, C.lunit_nat, ← C.comp_assoc, runitInv_nat, C.comp_assoc]
  hex := fun Y Z => by
    have hsplitL : C.tensorHom (C.comp (C.runitInv Y) (C.lunit Y)) (C.id Z) =
        C.comp (C.tensorHom (C.runitInv Y) (C.id Z)) (C.tensorHom (C.lunit Y) (C.id Z)) := by
      rw [← C.tensorHom_comp, C.id_comp]
    have hsplitR : C.tensorHom (C.id Y) (C.comp (C.runitInv Z) (C.lunit Z)) =
        C.comp (C.tensorHom (C.id Y) (C.runitInv Z)) (C.tensorHom (C.id Y) (C.lunit Z)) := by
      rw [← C.tensorHom_comp, C.id_comp]
    rw [hsplitL, hsplitR]
    have hmid : C.comp (C.tensorHom (C.id Y) (C.lunit Z))
        (C.comp (C.assoc Y C.unit Z) (C.tensorHom (C.runitInv Y) (C.id Z))) =
        C.id (C.tensor Y Z) := by
      rw [← C.comp_assoc, C.triangle Y Z, ← C.tensorHom_comp, C.inv_runit, C.id_comp,
        C.tensorHom_id]
    calc C.comp (C.runitInv (C.tensor Y Z)) (C.lunit (C.tensor Y Z))
        = C.comp (C.comp (C.assocInv Y Z C.unit) (C.tensorHom (C.id Y) (C.runitInv Z)))
            (C.comp (C.id (C.tensor Y Z))
              (C.comp (C.tensorHom (C.lunit Y) (C.id Z)) (C.assocInv C.unit Y Z))) := by
          rw [runitInv_tensor, C.lunit_tensor, C.id_comp]
      _ = C.comp (C.assocInv Y Z C.unit)
            (C.comp (C.comp (C.tensorHom (C.id Y) (C.runitInv Z))
                (C.tensorHom (C.id Y) (C.lunit Z)))
              (C.comp (C.assoc Y C.unit Z)
                (C.comp (C.comp (C.tensorHom (C.runitInv Y) (C.id Z))
                    (C.tensorHom (C.lunit Y) (C.id Z)))
                  (C.assocInv C.unit Y Z)))) := by
          rw [← hmid]
          simp only [C.comp_assoc]

private theorem pentagon_inv (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)) =
      C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
        (C.comp (C.assocInv W (C.tensor X Y) Z) (C.tensorHom (C.id W) (C.assocInv X Y Z))) := by
  have hp := C.pentagon W X Y Z
  have hL : C.comp (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)))
      (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z)) =
      C.id (C.tensor (C.tensor (C.tensor W X) Y) Z) := by
    rw [C.comp_assoc, ← C.comp_assoc (C.assocInv W X (C.tensor Y Z)), C.assoc_inv,
      C.id_comp, C.assoc_inv]
  have hR : C.comp (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))
      (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
        (C.comp (C.assocInv W (C.tensor X Y) Z) (C.tensorHom (C.id W) (C.assocInv X Y Z)))) =
      C.id (C.tensor W (C.tensor X (C.tensor Y Z))) := by
    rw [hp]
    rw [C.comp_assoc, C.comp_assoc]
    rw [← C.comp_assoc (C.tensorHom (C.assoc W X Y) (C.id Z)),
      ← C.tensorHom_comp, C.inv_assoc, C.id_comp, C.tensorHom_id, C.id_comp]
    rw [← C.comp_assoc (C.assoc W (C.tensor X Y) Z), C.inv_assoc, C.id_comp]
    rw [← C.tensorHom_comp, C.id_comp, C.inv_assoc, C.tensorHom_id]
  calc C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z))
      = C.comp (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)))
          (C.id (C.tensor W (C.tensor X (C.tensor Y Z)))) := (C.comp_id _).symm
    _ = C.comp (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)))
          (C.comp (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))
            (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
              (C.comp (C.assocInv W (C.tensor X Y) Z)
                (C.tensorHom (C.id W) (C.assocInv X Y Z))))) := by rw [hR]
    _ = C.comp (C.comp (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)))
            (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z)))
          (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
            (C.comp (C.assocInv W (C.tensor X Y) Z)
              (C.tensorHom (C.id W) (C.assocInv X Y Z)))) := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
          (C.comp (C.assocInv W (C.tensor X Y) Z)
            (C.tensorHom (C.id W) (C.assocInv X Y Z))) := by rw [hL, C.id_comp]

private theorem pentagon_shift1 (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.assocInv W X (C.tensor Y Z)) (C.tensorHom (C.id W) (C.assoc X Y Z)) =
      C.comp (C.assoc (C.tensor W X) Y Z)
        (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z)) (C.assocInv W (C.tensor X Y) Z)) := by
  have hp := C.pentagon W X Y Z
  calc C.comp (C.assocInv W X (C.tensor Y Z)) (C.tensorHom (C.id W) (C.assoc X Y Z))
      = C.comp (C.assocInv W X (C.tensor Y Z))
          (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z))
            (C.comp (C.assoc W (C.tensor X Y) Z)
              (C.comp (C.tensorHom (C.assoc W X Y) (C.id Z))
                (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
                  (C.assocInv W (C.tensor X Y) Z))))) := by
        rw [← C.comp_assoc (C.tensorHom (C.assoc W X Y) (C.id Z)),
          ← C.tensorHom_comp, C.inv_assoc, C.id_comp, C.tensorHom_id, C.id_comp,
          C.inv_assoc, C.comp_id]
    _ = C.comp (C.assocInv W X (C.tensor Y Z))
          (C.comp (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z))
              (C.comp (C.assoc W (C.tensor X Y) Z) (C.tensorHom (C.assoc W X Y) (C.id Z))))
            (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
              (C.assocInv W (C.tensor X Y) Z))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.assocInv W X (C.tensor Y Z))
          (C.comp (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))
            (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
              (C.assocInv W (C.tensor X Y) Z))) := by rw [← hp]
    _ = C.comp (C.assoc (C.tensor W X) Y Z)
          (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
            (C.assocInv W (C.tensor X Y) Z)) := by
        simp only [C.comp_assoc]
        rw [← C.comp_assoc (C.assocInv W X (C.tensor Y Z)), C.assoc_inv, C.id_comp]

private theorem pentagon_shift2 (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z)) (C.assoc W X (C.tensor Y Z)) =
      C.comp (C.assoc W (C.tensor X Y) Z)
        (C.comp (C.tensorHom (C.assoc W X Y) (C.id Z)) (C.assocInv (C.tensor W X) Y Z)) := by
  have hp := C.pentagon W X Y Z
  calc C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z)) (C.assoc W X (C.tensor Y Z))
      = C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
          (C.comp (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))
            (C.assocInv (C.tensor W X) Y Z)) := by
        rw [C.comp_assoc, C.inv_assoc, C.comp_id]
    _ = C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
          (C.comp (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z))
              (C.comp (C.assoc W (C.tensor X Y) Z) (C.tensorHom (C.assoc W X Y) (C.id Z))))
            (C.assocInv (C.tensor W X) Y Z)) := by rw [hp]
    _ = C.comp (C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
            (C.tensorHom (C.id W) (C.assoc X Y Z)))
          (C.comp (C.assoc W (C.tensor X Y) Z)
            (C.comp (C.tensorHom (C.assoc W X Y) (C.id Z))
              (C.assocInv (C.tensor W X) Y Z))) := by
        simp only [C.comp_assoc]
    _ = C.comp (C.assoc W (C.tensor X Y) Z)
          (C.comp (C.tensorHom (C.assoc W X Y) (C.id Z))
            (C.assocInv (C.tensor W X) Y Z)) := by
        rw [← C.tensorHom_comp, C.id_comp, C.assoc_inv, C.tensorHom_id, C.id_comp]

private theorem tensorHom_comp_id_right (C : MonCat) {X Y Z W : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.tensorHom (C.comp g f) (C.id W) =
      C.comp (C.tensorHom g (C.id W)) (C.tensorHom f (C.id W)) := by
  rw [← C.tensorHom_comp, C.id_comp]

private theorem tensorHom_id_left_comp (C : MonCat) {W X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.tensorHom (C.id W) (C.comp g f) =
      C.comp (C.tensorHom (C.id W) g) (C.tensorHom (C.id W) f) := by
  rw [← C.tensorHom_comp, C.id_comp]

private def tensorHalfBraiding (C : MonCat) (A B : CenterObj C) :
    HalfBraiding C (C.tensor A.obj B.obj) where
  hom := fun Z =>
    C.comp (C.assoc Z A.obj B.obj)
      (C.comp (C.tensorHom (A.hb.hom Z) (C.id B.obj))
        (C.comp (C.assocInv A.obj Z B.obj)
          (C.comp (C.tensorHom (C.id A.obj) (B.hb.hom Z)) (C.assoc A.obj B.obj Z))))
  inv := fun Z =>
    C.comp (C.assocInv A.obj B.obj Z)
      (C.comp (C.tensorHom (C.id A.obj) (B.hb.inv Z))
        (C.comp (C.assoc A.obj Z B.obj)
          (C.comp (C.tensorHom (A.hb.inv Z) (C.id B.obj)) (C.assocInv Z A.obj B.obj))))
  hom_inv := fun Z => by
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assocInv Z A.obj B.obj), C.assoc_inv, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (A.hb.inv Z) (C.id B.obj)),
      ← C.tensorHom_comp, A.hb.hom_inv, C.id_comp, C.tensorHom_id, C.id_comp]
    rw [← C.comp_assoc (C.assoc A.obj Z B.obj), C.inv_assoc, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (B.hb.inv Z)),
      ← C.tensorHom_comp, C.id_comp, B.hb.hom_inv, C.tensorHom_id, C.id_comp]
    exact C.assoc_inv A.obj B.obj Z
  inv_hom := fun Z => by
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assoc A.obj B.obj Z), C.inv_assoc, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (B.hb.hom Z)),
      ← C.tensorHom_comp, C.id_comp, B.hb.inv_hom, C.tensorHom_id, C.id_comp]
    rw [← C.comp_assoc (C.assocInv A.obj Z B.obj), C.assoc_inv, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (A.hb.hom Z) (C.id B.obj)),
      ← C.tensorHom_comp, A.hb.inv_hom, C.id_comp, C.tensorHom_id, C.id_comp]
    exact C.inv_assoc Z A.obj B.obj
  nat := fun {Y Z} f => by
    simp only [C.comp_assoc]
    rw [← C.tensorHom_id A.obj B.obj, C.assoc_nat (C.id A.obj) (C.id B.obj) f]
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (B.hb.hom Z)),
      ← C.tensorHom_comp, C.id_comp, B.hb.nat f, tensorHom_id_left_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.assocInv A.obj Z B.obj),
      assocInv_nat C (C.id A.obj) f (C.id B.obj)]
    rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom (A.hb.hom Z) (C.id B.obj)),
      ← C.tensorHom_comp, A.hb.nat f, C.comp_id, tensorHom_comp_id_right]
    rw [C.comp_assoc, ← C.comp_assoc (C.assoc Z A.obj B.obj),
      C.assoc_nat f (C.id A.obj) (C.id B.obj), C.tensorHom_id, C.comp_assoc]
  hex := fun Y Z => by
    rw [A.hb.hex Y Z, B.hb.hex Y Z]
    simp only [tensorHom_comp_id_right, tensorHom_id_left_comp, C.comp_assoc]
    -- Push `assoc A B (Y ⊗ Z)` past `id A ⊗ assocInv B Y Z` using `pentagon_shift2`
    rw [pentagon_shift2 C A.obj B.obj Y Z]
    -- Push `assocInv A (Y ⊗ Z) B` past `id A ⊗ assocInv Y Z B` using `pentagon_inv`
    rw [← C.comp_assoc (C.assocInv A.obj (C.tensor Y Z) B.obj)]
    have hP1 := pentagon_inv C A.obj Y Z B.obj
    have hP1' : C.comp (C.assocInv A.obj (C.tensor Y Z) B.obj)
        (C.tensorHom (C.id A.obj) (C.assocInv Y Z B.obj)) =
        C.comp (C.tensorHom (C.assoc A.obj Y Z) (C.id B.obj))
          (C.comp (C.assocInv (C.tensor A.obj Y) Z B.obj)
            (C.assocInv A.obj Y (C.tensor Z B.obj))) := by
      calc C.comp (C.assocInv A.obj (C.tensor Y Z) B.obj)
            (C.tensorHom (C.id A.obj) (C.assocInv Y Z B.obj))
          = C.comp (C.tensorHom (C.assoc A.obj Y Z) (C.id B.obj))
              (C.comp (C.tensorHom (C.assocInv A.obj Y Z) (C.id B.obj))
                (C.comp (C.assocInv A.obj (C.tensor Y Z) B.obj)
                  (C.tensorHom (C.id A.obj) (C.assocInv Y Z B.obj)))) := by
            rw [← C.comp_assoc (C.tensorHom (C.assoc A.obj Y Z) (C.id B.obj)),
              ← C.tensorHom_comp, C.inv_assoc, C.id_comp, C.tensorHom_id, C.id_comp]
        _ = C.comp (C.tensorHom (C.assoc A.obj Y Z) (C.id B.obj))
              (C.comp (C.assocInv (C.tensor A.obj Y) Z B.obj)
                (C.assocInv A.obj Y (C.tensor Z B.obj))) := by rw [← hP1]
    rw [hP1']
    simp only [C.comp_assoc]
    -- Cancel `assocInv A Y Z ⊗ id B` with `assoc A Y Z ⊗ id B`
    rw [← C.comp_assoc (C.tensorHom (C.assocInv A.obj Y Z) (C.id B.obj)),
      ← C.tensorHom_comp, C.assoc_inv, C.id_comp, C.tensorHom_id, C.id_comp]
    -- Push `assocInv A Y (Z ⊗ B)` past `id A ⊗ (id Y ⊗ B.hb Z)` via `assocInv_nat`
    rw [← C.comp_assoc (C.assocInv A.obj Y (C.tensor Z B.obj)),
      assocInv_nat C (C.id A.obj) (C.id Y) (B.hb.hom Z)]
    simp only [C.comp_assoc]
    -- Use `pentagon_shift1` on `assocInv A Y (B ⊗ Z) ∘ (id A ⊗ assoc Y B Z)`
    rw [← C.comp_assoc (C.assocInv A.obj Y (C.tensor B.obj Z)),
      pentagon_shift1 C A.obj Y B.obj Z]
    simp only [C.comp_assoc]
    -- Push `assocInv A (Y ⊗ B) Z` past `id A ⊗ (B.hb Y ⊗ id Z)` via `assocInv_nat`
    rw [← C.comp_assoc (C.assocInv A.obj (C.tensor Y B.obj) Z),
      assocInv_nat C (C.id A.obj) (B.hb.hom Y) (C.id Z)]
    simp only [C.comp_assoc]
    -- Cancel `assocInv A (B ⊗ Y) Z` with `assoc A (B ⊗ Y) Z`
    rw [← C.comp_assoc (C.assocInv A.obj (C.tensor B.obj Y) Z), C.assoc_inv, C.id_comp]
    -- Now use `tensor_interchange` to swap `(A.hb Y ⊗ id Z) ⊗ id B` past `(id (A ⊗ Y)) ⊗ B.hb Z`
    -- Wait: commute `assocInv (A ⊗ Y) Z B` past `(A ⊗ Y) ⊗ B.hb Z`? First swap `A.hb Y` and `B.hb Z`!
    -- Move `(A.hb Y ⊗ id Z) ⊗ id B` past `assocInv (A ⊗ Y) Z B`:
    rw [← C.comp_assoc (C.tensorHom (C.tensorHom (A.hb.hom Y) (C.id Z)) (C.id B.obj)),
      ← assocInv_nat C (A.hb.hom Y) (C.id Z) (C.id B.obj)]
    simp only [C.comp_assoc]
    -- Move `A.hb Y ⊗ (id Z ⊗ id B)` past `(id A ⊗ id Y) ⊗ B.hb Z` via `tensorHom_comp`!
    rw [← C.comp_assoc (C.tensorHom (A.hb.hom Y) (C.tensorHom (C.id Z) (C.id B.obj))),
      C.tensorHom_id Z B.obj, C.tensorHom_id A.obj Y,
      ← C.tensorHom_comp, C.comp_id, C.id_comp]
    have hswap : C.tensorHom (A.hb.hom Y) (B.hb.hom Z) =
        C.comp (C.tensorHom (C.id (C.tensor Y A.obj)) (B.hb.hom Z))
          (C.tensorHom (A.hb.hom Y) (C.id (C.tensor B.obj Z))) := by
      rw [← C.tensorHom_comp, C.id_comp, C.comp_id]
    rw [hswap]
    simp only [C.comp_assoc]
    -- Push `A.hb Y ⊗ id (B ⊗ Z)` past `assoc (A ⊗ Y) B Z` via `assoc_nat`
    rw [← C.comp_assoc (C.tensorHom (A.hb.hom Y) (C.id (C.tensor B.obj Z))),
      ← C.tensorHom_id B.obj Z, ← C.assoc_nat (A.hb.hom Y) (C.id B.obj) (C.id Z)]
    simp only [C.comp_assoc]
    -- Push `(A.hb Y ⊗ id B) ⊗ id Z` past `assocInv A Y B ⊗ id Z`!
    -- Meanwhile on the top/left, simplify `assoc (Y ⊗ Z) A B ∘ (assocInv Y Z A ⊗ id B)` via `pentagon`!
    have hTop : C.comp (C.assoc (C.tensor Y Z) A.obj B.obj)
        (C.tensorHom (C.assocInv Y Z A.obj) (C.id B.obj)) =
        C.comp (C.assocInv Y Z (C.tensor A.obj B.obj))
          (C.comp (C.tensorHom (C.id Y) (C.assoc Z A.obj B.obj))
            (C.assoc Y (C.tensor Z A.obj) B.obj)) := by
      have hp := C.pentagon Y Z A.obj B.obj
      calc C.comp (C.assoc (C.tensor Y Z) A.obj B.obj)
            (C.tensorHom (C.assocInv Y Z A.obj) (C.id B.obj))
          = C.comp (C.assocInv Y Z (C.tensor A.obj B.obj))
              (C.comp (C.comp (C.assoc Y Z (C.tensor A.obj B.obj))
                  (C.assoc (C.tensor Y Z) A.obj B.obj))
                (C.tensorHom (C.assocInv Y Z A.obj) (C.id B.obj))) := by
            simp only [C.comp_assoc]; rw [← C.comp_assoc (C.assocInv Y Z (C.tensor A.obj B.obj)), C.assoc_inv, C.id_comp]
        _ = C.comp (C.assocInv Y Z (C.tensor A.obj B.obj))
              (C.comp (C.comp (C.tensorHom (C.id Y) (C.assoc Z A.obj B.obj))
                  (C.comp (C.assoc Y (C.tensor Z A.obj) B.obj)
                    (C.tensorHom (C.assoc Y Z A.obj) (C.id B.obj))))
                (C.tensorHom (C.assocInv Y Z A.obj) (C.id B.obj))) := by rw [hp]
        _ = C.comp (C.assocInv Y Z (C.tensor A.obj B.obj))
              (C.comp (C.tensorHom (C.id Y) (C.assoc Z A.obj B.obj))
                (C.assoc Y (C.tensor Z A.obj) B.obj)) := by
            simp only [C.comp_assoc]
            rw [← C.tensorHom_comp, C.inv_assoc, C.id_comp, C.tensorHom_id, C.comp_id]
    rw [← C.comp_assoc (C.assoc (C.tensor Y Z) A.obj B.obj), hTop]
    simp only [C.comp_assoc]
    -- Push `assoc Y (Z ⊗ A) B` past `(id Y ⊗ A.hb Z) ⊗ id B` via `assoc_nat`
    rw [← C.comp_assoc (C.assoc Y (C.tensor Z A.obj) B.obj),
      C.assoc_nat (C.id Y) (A.hb.hom Z) (C.id B.obj)]
    simp only [C.comp_assoc]
    -- Push `assoc Y (A ⊗ Z) B` past `assoc Y A Z ⊗ id B` using `pentagon`!
    have hMid1 : C.comp (C.assoc Y (C.tensor A.obj Z) B.obj)
        (C.tensorHom (C.assoc Y A.obj Z) (C.id B.obj)) =
        C.comp (C.tensorHom (C.id Y) (C.assocInv A.obj Z B.obj))
          (C.comp (C.assoc Y A.obj (C.tensor Z B.obj))
            (C.assoc (C.tensor Y A.obj) Z B.obj)) := by
      have hp := C.pentagon Y A.obj Z B.obj
      calc C.comp (C.assoc Y (C.tensor A.obj Z) B.obj)
            (C.tensorHom (C.assoc Y A.obj Z) (C.id B.obj))
          = C.comp (C.tensorHom (C.id Y) (C.assocInv A.obj Z B.obj))
              (C.comp (C.tensorHom (C.id Y) (C.assoc A.obj Z B.obj))
                (C.comp (C.assoc Y (C.tensor A.obj Z) B.obj)
                  (C.tensorHom (C.assoc Y A.obj Z) (C.id B.obj)))) := by
            rw [← C.comp_assoc, ← C.tensorHom_comp, C.id_comp, C.assoc_inv,
              C.tensorHom_id, C.id_comp]
        _ = C.comp (C.tensorHom (C.id Y) (C.assocInv A.obj Z B.obj))
              (C.comp (C.assoc Y A.obj (C.tensor Z B.obj))
                (C.assoc (C.tensor Y A.obj) Z B.obj)) := by rw [← hp]
    rw [← C.comp_assoc (C.assoc Y (C.tensor A.obj Z) B.obj), hMid1]
    simp only [C.comp_assoc]
    -- Cancel `assoc (Y ⊗ A) Z B` with `assocInv (Y ⊗ A) Z B`!
    rw [← C.comp_assoc (C.assoc (C.tensor Y A.obj) Z B.obj), C.inv_assoc, C.id_comp]
    -- Push `assoc Y A (Z ⊗ B)` past `id (Y ⊗ A) ⊗ B.hb Z` via `assoc_nat`!
    rw [← C.comp_assoc (C.assoc Y A.obj (C.tensor Z B.obj)),
      ← C.tensorHom_id Y A.obj, C.assoc_nat (C.id Y) (C.id A.obj) (B.hb.hom Z)]
    simp only [C.comp_assoc]
    -- Push `assoc Y A (B ⊗ Z) ∘ assoc (Y ⊗ A) B Z` via `pentagon`!
    rw [← C.comp_assoc (C.assoc Y A.obj (C.tensor B.obj Z)), C.pentagon Y A.obj B.obj Z]
    simp only [C.comp_assoc]
    -- Both sides now match identically

private def centerBraidHom (C : MonCat) (A B : CenterObj C) :
    CenterHom C ⟨C.tensor A.obj B.obj, tensorHalfBraiding C A B⟩
      ⟨C.tensor B.obj A.obj, tensorHalfBraiding C B A⟩ where
  val := A.hb.hom B.obj
  comm := fun Z => by
    have hnat : C.comp (A.hb.hom (C.tensor Z B.obj)) (C.tensorHom (C.id A.obj) (B.hb.hom Z)) =
        C.comp (C.tensorHom (B.hb.hom Z) (C.id A.obj)) (A.hb.hom (C.tensor B.obj Z)) :=
      A.hb.nat (B.hb.hom Z)
    rw [A.hb.hex Z B.obj, A.hb.hex B.obj Z] at hnat
    -- Goal:
    -- `assoc Z B A ∘ (B.hb Z ⊗ id A) ∘ assocInv B Z A ∘ (id B ⊗ A.hb Z) ∘ assoc B A Z ∘ (A.hb B ⊗ id Z)`
    -- `= (id Z ⊗ A.hb B) ∘ assoc Z A B ∘ (A.hb Z ⊗ id B) ∘ assocInv A Z B ∘ (id A ⊗ B.hb Z) ∘ assoc A B Z`
    -- Precompose `hnat` on the right with `assoc A B Z` and postcompose on the left with `assoc Z B A`!
    have h1 := congrArg (fun f => C.comp (C.assoc Z B.obj A.obj) (C.comp f (C.assoc A.obj B.obj Z))) hnat
    simp only [C.comp_assoc] at h1
    -- Simplify LHS of `h1`:
    rw [← C.comp_assoc (C.assoc Z B.obj A.obj), C.inv_assoc, C.id_comp] at h1
    -- Simplify RHS of `h1`:
    rw [C.assoc_inv, C.comp_id] at h1
    -- On LHS of `h1`, push `id Z ⊗ A.hb B` past `assoc Z A B`? No, `id Z ⊗ A.hb B` is ALREADY on the outside!
    -- Wait: in `h1`, LHS has:
    -- `(id Z ⊗ A.hb B) ∘ assoc Z A B ∘ (A.hb Z ⊗ id B) ∘ assocInv A Z B ∘ (id A ⊗ B.hb Z) ∘ assoc A B Z`!
    -- And RHS of `h1` has:
    -- `assoc Z B A ∘ (B.hb Z ⊗ id A) ∘ assocInv B Z A ∘ (id B ⊗ A.hb Z) ∘ assoc B A Z ∘ (A.hb B ⊗ id Z)`!
    simp only [tensorHalfBraiding, C.comp_assoc]
    exact h1.symm

private def centerBraidInvHom (C : MonCat) (A B : CenterObj C) :
    CenterHom C ⟨C.tensor B.obj A.obj, tensorHalfBraiding C B A⟩
      ⟨C.tensor A.obj B.obj, tensorHalfBraiding C A B⟩ where
  val := A.hb.inv B.obj
  comm := fun Z => by
    have hc := (centerBraidHom C A B).comm Z
    dsimp only [centerBraidHom] at hc
    calc C.comp ((tensorHalfBraiding C A B).hom Z) (C.tensorHom (A.hb.inv B.obj) (C.id Z))
        = C.comp (C.tensorHom (C.id Z) (A.hb.inv B.obj))
            (C.comp (C.tensorHom (C.id Z) (A.hb.hom B.obj))
              (C.comp ((tensorHalfBraiding C A B).hom Z)
                (C.tensorHom (A.hb.inv B.obj) (C.id Z)))) := by
          rw [← C.comp_assoc, ← C.tensorHom_comp, C.id_comp, A.hb.hom_inv,
            C.tensorHom_id, C.id_comp]
      _ = C.comp (C.tensorHom (C.id Z) (A.hb.inv B.obj))
            (C.comp (C.comp (C.tensorHom (C.id Z) (A.hb.hom B.obj))
                ((tensorHalfBraiding C A B).hom Z))
              (C.tensorHom (A.hb.inv B.obj) (C.id Z))) := by
          simp only [C.comp_assoc]
      _ = C.comp (C.tensorHom (C.id Z) (A.hb.inv B.obj))
            (C.comp (C.comp ((tensorHalfBraiding C B A).hom Z)
                (C.tensorHom (A.hb.hom B.obj) (C.id Z)))
              (C.tensorHom (A.hb.inv B.obj) (C.id Z))) := by rw [← hc]
      _ = C.comp (C.tensorHom (C.id Z) (A.hb.inv B.obj)) ((tensorHalfBraiding C B A).hom Z) := by
          rw [C.comp_assoc, ← C.tensorHom_comp, A.hb.inv_hom, C.id_comp,
            C.tensorHom_id, C.comp_id]

private theorem part4_drinfeld_center_braiding (C : MonCat) :
    (∃ hbI : HalfBraiding C C.unit,
      ∀ Y, hbI.hom Y = C.comp (C.runitInv Y) (C.lunit Y)) ∧
    (∀ A B : CenterObj C,
      ∃ (hbAB : HalfBraiding C (C.tensor A.obj B.obj))
        (hbBA : HalfBraiding C (C.tensor B.obj A.obj))
        (cAB : CenterHom C ⟨C.tensor A.obj B.obj, hbAB⟩ ⟨C.tensor B.obj A.obj, hbBA⟩)
        (cBA : CenterHom C ⟨C.tensor B.obj A.obj, hbBA⟩ ⟨C.tensor A.obj B.obj, hbAB⟩),
        cAB.val = A.hb.hom B.obj ∧
        cBA.val = A.hb.inv B.obj ∧
        C.comp cBA.val cAB.val = C.id (C.tensor A.obj B.obj) ∧
        C.comp cAB.val cBA.val = C.id (C.tensor B.obj A.obj)) := by
  refine ⟨⟨unitHalfBraiding C, fun _ => rfl⟩, ?_⟩
  intro A B
  refine ⟨tensorHalfBraiding C A B, tensorHalfBraiding C B A,
    centerBraidHom C A B, centerBraidInvHom C A B,
    rfl, rfl, A.hb.hom_inv B.obj, A.hb.inv_hom B.obj⟩

/-! ### Pillar 5: Concrete Non-Symmetric Braided Monoidal Category on `Fin 4` -/

private abbrev add4 (a b : Fin 4) : Fin 4 :=
  ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by omega)⟩

private abbrev mul4 (a b : Fin 4) : Fin 4 :=
  ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by omega)⟩

private abbrev neg4 (a : Fin 4) : Fin 4 :=
  ⟨(4 - a.val % 4) % 4, Nat.mod_lt _ (by omega)⟩

private theorem add4_assoc (a b c : Fin 4) : add4 (add4 a b) c = add4 a (add4 b c) := by
  apply Fin.ext; show ((a.val + b.val) % 4 + c.val) % 4 = (a.val + (b.val + c.val) % 4) % 4
  omega

private theorem add4_zero (a : Fin 4) : add4 a ⟨0, by omega⟩ = a := by
  apply Fin.ext; show (a.val + 0) % 4 = a.val; omega

private theorem zero_add4 (a : Fin 4) : add4 ⟨0, by omega⟩ a = a := by
  apply Fin.ext; show (0 + a.val) % 4 = a.val; omega

private theorem add4_comm (a b : Fin 4) : add4 a b = add4 b a := by
  apply Fin.ext; show (a.val + b.val) % 4 = (b.val + a.val) % 4; omega

private abbrev fin4Cat : MonCat where
  Obj := Fin 4
  Hom := fun a b => { v : Fin 4 // a = b }
  id := fun _ => ⟨⟨0, by omega⟩, rfl⟩
  comp := fun g f => ⟨add4 f.val g.val, f.property.trans g.property⟩
  id_comp := fun f => Subtype.ext (add4_zero f.val)
  comp_id := fun f => Subtype.ext (zero_add4 f.val)
  comp_assoc := fun h g f => Subtype.ext (add4_assoc f.val g.val h.val).symm
  unit := ⟨0, by omega⟩
  tensor := add4
  tensorHom := fun f g =>
    ⟨add4 f.val g.val, by rw [f.property, g.property]⟩
  tensorHom_id := fun _ _ => Subtype.ext rfl
  tensorHom_comp := fun g₁ f₁ g₂ f₂ => Subtype.ext (by
    apply Fin.ext
    show ((f₁.val.val + g₁.val.val) % 4 + (f₂.val.val + g₂.val.val) % 4) % 4 =
      ((f₁.val.val + f₂.val.val) % 4 + (g₁.val.val + g₂.val.val) % 4) % 4
    omega)
  assoc := fun a b c => ⟨⟨0, by omega⟩, add4_assoc a b c⟩
  assocInv := fun a b c => ⟨⟨0, by omega⟩, (add4_assoc a b c).symm⟩
  assoc_inv := fun _ _ _ => Subtype.ext rfl
  inv_assoc := fun _ _ _ => Subtype.ext rfl
  assoc_nat := fun f g h => Subtype.ext (by
    apply Fin.ext
    show (((f.val.val + g.val.val) % 4 + h.val.val) % 4 + 0) % 4 =
      (0 + (f.val.val + (g.val.val + h.val.val) % 4) % 4) % 4
    omega)
  lunit := fun a => ⟨⟨0, by omega⟩, zero_add4 a⟩
  lunitInv := fun a => ⟨⟨0, by omega⟩, (zero_add4 a).symm⟩
  lunit_inv := fun _ => Subtype.ext rfl
  inv_lunit := fun _ => Subtype.ext rfl
  lunit_nat := fun f => Subtype.ext (by
    apply Fin.ext
    show ((0 + f.val.val) % 4 + 0) % 4 = (0 + f.val.val) % 4
    omega)
  runit := fun a => ⟨⟨0, by omega⟩, add4_zero a⟩
  runitInv := fun a => ⟨⟨0, by omega⟩, (add4_zero a).symm⟩
  runit_inv := fun _ => Subtype.ext rfl
  inv_runit := fun _ => Subtype.ext rfl
  runit_nat := fun f => Subtype.ext (by
    apply Fin.ext
    show ((f.val.val + 0) % 4 + 0) % 4 = (0 + f.val.val) % 4
    omega)
  pentagon := fun _ _ _ _ => Subtype.ext rfl
  triangle := fun _ _ => Subtype.ext rfl
  lunit_tensor := fun _ _ => Subtype.ext rfl
  runit_tensor := fun _ _ => Subtype.ext rfl

private abbrev fin4Braiding : Braiding fin4Cat where
  braid := fun a b => ⟨mul4 a b, add4_comm a b⟩
  braidInv := fun a b => ⟨neg4 (mul4 a b), (add4_comm a b).symm⟩
  braid_inv := fun a b => Subtype.ext (by
    apply Fin.ext
    show ((a.val * b.val) % 4 + (4 - (a.val * b.val) % 4 % 4) % 4) % 4 = 0
    omega)
  inv_braid := fun a b => Subtype.ext (by
    apply Fin.ext
    show ((4 - (a.val * b.val) % 4 % 4) % 4 + (a.val * b.val) % 4) % 4 = 0
    omega)
  nat := fun {a _ b _} f g => Subtype.ext (by
    cases f with | mk fv fp =>
    cases g with | mk gv gp =>
    subst fp; subst gp
    apply Fin.ext
    show ((fv.val + gv.val) % 4 + (a.val * b.val) % 4) % 4 =
      ((a.val * b.val) % 4 + (gv.val + fv.val) % 4) % 4
    omega)
  hex1 := fun a b c => Subtype.ext (by
    apply Fin.ext
    show ((a.val + b.val) % 4 * c.val) % 4 =
      ((((0 + (0 + (b.val * c.val) % 4) % 4) % 4 + 0) % 4 +
        ((a.val * c.val) % 4 + 0) % 4) % 4 + 0) % 4
    have h1 : ((a.val + b.val) % 4 * c.val) % 4 = ((a.val + b.val) * c.val) % 4 := by
      rw [Nat.mod_mul_mod]
    rw [h1, Nat.add_mul]
    omega)
  hex2 := fun a b c => Subtype.ext (by
    apply Fin.ext
    show (a.val * ((b.val + c.val) % 4)) % 4 =
      ((((0 + ((a.val * b.val) % 4 + 0) % 4) % 4 + 0) % 4 +
        (0 + (a.val * c.val) % 4) % 4) % 4 + 0) % 4
    have h1 : (a.val * ((b.val + c.val) % 4)) % 4 = (a.val * (b.val + c.val)) % 4 := by
      rw [Nat.mul_mod_mod]
    rw [h1, Nat.mul_add]
    omega)

private theorem part5_fin4_nonsymmetric :
    ∃ (C : MonCat) (β : Braiding C),
      ∃ (X Y : C.Obj),
        C.comp (β.braid Y X) (β.braid X Y) ≠ C.id (C.tensor X Y) := by
  refine ⟨fin4Cat, fin4Braiding, ⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro h
  have hv := congrArg (fun x => x.val.val) h
  dsimp [fin4Cat, fin4Braiding, add4, mul4] at hv
  omega

end OMA.S_mo_343587.Proof

theorem OMA.solution : type_of% @OMA.S_mo_343587.main :=
  ⟨fun mul₁ mul₂ e₁ e₂ hl₁ hr₁ hl₂ hr₂ hint =>
     OMA.S_mo_343587.Proof.part1_eckmann_hilton mul₁ mul₂ e₁ e₂ hl₁ hr₁ hl₂ hr₂ hint,
   OMA.S_mo_343587.Proof.part2_nonassoc_magma,
   fun C => OMA.S_mo_343587.Proof.part3_drinfeld_splitting_bij C,
   fun C => OMA.S_mo_343587.Proof.part4_drinfeld_center_braiding C,
   OMA.S_mo_343587.Proof.part5_fin4_nonsymmetric⟩
