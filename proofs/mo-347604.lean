import OMAStatements.S_mo_347604

namespace OMA.P_mo_347604

open OMA.S_mo_347604

universe u

/-!
# Proof of `mo-347604`: Lie Algebras in Braided Monoidal Categories and Koszul Duality

Purely constructive proof (zero `Classical.choice`) of all four parts of `OMA.S_mo_347604.main`:
1. Involutive braided monoids (`c² = id`): braided skew-symmetry, cyclic braided Jacobi,
   braided Leibniz, and quadratic orthogonality `b ∘ (id + c) = 0`.
2. Non-symmetric obstruction (`c² ≠ id`) and explicit witness `ℤ[ω][x]/(x⁴)` (`ω² + ω + 1 = 0`)
   in a universe-polymorphic `AddBraidedCat.{u}`.
3. Free braided-commutative algebra `Comm_c(V) = T(V)/I_c = T(V)/L_c(V)⁺`, universal property,
   collapse identity `(1 - q(i,j)q(j,i)) · e_i e_j = 0`, and non-collapse of the involutive
   quantum plane via formal quantum power series `R_q[[x, y]]`.
4. Woronowicz degree-3 quantum symmetrizer `𝔖₃` factorizations using only the Yang–Baxter equation.
-/

-- ============================================================================
-- Section 1: Additive Braided Monoidal Category & Yang–Baxter Lemmas
-- ============================================================================

section CatLemmas

variable (C : AddBraidedCat.{u})

private theorem cat_add_zero {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

private theorem cat_add_right_neg {X Y : C.Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.add_left_neg]

private theorem cat_neg_eq_of_add_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f g = C.zero X Y) : C.neg f = g := by
  have h1 := congrArg (C.add (C.neg f)) h
  rw [← C.add_assoc, C.add_left_neg, C.zero_add, cat_add_zero] at h1
  exact h1.symm

private theorem cat_neg_neg {X Y : C.Obj} (f : C.Hom X Y) : C.neg (C.neg f) = f :=
  cat_neg_eq_of_add_eq_zero C (C.add_left_neg f)

private theorem cat_neg_add {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  apply cat_neg_eq_of_add_eq_zero
  rw [C.add_assoc, ← C.add_assoc g (C.neg f) (C.neg g), C.add_comm g (C.neg f),
      C.add_assoc (C.neg f) g (C.neg g), cat_add_right_neg, cat_add_zero, cat_add_right_neg]

private theorem cat_comp_zero {X Y Z : C.Obj} (g : C.Hom Y Z) :
    C.comp g (C.zero X Y) = C.zero X Z := by
  have h : C.add (C.comp g (C.zero X Y)) (C.comp g (C.zero X Y)) = C.comp g (C.zero X Y) := by
    rw [← C.comp_add, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.comp g (C.zero X Y)))) h
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2
  exact h2

private theorem cat_zero_comp {X Y Z : C.Obj} (f : C.Hom X Y) :
    C.comp (C.zero Y Z) f = C.zero X Z := by
  have h : C.add (C.comp (C.zero Y Z) f) (C.comp (C.zero Y Z) f) = C.comp (C.zero Y Z) f := by
    rw [← C.add_comp, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.comp (C.zero Y Z) f))) h
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2
  exact h2

private theorem cat_comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  symm
  apply cat_neg_eq_of_add_eq_zero
  rw [← C.comp_add, cat_add_right_neg, cat_comp_zero]

private theorem cat_neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  symm
  apply cat_neg_eq_of_add_eq_zero
  rw [← C.add_comp, cat_add_right_neg, cat_zero_comp]

private theorem cat_tensor_zero_left {X₁ Y₁ X₂ Y₂ : C.Obj} (g : C.Hom X₂ Y₂) :
    C.tensorHom (C.zero X₁ Y₁) g = C.zero (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) := by
  have h : C.add (C.tensorHom (C.zero X₁ Y₁) g) (C.tensorHom (C.zero X₁ Y₁) g) =
      C.tensorHom (C.zero X₁ Y₁) g := by
    rw [← C.tensor_add_left, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.tensorHom (C.zero X₁ Y₁) g))) h
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2
  exact h2

private theorem cat_tensor_zero_right {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) :
    C.tensorHom f (C.zero X₂ Y₂) = C.zero (C.tensorObj X₁ X₂) (C.tensorObj Y₁ Y₂) := by
  have h : C.add (C.tensorHom f (C.zero X₂ Y₂)) (C.tensorHom f (C.zero X₂ Y₂)) =
      C.tensorHom f (C.zero X₂ Y₂) := by
    rw [← C.tensor_add_right, C.zero_add]
  have h2 := congrArg (C.add (C.neg (C.tensorHom f (C.zero X₂ Y₂)))) h
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2
  exact h2

private theorem cat_tensor_neg_left {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom (C.neg f) g = C.neg (C.tensorHom f g) := by
  symm
  apply cat_neg_eq_of_add_eq_zero
  rw [← C.tensor_add_left, cat_add_right_neg, cat_tensor_zero_left]

private theorem cat_tensor_neg_right {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensorHom f (C.neg g) = C.neg (C.tensorHom f g) := by
  symm
  apply cat_neg_eq_of_add_eq_zero
  rw [← C.tensor_add_right, cat_add_right_neg, cat_tensor_zero_right]

private theorem castHom_eq_cast {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) : castHom C hX hY f = cast (congrArg₂ C.Hom hX hY) f := by
  cases hX; cases hY; rfl

private theorem castHom_rfl_eq_cast {X Y Y' : C.Obj} (hY : Y = Y') (f : C.Hom X Y) :
    castHom C rfl hY f = cast (congrArg (C.Hom X) hY) f := by
  cases hY; rfl

private theorem castHom_trans {X X' X'' Y Y' Y'' : C.Obj}
    (hX₁ : X = X') (hX₂ : X' = X'') (hY₁ : Y = Y') (hY₂ : Y' = Y'') (f : C.Hom X Y) :
    castHom C hX₂ hY₂ (castHom C hX₁ hY₁ f) = castHom C (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  cases hX₁; cases hX₂; cases hY₁; cases hY₂; rfl

private theorem castHom_comp {X X' Y Y' Z Z' : C.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (castHom C hY hZ g) (castHom C hX hY f) = castHom C hX hZ (C.comp g f) := by
  cases hX; cases hY; cases hZ; rfl

private theorem castHom_add {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f g : C.Hom X Y) :
    castHom C hX hY (C.add f g) = C.add (castHom C hX hY f) (castHom C hX hY g) := by
  cases hX; cases hY; rfl

private theorem castHom_neg {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    (f : C.Hom X Y) :
    castHom C hX hY (C.neg f) = C.neg (castHom C hX hY f) := by
  cases hX; cases hY; rfl

private theorem castHom_id_comp {X Y Z : C.Obj} (hY : X = Y) (g : C.Hom Y Z) :
    C.comp g (castHom C rfl hY (C.id X)) = castHom C hY.symm rfl g := by
  cases hY; exact C.comp_id g

private theorem castHom_inj {X X' Y Y' : C.Obj} (hX : X = X') (hY : Y = Y')
    {f g : C.Hom X Y} (h : castHom C hX hY f = castHom C hX hY g) : f = g := by
  cases hX; cases hY; exact h

/-- Yang–Baxter equation `c₁₂ ∘ c₂₃ ∘ c₁₂ = c₂₃ ∘ c₁₂ ∘ c₂₃` from naturality and hexagon. -/
private theorem braid_ybe (X : C.Obj) :
    C.comp (braid12 C X) (C.comp (braid23 C X) (braid12 C X)) =
      C.comp (braid23 C X) (C.comp (braid12 C X) (braid23 C X)) := by
  have hnat := C.braid_nat (C.braid X X) (C.id X)
  have hhex := C.hexagon_left X X X
  rw [← castHom_rfl_eq_cast, ← castHom_eq_cast] at hhex
  have hL : C.comp (C.braid (C.tensorObj X X) X) (C.tensorHom (C.braid X X) (C.id X)) =
      castHom C rfl (C.tensor_assoc X X X)
        (C.comp (braid12 C X) (C.comp (braid23 C X) (braid12 C X))) := by
    rw [hhex, C.comp_assoc]
    change C.comp (castHom C rfl (C.tensor_assoc X X X) (braid12 C X))
        (C.comp (braid23 C X) (braid12 C X)) = _
    rw [← castHom_comp C rfl rfl (C.tensor_assoc X X X)]
    rfl
  have hR : C.comp (C.tensorHom (C.id X) (C.braid X X)) (C.braid (C.tensorObj X X) X) =
      castHom C rfl (C.tensor_assoc X X X)
        (C.comp (braid23 C X) (C.comp (braid12 C X) (braid23 C X))) := by
    rw [hhex, ← C.comp_assoc]
    have h1 : C.comp (C.tensorHom (C.id X) (C.braid X X))
        (castHom C rfl (C.tensor_assoc X X X) (braid12 C X)) =
        castHom C rfl (C.tensor_assoc X X X) (C.comp (braid23 C X) (braid12 C X)) := by
      have h2 := castHom_comp C rfl (C.tensor_assoc X X X) (C.tensor_assoc X X X)
        (braid23 C X) (braid12 C X)
      have h3 : castHom C (C.tensor_assoc X X X) (C.tensor_assoc X X X) (braid23 C X) =
          C.tensorHom (C.id X) (C.braid X X) := by
        unfold braid23
        rw [castHom_trans]
        rfl
      rw [h3] at h2
      exact h2
    change C.comp (C.comp (C.tensorHom (C.id X) (C.braid X X))
        (castHom C rfl (C.tensor_assoc X X X) (braid12 C X))) (braid23 C X) = _
    rw [h1]
    have h4 := castHom_comp C rfl rfl (C.tensor_assoc X X X)
      (C.comp (braid23 C X) (braid12 C X)) (braid23 C X)
    change C.comp (castHom C rfl (C.tensor_assoc X X X) (C.comp (braid23 C X) (braid12 C X)))
      (castHom C rfl rfl (braid23 C X)) = _
    rw [h4, C.comp_assoc]
  apply castHom_inj C rfl (C.tensor_assoc X X X)
  rw [← hL, ← hR]
  exact hnat

end CatLemmas

-- ============================================================================
-- Section 2: Part 4 — Woronowicz Quantum Symmetrizer `𝔖₃` Factorizations
-- ============================================================================

section Part4

variable (C : AddBraidedCat.{u})

private theorem quantumSym3_factorizations (X : C.Obj) :
    let e3 := C.id (C.tensorObj (C.tensorObj X X) X)
    let c12 := braid12 C X
    let c23 := braid23 C X
    let s3 := quantumSym3 C X
    s3 = C.comp (C.add (C.add e3 c23) (C.comp c12 c23)) (C.add e3 c12) ∧
    s3 = C.comp (C.add (C.add e3 c12) (C.comp c23 c12)) (C.add e3 c23) ∧
    s3 = C.comp (C.add e3 c12) (C.add (C.add e3 c23) (C.comp c23 c12)) ∧
    s3 = C.comp (C.add e3 c23) (C.add (C.add e3 c12) (C.comp c12 c23)) := by
  intro e3 c12 c23 s3
  have hybe : C.comp c12 (C.comp c23 c12) = C.comp c23 (C.comp c12 c23) := braid_ybe C X
  have h4 : ∀ a b c d : C.Hom (C.tensorObj (C.tensorObj X X) X) (C.tensorObj (C.tensorObj X X) X),
      C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
    intro a b c d
    rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]
  have hs3 : s3 = C.add (C.add (C.add e3 c12) (C.add c23 (C.comp c12 c23)))
      (C.add (C.comp c23 c12) (C.comp c12 (C.comp c23 c12))) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (e3 + c23 + c12 c23) ∘ (e3 + c12)
    rw [hs3, C.comp_add, C.comp_id, C.add_comp, C.add_comp, C.id_comp, C.comp_assoc]
    rw [h4 (C.add e3 c23) (C.comp c12 c23) (C.add c12 (C.comp c23 c12)) (C.comp c12 (C.comp c23 c12))]
    rw [h4 e3 c23 c12 (C.comp c23 c12), C.add_comm (C.comp c12 c23) (C.comp c12 (C.comp c23 c12))]
    rw [C.add_assoc (C.add e3 c12), C.add_assoc (C.add e3 c12)]
    congr 1
    rw [h4 c23 (C.comp c23 c12) (C.comp c12 (C.comp c23 c12)) (C.comp c12 c23)]
    rw [C.add_comm (C.comp c23 c12) (C.comp c12 c23),
        h4 c23 (C.comp c12 (C.comp c23 c12)) (C.comp c12 c23) (C.comp c23 c12),
        C.add_comm (C.comp c12 (C.comp c23 c12)) (C.comp c23 c12)]
  · -- (e3 + c12 + c23 c12) ∘ (e3 + c23)
    rw [hs3, C.comp_add, C.comp_id, C.add_comp, C.add_comp, C.id_comp, C.comp_assoc, ← hybe]
    rw [h4 (C.add e3 c12) (C.comp c23 c12) (C.add c23 (C.comp c12 c23)) (C.comp c12 (C.comp c23 c12))]
  · -- (e3 + c12) ∘ (e3 + c23 + c23 c12)
    rw [hs3, C.add_comp, C.id_comp, C.comp_add, C.comp_add, C.comp_id]
    rw [h4 (C.add e3 c23) (C.comp c23 c12) (C.add c12 (C.comp c12 c23)) (C.comp c12 (C.comp c23 c12))]
    rw [h4 e3 c23 c12 (C.comp c12 c23)]
  · -- (e3 + c23) ∘ (e3 + c12 + c12 c23)
    rw [hs3, C.add_comp, C.id_comp, C.comp_add, C.comp_add, C.comp_id, ← hybe]
    rw [h4 (C.add e3 c12) (C.comp c12 c23) (C.add c23 (C.comp c23 c12)) (C.comp c12 (C.comp c23 c12))]
    rw [C.add_assoc (C.add e3 c12), C.add_assoc (C.add e3 c12)]
    congr 1
    rw [h4 c23 (C.comp c12 c23) (C.comp c23 c12) (C.comp c12 (C.comp c23 c12))]

end Part4

-- ============================================================================
-- Section 3: Part 1 — Involutive Braided Monoids (Braided Lie Structure)
-- ============================================================================

section Part1

variable {C : AddBraidedCat.{u}} (M : BraidedMonoid C)

private def mul3 : C.Hom (C.tensorObj (C.tensorObj M.A M.A) M.A) M.A :=
  C.comp M.mul (C.tensorHom M.mul (C.id M.A))

private theorem mul3_eq_right :
    mul3 M = C.comp M.mul
      (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.tensorHom (C.id M.A) M.mul)) := by
  unfold mul3
  rw [M.mul_assoc, castHom_id_comp]

private theorem bracketRight_expand :
    let e3 := C.id (C.tensorObj (C.tensorObj M.A M.A) M.A)
    let c12 := braid12 C M.A
    let c23 := braid23 C M.A
    bracketRight M =
      C.comp (mul3 M) (C.comp (C.add e3 (C.neg (C.comp c12 c23))) (C.add e3 (C.neg c12))) := by
  intro e3 c12 c23
  unfold bracketRight braidedBracket
  have hbt : C.tensorHom (C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A)) (C.neg (C.braid M.A M.A)))) (C.id M.A) =
      C.comp (C.tensorHom M.mul (C.id M.A)) (C.add e3 (C.neg c12)) := by
    have hid : C.id M.A = C.comp (C.id M.A) (C.id M.A) := (C.comp_id _).symm
    rw [hid, C.tensor_comp, C.tensor_add_left, C.tensor_id, cat_tensor_neg_left, ← hid]
    rfl
  rw [hbt, C.comp_add, C.comp_id, cat_comp_neg, C.add_comp, cat_neg_comp, ← C.comp_assoc, ← C.comp_assoc]
  have h1 : C.comp M.mul (C.tensorHom M.mul (C.id M.A)) = mul3 M := rfl
  have h2 : C.comp (C.comp M.mul (C.braid M.A M.A)) (C.tensorHom M.mul (C.id M.A)) =
      C.comp (mul3 M) (C.comp c12 c23) := by
    rw [C.comp_assoc, C.braid_nat M.mul (C.id M.A), ← C.comp_assoc]
    have hhex := C.hexagon_left M.A M.A M.A
    rw [← castHom_rfl_eq_cast C (C.tensor_assoc M.A M.A M.A),
        ← castHom_eq_cast C (C.tensor_assoc M.A M.A M.A).symm (C.tensor_assoc M.A M.A M.A).symm] at hhex
    rw [hhex, ← C.comp_assoc, C.comp_assoc M.mul]
    have hmul : C.comp M.mul (C.comp (C.tensorHom (C.id M.A) M.mul)
        (castHom C rfl (C.tensor_assoc M.A M.A M.A) (C.tensorHom (C.braid M.A M.A) (C.id M.A)))) =
        C.comp (mul3 M) c12 := by
      rw [mul3_eq_right M, C.comp_assoc]
      congr 1
      have h := castHom_comp C rfl (C.tensor_assoc M.A M.A M.A) rfl
        (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.tensorHom (C.id M.A) M.mul))
        (C.tensorHom (C.braid M.A M.A) (C.id M.A))
      rw [castHom_trans] at h
      exact h
    rw [hmul, C.comp_assoc]
    rfl
  rw [h1, h2, C.comp_assoc (mul3 M) (C.comp c12 c23), ← cat_comp_neg, ← C.comp_add, C.add_comp, cat_neg_comp, C.id_comp]

private theorem bracketLeft_expand :
    let e3 := C.id (C.tensorObj (C.tensorObj M.A M.A) M.A)
    let c12 := braid12 C M.A
    let c23 := braid23 C M.A
    bracketLeft M =
      C.comp (mul3 M) (C.comp (C.add e3 (C.neg (C.comp c23 c12))) (C.add e3 (C.neg c23))) := by
  intro e3 c12 c23
  unfold bracketLeft braidedBracket
  have hbt : castHom C (C.tensor_assoc M.A M.A M.A).symm rfl
      (C.tensorHom (C.id M.A) (C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A)) (C.neg (C.braid M.A M.A))))) =
      C.comp (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.tensorHom (C.id M.A) M.mul))
        (C.add e3 (C.neg c23)) := by
    have h1 : C.tensorHom (C.id M.A) (C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A)) (C.neg (C.braid M.A M.A)))) =
        C.comp (C.tensorHom (C.id M.A) M.mul)
          (C.add (C.id (C.tensorObj M.A (C.tensorObj M.A M.A))) (C.neg (C.tensorHom (C.id M.A) (C.braid M.A M.A)))) := by
      have hid : C.id M.A = C.comp (C.id M.A) (C.id M.A) := (C.comp_id _).symm
      rw [hid, C.tensor_comp, C.tensor_add_right, C.tensor_id, cat_tensor_neg_right, ← hid]
    rw [h1, ← castHom_comp C (C.tensor_assoc M.A M.A M.A).symm (C.tensor_assoc M.A M.A M.A).symm rfl,
        castHom_add, castHom_neg]
    congr 1
    have hid : castHom C (C.tensor_assoc M.A M.A M.A).symm (C.tensor_assoc M.A M.A M.A).symm
        (C.id (C.tensorObj M.A (C.tensorObj M.A M.A))) = e3 := by
      have hgen : ∀ {X Y : C.Obj} (h : X = Y), castHom C h h (C.id X) = C.id Y := by
        intro X Y h; cases h; rfl
      exact hgen (C.tensor_assoc M.A M.A M.A).symm
    rw [hid]
    rfl
  rw [hbt, C.comp_add, C.comp_id, cat_comp_neg, C.add_comp, cat_neg_comp, ← C.comp_assoc, ← C.comp_assoc]
  have h1 : C.comp M.mul (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.tensorHom (C.id M.A) M.mul)) =
      mul3 M := (mul3_eq_right M).symm
  have h2 : C.comp (C.comp M.mul (C.braid M.A M.A))
      (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.tensorHom (C.id M.A) M.mul)) =
      C.comp (mul3 M) (C.comp c23 c12) := by
    rw [C.comp_assoc]
    have hnat : C.comp (C.braid M.A M.A)
        (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.tensorHom (C.id M.A) M.mul)) =
        C.comp (C.tensorHom M.mul (C.id M.A))
          (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.braid M.A (C.tensorObj M.A M.A))) := by
      have hn := C.braid_nat (C.id M.A) M.mul
      have hcast := castHom_comp C (C.tensor_assoc M.A M.A M.A).symm rfl rfl
        (C.braid M.A M.A) (C.tensorHom (C.id M.A) M.mul)
      have hcast2 := castHom_comp C (C.tensor_assoc M.A M.A M.A).symm rfl rfl
        (C.tensorHom M.mul (C.id M.A)) (C.braid M.A (C.tensorObj M.A M.A))
      rw [show C.braid M.A M.A = castHom C rfl rfl (C.braid M.A M.A) from rfl, hcast, hn, ← hcast2]
      rfl
    rw [hnat, ← C.comp_assoc]
    change C.comp (mul3 M)
        (castHom C (C.tensor_assoc M.A M.A M.A).symm rfl (C.braid M.A (C.tensorObj M.A M.A))) = _
    congr 1
    have hhex := C.hexagon_right M.A M.A M.A
    rw [← castHom_rfl_eq_cast, ← castHom_eq_cast] at hhex
    rw [hhex]
    have hgen : ∀ {X Y : C.Obj} (h : X = Y) (g : C.Hom Y Y) (f : C.Hom X X),
        castHom C h.symm rfl (C.comp (castHom C rfl h.symm g) (castHom C h h f)) =
        C.comp (castHom C h.symm h.symm g) f := by
      intro X Y h g f; cases h; rfl
    exact hgen (C.tensor_assoc M.A M.A M.A)
      (C.tensorHom (C.id M.A) (C.braid M.A M.A)) (C.tensorHom (C.braid M.A M.A) (C.id M.A))
  rw [h1, h2, C.comp_assoc (mul3 M) (C.comp c23 c12), ← cat_comp_neg, ← C.comp_add, C.add_comp, cat_neg_comp, C.id_comp]

private theorem involutive_braided_lie
    (hinv : C.comp (C.braid M.A M.A) (C.braid M.A M.A) = C.id (C.tensorObj M.A M.A)) :
    let b := braidedBracket M
    let c := C.braid M.A M.A
    let c12 := braid12 C M.A
    let c23 := braid23 C M.A
    let e3 := C.id (C.tensorObj (C.tensorObj M.A M.A) M.A)
    C.comp b c = C.neg b ∧
    C.comp (bracketRight M) (C.add (C.add e3 (C.comp c12 c23)) (C.comp c23 c12)) =
      C.zero (C.tensorObj (C.tensorObj M.A M.A) M.A) M.A ∧
    bracketLeft M = C.add (bracketRight M) (C.comp (bracketLeft M) c12) ∧
    C.comp b (C.add (C.id (C.tensorObj M.A M.A)) c) =
      C.zero (C.tensorObj M.A M.A) M.A := by
  intro b c c12 c23 e3
  have h12_sq : C.comp c12 c12 = e3 := by
    unfold c12 braid12
    rw [← C.tensor_comp, hinv, C.id_comp, C.tensor_id]
  have h23_sq : C.comp c23 c23 = e3 := by
    unfold c23 braid23
    rw [castHom_comp, ← C.tensor_comp, C.id_comp, hinv, C.tensor_id]
    have hgen : ∀ {X Y : C.Obj} (h : X = Y), castHom C h h (C.id X) = C.id Y := by
      intro X Y h; cases h; rfl
    exact hgen (C.tensor_assoc M.A M.A M.A).symm
  have hybe : C.comp c12 (C.comp c23 c12) = C.comp c23 (C.comp c12 c23) := braid_ybe C M.A
  have hskew : C.comp b c = C.neg b := by
    unfold b braidedBracket
    rw [C.comp_assoc, C.add_comp, C.id_comp, cat_neg_comp, hinv,
        ← cat_neg_neg C c, ← cat_neg_add, C.add_comm (C.neg c), cat_comp_neg]
  have horth : C.comp b (C.add (C.id (C.tensorObj M.A M.A)) c) =
      C.zero (C.tensorObj M.A M.A) M.A := by
    rw [C.comp_add, C.comp_id, hskew, cat_add_right_neg]
  -- Useful 3-braid products under c12² = c23² = e3 and YBE:
  have h_12_23_12_23 : C.comp (C.comp c12 c23) (C.comp c12 c23) = C.comp c23 c12 := by
    rw [C.comp_assoc, ← hybe, ← C.comp_assoc, h12_sq, C.id_comp]
  have h_23_12_23_12 : C.comp (C.comp c23 c12) (C.comp c23 c12) = C.comp c12 c23 := by
    rw [C.comp_assoc, hybe, ← C.comp_assoc, h23_sq, C.id_comp]
  have h_12_23_23_12 : C.comp (C.comp c12 c23) (C.comp c23 c12) = e3 := by
    rw [C.comp_assoc, ← C.comp_assoc c23 c23, h23_sq, C.id_comp, h12_sq]
  have h_23_12_12_23 : C.comp (C.comp c23 c12) (C.comp c12 c23) = e3 := by
    rw [C.comp_assoc, ← C.comp_assoc c12 c12, h12_sq, C.id_comp, h23_sq]
  have h_12_12_23 : C.comp c12 (C.comp c12 c23) = c23 := by
    rw [← C.comp_assoc, h12_sq, C.id_comp]
  have h_23_23_12 : C.comp c23 (C.comp c23 c12) = c12 := by
    rw [← C.comp_assoc, h23_sq, C.id_comp]
  have h_12_23_12 : C.comp (C.comp c12 c23) c12 = C.comp c12 (C.comp c23 c12) := C.comp_assoc _ _ _
  have h_23_12_23 : C.comp (C.comp c23 c12) c23 = C.comp c12 (C.comp c23 c12) := by
    rw [C.comp_assoc, ← hybe]
  have h_122312_12 : C.comp (C.comp c12 (C.comp c23 c12)) c12 = C.comp c12 c23 := by
    rw [C.comp_assoc, C.comp_assoc, h12_sq, C.comp_id]
  have h_122312_23 : C.comp (C.comp c12 (C.comp c23 c12)) c23 = C.comp c23 c12 := by
    rw [hybe, C.comp_assoc, C.comp_assoc, h23_sq, C.comp_id]
  -- Helper: (1 - c12 c23) ∘ (1 - c12) = (e3 - c12) + (-c12 c23 + c12 c23 c12)
  have hbR_poly : C.comp (C.add e3 (C.neg (C.comp c12 c23))) (C.add e3 (C.neg c12)) =
      C.add (C.add e3 (C.neg c12)) (C.add (C.neg (C.comp c12 c23)) (C.comp c12 (C.comp c23 c12))) := by
    rw [C.add_comp, C.id_comp, cat_neg_comp, C.comp_add, C.comp_id, cat_comp_neg,
        cat_neg_add, cat_neg_neg, C.comp_assoc]
  -- Helper: (1 - c23 c12) ∘ (1 - c23) = (e3 - c23) + (-c23 c12 + c12 c23 c12)
  have hbL_poly : C.comp (C.add e3 (C.neg (C.comp c23 c12))) (C.add e3 (C.neg c23)) =
      C.add (C.add e3 (C.neg c23)) (C.add (C.neg (C.comp c23 c12)) (C.comp c12 (C.comp c23 c12))) := by
    rw [C.add_comp, C.id_comp, cat_neg_comp, C.comp_add, C.comp_id, cat_comp_neg,
        cat_neg_add, cat_neg_neg, C.comp_assoc, ← hybe]
  -- Cyclic Jacobi
  have hjacobi : C.comp (bracketRight M) (C.add (C.add e3 (C.comp c12 c23)) (C.comp c23 c12)) =
      C.zero (C.tensorObj (C.tensorObj M.A M.A) M.A) M.A := by
    rw [bracketRight_expand M, C.comp_assoc, hbR_poly]
    have hzero : C.comp
        (C.add (C.add e3 (C.neg c12)) (C.add (C.neg (C.comp c12 c23)) (C.comp c12 (C.comp c23 c12))))
        (C.add (C.add e3 (C.comp c12 c23)) (C.comp c23 c12)) =
        C.zero (C.tensorObj (C.tensorObj M.A M.A) M.A) (C.tensorObj (C.tensorObj M.A M.A) M.A) := by
      -- Distribute into 3 columns: ⋅ e3, ⋅ (c12 c23), ⋅ (c23 c12)
      rw [C.comp_add, C.comp_add, C.comp_id]
      -- Simplify each of the 2 remaining columns
      have hcol2 : C.comp
          (C.add (C.add e3 (C.neg c12)) (C.add (C.neg (C.comp c12 c23)) (C.comp c12 (C.comp c23 c12))))
          (C.comp c12 c23) =
          C.add (C.add (C.comp c12 c23) (C.neg c23)) (C.add (C.neg (C.comp c23 c12)) c12) := by
        rw [C.add_comp, C.add_comp, C.add_comp, C.id_comp, cat_neg_comp, cat_neg_comp,
            h_12_12_23, h_12_23_12_23]
        congr 1; congr 1
        rw [C.comp_assoc, h_23_12_12_23, C.comp_id]
      have hcol3 : C.comp
          (C.add (C.add e3 (C.neg c12)) (C.add (C.neg (C.comp c12 c23)) (C.comp c12 (C.comp c23 c12))))
          (C.comp c23 c12) =
          C.add (C.add (C.comp c23 c12) (C.neg (C.comp c12 (C.comp c23 c12)))) (C.add (C.neg e3) c23) := by
        rw [C.add_comp, C.add_comp, C.add_comp, C.id_comp, cat_neg_comp, cat_neg_comp,
            h_12_23_23_12]
        congr 1; congr 1
        rw [C.comp_assoc, h_23_12_23_12, h_12_12_23]
      rw [hcol2, hcol3]
      -- Cancel all 6 pairs!
      let t1 := e3
      let t2 := c12
      let t3 := c23
      let t4 := C.comp c12 c23
      let t5 := C.comp c23 c12
      let t6 := C.comp c12 (C.comp c23 c12)
      -- Goal: ((t1 + -t2) + (-t4 + t6)) + ((t4 + -t3) + (-t5 + t2)) + ((t5 + -t6) + (-t1 + t3)) = 0
      change C.add (C.add (C.add (C.add t1 (C.neg t2)) (C.add (C.neg t4) t6))
                          (C.add (C.add t4 (C.neg t3)) (C.add (C.neg t5) t2)))
                   (C.add (C.add t5 (C.neg t6)) (C.add (C.neg t1) t3)) = _
      have hpair : ∀ (a b c d : C.Hom (C.tensorObj (C.tensorObj M.A M.A) M.A) (C.tensorObj (C.tensorObj M.A M.A) M.A)),
          C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
        intro a b c d
        rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]
      have hs1 : C.add (C.add (C.add t1 (C.neg t2)) (C.add (C.neg t4) t6))
                       (C.add (C.add t4 (C.neg t3)) (C.add (C.neg t5) t2)) =
          C.add (C.add t1 (C.neg t3)) (C.add t6 (C.neg t5)) := by
        rw [hpair (C.add t1 (C.neg t2)) (C.add (C.neg t4) t6) (C.add t4 (C.neg t3)) (C.add (C.neg t5) t2)]
        rw [hpair t1 (C.neg t2) t4 (C.neg t3), hpair (C.neg t4) t6 (C.neg t5) t2]
        rw [hpair (C.add t1 t4) (C.add (C.neg t2) (C.neg t3)) (C.add (C.neg t4) (C.neg t5)) (C.add t6 t2)]
        rw [← C.add_assoc (C.add t1 t4) (C.neg t4) (C.neg t5), C.add_assoc t1 t4 (C.neg t4),
            cat_add_right_neg, cat_add_zero]
        rw [C.add_comm t6 t2, hpair (C.neg t2) (C.neg t3) t2 t6,
            C.add_left_neg, C.zero_add]
        rw [hpair t1 (C.neg t5) (C.neg t3) t6, C.add_comm (C.neg t5) t6]
      rw [hs1]
      rw [hpair (C.add t1 (C.neg t3)) (C.add t6 (C.neg t5)) (C.add t5 (C.neg t6)) (C.add (C.neg t1) t3)]
      rw [hpair t1 (C.neg t3) t5 (C.neg t6), hpair t6 (C.neg t5) (C.neg t1) t3]
      rw [hpair (C.add t1 t5) (C.add (C.neg t3) (C.neg t6)) (C.add t6 (C.neg t1)) (C.add (C.neg t5) t3)]
      rw [C.add_comm t6 (C.neg t1), hpair t1 t5 (C.neg t1) t6, cat_add_right_neg, C.zero_add]
      rw [C.add_comm (C.neg t5) t3, hpair (C.neg t3) (C.neg t6) t3 (C.neg t5), C.add_left_neg, C.zero_add]
      rw [C.add_comm (C.neg t6) (C.neg t5), hpair t5 t6 (C.neg t5) (C.neg t6),
          cat_add_right_neg, cat_add_right_neg, C.zero_add]
    rw [hzero, cat_comp_zero]
  -- Braided Leibniz: bL = bR + bL ∘ c12
  have hleibniz : bracketLeft M = C.add (bracketRight M) (C.comp (bracketLeft M) c12) := by
    rw [bracketLeft_expand M, bracketRight_expand M, C.comp_assoc, ← C.comp_add, hbL_poly, hbR_poly]
    congr 1
    have hLc12 : C.comp
        (C.add (C.add e3 (C.neg c23)) (C.add (C.neg (C.comp c23 c12)) (C.comp c12 (C.comp c23 c12))))
        c12 =
        C.add (C.add c12 (C.neg (C.comp c23 c12))) (C.add (C.neg c23) (C.comp c12 c23)) := by
      rw [C.add_comp, C.add_comp, C.add_comp, C.id_comp, cat_neg_comp, cat_neg_comp,
          C.comp_assoc, h12_sq, C.comp_id, h_122312_12]
    rw [hLc12]
    let t1 := e3
    let t2 := c12
    let t3 := c23
    let t4 := C.comp c12 c23
    let t5 := C.comp c23 c12
    let t6 := C.comp c12 (C.comp c23 c12)
    change C.add (C.add t1 (C.neg t3)) (C.add (C.neg t5) t6) =
      C.add (C.add (C.add t1 (C.neg t2)) (C.add (C.neg t4) t6))
            (C.add (C.add t2 (C.neg t5)) (C.add (C.neg t3) t4))
    have hpair : ∀ (a b c d : C.Hom (C.tensorObj (C.tensorObj M.A M.A) M.A) (C.tensorObj (C.tensorObj M.A M.A) M.A)),
        C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
      intro a b c d
      rw [C.add_assoc, ← C.add_assoc b c d, C.add_comm b c, C.add_assoc c b d, ← C.add_assoc]
    symm
    rw [hpair (C.add t1 (C.neg t2)) (C.add (C.neg t4) t6) (C.add t2 (C.neg t5)) (C.add (C.neg t3) t4)]
    rw [← C.add_assoc (C.add t1 (C.neg t2)) t2 (C.neg t5), C.add_assoc t1 (C.neg t2) t2,
        C.add_left_neg, cat_add_zero]
    rw [C.add_comm (C.neg t3) t4, hpair (C.neg t4) t6 t4 (C.neg t3),
        C.add_left_neg, C.zero_add, C.add_comm t6 (C.neg t3)]
    rw [hpair t1 (C.neg t5) (C.neg t3) t6]
  exact ⟨hskew, hjacobi, hleibniz, horth⟩

end Part1

-- ============================================================================
-- Section 4: Part 2 — Non-Symmetric Obstruction & Concrete `ℤ[ω][x]/(x⁴)` Witness
-- ============================================================================

section Part2

private theorem non_symm_general (C : AddBraidedCat.{u}) (M : BraidedMonoid C) :
    (C.comp M.mul (C.braid M.A M.A) = M.mul →
      C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A))
        (C.neg (C.comp (C.braid M.A M.A) (C.braid M.A M.A)))) =
        C.zero (C.tensorObj M.A M.A) M.A) ∧
    C.add (C.comp (braidedBracket M) (C.braid M.A M.A)) (braidedBracket M) =
      C.comp M.mul (C.add (C.id (C.tensorObj M.A M.A))
        (C.neg (C.comp (C.braid M.A M.A) (C.braid M.A M.A)))) := by
  let c := C.braid M.A M.A
  let e2 := C.id (C.tensorObj M.A M.A)
  refine ⟨?_, ?_⟩
  · intro hcomm
    rw [C.comp_add, C.comp_id, cat_comp_neg, ← C.comp_assoc, hcomm, hcomm, cat_add_right_neg]
  · unfold braidedBracket
    rw [C.comp_assoc, ← C.comp_add, C.add_comp, C.id_comp, cat_neg_comp]
    rw [C.add_assoc c (C.neg (C.comp c c)) (C.add e2 (C.neg c)),
        C.add_comm (C.neg (C.comp c c)) (C.add e2 (C.neg c)),
        C.add_assoc e2 (C.neg c),
        ← C.add_assoc c e2, C.add_comm c e2, C.add_assoc e2 c,
        ← C.add_assoc c (C.neg c), cat_add_right_neg, C.zero_add]

-- Concrete non-symmetric witness: ℤ[ω][x]/(x⁴) with ω² + ω + 1 = 0

private abbrev ZOmega := Int × Int

private def zZero : ZOmega := (0, 0)
private def zOne : ZOmega := (1, 0)
private def zAdd (x y : ZOmega) : ZOmega := (x.1 + y.1, x.2 + y.2)
private def zNeg (x : ZOmega) : ZOmega := (-x.1, -x.2)
private def zMul (x y : ZOmega) : ZOmega :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

private def omegaPow (n : Nat) : ZOmega :=
  match n % 3 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (-1, -1)

private theorem zAdd_assoc (x y z : ZOmega) : zAdd (zAdd x y) z = zAdd x (zAdd y z) := by
  apply Prod.ext <;> simp [zAdd] <;> omega

private theorem zAdd_comm (x y : ZOmega) : zAdd x y = zAdd y x := by
  apply Prod.ext <;> simp [zAdd] <;> omega

private theorem zZero_add (x : ZOmega) : zAdd zZero x = x := by
  apply Prod.ext <;> simp [zAdd, zZero]

private theorem zAdd_zero (x : ZOmega) : zAdd x zZero = x := by
  apply Prod.ext <;> simp [zAdd, zZero]

private theorem zAdd_left_neg (x : ZOmega) : zAdd (zNeg x) x = zZero := by
  apply Prod.ext <;> simp [zAdd, zNeg, zZero] <;> omega

private theorem zMul_assoc (x y z : ZOmega) : zMul (zMul x y) z = zMul x (zMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> simp only [zMul]
  · have h1 : (a * c - b * d) * e - (a * d + b * c - b * d) * f =
        a * (c * e - d * f) - b * (c * f + d * e - d * f) := by
      simp [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      omega
    exact h1
  · have h2 : (a * c - b * d) * f + (a * d + b * c - b * d) * e - (a * d + b * c - b * d) * f =
        a * (c * f + d * e - d * f) + b * (c * e - d * f) - b * (c * f + d * e - d * f) := by
      simp [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
      omega
    exact h2

private theorem zMul_comm (x y : ZOmega) : zMul x y = zMul y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext <;> simp only [zMul]
  · rw [Int.mul_comm a c, Int.mul_comm b d]
  · rw [Int.mul_comm a d, Int.mul_comm b c, Int.mul_comm b d, Int.add_comm (d * a) (c * b)]

private theorem zOne_mul (x : ZOmega) : zMul zOne x = x := by
  rcases x with ⟨a, b⟩; apply Prod.ext <;> simp [zMul, zOne]

private theorem zMul_one (x : ZOmega) : zMul x zOne = x := by
  rw [zMul_comm, zOne_mul]

private theorem zMul_zero (x : ZOmega) : zMul x zZero = zZero := by
  rcases x with ⟨a, b⟩; apply Prod.ext <;> simp [zMul, zZero]

private theorem zZero_mul (x : ZOmega) : zMul zZero x = zZero := by
  rw [zMul_comm, zMul_zero]

private theorem zLeft_distrib (x y z : ZOmega) :
    zMul x (zAdd y z) = zAdd (zMul x y) (zMul x z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> simp only [zMul, zAdd]
  · simp [Int.mul_add]; omega
  · simp [Int.mul_add]; omega

private theorem zRight_distrib (x y z : ZOmega) :
    zMul (zAdd x y) z = zAdd (zMul x z) (zMul y z) := by
  rw [zMul_comm, zLeft_distrib, zMul_comm z x, zMul_comm z y]

private theorem omegaPow_add (m n : Nat) :
    omegaPow (m + n) = zMul (omegaPow m) (omegaPow n) := by
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;>
  · have hmn : (m + n) % 3 = (m % 3 + n % 3) % 3 := by omega
    simp [omegaPow, hmn, hm, hn, zMul]

private theorem omegaPow_congr {m n : Nat} (h : m % 3 = n % 3) : omegaPow m = omegaPow n := by
  unfold omegaPow; rw [h]

-- Tuple operations on `Fin m → Fin 4` (purely constructive, snoc-based, Bool equality!)

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ a : Fin 4, P a := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private def initTuple {m : Nat} (v : Fin (m + 1) → Fin 4) : Fin m → Fin 4 :=
  fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private def lastTuple {m : Nat} (v : Fin (m + 1) → Fin 4) : Fin 4 :=
  v ⟨m, Nat.lt_succ_self m⟩

private def snocTuple {m : Nat} (v : Fin m → Fin 4) (a : Fin 4) : Fin (m + 1) → Fin 4 :=
  fun i => if h : i.val < m then v ⟨i.val, h⟩ else a

private theorem initTuple_snoc {m : Nat} (v : Fin m → Fin 4) (a : Fin 4) :
    initTuple (snocTuple v a) = v := by
  funext i; simp [initTuple, snocTuple, i.isLt]

private theorem lastTuple_snoc {m : Nat} (v : Fin m → Fin 4) (a : Fin 4) :
    lastTuple (snocTuple v a) = a := by
  simp [lastTuple, snocTuple]

private theorem snoc_init_last {m : Nat} (v : Fin (m + 1) → Fin 4) :
    snocTuple (initTuple v) (lastTuple v) = v := by
  funext i
  unfold snocTuple initTuple lastTuple
  by_cases h : i.val < m
  · simp [h]
  · simp only [dif_neg h]
    congr 1; apply Fin.ext; simp; omega

private def tupleSum : ∀ {m : Nat}, (Fin m → Fin 4) → Nat
  | 0, _ => 0
  | _ + 1, v => tupleSum (initTuple v) + (lastTuple v).val

private def finSum4 (f : Fin 4 → ZOmega) : ZOmega :=
  zAdd (zAdd (f 0) (f 1)) (zAdd (f 2) (f 3))

private def sumTuple : ∀ (m : Nat), ((Fin m → Fin 4) → ZOmega) → ZOmega
  | 0, f => f Fin.elim0
  | m + 1, f => finSum4 (fun a => sumTuple m (fun v => f (snocTuple v a)))

private def eqTuple : ∀ (m : Nat), (Fin m → Fin 4) → (Fin m → Fin 4) → Bool
  | 0, _, _ => true
  | m + 1, v, w => eqTuple m (initTuple v) (initTuple w) && (lastTuple v == lastTuple w)

private theorem eqTuple_iff : ∀ (m : Nat) (v w : Fin m → Fin 4),
    eqTuple m v w = true ↔ v = w
  | 0, v, w => ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, v, w => by
    unfold eqTuple
    rw [Bool.and_eq_true, eqTuple_iff m, beq_iff_eq]
    constructor
    · intro ⟨hi, hl⟩
      rw [← snoc_init_last v, ← snoc_init_last w, hi, hl]
    · intro h; subst h; exact ⟨rfl, rfl⟩

private theorem eqTuple_self (m : Nat) (v : Fin m → Fin 4) : eqTuple m v v = true :=
  (eqTuple_iff m v v).2 rfl

private theorem eqTuple_symm (m : Nat) (v w : Fin m → Fin 4) : eqTuple m v w = eqTuple m w v := by
  cases h1 : eqTuple m v w <;> cases h2 : eqTuple m w v
  · rfl
  · exfalso; have := (eqTuple_iff m w v).1 h2; rw [this, eqTuple_self] at h1; cases h1
  · exfalso; have := (eqTuple_iff m v w).1 h1; rw [this, eqTuple_self] at h2; cases h2
  · rfl

private def splitLeft {m n : Nat} (u : Fin (m + n) → Fin 4) : Fin m → Fin 4 :=
  fun i => u ⟨i.val, by omega⟩

private def splitRight {m n : Nat} (u : Fin (m + n) → Fin 4) : Fin n → Fin 4 :=
  fun j => u ⟨m + j.val, by omega⟩

private def appendTuple {m n : Nat} (v : Fin m → Fin 4) (w : Fin n → Fin 4) :
    Fin (m + n) → Fin 4 :=
  fun k => if h : k.val < m then v ⟨k.val, h⟩ else w ⟨k.val - m, by omega⟩

private theorem splitLeft_append {m n : Nat} (v : Fin m → Fin 4) (w : Fin n → Fin 4) :
    splitLeft (appendTuple v w) = v := by
  funext i; simp [splitLeft, appendTuple, i.isLt]

private theorem splitRight_append {m n : Nat} (v : Fin m → Fin 4) (w : Fin n → Fin 4) :
    splitRight (appendTuple v w) = w := by
  funext j
  have h : ¬ (m + j.val < m) := by omega
  simp only [splitRight, appendTuple, dif_neg h]
  congr 1; apply Fin.ext; simp

private theorem append_split {m n : Nat} (u : Fin (m + n) → Fin 4) :
    appendTuple (splitLeft u) (splitRight u) = u := by
  funext k
  unfold appendTuple splitLeft splitRight
  by_cases h : k.val < m
  · simp [h]
  · simp only [dif_neg h]
    congr 1; apply Fin.ext; simp; omega

private theorem tupleSum_append {m n : Nat} (v : Fin m → Fin 4) (w : Fin n → Fin 4) :
    tupleSum (appendTuple v w) = tupleSum v + tupleSum w := by
  induction n with
  | zero =>
    have heq : appendTuple v w = v := by funext i; simp [appendTuple]
    rw [heq]; rfl
  | succ n ih =>
    have hinit : initTuple (appendTuple (m := m) (n := n + 1) v w) = appendTuple v (initTuple w) := by
      funext i; unfold initTuple appendTuple
      by_cases h : i.val < m <;> simp [h]
    have hlast : lastTuple (appendTuple (m := m) (n := n + 1) v w) = lastTuple w := by
      unfold lastTuple appendTuple; dsimp only
      have h : ¬ (m + n < m) := by omega
      change (if h : m + n < m then v ⟨m + n, h⟩ else w ⟨m + n - m, by omega⟩) = _
      rw [dif_neg h]; apply congrArg w; apply Fin.ext; simp
    change tupleSum (initTuple (appendTuple (m := m) (n := n + 1) v w)) +
        (lastTuple (appendTuple (m := m) (n := n + 1) v w)).val =
      tupleSum v + (tupleSum (initTuple w) + (lastTuple w).val)
    rw [hinit, hlast, ih (initTuple w), Nat.add_assoc]

private theorem sumTuple_congr {m : Nat} {f g : (Fin m → Fin 4) → ZOmega}
    (h : ∀ v, f v = g v) : sumTuple m f = sumTuple m g := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    unfold sumTuple finSum4; dsimp only
    have hs : ∀ a : Fin 4, sumTuple m (fun v => f (snocTuple v a)) =
        sumTuple m (fun v => g (snocTuple v a)) := fun a => ih (fun v => h (snocTuple v a))
    rw [hs 0, hs 1, hs 2, hs 3]

private theorem sumTuple_zero {m : Nat} {f : (Fin m → Fin 4) → ZOmega}
    (h : ∀ v, f v = zZero) : sumTuple m f = zZero := by
  induction m with
  | zero => exact h Fin.elim0
  | succ m ih =>
    unfold sumTuple finSum4; dsimp only
    have hs : ∀ a : Fin 4, sumTuple m (fun v => f (snocTuple v a)) = zZero :=
      fun a => ih (fun v => h (snocTuple v a))
    rw [hs 0, hs 1, hs 2, hs 3, zZero_add, zZero_add]

private theorem sumTuple_add {m : Nat} (f g : (Fin m → Fin 4) → ZOmega) :
    sumTuple m (fun v => zAdd (f v) (g v)) = zAdd (sumTuple m f) (sumTuple m g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumTuple finSum4; dsimp only
    have h0 := ih (fun v => f (snocTuple v 0)) (fun v => g (snocTuple v 0))
    have h1 := ih (fun v => f (snocTuple v 1)) (fun v => g (snocTuple v 1))
    have h2 := ih (fun v => f (snocTuple v 2)) (fun v => g (snocTuple v 2))
    have h3 := ih (fun v => f (snocTuple v 3)) (fun v => g (snocTuple v 3))
    rw [h0, h1, h2, h3]
    have h4 : ∀ a b c d : ZOmega, zAdd (zAdd a b) (zAdd c d) = zAdd (zAdd a c) (zAdd b d) := by
      intro a b c d
      rw [zAdd_assoc, ← zAdd_assoc b c d, zAdd_comm b c, zAdd_assoc c b d, ← zAdd_assoc]
    rw [h4 (sumTuple m fun v => f (snocTuple v 0)) (sumTuple m fun v => g (snocTuple v 0)),
        h4 (sumTuple m fun v => f (snocTuple v 2)) (sumTuple m fun v => g (snocTuple v 2)),
        h4 (zAdd (sumTuple m fun v => f (snocTuple v 0)) (sumTuple m fun v => f (snocTuple v 1)))]

private theorem sumTuple_mul_left {m : Nat} (c : ZOmega) (f : (Fin m → Fin 4) → ZOmega) :
    zMul c (sumTuple m f) = sumTuple m (fun v => zMul c (f v)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumTuple finSum4; dsimp only
    rw [zLeft_distrib, zLeft_distrib, zLeft_distrib, ih, ih, ih, ih]

private theorem sumTuple_mul_right {m : Nat} (f : (Fin m → Fin 4) → ZOmega) (c : ZOmega) :
    zMul (sumTuple m f) c = sumTuple m (fun v => zMul (f v) c) := by
  rw [zMul_comm, sumTuple_mul_left]
  apply sumTuple_congr; intro v; exact zMul_comm c (f v)

private theorem sumTuple_comm {m n : Nat} (f : (Fin m → Fin 4) → (Fin n → Fin 4) → ZOmega) :
    sumTuple m (fun v => sumTuple n (fun w => f v w)) =
    sumTuple n (fun w => sumTuple m (fun v => f v w)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change zAdd (zAdd (sumTuple m (fun v => sumTuple n (fun w => f (snocTuple v 0) w)))
                      (sumTuple m (fun v => sumTuple n (fun w => f (snocTuple v 1) w))))
                (zAdd (sumTuple m (fun v => sumTuple n (fun w => f (snocTuple v 2) w)))
                      (sumTuple m (fun v => sumTuple n (fun w => f (snocTuple v 3) w)))) = _
    have h0 := ih (fun v w => f (snocTuple v 0) w)
    have h1 := ih (fun v w => f (snocTuple v 1) w)
    have h2 := ih (fun v w => f (snocTuple v 2) w)
    have h3 := ih (fun v w => f (snocTuple v 3) w)
    rw [h0, h1, h2, h3, ← sumTuple_add, ← sumTuple_add, ← sumTuple_add]; rfl

private theorem sumTuple_delta {m : Nat} (u : Fin m → Fin 4) (f : (Fin m → Fin 4) → ZOmega) :
    sumTuple m (fun v => if eqTuple m v u then f v else zZero) = f u := by
  induction m with
  | zero =>
    simp only [sumTuple, eqTuple, ite_true]
    have hu : Fin.elim0 = u := funext fun i => Fin.elim0 i
    rw [hu]
  | succ m ih =>
    unfold sumTuple finSum4; dsimp only
    have hterm : ∀ a : Fin 4,
        sumTuple m (fun v => if eqTuple (m + 1) (snocTuple v a) u then f (snocTuple v a) else zZero) =
        if a == lastTuple u then f u else zZero := by
      intro a
      cases ha : (a == lastTuple u)
      · rw [if_neg (by simp)]
        apply sumTuple_zero; intro v
        unfold eqTuple
        rw [lastTuple_snoc, ha, Bool.and_false]; rfl
      · rw [if_pos rfl]
        have heqa : a = lastTuple u := beq_iff_eq.1 ha
        have hc : sumTuple m (fun v => if eqTuple (m + 1) (snocTuple v a) u then f (snocTuple v a) else zZero) =
            sumTuple m (fun v => if eqTuple m v (initTuple u) then f (snocTuple v a) else zZero) := by
          apply sumTuple_congr; intro v
          change (if eqTuple m (initTuple (snocTuple v a)) (initTuple u) &&
                     (lastTuple (snocTuple v a) == lastTuple u) then f (snocTuple v a) else zZero) = _
          rw [initTuple_snoc, lastTuple_snoc, ha, Bool.and_true]
        rw [hc, ih (initTuple u) (fun v => f (snocTuple v a)), heqa, snoc_init_last]
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
    generalize lastTuple u = x
    refine fin4_cases (P := fun x =>
      zAdd (zAdd (if (0 == x) = true then f u else zZero) (if (1 == x) = true then f u else zZero))
           (zAdd (if (2 == x) = true then f u else zZero) (if (3 == x) = true then f u else zZero)) = f u)
      ?_ ?_ ?_ ?_ x <;> simp [zAdd_zero, zZero_add]

private theorem sumTuple_split {m n : Nat} (f : (Fin (m + n) → Fin 4) → ZOmega) :
    sumTuple (m + n) f = sumTuple m (fun v => sumTuple n (fun w => f (appendTuple v w))) := by
  induction n with
  | zero =>
    apply sumTuple_congr; intro v
    congr 1; funext i; simp [appendTuple]
  | succ n ih =>
    change zAdd (zAdd (sumTuple (m + n) (fun v => f (snocTuple v 0)))
                      (sumTuple (m + n) (fun v => f (snocTuple v 1))))
                (zAdd (sumTuple (m + n) (fun v => f (snocTuple v 2)))
                      (sumTuple (m + n) (fun v => f (snocTuple v 3)))) = _
    have hs : ∀ a : Fin 4,
        sumTuple (m + n) (fun v => f (snocTuple v a)) =
        sumTuple m (fun v => sumTuple n (fun w => f (appendTuple v (snocTuple w a)))) := by
      intro a
      rw [ih (fun v => f (snocTuple v a))]
      apply sumTuple_congr; intro v
      apply sumTuple_congr; intro w
      congr 1; funext i
      unfold snocTuple appendTuple
      by_cases h1 : i.val < m + n
      · by_cases h2 : i.val < m
        · simp [h1, h2]
        · have h3 : i.val - m < n := by omega
          simp [h1, h2, h3]
      · have h2 : ¬ (i.val < m) := by omega
        have h3 : ¬ (i.val - m < n) := by omega
        simp [h1, h2, h3]
    rw [hs 0, hs 1, hs 2, hs 3, ← sumTuple_add, ← sumTuple_add, ← sumTuple_add]; rfl

-- Build the concrete `AddBraidedCat.{u}` of ℤ/3ℤ-graded morphisms on `A^⊗m`

private structure OmegaHom (m n : Nat) where
  mat : (Fin m → Fin 4) → (Fin n → Fin 4) → ZOmega
  deg_pres : ∀ v w, tupleSum v % 3 ≠ tupleSum w % 3 → mat v w = zZero

private theorem OmegaHom.ext {m n : Nat} {f g : OmegaHom m n}
    (h : ∀ v w, f.mat v w = g.mat v w) : f = g := by
  cases f; cases g; congr; funext v w; exact h v w

private def omegaId (m : Nat) : OmegaHom m m where
  mat v w := if eqTuple m v w then zOne else zZero
  deg_pres v w h := by
    cases heq : eqTuple m v w
    · rfl
    · exfalso; rw [(eqTuple_iff m v w).1 heq] at h; exact h rfl

private def omegaComp {l m n : Nat} (g : OmegaHom m n) (f : OmegaHom l m) : OmegaHom l n where
  mat v z := sumTuple m (fun y => zMul (f.mat v y) (g.mat y z))
  deg_pres v z h := by
    apply sumTuple_zero; intro y
    by_cases hy : tupleSum v % 3 = tupleSum y % 3
    · have hyz : tupleSum y % 3 ≠ tupleSum z % 3 := by omega
      rw [g.deg_pres y z hyz, zMul_zero]
    · rw [f.deg_pres v y hy, zZero_mul]

private def omegaZero (m n : Nat) : OmegaHom m n where
  mat _ _ := zZero
  deg_pres _ _ _ := rfl

private def omegaAdd {m n : Nat} (f g : OmegaHom m n) : OmegaHom m n where
  mat v w := zAdd (f.mat v w) (g.mat v w)
  deg_pres v w h := by rw [f.deg_pres v w h, g.deg_pres v w h, zZero_add]

private def omegaNeg {m n : Nat} (f : OmegaHom m n) : OmegaHom m n where
  mat v w := zNeg (f.mat v w)
  deg_pres v w h := by rw [f.deg_pres v w h]; rfl

private def omegaTensor {m₁ n₁ m₂ n₂ : Nat}
    (f : OmegaHom m₁ n₁) (g : OmegaHom m₂ n₂) : OmegaHom (m₁ + m₂) (n₁ + n₂) where
  mat u u' := zMul (f.mat (splitLeft u) (splitLeft u')) (g.mat (splitRight u) (splitRight u'))
  deg_pres u u' h := by
    have h1 : tupleSum u = tupleSum (splitLeft u) + tupleSum (splitRight u) := by
      rw [← tupleSum_append, append_split]
    have h2 : tupleSum u' = tupleSum (splitLeft u') + tupleSum (splitRight u') := by
      rw [← tupleSum_append, append_split]
    by_cases hf : tupleSum (splitLeft u) % 3 = tupleSum (splitLeft u') % 3
    · have hg : tupleSum (splitRight u) % 3 ≠ tupleSum (splitRight u') % 3 := by omega
      rw [g.deg_pres _ _ hg, zMul_zero]
    · rw [f.deg_pres _ _ hf, zZero_mul]

private def omegaBraid (m n : Nat) : OmegaHom (m + n) (n + m) where
  mat u u' :=
    if eqTuple n (splitRight u) (splitLeft u') && eqTuple m (splitLeft u) (splitRight u') then
      omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u))
    else zZero
  deg_pres u u' h := by
    cases h1 : eqTuple n (splitRight u) (splitLeft u') <;>
    cases h2 : eqTuple m (splitLeft u) (splitRight u')
    · rfl
    · rfl
    · rfl
    · exfalso
      have hr := (eqTuple_iff n _ _).1 h1
      have hl := (eqTuple_iff m _ _).1 h2
      have hu : tupleSum u = tupleSum (splitLeft u) + tupleSum (splitRight u) := by
        rw [← tupleSum_append, append_split]
      have hu' : tupleSum u' = tupleSum (splitLeft u') + tupleSum (splitRight u') := by
        rw [← tupleSum_append, append_split]
      rw [← hr, ← hl] at hu'
      omega

private def omegaBraidInv (m n : Nat) : OmegaHom (n + m) (m + n) where
  mat u u' :=
    if eqTuple m (splitRight u) (splitLeft u') && eqTuple n (splitLeft u) (splitRight u') then
      omegaPow (2 * (tupleSum (splitLeft u') * tupleSum (splitRight u')))
    else zZero
  deg_pres u u' h := by
    cases h1 : eqTuple m (splitRight u) (splitLeft u') <;>
    cases h2 : eqTuple n (splitLeft u) (splitRight u')
    · rfl
    · rfl
    · rfl
    · exfalso
      have hr := (eqTuple_iff m _ _).1 h1
      have hl := (eqTuple_iff n _ _).1 h2
      have hu : tupleSum u = tupleSum (splitLeft u) + tupleSum (splitRight u) := by
        rw [← tupleSum_append, append_split]
      have hu' : tupleSum u' = tupleSum (splitLeft u') + tupleSum (splitRight u') := by
        rw [← tupleSum_append, append_split]
      rw [hr, hl] at hu
      omega

private theorem omegaComp_id_left {m n : Nat} (f : OmegaHom m n) :
    omegaComp (omegaId n) f = f := by
  apply OmegaHom.ext; intro v w
  unfold omegaComp omegaId; dsimp only
  have h : sumTuple n (fun y => zMul (f.mat v y) (if eqTuple n y w then zOne else zZero)) =
      sumTuple n (fun y => if eqTuple n y w then f.mat v y else zZero) := by
    apply sumTuple_congr; intro y
    cases eqTuple n y w
    · exact zMul_zero _
    · exact zMul_one _
  rw [h, sumTuple_delta]

private theorem omegaComp_id_right {m n : Nat} (f : OmegaHom m n) :
    omegaComp f (omegaId m) = f := by
  apply OmegaHom.ext; intro v w
  unfold omegaComp omegaId; dsimp only
  have h : sumTuple m (fun y => zMul (if eqTuple m v y then zOne else zZero) (f.mat y w)) =
      sumTuple m (fun y => if eqTuple m y v then f.mat y w else zZero) := by
    apply sumTuple_congr; intro y
    rw [eqTuple_symm m v y]
    cases eqTuple m y v
    · exact zZero_mul _
    · exact zOne_mul _
  rw [h, sumTuple_delta]

private theorem omegaComp_assoc {k l m n : Nat}
    (h : OmegaHom m n) (g : OmegaHom l m) (f : OmegaHom k l) :
    omegaComp (omegaComp h g) f = omegaComp h (omegaComp g f) := by
  apply OmegaHom.ext; intro v w
  unfold omegaComp; dsimp only
  have h1 : sumTuple l (fun x => zMul (f.mat v x) (sumTuple m (fun y => zMul (g.mat x y) (h.mat y w)))) =
      sumTuple l (fun x => sumTuple m (fun y => zMul (f.mat v x) (zMul (g.mat x y) (h.mat y w)))) := by
    apply sumTuple_congr; intro x; exact sumTuple_mul_left _ _
  have h2 : sumTuple m (fun y => zMul (sumTuple l (fun x => zMul (f.mat v x) (g.mat x y))) (h.mat y w)) =
      sumTuple m (fun y => sumTuple l (fun x => zMul (zMul (f.mat v x) (g.mat x y)) (h.mat y w))) := by
    apply sumTuple_congr; intro y; exact sumTuple_mul_right _ _
  rw [h1, h2, sumTuple_comm]
  apply sumTuple_congr; intro y
  apply sumTuple_congr; intro x
  exact (zMul_assoc _ _ _).symm

private theorem omegaTensor_comp {l₁ m₁ n₁ l₂ m₂ n₂ : Nat}
    (g₁ : OmegaHom m₁ n₁) (f₁ : OmegaHom l₁ m₁) (g₂ : OmegaHom m₂ n₂) (f₂ : OmegaHom l₂ m₂) :
    omegaTensor (omegaComp g₁ f₁) (omegaComp g₂ f₂) =
      omegaComp (omegaTensor g₁ g₂) (omegaTensor f₁ f₂) := by
  apply OmegaHom.ext; intro u u'
  unfold omegaTensor omegaComp; dsimp only
  rw [sumTuple_split, sumTuple_mul_right]
  apply sumTuple_congr; intro v
  rw [sumTuple_mul_left]
  apply sumTuple_congr; intro w
  rw [splitLeft_append, splitRight_append, zMul_assoc,
      ← zMul_assoc (g₁.mat v (splitLeft u')),
      zMul_comm (g₁.mat v (splitLeft u')) (f₂.mat (splitRight u) w),
      zMul_assoc (f₂.mat (splitRight u) w), ← zMul_assoc]

private theorem omegaBraid_inv_left (m n : Nat) :
    omegaComp (omegaBraidInv m n) (omegaBraid m n) = omegaId (m + n) := by
  apply OmegaHom.ext; intro u u'
  unfold omegaComp omegaBraid omegaBraidInv omegaId; dsimp only
  rw [sumTuple_split]
  have h1 : sumTuple n (fun w => sumTuple m (fun v =>
      zMul (if eqTuple n (splitRight u) (splitLeft (appendTuple w v)) &&
               eqTuple m (splitLeft u) (splitRight (appendTuple w v))
            then omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u)) else zZero)
           (if eqTuple m (splitRight (appendTuple w v)) (splitLeft u') &&
               eqTuple n (splitLeft (appendTuple w v)) (splitRight u')
            then omegaPow (2 * (tupleSum (splitLeft u') * tupleSum (splitRight u'))) else zZero))) =
      sumTuple n (fun w => if eqTuple n w (splitRight u) then
        sumTuple m (fun v => if eqTuple m v (splitLeft u) then
          if eqTuple m v (splitLeft u') && eqTuple n w (splitRight u') then
            zMul (omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u)))
                 (omegaPow (2 * (tupleSum (splitLeft u') * tupleSum (splitRight u'))))
          else zZero else zZero) else zZero) := by
    apply sumTuple_congr; intro w
    cases hw : eqTuple n w (splitRight u)
    · apply sumTuple_zero; intro v
      rw [splitLeft_append, splitRight_append, eqTuple_symm n (splitRight u) w, hw,
          Bool.false_and]; exact zZero_mul _
    · apply sumTuple_congr; intro v
      rw [splitLeft_append, splitRight_append, eqTuple_symm n (splitRight u) w, hw,
          Bool.true_and, eqTuple_symm m (splitLeft u) v]
      cases eqTuple m v (splitLeft u)
      · exact zZero_mul _
      · cases eqTuple m v (splitLeft u') && eqTuple n w (splitRight u')
        · exact zMul_zero _
        · rfl
  rw [h1, sumTuple_delta, sumTuple_delta]
  cases hL : eqTuple m (splitLeft u) (splitLeft u') <;>
  cases hR : eqTuple n (splitRight u) (splitRight u') <;>
  cases hU : eqTuple (m + n) u u'
  · rfl
  · exfalso; rw [(eqTuple_iff _ _ _).1 hU, eqTuple_self] at hL; cases hL
  · rfl
  · exfalso; rw [(eqTuple_iff _ _ _).1 hU, eqTuple_self] at hL; cases hL
  · rfl
  · exfalso; rw [(eqTuple_iff _ _ _).1 hU, eqTuple_self] at hR; cases hR
  · exfalso
    have hl := (eqTuple_iff m _ _).1 hL
    have hr := (eqTuple_iff n _ _).1 hR
    have heq : u = u' := by rw [← append_split u, ← append_split u', hl, hr]
    rw [heq, eqTuple_self] at hU; cases hU
  · rw [if_pos rfl, ← omegaPow_add, (eqTuple_iff m _ _).1 hL, (eqTuple_iff n _ _).1 hR]
    have hmod : (tupleSum (splitLeft u') * tupleSum (splitRight u') +
        2 * (tupleSum (splitLeft u') * tupleSum (splitRight u'))) % 3 = 0 % 3 := by omega
    rw [omegaPow_congr hmod]; rfl

private theorem omegaBraid_inv_right (m n : Nat) :
    omegaComp (omegaBraid m n) (omegaBraidInv m n) = omegaId (n + m) := by
  apply OmegaHom.ext; intro u u'
  unfold omegaComp omegaBraid omegaBraidInv omegaId; dsimp only
  rw [sumTuple_split]
  have h1 : sumTuple m (fun v => sumTuple n (fun w =>
      zMul (if eqTuple m (splitRight u) (splitLeft (appendTuple v w)) &&
               eqTuple n (splitLeft u) (splitRight (appendTuple v w))
            then omegaPow (2 * (tupleSum (splitLeft (appendTuple v w)) * tupleSum (splitRight (appendTuple v w)))) else zZero)
           (if eqTuple n (splitRight (appendTuple v w)) (splitLeft u') &&
               eqTuple m (splitLeft (appendTuple v w)) (splitRight u')
            then omegaPow (tupleSum (splitLeft (appendTuple v w)) * tupleSum (splitRight (appendTuple v w))) else zZero))) =
      sumTuple m (fun v => if eqTuple m v (splitRight u) then
        sumTuple n (fun w => if eqTuple n w (splitLeft u) then
          if eqTuple n w (splitLeft u') && eqTuple m v (splitRight u') then
            zMul (omegaPow (2 * (tupleSum v * tupleSum w))) (omegaPow (tupleSum v * tupleSum w))
          else zZero else zZero) else zZero) := by
    apply sumTuple_congr; intro v
    cases hv : eqTuple m v (splitRight u)
    · apply sumTuple_zero; intro w
      rw [splitLeft_append, splitRight_append, eqTuple_symm m (splitRight u) v, hv,
          Bool.false_and]; exact zZero_mul _
    · apply sumTuple_congr; intro w
      rw [splitLeft_append, splitRight_append, eqTuple_symm m (splitRight u) v, hv,
          Bool.true_and, eqTuple_symm n (splitLeft u) w]
      cases eqTuple n w (splitLeft u)
      · exact zZero_mul _
      · cases eqTuple n w (splitLeft u') && eqTuple m v (splitRight u')
        · exact zMul_zero _
        · rfl
  rw [h1, sumTuple_delta, sumTuple_delta]
  cases hL : eqTuple n (splitLeft u) (splitLeft u') <;>
  cases hR : eqTuple m (splitRight u) (splitRight u') <;>
  cases hU : eqTuple (n + m) u u'
  · rfl
  · exfalso; rw [(eqTuple_iff _ _ _).1 hU, eqTuple_self] at hL; cases hL
  · rfl
  · exfalso; rw [(eqTuple_iff _ _ _).1 hU, eqTuple_self] at hL; cases hL
  · rfl
  · exfalso; rw [(eqTuple_iff _ _ _).1 hU, eqTuple_self] at hR; cases hR
  · exfalso
    have hl := (eqTuple_iff n _ _).1 hL
    have hr := (eqTuple_iff m _ _).1 hR
    have heq : u = u' := by rw [← append_split u, ← append_split u', hl, hr]
    rw [heq, eqTuple_self] at hU; cases hU
  · rw [if_pos rfl, ← omegaPow_add]
    have hmod : (2 * (tupleSum (splitRight u) * tupleSum (splitLeft u)) +
        tupleSum (splitRight u) * tupleSum (splitLeft u)) % 3 = 0 % 3 := by omega
    rw [omegaPow_congr hmod]; rfl

private theorem omegaBraid_nat {m₁ n₁ m₂ n₂ : Nat}
    (f : OmegaHom m₁ n₁) (g : OmegaHom m₂ n₂) :
    omegaComp (omegaBraid n₁ n₂) (omegaTensor f g) =
      omegaComp (omegaTensor g f) (omegaBraid m₁ m₂) := by
  apply OmegaHom.ext; intro u u'
  unfold omegaComp omegaBraid omegaTensor; dsimp only
  rw [sumTuple_split, sumTuple_split]
  have hL : sumTuple n₁ (fun v => sumTuple n₂ (fun w =>
      zMul (zMul (f.mat (splitLeft u) (splitLeft (appendTuple v w)))
                 (g.mat (splitRight u) (splitRight (appendTuple v w))))
           (if eqTuple n₂ (splitRight (appendTuple v w)) (splitLeft u') &&
               eqTuple n₁ (splitLeft (appendTuple v w)) (splitRight u')
            then omegaPow (tupleSum (splitLeft (appendTuple v w)) * tupleSum (splitRight (appendTuple v w)))
            else zZero))) =
      zMul (zMul (f.mat (splitLeft u) (splitRight u')) (g.mat (splitRight u) (splitLeft u')))
           (omegaPow (tupleSum (splitRight u') * tupleSum (splitLeft u'))) := by
    have hc : sumTuple n₁ (fun v => sumTuple n₂ (fun w =>
        zMul (zMul (f.mat (splitLeft u) (splitLeft (appendTuple v w)))
                   (g.mat (splitRight u) (splitRight (appendTuple v w))))
             (if eqTuple n₂ (splitRight (appendTuple v w)) (splitLeft u') &&
                 eqTuple n₁ (splitLeft (appendTuple v w)) (splitRight u')
              then omegaPow (tupleSum (splitLeft (appendTuple v w)) * tupleSum (splitRight (appendTuple v w)))
              else zZero))) =
        sumTuple n₁ (fun v => if eqTuple n₁ v (splitRight u') then
          sumTuple n₂ (fun w => if eqTuple n₂ w (splitLeft u') then
            zMul (zMul (f.mat (splitLeft u) v) (g.mat (splitRight u) w))
                 (omegaPow (tupleSum v * tupleSum w)) else zZero) else zZero) := by
      apply sumTuple_congr; intro v
      cases hv : eqTuple n₁ v (splitRight u')
      · apply sumTuple_zero; intro w
        rw [splitLeft_append, splitRight_append, hv, Bool.and_false]; exact zMul_zero _
      · apply sumTuple_congr; intro w
        rw [splitLeft_append, splitRight_append, hv, Bool.and_true]
        cases eqTuple n₂ w (splitLeft u')
        · exact zMul_zero _
        · rfl
    rw [hc, sumTuple_delta, sumTuple_delta]
  have hR : sumTuple m₂ (fun w => sumTuple m₁ (fun v =>
      zMul (if eqTuple m₂ (splitRight u) (splitLeft (appendTuple w v)) &&
               eqTuple m₁ (splitLeft u) (splitRight (appendTuple w v))
            then omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u)) else zZero)
           (zMul (g.mat (splitLeft (appendTuple w v)) (splitLeft u'))
                 (f.mat (splitRight (appendTuple w v)) (splitRight u'))))) =
      zMul (omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u)))
           (zMul (g.mat (splitRight u) (splitLeft u')) (f.mat (splitLeft u) (splitRight u'))) := by
    have hc : sumTuple m₂ (fun w => sumTuple m₁ (fun v =>
        zMul (if eqTuple m₂ (splitRight u) (splitLeft (appendTuple w v)) &&
                 eqTuple m₁ (splitLeft u) (splitRight (appendTuple w v))
              then omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u)) else zZero)
             (zMul (g.mat (splitLeft (appendTuple w v)) (splitLeft u'))
                   (f.mat (splitRight (appendTuple w v)) (splitRight u'))))) =
        sumTuple m₂ (fun w => if eqTuple m₂ w (splitRight u) then
          sumTuple m₁ (fun v => if eqTuple m₁ v (splitLeft u) then
            zMul (omegaPow (tupleSum (splitLeft u) * tupleSum (splitRight u)))
                 (zMul (g.mat w (splitLeft u')) (f.mat v (splitRight u'))) else zZero) else zZero) := by
      apply sumTuple_congr; intro w
      cases hw : eqTuple m₂ w (splitRight u)
      · apply sumTuple_zero; intro v
        rw [splitLeft_append, splitRight_append, eqTuple_symm m₂ (splitRight u) w, hw,
            Bool.false_and]; exact zZero_mul _
      · apply sumTuple_congr; intro v
        rw [splitLeft_append, splitRight_append, eqTuple_symm m₂ (splitRight u) w, hw,
            Bool.true_and, eqTuple_symm m₁ (splitLeft u) v]
        cases eqTuple m₁ v (splitLeft u)
        · exact zZero_mul _
        · rfl
    rw [hc, sumTuple_delta, sumTuple_delta]
  rw [hL, hR]
  by_cases hf : tupleSum (splitLeft u) % 3 = tupleSum (splitRight u') % 3
  · by_cases hg : tupleSum (splitRight u) % 3 = tupleSum (splitLeft u') % 3
    · have hmod : (tupleSum (splitRight u') * tupleSum (splitLeft u')) % 3 =
          (tupleSum (splitLeft u) * tupleSum (splitRight u)) % 3 := by
        rw [Nat.mul_mod, Nat.mul_mod (tupleSum (splitLeft u)), hf, hg]
      rw [omegaPow_congr hmod, zMul_comm (omegaPow _),
          zMul_comm (g.mat (splitRight u) (splitLeft u'))]
    · rw [g.deg_pres _ _ hg, zMul_zero, zZero_mul, zZero_mul, zMul_zero]
  · rw [f.deg_pres _ _ hf, zZero_mul, zZero_mul, zMul_zero, zMul_zero]

private theorem omegaHom_cast_mat {m m' n n' : Nat} (hm : m = m') (hn : n = n')
    (f : OmegaHom m n) (u : Fin m' → Fin 4) (u' : Fin n' → Fin 4) :
    (cast (congrArg₂ OmegaHom hm hn) f).mat u u' =
      f.mat (fun i => u ⟨i.val, by omega⟩) (fun j => u' ⟨j.val, by omega⟩) := by
  cases hm; cases hn; rfl

private theorem omegaHom_cast_rfl_mat {m n n' : Nat} (hn : n = n')
    (f : OmegaHom m n) (u : Fin m → Fin 4) (u' : Fin n' → Fin 4) :
    (cast (congrArg (OmegaHom m) hn) f).mat u u' =
      f.mat u (fun j => u' ⟨j.val, by omega⟩) := by
  cases hn; rfl

private theorem omegaBraid_hexagon_left (l m n : Nat) :
    omegaBraid (l + m) n =
      omegaComp
        (cast (congrArg (OmegaHom ((l + n) + m)) (Nat.add_assoc n l m))
          (omegaTensor (omegaBraid l n) (omegaId m)))
        (cast (congrArg₂ OmegaHom (Nat.add_assoc l m n).symm (Nat.add_assoc l n m).symm)
          (omegaTensor (omegaId l) (omegaBraid m n))) := by
  apply OmegaHom.ext; intro u u'
  unfold omegaComp; dsimp only
  rw [sumTuple_split]
  let a : Fin l → Fin 4 := splitLeft (splitLeft u)
  let b : Fin m → Fin 4 := splitRight (splitLeft u)
  let c : Fin n → Fin 4 := splitRight u
  let c' : Fin n → Fin 4 := splitLeft u'
  let a' : Fin l → Fin 4 := splitLeft (splitRight u')
  let b' : Fin m → Fin 4 := splitRight (splitRight u')
  have hsplitL : ∀ yL yR,
      (cast (congrArg₂ OmegaHom (Nat.add_assoc l m n).symm (Nat.add_assoc l n m).symm)
        (omegaTensor (omegaId l) (omegaBraid m n))).mat u (appendTuple yL yR) =
      zMul (if eqTuple l a (splitLeft yL) then zOne else zZero)
           (if eqTuple n c (splitRight yL) && eqTuple m b yR
            then omegaPow (tupleSum b * tupleSum c) else zZero) := by
    intro yL yR
    rw [omegaHom_cast_mat (Nat.add_assoc l m n).symm (Nat.add_assoc l n m).symm]
    unfold omegaTensor omegaId omegaBraid; dsimp only
    have ha1 : splitLeft (fun i : Fin (l + (m + n)) => u ⟨i.val, by omega⟩) = a := rfl
    have hbc1 : splitLeft (splitRight (fun i : Fin (l + (m + n)) => u ⟨i.val, by omega⟩)) = b := rfl
    have hbc2 : splitRight (splitRight (fun i : Fin (l + (m + n)) => u ⟨i.val, by omega⟩)) = c := by
      funext i; unfold c; unfold splitRight; apply congrArg u; apply Fin.ext; simp; omega
    have hy1 : splitLeft (fun j : Fin (l + (n + m)) => appendTuple yL yR ⟨j.val, by omega⟩) = splitLeft yL := by
      funext i; unfold splitLeft appendTuple; dsimp only
      have h : i.val < l + n := by omega
      rw [dif_pos h]
    have hy2 : splitLeft (splitRight (fun j : Fin (l + (n + m)) => appendTuple yL yR ⟨j.val, by omega⟩)) = splitRight yL := by
      funext i; unfold splitLeft splitRight appendTuple; dsimp only
      have h : l + i.val < l + n := by omega
      rw [dif_pos h]
    have hy3 : splitRight (splitRight (fun j : Fin (l + (n + m)) => appendTuple yL yR ⟨j.val, by omega⟩)) = yR := by
      funext i; unfold splitRight appendTuple
      have h : ¬ (l + (n + i.val) < l + n) := by omega
      simp only [dif_neg h]; congr 1; apply Fin.ext; simp; omega
    rw [ha1, hbc1, hbc2, hy1, hy2, hy3]
  have hsplitR : ∀ yL yR,
      (cast (congrArg (OmegaHom ((l + n) + m)) (Nat.add_assoc n l m))
        (omegaTensor (omegaBraid l n) (omegaId m))).mat (appendTuple yL yR) u' =
      zMul (if eqTuple n (splitRight yL) c' && eqTuple l (splitLeft yL) a'
            then omegaPow (tupleSum (splitLeft yL) * tupleSum (splitRight yL)) else zZero)
           (if eqTuple m yR b' then zOne else zZero) := by
    intro yL yR
    rw [omegaHom_cast_rfl_mat (Nat.add_assoc n l m)]
    unfold omegaTensor omegaId omegaBraid; dsimp only
    rw [splitLeft_append, splitRight_append]
    have hu1 : splitLeft (splitLeft (fun j : Fin ((n + l) + m) => u' ⟨j.val, by omega⟩)) = c' := rfl
    have hu2 : splitRight (splitLeft (fun j : Fin ((n + l) + m) => u' ⟨j.val, by omega⟩)) = a' := rfl
    have hu3 : splitRight (fun j : Fin ((n + l) + m) => u' ⟨j.val, by omega⟩) = b' := by
      funext i; unfold b'; unfold splitRight; apply congrArg u'; apply Fin.ext; simp; omega
    rw [hu1, hu2, hu3]
  have hR : sumTuple (l + n) (fun yL => sumTuple m (fun yR =>
      zMul ((cast (congrArg₂ OmegaHom (Nat.add_assoc l m n).symm (Nat.add_assoc l n m).symm)
              (omegaTensor (omegaId l) (omegaBraid m n))).mat u (appendTuple yL yR))
           ((cast (congrArg (OmegaHom ((l + n) + m)) (Nat.add_assoc n l m))
              (omegaTensor (omegaBraid l n) (omegaId m))).mat (appendTuple yL yR) u'))) =
      sumTuple (l + n) (fun yL => if eqTuple (l + n) yL (appendTuple a c) then
        sumTuple m (fun yR => if eqTuple m yR b then
          if eqTuple n c c' && eqTuple l a a' && eqTuple m b b' then
            zMul (omegaPow (tupleSum b * tupleSum c)) (omegaPow (tupleSum a * tupleSum c))
          else zZero else zZero) else zZero) := by
    apply sumTuple_congr; intro yL
    cases hyL : eqTuple (l + n) yL (appendTuple a c)
    · apply sumTuple_zero; intro yR
      rw [hsplitL yL yR, hsplitR yL yR]
      cases h1 : eqTuple l a (splitLeft yL)
      · rw [if_neg (by simp), zZero_mul, zZero_mul]
      · cases h2 : eqTuple n c (splitRight yL)
        · rw [if_pos rfl, Bool.false_and, if_neg (by simp), zMul_zero, zZero_mul]
        · exfalso
          have ha' := (eqTuple_iff l _ _).1 h1
          have hc' := (eqTuple_iff n _ _).1 h2
          have heq : yL = appendTuple a c := by rw [← append_split yL, ← ha', ← hc']
          rw [heq, eqTuple_self] at hyL; cases hyL
    · have heqyL := (eqTuple_iff (l + n) _ _).1 hyL
      apply sumTuple_congr; intro yR
      rw [hsplitL yL yR, hsplitR yL yR, heqyL, splitLeft_append, splitRight_append,
          eqTuple_self, eqTuple_self, if_pos rfl, zOne_mul, Bool.true_and, eqTuple_symm m b yR]
      cases hyR : eqTuple m yR b
      · rw [if_neg (by simp), zZero_mul]; rfl
      · rw [(eqTuple_iff m _ _).1 hyR, if_pos rfl]
        cases eqTuple n c c' && eqTuple l a a' <;> cases eqTuple m b b'
        · simp [zMul_zero]
        · simp [zZero_mul, zMul_zero]
        · simp [zMul_zero]
        · simp [zMul_one]
  rw [hR, sumTuple_delta, sumTuple_delta]
  unfold omegaBraid; dsimp only
  cases hcc : eqTuple n c c' <;>
  cases haa : eqTuple l a a' <;>
  cases hbb : eqTuple m b b' <;>
  cases hab : eqTuple (l + m) (splitLeft u) (splitRight u')
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso
    have heq := (eqTuple_iff (l + m) _ _).1 hab
    have : a = a' := congrArg splitLeft heq
    rw [this, eqTuple_self] at haa; cases haa
  · rfl
  · exfalso
    have heq := (eqTuple_iff (l + m) _ _).1 hab
    have : a = a' := congrArg splitLeft heq
    rw [this, eqTuple_self] at haa; cases haa
  · rfl
  · exfalso
    have heq := (eqTuple_iff (l + m) _ _).1 hab
    have : b = b' := congrArg splitRight heq
    rw [this, eqTuple_self] at hbb; cases hbb
  · exfalso
    have ha' := (eqTuple_iff l _ _).1 haa
    have hb' := (eqTuple_iff m _ _).1 hbb
    have heq : splitLeft u = splitRight u' := by
      rw [← append_split (splitLeft u), ← append_split (splitRight u')]; exact congrArg₂ appendTuple ha' hb'
    rw [heq, eqTuple_self] at hab; cases hab
  · simp only [Bool.true_and, ite_true]
    rw [← omegaPow_add]
    have hsum : tupleSum (splitLeft u) = tupleSum a + tupleSum b := by
      rw [← tupleSum_append, append_split]
    rw [hsum, Nat.add_mul, Nat.add_comm]

private theorem omegaBraid_hexagon_right (l m n : Nat) :
    omegaBraid l (m + n) =
      omegaComp
        (cast (congrArg (OmegaHom (m + (l + n))) (Nat.add_assoc m n l).symm)
          (omegaTensor (omegaId m) (omegaBraid l n)))
        (cast (congrArg₂ OmegaHom (Nat.add_assoc l m n) (Nat.add_assoc m l n))
          (omegaTensor (omegaBraid l m) (omegaId n))) := by
  apply OmegaHom.ext; intro u u'
  unfold omegaComp; dsimp only
  rw [sumTuple_split]
  let a : Fin l → Fin 4 := splitLeft u
  let b : Fin m → Fin 4 := splitLeft (splitRight u)
  let c : Fin n → Fin 4 := splitRight (splitRight u)
  let b' : Fin m → Fin 4 := splitLeft (splitLeft u')
  let c' : Fin n → Fin 4 := splitRight (splitLeft u')
  let a' : Fin l → Fin 4 := splitRight u'
  have hsplitL : ∀ yL yR,
      (cast (congrArg₂ OmegaHom (Nat.add_assoc l m n) (Nat.add_assoc m l n))
        (omegaTensor (omegaBraid l m) (omegaId n))).mat u (appendTuple yL yR) =
      zMul (if eqTuple m b yL && eqTuple l a (splitLeft yR)
            then omegaPow (tupleSum a * tupleSum b) else zZero)
           (if eqTuple n c (splitRight yR) then zOne else zZero) := by
    intro yL yR
    rw [omegaHom_cast_mat (Nat.add_assoc l m n) (Nat.add_assoc m l n)]
    unfold omegaTensor omegaId omegaBraid; dsimp only
    have ha1 : splitLeft (splitLeft (fun i : Fin ((l + m) + n) => u ⟨i.val, by omega⟩)) = a := rfl
    have hb1 : splitRight (splitLeft (fun i : Fin ((l + m) + n) => u ⟨i.val, by omega⟩)) = b := rfl
    have hc1 : splitRight (fun i : Fin ((l + m) + n) => u ⟨i.val, by omega⟩) = c := by
      funext i; unfold c; unfold splitRight; apply congrArg u; apply Fin.ext; simp; omega
    have hy1 : splitLeft (splitLeft (fun j : Fin ((m + l) + n) => appendTuple yL yR ⟨j.val, by omega⟩)) = yL := by
      funext i; unfold splitLeft appendTuple; simp only [dif_pos i.isLt]
    have hy2 : splitRight (splitLeft (fun j : Fin ((m + l) + n) => appendTuple yL yR ⟨j.val, by omega⟩)) = splitLeft yR := by
      funext i; unfold splitLeft splitRight appendTuple
      have h : ¬ (m + i.val < m) := by omega
      simp only [dif_neg h]; congr 1; apply Fin.ext; simp
    have hy3 : splitRight (fun j : Fin ((m + l) + n) => appendTuple yL yR ⟨j.val, by omega⟩) = splitRight yR := by
      funext i; unfold splitRight appendTuple
      have h : ¬ (m + l + i.val < m) := by omega
      simp only [dif_neg h]; congr 1; apply Fin.ext; simp; omega
    rw [ha1, hb1, hc1, hy1, hy2, hy3]
  have hsplitR : ∀ yL yR,
      (cast (congrArg (OmegaHom (m + (l + n))) (Nat.add_assoc m n l).symm)
        (omegaTensor (omegaId m) (omegaBraid l n))).mat (appendTuple yL yR) u' =
      zMul (if eqTuple m yL b' then zOne else zZero)
           (if eqTuple n (splitRight yR) c' && eqTuple l (splitLeft yR) a'
            then omegaPow (tupleSum (splitLeft yR) * tupleSum (splitRight yR)) else zZero) := by
    intro yL yR
    rw [omegaHom_cast_rfl_mat (Nat.add_assoc m n l).symm]
    unfold omegaTensor omegaId omegaBraid; dsimp only
    rw [splitLeft_append, splitRight_append]
    have hu1 : splitLeft (fun j : Fin (m + (n + l)) => u' ⟨j.val, by omega⟩) = b' := rfl
    have hu2 : splitLeft (splitRight (fun j : Fin (m + (n + l)) => u' ⟨j.val, by omega⟩)) = c' := rfl
    have hu3 : splitRight (splitRight (fun j : Fin (m + (n + l)) => u' ⟨j.val, by omega⟩)) = a' := by
      funext i; unfold a'; unfold splitRight; apply congrArg u'; apply Fin.ext; simp; omega
    rw [hu1, hu2, hu3]
  have hR : sumTuple m (fun yL => sumTuple (l + n) (fun yR =>
      zMul ((cast (congrArg₂ OmegaHom (Nat.add_assoc l m n) (Nat.add_assoc m l n))
              (omegaTensor (omegaBraid l m) (omegaId n))).mat u (appendTuple yL yR))
           ((cast (congrArg (OmegaHom (m + (l + n))) (Nat.add_assoc m n l).symm)
              (omegaTensor (omegaId m) (omegaBraid l n))).mat (appendTuple yL yR) u'))) =
      sumTuple m (fun yL => if eqTuple m yL b then
        sumTuple (l + n) (fun yR => if eqTuple (l + n) yR (appendTuple a c) then
          if eqTuple m b b' && eqTuple n c c' && eqTuple l a a' then
            zMul (omegaPow (tupleSum a * tupleSum b)) (omegaPow (tupleSum a * tupleSum c))
          else zZero else zZero) else zZero) := by
    apply sumTuple_congr; intro yL
    cases hyL : eqTuple m yL b
    · apply sumTuple_zero; intro yR
      rw [hsplitL yL yR, hsplitR yL yR, eqTuple_symm m b yL, hyL, Bool.false_and,
          if_neg (by simp), zZero_mul, zZero_mul]
    · have heqyL := (eqTuple_iff m _ _).1 hyL
      apply sumTuple_congr; intro yR
      rw [hsplitL yL yR, hsplitR yL yR, heqyL, eqTuple_self, Bool.true_and]
      cases hyR : eqTuple (l + n) yR (appendTuple a c)
      · cases h1 : eqTuple l a (splitLeft yR)
        · simp [zZero_mul]
        · cases h2 : eqTuple n c (splitRight yR)
          · simp [zMul_zero, zZero_mul]
          · exfalso
            have ha' := (eqTuple_iff l _ _).1 h1
            have hc' := (eqTuple_iff n _ _).1 h2
            have heq : yR = appendTuple a c := by rw [← append_split yR, ← ha', ← hc']
            rw [heq, eqTuple_self] at hyR; cases hyR
      · rw [(eqTuple_iff (l + n) _ _).1 hyR, splitLeft_append, splitRight_append,
            eqTuple_self, eqTuple_self, if_pos rfl, if_pos rfl, zMul_one]
        cases eqTuple m b b' <;> cases eqTuple n c c' <;> cases eqTuple l a a' <;>
          simp [zZero_mul, zMul_zero, zOne_mul]
  rw [hR, sumTuple_delta, sumTuple_delta]
  unfold omegaBraid; dsimp only
  cases hbb : eqTuple m b b' <;>
  cases hcc : eqTuple n c c' <;>
  cases haa : eqTuple l a a' <;>
  cases hbc : eqTuple (m + n) (splitRight u) (splitLeft u')
  · rfl
  · exfalso
    have heq := (eqTuple_iff (m + n) _ _).1 hbc
    have : b = b' := congrArg splitLeft heq
    rw [this, eqTuple_self] at hbb; cases hbb
  · rfl
  · exfalso
    have heq := (eqTuple_iff (m + n) _ _).1 hbc
    have : b = b' := congrArg splitLeft heq
    rw [this, eqTuple_self] at hbb; cases hbb
  · rfl
  · exfalso
    have heq := (eqTuple_iff (m + n) _ _).1 hbc
    have : b = b' := congrArg splitLeft heq
    rw [this, eqTuple_self] at hbb; cases hbb
  · rfl
  · exfalso
    have heq := (eqTuple_iff (m + n) _ _).1 hbc
    have : b = b' := congrArg splitLeft heq
    rw [this, eqTuple_self] at hbb; cases hbb
  · rfl
  · exfalso
    have heq := (eqTuple_iff (m + n) _ _).1 hbc
    have : c = c' := congrArg splitRight heq
    rw [this, eqTuple_self] at hcc; cases hcc
  · rfl
  · exfalso
    have heq := (eqTuple_iff (m + n) _ _).1 hbc
    have : c = c' := congrArg splitRight heq
    rw [this, eqTuple_self] at hcc; cases hcc
  · rfl
  · rfl
  · exfalso
    have hb' := (eqTuple_iff m _ _).1 hbb
    have hc' := (eqTuple_iff n _ _).1 hcc
    have heq : splitRight u = splitLeft u' := by
      rw [← append_split (splitRight u), ← append_split (splitLeft u')]; exact congrArg₂ appendTuple hb' hc'
    rw [heq, eqTuple_self] at hbc; cases hbc
  · simp only [Bool.true_and, ite_true]
    rw [← omegaPow_add]
    have hsum : tupleSum (splitRight u) = tupleSum b + tupleSum c := by
      rw [← tupleSum_append, append_split]
    rw [hsum, Nat.mul_add]

private def omegaCat : AddBraidedCat.{u} where
  Obj := ULift.{u} Nat
  Hom X Y := ULift.{u} (OmegaHom X.down Y.down)
  id X := ULift.up (omegaId X.down)
  comp g f := ULift.up (omegaComp g.down f.down)
  zero X Y := ULift.up (omegaZero X.down Y.down)
  add f g := ULift.up (omegaAdd f.down g.down)
  neg f := ULift.up (omegaNeg f.down)
  comp_assoc h g f := congrArg ULift.up (omegaComp_assoc h.down g.down f.down)
  id_comp f := congrArg ULift.up (omegaComp_id_left f.down)
  comp_id f := congrArg ULift.up (omegaComp_id_right f.down)
  add_assoc f g h := congrArg ULift.up (OmegaHom.ext fun v w => zAdd_assoc _ _ _)
  add_comm f g := congrArg ULift.up (OmegaHom.ext fun v w => zAdd_comm _ _)
  zero_add f := congrArg ULift.up (OmegaHom.ext fun v w => zZero_add _)
  add_left_neg f := congrArg ULift.up (OmegaHom.ext fun v w => zAdd_left_neg _)
  comp_add g f₁ f₂ := congrArg ULift.up (OmegaHom.ext fun v w => by
    unfold omegaComp omegaAdd; dsimp only
    rw [← sumTuple_add]; apply sumTuple_congr; intro y; exact zRight_distrib _ _ _)
  add_comp g₁ g₂ f := congrArg ULift.up (OmegaHom.ext fun v w => by
    unfold omegaComp omegaAdd; dsimp only
    rw [← sumTuple_add]; apply sumTuple_congr; intro y; exact zLeft_distrib _ _ _)
  tensorObj X Y := ULift.up (X.down + Y.down)
  unitObj := ULift.up 0
  tensor_assoc X Y Z := congrArg ULift.up (Nat.add_assoc X.down Y.down Z.down)
  tensor_unit_left X := congrArg ULift.up (Nat.zero_add X.down)
  tensor_unit_right X := congrArg ULift.up (Nat.add_zero X.down)
  tensorHom f g := ULift.up (omegaTensor f.down g.down)
  tensor_id X Y := congrArg ULift.up (OmegaHom.ext fun u u' => by
    unfold omegaTensor omegaId; dsimp only
    cases h1 : eqTuple X.down (splitLeft u) (splitLeft u') <;>
    cases h2 : eqTuple Y.down (splitRight u) (splitRight u') <;>
    cases h3 : eqTuple (X.down + Y.down) u u'
    · exact zZero_mul _
    · exfalso; rw [(eqTuple_iff _ _ _).1 h3, eqTuple_self] at h1; cases h1
    · exact zZero_mul _
    · exfalso; rw [(eqTuple_iff _ _ _).1 h3, eqTuple_self] at h1; cases h1
    · exact zMul_zero _
    · exfalso; rw [(eqTuple_iff _ _ _).1 h3, eqTuple_self] at h2; cases h2
    · exfalso
      have hl := (eqTuple_iff X.down _ _).1 h1
      have hr := (eqTuple_iff Y.down _ _).1 h2
      have heq : u = u' := by rw [← append_split u, ← append_split u', hl, hr]
      rw [heq, eqTuple_self] at h3; cases h3
    · exact zOne_mul _)
  tensor_comp g₁ f₁ g₂ f₂ := congrArg ULift.up (omegaTensor_comp g₁.down f₁.down g₂.down f₂.down)
  tensor_add_left f₁ f₂ g := congrArg ULift.up (OmegaHom.ext fun u u' => zRight_distrib _ _ _)
  tensor_add_right f g₁ g₂ := congrArg ULift.up (OmegaHom.ext fun u u' => zLeft_distrib _ _ _)
  braid X Y := ULift.up (omegaBraid X.down Y.down)
  braidInv X Y := ULift.up (omegaBraidInv X.down Y.down)
  braid_inv_left X Y := congrArg ULift.up (omegaBraid_inv_left X.down Y.down)
  braid_inv_right X Y := congrArg ULift.up (omegaBraid_inv_right X.down Y.down)
  braid_nat f g := congrArg ULift.up (omegaBraid_nat f.down g.down)
  hexagon_left X Y Z := by
    have h := omegaBraid_hexagon_left X.down Y.down Z.down
    have hlift : ∀ {m m' n n' : Nat} (hm : m = m') (hn : n = n') (f : OmegaHom m n),
        cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up hm) (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg₂ OmegaHom hm hn) f) := by
      intro m m' n n' hm hn f; cases hm; cases hn; rfl
    have hliftR : ∀ {m n n' : Nat} (hn : n = n') (f : OmegaHom m n),
        cast (congrArg (fun B : ULift.{u} Nat => ULift.{u} (OmegaHom m B.down))
          (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg (OmegaHom m) hn) f) := by
      intro m n n' hn f; cases hn; rfl
    change ULift.up (omegaBraid (X.down + Y.down) Z.down) =
      ULift.up (omegaComp
        (cast (congrArg (fun B : ULift.{u} Nat => ULift.{u} (OmegaHom ((X.down + Z.down) + Y.down) B.down))
          (congrArg ULift.up (Nat.add_assoc Z.down X.down Y.down)))
          (ULift.up (omegaTensor (omegaBraid X.down Z.down) (omegaId Y.down)))).down
        (cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up (Nat.add_assoc X.down Y.down Z.down)).symm
          (congrArg ULift.up (Nat.add_assoc X.down Z.down Y.down)).symm)
          (ULift.up (omegaTensor (omegaId X.down) (omegaBraid Y.down Z.down)))).down)
    rw [hliftR (Nat.add_assoc Z.down X.down Y.down),
        hlift (Nat.add_assoc X.down Y.down Z.down).symm (Nat.add_assoc X.down Z.down Y.down).symm]
    exact congrArg ULift.up h
  hexagon_right X Y Z := by
    have h := omegaBraid_hexagon_right X.down Y.down Z.down
    have hlift : ∀ {m m' n n' : Nat} (hm : m = m') (hn : n = n') (f : OmegaHom m n),
        cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up hm) (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg₂ OmegaHom hm hn) f) := by
      intro m m' n n' hm hn f; cases hm; cases hn; rfl
    have hliftR : ∀ {m n n' : Nat} (hn : n = n') (f : OmegaHom m n),
        cast (congrArg (fun B : ULift.{u} Nat => ULift.{u} (OmegaHom m B.down))
          (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg (OmegaHom m) hn) f) := by
      intro m n n' hn f; cases hn; rfl
    change ULift.up (omegaBraid X.down (Y.down + Z.down)) =
      ULift.up (omegaComp
        (cast (congrArg (fun B : ULift.{u} Nat => ULift.{u} (OmegaHom (Y.down + (X.down + Z.down)) B.down))
          (congrArg ULift.up (Nat.add_assoc Y.down Z.down X.down)).symm)
          (ULift.up (omegaTensor (omegaId Y.down) (omegaBraid X.down Z.down)))).down
        (cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up (Nat.add_assoc X.down Y.down Z.down))
          (congrArg ULift.up (Nat.add_assoc Y.down X.down Z.down)))
          (ULift.up (omegaTensor (omegaBraid X.down Y.down) (omegaId Z.down)))).down)
    rw [hliftR (Nat.add_assoc Y.down Z.down X.down).symm,
        hlift (Nat.add_assoc X.down Y.down Z.down) (Nat.add_assoc Y.down X.down Z.down)]
    exact congrArg ULift.up h

-- The truncated polynomial monoid ℤ[ω][x]/(x⁴) in `omegaCat`

private def polyMul : OmegaHom 2 1 where
  mat v w := if (v 0).val + (v 1).val = (w 0).val then zOne else zZero
  deg_pres v w h := by
    by_cases heq : (v 0).val + (v 1).val = (w 0).val
    · exfalso; apply h
      have hv : tupleSum v = (v 0).val + (v 1).val := by
        change (0 + (v 0).val) + (v 1).val = _; rw [Nat.zero_add]
      have hw : tupleSum w = (w 0).val := Nat.zero_add (w 0).val
      rw [hv, hw, heq]
    · simp [heq]

private def polyOne : OmegaHom 0 1 where
  mat _ w := if (w 0).val = 0 then zOne else zZero
  deg_pres _ w h := by
    by_cases heq : (w 0).val = 0
    · exfalso; apply h
      have hw : tupleSum w = (w 0).val := Nat.zero_add (w 0).val
      rw [hw, heq]; rfl
    · simp [heq]

private theorem polyMul_sum1 (k c d : Nat) (hd : d < 4) :
    sumTuple 1 (fun a => zMul (if k = (a 0).val then zOne else zZero)
                              (if (a 0).val + c = d then zOne else zZero)) =
    if k + c = d then zOne else zZero := by
  by_cases hk : k < 4
  · have hstep : sumTuple 1 (fun a => zMul (if k = (a 0).val then zOne else zZero)
                                           (if (a 0).val + c = d then zOne else zZero)) =
        sumTuple 1 (fun a => if eqTuple 1 a (fun _ => ⟨k, hk⟩) then
          (if (a 0).val + c = d then zOne else zZero) else zZero) := by
      apply sumTuple_congr; intro a
      change zMul (if k = (a 0).val then zOne else zZero) _ =
        if (true && (a 0 == ⟨k, hk⟩)) = true then _ else zZero
      rw [Bool.true_and]
      by_cases hka : k = (a 0).val
      · have hbeq : (a 0 == ⟨k, hk⟩) = true := beq_iff_eq.2 (Fin.ext hka.symm)
        rw [if_pos hka, hbeq, if_pos rfl, zOne_mul]
      · have hbeq : (a 0 == ⟨k, hk⟩) = false := by
          cases hb : (a 0 == ⟨k, hk⟩)
          · rfl
          · exfalso; exact hka (congrArg Fin.val (beq_iff_eq.1 hb)).symm
        rw [if_neg hka, hbeq, zZero_mul]; rfl
    rw [hstep, sumTuple_delta]
  · rw [if_neg (by omega)]
    apply sumTuple_zero; intro a
    have hne : k ≠ (a 0).val := by have := (a 0).isLt; omega
    rw [if_neg hne, zZero_mul]

private def polyMonoid : BraidedMonoid (omegaCat.{u}) where
  A := ULift.up 1
  mul := ULift.up polyMul
  one := ULift.up polyOne
  mul_assoc := by
    have hlift : ∀ {m m' n n' : Nat} (hm : m = m') (hn : n = n') (f : OmegaHom m n),
        cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up hm) (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg₂ OmegaHom hm hn) f) := by
      intro m m' n n' hm hn f; cases hm; cases hn; rfl
    rw [castHom_id_comp (omegaCat.{u})]
    have hcast : castHom (omegaCat.{u}) ((omegaCat.{u}).tensor_assoc (ULift.up 1) (ULift.up 1) (ULift.up 1)).symm rfl
        ((omegaCat.{u}).tensorHom ((omegaCat.{u}).id (ULift.up 1)) (ULift.up polyMul)) =
        ULift.up (omegaTensor (omegaId 1) polyMul) :=
      hlift (Nat.add_assoc 1 1 1).symm rfl (omegaTensor (omegaId 1) polyMul)
    rw [hcast]
    dsimp only [omegaCat]
    apply congrArg ULift.up
    apply OmegaHom.ext; intro v w
    unfold omegaComp omegaTensor; dsimp only
    have hL : sumTuple 2 (fun y => zMul (zMul (polyMul.mat (splitLeft v) (splitLeft (m := 1) (n := 1) y))
                                              ((omegaId 1).mat (splitRight v) (splitRight (m := 1) (n := 1) y)))
                                        (polyMul.mat y w)) =
        if (v 0).val + (v 1).val + (v 2).val = (w 0).val then zOne else zZero := by
      rw [sumTuple_split (m := 1) (n := 1)]
      have hc : sumTuple 1 (fun a => sumTuple 1 (fun b =>
          zMul (zMul (polyMul.mat (splitLeft v) (splitLeft (appendTuple a b)))
                     ((omegaId 1).mat (splitRight v) (splitRight (appendTuple a b))))
               (polyMul.mat (appendTuple a b) w))) =
          sumTuple 1 (fun a => sumTuple 1 (fun b =>
            if eqTuple 1 b (splitRight v) then
              zMul (polyMul.mat (splitLeft v) a) (polyMul.mat (appendTuple a b) w)
            else zZero)) := by
        apply sumTuple_congr; intro a; apply sumTuple_congr; intro b
        rw [splitLeft_append, splitRight_append]
        unfold omegaId; dsimp only
        rw [eqTuple_symm 1 (splitRight v) b]
        cases eqTuple 1 b (splitRight v)
        · simp [zMul_zero, zZero_mul]
        · simp [zMul_one]
      rw [hc]
      have hd : sumTuple 1 (fun a => sumTuple 1 (fun b =>
          if eqTuple 1 b (splitRight v) then
            zMul (polyMul.mat (splitLeft v) a) (polyMul.mat (appendTuple a b) w)
          else zZero)) =
          sumTuple 1 (fun a => zMul (polyMul.mat (splitLeft v) a) (polyMul.mat (appendTuple a (splitRight v)) w)) := by
        apply sumTuple_congr; intro a; exact sumTuple_delta (splitRight v) _
      rw [hd]
      have hrewrite : sumTuple 1 (fun a => zMul (polyMul.mat (splitLeft v) a) (polyMul.mat (appendTuple a (splitRight v)) w)) =
          sumTuple 1 (fun a => zMul (if (v 0).val + (v 1).val = (a 0).val then zOne else zZero)
                                    (if (a 0).val + (v 2).val = (w 0).val then zOne else zZero)) := by
        apply sumTuple_congr; intro a; rfl
      rw [hrewrite]
      exact polyMul_sum1 ((v 0).val + (v 1).val) (v 2).val (w 0).val (w 0).isLt
    have hR : sumTuple 2 (fun y => zMul (zMul ((omegaId 1).mat (splitLeft (m := 1) (n := 2) v) (splitLeft (m := 1) (n := 1) y))
                                              (polyMul.mat (splitRight (m := 1) (n := 2) v) (splitRight (m := 1) (n := 1) y)))
                                        (polyMul.mat y w)) =
        if (v 0).val + (v 1).val + (v 2).val = (w 0).val then zOne else zZero := by
      rw [sumTuple_split (m := 1) (n := 1)]
      have hc : sumTuple 1 (fun a => sumTuple 1 (fun b =>
          zMul (zMul ((omegaId 1).mat (splitLeft (m := 1) (n := 2) v) (splitLeft (appendTuple a b)))
                     (polyMul.mat (splitRight (m := 1) (n := 2) v) (splitRight (appendTuple a b))))
               (polyMul.mat (appendTuple a b) w))) =
          sumTuple 1 (fun a => if eqTuple 1 a (splitLeft (m := 1) (n := 2) v) then
            sumTuple 1 (fun b => zMul (polyMul.mat (splitRight (m := 1) (n := 2) v) b) (polyMul.mat (appendTuple a b) w))
          else zZero) := by
        apply sumTuple_congr; intro a
        rw [eqTuple_symm 1 a (splitLeft (m := 1) (n := 2) v)]
        cases ha : eqTuple 1 (splitLeft (m := 1) (n := 2) v) a
        · apply sumTuple_zero; intro b
          rw [splitLeft_append, splitRight_append]; unfold omegaId; dsimp only
          rw [ha, if_neg (by simp), zZero_mul, zZero_mul]
        · rw [if_pos rfl]
          apply sumTuple_congr; intro b
          rw [splitLeft_append, splitRight_append]; unfold omegaId; dsimp only
          rw [ha, if_pos rfl, zOne_mul]
      rw [hc, sumTuple_delta]
      have hrewrite : sumTuple 1 (fun b => zMul (polyMul.mat (splitRight (m := 1) (n := 2) v) b)
            (polyMul.mat (appendTuple (splitLeft (m := 1) (n := 2) v) b) w)) =
          sumTuple 1 (fun b => zMul (if (v 1).val + (v 2).val = (b 0).val then zOne else zZero)
                                    (if (b 0).val + (v 0).val = (w 0).val then zOne else zZero)) := by
        apply sumTuple_congr; intro b
        unfold polyMul; dsimp only
        have h1 : (splitRight (m := 1) (n := 2) v 0).val = (v 1).val := rfl
        have h2 : (splitRight (m := 1) (n := 2) v 1).val = (v 2).val := rfl
        have h3 : (appendTuple (splitLeft (m := 1) (n := 2) v) b 0).val = (v 0).val := rfl
        have h4 : (appendTuple (splitLeft (m := 1) (n := 2) v) b 1).val = (b 0).val := rfl
        rw [h1, h2, h3, h4, Nat.add_comm (v 0).val (b 0).val]
      rw [hrewrite, polyMul_sum1 ((v 1).val + (v 2).val) (v 0).val (w 0).val (w 0).isLt]
      have hcomm : (v 1).val + (v 2).val + (v 0).val = (v 0).val + (v 1).val + (v 2).val := by omega
      rw [hcomm]
    rw [hL, hR]
  one_mul := by
    have hlift : ∀ {m m' n n' : Nat} (hm : m = m') (hn : n = n') (f : OmegaHom m n),
        cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up hm) (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg₂ OmegaHom hm hn) f) := by
      intro m m' n n' hm hn f; cases hm; cases hn; rfl
    have hcast : castHom (omegaCat.{u}) ((omegaCat.{u}).tensor_unit_left (ULift.up 1)).symm rfl
        ((omegaCat.{u}).id (ULift.up 1)) = ULift.up (omegaId 1) :=
      hlift (Nat.zero_add 1).symm rfl (omegaId 1)
    rw [hcast]
    dsimp only [omegaCat]
    apply congrArg ULift.up
    apply OmegaHom.ext; intro v w
    unfold omegaComp omegaTensor; dsimp only
    rw [sumTuple_split (m := 1) (n := 1)]
    have hc : sumTuple 1 (fun a => sumTuple 1 (fun b =>
        zMul (zMul (polyOne.mat (splitLeft v) (splitLeft (appendTuple a b)))
                   ((omegaId 1).mat (splitRight v) (splitRight (appendTuple a b))))
             (polyMul.mat (appendTuple a b) w))) =
        sumTuple 1 (fun a => zMul (polyOne.mat (splitLeft v) a) (polyMul.mat (appendTuple a (splitRight v)) w)) := by
      apply sumTuple_congr; intro a
      have hc2 : sumTuple 1 (fun b =>
          zMul (zMul (polyOne.mat (splitLeft v) (splitLeft (appendTuple a b)))
                     ((omegaId 1).mat (splitRight v) (splitRight (appendTuple a b))))
               (polyMul.mat (appendTuple a b) w)) =
          sumTuple 1 (fun b => if eqTuple 1 b (splitRight v) then
            zMul (polyOne.mat (splitLeft v) a) (polyMul.mat (appendTuple a b) w) else zZero) := by
        apply sumTuple_congr; intro b
        rw [splitLeft_append, splitRight_append]
        unfold omegaId; dsimp only
        rw [eqTuple_symm 1 (splitRight v) b]
        cases eqTuple 1 b (splitRight v)
        · simp [zMul_zero, zZero_mul]
        · simp [zMul_one]
      rw [hc2, sumTuple_delta]
    rw [hc]
    have hrewrite : sumTuple 1 (fun a => zMul (polyOne.mat (splitLeft v) a) (polyMul.mat (appendTuple a (splitRight v)) w)) =
        sumTuple 1 (fun a => zMul (if 0 = (a 0).val then zOne else zZero)
                                  (if (a 0).val + (v 0).val = (w 0).val then zOne else zZero)) := by
      apply sumTuple_congr; intro a
      unfold polyOne polyMul; dsimp only
      have h1 : (appendTuple a (splitRight (m := 0) (n := 1) v) 0).val = (a 0).val := rfl
      have h2 : (appendTuple a (splitRight (m := 0) (n := 1) v) 1).val = (v 0).val := rfl
      rw [h1, h2]
      by_cases h0 : (a 0).val = 0
      · rw [if_pos h0, if_pos h0.symm]
      · rw [if_neg h0, if_neg (Ne.symm h0)]
    rw [hrewrite, polyMul_sum1 0 (v 0).val (w 0).val (w 0).isLt, Nat.zero_add]
    unfold omegaId; dsimp only
    change (if (v 0).val = (w 0).val then zOne else zZero) =
      if (true && (v 0 == w 0)) = true then zOne else zZero
    rw [Bool.true_and]
    by_cases hvw : (v 0).val = (w 0).val
    · have hbeq : (v 0 == w 0) = true := beq_iff_eq.2 (Fin.ext hvw)
      rw [if_pos hvw, hbeq, if_pos rfl]
    · have hbeq : (v 0 == w 0) = false := by
        cases hb : (v 0 == w 0)
        · rfl
        · exfalso; exact hvw (congrArg Fin.val (beq_iff_eq.1 hb))
      rw [if_neg hvw, hbeq, if_neg (by simp)]
  mul_one := by
    have hlift : ∀ {m m' n n' : Nat} (hm : m = m') (hn : n = n') (f : OmegaHom m n),
        cast (congrArg₂ (fun A B : ULift.{u} Nat => ULift.{u} (OmegaHom A.down B.down))
          (congrArg ULift.up hm) (congrArg ULift.up hn)) (ULift.up f) =
        ULift.up (cast (congrArg₂ OmegaHom hm hn) f) := by
      intro m m' n n' hm hn f; cases hm; cases hn; rfl
    have hcast : castHom (omegaCat.{u}) ((omegaCat.{u}).tensor_unit_right (ULift.up 1)).symm rfl
        ((omegaCat.{u}).id (ULift.up 1)) = ULift.up (omegaId 1) :=
      hlift (Nat.add_zero 1).symm rfl (omegaId 1)
    rw [hcast]
    dsimp only [omegaCat]
    apply congrArg ULift.up
    apply OmegaHom.ext; intro v w
    unfold omegaComp omegaTensor; dsimp only
    rw [sumTuple_split (m := 1) (n := 1)]
    have hc : sumTuple 1 (fun a => sumTuple 1 (fun b =>
        zMul (zMul ((omegaId 1).mat (splitLeft v) (splitLeft (appendTuple a b)))
                   (polyOne.mat (splitRight v) (splitRight (appendTuple a b))))
             (polyMul.mat (appendTuple a b) w))) =
        sumTuple 1 (fun a => if eqTuple 1 a (splitLeft v) then
          sumTuple 1 (fun b => zMul (polyOne.mat (splitRight v) b) (polyMul.mat (appendTuple a b) w))
        else zZero) := by
      apply sumTuple_congr; intro a
      rw [eqTuple_symm 1 a (splitLeft v)]
      cases ha : eqTuple 1 (splitLeft v) a
      · apply sumTuple_zero; intro b
        rw [splitLeft_append, splitRight_append]; unfold omegaId; dsimp only
        rw [ha, if_neg (by simp), zZero_mul, zZero_mul]
      · rw [if_pos rfl]
        apply sumTuple_congr; intro b
        rw [splitLeft_append, splitRight_append]; unfold omegaId; dsimp only
        rw [ha, if_pos rfl, zOne_mul]
    rw [hc, sumTuple_delta]
    have hrewrite : sumTuple 1 (fun b => zMul (polyOne.mat (splitRight v) b) (polyMul.mat (appendTuple (splitLeft v) b) w)) =
        sumTuple 1 (fun b => zMul (if 0 = (b 0).val then zOne else zZero)
                                  (if (b 0).val + (v 0).val = (w 0).val then zOne else zZero)) := by
      apply sumTuple_congr; intro b
      unfold polyOne polyMul; dsimp only
      have h1 : (appendTuple (splitLeft (m := 1) (n := 0) v) b 0).val = (v 0).val := rfl
      have h2 : (appendTuple (splitLeft (m := 1) (n := 0) v) b 1).val = (b 0).val := rfl
      rw [h1, h2, Nat.add_comm (v 0).val (b 0).val]
      by_cases h0 : (b 0).val = 0
      · rw [if_pos h0, if_pos h0.symm]
      · rw [if_neg h0, if_neg (Ne.symm h0)]
    rw [hrewrite, polyMul_sum1 0 (v 0).val (w 0).val (w 0).isLt, Nat.zero_add]
    unfold omegaId; dsimp only
    change (if (v 0).val = (w 0).val then zOne else zZero) =
      if (true && (v 0 == w 0)) = true then zOne else zZero
    rw [Bool.true_and]
    by_cases hvw : (v 0).val = (w 0).val
    · have hbeq : (v 0 == w 0) = true := beq_iff_eq.2 (Fin.ext hvw)
      rw [if_pos hvw, hbeq, if_pos rfl]
    · have hbeq : (v 0 == w 0) = false := by
        cases hb : (v 0 == w 0)
        · rfl
        · exfalso; exact hvw (congrArg Fin.val (beq_iff_eq.1 hb))
      rw [if_neg hvw, hbeq, if_neg (by simp)]

private theorem non_symm_witness :
    ∃ (C : AddBraidedCat.{u}) (M : BraidedMonoid C),
      C.comp (C.braid M.A M.A) (C.braid M.A M.A) ≠ C.id (C.tensorObj M.A M.A) ∧
      C.comp (braidedBracket M) (C.braid M.A M.A) ≠ C.neg (braidedBracket M) ∧
      bracketLeft M ≠ C.add (bracketRight M) (C.comp (bracketLeft M) (braid12 C M.A)) := by
  refine ⟨omegaCat.{u}, polyMonoid.{u}, ?_, ?_, ?_⟩
  · -- c² ≠ id at (x ⊗ x, x ⊗ x): ω² = (-1, -1) ≠ (1, 0)
    intro h
    have hval : (omegaComp (omegaBraid 1 1) (omegaBraid 1 1)).mat (fun _ => (1 : Fin 4)) (fun _ => (1 : Fin 4)) =
        (omegaId 2).mat (fun _ => (1 : Fin 4)) (fun _ => (1 : Fin 4)) :=
      congrArg (fun f => f.down.mat (fun _ => (1 : Fin 4)) (fun _ => (1 : Fin 4))) h
    have h1 : (omegaComp (omegaBraid 1 1) (omegaBraid 1 1)).mat (fun _ => (1 : Fin 4)) (fun _ => (1 : Fin 4)) = (-1, -1) := by
      decide
    have h2 : (omegaId 2).mat (fun _ => (1 : Fin 4)) (fun _ => (1 : Fin 4)) = (1, 0) := by
      decide
    rw [h1, h2] at hval
    cases hval
  · -- b ∘ c ≠ -b at (x ⊗ x, x²): (1 - ω)ω = (1, 2) ≠ (-1, 1) = -(1 - ω)
    intro h
    have hval := congrArg (fun f => f.down.mat (fun _ => (1 : Fin 4)) (fun _ => (2 : Fin 4))) h
    have h1 : ((omegaCat.{u}).comp (braidedBracket polyMonoid.{u}) ((omegaCat.{u}).braid polyMonoid.{u}.A polyMonoid.{u}.A)).down.mat
        (fun _ => (1 : Fin 4)) (fun _ => (2 : Fin 4)) = (1, 2) := by
      decide
    have h2 : ((omegaCat.{u}).neg (braidedBracket polyMonoid.{u})).down.mat
        (fun _ => (1 : Fin 4)) (fun _ => (2 : Fin 4)) = (-1, 1) := by
      decide
    rw [h1, h2] at hval
    cases hval
  · -- bracketLeft ≠ bracketRight + bracketLeft ∘ c12 at (x ⊗ x ⊗ x, x³): (3, 0) ≠ (3, 3)
    intro h
    have hval := congrArg (fun f => f.down.mat (fun _ => (1 : Fin 4)) (fun _ => (3 : Fin 4))) h
    have h1 : (bracketLeft polyMonoid.{u}).down.mat
        (fun _ => (1 : Fin 4)) (fun _ => (3 : Fin 4)) = (3, 0) := by
      decide
    have h2 : ((omegaCat.{u}).add (bracketRight polyMonoid.{u})
        ((omegaCat.{u}).comp (bracketLeft polyMonoid.{u}) (braid12 omegaCat.{u} polyMonoid.{u}.A))).down.mat
        (fun _ => (1 : Fin 4)) (fun _ => (3 : Fin 4)) = (3, 3) := by
      decide
    rw [h1, h2] at hval
    cases hval

end Part2

-- ============================================================================
-- Section 5: Part 3 — Free Braided-Commutative Algebra & Quantum Plane
-- ============================================================================

section Part3

-- Ring arithmetic helpers

section RingAux

variable (R : CommRingObj.{u})

private theorem rAdd_zero (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem rAdd_right_neg (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem rMul_one (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem rRight_distrib (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem rMul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private theorem rZero_mul (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, rMul_zero]

private def rFinSum (f : Nat → R.Carrier) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (rFinSum f n) (f n)

private theorem rFinSum_congr {f g : Nat → R.Carrier} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : rFinSum R f n = rFinSum R g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem rFinSum_zero {f : Nat → R.Carrier} {n : Nat}
    (h : ∀ k, k < n → f k = R.zero) : rFinSum R f n = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n), R.zero_add]

private theorem rFinSum_add (f g : Nat → R.Carrier) (n : Nat) :
    rFinSum R (fun k => R.add (f k) (g k)) n = R.add (rFinSum R f n) (rFinSum R g n) := by
  induction n with
  | zero => simp [rFinSum, R.zero_add]
  | succ n ih =>
    simp only [rFinSum, ih]
    rw [R.add_assoc, ← R.add_assoc (rFinSum R g n), R.add_comm (rFinSum R g n),
        R.add_assoc (f n), ← R.add_assoc]

private theorem rFinSum_mul_left (c : R.Carrier) (f : Nat → R.Carrier) (n : Nat) :
    R.mul c (rFinSum R f n) = rFinSum R (fun k => R.mul c (f k)) n := by
  induction n with
  | zero => exact rMul_zero R c
  | succ n ih => simp only [rFinSum, R.left_distrib, ih]

private theorem rFinSum_mul_right (f : Nat → R.Carrier) (c : R.Carrier) (n : Nat) :
    R.mul (rFinSum R f n) c = rFinSum R (fun k => R.mul (f k) c) n := by
  rw [R.mul_comm, rFinSum_mul_left]
  apply rFinSum_congr; intro k _; exact R.mul_comm c (f k)

private theorem rFinSum_comm (f : Nat → Nat → R.Carrier) (m n : Nat) :
    rFinSum R (fun i => rFinSum R (fun j => f i j) n) m =
    rFinSum R (fun j => rFinSum R (fun i => f i j) m) n := by
  induction m with
  | zero => symm; exact rFinSum_zero R (fun _ _ => rfl)
  | succ m ih => simp only [rFinSum, ih, ← rFinSum_add]

private theorem rFinSum_single (n k : Nat) (hk : k < n) (f : Nat → R.Carrier)
    (h : ∀ j, j < n → j ≠ k → f j = R.zero) : rFinSum R f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [rFinSum]
    by_cases hkn : k = n
    · subst hkn
      rw [rFinSum_zero R (fun j hj => h j (Nat.lt_succ_of_lt hj) (by omega)), R.zero_add]
    · have hk' : k < n := by omega
      rw [ih hk' (fun j hj hjk => h j (Nat.lt_succ_of_lt hj) hjk),
          h n (Nat.lt_succ_self n) (fun h' => hkn h'.symm), rAdd_zero]

private def rPow (x : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul x (rPow x n)

private theorem rPow_add (x : R.Carrier) (m n : Nat) :
    rPow R x (m + n) = R.mul (rPow R x m) (rPow R x n) := by
  induction m with
  | zero => rw [Nat.zero_add, rPow, R.one_mul]
  | succ m ih => rw [Nat.succ_add, rPow, rPow, ih, R.mul_assoc]

end RingAux

-- CommRel ↔ FullCommRel, Universal Property, and Collapse

section CommAlgProofs

variable {R : CommRingObj.{u}} {I : Type u} (q : I → I → R.Carrier)

private theorem commRel_add_zero_right (x : FreeAlg R I) : CommRel q (fAdd x []) x := by
  unfold fAdd; rw [List.append_nil]; exact CommRel.refl x

private theorem commRel_add_assoc (x y z : FreeAlg R I) :
    CommRel q (fAdd (fAdd x y) z) (fAdd x (fAdd y z)) := by
  unfold fAdd; rw [List.append_assoc]; exact CommRel.refl _

private theorem commRel_scale_congr (r : R.Carrier) {x y : FreeAlg R I} (h : CommRel q x y) :
    CommRel q (fScale r x) (fScale r y) := by
  have hsc : ∀ z : FreeAlg R I, fMul [(r, [])] z = fScale r z := by
    intro z
    induction z with
    | nil => rfl
    | cons hd tl ih =>
      simp only [fMul, fScale, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                 List.map_cons, List.nil_append]
  rw [← hsc x, ← hsc y]
  exact CommRel.mul_congr (CommRel.refl _) h

private theorem commRel_sub_zero {x y : FreeAlg R I} (h : CommRel q x y) :
    CommRel q (fAdd x (fNeg y)) [] := by
  have h1 : CommRel q (fAdd x (fNeg y)) (fAdd y (fNeg y)) :=
    CommRel.add_congr h (CommRel.refl _)
  apply CommRel.trans h1
  clear h h1 x
  induction y with
  | nil => exact CommRel.refl []
  | cons p tl ih =>
    rcases p with ⟨r, w⟩
    change CommRel q (fAdd (fAdd [(r, w)] tl) (fAdd [(R.neg r, w)] (fNeg tl))) []
    have hrearr : CommRel q
        (fAdd (fAdd [(r, w)] tl) (fAdd [(R.neg r, w)] (fNeg tl)))
        (fAdd (fAdd [(r, w)] [(R.neg r, w)]) (fAdd tl (fNeg tl))) := by
      apply CommRel.trans (commRel_add_assoc q _ _ _)
      apply CommRel.trans (CommRel.add_congr (CommRel.refl _)
        (CommRel.trans (CommRel.symm (commRel_add_assoc q _ _ _))
          (CommRel.trans (CommRel.add_congr (CommRel.add_comm _ _) (CommRel.refl _))
            (commRel_add_assoc q _ _ _))))
      exact CommRel.symm (commRel_add_assoc q _ _ _)
    apply CommRel.trans hrearr
    have hpair : CommRel q (fAdd [(r, w)] [(R.neg r, w)]) [] := by
      apply CommRel.trans (CommRel.add_combine r (R.neg r) w)
      rw [rAdd_right_neg]
      exact CommRel.add_zero_term w
    exact CommRel.trans (CommRel.add_congr hpair ih) (CommRel.refl [])

private theorem commRel_of_sub_zero {x y : FreeAlg R I} (h : CommRel q (fAdd x (fNeg y)) []) :
    CommRel q x y := by
  have h1 : CommRel q (fAdd (fAdd x (fNeg y)) y) (fAdd [] y) :=
    CommRel.add_congr h (CommRel.refl y)
  have h2 : CommRel q (fAdd (fNeg y) y) [] :=
    CommRel.trans (CommRel.add_comm _ _) (commRel_sub_zero q (CommRel.refl y))
  have h3 : CommRel q x (fAdd (fAdd x (fNeg y)) y) := by
    apply CommRel.trans (CommRel.symm (commRel_add_zero_right q x))
    apply CommRel.trans (CommRel.add_congr (CommRel.refl x) (CommRel.symm h2))
    exact CommRel.symm (commRel_add_assoc q x (fNeg y) y)
  exact CommRel.trans h3 h1

private theorem commRel_word_swap1 (a : I) (v : List I) :
    CommRel q [(R.one, a :: v)] [(wordBraid1 q a v, v ++ [a])] := by
  induction v with
  | nil =>
    simp [wordBraid1]
    exact CommRel.refl _
  | cons b v ih =>
    -- [1, a :: b :: v] = [1, [a, b]] * [1, v] ~ [q a b, [b, a]] * [1, v] = [q a b, b :: a :: v]
    --                  = [q a b, [b]] * [1, a :: v] ~ [q a b, [b]] * [wordBraid1 q a v, v ++ [a]]
    have hgen : CommRel q [(R.one, [a, b])] [(q a b, [b, a])] := by
      have hg := CommRel.comm_gen (q := q) a b
      unfold fBraidedComm fGen fMul fNeg at hg
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.append_nil, List.cons_append, List.nil_append,
                 R.one_mul, wordBraid, wordBraid1, rMul_one] at hg
      exact commRel_of_sub_zero q hg
    have h1 : CommRel q [(R.one, a :: b :: v)] [(q a b, b :: a :: v)] := by
      have hm := CommRel.mul_congr hgen (CommRel.refl [(R.one, v)])
      unfold fMul at hm
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.append_nil, List.cons_append, List.nil_append, rMul_one] at hm
      exact hm
    have h2 : CommRel q [(q a b, b :: a :: v)] [(R.mul (q a b) (wordBraid1 q a v), b :: (v ++ [a]))] := by
      have hm := CommRel.mul_congr (CommRel.refl [(q a b, [b])]) ih
      unfold fMul at hm
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.append_nil, List.cons_append, List.nil_append, rMul_one] at hm
      exact hm
    exact CommRel.trans h1 h2

private theorem commRel_word_swap (u v : List I) :
    CommRel q [(R.one, u ++ v)] [(wordBraid q u v, v ++ u)] := by
  induction u with
  | nil =>
    simp [wordBraid]
    exact CommRel.refl _
  | cons a u ih =>
    -- [1, a :: (u ++ v)] = [1, [a]] * [1, u ++ v] ~ [1, [a]] * [wordBraid q u v, v ++ u]
    --                    = [wordBraid q u v, a :: (v ++ u)]
    --                    = [wordBraid q u v, a :: v] * [1, u]
    --                    ~ [wordBraid q u v, []] * [wordBraid1 q a v, v ++ [a]] * [1, u]
    have h1 : CommRel q [(R.one, a :: (u ++ v))] [(wordBraid q u v, a :: (v ++ u))] := by
      have hm := CommRel.mul_congr (CommRel.refl [(R.one, [a])]) ih
      unfold fMul at hm
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.append_nil, List.cons_append, List.nil_append, R.one_mul] at hm
      exact hm
    have h2 : CommRel q [(wordBraid q u v, a :: (v ++ u))]
        [(R.mul (wordBraid1 q a v) (wordBraid q u v), v ++ (a :: u))] := by
      have hsc := commRel_scale_congr q (wordBraid q u v) (commRel_word_swap1 q a v)
      have hm := CommRel.mul_congr hsc (CommRel.refl [(R.one, u)])
      unfold fScale fMul at hm
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.append_nil, List.cons_append, List.nil_append,
                 rMul_one, List.append_assoc] at hm
      rw [R.mul_comm (wordBraid q u v) (wordBraid1 q a v)] at hm
      exact hm
    exact CommRel.trans h1 h2

private theorem commRel_braidedComm_zero (x y : FreeAlg R I) :
    CommRel q (fBraidedComm q x y) [] := by
  apply commRel_sub_zero
  induction x with
  | nil => exact CommRel.refl []
  | cons p xs ihx =>
    rcases p with ⟨r, u⟩
    change CommRel q
      (fAdd (y.map (fun t => (R.mul r t.1, u ++ t.2))) (fMul xs y))
      (fAdd (y.map (fun t => (R.mul (R.mul r t.1) (wordBraid q u t.2), t.2 ++ u)))
        (xs.flatMap (fun p => y.map (fun t => (R.mul (R.mul p.1 t.1) (wordBraid q p.2 t.2), t.2 ++ p.2)))))
    apply CommRel.add_congr _ ihx
    clear ihx xs
    induction y with
    | nil => exact CommRel.refl []
    | cons t ys ihy =>
      rcases t with ⟨s, v⟩
      change CommRel q
        (fAdd [(R.mul r s, u ++ v)] (ys.map (fun t => (R.mul r t.1, u ++ t.2))))
        (fAdd [(R.mul (R.mul r s) (wordBraid q u v), v ++ u)]
          (ys.map (fun t => (R.mul (R.mul r t.1) (wordBraid q u t.2), t.2 ++ u))))
      apply CommRel.add_congr _ ihy
      have hsc := commRel_scale_congr q (R.mul r s) (commRel_word_swap q u v)
      unfold fScale at hsc
      simp only [List.map_cons, List.map_nil, rMul_one] at hsc
      exact hsc

private theorem commRel_iff_fullCommRel (x y : FreeAlg R I) :
    CommRel q x y ↔ FullCommRel q x y := by
  constructor
  · intro h
    induction h with
    | refl x => exact FullCommRel.refl x
    | symm _ ih => exact FullCommRel.symm ih
    | trans _ _ ih1 ih2 => exact FullCommRel.trans ih1 ih2
    | add_congr _ _ ih1 ih2 => exact FullCommRel.add_congr ih1 ih2
    | mul_congr _ _ ih1 ih2 => exact FullCommRel.mul_congr ih1 ih2
    | add_comm x y => exact FullCommRel.add_comm x y
    | add_zero_term w => exact FullCommRel.add_zero_term w
    | add_combine r s w => exact FullCommRel.add_combine r s w
    | comm_gen i j => exact FullCommRel.comm_all (fGen i) (fGen j)
  · intro h
    induction h with
    | refl x => exact CommRel.refl x
    | symm _ ih => exact CommRel.symm ih
    | trans _ _ ih1 ih2 => exact CommRel.trans ih1 ih2
    | add_congr _ _ ih1 ih2 => exact CommRel.add_congr ih1 ih2
    | mul_congr _ _ ih1 ih2 => exact CommRel.mul_congr ih1 ih2
    | add_comm x y => exact CommRel.add_comm x y
    | add_zero_term w => exact CommRel.add_zero_term w
    | add_combine r s w => exact CommRel.add_combine r s w
    | comm_all x y => exact commRel_braidedComm_zero q x y

-- Universal Property

private theorem evalWord_append {A : RAlg R} (f : I → A.Carrier) (u v : List I) :
    evalWord f (u ++ v) = A.mul (evalWord f u) (evalWord f v) := by
  induction u with
  | nil => simp [evalWord, A.one_mul]
  | cons a u ih => simp [evalWord, ih, A.mul_assoc]

private theorem evalFree_fAdd {A : RAlg R} (f : I → A.Carrier) (x y : FreeAlg R I) :
    evalFree f (fAdd x y) = A.add (evalFree f x) (evalFree f y) := by
  induction x with
  | nil => simp [fAdd, evalFree, A.zero_add]
  | cons p xs ih =>
    rcases p with ⟨r, w⟩
    simp only [fAdd, List.cons_append, evalFree]
    change A.add (A.smul r (evalWord f w)) (evalFree f (fAdd xs y)) = _
    rw [ih, A.add_assoc]

private theorem evalFree_fMul {A : RAlg R} (f : I → A.Carrier) (x y : FreeAlg R I) :
    evalFree f (fMul x y) = A.mul (evalFree f x) (evalFree f y) := by
  have hzero_mul : ∀ a : A.Carrier, A.mul A.zero a = A.zero := by
    intro a
    calc A.mul A.zero a = A.mul (A.smul R.zero A.one) a := by rw [A.zero_smul]
      _ = A.smul R.zero (A.mul A.one a) := A.smul_mul_left R.zero A.one a
      _ = A.zero := A.zero_smul _
  have hmul_zero : ∀ a : A.Carrier, A.mul a A.zero = A.zero := by
    intro a
    calc A.mul a A.zero = A.mul a (A.smul R.zero A.one) := by rw [A.zero_smul]
      _ = A.smul R.zero (A.mul a A.one) := A.smul_mul_right R.zero a A.one
      _ = A.zero := A.zero_smul _
  induction x with
  | nil => simp [fMul, evalFree, hzero_mul]
  | cons p xs ihx =>
    rcases p with ⟨r, u⟩
    simp only [fMul, List.flatMap_cons]
    change evalFree f (fAdd (y.map (fun t => (R.mul r t.1, u ++ t.2))) (fMul xs y)) = _
    rw [evalFree_fAdd, ihx]
    simp only [evalFree, A.right_distrib]
    congr 1
    clear ihx
    induction y with
    | nil => simp [evalFree, hmul_zero]
    | cons t ys ihy =>
      rcases t with ⟨s, v⟩
      simp only [List.map_cons, evalFree, evalWord_append, A.left_distrib]
      rw [ihy]
      congr 1
      rw [A.smul_mul_left, A.smul_mul_right, A.mul_smul]

private theorem evalFree_resp_commRel {A : RAlg R} (f : I → A.Carrier)
    (hf : ∀ i j, A.mul (f i) (f j) = A.smul (q i j) (A.mul (f j) (f i))) :
    ∀ x y, CommRel q x y → evalFree f x = evalFree f y := by
  have hadd_zero : ∀ a : A.Carrier, A.add a A.zero = a := fun a => by
    rw [A.add_comm, A.zero_add]
  have hadd_right_neg : ∀ a : A.Carrier, A.add a (A.neg a) = A.zero := fun a => by
    rw [A.add_comm, A.add_left_neg]
  have hneg_smul : ∀ (r : R.Carrier) (a : A.Carrier), A.smul (R.neg r) a = A.neg (A.smul r a) := by
    intro r a
    have h1 : A.add (A.smul (R.neg r) a) (A.smul r a) = A.zero := by
      rw [← A.add_smul, R.add_left_neg, A.zero_smul]
    have h2 := congrArg (fun z => A.add z (A.neg (A.smul r a))) h1
    rw [A.add_assoc, hadd_right_neg, hadd_zero, A.zero_add] at h2
    exact h2
  intro x y h
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 => rw [evalFree_fAdd, evalFree_fAdd, ih1, ih2]
  | mul_congr _ _ ih1 ih2 => rw [evalFree_fMul, evalFree_fMul, ih1, ih2]
  | add_comm x y => rw [evalFree_fAdd, evalFree_fAdd, A.add_comm]
  | add_zero_term w => simp [evalFree, A.zero_smul, A.zero_add]
  | add_combine r s w =>
    simp only [evalFree, hadd_zero, A.add_smul]
  | comm_gen i j =>
    unfold fBraidedComm fGen fMul fNeg
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.append_nil, List.cons_append, List.nil_append,
               R.one_mul, wordBraid, wordBraid1, rMul_one, fAdd, evalFree,
               evalWord, A.mul_one, A.one_smul, hadd_zero]
    rw [hf i j, hneg_smul, hadd_right_neg]

private theorem evalFree_unique {A : RAlg R} (f : I → A.Carrier)
    (g : FreeAlg R I → A.Carrier)
    (hg0 : g [] = A.zero)
    (hg1 : g [(R.one, [])] = A.one)
    (hgAdd : ∀ x y, g (fAdd x y) = A.add (g x) (g y))
    (hgScale : ∀ r x, g (fScale r x) = A.smul r (g x))
    (hgMul : ∀ x y, g (fMul x y) = A.mul (g x) (g y))
    (hgGen : ∀ i, g (fGen i) = f i) :
    ∀ x, g x = evalFree f x := by
  have hword : ∀ w : List I, g [(R.one, w)] = evalWord f w := by
    intro w
    induction w with
    | nil => exact hg1
    | cons i w ih =>
      have hm : fMul (fGen i) [(R.one, w)] = [(R.one, i :: w)] := by
        simp [fMul, fGen, R.one_mul]
      rw [← hm, hgMul, hgGen, ih]; rfl
  intro x
  induction x with
  | nil => exact hg0
  | cons p xs ih =>
    rcases p with ⟨r, w⟩
    have hcons : (r, w) :: xs = fAdd (fScale r [(R.one, w)]) xs := by
      simp [fAdd, fScale, rMul_one]
    calc g ((r, w) :: xs)
        = g (fAdd (fScale r [(R.one, w)]) xs) := congrArg g hcons
      _ = A.add (A.smul r (evalWord f w)) (evalFree f xs) := by rw [hgAdd, hgScale, hword, ih]
      _ = evalFree f ((r, w) :: xs) := rfl

private theorem commRel_collapse (i j : I) :
    CommRel q
      (fScale (R.add R.one (R.neg (R.mul (q i j) (q j i))))
        (fMul (fGen i) (fGen j))) [] := by
  have h1 : CommRel q [(R.one, [i, j])] [(q i j, [j, i])] := by
    have hg := CommRel.comm_gen (q := q) i j
    unfold fBraidedComm fGen fMul fNeg at hg
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.append_nil, List.cons_append, List.nil_append,
               R.one_mul, wordBraid, wordBraid1, rMul_one] at hg
    exact commRel_of_sub_zero q hg
  have h2 : CommRel q [(R.one, [j, i])] [(q j i, [i, j])] := by
    have hg := CommRel.comm_gen (q := q) j i
    unfold fBraidedComm fGen fMul fNeg at hg
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.append_nil, List.cons_append, List.nil_append,
               R.one_mul, wordBraid, wordBraid1, rMul_one] at hg
    exact commRel_of_sub_zero q hg
  have h3 : CommRel q [(q i j, [j, i])] [(R.mul (q i j) (q j i), [i, j])] := by
    have hsc := commRel_scale_congr q (q i j) h2
    unfold fScale at hsc
    simp only [List.map_cons, List.map_nil, rMul_one] at hsc
    exact hsc
  have h4 := commRel_sub_zero q (CommRel.trans h1 h3)
  have h5 : CommRel q
      [(R.add R.one (R.neg (R.mul (q i j) (q j i))), [i, j])]
      (fAdd [(R.one, [i, j])] (fNeg [(R.mul (q i j) (q j i), [i, j])])) :=
    CommRel.symm (CommRel.add_combine R.one (R.neg (R.mul (q i j) (q j i))) [i, j])
  have hscale : fScale (R.add R.one (R.neg (R.mul (q i j) (q j i)))) (fMul (fGen i) (fGen j)) =
      [(R.add R.one (R.neg (R.mul (q i j) (q j i))), [i, j])] := by
    simp [fScale, fMul, fGen, rMul_one]
  rw [hscale]
  exact CommRel.trans h5 h4

end CommAlgProofs

-- Quantum Plane Non-Collapse via Formal Quantum Power Series R_q[[x, y]]

section QuantumPlane

variable (R : CommRingObj.{u}) (q₀ q₀Inv : R.Carrier)

private def qpMul (f g : Nat → Nat → R.Carrier) : Nat → Nat → R.Carrier :=
  fun a b =>
    rFinSum R (fun i =>
      rFinSum R (fun j =>
        R.mul (rPow R q₀Inv (j * (a - i))) (R.mul (f i j) (g (a - i) (b - j))))
        (b + 1)) (a + 1)

private theorem qpMul_assoc (f g h : Nat → Nat → R.Carrier) :
    qpMul R q₀Inv (qpMul R q₀Inv f g) h = qpMul R q₀Inv f (qpMul R q₀Inv g h) := by
  funext a b
  unfold qpMul
  -- Expand LHS: ∑_{i≤a} ∑_{j≤b} ∑_{u≤i} ∑_{v≤j} q₀Inv^{j(a-i) + v(i-u)} f(u,v) g(i-u,j-v) h(a-i,b-j)
  -- Expand RHS: ∑_{u≤a} ∑_{v≤b} ∑_{s≤a-u} ∑_{t≤b-v} q₀Inv^{v(a-u) + t(a-u-s)} f(u,v) g(s,t) h(a-u-s,b-v-t)
  -- Both equal ∑_{u≤a} ∑_{v≤b} ∑_{i≤a} ∑_{j≤b} (if u ≤ i ∧ v ≤ j then q₀Inv^{v(a-u) + (j-v)(a-i)} f(u,v) g(i-u,j-v) h(a-i,b-j) else 0)
  let term (u v i j : Nat) : R.Carrier :=
    if u ≤ i ∧ v ≤ j then
      R.mul (rPow R q₀Inv (v * (a - u) + (j - v) * (a - i)))
        (R.mul (f u v) (R.mul (g (i - u) (j - v)) (h (a - i) (b - j))))
    else R.zero
  have hLHS : rFinSum R (fun i => rFinSum R (fun j =>
      R.mul (rPow R q₀Inv (j * (a - i)))
        (R.mul (rFinSum R (fun u => rFinSum R (fun v =>
          R.mul (rPow R q₀Inv (v * (i - u))) (R.mul (f u v) (g (i - u) (j - v)))) (j + 1)) (i + 1))
          (h (a - i) (b - j)))) (b + 1)) (a + 1) =
      rFinSum R (fun i => rFinSum R (fun j =>
        rFinSum R (fun u => rFinSum R (fun v => term u v i j) (b + 1)) (a + 1)) (b + 1)) (a + 1) := by
    apply rFinSum_congr; intro i hi
    apply rFinSum_congr; intro j hj
    rw [rFinSum_mul_right, rFinSum_mul_left]
    -- Extend u from (i + 1) to (a + 1)
    have hExtU : ∀ (F : Nat → R.Carrier),
        rFinSum R F (i + 1) = rFinSum R (fun u => if u ≤ i then F u else R.zero) (a + 1) := by
      intro F
      have hsplit : a + 1 = (i + 1) + (a - i) := by omega
      have hfin : ∀ (p r : Nat) (G : Nat → R.Carrier),
          rFinSum R G (p + r) = R.add (rFinSum R G p) (rFinSum R (fun k => G (p + k)) r) := by
        intro p r G
        induction r with
        | zero => simp [rFinSum, rAdd_zero]
        | succ r ih => rw [← Nat.add_assoc]; simp only [rFinSum, ih, R.add_assoc]
      rw [hsplit, hfin (i + 1) (a - i)]
      have h2 : rFinSum R (fun k => if i + 1 + k ≤ i then F (i + 1 + k) else R.zero) (a - i) = R.zero := by
        apply rFinSum_zero; intro k _; exact if_neg (by omega)
      rw [h2, rAdd_zero]
      apply rFinSum_congr; intro u hu; exact (if_pos (by omega)).symm
    rw [hExtU]
    apply rFinSum_congr; intro u hu
    by_cases hui : u ≤ i
    · rw [if_pos hui, rFinSum_mul_right, rFinSum_mul_left]
      have hExtV : ∀ (G : Nat → R.Carrier),
          rFinSum R G (j + 1) = rFinSum R (fun v => if v ≤ j then G v else R.zero) (b + 1) := by
        intro G
        have hsplit : b + 1 = (j + 1) + (b - j) := by omega
        have hfin : ∀ (p r : Nat) (H : Nat → R.Carrier),
            rFinSum R H (p + r) = R.add (rFinSum R H p) (rFinSum R (fun k => H (p + k)) r) := by
          intro p r H
          induction r with
          | zero => simp [rFinSum, rAdd_zero]
          | succ r ih => rw [← Nat.add_assoc]; simp only [rFinSum, ih, R.add_assoc]
        rw [hsplit, hfin (j + 1) (b - j)]
        have h2 : rFinSum R (fun k => if j + 1 + k ≤ j then G (j + 1 + k) else R.zero) (b - j) = R.zero := by
          apply rFinSum_zero; intro k _; exact if_neg (by omega)
        rw [h2, rAdd_zero]
        apply rFinSum_congr; intro v hv; exact (if_pos (by omega)).symm
      rw [hExtV]
      apply rFinSum_congr; intro v hv
      by_cases hvj : v ≤ j
      · simp only [term, if_pos hvj, if_pos (And.intro hui hvj)]
        have hexp : j * (a - i) + v * (i - u) = v * (a - u) + (j - v) * (a - i) := by
          have h1 : j * (a - i) = v * (a - i) + (j - v) * (a - i) := by
            have hj1 : j = v + (j - v) := by omega
            calc j * (a - i) = (v + (j - v)) * (a - i) := congrArg (· * (a - i)) hj1
              _ = v * (a - i) + (j - v) * (a - i) := Nat.add_mul v (j - v) (a - i)
          have h2 : v * (a - u) = v * (i - u) + v * (a - i) := by
            have ha1 : a - u = (i - u) + (a - i) := by omega
            calc v * (a - u) = v * ((i - u) + (a - i)) := congrArg (v * ·) ha1
              _ = v * (i - u) + v * (a - i) := Nat.mul_add v (i - u) (a - i)
          omega
        rw [← R.mul_assoc (rPow R q₀Inv (j * (a - i))),
            ← R.mul_assoc (rPow R q₀Inv (j * (a - i))),
            ← rPow_add, hexp, R.mul_assoc, R.mul_assoc]
      · simp only [term, if_neg hvj, if_neg (fun (hc : u ≤ i ∧ v ≤ j) => hvj hc.2)]
    · rw [if_neg hui]; symm; apply rFinSum_zero; intro v _
      simp only [term, if_neg (fun (hc : u ≤ i ∧ v ≤ j) => hui hc.1)]
  have hRHS : rFinSum R (fun u => rFinSum R (fun v =>
      R.mul (rPow R q₀Inv (v * (a - u)))
        (R.mul (f u v) (rFinSum R (fun s => rFinSum R (fun t =>
          R.mul (rPow R q₀Inv (t * (a - u - s)))
            (R.mul (g s t) (h (a - u - s) (b - v - t)))) (b - v + 1)) (a - u + 1)))) (b + 1)) (a + 1) =
      rFinSum R (fun u => rFinSum R (fun v =>
        rFinSum R (fun i => rFinSum R (fun j => term u v i j) (b + 1)) (a + 1)) (b + 1)) (a + 1) := by
    apply rFinSum_congr; intro u hu
    apply rFinSum_congr; intro v hv
    rw [rFinSum_mul_left, rFinSum_mul_left]
    -- Shift s ∈ 0..a-u to i = u + s ∈ u..a
    have hShiftU : ∀ (F : Nat → R.Carrier),
        rFinSum R F (a - u + 1) =
        rFinSum R (fun i => if u ≤ i then F (i - u) else R.zero) (a + 1) := by
      intro F
      have hsplit : a + 1 = u + (a - u + 1) := by omega
      have hfin : ∀ (p r : Nat) (G : Nat → R.Carrier),
          rFinSum R G (p + r) = R.add (rFinSum R G p) (rFinSum R (fun k => G (p + k)) r) := by
        intro p r G
        induction r with
        | zero => simp [rFinSum, rAdd_zero]
        | succ r ih => rw [← Nat.add_assoc]; simp only [rFinSum, ih, R.add_assoc]
      rw [hsplit, hfin u (a - u + 1)]
      have h1 : rFinSum R (fun i => if u ≤ i then F (i - u) else R.zero) u = R.zero := by
        apply rFinSum_zero; intro i hi; exact if_neg (by omega)
      rw [h1, R.zero_add]
      apply rFinSum_congr; intro s _
      have hs : u ≤ u + s := by omega
      have hsub : u + s - u = s := by omega
      simp [hs, hsub]
    rw [hShiftU]
    apply rFinSum_congr; intro i hi
    by_cases hui : u ≤ i
    · rw [if_pos hui, rFinSum_mul_left, rFinSum_mul_left]
      have hShiftV : ∀ (G : Nat → R.Carrier),
          rFinSum R G (b - v + 1) =
          rFinSum R (fun j => if v ≤ j then G (j - v) else R.zero) (b + 1) := by
        intro G
        have hsplit : b + 1 = v + (b - v + 1) := by omega
        have hfin : ∀ (p r : Nat) (H : Nat → R.Carrier),
            rFinSum R H (p + r) = R.add (rFinSum R H p) (rFinSum R (fun k => H (p + k)) r) := by
          intro p r H
          induction r with
          | zero => simp [rFinSum, rAdd_zero]
          | succ r ih => rw [← Nat.add_assoc]; simp only [rFinSum, ih, R.add_assoc]
        rw [hsplit, hfin v (b - v + 1)]
        have h1 : rFinSum R (fun j => if v ≤ j then G (j - v) else R.zero) v = R.zero := by
          apply rFinSum_zero; intro j hj; exact if_neg (by omega)
        rw [h1, R.zero_add]
        apply rFinSum_congr; intro t _
        have ht : v ≤ v + t := by omega
        have hsub : v + t - v = t := by omega
        simp [ht, hsub]
      rw [hShiftV]
      apply rFinSum_congr; intro j hj
      by_cases hvj : v ≤ j
      · simp only [term, if_pos hvj, if_pos (And.intro hui hvj)]
        have ha : a - u - (i - u) = a - i := by omega
        have hb : b - v - (j - v) = b - j := by omega
        rw [ha, hb, rPow_add, R.mul_assoc (rPow R q₀Inv (v * (a - u))),
            ← R.mul_assoc (f u v), R.mul_comm (f u v) (rPow R q₀Inv ((j - v) * (a - i))),
            R.mul_assoc (rPow R q₀Inv ((j - v) * (a - i))), ← R.mul_assoc]
      · simp only [term, if_neg hvj, if_neg (fun (hc : u ≤ i ∧ v ≤ j) => hvj hc.2)]
    · rw [if_neg hui]; symm; apply rFinSum_zero; intro j _
      simp only [term, if_neg (fun (hc : u ≤ i ∧ v ≤ j) => hui hc.1)]
  rw [hLHS, hRHS]
  -- Swap (i, j) and (u, v) using rFinSum_comm
  have h1 : rFinSum R (fun i => rFinSum R (fun j =>
      rFinSum R (fun u => rFinSum R (fun v => term u v i j) (b + 1)) (a + 1)) (b + 1)) (a + 1) =
      rFinSum R (fun i => rFinSum R (fun u =>
        rFinSum R (fun j => rFinSum R (fun v => term u v i j) (b + 1)) (b + 1)) (a + 1)) (a + 1) := by
    apply rFinSum_congr; intro i _
    exact rFinSum_comm R (fun j u => rFinSum R (fun v => term u v i j) (b + 1)) (b + 1) (a + 1)
  rw [h1, rFinSum_comm R (fun i u => rFinSum R (fun j => rFinSum R (fun v => term u v i j) (b + 1)) (b + 1))]
  apply rFinSum_congr; intro u _
  have h2 : rFinSum R (fun i => rFinSum R (fun j =>
      rFinSum R (fun v => term u v i j) (b + 1)) (b + 1)) (a + 1) =
      rFinSum R (fun i => rFinSum R (fun v =>
        rFinSum R (fun j => term u v i j) (b + 1)) (b + 1)) (a + 1) := by
    apply rFinSum_congr; intro i _
    exact rFinSum_comm R (fun j v => term u v i j) (b + 1) (b + 1)
  rw [h2, rFinSum_comm R (fun i v => rFinSum R (fun j => term u v i j) (b + 1))]

private def qPlaneAlg : RAlg R where
  Carrier := Nat → Nat → R.Carrier
  zero := fun _ _ => R.zero
  one := fun a b => if a = 0 ∧ b = 0 then R.one else R.zero
  add f g := fun a b => R.add (f a b) (g a b)
  neg f := fun a b => R.neg (f a b)
  smul r f := fun a b => R.mul r (f a b)
  mul := qpMul R q₀Inv
  add_assoc f g h := funext fun a => funext fun b => R.add_assoc _ _ _
  add_comm f g := funext fun a => funext fun b => R.add_comm _ _
  zero_add f := funext fun a => funext fun b => R.zero_add _
  add_left_neg f := funext fun a => funext fun b => R.add_left_neg _
  mul_assoc := qpMul_assoc R q₀Inv
  one_mul f := funext fun a => funext fun b => by
    unfold qpMul
    rw [rFinSum_single R (a + 1) 0 (by omega) _ (fun i _ hi =>
      rFinSum_zero R (fun j _ => by simp [hi, rZero_mul, rMul_zero]))]
    rw [rFinSum_single R (b + 1) 0 (by omega) _ (fun j _ hj => by
      simp [hj, rZero_mul, rMul_zero])]
    simp [rPow, R.one_mul]
  mul_one f := funext fun a => funext fun b => by
    unfold qpMul
    rw [rFinSum_single R (a + 1) a (by omega) _ (fun i hi hia =>
      rFinSum_zero R (fun j _ => by
        have h : a - i ≠ 0 := by omega
        simp [h, rMul_zero]))]
    rw [rFinSum_single R (b + 1) b (by omega) _ (fun j hj hjb => by
      have h : b - j ≠ 0 := by omega
      simp [h, rMul_zero])]
    simp [rPow, R.one_mul, rMul_one]
  left_distrib f g h := funext fun a => funext fun b => by
    unfold qpMul
    rw [← rFinSum_add]
    apply rFinSum_congr; intro i _
    rw [← rFinSum_add]
    apply rFinSum_congr; intro j _
    rw [R.left_distrib, R.left_distrib]
  right_distrib f g h := funext fun a => funext fun b => by
    unfold qpMul
    rw [← rFinSum_add]
    apply rFinSum_congr; intro i _
    rw [← rFinSum_add]
    apply rFinSum_congr; intro j _
    rw [rRight_distrib, R.left_distrib]
  smul_zero r := funext fun a => funext fun b => rMul_zero R r
  zero_smul f := funext fun a => funext fun b => rZero_mul R (f a b)
  one_smul f := funext fun a => funext fun b => R.one_mul (f a b)
  smul_add r f g := funext fun a => funext fun b => R.left_distrib r (f a b) (g a b)
  add_smul r s f := funext fun a => funext fun b => rRight_distrib R r s (f a b)
  mul_smul r s f := funext fun a => funext fun b => R.mul_assoc r s (f a b)
  smul_mul_left r f g := funext fun a => funext fun b => by
    unfold qpMul
    rw [rFinSum_mul_left]
    apply rFinSum_congr; intro i _
    rw [rFinSum_mul_left]
    apply rFinSum_congr; intro j _
    dsimp only
    rw [← R.mul_assoc (rPow R q₀Inv _), ← R.mul_assoc (rPow R q₀Inv _),
        R.mul_comm (rPow R q₀Inv _) r, R.mul_assoc r, R.mul_assoc r, R.mul_assoc (rPow R q₀Inv _)]
  smul_mul_right r f g := funext fun a => funext fun b => by
    unfold qpMul
    rw [rFinSum_mul_left]
    apply rFinSum_congr; intro i _
    rw [rFinSum_mul_left]
    apply rFinSum_congr; intro j _
    dsimp only
    rw [← R.mul_assoc (f i j) r, R.mul_comm (f i j) r, R.mul_assoc r,
        ← R.mul_assoc (rPow R q₀Inv _), R.mul_comm (rPow R q₀Inv _) r, R.mul_assoc r]

private theorem qPlane_noncollapse (h10 : R.one ≠ R.zero) (hq : R.mul q₀ q₀Inv = R.one) :
    let qPlane : ULift.{u} Bool → ULift.{u} Bool → R.Carrier := fun i j =>
      match i.down, j.down with
      | false, true => q₀
      | true, false => q₀Inv
      | _, _ => R.one
    ∀ a b a' b', CommRel qPlane (qPlaneMonomial R a b) (qPlaneMonomial R a' b') →
      a = a' ∧ b = b' := by
  intro qPlane a b a' b' hrel
  let A := qPlaneAlg R q₀Inv
  let gen : ULift.{u} Bool → A.Carrier := fun i a b =>
    if i.down then (if a = 0 ∧ b = 1 then R.one else R.zero)
    else (if a = 1 ∧ b = 0 then R.one else R.zero)
  have hgen_comm : ∀ i j, A.mul (gen i) (gen j) = A.smul (qPlane i j) (A.mul (gen j) (gen i)) := by
    intro i j
    rcases i with ⟨bi⟩; rcases j with ⟨bj⟩
    cases bi <;> cases bj
    · -- false, false
      funext u v; dsimp only [qPlane, A, qPlaneAlg]; rw [R.one_mul]
    · -- false, true: X * Y = q₀ * (Y * X)
      funext u v
      dsimp only [qPlane, A, qPlaneAlg, qpMul, gen]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have hXY : rFinSum R (fun i => rFinSum R (fun j =>
          R.mul (rPow R q₀Inv (j * (u - i)))
            (R.mul (if i = 1 ∧ j = 0 then R.one else R.zero)
                   (if u - i = 0 ∧ v - j = 1 then R.one else R.zero))) (v + 1)) (u + 1) =
          if u = 1 ∧ v = 1 then R.one else R.zero := by
        by_cases huv : u = 1 ∧ v = 1
        · rcases huv with ⟨rfl, rfl⟩
          rw [rFinSum_single R 2 1 (by omega) _ (fun i _ hi =>
            rFinSum_zero R (fun j _ => by simp [hi, rZero_mul, rMul_zero]))]
          rw [rFinSum_single R 2 0 (by omega) _ (fun j _ hj => by simp [hj, rZero_mul, rMul_zero])]
          simp [rPow, R.one_mul]
        · rw [if_neg huv]
          apply rFinSum_zero; intro i hi
          apply rFinSum_zero; intro j hj
          by_cases h1 : i = 1 ∧ j = 0
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (u - 1 = 0 ∧ v - 0 = 1) := by omega
            rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
          · simp [h1, rZero_mul, rMul_zero]
      have hYX : rFinSum R (fun i => rFinSum R (fun j =>
          R.mul (rPow R q₀Inv (j * (u - i)))
            (R.mul (if i = 0 ∧ j = 1 then R.one else R.zero)
                   (if u - i = 1 ∧ v - j = 0 then R.one else R.zero))) (v + 1)) (u + 1) =
          if u = 1 ∧ v = 1 then q₀Inv else R.zero := by
        by_cases huv : u = 1 ∧ v = 1
        · rcases huv with ⟨rfl, rfl⟩
          rw [rFinSum_single R 2 0 (by omega) _ (fun i _ hi =>
            rFinSum_zero R (fun j _ => by simp [hi, rZero_mul, rMul_zero]))]
          rw [rFinSum_single R 2 1 (by omega) _ (fun j _ hj => by simp [hj, rZero_mul, rMul_zero])]
          simp [rPow, R.one_mul, rMul_one]
        · rw [if_neg huv]
          apply rFinSum_zero; intro i hi
          apply rFinSum_zero; intro j hj
          by_cases h1 : i = 0 ∧ j = 1
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (u - 0 = 1 ∧ v - 1 = 0) := by omega
            rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
          · simp [h1, rZero_mul, rMul_zero]
      rw [hXY, hYX]
      by_cases huv : u = 1 ∧ v = 1
      · rw [if_pos huv, if_pos huv, hq]
      · rw [if_neg huv, if_neg huv, rMul_zero]
    · -- true, false: Y * X = q₀Inv * (X * Y)
      funext u v
      dsimp only [qPlane, A, qPlaneAlg, qpMul, gen]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      have hXY : rFinSum R (fun i => rFinSum R (fun j =>
          R.mul (rPow R q₀Inv (j * (u - i)))
            (R.mul (if i = 1 ∧ j = 0 then R.one else R.zero)
                   (if u - i = 0 ∧ v - j = 1 then R.one else R.zero))) (v + 1)) (u + 1) =
          if u = 1 ∧ v = 1 then R.one else R.zero := by
        by_cases huv : u = 1 ∧ v = 1
        · rcases huv with ⟨rfl, rfl⟩
          rw [rFinSum_single R 2 1 (by omega) _ (fun i _ hi =>
            rFinSum_zero R (fun j _ => by simp [hi, rZero_mul, rMul_zero]))]
          rw [rFinSum_single R 2 0 (by omega) _ (fun j _ hj => by simp [hj, rZero_mul, rMul_zero])]
          simp [rPow, R.one_mul]
        · rw [if_neg huv]
          apply rFinSum_zero; intro i hi
          apply rFinSum_zero; intro j hj
          by_cases h1 : i = 1 ∧ j = 0
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (u - 1 = 0 ∧ v - 0 = 1) := by omega
            rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
          · simp [h1, rZero_mul, rMul_zero]
      have hYX : rFinSum R (fun i => rFinSum R (fun j =>
          R.mul (rPow R q₀Inv (j * (u - i)))
            (R.mul (if i = 0 ∧ j = 1 then R.one else R.zero)
                   (if u - i = 1 ∧ v - j = 0 then R.one else R.zero))) (v + 1)) (u + 1) =
          if u = 1 ∧ v = 1 then q₀Inv else R.zero := by
        by_cases huv : u = 1 ∧ v = 1
        · rcases huv with ⟨rfl, rfl⟩
          rw [rFinSum_single R 2 0 (by omega) _ (fun i _ hi =>
            rFinSum_zero R (fun j _ => by simp [hi, rZero_mul, rMul_zero]))]
          rw [rFinSum_single R 2 1 (by omega) _ (fun j _ hj => by simp [hj, rZero_mul, rMul_zero])]
          simp [rPow, R.one_mul, rMul_one]
        · rw [if_neg huv]
          apply rFinSum_zero; intro i hi
          apply rFinSum_zero; intro j hj
          by_cases h1 : i = 0 ∧ j = 1
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (u - 0 = 1 ∧ v - 1 = 0) := by omega
            rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
          · simp [h1, rZero_mul, rMul_zero]
      rw [hXY, hYX]
      by_cases huv : u = 1 ∧ v = 1
      · rw [if_pos huv, if_pos huv, rMul_one]
      · rw [if_neg huv, if_neg huv, rMul_zero]
    · -- true, true
      funext u v; dsimp only [qPlane, A, qPlaneAlg]; rw [R.one_mul]
  -- Evaluate `qPlaneMonomial R m n` in `A`: it is the indicator at `(m, n)`!
  have heval_mon : ∀ m n u v,
      evalFree (A := A) gen (qPlaneMonomial R m n) u v =
        if u = m ∧ v = n then R.one else R.zero := by
    intro m n
    have hX : ∀ k u v, evalWord (A := A) gen (List.replicate k (ULift.up false)) u v =
        if u = k ∧ v = 0 then R.one else R.zero := by
      intro k
      induction k with
      | zero => intro u v; rfl
      | succ k ih =>
        intro u v
        simp only [List.replicate_succ, evalWord]
        change qpMul R q₀Inv (gen (ULift.up false))
          (evalWord (A := A) gen (List.replicate k (ULift.up false))) u v = _
        unfold qpMul
        by_cases huv : u = k + 1 ∧ v = 0
        · rcases huv with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          rw [rFinSum_single R (k + 2) 1 (by omega) _ (fun i _ hi =>
            rFinSum_zero R (fun j _ => by simp [gen, hi, rZero_mul, rMul_zero]))]
          simp only [rFinSum, R.zero_add, gen, ih]
          have hsub : k + 1 - 1 = k := by omega
          simp [hsub, rPow, R.one_mul]
        · rw [if_neg huv]
          apply rFinSum_zero; intro i hi
          apply rFinSum_zero; intro j hj
          simp only [gen, ih, Bool.false_eq_true, ite_false]
          by_cases h1 : i = 1 ∧ j = 0
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (u - 1 = k ∧ v - 0 = 0) := by omega
            rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
          · simp [h1, rZero_mul, rMul_zero]
    have hY : ∀ k u v, evalWord (A := A) gen (List.replicate k (ULift.up true)) u v =
        if u = 0 ∧ v = k then R.one else R.zero := by
      intro k
      induction k with
      | zero => intro u v; rfl
      | succ k ih =>
        intro u v
        simp only [List.replicate_succ, evalWord]
        change qpMul R q₀Inv (gen (ULift.up true))
          (evalWord (A := A) gen (List.replicate k (ULift.up true))) u v = _
        unfold qpMul
        by_cases huv : u = 0 ∧ v = k + 1
        · rcases huv with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩]
          rw [rFinSum_single R 1 0 (by omega) _ (fun i hi h0 => absurd (by omega : i = 0) h0)]
          rw [rFinSum_single R (k + 2) 1 (by omega) _ (fun j _ hj => by
            simp [gen, hj, rZero_mul, rMul_zero])]
          simp only [gen, ih]
          have hsub : k + 1 - 1 = k := by omega
          simp [hsub, rPow, R.one_mul]
        · rw [if_neg huv]
          apply rFinSum_zero; intro i hi
          apply rFinSum_zero; intro j hj
          simp only [gen, ih, ite_true]
          by_cases h1 : i = 0 ∧ j = 1
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (u - 0 = 0 ∧ v - 1 = k) := by omega
            rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
          · simp [h1, rZero_mul, rMul_zero]
    intro u v
    unfold qPlaneMonomial
    simp only [evalFree, evalWord_append]
    change R.add (R.mul R.one (qpMul R q₀Inv
        (evalWord (A := A) gen (List.replicate m (ULift.up false)))
        (evalWord (A := A) gen (List.replicate n (ULift.up true))) u v)) R.zero = _
    rw [rAdd_zero, R.one_mul]
    unfold qpMul
    by_cases huv : u = m ∧ v = n
    · rcases huv with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      rw [rFinSum_single R (u + 1) u (by omega) _ (fun i hi hiu =>
        rFinSum_zero R (fun j _ => by simp [hX, hiu, rZero_mul, rMul_zero]))]
      rw [rFinSum_single R (v + 1) 0 (by omega) _ (fun j _ hj => by
        simp [hX, hj, rZero_mul, rMul_zero])]
      simp [hX, hY, rPow, R.one_mul]
    · rw [if_neg huv]
      apply rFinSum_zero; intro i hi
      apply rFinSum_zero; intro j hj
      rw [hX, hY]
      by_cases h1 : i = m ∧ j = 0
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬ (u - i = 0 ∧ v - 0 = n) := by omega
        rw [if_pos ⟨rfl, rfl⟩, if_neg h2, rMul_zero, rMul_zero]
      · simp [h1, rZero_mul, rMul_zero]
  have heq := evalFree_resp_commRel qPlane gen hgen_comm _ _ hrel
  have hat := congrFun (congrFun heq a) b
  rw [heval_mon a b a b, heval_mon a' b' a b, if_pos ⟨rfl, rfl⟩] at hat
  by_cases hab : a = a' ∧ b = b'
  · exact hab
  · rw [if_neg hab] at hat
    exact absurd hat h10

end QuantumPlane

end Part3

end OMA.P_mo_347604

-- ============================================================================
-- Section 6: Final Assembly
-- ============================================================================

open OMA.S_mo_347604 OMA.P_mo_347604 in
theorem OMA.solution : type_of% @OMA.S_mo_347604.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C M hinv
    exact involutive_braided_lie M hinv
  · exact ⟨non_symm_general, non_symm_witness⟩
  · intro R
    refine ⟨?_, ?_⟩
    · intro I q
      refine ⟨commRel_iff_fullCommRel q, ?_, commRel_collapse q⟩
      intro A f hf
      refine ⟨evalFree_resp_commRel q f hf, ?_⟩
      intro g _ hg0 hg1 hgAdd hgScale hgMul hgGen
      exact evalFree_unique f g hg0 hg1 hgAdd hgScale hgMul hgGen
    · intro h10 q₀ q₀Inv hq
      exact qPlane_noncollapse R q₀ q₀Inv h10 hq
  · intro C X
    exact quantumSym3_factorizations C X
