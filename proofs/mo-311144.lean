import OMAStatements.S_mo_311144

open OMA.S_mo_311144

namespace OMA.P_mo_311144

/-! ### Basic AbGrp and AbHom algebra -/

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_neg_cancel (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h1 := A.neg_add_cancel (A.neg a)
  have h2 := congrArg (fun u => A.add u a) h1
  rw [A.add_assoc, A.neg_add_cancel, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a, A.add_comm (A.neg b) a,
        A.add_assoc a (A.neg b) b, A.neg_add_cancel, ab_add_zero, A.neg_add_cancel]
  have h2 := congrArg (fun u => A.add u (A.neg (A.add a b))) h1
  rw [A.add_assoc, ab_add_neg_cancel, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_sub_eq_zero_iff (A : AbGrp) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun u => A.add u b) h
    rw [A.add_assoc, A.neg_add_cancel, ab_add_zero, A.zero_add] at h2
    exact h2
  · rintro rfl
    exact ab_add_neg_cancel A a

private theorem ab_add_four (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, A.add_assoc]
  congr 1
  rw [← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d]

private theorem hom_ext {A B : AbGrp} {f g : AbHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  congr 1
  funext a
  exact h a

private theorem hom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero :=
  (kerSubgrp f).zero.2

private theorem hom_map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h1 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.neg_add_cancel, hom_map_zero]
  have h2 := congrArg (fun u => B.add u (B.neg (f.toFun a))) h1
  rw [B.add_assoc, ab_add_neg_cancel, ab_add_zero, B.zero_add] at h2
  exact h2

private theorem hom_inj_of_trivial_ker {A B : AbGrp} (f : AbHom A B)
    (hker : ∀ a, f.toFun a = B.zero → a = A.zero) :
    ∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → a₁ = a₂ := by
  intro a₁ a₂ h
  have hsub : f.toFun (A.add a₁ (A.neg a₂)) = B.zero := by
    rw [f.map_add, hom_map_neg, h, ab_add_neg_cancel]
  exact (ab_sub_eq_zero_iff A a₁ a₂).mp (hker _ hsub)

private def biproductFst (A B : AbGrp) : AbHom (biproduct A B) A where
  toFun x := x.1
  map_add _ _ := rfl

private def biproductSnd (A B : AbGrp) : AbHom (biproduct A B) B where
  toFun x := x.2
  map_add _ _ := rfl

private def biproductDiag (A : AbGrp) : AbHom A (biproduct A A) where
  toFun a := (a, a)
  map_add _ _ := rfl

private def biproductSum {A B : AbGrp} (f g : AbHom A B) : AbHom (biproduct A A) B where
  toFun x := B.add (f.toFun x.1) (g.toFun x.2)
  map_add x y := by
    change B.add (f.toFun (A.add x.1 y.1)) (g.toFun (A.add x.2 y.2)) =
      B.add (B.add (f.toFun x.1) (g.toFun x.2)) (B.add (f.toFun y.1) (g.toFun y.2))
    rw [f.map_add, g.map_add, ab_add_four]

private theorem contra_map_id_apply (F : ContraAbFunctor) (A : AbGrp) (x : (F.obj A).Carrier) :
    (F.map (AbHom.id A)).toFun x = x := by
  rw [F.map_id]
  rfl

private theorem contra_map_comp_apply (F : ContraAbFunctor) {A B C : AbGrp}
    (g : AbHom B C) (f : AbHom A B) (x : (F.obj C).Carrier) :
    (F.map (AbHom.comp g f)).toFun x = (F.map f).toFun ((F.map g).toFun x) := by
  rw [F.map_comp]
  rfl

private theorem comp_to_zero (A B : AbGrp) (f : AbHom A B) :
    AbHom.comp (AbHom.zero B zeroGrp) f = AbHom.zero A zeroGrp := by
  apply hom_ext; intro _; rfl

private theorem comp_from_zero (A B : AbGrp) (f : AbHom A B) :
    AbHom.comp f (AbHom.zero zeroGrp A) = AbHom.zero zeroGrp B := by
  apply hom_ext; intro _
  exact hom_map_zero f

private theorem zero_comp_zero (A : AbGrp) :
    AbHom.comp (AbHom.zero A zeroGrp) (AbHom.zero zeroGrp A) = AbHom.id zeroGrp := by
  apply hom_ext; intro _; rfl

private theorem snd_comp_inl (A V : AbGrp) :
    AbHom.comp (biproductSnd A V) (biproductInl A V) =
      AbHom.comp (AbHom.zero zeroGrp V) (AbHom.zero A zeroGrp) := by
  apply hom_ext; intro _; rfl

private theorem fst_comp_inr (A B : AbGrp) :
    AbHom.comp (biproductFst A B) (biproductInr A B) =
      AbHom.comp (AbHom.zero zeroGrp A) (AbHom.zero B zeroGrp) := by
  apply hom_ext; intro _; rfl

private theorem fst_comp_inl (A B : AbGrp) :
    AbHom.comp (biproductFst A B) (biproductInl A B) = AbHom.id A := by
  apply hom_ext; intro _; rfl

private theorem snd_comp_inr (A B : AbGrp) :
    AbHom.comp (biproductSnd A B) (biproductInr A B) = AbHom.id B := by
  apply hom_ext; intro _; rfl

/-! ### Part 1: Abelian Functor Calculus -/

private def taylorSplitCr1 (F : ContraAbFunctor) (A : AbGrp) :
    AbIso (F.obj A) (biproduct (F.obj zeroGrp) (cr1 F A)) where
  toHom :=
    { toFun := fun x =>
        let z := (F.map (AbHom.zero zeroGrp A)).toFun x
        let y := (F.obj A).add x ((F.obj A).neg ((F.map (AbHom.zero A zeroGrp)).toFun z))
        (z, ⟨y, by
          show (F.map (AbHom.zero zeroGrp A)).toFun y = (F.obj zeroGrp).zero
          dsimp only [y]
          rw [(F.map (AbHom.zero zeroGrp A)).map_add, hom_map_neg]
          rw [← contra_map_comp_apply F (AbHom.zero A zeroGrp) (AbHom.zero zeroGrp A),
              zero_comp_zero, contra_map_id_apply]
          exact ab_add_neg_cancel (F.obj zeroGrp) z⟩)
      map_add := fun x₁ x₂ => by
        apply Prod.ext
        · exact (F.map (AbHom.zero zeroGrp A)).map_add x₁ x₂
        · apply Subtype.ext
          change (F.obj A).add ((F.obj A).add x₁ x₂)
              ((F.obj A).neg ((F.map (AbHom.zero A zeroGrp)).toFun
                ((F.map (AbHom.zero zeroGrp A)).toFun ((F.obj A).add x₁ x₂)))) =
            (F.obj A).add
              ((F.obj A).add x₁ ((F.obj A).neg ((F.map (AbHom.zero A zeroGrp)).toFun
                ((F.map (AbHom.zero zeroGrp A)).toFun x₁))))
              ((F.obj A).add x₂ ((F.obj A).neg ((F.map (AbHom.zero A zeroGrp)).toFun
                ((F.map (AbHom.zero zeroGrp A)).toFun x₂))))
          rw [(F.map (AbHom.zero zeroGrp A)).map_add, (F.map (AbHom.zero A zeroGrp)).map_add,
              ab_neg_add, ab_add_four] }
  invHom :=
    { toFun := fun p => (F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun p.1) p.2.1
      map_add := fun p q => by
        change (F.obj A).add
            ((F.map (AbHom.zero A zeroGrp)).toFun ((F.obj zeroGrp).add p.1 q.1))
            ((F.obj A).add p.2.1 q.2.1) =
          (F.obj A).add
            ((F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun p.1) p.2.1)
            ((F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun q.1) q.2.1)
        rw [(F.map (AbHom.zero A zeroGrp)).map_add, ab_add_four] }
  left_inv := fun x => by
    change (F.obj A).add
        ((F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x))
        ((F.obj A).add x ((F.obj A).neg
          ((F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x)))) = x
    rw [(F.obj A).add_comm x, ← (F.obj A).add_assoc, ab_add_neg_cancel, (F.obj A).zero_add]
  right_inv := fun p => by
    rcases p with ⟨z, ⟨y, hy⟩⟩
    apply Prod.ext
    · change (F.map (AbHom.zero zeroGrp A)).toFun
          ((F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun z) y) = z
      rw [(F.map (AbHom.zero zeroGrp A)).map_add,
          ← contra_map_comp_apply F (AbHom.zero A zeroGrp) (AbHom.zero zeroGrp A),
          zero_comp_zero, contra_map_id_apply, hy, ab_add_zero]
    · apply Subtype.ext
      change (F.obj A).add
          ((F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun z) y)
          ((F.obj A).neg ((F.map (AbHom.zero A zeroGrp)).toFun
            ((F.map (AbHom.zero zeroGrp A)).toFun
              ((F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun z) y)))) = y
      have hz : (F.map (AbHom.zero zeroGrp A)).toFun
          ((F.obj A).add ((F.map (AbHom.zero A zeroGrp)).toFun z) y) = z := by
        rw [(F.map (AbHom.zero zeroGrp A)).map_add,
            ← contra_map_comp_apply F (AbHom.zero A zeroGrp) (AbHom.zero zeroGrp A),
            zero_comp_zero, contra_map_id_apply, hy, ab_add_zero]
      rw [hz, (F.obj A).add_comm ((F.map (AbHom.zero A zeroGrp)).toFun z) y,
          (F.obj A).add_assoc, ab_add_neg_cancel, ab_add_zero]

private theorem constant_iff_cr1_trivial (F : ContraAbFunctor) :
    IsConstantContra F ↔ ∀ A : AbGrp, IsTrivialAb (cr1 F A) := by
  constructor
  · intro hconst A x
    rcases x with ⟨x, hx⟩
    apply Subtype.ext
    change x = (F.obj A).zero
    have hid := hconst (AbHom.id A)
    have hx' : x = (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x) := by
      have h1 := congrArg (fun φ => φ.toFun x) hid
      rw [contra_map_id_apply] at h1
      exact h1
    rw [hx', hx, hom_map_zero]
  · intro htriv A B f
    apply hom_ext
    intro y
    have hy0 : (F.obj B).add y
        ((F.obj B).neg ((F.map (AbHom.zero B zeroGrp)).toFun
          ((F.map (AbHom.zero zeroGrp B)).toFun y))) = (F.obj B).zero := by
      let elem : (cr1 F B).Carrier :=
        ((taylorSplitCr1 F B).toHom.toFun y).2
      have heq := htriv B elem
      exact congrArg Subtype.val heq
    have hy : y = (F.map (AbHom.zero B zeroGrp)).toFun
        ((F.map (AbHom.zero zeroGrp B)).toFun y) :=
      (ab_sub_eq_zero_iff (F.obj B) _ _).mp hy0
    calc
      (F.map f).toFun y
        = (F.map f).toFun ((F.map (AbHom.zero B zeroGrp)).toFun
            ((F.map (AbHom.zero zeroGrp B)).toFun y)) := congrArg (F.map f).toFun hy
      _ = (F.map (AbHom.comp (AbHom.zero B zeroGrp) f)).toFun
            ((F.map (AbHom.zero zeroGrp B)).toFun y) :=
          (contra_map_comp_apply F (AbHom.zero B zeroGrp) f _).symm
      _ = (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp B)).toFun y) := by
          rw [comp_to_zero]

private def dirDerivSplitCr1Cr2 (F : ContraAbFunctor) (A V : AbGrp) :
    AbIso (dirDeriv F A V) (biproduct (cr1 F V) (cr2 F A V)) where
  toHom :=
    { toFun := fun x =>
        let v := (F.map (biproductInr A V)).toFun x.1
        have hv : (F.map (AbHom.zero zeroGrp V)).toFun v = (F.obj zeroGrp).zero := by
          dsimp only [v]
          rw [← contra_map_comp_apply F (biproductInr A V) (AbHom.zero zeroGrp V),
              comp_from_zero, ← comp_from_zero A (biproduct A V) (biproductInl A V),
              contra_map_comp_apply, x.2, hom_map_zero]
        let y := (F.obj (biproduct A V)).add x.1
          ((F.obj (biproduct A V)).neg ((F.map (biproductSnd A V)).toFun v))
        (⟨v, hv⟩, ⟨y,
          by
            show (F.map (biproductInl A V)).toFun y = (F.obj A).zero
            dsimp only [y]
            rw [(F.map (biproductInl A V)).map_add, hom_map_neg, x.2,
                ← contra_map_comp_apply F (biproductSnd A V) (biproductInl A V),
                snd_comp_inl, contra_map_comp_apply, hv, hom_map_zero,
                ab_neg_zero, (F.obj A).zero_add],
          by
            show (F.map (biproductInr A V)).toFun y = (F.obj V).zero
            dsimp only [y]
            rw [(F.map (biproductInr A V)).map_add, hom_map_neg,
                ← contra_map_comp_apply F (biproductSnd A V) (biproductInr A V),
                snd_comp_inr, contra_map_id_apply]
            exact ab_add_neg_cancel (F.obj V) v⟩)
      map_add := fun x₁ x₂ => by
        apply Prod.ext
        · apply Subtype.ext
          exact (F.map (biproductInr A V)).map_add x₁.1 x₂.1
        · apply Subtype.ext
          change (F.obj (biproduct A V)).add ((F.obj (biproduct A V)).add x₁.1 x₂.1)
              ((F.obj (biproduct A V)).neg ((F.map (biproductSnd A V)).toFun
                ((F.map (biproductInr A V)).toFun ((F.obj (biproduct A V)).add x₁.1 x₂.1)))) =
            (F.obj (biproduct A V)).add
              ((F.obj (biproduct A V)).add x₁.1 ((F.obj (biproduct A V)).neg
                ((F.map (biproductSnd A V)).toFun ((F.map (biproductInr A V)).toFun x₁.1))))
              ((F.obj (biproduct A V)).add x₂.1 ((F.obj (biproduct A V)).neg
                ((F.map (biproductSnd A V)).toFun ((F.map (biproductInr A V)).toFun x₂.1))))
          rw [(F.map (biproductInr A V)).map_add, (F.map (biproductSnd A V)).map_add,
              ab_neg_add, ab_add_four] }
  invHom :=
    { toFun := fun p =>
        ⟨(F.obj (biproduct A V)).add ((F.map (biproductSnd A V)).toFun p.1.1) p.2.1, by
          rw [(F.map (biproductInl A V)).map_add,
              ← contra_map_comp_apply F (biproductSnd A V) (biproductInl A V),
              snd_comp_inl, contra_map_comp_apply, p.1.2, hom_map_zero,
              p.2.2.1, (F.obj A).zero_add]⟩
      map_add := fun p q => by
        apply Subtype.ext
        change (F.obj (biproduct A V)).add
            ((F.map (biproductSnd A V)).toFun ((F.obj V).add p.1.1 q.1.1))
            ((F.obj (biproduct A V)).add p.2.1 q.2.1) =
          (F.obj (biproduct A V)).add
            ((F.obj (biproduct A V)).add ((F.map (biproductSnd A V)).toFun p.1.1) p.2.1)
            ((F.obj (biproduct A V)).add ((F.map (biproductSnd A V)).toFun q.1.1) q.2.1)
        rw [(F.map (biproductSnd A V)).map_add, ab_add_four] }
  left_inv := fun x => by
    apply Subtype.ext
    change (F.obj (biproduct A V)).add
        ((F.map (biproductSnd A V)).toFun ((F.map (biproductInr A V)).toFun x.1))
        ((F.obj (biproduct A V)).add x.1 ((F.obj (biproduct A V)).neg
          ((F.map (biproductSnd A V)).toFun ((F.map (biproductInr A V)).toFun x.1)))) = x.1
    rw [(F.obj (biproduct A V)).add_comm x.1, ← (F.obj (biproduct A V)).add_assoc,
        ab_add_neg_cancel, (F.obj (biproduct A V)).zero_add]
  right_inv := fun p => by
    rcases p with ⟨⟨v, hv⟩, ⟨y, hy₁, hy₂⟩⟩
    have hval : (F.map (biproductInr A V)).toFun
        ((F.obj (biproduct A V)).add ((F.map (biproductSnd A V)).toFun v) y) = v := by
      rw [(F.map (biproductInr A V)).map_add,
          ← contra_map_comp_apply F (biproductSnd A V) (biproductInr A V),
          snd_comp_inr, contra_map_id_apply, hy₂, ab_add_zero]
    apply Prod.ext
    · apply Subtype.ext
      exact hval
    · apply Subtype.ext
      change (F.obj (biproduct A V)).add
          ((F.obj (biproduct A V)).add ((F.map (biproductSnd A V)).toFun v) y)
          ((F.obj (biproduct A V)).neg ((F.map (biproductSnd A V)).toFun
            ((F.map (biproductInr A V)).toFun
              ((F.obj (biproduct A V)).add ((F.map (biproductSnd A V)).toFun v) y)))) = y
      rw [hval, (F.obj (biproduct A V)).add_comm ((F.map (biproductSnd A V)).toFun v) y,
          (F.obj (biproduct A V)).add_assoc, ab_add_neg_cancel, ab_add_zero]

private theorem additive_iff_cr2_trivial (F : ContraAbFunctor) (hred : IsReducedContra F) :
    IsAdditiveContra F ↔ ∀ A B : AbGrp, IsTrivialAb (cr2 F A B) := by
  constructor
  · intro hadd A B x
    rcases x with ⟨x, hx₁, hx₂⟩
    apply Subtype.ext
    change x = (F.obj (biproduct A B)).zero
    have hid : AbHom.id (biproduct A B) =
        AbHom.add (AbHom.comp (biproductInl A B) (biproductFst A B))
                  (AbHom.comp (biproductInr A B) (biproductSnd A B)) := by
      apply hom_ext
      rintro ⟨a, b⟩
      exact Prod.ext (ab_add_zero A a).symm (B.zero_add b).symm
    have hx : x = (F.obj (biproduct A B)).add
        ((F.map (biproductFst A B)).toFun ((F.map (biproductInl A B)).toFun x))
        ((F.map (biproductSnd A B)).toFun ((F.map (biproductInr A B)).toFun x)) := by
      calc
        x = (F.map (AbHom.id (biproduct A B))).toFun x := (contra_map_id_apply F _ x).symm
        _ = (F.map (AbHom.add (AbHom.comp (biproductInl A B) (biproductFst A B))
              (AbHom.comp (biproductInr A B) (biproductSnd A B)))).toFun x := by rw [hid]
        _ = (F.obj (biproduct A B)).add
              ((F.map (AbHom.comp (biproductInl A B) (biproductFst A B))).toFun x)
              ((F.map (AbHom.comp (biproductInr A B) (biproductSnd A B))).toFun x) := by
            rw [hadd]; rfl
        _ = _ := by rw [contra_map_comp_apply, contra_map_comp_apply]
    rw [hx, hx₁, hx₂, hom_map_zero, hom_map_zero, (F.obj (biproduct A B)).zero_add]
  · intro htriv A B f g
    have hsplit : ∀ (X Y : AbGrp) (u : (F.obj (biproduct X Y)).Carrier),
        u = (F.obj (biproduct X Y)).add
          ((F.map (biproductFst X Y)).toFun ((F.map (biproductInl X Y)).toFun u))
          ((F.map (biproductSnd X Y)).toFun ((F.map (biproductInr X Y)).toFun u)) := by
      intro X Y u
      let sumPart := (F.obj (biproduct X Y)).add
        ((F.map (biproductFst X Y)).toFun ((F.map (biproductInl X Y)).toFun u))
        ((F.map (biproductSnd X Y)).toFun ((F.map (biproductInr X Y)).toFun u))
      let diff := (F.obj (biproduct X Y)).add u ((F.obj (biproduct X Y)).neg sumPart)
      have hdiff_l : (F.map (biproductInl X Y)).toFun diff = (F.obj X).zero := by
        dsimp only [diff, sumPart]
        rw [(F.map (biproductInl X Y)).map_add, hom_map_neg,
            (F.map (biproductInl X Y)).map_add,
            ← contra_map_comp_apply F (biproductFst X Y) (biproductInl X Y),
            fst_comp_inl, contra_map_id_apply,
            ← contra_map_comp_apply F (biproductSnd X Y) (biproductInl X Y),
            snd_comp_inl, contra_map_comp_apply,
            hred ((F.map (AbHom.zero zeroGrp Y)).toFun ((F.map (biproductInr X Y)).toFun u)),
            hom_map_zero, ab_add_zero, ab_add_neg_cancel]
      have hdiff_r : (F.map (biproductInr X Y)).toFun diff = (F.obj Y).zero := by
        dsimp only [diff, sumPart]
        rw [(F.map (biproductInr X Y)).map_add, hom_map_neg,
            (F.map (biproductInr X Y)).map_add,
            ← contra_map_comp_apply F (biproductFst X Y) (biproductInr X Y),
            fst_comp_inr, contra_map_comp_apply,
            hred ((F.map (AbHom.zero zeroGrp X)).toFun ((F.map (biproductInl X Y)).toFun u)),
            hom_map_zero, (F.obj Y).zero_add,
            ← contra_map_comp_apply F (biproductSnd X Y) (biproductInr X Y),
            snd_comp_inr, contra_map_id_apply, ab_add_neg_cancel]
      have hzero : diff = (F.obj (biproduct X Y)).zero :=
        congrArg Subtype.val (htriv X Y ⟨diff, hdiff_l, hdiff_r⟩)
      exact (ab_sub_eq_zero_iff (F.obj (biproduct X Y)) u sumPart).mp hzero
    apply hom_ext
    intro b
    have hcomp_add : AbHom.add f g = AbHom.comp (biproductSum f g) (biproductDiag A) := by
      apply hom_ext; intro _; rfl
    have hsum_inl : AbHom.comp (biproductSum f g) (biproductInl A A) = f := by
      apply hom_ext; intro a
      change B.add (f.toFun a) (g.toFun A.zero) = f.toFun a
      rw [hom_map_zero, ab_add_zero]
    have hsum_inr : AbHom.comp (biproductSum f g) (biproductInr A A) = g := by
      apply hom_ext; intro a
      change B.add (f.toFun A.zero) (g.toFun a) = g.toFun a
      rw [hom_map_zero, B.zero_add]
    have hfst_diag : AbHom.comp (biproductFst A A) (biproductDiag A) = AbHom.id A := by
      apply hom_ext; intro _; rfl
    have hsnd_diag : AbHom.comp (biproductSnd A A) (biproductDiag A) = AbHom.id A := by
      apply hom_ext; intro _; rfl
    calc
      (F.map (AbHom.add f g)).toFun b
        = (F.map (biproductDiag A)).toFun ((F.map (biproductSum f g)).toFun b) := by
          rw [hcomp_add, contra_map_comp_apply]
      _ = (F.map (biproductDiag A)).toFun
            ((F.obj (biproduct A A)).add
              ((F.map (biproductFst A A)).toFun
                ((F.map (biproductInl A A)).toFun ((F.map (biproductSum f g)).toFun b)))
              ((F.map (biproductSnd A A)).toFun
                ((F.map (biproductInr A A)).toFun ((F.map (biproductSum f g)).toFun b)))) :=
          congrArg (F.map (biproductDiag A)).toFun (hsplit A A _)
      _ = (F.obj A).add
            ((F.map (biproductDiag A)).toFun ((F.map (biproductFst A A)).toFun
              ((F.map (biproductInl A A)).toFun ((F.map (biproductSum f g)).toFun b))))
            ((F.map (biproductDiag A)).toFun ((F.map (biproductSnd A A)).toFun
              ((F.map (biproductInr A A)).toFun ((F.map (biproductSum f g)).toFun b)))) :=
          (F.map (biproductDiag A)).map_add _ _
      _ = (F.obj A).add ((F.map f).toFun b) ((F.map g).toFun b) := by
          rw [← contra_map_comp_apply F (biproductFst A A) (biproductDiag A), hfst_diag,
              contra_map_id_apply,
              ← contra_map_comp_apply F (biproductSnd A A) (biproductDiag A), hsnd_diag,
              contra_map_id_apply,
              ← contra_map_comp_apply F (biproductSum f g) (biproductInl A A), hsum_inl,
              ← contra_map_comp_apply F (biproductSum f g) (biproductInr A A), hsum_inr]

private theorem constContra_cr1_trivial (K A : AbGrp) : IsTrivialAb (cr1 (constContra K) A) := by
  rintro ⟨x, hx⟩
  apply Subtype.ext
  exact hx

private theorem dualIntFunctor_deg1 :
    IsNontrivialAb (cr1 dualIntFunctor intGrp) ∧
    ∀ A B : AbGrp, IsTrivialAb (cr2 dualIntFunctor A B) := by
  constructor
  · refine ⟨⟨AbHom.id intGrp, ?_⟩, ?_⟩
    · apply hom_ext; intro _; rfl
    · intro h
      have hval := congrArg (fun u => (Subtype.val u).toFun (1 : Int)) h
      exact Int.one_ne_zero hval
  · intro A B
    rintro ⟨φ, hφ₁, hφ₂⟩
    apply Subtype.ext
    apply hom_ext
    rintro ⟨a, b⟩
    have hsplit : (a, b) = (biproduct A B).add (a, B.zero) (A.zero, b) :=
      Prod.ext (ab_add_zero A a).symm (B.zero_add b).symm
    have h1 : φ.toFun (a, B.zero) = intGrp.zero := congrArg (fun ψ => ψ.toFun a) hφ₁
    have h2 : φ.toFun (A.zero, b) = intGrp.zero := congrArg (fun ψ => ψ.toFun b) hφ₂
    calc
      φ.toFun (a, b) = φ.toFun ((biproduct A B).add (a, B.zero) (A.zero, b)) :=
        congrArg φ.toFun hsplit
      _ = intGrp.add (φ.toFun (a, B.zero)) (φ.toFun (A.zero, b)) := φ.map_add _ _
      _ = intGrp.zero := by rw [h1, h2]; rfl

private theorem bilinIntFunctor_deg2 :
    IsNontrivialAb (cr2 bilinIntFunctor intGrp intGrp) ∧
    ∀ A B C : AbGrp, IsTrivialAb (cr3 bilinIntFunctor A B C) := by
  constructor
  · let crossForm : BilinInt (biproduct intGrp intGrp) :=
      { eval := fun x y => Int.mul x.1 y.2
        add_left := fun x y z => by
          let x1 : Int := x.1; let y1 : Int := y.1; let z2 : Int := z.2
          change (x1 + y1) * z2 = x1 * z2 + y1 * z2
          exact Int.add_mul x1 y1 z2
        add_right := fun x y z => by
          let x1 : Int := x.1; let y2 : Int := y.2; let z2 : Int := z.2
          change x1 * (y2 + z2) = x1 * y2 + x1 * z2
          exact Int.mul_add x1 y2 z2 }
    refine ⟨⟨crossForm, ?_, ?_⟩, ?_⟩
    · change @BilinInt.mk intGrp (fun (x _ : Int) => Int.mul x 0) _ _ =
          @BilinInt.mk intGrp (fun (_ _ : Int) => 0) _ _
      congr 1; funext x _; exact Int.mul_zero x
    · change @BilinInt.mk intGrp (fun (_ y : Int) => Int.mul 0 y) _ _ =
          @BilinInt.mk intGrp (fun (_ _ : Int) => 0) _ _
      congr 1; funext _ y; exact Int.zero_mul y
    · intro h
      have hval := congrArg (fun u => (Subtype.val u).eval ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))) h
      exact Int.one_ne_zero hval
  · intro A B C
    rintro ⟨β, hAB, hAC, hBC⟩
    apply Subtype.ext
    change β = (bilinIntGrp (biproduct (biproduct A B) C)).zero
    cases β with
    | mk eval add_left add_right =>
      congr 1
      funext x y
      rcases x with ⟨⟨a₁, b₁⟩, c₁⟩
      rcases y with ⟨⟨a₂, b₂⟩, c₂⟩
      let G := biproduct (biproduct A B) C
      let eA : A.Carrier → G.Carrier := fun a => ((a, B.zero), C.zero)
      let eB : B.Carrier → G.Carrier := fun b => ((A.zero, b), C.zero)
      let eC : C.Carrier → G.Carrier := fun c => ((A.zero, B.zero), c)
      have hx : ((a₁, b₁), c₁) = G.add (G.add (eA a₁) (eB b₁)) (eC c₁) := by
        apply Prod.ext
        · apply Prod.ext
          · change a₁ = A.add (A.add a₁ A.zero) A.zero
            rw [ab_add_zero, ab_add_zero]
          · change b₁ = B.add (B.add B.zero b₁) B.zero
            rw [B.zero_add, ab_add_zero]
        · change c₁ = C.add (C.add C.zero C.zero) c₁
          rw [C.zero_add, C.zero_add]
      have hy : ((a₂, b₂), c₂) = G.add (G.add (eA a₂) (eB b₂)) (eC c₂) := by
        apply Prod.ext
        · apply Prod.ext
          · change a₂ = A.add (A.add a₂ A.zero) A.zero
            rw [ab_add_zero, ab_add_zero]
          · change b₂ = B.add (B.add B.zero b₂) B.zero
            rw [B.zero_add, ab_add_zero]
        · change c₂ = C.add (C.add C.zero C.zero) c₂
          rw [C.zero_add, C.zero_add]
      have hAA : eval (eA a₁) (eA a₂) = 0 :=
        congrArg (fun γ => γ.eval (a₁, B.zero) (a₂, B.zero)) hAB
      have hAB' : eval (eA a₁) (eB b₂) = 0 :=
        congrArg (fun γ => γ.eval (a₁, B.zero) (A.zero, b₂)) hAB
      have hBA : eval (eB b₁) (eA a₂) = 0 :=
        congrArg (fun γ => γ.eval (A.zero, b₁) (a₂, B.zero)) hAB
      have hBB : eval (eB b₁) (eB b₂) = 0 :=
        congrArg (fun γ => γ.eval (A.zero, b₁) (A.zero, b₂)) hAB
      have hAC' : eval (eA a₁) (eC c₂) = 0 :=
        congrArg (fun γ => γ.eval (a₁, C.zero) (A.zero, c₂)) hAC
      have hCA : eval (eC c₁) (eA a₂) = 0 :=
        congrArg (fun γ => γ.eval (A.zero, c₁) (a₂, C.zero)) hAC
      have hCC : eval (eC c₁) (eC c₂) = 0 :=
        congrArg (fun γ => γ.eval (A.zero, c₁) (A.zero, c₂)) hAC
      have hBC' : eval (eB b₁) (eC c₂) = 0 :=
        congrArg (fun γ => γ.eval (b₁, C.zero) (B.zero, c₂)) hBC
      have hCB : eval (eC c₁) (eB b₂) = 0 :=
        congrArg (fun γ => γ.eval (B.zero, c₁) (b₂, C.zero)) hBC
      have hstep : eval ((a₁, b₁), c₁) ((a₂, b₂), c₂) =
          eval (G.add (G.add (eA a₁) (eB b₁)) (eC c₁)) (G.add (G.add (eA a₂) (eB b₂)) (eC c₂)) := by
        exact congrArg₂ eval hx hy
      rw [hstep, add_left, add_left, add_right, add_right, add_right, add_right,
          add_right, add_right, hAA, hAB', hBA, hBB, hAC', hCA, hCC, hBC', hCB]
      rfl

/-! ### Part 2: Cohomological delta-Functors -/

private theorem delta_exact_iff_zero (T : DeltaFunctor) {A B C : AbGrp}
    (ses : ShortExactSeq A B C) :
    (∀ c : ((T.obj 0).obj C).Carrier,
      ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c) ↔
    (∀ c : ((T.obj 0).obj C).Carrier,
      (T.delta 0 ses).toFun c = ((T.obj 1).obj A).zero) := by
  constructor
  · intro hsurj c
    exact (T.exact_right 0 ses c).mpr (hsurj c)
  · intro hzero c
    exact (T.exact_right 0 ses c).mp (hzero c)

private theorem delta_critical_exact (T : DeltaFunctor) (A : AbGrp)
    (hcrit : IsTrivialAb ((T.obj 1).obj A)) {B C : AbGrp}
    (ses : ShortExactSeq A B C) (c : ((T.obj 0).obj C).Carrier) :
    ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c :=
  (T.exact_right 0 ses c).mp (hcrit ((T.delta 0 ses).toFun c))

private theorem delta_effaceable_recovery (T : DeltaFunctor) {A I Q : AbGrp}
    (ses : ShortExactSeq A I Q) (hacyc : IsTrivialAb ((T.obj 1).obj I)) :
    (∀ a : ((T.obj 1).obj A).Carrier,
      ∃ q : ((T.obj 0).obj Q).Carrier, (T.delta 0 ses).toFun q = a) ∧
    (∀ q : ((T.obj 0).obj Q).Carrier,
      (T.delta 0 ses).toFun q = ((T.obj 1).obj A).zero ↔
        ∃ x : ((T.obj 0).obj I).Carrier, ((T.obj 0).map ses.p).toFun x = q) := by
  constructor
  · intro a
    exact (T.exact_left 0 ses a).mp (hacyc (((T.obj 1).map ses.i).toFun a))
  · intro q
    exact T.exact_right 0 ses q

private theorem delta_dimension_shift (T : DeltaFunctor) (n : Nat) {A I Q : AbGrp}
    (ses : ShortExactSeq A I Q)
    (hI_n : IsTrivialAb ((T.obj n).obj I))
    (hI_succ : IsTrivialAb ((T.obj (n + 1)).obj I)) :
    (∀ q₁ q₂ : ((T.obj n).obj Q).Carrier,
      (T.delta n ses).toFun q₁ = (T.delta n ses).toFun q₂ → q₁ = q₂) ∧
    (∀ a : ((T.obj (n + 1)).obj A).Carrier,
      ∃ q : ((T.obj n).obj Q).Carrier, (T.delta n ses).toFun q = a) := by
  constructor
  · apply hom_inj_of_trivial_ker (T.delta n ses)
    intro q hq
    rcases (T.exact_right n ses q).mp hq with ⟨x, hx⟩
    rw [← hx, hI_n x, hom_map_zero]
  · intro a
    exact (T.exact_left n ses a).mp (hI_succ (((T.obj (n + 1)).map ses.i).toFun a))

/-! ### Part 3: Concrete Realization `(A[2], A/2A)` -/

private def twoTorsionAddFunctor : AddFunctor where
  obj := twoTorsionGrp
  map {A B} f :=
    { toFun := fun a => ⟨f.toFun a.1, by
        change B.add (f.toFun a.1) (f.toFun a.1) = B.zero
        rw [← f.map_add, show A.add a.1 a.1 = A.zero from a.2, hom_map_zero]⟩
      map_add := fun _ _ => Subtype.ext (f.map_add _ _) }
  map_id _ := by apply hom_ext; intro _; rfl
  map_comp _ _ := by apply hom_ext; intro _; rfl
  map_add_hom _ _ := by apply hom_ext; intro _; rfl

private def modTwoMap {A B : AbGrp} (f : AbHom A B) : AbHom (modTwoGrp A) (modTwoGrp B) where
  toFun := Quotient.lift
    (fun a => Quotient.mk (modTwoSetoid B) (f.toFun a))
    (fun x y ⟨z, hz⟩ => Quotient.sound ⟨f.toFun z, by
      rw [← hom_map_neg, ← f.map_add, hz, f.map_add]⟩)
  map_add x y := Quotient.inductionOn₂ x y (fun a b =>
    congrArg (Quotient.mk (modTwoSetoid B)) (f.map_add a b))

private def modTwoAddFunctor : AddFunctor where
  obj := modTwoGrp
  map := modTwoMap
  map_id _ := by
    apply hom_ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)
  map_comp _ _ := by
    apply hom_ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)
  map_add_hom _ _ := by
    apply hom_ext
    intro x
    exact Quotient.inductionOn x (fun _ => rfl)

private def zeroAddFunctor : AddFunctor where
  obj _ := zeroGrp
  map _ := AbHom.id zeroGrp
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add_hom _ _ := rfl

/-- Connecting homomorphism `δ⁰ : C[2] → A/2A` for `0 → A → B → C → 0`. -/
private noncomputable def twoTorsionDelta0 {A B C : AbGrp} (ses : ShortExactSeq A B C) :
    AbHom (twoTorsionGrp C) (modTwoGrp A) where
  toFun c :=
    let b := Classical.choose (ses.p_surj c.1)
    have hb : ses.p.toFun b = c.1 := Classical.choose_spec (ses.p_surj c.1)
    have hbb : ses.p.toFun (B.add b b) = C.zero := by
      rw [ses.p.map_add, hb]
      exact c.2
    let a := Classical.choose ((ses.exact (B.add b b)).mp hbb)
    Quotient.mk (modTwoSetoid A) a
  map_add c₁ c₂ := by
    let b₁ := Classical.choose (ses.p_surj c₁.1)
    have hb₁ : ses.p.toFun b₁ = c₁.1 := Classical.choose_spec (ses.p_surj c₁.1)
    have hbb₁ : ses.p.toFun (B.add b₁ b₁) = C.zero := by rw [ses.p.map_add, hb₁]; exact c₁.2
    let a₁ := Classical.choose ((ses.exact (B.add b₁ b₁)).mp hbb₁)
    have ha₁ : ses.i.toFun a₁ = B.add b₁ b₁ := Classical.choose_spec ((ses.exact (B.add b₁ b₁)).mp hbb₁)
    let b₂ := Classical.choose (ses.p_surj c₂.1)
    have hb₂ : ses.p.toFun b₂ = c₂.1 := Classical.choose_spec (ses.p_surj c₂.1)
    have hbb₂ : ses.p.toFun (B.add b₂ b₂) = C.zero := by rw [ses.p.map_add, hb₂]; exact c₂.2
    let a₂ := Classical.choose ((ses.exact (B.add b₂ b₂)).mp hbb₂)
    have ha₂ : ses.i.toFun a₂ = B.add b₂ b₂ := Classical.choose_spec ((ses.exact (B.add b₂ b₂)).mp hbb₂)
    let b₁₂ := Classical.choose (ses.p_surj (C.add c₁.1 c₂.1))
    have hb₁₂ : ses.p.toFun b₁₂ = C.add c₁.1 c₂.1 :=
      Classical.choose_spec (ses.p_surj (C.add c₁.1 c₂.1))
    have hbb₁₂ : ses.p.toFun (B.add b₁₂ b₁₂) = C.zero := by
      rw [ses.p.map_add, hb₁₂]
      exact ((twoTorsionGrp C).add c₁ c₂).2
    let a₁₂ := Classical.choose ((ses.exact (B.add b₁₂ b₁₂)).mp hbb₁₂)
    have ha₁₂ : ses.i.toFun a₁₂ = B.add b₁₂ b₁₂ :=
      Classical.choose_spec ((ses.exact (B.add b₁₂ b₁₂)).mp hbb₁₂)
    change Quotient.mk (modTwoSetoid A) a₁₂ = Quotient.mk (modTwoSetoid A) (A.add a₁ a₂)
    have hdiff_p : ses.p.toFun (B.add b₁₂ (B.neg (B.add b₁ b₂))) = C.zero := by
      rw [ses.p.map_add, hom_map_neg, ses.p.map_add, hb₁₂, hb₁, hb₂, ab_add_neg_cancel]
    rcases (ses.exact _).mp hdiff_p with ⟨d, hd⟩
    apply Quotient.sound
    refine ⟨d, ses.i_inj _ _ ?_⟩
    rw [ses.i.map_add, hom_map_neg, ses.i.map_add, ses.i.map_add, ha₁₂, ha₁, ha₂, hd,
        ab_add_four, ab_neg_add, ab_add_four, ab_neg_add, ab_add_four, ab_add_four]

private theorem twoTorsionDelta0_eq {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (c : (twoTorsionGrp C).Carrier) (b : B.Carrier) (a : A.Carrier)
    (hb : ses.p.toFun b = c.1) (ha : ses.i.toFun a = B.add b b) :
    (twoTorsionDelta0 ses).toFun c = Quotient.mk (modTwoSetoid A) a := by
  let b₀ := Classical.choose (ses.p_surj c.1)
  have hb₀ : ses.p.toFun b₀ = c.1 := Classical.choose_spec (ses.p_surj c.1)
  have hbb₀ : ses.p.toFun (B.add b₀ b₀) = C.zero := by rw [ses.p.map_add, hb₀]; exact c.2
  let a₀ := Classical.choose ((ses.exact (B.add b₀ b₀)).mp hbb₀)
  have ha₀ : ses.i.toFun a₀ = B.add b₀ b₀ := Classical.choose_spec ((ses.exact (B.add b₀ b₀)).mp hbb₀)
  change Quotient.mk (modTwoSetoid A) a₀ = Quotient.mk (modTwoSetoid A) a
  have hdiff : ses.p.toFun (B.add b₀ (B.neg b)) = C.zero := by
    rw [ses.p.map_add, hom_map_neg, hb₀, hb, ab_add_neg_cancel]
  rcases (ses.exact _).mp hdiff with ⟨d, hd⟩
  apply Quotient.sound
  refine ⟨d, ses.i_inj _ _ ?_⟩
  rw [ses.i.map_add, hom_map_neg, ses.i.map_add, ha₀, ha, hd, ab_neg_add, ab_add_four]

private noncomputable def twoTorsionDelta : DeltaFunctor where
  obj n :=
    match n with
    | 0 => twoTorsionAddFunctor
    | 1 => modTwoAddFunctor
    | _ + 2 => zeroAddFunctor
  delta := fun n {_ _ _} ses =>
    match n with
    | 0 => twoTorsionDelta0 ses
    | _ + 1 => AbHom.zero _ _
  left_exact_zero := fun {_ _ _} ses a₁ a₂ h => by
    apply Subtype.ext
    exact ses.i_inj a₁.1 a₂.1 (congrArg Subtype.val h)
  exact_mid := fun n {A B C} ses b => by
    cases n with
    | zero =>
      constructor
      · intro hb
        have hb0 : ses.p.toFun b.1 = _ := congrArg Subtype.val hb
        rcases (ses.exact b.1).mp hb0 with ⟨a, ha⟩
        refine ⟨⟨a, ses.i_inj _ _ ?_⟩, Subtype.ext ha⟩
        change ses.i.toFun (A.add a a) = ses.i.toFun A.zero
        rw [ses.i.map_add, ha, hom_map_zero]
        exact b.2
      · rintro ⟨a, rfl⟩
        apply Subtype.ext
        exact (ses.exact (ses.i.toFun a.1)).mpr ⟨a.1, rfl⟩
    | succ m =>
      cases m with
      | zero =>
        refine Quotient.inductionOn b (fun b₀ => ?_)
        constructor
        · intro hb
          have hrel : modTwoRel _ (ses.p.toFun b₀) _ := Quotient.exact hb
          rcases hrel with ⟨c, hc⟩
          rw [ab_neg_zero, ab_add_zero] at hc
          rcases ses.p_surj c with ⟨b₁, hb₁⟩
          have hp0 : ses.p.toFun (B.add b₀ (B.neg (B.add b₁ b₁))) = C.zero := by
            rw [ses.p.map_add, hom_map_neg, ses.p.map_add, hb₁, hc, ab_add_neg_cancel]
          rcases (ses.exact _).mp hp0 with ⟨a, ha⟩
          refine ⟨Quotient.mk (modTwoSetoid _) a, ?_⟩
          apply Quotient.sound
          refine ⟨B.neg b₁, ?_⟩
          rw [ha, ab_neg_add, B.add_comm b₀, B.add_assoc, ab_add_neg_cancel, ab_add_zero]
        · rintro ⟨qa, hqa⟩
          refine Quotient.inductionOn qa (fun a ha => ?_) hqa
          have hrel : modTwoRel _ (ses.i.toFun a) b₀ := Quotient.exact ha
          rcases hrel with ⟨b₁, hb₁⟩
          apply Quotient.sound
          refine ⟨ses.p.toFun (B.neg b₁), ?_⟩
          have hp_eq : ses.p.toFun (B.add (ses.i.toFun a) (B.neg b₀)) =
              ses.p.toFun (B.add b₁ b₁) := congrArg ses.p.toFun hb₁
          rw [ses.p.map_add, (ses.exact _).mpr ⟨a, rfl⟩, C.zero_add, hom_map_neg] at hp_eq
          rw [ab_neg_zero, ab_add_zero, hom_map_neg, ← ab_neg_add, ← ses.p.map_add, ← hp_eq,
              ab_neg_neg]
      | succ k =>
        constructor
        · intro _
          exact ⟨PUnit.unit, rfl⟩
        · intro _
          rfl
  exact_right := fun n {A B C} ses c => by
    cases n with
    | zero =>
      constructor
      · intro hc
        let b₀ := Classical.choose (ses.p_surj c.1)
        have hb₀ : ses.p.toFun b₀ = c.1 := Classical.choose_spec (ses.p_surj c.1)
        have hbb₀ : ses.p.toFun (B.add b₀ b₀) = C.zero := by rw [ses.p.map_add, hb₀]; exact c.2
        let a₀ := Classical.choose ((ses.exact (B.add b₀ b₀)).mp hbb₀)
        have ha₀ : ses.i.toFun a₀ = B.add b₀ b₀ :=
          Classical.choose_spec ((ses.exact (B.add b₀ b₀)).mp hbb₀)
        have hrel : modTwoRel _ a₀ _ := Quotient.exact hc
        rcases hrel with ⟨d, hd⟩
        rw [ab_neg_zero, ab_add_zero] at hd
        let b := B.add b₀ (B.neg (ses.i.toFun d))
        have hb_tor : B.add b b = B.zero := by
          dsimp only [b]
          rw [ab_add_four, ← ha₀, hd, ses.i.map_add, ← ab_neg_add, ab_add_neg_cancel]
        refine ⟨⟨b, hb_tor⟩, Subtype.ext ?_⟩
        change ses.p.toFun (B.add b₀ (B.neg (ses.i.toFun d))) = c.1
        rw [ses.p.map_add, hom_map_neg, hb₀, (ses.exact _).mpr ⟨d, rfl⟩, ab_neg_zero, ab_add_zero]
      · rintro ⟨⟨b, hb⟩, hbc⟩
        have hbp : ses.p.toFun b = c.1 := congrArg Subtype.val hbc
        have hi0 : ses.i.toFun A.zero = B.add b b := by
          rw [hom_map_zero]
          exact hb.symm
        exact twoTorsionDelta0_eq ses c b A.zero hbp hi0
    | succ m =>
      cases m with
      | zero =>
        refine Quotient.inductionOn c (fun c₀ => ?_)
        constructor
        · intro _
          rcases ses.p_surj c₀ with ⟨b, hb⟩
          exact ⟨Quotient.mk (modTwoSetoid _) b, congrArg (Quotient.mk (modTwoSetoid _)) hb⟩
        · intro _
          rfl
      | succ k =>
        constructor
        · intro _
          exact ⟨PUnit.unit, rfl⟩
        · intro _
          rfl
  exact_left := fun n {A B C} ses a => by
    cases n with
    | zero =>
      refine Quotient.inductionOn a (fun a₀ => ?_)
      constructor
      · intro ha
        have hrel : modTwoRel _ (ses.i.toFun a₀) _ := Quotient.exact ha
        rcases hrel with ⟨b, hb⟩
        rw [ab_neg_zero, ab_add_zero] at hb
        have hc2 : C.add (ses.p.toFun b) (ses.p.toFun b) = C.zero := by
          rw [← ses.p.map_add, ← hb]
          exact (ses.exact _).mpr ⟨a₀, rfl⟩
        refine ⟨⟨ses.p.toFun b, hc2⟩, ?_⟩
        exact twoTorsionDelta0_eq ses ⟨ses.p.toFun b, hc2⟩ b a₀ rfl hb
      · rintro ⟨c, hc⟩
        let b₀ := Classical.choose (ses.p_surj c.1)
        have hb₀ : ses.p.toFun b₀ = c.1 := Classical.choose_spec (ses.p_surj c.1)
        have hbb₀ : ses.p.toFun (B.add b₀ b₀) = C.zero := by rw [ses.p.map_add, hb₀]; exact c.2
        let a₁ := Classical.choose ((ses.exact (B.add b₀ b₀)).mp hbb₀)
        have ha₁ : ses.i.toFun a₁ = B.add b₀ b₀ :=
          Classical.choose_spec ((ses.exact (B.add b₀ b₀)).mp hbb₀)
        have hrel : modTwoRel _ a₁ a₀ := Quotient.exact hc
        rcases hrel with ⟨d, hd⟩
        apply Quotient.sound
        refine ⟨B.add b₀ (B.neg (ses.i.toFun d)), ?_⟩
        rw [ab_neg_zero, ab_add_zero, ab_add_four, ← ha₁, ← ab_neg_add, ← ses.i.map_add,
            ← hd, ses.i.map_add, hom_map_neg, ab_neg_add, ab_neg_neg,
            B.add_comm (B.neg (ses.i.toFun a₁)), ← B.add_assoc,
            B.add_comm (ses.i.toFun a₁) (ses.i.toFun a₀), B.add_assoc,
            ab_add_neg_cancel, ab_add_zero]
    | succ m =>
      cases m with
      | zero =>
        constructor
        · intro _
          cases a
          exact ⟨(modTwoGrp C).zero, rfl⟩
        · intro _
          rfl
      | succ k =>
        constructor
        · intro _
          cases a
          exact ⟨PUnit.unit, rfl⟩
        · intro _
          rfl

private theorem twoTorsionDelta_nonexact :
    ∃ c : ((twoTorsionDelta.obj 0).obj zmod2Grp).Carrier,
      (twoTorsionDelta.delta 0 doubleIntSES).toFun c ≠ ((twoTorsionDelta.obj 1).obj intGrp).zero := by
  refine ⟨⟨true, rfl⟩, ?_⟩
  have heq : (twoTorsionDelta.delta 0 doubleIntSES).toFun ⟨true, rfl⟩ =
      Quotient.mk (modTwoSetoid intGrp) (1 : Int) :=
    twoTorsionDelta0_eq doubleIntSES ⟨true, rfl⟩ (1 : Int) (1 : Int) rfl rfl
  rw [heq]
  intro hzero
  have hrel : modTwoRel intGrp (1 : Int) (0 : Int) := Quotient.exact hzero
  rcases hrel with ⟨(z : Int), hz⟩
  change (1 : Int) + -(0 : Int) = z + z at hz
  omega

private theorem zmod3_nontrivial_and_critical :
    IsNontrivialAb zmod3Grp ∧ IsTrivialAb ((twoTorsionDelta.obj 1).obj zmod3Grp) := by
  constructor
  · refine ⟨⟨1, by decide⟩, ?_⟩
    intro h
    have hv := congrArg Fin.val h
    exact Nat.noConfusion hv
  · intro q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    refine ⟨zmod3Grp.add x x, ?_⟩
    rcases x with ⟨v, hv⟩
    apply Fin.ext
    change (v + (3 - 0) % 3) % 3 = ((v + v) % 3 + (v + v) % 3) % 3
    omega

end OMA.P_mo_311144

theorem OMA.solution : type_of% @OMA.S_mo_311144.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F A
    exact ⟨OMA.P_mo_311144.taylorSplitCr1 F A⟩
  · exact OMA.P_mo_311144.constant_iff_cr1_trivial
  · intro F A V
    exact ⟨OMA.P_mo_311144.dirDerivSplitCr1Cr2 F A V⟩
  · exact OMA.P_mo_311144.additive_iff_cr2_trivial
  · exact OMA.P_mo_311144.constContra_cr1_trivial
  · exact OMA.P_mo_311144.dualIntFunctor_deg1
  · exact OMA.P_mo_311144.bilinIntFunctor_deg2
  · exact OMA.P_mo_311144.delta_exact_iff_zero
  · exact OMA.P_mo_311144.delta_critical_exact
  · exact OMA.P_mo_311144.delta_effaceable_recovery
  · exact OMA.P_mo_311144.delta_dimension_shift
  · refine ⟨OMA.P_mo_311144.twoTorsionDelta, ?_, ?_, ?_⟩
    · intro A; exact ⟨rfl, rfl⟩
    · exact OMA.P_mo_311144.twoTorsionDelta_nonexact
    · exact OMA.P_mo_311144.zmod3_nontrivial_and_critical
