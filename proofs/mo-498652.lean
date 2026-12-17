import OMAStatements.S_mo_498652

namespace OMA.P_mo_498652

open OMA.S_mo_498652

/-! ### 1. Basic isomorphism combinators -/

private def qiso_symm {C : QLinCat} {X Y : C.Obj} (iso : QIso C X Y) : QIso C Y X :=
  ⟨iso.invFun, iso.toFun, iso.right_inv, iso.left_inv⟩

private def qiso_trans {C : QLinCat} {X Y Z : C.Obj}
    (i1 : QIso C X Y) (i2 : QIso C Y Z) : QIso C X Z where
  toFun := C.comp i2.toFun i1.toFun
  invFun := C.comp i1.invFun i2.invFun
  left_inv := by
    rw [C.comp_assoc, ← C.comp_assoc i2.invFun i2.toFun i1.toFun, i2.left_inv, C.id_comp, i1.left_inv]
  right_inv := by
    rw [C.comp_assoc, ← C.comp_assoc i1.toFun i1.invFun i2.invFun, i1.right_inv, C.id_comp, i2.right_inv]

private def qiso_map {C D : QLinCat} (F : QLinFunctor C D) {X Y : C.Obj}
    (iso : QIso C X Y) : QIso D (F.obj X) (F.obj Y) where
  toFun := F.map iso.toFun
  invFun := F.map iso.invFun
  left_inv := by
    rw [← F.map_comp, iso.left_inv, F.map_id]
  right_inv := by
    rw [← F.map_comp, iso.right_inv, F.map_id]

/-! ### 2. Trace-unit direct summand splitting -/

private theorem trace_direct_summand (Ck CL : QLinCat) (d : Nat) (T : TracePair Ck CL d)
    (hd : 1 ≤ d) (M : Ck.Obj) :
    IsDirectSummand Ck M (T.res.obj (T.bc.obj M)) ∧
    ∃ (e : Ck.Hom (T.res.obj (T.bc.obj M)) (T.res.obj (T.bc.obj M)))
      (s : Ck.Hom M (T.res.obj (T.bc.obj M)))
      (r : Ck.Hom (T.res.obj (T.bc.obj M)) M),
      Ck.comp e e = e ∧ Ck.comp r s = Ck.id M ∧ Ck.comp s r = e := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s : Ck.Hom M (T.res.obj (T.bc.obj M)) := T.unit M
  let r : Ck.Hom (T.res.obj (T.bc.obj M)) M := Ck.smul (d : ℚ)⁻¹ (T.trace M)
  let e : Ck.Hom (T.res.obj (T.bc.obj M)) (T.res.obj (T.bc.obj M)) := Ck.comp s r
  have hrs : Ck.comp r s = Ck.id M := by
    dsimp only [r, s]
    rw [Ck.comp_smul_left, T.trace_comp_unit, Ck.smul_mul, inv_mul_cancel₀ hdQ, Ck.smul_one]
  have hee : Ck.comp e e = e := by
    dsimp only [e]
    rw [Ck.comp_assoc, ← Ck.comp_assoc r s r, hrs, Ck.id_comp]
  exact ⟨⟨s, r, hrs⟩, ⟨e, s, r, hee, hrs, rfl⟩⟩

/-! ### 3. Full faithfulness reflects isomorphisms and lifts idempotents -/

private theorem ff_reflect_iso_and_idem (C D : QLinCat) (F : QLinFunctor C D)
    (hff : IsFullyFaithful F) :
    (∀ (X Y : C.Obj), Nonempty (QIso D (F.obj X) (F.obj Y)) → Nonempty (QIso C X Y)) ∧
    (∀ (X : C.Obj) (e : D.Hom (F.obj X) (F.obj X)),
      D.comp e e = e →
      ∃ eC : C.Hom X X,
        F.map eC = e ∧ C.comp eC eC = eC ∧
        ∀ eC' : C.Hom X X, F.map eC' = e → eC' = eC) := by
  rcases hff with ⟨hfull, hfaith⟩
  constructor
  · intro X Y ⟨iso⟩
    rcases hfull iso.toFun with ⟨f, hf⟩
    rcases hfull iso.invFun with ⟨g, hg⟩
    have hgf : C.comp g f = C.id X := by
      apply hfaith
      rw [F.map_comp, hg, hf, iso.left_inv, F.map_id]
    have hfg : C.comp f g = C.id Y := by
      apply hfaith
      rw [F.map_comp, hf, hg, iso.right_inv, F.map_id]
    exact ⟨⟨f, g, hgf, hfg⟩⟩
  · intro X e he
    rcases hfull e with ⟨eC, heC⟩
    have hidem : C.comp eC eC = eC := by
      apply hfaith
      rw [F.map_comp, heC, he]
    refine ⟨eC, heC, hidem, ?_⟩
    intro eC' heC'
    exact hfaith eC' eC (heC'.trans heC.symm)

/-! ### 4. Main motive-descent theorem for abelian varieties -/

private theorem motive_descent_abelian_variety
    (AVk AVL Motk MotL : QLinCat) (d : Nat)
    (h1k : QLinFunctor AVk Motk) (h1L : QLinFunctor AVL MotL)
    (T : TracePair Motk MotL d)
    (bcAV : QLinFunctor AVk AVL) (resAV : QLinFunctor AVL AVk)
    (hd : 1 ≤ d)
    (hKar : IsIdempotentComplete AVk)
    (hffk : IsFullyFaithful h1k)
    (hffL : IsFullyFaithful h1L)
    (hcompat_bc : ∀ X : AVk.Obj, Nonempty (QIso MotL (h1L.obj (bcAV.obj X)) (T.bc.obj (h1k.obj X))))
    (hcompat_res : ∀ A : AVL.Obj, Nonempty (QIso Motk (h1k.obj (resAV.obj A)) (T.res.obj (h1L.obj A))))
    (M : Motk.Obj) (A : AVL.Obj)
    (hML : Nonempty (QIso MotL (T.bc.obj M) (h1L.obj A))) :
    IsDirectSummand Motk M (h1k.obj (resAV.obj A)) ∧
    ∃ A0 : AVk.Obj,
      Nonempty (QIso Motk (h1k.obj A0) M) ∧
      Nonempty (QIso AVL (bcAV.obj A0) A) := by
  rcases hML with ⟨iso_bc⟩
  rcases hcompat_res A with ⟨iso_res⟩
  let B : AVk.Obj := resAV.obj A
  let isoR : QIso Motk (T.res.obj (T.bc.obj M)) (h1k.obj B) :=
    qiso_trans (qiso_map T.res iso_bc) (qiso_symm iso_res)
  rcases (trace_direct_summand Motk MotL d T hd M).2 with ⟨e0, s0, r0, _, hr0s0, _⟩
  let s : Motk.Hom M (h1k.obj B) := Motk.comp isoR.toFun s0
  let r : Motk.Hom (h1k.obj B) M := Motk.comp r0 isoR.invFun
  let e : Motk.Hom (h1k.obj B) (h1k.obj B) := Motk.comp s r
  have hrs : Motk.comp r s = Motk.id M := by
    dsimp only [r, s]
    rw [Motk.comp_assoc, ← Motk.comp_assoc isoR.invFun isoR.toFun s0, isoR.left_inv, Motk.id_comp, hr0s0]
  have hee : Motk.comp e e = e := by
    dsimp only [e]
    rw [Motk.comp_assoc, ← Motk.comp_assoc r s r, hrs, Motk.id_comp]
  rcases (ff_reflect_iso_and_idem AVk Motk h1k hffk).2 B e hee with ⟨eB, heB_map, heB_idem, _⟩
  rcases hKar eB heB_idem with ⟨A0, sB, rB, hrBsB, hsBrB⟩
  have hsrB_map : Motk.comp (h1k.map sB) (h1k.map rB) = e := by
    rw [← h1k.map_comp, hsBrB, heB_map]
  let iso_A0_M : QIso Motk (h1k.obj A0) M :=
    { toFun := Motk.comp r (h1k.map sB)
      invFun := Motk.comp (h1k.map rB) s
      left_inv := by
        rw [Motk.comp_assoc, ← Motk.comp_assoc s r (h1k.map sB)]
        change Motk.comp (h1k.map rB) (Motk.comp e (h1k.map sB)) = Motk.id (h1k.obj A0)
        rw [← hsrB_map, Motk.comp_assoc (h1k.map sB) (h1k.map rB) (h1k.map sB),
          ← h1k.map_comp, hrBsB, h1k.map_id, Motk.comp_id,
          ← h1k.map_comp, hrBsB, h1k.map_id]
      right_inv := by
        rw [Motk.comp_assoc, ← Motk.comp_assoc (h1k.map sB) (h1k.map rB) s, hsrB_map]
        change Motk.comp r (Motk.comp (Motk.comp s r) s) = Motk.id M
        rw [Motk.comp_assoc s r s, hrs, Motk.comp_id, hrs] }
  rcases hcompat_bc A0 with ⟨iso_bcA0⟩
  have iso_L_Mot : QIso MotL (h1L.obj (bcAV.obj A0)) (h1L.obj A) :=
    qiso_trans iso_bcA0 (qiso_trans (qiso_map T.bc iso_A0_M) iso_bc)
  have iso_L_AV : Nonempty (QIso AVL (bcAV.obj A0) A) :=
    (ff_reflect_iso_and_idem AVL MotL h1L hffL).1 (bcAV.obj A0) A ⟨iso_L_Mot⟩
  exact ⟨⟨s, r, hrs⟩, ⟨A0, ⟨iso_A0_M⟩, iso_L_AV⟩⟩

/-! ### 5. Concrete `ℚ`-linear trace-splitting realization on `Fin d → ℚ` -/

private theorem ratSum_go_const (d : Nat) (v : ℚ) :
    ∀ (k : Nat) (hk : k ≤ d), ratSum.go d (diagVec d v) k hk = (k : ℚ) * v := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold ratSum.go
    simp
  | succ k ih =>
    intro hk
    unfold ratSum.go
    rw [ih (Nat.le_of_succ_le hk)]
    unfold diagVec
    rw [Nat.cast_succ, add_mul, one_mul]

private theorem concrete_trace_splitting (d : Nat) (hd : 1 ≤ d) :
    (∀ v : ℚ, avgTrace d (diagVec d v) = v) ∧
    (∀ f : Fin d → ℚ, diagVec d (avgTrace d (diagVec d (avgTrace d f))) = diagVec d (avgTrace d f)) := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have havg : ∀ v : ℚ, avgTrace d (diagVec d v) = v := by
    intro v
    unfold avgTrace ratSum
    rw [ratSum_go_const d v d (Nat.le_refl d), ← mul_assoc, inv_mul_cancel₀ hdQ, one_mul]
  exact ⟨havg, fun f => by rw [havg]⟩

end OMA.P_mo_498652

theorem OMA.solution : type_of% @OMA.S_mo_498652.main :=
  ⟨OMA.P_mo_498652.trace_direct_summand,
   OMA.P_mo_498652.ff_reflect_iso_and_idem,
   OMA.P_mo_498652.motive_descent_abelian_variety,
   OMA.P_mo_498652.concrete_trace_splitting⟩
