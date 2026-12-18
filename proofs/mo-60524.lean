import OMAStatements.S_mo_60524

/-!
# Complete First-Principles Proof for `mo-60524`
(*Schemification (schematization?) of locally ringed spaces*)

All six parts of `OMA.S_mo_60524.main` are proved from first principles using only
`OMAStatements.S_mo_60524` (which imports `Mathlib.Init`), with every helper declaration
marked `private` and 100% reachable from `OMA.solution`.
-/

namespace OMA.P_mo_60524

open OMA.S_mo_60524

/-! ## Section 1: Colimit–Schemification Equivalence & Uniqueness -/

private def coconeMapF {C D : Cat} (F : Functor C D) {diag : Diagram C} {Y : C.Obj}
    (c : Cocone diag Y) : Cocone (diag.mapF F) (F.obj Y) where
  leg := fun i => F.map (c.leg i)
  comm := fun e => by
    dsimp [Diagram.mapF]
    rw [← F.map_comp, c.comm e]

private def coconePreimage {S L : Cat} {ι : Functor S L} (ff : FullyFaithful ι)
    {diagS : Diagram S} {Q : L.Obj} (ccQ : Cocone (diagS.mapF ι) Q)
    {Z : S.Obj} (f : L.Hom Q (ι.obj Z)) : Cocone diagS Z where
  leg := fun i => ff.preimage (L.comp f (ccQ.leg i))
  comm := fun {i j} e => by
    have h : ι.map (S.comp (ff.preimage (L.comp f (ccQ.leg j))) (diagS.map e)) =
        L.comp f (ccQ.leg i) := by
      rw [ι.map_comp, ff.map_preimage]
      have hc : L.comp (ccQ.leg j) (ι.map (diagS.map e)) = ccQ.leg i := ccQ.comm e
      exact (L.comp_assoc f (ccQ.leg j) (ι.map (diagS.map e))).symm.trans
        (congrArg (L.comp f) hc)
    calc
      S.comp (ff.preimage (L.comp f (ccQ.leg j))) (diagS.map e)
          = ff.preimage (ι.map (S.comp (ff.preimage (L.comp f (ccQ.leg j))) (diagS.map e))) :=
            (ff.preimage_map _).symm
      _ = ff.preimage (L.comp f (ccQ.leg i)) := congrArg ff.preimage h

private def coconePostComp {C : Cat} {diag : Diagram C} {X Y : C.Obj}
    (c : Cocone diag X) (f : C.Hom X Y) : Cocone diag Y where
  leg := fun i => C.comp f (c.leg i)
  comm := fun e => by rw [← C.comp_assoc, c.comm e]

private def colimitToSchem {S L : Cat} {ι : Functor S L} (ff : FullyFaithful ι)
    {diagS : Diagram S} {Q : L.Obj} {ccQ : Cocone (diagS.mapF ι) Q} (hQ : IsColimit ccQ)
    {Y : S.Obj} {ccY : Cocone diagS Y} (hY : IsColimit ccY) :
    Schemification ι Q Y where
  eta := hQ.desc (coconeMapF ι ccY)
  desc := fun {Z} f => hY.desc (coconePreimage ff ccQ f)
  fac := fun {Z} f => by
    let cZ : Cocone (diagS.mapF ι) (ι.obj Z) := coconePostComp ccQ f
    have h1 : L.comp (ι.map (hY.desc (coconePreimage ff ccQ f))) (hQ.desc (coconeMapF ι ccY)) =
        hQ.desc cZ := by
      apply hQ.uniq cZ
      intro i
      rw [← L.comp_assoc, hQ.fac (coconeMapF ι ccY) i]
      dsimp [coconeMapF, cZ, coconePostComp]
      exact (ι.map_comp (hY.desc (coconePreimage ff ccQ f)) (ccY.leg i)).symm.trans
        ((congrArg ι.map (hY.fac (coconePreimage ff ccQ f) i)).trans
          (ff.map_preimage (L.comp f (ccQ.leg i))))
    have h2 : f = hQ.desc cZ := by
      apply hQ.uniq cZ
      intro i
      rfl
    exact h1.trans h2.symm
  uniq := fun {Z} f g hg => by
    apply hY.uniq (coconePreimage ff ccQ f)
    intro i
    have hmap : ι.map (S.comp g (ccY.leg i)) = L.comp f (ccQ.leg i) := by
      rw [ι.map_comp]
      have hleg : ι.map (ccY.leg i) = L.comp (hQ.desc (coconeMapF ι ccY)) (ccQ.leg i) :=
        (hQ.fac (coconeMapF ι ccY) i).symm
      rw [hleg]
      exact (L.comp_assoc (ι.map g) (hQ.desc (coconeMapF ι ccY)) (ccQ.leg i)).trans
        (congrArg (fun k => L.comp k (ccQ.leg i)) hg)
    calc
      S.comp g (ccY.leg i) = ff.preimage (ι.map (S.comp g (ccY.leg i))) := (ff.preimage_map _).symm
      _ = ff.preimage (L.comp f (ccQ.leg i)) := congrArg ff.preimage hmap

private def schemToColimit {S L : Cat} {ι : Functor S L} (ff : FullyFaithful ι)
    {diagS : Diagram S} {Q : L.Obj} {ccQ : Cocone (diagS.mapF ι) Q} (hQ : IsColimit ccQ)
    {Y : S.Obj} (sch : Schemification ι Q Y) :
    IsColimit (coconePreimage ff ccQ sch.eta) where
  desc := fun c => sch.desc (hQ.desc (coconeMapF ι c))
  fac := fun c i => by
    have hmap : ι.map (S.comp (sch.desc (hQ.desc (coconeMapF ι c)))
        ((coconePreimage ff ccQ sch.eta).leg i)) = ι.map (c.leg i) := by
      dsimp [coconePreimage]
      rw [ι.map_comp, ff.map_preimage]
      exact (L.comp_assoc (ι.map (sch.desc (hQ.desc (coconeMapF ι c)))) sch.eta (ccQ.leg i)).trans
        ((congrArg (fun k => L.comp k (ccQ.leg i)) (sch.fac (hQ.desc (coconeMapF ι c)))).trans
          (hQ.fac (coconeMapF ι c) i))
    calc
      S.comp (sch.desc (hQ.desc (coconeMapF ι c))) ((coconePreimage ff ccQ sch.eta).leg i)
          = ff.preimage (ι.map (S.comp (sch.desc (hQ.desc (coconeMapF ι c)))
              ((coconePreimage ff ccQ sch.eta).leg i))) := (ff.preimage_map _).symm
      _ = ff.preimage (ι.map (c.leg i)) := congrArg ff.preimage hmap
      _ = c.leg i := ff.preimage_map _
  uniq := fun c u hu => by
    apply sch.uniq (hQ.desc (coconeMapF ι c)) u
    apply hQ.uniq (coconeMapF ι c)
    intro i
    have hi := congrArg ι.map (hu i)
    dsimp [coconePreimage] at hi
    rw [ι.map_comp, ff.map_preimage] at hi
    exact (L.comp_assoc (ι.map u) sch.eta (ccQ.leg i)).symm.trans hi

private theorem part1_colimit_iff_schem
    (S L : Cat) (ι : Functor S L) (ff : FullyFaithful ι)
    (diagS : Diagram S) (Q : L.Obj) (ccQ : Cocone (diagS.mapF ι) Q)
    (hQ : IsColimit ccQ) (Y : S.Obj) :
    (∃ ccY : Cocone diagS Y, Nonempty (IsColimit ccY)) ↔ Nonempty (Schemification ι Q Y) := by
  constructor
  · rintro ⟨ccY, ⟨hY⟩⟩
    exact ⟨colimitToSchem ff hQ hY⟩
  · rintro ⟨sch⟩
    exact ⟨coconePreimage ff ccQ sch.eta, ⟨schemToColimit ff hQ sch⟩⟩

private def schemIso {S L : Cat} {ι : Functor S L} {Q : L.Obj} {Y₁ Y₂ : S.Obj}
    (sch₁ : Schemification ι Q Y₁) (sch₂ : Schemification ι Q Y₂) :
    CatIso S Y₁ Y₂ where
  hom := sch₁.desc sch₂.eta
  inv := sch₂.desc sch₁.eta
  hom_inv := by
    have h1 : S.comp (sch₁.desc sch₂.eta) (sch₂.desc sch₁.eta) = sch₂.desc sch₂.eta := by
      apply sch₂.uniq sch₂.eta
      rw [ι.map_comp, ← L.comp_assoc, sch₂.fac, sch₁.fac]
    have h2 : S.id Y₂ = sch₂.desc sch₂.eta := by
      apply sch₂.uniq sch₂.eta
      rw [ι.map_id, L.id_comp]
    exact h1.trans h2.symm
  inv_hom := by
    have h1 : S.comp (sch₂.desc sch₁.eta) (sch₁.desc sch₂.eta) = sch₁.desc sch₁.eta := by
      apply sch₁.uniq sch₁.eta
      rw [ι.map_comp, ← L.comp_assoc, sch₁.fac, sch₂.fac]
    have h2 : S.id Y₁ = sch₁.desc sch₁.eta := by
      apply sch₁.uniq sch₁.eta
      rw [ι.map_id, L.id_comp]
    exact h1.trans h2.symm

/-! ## Section 2: Global-Sections Invariance via Affinization Adjunction -/

private def catIsoComp {C : Cat} {X Y Z : C.Obj}
    (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e₂.hom e₁.hom e₁.inv, e₁.hom_inv, C.comp_id, e₂.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e₁.inv e₂.inv e₂.hom, e₂.inv_hom, C.comp_id, e₁.inv_hom]

private def globalSectionsIso (ctx : AffinizationContext) {Q : ctx.L.Obj} {Y : ctx.S.Obj}
    (sch : Schemification ctx.ι Q Y) :
    CatIso ctx.R_op (ctx.gamma.obj Q) (ctx.gamma.obj (ctx.ι.obj Y)) :=
  let X₁ := ctx.gamma.obj Q
  let X₂ := ctx.gamma.obj (ctx.ι.obj Y)
  let h : ctx.R_op.Hom X₁ X₂ :=
    ctx.adj.toLeft (ctx.L.comp (ctx.adj.toRight (ctx.R_op.id X₂)) sch.eta)
  let k : ctx.R_op.Hom X₂ X₁ :=
    ctx.adj.toLeft (ctx.ι.map (sch.desc (ctx.adj.toRight (ctx.R_op.id X₁))))
  { hom := h
    inv := k
    inv_hom := by
      have hR : ctx.adj.toRight (ctx.R_op.comp k h) = ctx.adj.toRight (ctx.R_op.id X₁) := by
        rw [ctx.adj.nat_right]
        dsimp [h]
        rw [ctx.adj.right_inv, ctx.L.comp_assoc]
        have hnat : ctx.L.comp (ctx.ι.map (ctx.spec.map k)) (ctx.adj.toRight (ctx.R_op.id X₂)) =
            ctx.adj.toRight (ctx.R_op.comp k (ctx.R_op.id X₂)) :=
          (ctx.adj.nat_right k (ctx.R_op.id X₂)).symm
        rw [hnat, ctx.R_op.comp_id]
        dsimp [k]
        rw [ctx.adj.right_inv, sch.fac]
      calc
        ctx.R_op.comp k h = ctx.adj.toLeft (ctx.adj.toRight (ctx.R_op.comp k h)) :=
          (ctx.adj.left_inv _).symm
        _ = ctx.adj.toLeft (ctx.adj.toRight (ctx.R_op.id X₁)) := congrArg ctx.adj.toLeft hR
        _ = ctx.R_op.id X₁ := ctx.adj.left_inv _
    hom_inv := by
      have hS : ctx.S.comp (ctx.spec.map h) (sch.desc (ctx.adj.toRight (ctx.R_op.id X₁))) =
          ctx.ι_ff.preimage (ctx.adj.toRight (ctx.R_op.id X₂)) := by
        have h1 : ctx.S.comp (ctx.spec.map h) (sch.desc (ctx.adj.toRight (ctx.R_op.id X₁))) =
            sch.desc (ctx.L.comp (ctx.adj.toRight (ctx.R_op.id X₂)) sch.eta) := by
          apply sch.uniq
          rw [ctx.ι.map_comp, ← ctx.L.comp_assoc, sch.fac]
          have hnat : ctx.L.comp (ctx.ι.map (ctx.spec.map h)) (ctx.adj.toRight (ctx.R_op.id X₁)) =
              ctx.adj.toRight (ctx.R_op.comp h (ctx.R_op.id X₁)) :=
            (ctx.adj.nat_right h (ctx.R_op.id X₁)).symm
          rw [hnat, ctx.R_op.comp_id]
          dsimp [h]
          exact ctx.adj.right_inv _
        have h2 : ctx.ι_ff.preimage (ctx.adj.toRight (ctx.R_op.id X₂)) =
            sch.desc (ctx.L.comp (ctx.adj.toRight (ctx.R_op.id X₂)) sch.eta) := by
          apply sch.uniq
          rw [ctx.ι_ff.map_preimage]
        exact h1.trans h2.symm
      have hR : ctx.adj.toRight (ctx.R_op.comp h k) = ctx.adj.toRight (ctx.R_op.id X₂) := by
        rw [ctx.adj.nat_right]
        dsimp [k]
        rw [ctx.adj.right_inv, ← ctx.ι.map_comp, hS, ctx.ι_ff.map_preimage]
      calc
        ctx.R_op.comp h k = ctx.adj.toLeft (ctx.adj.toRight (ctx.R_op.comp h k)) :=
          (ctx.adj.left_inv _).symm
        _ = ctx.adj.toLeft (ctx.adj.toRight (ctx.R_op.id X₂)) := congrArg ctx.adj.toLeft hR
        _ = ctx.R_op.id X₂ := ctx.adj.left_inv _ }

private def gammaSpecIso (ctx : AffinizationContext) (A : ctx.R_op.Obj) :
    CatIso ctx.R_op (ctx.gamma.obj (ctx.ι.obj (ctx.spec.obj A))) A :=
  let X := ctx.gamma.obj (ctx.ι.obj (ctx.spec.obj A))
  let h : ctx.R_op.Hom X A := ctx.adj.toLeft (ctx.ι.map (ctx.spec.map (ctx.R_op.id A)))
  let k : ctx.R_op.Hom A X := ctx.spec_ff.preimage (ctx.ι_ff.preimage (ctx.adj.toRight (ctx.R_op.id X)))
  { hom := h
    inv := k
    inv_hom := by
      have hR : ctx.adj.toRight (ctx.R_op.comp k h) = ctx.adj.toRight (ctx.R_op.id X) := by
        rw [ctx.adj.nat_right]
        dsimp [h, k]
        rw [ctx.adj.right_inv, ctx.spec_ff.map_preimage, ctx.ι_ff.map_preimage,
          ctx.spec.map_id, ctx.ι.map_id, ctx.L.comp_id]
      calc
        ctx.R_op.comp k h = ctx.adj.toLeft (ctx.adj.toRight (ctx.R_op.comp k h)) :=
          (ctx.adj.left_inv _).symm
        _ = ctx.adj.toLeft (ctx.adj.toRight (ctx.R_op.id X)) := congrArg ctx.adj.toLeft hR
        _ = ctx.R_op.id X := ctx.adj.left_inv _
    hom_inv := by
      have hL : ctx.ι.map (ctx.spec.map (ctx.R_op.comp h k)) =
          ctx.ι.map (ctx.spec.map (ctx.R_op.id A)) := by
        rw [ctx.spec.map_comp, ctx.ι.map_comp]
        dsimp [k]
        rw [ctx.spec_ff.map_preimage, ctx.ι_ff.map_preimage]
        have hnat : ctx.L.comp (ctx.ι.map (ctx.spec.map h)) (ctx.adj.toRight (ctx.R_op.id X)) =
            ctx.adj.toRight (ctx.R_op.comp h (ctx.R_op.id X)) :=
          (ctx.adj.nat_right h (ctx.R_op.id X)).symm
        rw [hnat, ctx.R_op.comp_id]
        dsimp [h]
        exact ctx.adj.right_inv _
      have hS : ctx.spec.map (ctx.R_op.comp h k) = ctx.spec.map (ctx.R_op.id A) := by
        calc
          ctx.spec.map (ctx.R_op.comp h k) =
              ctx.ι_ff.preimage (ctx.ι.map (ctx.spec.map (ctx.R_op.comp h k))) :=
            (ctx.ι_ff.preimage_map _).symm
          _ = ctx.ι_ff.preimage (ctx.ι.map (ctx.spec.map (ctx.R_op.id A))) :=
            congrArg ctx.ι_ff.preimage hL
          _ = ctx.spec.map (ctx.R_op.id A) := ctx.ι_ff.preimage_map _
      calc
        ctx.R_op.comp h k = ctx.spec_ff.preimage (ctx.spec.map (ctx.R_op.comp h k)) :=
          (ctx.spec_ff.preimage_map _).symm
        _ = ctx.spec_ff.preimage (ctx.spec.map (ctx.R_op.id A)) :=
          congrArg ctx.spec_ff.preimage hS
        _ = ctx.R_op.id A := ctx.spec_ff.preimage_map _ }

private theorem part2_global_sections_inv (ctx : AffinizationContext)
    (Q : ctx.L.Obj) (Y : ctx.S.Obj) (sch : Schemification ctx.ι Q Y) :
    Nonempty (CatIso ctx.R_op (ctx.gamma.obj Q) (ctx.gamma.obj (ctx.ι.obj Y))) ∧
    (∀ A : ctx.R_op.Obj, Y = ctx.spec.obj A →
      Nonempty (CatIso ctx.R_op (ctx.gamma.obj Q) A)) := by
  refine ⟨⟨globalSectionsIso ctx sch⟩, ?_⟩
  intro A hY
  subst hY
  exact ⟨catIsoComp (globalSectionsIso ctx sch) (gammaSpecIso ctx A)⟩

/-! ## Section 3: Gluing Criterion for Locally Schemifiable LRS -/

private theorem part3_gluing_criterion
    (S L : Cat) (ι : Functor S L) (diagL : Diagram L) (diagS : Diagram S)
    (cd : CoverSchemData ι diagL diagS)
    (Q : L.Obj) (ccQ : Cocone diagL Q) (Y : S.Obj) (ccY : Cocone diagS Y)
    (hQ : IsColimit ccQ) (hY : IsColimit ccY) :
    Nonempty (Schemification ι Q Y) := by
  rcases diagL with ⟨IL, EL, objL, mapL⟩
  rcases diagS with ⟨IS, ES, objS, mapS⟩
  rcases cd with ⟨hI, hEdge, sch, nat⟩
  dsimp at hI hEdge sch nat
  cases hI
  have hE : ES = EL := funext fun i => funext fun j => hEdge i j
  cases hE
  dsimp at sch nat
  let diagL' : Diagram L := ⟨IL, EL, objL, mapL⟩
  let diagS' : Diagram S := ⟨IL, EL, objS, mapS⟩
  let cY_L : Cocone diagL' (ι.obj Y) :=
    { leg := fun i => L.comp (ι.map (ccY.leg i)) (sch i).eta
      comm := fun {i j} e => by
        rw [← L.comp_assoc, ← nat e, L.comp_assoc, ← ι.map_comp, ccY.comm e] }
  let eta0 : L.Hom Q (ι.obj Y) := hQ.desc cY_L
  let mkCoconeS : ∀ {Z : S.Obj}, L.Hom Q (ι.obj Z) → Cocone diagS' Z := fun {Z} f =>
    { leg := fun i => (sch i).desc (L.comp f (ccQ.leg i))
      comm := fun {i j} e => by
        apply (sch i).uniq
        rw [ι.map_comp, ← L.comp_assoc, nat e, L.comp_assoc, (sch j).fac, ← L.comp_assoc,
          ccQ.comm e] }
  refine ⟨{ eta := eta0
            desc := fun f => hY.desc (mkCoconeS f)
            fac := fun {Z} f => by
              let cZ : Cocone diagL' (ι.obj Z) := coconePostComp ccQ f
              have h1 : L.comp (ι.map (hY.desc (mkCoconeS f))) eta0 = hQ.desc cZ := by
                apply hQ.uniq cZ
                intro i
                rw [← L.comp_assoc]
                have hfac : L.comp eta0 (ccQ.leg i) = cY_L.leg i := hQ.fac cY_L i
                rw [hfac]
                dsimp [cY_L, cZ, coconePostComp]
                rw [L.comp_assoc, ← ι.map_comp, hY.fac (mkCoconeS f) i]
                dsimp [mkCoconeS]
                exact (sch i).fac (L.comp f (ccQ.leg i))
              have h2 : f = hQ.desc cZ := by
                apply hQ.uniq cZ
                intro i
                rfl
              exact h1.trans h2.symm
            uniq := fun {Z} f g hg => by
              apply hY.uniq (mkCoconeS f) g
              intro i
              dsimp [mkCoconeS]
              apply (sch i).uniq
              rw [ι.map_comp, ← L.comp_assoc]
              have hfac : L.comp (ι.map (ccY.leg i)) (sch i).eta = L.comp eta0 (ccQ.leg i) :=
                (hQ.fac cY_L i).symm
              rw [hfac, L.comp_assoc, hg] }⟩

/-! ## Section 4: Classical Variety Schemification (`mSpec → Spec`) & Localization -/

private theorem cring_mul_zero (A : CRing) (a : A.R) : A.mul a A.zero = A.zero := by
  have h : A.add (A.mul a A.zero) (A.mul a A.zero) = A.add (A.mul a A.zero) A.zero := by
    rw [← A.left_distrib, A.zero_add, A.add_comm (A.mul a A.zero) A.zero, A.zero_add]
  have h2 := congrArg (A.add (A.neg (A.mul a A.zero))) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem cring_mul_one (A : CRing) (a : A.R) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private theorem cring_add_zero (A : CRing) (a : A.R) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ideal_mem_listSum_zipWith {A : CRing} (I : Ideal A) :
    ∀ (cs fs : List A.R), (∀ f, f ∈ fs → I.mem f) →
      I.mem (A.listSum (List.zipWith A.mul cs fs))
  | [], [], _ => I.mem_zero
  | [], _ :: _, _ => I.mem_zero
  | _ :: _, [], _ => I.mem_zero
  | c :: cs, f :: fs, h => by
    dsimp [List.zipWith, CRing.listSum]
    apply I.mem_add
    · exact I.mem_mul c (h f (List.Mem.head fs))
    · exact ideal_mem_listSum_zipWith I cs fs (fun g hg => h g (List.Mem.tail f hg))

private theorem generatesUnit_exists_not_mem {A : CRing} {fs : List A.R}
    (hgen : GeneratesUnit A fs) (I : Ideal A) (hI : ¬ I.mem A.one) :
    ∃ f, f ∈ fs ∧ ¬ I.mem f := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ f, f ∈ fs → I.mem f := by
    intro f hf
    apply Classical.byContradiction
    intro hnot
    exact hno ⟨f, hf, hnot⟩
  rcases hgen with ⟨cs, _, hsum⟩
  have hone : I.mem A.one := by
    rw [← hsum]
    exact ideal_mem_listSum_zipWith I cs fs hall
  exact hI hone

private theorem maximal_is_prime {A : CRing} {M : Ideal A} (hM : IsMaximal M) : IsPrime M := by
  refine ⟨hM.1, ?_⟩
  intro a b hab
  cases Classical.em (M.mem a) with
  | inl ha => exact Or.inl ha
  | inr hna =>
    right
    let J : Ideal A :=
      { mem := fun x => ∃ m r : A.R, M.mem m ∧ x = A.add m (A.mul r a)
        mem_zero := ⟨A.zero, A.zero, M.mem_zero, by
          rw [A.mul_comm, cring_mul_zero, A.zero_add]⟩
        mem_add := fun {x y} hx hy => by
          rcases hx with ⟨m₁, r₁, hm₁, rfl⟩
          rcases hy with ⟨m₂, r₂, hm₂, rfl⟩
          refine ⟨A.add m₁ m₂, A.add r₁ r₂, M.mem_add hm₁ hm₂, ?_⟩
          rw [A.mul_comm (A.add r₁ r₂) a, A.left_distrib, A.mul_comm a r₁, A.mul_comm a r₂]
          rw [A.add_assoc, ← A.add_assoc (A.mul r₁ a) m₂ (A.mul r₂ a),
            A.add_comm (A.mul r₁ a) m₂, A.add_assoc, ← A.add_assoc m₁ m₂]
        mem_mul := fun s {x} hx => by
          rcases hx with ⟨m, r, hm, rfl⟩
          refine ⟨A.mul s m, A.mul s r, M.mem_mul s hm, ?_⟩
          rw [A.left_distrib, A.mul_assoc] }
    have hMJ : ∀ x, M.mem x → J.mem x := fun x hx =>
      ⟨x, A.zero, hx, by rw [A.mul_comm, cring_mul_zero, cring_add_zero]⟩
    cases hM.2 J hMJ with
    | inl hone =>
      rcases hone with ⟨m, r, hm, h1⟩
      have hb : b = A.add (A.mul b m) (A.mul r (A.mul a b)) := by
        calc
          b = A.mul b A.one := (cring_mul_one A b).symm
          _ = A.mul b (A.add m (A.mul r a)) := congrArg (A.mul b) h1
          _ = A.add (A.mul b m) (A.mul b (A.mul r a)) := A.left_distrib b m (A.mul r a)
          _ = A.add (A.mul b m) (A.mul r (A.mul a b)) := by
            congr 1
            rw [A.mul_comm b (A.mul r a), A.mul_assoc, A.mul_comm a b]
      rw [hb]
      exact M.mem_add (M.mem_mul b hm) (M.mem_mul r hab)
    | inr hJM =>
      have haJ : J.mem a := ⟨A.zero, A.one, M.mem_zero, by rw [A.one_mul, A.zero_add]⟩
      exact False.elim (hna (hJM a haJ))

private theorem cring_pow_unit_inv (B : CRing) (x u : B.R) (hu : B.mul x u = B.one) :
    ∀ n : Nat, B.mul (B.pow x n) (B.pow u n) = B.one
  | 0 => B.one_mul B.one
  | n + 1 => by
    dsimp [CRing.pow]
    calc
      B.mul (B.mul (B.pow x n) x) (B.mul (B.pow u n) u)
          = B.mul (B.pow x n) (B.mul x (B.mul (B.pow u n) u)) := B.mul_assoc _ _ _
      _ = B.mul (B.pow x n) (B.mul (B.pow u n) (B.mul x u)) := by
          congr 1
          rw [← B.mul_assoc, B.mul_comm x (B.pow u n), B.mul_assoc]
      _ = B.mul (B.mul (B.pow x n) (B.pow u n)) (B.mul x u) := (B.mul_assoc _ _ _).symm
      _ = B.mul B.one B.one := by rw [cring_pow_unit_inv B x u hu n, hu]
      _ = B.one := B.one_mul B.one

private theorem part4_classical_variety :
    (∀ (A : CRing) (fs : List A.R),
      GeneratesUnit A fs →
      (∀ P : Ideal A, IsPrime P → ∃ f, f ∈ fs ∧ SpecOpen f P) ∧
      (∀ M : Ideal A, IsMaximal M → ∃ f, f ∈ fs ∧ MSpecOpen f M)) ∧
    (∀ (A : CRing), IsJacobsonPrincipal A →
      ∀ f : A.R, (∀ M : Ideal A, ¬ MSpecOpen f M) ↔ (∀ P : Ideal A, ¬ SpecOpen f P)) ∧
    (∀ (A B : CRing) (f : A.R) (φ₁ φ₂ : LocCarrier A f → B.R) (u : B.R),
      (∀ a : A.R, φ₁ (locMk A f a) = φ₂ (locMk A f a)) →
      (∀ p : A.R × Nat,
        B.mul (φ₁ (Quot.mk (LocRel A f) p)) (B.pow (φ₁ (locMk A f f)) p.2) =
          φ₁ (locMk A f p.1)) →
      (∀ p : A.R × Nat,
        B.mul (φ₂ (Quot.mk (LocRel A f) p)) (B.pow (φ₂ (locMk A f f)) p.2) =
          φ₂ (locMk A f p.1)) →
      B.mul (φ₁ (locMk A f f)) u = B.one →
      ∀ x : LocCarrier A f, φ₁ x = φ₂ x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A fs hgen
    constructor
    · intro P hP
      rcases generatesUnit_exists_not_mem hgen P hP.1 with ⟨f, hf, hnot⟩
      exact ⟨f, hf, hP, hnot⟩
    · intro M hM
      rcases generatesUnit_exists_not_mem hgen M hM.1 with ⟨f, hf, hnot⟩
      exact ⟨f, hf, hM, hnot⟩
  · intro A hJac f
    constructor
    · intro hM P hP
      have hallM : ∀ M : Ideal A, IsMaximal M → M.mem f := by
        intro M hMax
        apply Classical.byContradiction
        intro hnot
        exact hM M ⟨hMax, hnot⟩
      exact hP.2 (hJac f hallM P hP.1)
    · intro hP M hM
      exact hP M ⟨maximal_is_prime hM.1, hM.2⟩
  · intro A B f φ₁ φ₂ u hagree h1 h2 hu x
    induction x using Quot.ind with
    | _ p =>
      have hpow : B.mul (B.pow (φ₁ (locMk A f f)) p.2) (B.pow u p.2) = B.one :=
        cring_pow_unit_inv B (φ₁ (locMk A f f)) u hu p.2
      have h1' : φ₁ (Quot.mk (LocRel A f) p) = B.mul (φ₁ (locMk A f p.1)) (B.pow u p.2) := by
        calc
          φ₁ (Quot.mk (LocRel A f) p)
              = B.mul (φ₁ (Quot.mk (LocRel A f) p)) B.one := (cring_mul_one B _).symm
          _ = B.mul (φ₁ (Quot.mk (LocRel A f) p))
                (B.mul (B.pow (φ₁ (locMk A f f)) p.2) (B.pow u p.2)) := by rw [hpow]
          _ = B.mul (B.mul (φ₁ (Quot.mk (LocRel A f) p)) (B.pow (φ₁ (locMk A f f)) p.2))
                (B.pow u p.2) := (B.mul_assoc _ _ _).symm
          _ = B.mul (φ₁ (locMk A f p.1)) (B.pow u p.2) := by rw [h1 p]
      have h2' : φ₂ (Quot.mk (LocRel A f) p) = B.mul (φ₂ (locMk A f p.1)) (B.pow u p.2) := by
        have hf2 : φ₂ (locMk A f f) = φ₁ (locMk A f f) := (hagree f).symm
        calc
          φ₂ (Quot.mk (LocRel A f) p)
              = B.mul (φ₂ (Quot.mk (LocRel A f) p)) B.one := (cring_mul_one B _).symm
          _ = B.mul (φ₂ (Quot.mk (LocRel A f) p))
                (B.mul (B.pow (φ₁ (locMk A f f)) p.2) (B.pow u p.2)) := by rw [hpow]
          _ = B.mul (B.mul (φ₂ (Quot.mk (LocRel A f) p)) (B.pow (φ₂ (locMk A f f)) p.2))
                (B.pow u p.2) := by rw [hf2, ← B.mul_assoc]
          _ = B.mul (φ₂ (locMk A f p.1)) (B.pow u p.2) := by rw [h2 p]
      rw [h1', h2', hagree p.1]

/-! ## Section 5a: `ℤ` is Jacobson (via Euclid's Factorial Prime) -/

private def natFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

private theorem natFact_pos : ∀ k : Nat, 0 < natFact k
  | 0 => Nat.zero_lt_one
  | k + 1 => Nat.mul_pos (Nat.succ_pos k) (natFact_pos k)

private theorem dvd_natFact : ∀ {k d : Nat}, 1 ≤ d → d ≤ k → d ∣ natFact k
  | 0, d, h1, h2 => by omega
  | k + 1, d, h1, h2 => by
    by_cases heq : d = k + 1
    · subst heq
      exact ⟨natFact k, rfl⟩
    · have hle : d ≤ k := by omega
      rcases dvd_natFact h1 hle with ⟨q, hq⟩
      refine ⟨(k + 1) * q, ?_⟩
      dsimp [natFact]
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (k + 1) d, Nat.mul_assoc]

private def IsNatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private def minDivAux (m d : Nat) : Nat :=
  if _ : d < m then
    if d ∣ m then d else minDivAux m (d + 1)
  else m
termination_by m - d

private theorem minDivAux_ge (m d : Nat) (hdm : d ≤ m) : d ≤ minDivAux m d := by
  unfold minDivAux
  split
  · rename_i hlt
    split
    · exact Nat.le_refl d
    · exact Nat.le_trans (Nat.le_succ d) (minDivAux_ge m (d + 1) hlt)
  · exact hdm
termination_by m - d

private theorem minDivAux_dvd (m d : Nat) : minDivAux m d ∣ m := by
  unfold minDivAux
  split
  · split
    · assumption
    · exact minDivAux_dvd m (d + 1)
  · exact Nat.dvd_refl m
termination_by m - d

private theorem minDivAux_least (m d : Nat) (hdm : d ≤ m) :
    ∀ k : Nat, d ≤ k → k ∣ m → minDivAux m d ≤ k := by
  unfold minDivAux
  split
  · rename_i hlt
    split
    · intro k hdk _
      exact hdk
    · rename_i hndvd
      intro k hdk hkm
      have hne : d ≠ k := fun heq => hndvd (heq ▸ hkm)
      have hsucc : d + 1 ≤ k := by omega
      exact minDivAux_least m (d + 1) hlt k hsucc hkm
  · intro k hdk _
    omega
termination_by m - d

private theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ p : Nat, IsNatPrime p ∧ p ∣ m := by
  let p := minDivAux m 2
  have hp2 : 2 ≤ p := minDivAux_ge m 2 hm
  have hpm : p ∣ m := minDivAux_dvd m 2
  refine ⟨p, ⟨hp2, ?_⟩, hpm⟩
  intro d hdp
  have hd_pos : 0 < d := by
    cases d with
    | zero =>
      rcases hdp with ⟨q, hq⟩
      rw [Nat.zero_mul] at hq
      omega
    | succ d' => exact Nat.succ_pos d'
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hd2 : 2 ≤ d := by omega
    have hdm : d ∣ m := Nat.dvd_trans hdp hpm
    have hple : p ≤ d := minDivAux_least m 2 hm d hd2 hdm
    have hdle : d ≤ p := Nat.le_of_dvd (by omega) hdp
    omega

private def bezoutNat (a b : Nat) : Int × Int :=
  if _hb : b = 0 then (1, 0)
  else
    let res := bezoutNat b (a % b)
    (res.2, res.1 - Int.ofNat (a / b) * res.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

private theorem bezoutNat_spec (a b : Nat) :
    Int.ofNat a * (bezoutNat a b).1 + Int.ofNat b * (bezoutNat a b).2 =
      Int.ofNat (Nat.gcd a b) := by
  unfold bezoutNat
  split
  · rename_i hb
    subst hb
    simp [Nat.gcd_zero_right]
  · have ih := bezoutNat_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    rw [hgcd, ← ih]
    dsimp
    have hdivNat : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have : Int.ofNat (b * (a / b) + a % b) = Int.ofNat a := congrArg Int.ofNat hdivNat
      simpa using this.symm
    let x := (bezoutNat b (a % b)).1
    let y := (bezoutNat b (a % b)).2
    change (a : Int) * y + (b : Int) * (x - ((a / b : Nat) : Int) * y) =
      (b : Int) * x + ((a % b : Nat) : Int) * y
    rw [hdiv, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    omega
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero (by assumption))

private def intPrincipalIdeal (p : Nat) : Ideal cringInt where
  mem := fun x => Int.ofNat p ∣ x
  mem_zero := ⟨0, by simp [cringInt]⟩
  mem_add := fun {x y} hx hy => by
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    exact ⟨a + b, by dsimp [cringInt]; rw [Int.mul_add]⟩
  mem_mul := fun r {x} hx => by
    change Int at r
    rcases hx with ⟨a, rfl⟩
    exact ⟨r * a, by
      dsimp [cringInt]
      rw [← Int.mul_assoc, Int.mul_comm r (p : Int), Int.mul_assoc]⟩

private theorem intPrincipalIdeal_maximal {p : Nat} (hp : IsNatPrime p) :
    IsMaximal (intPrincipalIdeal p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hk' : (Int.ofNat p).natAbs * k.natAbs = 1 := by
      have := congrArg Int.natAbs hk.symm
      rw [Int.natAbs_mul] at this
      exact this
    have hp1 : p ∣ 1 := ⟨k.natAbs, by simpa using hk'.symm⟩
    have hle : p ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hp1
    have := hp.1
    omega
  · intro J hPJ
    cases Classical.em (∀ x : Int, J.mem x → (intPrincipalIdeal p).mem x) with
    | inl hle => exact Or.inr hle
    | inr hnot =>
      left
      have hex : ∃ a : Int, J.mem a ∧ ¬ (Int.ofNat p ∣ a) := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro x hx
        apply Classical.byContradiction
        intro hndvd
        exact hno ⟨x, hx, hndvd⟩
      rcases hex with ⟨a, haJ, hndvd⟩
      have hndvdNat : ¬ (p ∣ a.natAbs) := by
        intro hpa
        rcases hpa with ⟨q, hq⟩
        apply hndvd
        cases Int.natAbs_eq a with
        | inl hpos =>
          exact ⟨Int.ofNat q, by rw [hpos, hq]; rfl⟩
        | inr hneg =>
          refine ⟨-Int.ofNat q, ?_⟩
          rw [hneg, hq, Int.mul_neg]
          rfl
      have hgcd1 : Nat.gcd p a.natAbs = 1 := by
        cases hp.2 (Nat.gcd p a.natAbs) (Nat.gcd_dvd_left p a.natAbs) with
        | inl h1 => exact h1
        | inr hgp =>
          exact False.elim (hndvdNat (hgp ▸ Nat.gcd_dvd_right p a.natAbs))
      have hbez := bezoutNat_spec p a.natAbs
      rw [hgcd1] at hbez
      let u := (bezoutNat p a.natAbs).1
      let v := (bezoutNat p a.natAbs).2
      have hpJ : J.mem (Int.ofNat p) := hPJ (Int.ofNat p) ⟨1, by simp⟩
      have haAbsJ : J.mem (Int.ofNat a.natAbs) := by
        cases Int.natAbs_eq a with
        | inl hpos => exact hpos ▸ haJ
        | inr hneg =>
          have hneg1 : Int.ofNat a.natAbs = cringInt.mul (-1 : Int) a := by
            dsimp [cringInt]; omega
          rw [hneg1]
          exact J.mem_mul (-1 : Int) haJ
      have h1J : J.mem ((p : Int) * u + (a.natAbs : Int) * v) := by
        have ht1 : J.mem (cringInt.mul u (p : Int)) := J.mem_mul u hpJ
        have ht2 : J.mem (cringInt.mul v (a.natAbs : Int)) := J.mem_mul v haAbsJ
        have hsum : J.mem (u * (p : Int) + v * (a.natAbs : Int)) := J.mem_add ht1 ht2
        have heq : u * (p : Int) + v * (a.natAbs : Int) = (p : Int) * u + (a.natAbs : Int) * v := by
          rw [Int.mul_comm u (p : Int), Int.mul_comm v (a.natAbs : Int)]
        exact heq ▸ hsum
      have h1eq : Int.ofNat p * u + Int.ofNat a.natAbs * v = cringInt.one := by
        simpa [cringInt] using hbez
      exact h1eq ▸ h1J

private theorem part5a_int_jacobson : IsJacobsonPrincipal cringInt := by
  intro n hM P _
  change Int at n
  by_cases hn0 : n = 0
  · subst hn0
    exact P.mem_zero
  · exfalso
    have hnpos : 1 ≤ n.natAbs := by
      cases n with
      | ofNat k =>
        cases k with
        | zero => exact False.elim (hn0 rfl)
        | succ k' => exact Nat.succ_pos k'
      | negSucc k => exact Nat.succ_pos k
    have hm2 : 2 ≤ natFact (n : Int).natAbs + 1 := by
      have := natFact_pos (n : Int).natAbs
      omega
    rcases exists_prime_dvd (natFact (n : Int).natAbs + 1) hm2 with ⟨p, hp, hpm⟩
    have hpn : Int.ofNat p ∣ (n : Int) :=
      hM (intPrincipalIdeal p) (intPrincipalIdeal_maximal hp)
    have hpnNat : p ∣ (n : Int).natAbs := by
      rcases hpn with ⟨q, hq⟩
      exact ⟨q.natAbs, by
        have := congrArg Int.natAbs hq
        rw [Int.natAbs_mul] at this
        simpa using this⟩
    have hple : p ≤ (n : Int).natAbs := Nat.le_of_dvd (by omega) hpnNat
    have hpFact : p ∣ natFact (n : Int).natAbs := dvd_natFact (by have := hp.1; omega) hple
    have hp1 : p ∣ 1 := by
      rcases hpFact with ⟨a, ha⟩
      rcases hpm with ⟨b, hb⟩
      have hdiff : p * (b - a) = 1 := by
        rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
        omega
      exact ⟨b - a, hdiff.symm⟩
    have := Nat.le_of_dvd Nat.zero_lt_one hp1
    have := hp.1
    omega

/-! ## Section 5b: Concrete Local Ring `ℤ_{(2)}` (Non-Jacobson) -/

private def oddMul (d e : OddNat) : OddNat :=
  ⟨d.val * e.val, by rw [Nat.mul_mod, d.property, e.property]⟩

private theorem odd_pos (d : OddNat) : 0 < d.val := by
  have := d.property
  omega

private theorem odd_int_ne_zero (d : OddNat) : Int.ofNat d.val ≠ 0 := by
  have hpos := odd_pos d
  intro h
  have : d.val = 0 := Int.ofNat.inj h
  omega

private theorem z2Rel_refl (p : ZLoc2Pair) : ZLoc2Rel p p := rfl

private theorem z2Rel_symm {p q : ZLoc2Pair} (h : ZLoc2Rel p q) : ZLoc2Rel q p := h.symm

private theorem z2Rel_trans {p q r : ZLoc2Pair}
    (h1 : ZLoc2Rel p q) (h2 : ZLoc2Rel q r) : ZLoc2Rel p r := by
  rcases p with ⟨pa, ⟨pd, hpd⟩⟩
  rcases q with ⟨qa, ⟨qd, hqd⟩⟩
  rcases r with ⟨ra, ⟨rd, hrd⟩⟩
  dsimp [ZLoc2Rel] at h1 h2 ⊢
  have hmul : (pa * (rd : Int)) * (qd : Int) = (ra * (pd : Int)) * (qd : Int) := by
    calc
      (pa * (rd : Int)) * (qd : Int)
          = (pa * (qd : Int)) * (rd : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (rd : Int) (qd : Int), ← Int.mul_assoc]
      _ = (qa * (pd : Int)) * (rd : Int) := by rw [h1]
      _ = (qa * (rd : Int)) * (pd : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (pd : Int) (rd : Int), ← Int.mul_assoc]
      _ = (ra * (qd : Int)) * (pd : Int) := by rw [h2]
      _ = (ra * (pd : Int)) * (qd : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (qd : Int) (pd : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (odd_int_ne_zero ⟨qd, hqd⟩) hmul

private theorem z2_quot_exact {p q : ZLoc2Pair}
    (h : Quot.mk ZLoc2Rel p = Quot.mk ZLoc2Rel q) : ZLoc2Rel p q := by
  let P : ZLoc2Carrier → Prop :=
    Quot.lift (fun x => ZLoc2Rel p x) (fun x y hxy =>
      propext ⟨fun hpx => z2Rel_trans hpx hxy, fun hpy => z2Rel_trans hpy (z2Rel_symm hxy)⟩)
  have hP : P (Quot.mk ZLoc2Rel q) := h ▸ z2Rel_refl p
  exact hP

private def z2AddPair (p q : ZLoc2Pair) : ZLoc2Pair :=
  (p.1 * Int.ofNat q.2.val + q.1 * Int.ofNat p.2.val, oddMul p.2 q.2)

private def z2NegPair (p : ZLoc2Pair) : ZLoc2Pair :=
  (-p.1, p.2)

private def z2MulPair (p q : ZLoc2Pair) : ZLoc2Pair :=
  (p.1 * q.1, oddMul p.2 q.2)

private theorem z2AddPair_resp_left {p₁ p₂ : ZLoc2Pair} (q : ZLoc2Pair)
    (h : ZLoc2Rel p₁ p₂) : ZLoc2Rel (z2AddPair p₁ q) (z2AddPair p₂ q) := by
  rcases p₁ with ⟨a₁, ⟨d₁, _⟩⟩; rcases p₂ with ⟨a₂, ⟨d₂, _⟩⟩; rcases q with ⟨b, ⟨e, _⟩⟩
  dsimp [ZLoc2Rel, z2AddPair, oddMul] at h ⊢
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · calc
      a₁ * (e : Int) * ((d₂ : Int) * (e : Int))
          = (a₁ * (d₂ : Int)) * ((e : Int) * (e : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (e : Int) (d₂ : Int),
              Int.mul_comm (e : Int) (d₂ : Int), Int.mul_assoc, ← Int.mul_assoc]
      _ = (a₂ * (d₁ : Int)) * ((e : Int) * (e : Int)) := by rw [h]
      _ = a₂ * (e : Int) * ((d₁ : Int) * (e : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (d₁ : Int) (e : Int),
              Int.mul_comm (d₁ : Int) (e : Int), Int.mul_assoc, ← Int.mul_assoc,
              Int.mul_comm (e : Int) (d₁ : Int)]
  · rw [Int.mul_assoc, ← Int.mul_assoc (d₁ : Int),
      Int.mul_comm (d₁ : Int) (d₂ : Int), Int.mul_assoc, ← Int.mul_assoc]

private theorem z2AddPair_resp_right (p : ZLoc2Pair) {q₁ q₂ : ZLoc2Pair}
    (h : ZLoc2Rel q₁ q₂) : ZLoc2Rel (z2AddPair p q₁) (z2AddPair p q₂) := by
  rcases p with ⟨a, ⟨d, _⟩⟩; rcases q₁ with ⟨b₁, ⟨e₁, _⟩⟩; rcases q₂ with ⟨b₂, ⟨e₂, _⟩⟩
  dsimp [ZLoc2Rel, z2AddPair, oddMul] at h ⊢
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · rw [Int.mul_assoc, ← Int.mul_assoc (e₁ : Int),
      Int.mul_comm (e₁ : Int) (d : Int), Int.mul_assoc,
      Int.mul_comm (e₁ : Int) (e₂ : Int),
      ← Int.mul_assoc (d : Int), Int.mul_comm (d : Int) (e₂ : Int),
      Int.mul_assoc, ← Int.mul_assoc]
  · calc
      b₁ * (d : Int) * ((d : Int) * (e₂ : Int))
          = (b₁ * (e₂ : Int)) * ((d : Int) * (d : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (d : Int) (e₂ : Int),
              ← Int.mul_assoc (d : Int) (e₂ : Int),
              Int.mul_comm (d : Int) (e₂ : Int), Int.mul_assoc, ← Int.mul_assoc]
      _ = (b₂ * (e₁ : Int)) * ((d : Int) * (d : Int)) := by rw [h]
      _ = b₂ * (d : Int) * ((d : Int) * (e₁ : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (e₁ : Int),
              Int.mul_comm (e₁ : Int) (d : Int), Int.mul_assoc,
              Int.mul_comm (e₁ : Int) (d : Int), ← Int.mul_assoc]

private theorem z2MulPair_resp_left {p₁ p₂ : ZLoc2Pair} (q : ZLoc2Pair)
    (h : ZLoc2Rel p₁ p₂) : ZLoc2Rel (z2MulPair p₁ q) (z2MulPair p₂ q) := by
  rcases p₁ with ⟨a₁, ⟨d₁, _⟩⟩; rcases p₂ with ⟨a₂, ⟨d₂, _⟩⟩; rcases q with ⟨b, ⟨e, _⟩⟩
  dsimp [ZLoc2Rel, z2MulPair, oddMul] at h ⊢
  calc
    a₁ * b * ((d₂ : Int) * (e : Int))
        = (a₁ * (d₂ : Int)) * (b * (e : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b (d₂ : Int),
            Int.mul_comm b (d₂ : Int), Int.mul_assoc, ← Int.mul_assoc]
    _ = (a₂ * (d₁ : Int)) * (b * (e : Int)) := by rw [h]
    _ = a₂ * b * ((d₁ : Int) * (e : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (d₁ : Int),
            Int.mul_comm (d₁ : Int) b, Int.mul_assoc, ← Int.mul_assoc]

private theorem z2MulPair_resp_right (p : ZLoc2Pair) {q₁ q₂ : ZLoc2Pair}
    (h : ZLoc2Rel q₁ q₂) : ZLoc2Rel (z2MulPair p q₁) (z2MulPair p q₂) := by
  rcases p with ⟨a, ⟨d, _⟩⟩; rcases q₁ with ⟨b₁, ⟨e₁, _⟩⟩; rcases q₂ with ⟨b₂, ⟨e₂, _⟩⟩
  dsimp [ZLoc2Rel, z2MulPair, oddMul] at h ⊢
  calc
    a * b₁ * ((d : Int) * (e₂ : Int))
        = (a * (d : Int)) * (b₁ * (e₂ : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b₁ (d : Int),
            Int.mul_comm b₁ (d : Int), Int.mul_assoc, ← Int.mul_assoc]
    _ = (a * (d : Int)) * (b₂ * (e₁ : Int)) := by rw [h]
    _ = a * b₂ * ((d : Int) * (e₁ : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (d : Int),
            Int.mul_comm (d : Int) b₂, Int.mul_assoc, ← Int.mul_assoc]

private def quotLift2 {α β : Type} {r : α → α → Prop}
    (f : α → α → β)
    (hr : ∀ a b₁ b₂, r b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot r → β :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun b₁ b₂ h => hr a b₁ b₂ h))
    (fun a₁ a₂ h => funext fun q => by induction q using Quot.ind with | _ b => exact hl a₁ a₂ b h)

private def z2Add : ZLoc2Carrier → ZLoc2Carrier → ZLoc2Carrier :=
  quotLift2 (fun p q => Quot.mk ZLoc2Rel (z2AddPair p q))
    (fun p _ _ h => Quot.sound (z2AddPair_resp_right p h))
    (fun _ _ q h => Quot.sound (z2AddPair_resp_left q h))

private def z2Neg : ZLoc2Carrier → ZLoc2Carrier :=
  Quot.lift (fun p => Quot.mk ZLoc2Rel (z2NegPair p)) (fun p q h => by
    apply Quot.sound
    dsimp [ZLoc2Rel, z2NegPair] at h ⊢
    rw [Int.neg_mul, Int.neg_mul, h])

private def z2Mul : ZLoc2Carrier → ZLoc2Carrier → ZLoc2Carrier :=
  quotLift2 (fun p q => Quot.mk ZLoc2Rel (z2MulPair p q))
    (fun p _ _ h => Quot.sound (z2MulPair_resp_right p h))
    (fun _ _ q h => Quot.sound (z2MulPair_resp_left q h))

private def cringZLoc2Impl : CRing where
  R := ZLoc2Carrier
  zero := zLoc2Zero
  one := zLoc2One
  add := z2Add
  neg := z2Neg
  mul := z2Mul
  add_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        induction c using Quot.ind with
        | _ r =>
          dsimp [z2Add, quotLift2]
          apply Quot.sound
          rcases p with ⟨pa, ⟨pd, _⟩⟩
          rcases q with ⟨qa, ⟨qd, _⟩⟩
          rcases r with ⟨ra, ⟨rd, _⟩⟩
          dsimp [ZLoc2Rel, z2AddPair, oddMul]
          have h1 : (pa * (qd : Int) + qa * (pd : Int)) * (rd : Int) +
              ra * ((pd : Int) * (qd : Int)) =
              pa * ((qd : Int) * (rd : Int)) +
              (qa * (rd : Int) + ra * (qd : Int)) * (pd : Int) := by
            rw [Int.add_mul, Int.add_mul, Int.mul_assoc pa (qd : Int) (rd : Int), Int.add_assoc]
            congr 1
            rw [Int.mul_assoc qa (pd : Int) (rd : Int),
              Int.mul_comm (pd : Int) (rd : Int),
              ← Int.mul_assoc qa (rd : Int) (pd : Int)]
            congr 1
            rw [Int.mul_comm ra ((pd : Int) * (qd : Int)),
              Int.mul_assoc (pd : Int) (qd : Int) ra,
              Int.mul_comm (pd : Int) ((qd : Int) * ra),
              Int.mul_comm (qd : Int) ra]
          rw [h1, Int.mul_assoc (pd : Int) (qd : Int) (rd : Int)]
  zero_add := fun a => by
    induction a using Quot.ind with
    | _ p =>
      dsimp [z2Add, quotLift2, zLoc2Zero]
      apply Quot.sound
      dsimp [ZLoc2Rel, z2AddPair, oddMul]
      simp
  add_comm := fun a b => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        dsimp [z2Add, quotLift2]
        apply Quot.sound
        rcases p with ⟨pa, ⟨pd, _⟩⟩
        rcases q with ⟨qa, ⟨qd, _⟩⟩
        dsimp [ZLoc2Rel, z2AddPair, oddMul]
        rw [Int.add_comm (pa * (qd : Int)) (qa * (pd : Int)), Int.mul_comm (qd : Int) (pd : Int)]
  add_left_neg := fun a => by
    induction a using Quot.ind with
    | _ p =>
      dsimp [z2Add, z2Neg, quotLift2, zLoc2Zero]
      apply Quot.sound
      dsimp [ZLoc2Rel, z2AddPair, z2NegPair, oddMul]
      rw [Int.neg_mul, Int.add_left_neg]
      simp
  mul_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        induction c using Quot.ind with
        | _ r =>
          dsimp [z2Mul, quotLift2]
          apply Quot.sound
          rcases p with ⟨pa, ⟨pd, _⟩⟩
          rcases q with ⟨qa, ⟨qd, _⟩⟩
          rcases r with ⟨ra, ⟨rd, _⟩⟩
          dsimp [ZLoc2Rel, z2MulPair, oddMul]
          rw [Int.mul_assoc pa qa ra, Int.mul_assoc (pd : Int) (qd : Int) (rd : Int)]
  one_mul := fun a => by
    induction a using Quot.ind with
    | _ p =>
      dsimp [z2Mul, quotLift2, zLoc2One]
      apply Quot.sound
      dsimp [ZLoc2Rel, z2MulPair, oddMul]
      simp
  mul_comm := fun a b => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        dsimp [z2Mul, quotLift2]
        apply Quot.sound
        rcases p with ⟨pa, ⟨pd, _⟩⟩
        rcases q with ⟨qa, ⟨qd, _⟩⟩
        dsimp [ZLoc2Rel, z2MulPair, oddMul]
        rw [Int.mul_comm pa qa, Int.mul_comm (qd : Int) (pd : Int)]
  left_distrib := fun a b c => by
    induction a using Quot.ind with
    | _ p =>
      induction b using Quot.ind with
      | _ q =>
        induction c using Quot.ind with
        | _ r =>
          dsimp [z2Add, z2Mul, quotLift2]
          apply Quot.sound
          rcases p with ⟨pa, ⟨pd, _⟩⟩
          rcases q with ⟨qa, ⟨qd, _⟩⟩
          rcases r with ⟨ra, ⟨rd, _⟩⟩
          dsimp [ZLoc2Rel, z2AddPair, z2MulPair, oddMul]
          rw [Int.mul_add, Int.add_mul, Int.add_mul]
          congr 1
          · rw [← Int.mul_assoc pa qa (rd : Int), Int.mul_assoc (pa * qa) (rd : Int),
              Int.mul_assoc (pa * qa) ((pd : Int) * (rd : Int))]
            congr 1
            rw [Int.mul_comm (rd : Int) (((pd : Int) * (qd : Int)) * ((pd : Int) * (rd : Int))),
              Int.mul_assoc ((pd : Int) * (qd : Int)) ((pd : Int) * (rd : Int)) (rd : Int),
              Int.mul_comm ((pd : Int) * (qd : Int)) (((pd : Int) * (rd : Int)) * (rd : Int)),
              Int.mul_assoc ((pd : Int) * (rd : Int)) (rd : Int) ((pd : Int) * (qd : Int))]
            congr 1
            rw [Int.mul_comm (rd : Int) ((pd : Int) * (qd : Int)),
              Int.mul_assoc (pd : Int) (qd : Int) (rd : Int)]
          · rw [← Int.mul_assoc pa ra (qd : Int), Int.mul_assoc (pa * ra) (qd : Int),
              Int.mul_assoc (pa * ra) ((pd : Int) * (qd : Int))]
            congr 1
            rw [Int.mul_comm (qd : Int) (((pd : Int) * (qd : Int)) * ((pd : Int) * (rd : Int))),
              Int.mul_assoc ((pd : Int) * (qd : Int)) ((pd : Int) * (rd : Int)) (qd : Int),
              Int.mul_assoc (pd : Int) (rd : Int) (qd : Int),
              Int.mul_comm (rd : Int) (qd : Int)]

private theorem zloc2_two_in_all_maximal (M : Ideal cringZLoc2Impl) (hM : IsMaximal M) :
    M.mem zLoc2Two := by
  let two : cringZLoc2Impl.R := zLoc2Two
  let J : Ideal cringZLoc2Impl :=
    { mem := fun x => ∃ m r : cringZLoc2Impl.R, M.mem m ∧
        x = cringZLoc2Impl.add m (cringZLoc2Impl.mul r two)
      mem_zero := ⟨cringZLoc2Impl.zero, cringZLoc2Impl.zero, M.mem_zero, by
        rw [cringZLoc2Impl.mul_comm, cring_mul_zero cringZLoc2Impl, cringZLoc2Impl.zero_add]⟩
      mem_add := fun {x y} hx hy => by
        rcases hx with ⟨m₁, r₁, hm₁, rfl⟩
        rcases hy with ⟨m₂, r₂, hm₂, rfl⟩
        refine ⟨cringZLoc2Impl.add m₁ m₂, cringZLoc2Impl.add r₁ r₂, M.mem_add hm₁ hm₂, ?_⟩
        rw [cringZLoc2Impl.mul_comm (cringZLoc2Impl.add r₁ r₂) two,
          cringZLoc2Impl.left_distrib,
          cringZLoc2Impl.mul_comm two r₁, cringZLoc2Impl.mul_comm two r₂,
          cringZLoc2Impl.add_assoc,
          ← cringZLoc2Impl.add_assoc (cringZLoc2Impl.mul r₁ two) m₂,
          cringZLoc2Impl.add_comm (cringZLoc2Impl.mul r₁ two) m₂,
          cringZLoc2Impl.add_assoc, ← cringZLoc2Impl.add_assoc m₁ m₂]
      mem_mul := fun s {x} hx => by
        rcases hx with ⟨m, r, hm, rfl⟩
        refine ⟨cringZLoc2Impl.mul s m, cringZLoc2Impl.mul s r, M.mem_mul s hm, ?_⟩
        rw [cringZLoc2Impl.left_distrib, cringZLoc2Impl.mul_assoc] }
  have hMJ : ∀ x, M.mem x → J.mem x := fun x hx =>
    ⟨x, cringZLoc2Impl.zero, hx, by
      rw [cringZLoc2Impl.mul_comm, cring_mul_zero cringZLoc2Impl, cring_add_zero cringZLoc2Impl]⟩
  cases hM.2 J hMJ with
  | inr hJM =>
    exact hJM two ⟨cringZLoc2Impl.zero, cringZLoc2Impl.one, M.mem_zero, by
      rw [cringZLoc2Impl.one_mul, cringZLoc2Impl.zero_add]⟩
  | inl hone =>
    exfalso
    rcases hone with ⟨m, r, hm, h1⟩
    induction m using Quot.ind with
    | _ pm =>
      induction r using Quot.ind with
      | _ pr =>
        dsimp [cringZLoc2Impl, z2Add, z2Mul, quotLift2, two, zLoc2One, zLoc2Two] at h1
        have hrel := z2_quot_exact h1
        rcases pm with ⟨am, ⟨dm, hdm⟩⟩
        rcases pr with ⟨ar, ⟨dr, hdr⟩⟩
        dsimp [ZLoc2Rel, z2AddPair, z2MulPair, oddMul] at hrel
        have hmul : (dm : Int) * (dr : Int) = am * (dr : Int) + ar * 2 * (dm : Int) := by
          simpa using hrel
        have hodd : am.natAbs % 2 = 1 := by
          have hdmI : (dm : Int) % 2 = 1 := by omega
          have hdrI : (dr : Int) % 2 = 1 := by omega
          have hlhs : ((dm : Int) * (dr : Int)) % 2 = 1 := by
            rw [Int.mul_emod, hdmI, hdrI]; rfl
          have hrhs : (am * (dr : Int) + ar * 2 * (dm : Int)) % 2 = am % 2 := by
            rw [Int.add_emod, Int.mul_emod am (dr : Int), hdrI,
              Int.mul_emod (ar * 2) (dm : Int), Int.mul_emod ar 2]
            simp
          have ham : am % 2 = 1 := by rw [← hrhs, ← hmul, hlhs]
          omega
        let invPair : ZLoc2Pair :=
          (if 0 ≤ am then Int.ofNat dm else -Int.ofNat dm, ⟨am.natAbs, hodd⟩)
        have hunit : cringZLoc2Impl.mul (Quot.mk ZLoc2Rel invPair)
            (Quot.mk ZLoc2Rel (am, ⟨dm, hdm⟩)) = zLoc2One := by
          dsimp [cringZLoc2Impl, z2Mul, quotLift2, zLoc2One]
          apply Quot.sound
          dsimp [ZLoc2Rel, z2MulPair, oddMul, invPair]
          split
          · rename_i hge
            have ham : (am.natAbs : Int) = am := by omega
            rw [ham]
            simp [Int.mul_comm]
          · rename_i hlt
            have ham : (am.natAbs : Int) = -am := by omega
            rw [ham]
            simp [Int.mul_neg, Int.mul_comm]
        have h1M : M.mem zLoc2One := hunit ▸ M.mem_mul (Quot.mk ZLoc2Rel invPair) hm
        exact hM.1 h1M

private theorem zloc2_not_jacobson : ¬ IsJacobsonPrincipal cringZLoc2Impl := by
  intro hJac
  let P0 : Ideal cringZLoc2Impl :=
    { mem := fun x => x = zLoc2Zero
      mem_zero := rfl
      mem_add := fun {x y} hx hy => by
        subst hx; subst hy
        exact cringZLoc2Impl.zero_add zLoc2Zero
      mem_mul := fun r {x} hx => by
        subst hx
        exact cring_mul_zero cringZLoc2Impl r }
  have hP0 : IsPrime P0 := by
    refine ⟨?_, ?_⟩
    · intro h10
      have hrel := z2_quot_exact h10
      dsimp [ZLoc2Rel] at hrel
      omega
    · intro x y hxy
      induction x using Quot.ind with
      | _ px =>
        induction y using Quot.ind with
        | _ py =>
          dsimp [P0, cringZLoc2Impl, z2Mul, quotLift2, zLoc2Zero] at hxy
          have hrel := z2_quot_exact hxy
          dsimp [ZLoc2Rel, z2MulPair, oddMul] at hrel
          have hmul0 : px.1 * py.1 = 0 := by omega
          cases Int.mul_eq_zero.mp hmul0 with
          | inl hx0 =>
            left
            apply Quot.sound
            dsimp [ZLoc2Rel]
            rw [hx0]
            simp
          | inr hy0 =>
            right
            apply Quot.sound
            dsimp [ZLoc2Rel]
            rw [hy0]
            simp
  have h20 : zLoc2Two = zLoc2Zero :=
    hJac zLoc2Two zloc2_two_in_all_maximal P0 hP0
  have hrel := z2_quot_exact h20
  dsimp [ZLoc2Rel] at hrel
  omega

private theorem part5_concrete_separation :
    IsJacobsonPrincipal cringInt ∧
    (∃ cringZLoc2 : CRing,
      ∃ hR : cringZLoc2.R = ZLoc2Carrier,
      cast hR cringZLoc2.zero = zLoc2Zero ∧
      cast hR cringZLoc2.one = zLoc2One ∧
      (∀ M : Ideal cringZLoc2, IsMaximal M → M.mem (cast hR.symm zLoc2Two)) ∧
      ¬ IsJacobsonPrincipal cringZLoc2) :=
  ⟨part5a_int_jacobson,
   ⟨cringZLoc2Impl, rfl, rfl, rfl, zloc2_two_in_all_maximal, zloc2_not_jacobson⟩⟩

/-! ## Section 6: Global Left-Adjoint Obstruction -/

private def coneToLeft {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {diag : Diagram D} {X : C.Obj}
    (c : Cone (diag.mapF R) X) : Cone diag (L.obj X) where
  proj := fun i => adj.toLeft (c.proj i)
  comm := fun {i j} e => by
    have hri : adj.toRight (adj.toLeft (c.proj i)) = c.proj i := adj.right_inv (c.proj i)
    have hrj : adj.toRight (adj.toLeft (c.proj j)) = c.proj j := adj.right_inv (c.proj j)
    have hR : adj.toRight (D.comp (diag.map e) (adj.toLeft (c.proj i))) =
        adj.toRight (adj.toLeft (c.proj j)) := by
      rw [adj.nat_right, hri, hrj]
      exact c.comm e
    calc
      D.comp (diag.map e) (adj.toLeft (c.proj i))
          = adj.toLeft (adj.toRight (D.comp (diag.map e) (adj.toLeft (c.proj i)))) :=
            (adj.left_inv _).symm
      _ = adj.toLeft (adj.toRight (adj.toLeft (c.proj j))) := congrArg adj.toLeft hR
      _ = adj.toLeft (c.proj j) := adj.left_inv _

private def rightAdjointPreservesLimit {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {diag : Diagram D} {P : D.Obj} {cn : Cone diag P}
    (hcn : IsLimit cn) : IsLimit (cn.mapF R) where
  lift := fun c => adj.toRight (hcn.lift (coneToLeft adj c))
  fac := fun c i =>
    (adj.nat_right (cn.proj i) (hcn.lift (coneToLeft adj c))).symm.trans
      ((congrArg adj.toRight (hcn.fac (coneToLeft adj c) i)).trans
        (adj.right_inv (c.proj i)))
  uniq := fun c u hu => by
    have hL : adj.toLeft u = hcn.lift (coneToLeft adj c) := by
      apply hcn.uniq (coneToLeft adj c)
      intro i
      have hri : adj.toRight (adj.toLeft (c.proj i)) = c.proj i := adj.right_inv (c.proj i)
      have hR : adj.toRight (D.comp (cn.proj i) (adj.toLeft u)) =
          adj.toRight ((coneToLeft adj c).proj i) := by
        rw [adj.nat_right, adj.right_inv]
        dsimp [coneToLeft]
        rw [hri]
        exact hu i
      calc
        D.comp (cn.proj i) (adj.toLeft u)
            = adj.toLeft (adj.toRight (D.comp (cn.proj i) (adj.toLeft u))) :=
              (adj.left_inv _).symm
        _ = adj.toLeft (adj.toRight ((coneToLeft adj c).proj i)) := congrArg adj.toLeft hR
        _ = (coneToLeft adj c).proj i := adj.left_inv _
    calc
      u = adj.toRight (adj.toLeft u) := (adj.right_inv u).symm
      _ = adj.toRight (hcn.lift (coneToLeft adj c)) := congrArg adj.toRight hL

private def pair46Cone1 : Cone pair46Diag ⟨1, by decide⟩ where
  proj := fun b => by
    cases b
    · exact ⟨Nat.one_dvd 6⟩
    · exact ⟨Nat.one_dvd 4⟩
  comm := fun e => PEmpty.elim e

private def pair46Cone1IsLimit : IsLimit pair46Cone1 where
  lift := fun {X} c =>
    have h4 : X.val ∣ 4 := (c.proj true).down
    have h6 : X.val ∣ 6 := (c.proj false).down
    have hne2 : X.val ≠ 2 := X.property
    have hle4 : X.val ≤ 4 := Nat.le_of_dvd (by decide) h4
    have hx1 : X.val = 1 := by
      have : X.val = 0 ∨ X.val = 1 ∨ X.val = 2 ∨ X.val = 3 ∨ X.val = 4 := by omega
      rcases this with h0 | h1 | h2 | h3 | h4'
      · rw [h0] at h4; exact False.elim (by cases h4 with | intro k hk => omega)
      · exact h1
      · exact False.elim (hne2 h2)
      · rw [h3] at h4; exact False.elim (by cases h4 with | intro k hk => omega)
      · rw [h4'] at h6; exact False.elim (by cases h6 with | intro k hk => omega)
    ⟨by rw [hx1]; exact Nat.dvd_refl 1⟩
  fac := fun _ _ => rfl
  uniq := fun _ _ _ => rfl

private theorem pair46Cone1_not_limit_in_divCat :
    IsLimit (pair46Cone1.mapF divNo2Incl) → False := by
  intro hlim
  let c2 : Cone (pair46Diag.mapF divNo2Incl) (2 : Nat) :=
    { proj := fun b => by
        cases b
        · dsimp [Diagram.mapF, pair46Diag, divNo2Incl]; exact ⟨by decide⟩
        · dsimp [Diagram.mapF, pair46Diag, divNo2Incl]; exact ⟨by decide⟩
      comm := fun e => PEmpty.elim e }
  have h21 : 2 ∣ 1 := (hlim.lift c2).down
  exact (by decide : ¬ (2 ∣ 1)) h21

private theorem part6_left_adjoint_obstruction :
    (∀ (C D : Cat) (L : Functor C D) (R : Functor D C) (_ : Adjunction L R)
      (diag : Diagram D) (P : D.Obj) (cn : Cone diag P),
      IsLimit cn → Nonempty (IsLimit (cn.mapF R))) ∧
    (∃ cn : Cone pair46Diag ⟨1, by decide⟩,
      Nonempty (IsLimit cn) ∧ (IsLimit (cn.mapF divNo2Incl) → False)) ∧
    (∀ (L : Functor DivCat DivNo2Cat), Adjunction L divNo2Incl → False) := by
  refine ⟨fun _ _ _ _ adj _ _ _ hcn => ⟨rightAdjointPreservesLimit adj hcn⟩,
    ⟨pair46Cone1, ⟨pair46Cone1IsLimit⟩, pair46Cone1_not_limit_in_divCat⟩, ?_⟩
  intro L adj
  exact pair46Cone1_not_limit_in_divCat (rightAdjointPreservesLimit adj pair46Cone1IsLimit)

/-! ## Main Theorem Assembly -/

end OMA.P_mo_60524

theorem OMA.solution : type_of% @OMA.S_mo_60524.main :=
  ⟨⟨OMA.P_mo_60524.part1_colimit_iff_schem,
    fun _ _ _ _ _ _ s₁ s₂ => ⟨OMA.P_mo_60524.schemIso s₁ s₂⟩⟩,
   OMA.P_mo_60524.part2_global_sections_inv,
   OMA.P_mo_60524.part3_gluing_criterion,
   OMA.P_mo_60524.part4_classical_variety,
   OMA.P_mo_60524.part5_concrete_separation,
   OMA.P_mo_60524.part6_left_adjoint_obstruction⟩
