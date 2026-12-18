import OMAStatements.S_mo_323123

open OMA.S_mo_323123

universe u

private lemma comodHom_ext {C : Cat.{u}} {A : Comonad C} {M N : Comod A}
    {f g : ComodHom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  dsimp at h
  subst h
  rfl

/-! ### Part 1: Fundamental adjunction `U ⊣ F` and preservation of directed colimits by `U` -/

private def adjTo {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (α : ComodHom M (cofreeComod A X)) : C.Hom M.carrier X :=
  C.comp (A.counit X) α.hom

private def adjInv {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (f : C.Hom M.carrier X) : ComodHom M (cofreeComod A X) where
  hom := C.comp (A.map f) M.coact
  comm := by
    dsimp [cofreeComod]
    rw [A.map_comp, C.comp_assoc, ← M.coassoc_law, ← C.comp_assoc, A.comult_nat, C.comp_assoc]

private lemma adj_left_inv {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (α : ComodHom M (cofreeComod A X)) : adjInv A (adjTo A α) = α := by
  apply comodHom_ext
  let hα : C.Hom M.carrier (A.obj X) := α.hom
  have hcomm : C.comp (A.map hα) M.coact = C.comp (A.comult X) hα := α.comm
  change C.comp (A.map (C.comp (A.counit X) hα)) M.coact = hα
  rw [A.map_comp, C.comp_assoc, hcomm, ← C.comp_assoc, A.right_counit, C.id_comp]

private lemma adj_right_inv {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X : C.Obj}
    (f : C.Hom M.carrier X) : adjTo A (adjInv A f) = f := by
  change C.comp (A.counit X) (C.comp (A.map f) M.coact) = f
  rw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc, M.counit_law, C.comp_id]

private lemma adj_nat_right {C : Cat.{u}} (A : Comonad C) {M : Comod A} {X Y : C.Obj}
    (k : C.Hom X Y) (α : ComodHom M (cofreeComod A X)) :
    adjTo A ((ComodCat A).comp (cofreeMap A k) α) = C.comp k (adjTo A α) := by
  let hα : C.Hom M.carrier (A.obj X) := α.hom
  change C.comp (A.counit Y) (C.comp (A.map k) hα) = C.comp k (C.comp (A.counit X) hα)
  rw [← C.comp_assoc, ← A.counit_nat, C.comp_assoc]

private def liftCoconeToCofree {C : Cat.{u}} (A : Comonad C)
    {I : DirectedPoset.{u}} {D : Diagram I (ComodCat A)}
    (c' : Cocone (forgetDiagram A D)) : Cocone D where
  pt := cofreeComod A c'.pt
  inj i := adjInv A (c'.inj i)
  compat {i j} h := by
    apply comodHom_ext
    let Mi : Comod A := D.obj i
    let Mj : Comod A := D.obj j
    let dm : ComodHom Mi Mj := D.map h
    let ci : C.Hom Mi.carrier c'.pt := c'.inj i
    let cj : C.Hom Mj.carrier c'.pt := c'.inj j
    have hcm : C.comp cj dm.hom = ci := c'.compat h
    change C.comp (C.comp (A.map cj) Mj.coact) dm.hom = C.comp (A.map ci) Mi.coact
    rw [C.comp_assoc, ← dm.comm, ← C.comp_assoc, ← A.map_comp, hcm]

private def forget_preserves_colimit {C : Cat.{u}} (A : Comonad C)
    {I : DirectedPoset.{u}} {D : Diagram I (ComodCat A)} {c : Cocone D}
    (hc : IsColimit D c) :
    IsColimit (forgetDiagram A D) (forgetCocone A c) where
  desc c' := adjTo A (hc.desc (liftCoconeToCofree A c'))
  fac c' i := by
    have hfac := congrArg ComodHom.hom (hc.fac (liftCoconeToCofree A c') i)
    let Mi : Comod A := D.obj i
    let Mp : Comod A := c.pt
    let ci : ComodHom Mi Mp := c.inj i
    let d : ComodHom Mp (cofreeComod A c'.pt) := hc.desc (liftCoconeToCofree A c')
    let dh : C.Hom Mp.carrier (A.obj c'.pt) := d.hom
    have hfac' : C.comp dh ci.hom = C.comp (A.map (c'.inj i)) Mi.coact := hfac
    change C.comp (C.comp (A.counit c'.pt) dh) ci.hom = c'.inj i
    rw [C.comp_assoc, hfac']
    exact adj_right_inv A (c'.inj i)
  uniq c' u hu := by
    have huF : ∀ i, (ComodCat A).comp (adjInv A u) (c.inj i) =
        (liftCoconeToCofree A c').inj i := by
      intro i
      apply comodHom_ext
      let Mi : Comod A := D.obj i
      let Mp : Comod A := c.pt
      let ci : ComodHom Mi Mp := c.inj i
      let u' : C.Hom Mp.carrier c'.pt := u
      have hui : C.comp u' ci.hom = c'.inj i := hu i
      change C.comp (C.comp (A.map u') Mp.coact) ci.hom = C.comp (A.map (c'.inj i)) Mi.coact
      rw [C.comp_assoc, ← ci.comm, ← C.comp_assoc, ← A.map_comp, hui]
      rfl
    have huniq := hc.uniq (liftCoconeToCofree A c') (adjInv A u) huF
    have hto := congrArg (adjTo A) huniq
    rw [adj_right_inv A u] at hto
    exact hto

/-! ### Part 2: Cofree preservation, creation of directed colimits, and compactness characterization -/

private lemma cofree_preserves_colimit {C : Cat.{u}} (A : Comonad C)
    (hA : PreservesDirectedColimits A)
    {I : DirectedPoset.{u}} {D : Diagram I C} {c : Cocone D}
    (hc : IsColimit D c) :
    Nonempty (IsColimit (cofreeDiagram A D) (cofreeCocone A c)) := by
  obtain ⟨hAc⟩ := hA ⟨hc⟩
  let toU : Cocone (cofreeDiagram A D) → Cocone (mapDiagramComonad A D) :=
    fun c' =>
      { pt := c'.pt.carrier
        inj := fun i => (c'.inj i).hom
        compat := fun h => congrArg ComodHom.hom (c'.compat h) }
  refine ⟨{
    desc := fun c' =>
      let M' : Comod A := c'.pt
      let cU : Cocone (mapDiagramComonad A D) := toU c'
      let d : C.Hom (A.obj c.pt) M'.carrier := hAc.desc cU
      { hom := d
        comm := by
          let cAA : Cocone (mapDiagramComonad A D) :=
            { pt := A.obj M'.carrier
              inj := fun i => C.comp M'.coact ((c'.inj i).hom : C.Hom (A.obj (D.obj i)) M'.carrier)
              compat := fun {i j} h => by
                let hi : C.Hom (A.obj (D.obj i)) M'.carrier := (c'.inj i).hom
                let hj : C.Hom (A.obj (D.obj j)) M'.carrier := (c'.inj j).hom
                have hcm : C.comp hj (A.map (D.map h)) = hi :=
                  congrArg ComodHom.hom (c'.compat h)
                change C.comp (C.comp M'.coact hj) (A.map (D.map h)) = C.comp M'.coact hi
                rw [C.comp_assoc, hcm] }
          have h1 : ∀ i, C.comp (C.comp (A.map d) (A.comult c.pt))
              ((mapCoconeComonad A c).inj i) = cAA.inj i := by
            intro i
            let hi : C.Hom (A.obj (D.obj i)) M'.carrier := (c'.inj i).hom
            have hfac : C.comp d (A.map (c.inj i)) = hi := hAc.fac cU i
            have hci : C.comp (A.map hi) (A.comult (D.obj i)) = C.comp M'.coact hi :=
              (c'.inj i).comm
            change C.comp (C.comp (A.map d) (A.comult c.pt)) (A.map (c.inj i)) =
              C.comp M'.coact hi
            rw [C.comp_assoc, ← A.comult_nat, ← C.comp_assoc, ← A.map_comp, hfac, hci]
          have h2 : ∀ i, C.comp (C.comp M'.coact d)
              ((mapCoconeComonad A c).inj i) = cAA.inj i := by
            intro i
            let hi : C.Hom (A.obj (D.obj i)) M'.carrier := (c'.inj i).hom
            have hfac : C.comp d (A.map (c.inj i)) = hi := hAc.fac cU i
            change C.comp (C.comp M'.coact d) (A.map (c.inj i)) = C.comp M'.coact hi
            rw [C.comp_assoc, hfac]
          exact (hAc.uniq cAA _ h1).trans (hAc.uniq cAA _ h2).symm }
    fac := fun c' i => comodHom_ext (hAc.fac (toU c') i)
    uniq := fun c' u hu => comodHom_ext (hAc.uniq (toU c') u.hom
      (fun i => congrArg ComodHom.hom (hu i)))
  }⟩

private lemma forget_creates_colimit {C : Cat.{u}} (A : Comonad C)
    {I : DirectedPoset.{u}} (D : Diagram I (ComodCat A))
    (c : Cocone (forgetDiagram A D)) (hc : IsColimit (forgetDiagram A D) c) :
    ∃ (M : Comod A) (cLift : Cocone D), M.carrier = c.pt ∧ Nonempty (IsColimit D cLift) := by
  let cCoact : Cocone (forgetDiagram A D) :=
    { pt := A.obj c.pt
      inj := fun i =>
        let Mi : Comod A := D.obj i
        C.comp (A.map (c.inj i : C.Hom Mi.carrier c.pt)) Mi.coact
      compat := fun {i j} h => by
        let Mi : Comod A := D.obj i
        let Mj : Comod A := D.obj j
        let dm : ComodHom Mi Mj := D.map h
        let ci : C.Hom Mi.carrier c.pt := c.inj i
        let cj : C.Hom Mj.carrier c.pt := c.inj j
        have hcm : C.comp cj dm.hom = ci := c.compat h
        change C.comp (C.comp (A.map cj) Mj.coact) dm.hom = C.comp (A.map ci) Mi.coact
        rw [C.comp_assoc, ← dm.comm, ← C.comp_assoc, ← A.map_comp, hcm] }
  let ρ : C.Hom c.pt (A.obj c.pt) := hc.desc cCoact
  have hρ_fac : ∀ i,
      C.comp ρ (c.inj i : C.Hom (D.obj i).carrier c.pt) =
      C.comp (A.map (c.inj i : C.Hom (D.obj i).carrier c.pt)) (D.obj i).coact :=
    hc.fac cCoact
  have hcounit : C.comp (A.counit c.pt) ρ = C.id c.pt := by
    have h1 : ∀ i, C.comp (C.comp (A.counit c.pt) ρ) (c.inj i) = c.inj i := by
      intro i
      let Mi : Comod A := D.obj i
      let ci : C.Hom Mi.carrier c.pt := c.inj i
      have hfi : C.comp ρ ci = C.comp (A.map ci) Mi.coact := hρ_fac i
      change C.comp (C.comp (A.counit c.pt) ρ) ci = ci
      rw [C.comp_assoc, hfi, ← C.comp_assoc, ← A.counit_nat, C.comp_assoc,
          Mi.counit_law, C.comp_id]
    have h2 : ∀ i, C.comp (C.id c.pt) (c.inj i) = c.inj i := fun i => C.id_comp (c.inj i)
    exact (hc.uniq c _ h1).trans (hc.uniq c _ h2).symm
  have hcoassoc : C.comp (A.comult c.pt) ρ = C.comp (A.map ρ) ρ := by
    let cAA : Cocone (forgetDiagram A D) :=
      { pt := A.obj (A.obj c.pt)
        inj := fun i =>
          let Mi : Comod A := D.obj i
          let ci : C.Hom Mi.carrier c.pt := c.inj i
          C.comp (A.map (A.map ci)) (C.comp (A.comult Mi.carrier) Mi.coact)
        compat := fun {i j} h => by
          let Mi : Comod A := D.obj i
          let Mj : Comod A := D.obj j
          let dm : ComodHom Mi Mj := D.map h
          let ci : C.Hom Mi.carrier c.pt := c.inj i
          let cj : C.Hom Mj.carrier c.pt := c.inj j
          have hcm : C.comp cj dm.hom = ci := c.compat h
          change C.comp (C.comp (A.map (A.map cj)) (C.comp (A.comult Mj.carrier) Mj.coact)) dm.hom =
            C.comp (A.map (A.map ci)) (C.comp (A.comult Mi.carrier) Mi.coact)
          rw [C.comp_assoc, C.comp_assoc, ← dm.comm, ← C.comp_assoc (A.comult Mj.carrier),
              ← A.comult_nat, ← C.comp_assoc, ← C.comp_assoc, ← A.map_comp, ← A.map_comp, hcm,
              C.comp_assoc] }
    have h1 : ∀ i, C.comp (C.comp (A.comult c.pt) ρ) (c.inj i) = cAA.inj i := by
      intro i
      let Mi : Comod A := D.obj i
      let ci : C.Hom Mi.carrier c.pt := c.inj i
      have hfi : C.comp ρ ci = C.comp (A.map ci) Mi.coact := hρ_fac i
      change C.comp (C.comp (A.comult c.pt) ρ) ci =
        C.comp (A.map (A.map ci)) (C.comp (A.comult Mi.carrier) Mi.coact)
      rw [C.comp_assoc, hfi, ← C.comp_assoc, ← A.comult_nat, C.comp_assoc]
    have h2 : ∀ i, C.comp (C.comp (A.map ρ) ρ) (c.inj i) = cAA.inj i := by
      intro i
      let Mi : Comod A := D.obj i
      let ci : C.Hom Mi.carrier c.pt := c.inj i
      have hfi : C.comp ρ ci = C.comp (A.map ci) Mi.coact := hρ_fac i
      change C.comp (C.comp (A.map ρ) ρ) ci =
        C.comp (A.map (A.map ci)) (C.comp (A.comult Mi.carrier) Mi.coact)
      rw [C.comp_assoc, hfi, ← C.comp_assoc, ← A.map_comp, hfi, A.map_comp,
          C.comp_assoc, ← Mi.coassoc_law]
    exact (hc.uniq cAA _ h1).trans (hc.uniq cAA _ h2).symm
  let M : Comod A :=
    { carrier := c.pt
      coact := ρ
      counit_law := hcounit
      coassoc_law := hcoassoc }
  let cLift : Cocone D :=
    { pt := M
      inj := fun i => { hom := c.inj i, comm := (hρ_fac i).symm }
      compat := fun h => comodHom_ext (c.compat h) }
  have hLiftColim : IsColimit D cLift :=
    { desc := fun c' =>
        let M' : Comod A := c'.pt
        let cU : Cocone (forgetDiagram A D) := forgetCocone A c'
        let d : C.Hom c.pt M'.carrier := hc.desc cU
        { hom := d
          comm := by
            let cTarget : Cocone (forgetDiagram A D) :=
              { pt := A.obj M'.carrier
                inj := fun i =>
                  let Mi : Comod A := D.obj i
                  let ci' : C.Hom Mi.carrier M'.carrier := (c'.inj i).hom
                  C.comp (A.map ci') Mi.coact
                compat := fun {i j} h => by
                  let Mi : Comod A := D.obj i
                  let Mj : Comod A := D.obj j
                  let dm : ComodHom Mi Mj := D.map h
                  let ci' : C.Hom Mi.carrier M'.carrier := (c'.inj i).hom
                  let cj' : C.Hom Mj.carrier M'.carrier := (c'.inj j).hom
                  have hcm : C.comp cj' dm.hom = ci' := congrArg ComodHom.hom (c'.compat h)
                  change C.comp (C.comp (A.map cj') Mj.coact) dm.hom =
                    C.comp (A.map ci') Mi.coact
                  rw [C.comp_assoc, ← dm.comm, ← C.comp_assoc, ← A.map_comp, hcm] }
            have h1 : ∀ i, C.comp (C.comp (A.map d) ρ) (c.inj i) = cTarget.inj i := by
              intro i
              let Mi : Comod A := D.obj i
              let ci : C.Hom Mi.carrier c.pt := c.inj i
              let ci' : C.Hom Mi.carrier M'.carrier := (c'.inj i).hom
              have hfi : C.comp ρ ci = C.comp (A.map ci) Mi.coact := hρ_fac i
              have hfac : C.comp d ci = ci' := hc.fac cU i
              change C.comp (C.comp (A.map d) ρ) ci = C.comp (A.map ci') Mi.coact
              rw [C.comp_assoc, hfi, ← C.comp_assoc, ← A.map_comp, hfac]
            have h2 : ∀ i, C.comp (C.comp M'.coact d) (c.inj i) = cTarget.inj i := by
              intro i
              let Mi : Comod A := D.obj i
              let ci : C.Hom Mi.carrier c.pt := c.inj i
              let ci' : C.Hom Mi.carrier M'.carrier := (c'.inj i).hom
              have hfac : C.comp d ci = ci' := hc.fac cU i
              change C.comp (C.comp M'.coact d) ci = C.comp (A.map ci') Mi.coact
              rw [C.comp_assoc, hfac]
              exact (c'.inj i).comm.symm
            exact (hc.uniq cTarget _ h1).trans (hc.uniq cTarget _ h2).symm }
      fac := fun c' i => comodHom_ext (hc.fac (forgetCocone A c') i)
      uniq := fun c' u hu => comodHom_ext
        (hc.uniq (forgetCocone A c') u.hom (fun i => congrArg ComodHom.hom (hu i))) }
  exact ⟨M, cLift, rfl, ⟨hLiftColim⟩⟩

private lemma compact_comod_iff_carrier {C : Cat.{u}} (A : Comonad C)
    (hA : PreservesDirectedColimits A) (M : Comod A) :
    IsCompact (ComodCat A) M ↔ IsCompact C M.carrier := by
  constructor
  · intro hM I D c hc
    obtain ⟨hc'⟩ := hc
    have hFc := cofree_preserves_colimit A hA hc'
    obtain ⟨hfac, huniq⟩ := hM hFc
    constructor
    · intro f
      obtain ⟨i, g, hg⟩ := hfac (adjInv A f)
      let g' : ComodHom M (cofreeComod A (D.obj i)) := g
      refine ⟨i, adjTo A g', ?_⟩
      have hg' : (ComodCat A).comp (cofreeMap A (c.inj i)) g' = adjInv A f := hg
      have h1 := congrArg (adjTo A) hg'
      rw [adj_right_inv A f, adj_nat_right A] at h1
      exact h1
    · intro i g₁ g₂ hEq
      let u₁ : ComodHom M (cofreeComod A (D.obj i)) := adjInv A g₁
      let u₂ : ComodHom M (cofreeComod A (D.obj i)) := adjInv A g₂
      have hEqF : (ComodCat A).comp ((cofreeCocone A c).inj i) u₁ =
          (ComodCat A).comp ((cofreeCocone A c).inj i) u₂ := by
        have h1 : adjTo A ((ComodCat A).comp (cofreeMap A (c.inj i)) u₁) =
            adjTo A ((ComodCat A).comp (cofreeMap A (c.inj i)) u₂) := by
          rw [adj_nat_right A, adj_nat_right A, adj_right_inv A, adj_right_inv A]
          exact hEq
        have h2 := congrArg (adjInv A) h1
        rw [adj_left_inv A ((ComodCat A).comp (cofreeMap A (c.inj i)) u₁),
            adj_left_inv A ((ComodCat A).comp (cofreeMap A (c.inj i)) u₂)] at h2
        exact h2
      obtain ⟨j, hij, hEqj⟩ := huniq i u₁ u₂ hEqF
      refine ⟨j, hij, ?_⟩
      have hEqj' : (ComodCat A).comp (cofreeMap A (D.map hij)) u₁ =
          (ComodCat A).comp (cofreeMap A (D.map hij)) u₂ := hEqj
      have h1 := congrArg (adjTo A) hEqj'
      rw [adj_nat_right A, adj_nat_right A, adj_right_inv A, adj_right_inv A] at h1
      exact h1
  · intro hUM I D c hc
    obtain ⟨hc'⟩ := hc
    have hUc : Nonempty (IsColimit (forgetDiagram A D) (forgetCocone A c)) :=
      ⟨forget_preserves_colimit A hc'⟩
    have hAUc : Nonempty (IsColimit (mapDiagramComonad A (forgetDiagram A D))
        (mapCoconeComonad A (forgetCocone A c))) := hA hUc
    obtain ⟨hfacU, huniqU⟩ := hUM hUc
    obtain ⟨_, huniqAU⟩ := hUM hAUc
    constructor
    · intro f
      let Mp : Comod A := c.pt
      let f' : ComodHom M Mp := f
      obtain ⟨i, g, hg⟩ := hfacU f'.hom
      let Mi : Comod A := D.obj i
      let gi : C.Hom M.carrier Mi.carrier := g
      let ci : ComodHom Mi Mp := c.inj i
      have hgi : C.comp ci.hom gi = f'.hom := hg
      have hEqA : C.comp ((mapCoconeComonad A (forgetCocone A c)).inj i)
          (C.comp (A.map gi) M.coact) =
          C.comp ((mapCoconeComonad A (forgetCocone A c)).inj i)
          (C.comp Mi.coact gi) := by
        change C.comp (A.map ci.hom) (C.comp (A.map gi) M.coact) =
          C.comp (A.map ci.hom) (C.comp Mi.coact gi)
        rw [← C.comp_assoc, ← A.map_comp, hgi, f'.comm, ← hgi, ← C.comp_assoc,
            ← ci.comm, C.comp_assoc]
      obtain ⟨j, hij, hEqj⟩ := huniqAU i (C.comp (A.map gi) M.coact)
        (C.comp Mi.coact gi) hEqA
      let Mj : Comod A := D.obj j
      let dm : ComodHom Mi Mj := D.map hij
      let cj : ComodHom Mj Mp := c.inj j
      have hEqj' : C.comp (A.map dm.hom) (C.comp (A.map gi) M.coact) =
          C.comp (A.map dm.hom) (C.comp Mi.coact gi) := hEqj
      let g' : ComodHom M Mj :=
        { hom := C.comp dm.hom gi
          comm := by
            rw [A.map_comp, C.comp_assoc, hEqj', ← C.comp_assoc, dm.comm, C.comp_assoc] }
      refine ⟨j, g', ?_⟩
      apply comodHom_ext
      have hcm : C.comp cj.hom dm.hom = ci.hom := congrArg ComodHom.hom (c.compat hij)
      change C.comp cj.hom (C.comp dm.hom gi) = f'.hom
      rw [← C.comp_assoc, hcm, hgi]
    · intro i g₁ g₂ hEq
      have hEqU : C.comp ((forgetCocone A c).inj i) g₁.hom =
          C.comp ((forgetCocone A c).inj i) g₂.hom := congrArg ComodHom.hom hEq
      obtain ⟨j, hij, hEqj⟩ := huniqU i g₁.hom g₂.hom hEqU
      exact ⟨j, hij, comodHom_ext hEqj⟩

/-! ### Part 4: Concrete contrast in `TypeCat` for `prodComonad Bool` vs `prodComonad Nat` -/

private lemma prodComonad_preserves_directed_colimits (S : Type 0) :
    PreservesDirectedColimits (prodComonad S) := by
  intro I D c hc
  obtain ⟨hc'⟩ := hc
  let mkSlice : Cocone (mapDiagramComonad (prodComonad S) D) → S → Cocone D :=
    fun c' s =>
      { pt := c'.pt
        inj := fun i x => c'.inj i (x, s)
        compat := fun h => funext fun x => congrFun (c'.compat h) (x, s) }
  refine ⟨{
    desc := fun c' p => hc'.desc (mkSlice c' p.2) p.1
    fac := fun c' i => funext fun p => congrFun (hc'.fac (mkSlice c' p.2) i) p.1
    uniq := fun c' u hu => funext fun p => by
      have hu_s : ∀ i, TypeCat.comp (fun x => u (x, p.2)) (c.inj i) =
          (mkSlice c' p.2).inj i :=
        fun i => funext fun x => congrFun (hu i) (x, p.2)
      exact congrFun (hc'.uniq (mkSlice c' p.2) (fun x => u (x, p.2)) hu_s) p.1
  }⟩

private def ColimRel {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    (a b : Σ i : I.Idx, D.obj i) : Prop :=
  ∃ (k : I.Idx) (ha : I.le a.1 k) (hb : I.le b.1 k), D.map ha a.2 = D.map hb b.2

private lemma colimRel_refl {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    (a : Σ i : I.Idx, D.obj i) : ColimRel D a a :=
  ⟨a.1, I.refl a.1, I.refl a.1, rfl⟩

private lemma colimRel_symm {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    {a b : Σ i : I.Idx, D.obj i} (h : ColimRel D a b) : ColimRel D b a := by
  obtain ⟨k, ha, hb, heq⟩ := h
  exact ⟨k, hb, ha, heq.symm⟩

private lemma colimRel_trans {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    {a b c : Σ i : I.Idx, D.obj i}
    (h₁ : ColimRel D a b) (h₂ : ColimRel D b c) : ColimRel D a c := by
  obtain ⟨k₁, ha₁, hb₁, heq₁⟩ := h₁
  obtain ⟨k₂, hb₂, hc₂, heq₂⟩ := h₂
  obtain ⟨k₃, hk₁, hk₂⟩ := I.directed k₁ k₂
  refine ⟨k₃, I.trans ha₁ hk₁, I.trans hc₂ hk₂, ?_⟩
  have hL : D.map (I.trans ha₁ hk₁) a.2 = D.map (I.trans hb₁ hk₁) b.2 := by
    rw [D.map_trans ha₁ hk₁, D.map_trans hb₁ hk₁]
    exact congrArg (D.map hk₁) heq₁
  have hR : D.map (I.trans hb₂ hk₂) b.2 = D.map (I.trans hc₂ hk₂) c.2 := by
    rw [D.map_trans hb₂ hk₂, D.map_trans hc₂ hk₂]
    exact congrArg (D.map hk₂) heq₂
  exact hL.trans hR

private def quotCocone {I : DirectedPoset.{0}} (D : Diagram I TypeCat) : Cocone D where
  pt := Quot (ColimRel D)
  inj i x := Quot.mk (ColimRel D) ⟨i, x⟩
  compat {i j} h := funext fun x =>
    Quot.sound ⟨j, I.refl j, h, by rw [D.map_refl]; rfl⟩

private def quotIsColimit {I : DirectedPoset.{0}} (D : Diagram I TypeCat) :
    IsColimit D (quotCocone D) where
  desc c' :=
    Quot.lift (fun a => c'.inj a.1 a.2) (fun a b ⟨k, ha, hb, heq⟩ => by
      have h1 := congrFun (c'.compat ha) a.2
      have h2 := congrFun (c'.compat hb) b.2
      exact h1.symm.trans ((congrArg (c'.inj k) heq).trans h2))
  fac _ _ := rfl
  uniq c' u hu := funext fun q => by
    induction q using Quot.ind with
    | _ a => exact congrFun (hu a.1) a.2

private lemma quot_mk_eq_imp_colimRel {I : DirectedPoset.{0}} (D : Diagram I TypeCat)
    {a b : Σ i : I.Idx, D.obj i}
    (h : Quot.mk (ColimRel D) a = Quot.mk (ColimRel D) b) : ColimRel D a b := by
  let pred : Quot (ColimRel D) → Prop :=
    Quot.lift (fun x => ColimRel D a x) (fun x y hxy =>
      propext ⟨fun hax => colimRel_trans D hax hxy,
               fun hay => colimRel_trans D hay (colimRel_symm D hxy)⟩)
  have hEq : pred (Quot.mk (ColimRel D) a) = pred (Quot.mk (ColimRel D) b) := congrArg pred h
  change pred (Quot.mk (ColimRel D) b)
  rw [← hEq]
  exact colimRel_refl D a

private lemma punit_compact : IsCompact TypeCat PUnit := by
  intro I D c hc
  obtain ⟨hc'⟩ := hc
  let qC := quotCocone D
  let hq := quotIsColimit D
  let toQ : c.pt → qC.pt := hc'.desc qC
  let ofQ : qC.pt → c.pt := hq.desc c
  have htoFac : ∀ (i : I.Idx) (x : D.obj i), toQ (c.inj i x) = Quot.mk (ColimRel D) ⟨i, x⟩ :=
    fun i x => congrFun (hc'.fac qC i) x
  have hofFac : ∀ (i : I.Idx) (x : D.obj i), ofQ (Quot.mk (ColimRel D) ⟨i, x⟩) = c.inj i x :=
    fun i x => congrFun (hq.fac c i) x
  have hofTo : ∀ y : c.pt, ofQ (toQ y) = y := by
    have hcomp : TypeCat.comp ofQ toQ = TypeCat.id c.pt := by
      have h1 : ∀ i, TypeCat.comp (TypeCat.comp ofQ toQ) (c.inj i) = c.inj i := by
        intro i
        funext x
        exact (congrArg ofQ (htoFac i x)).trans (hofFac i x)
      exact (hc'.uniq c _ h1).trans (hc'.uniq c (TypeCat.id c.pt) (fun _ => rfl)).symm
    intro y
    exact congrFun hcomp y
  constructor
  · intro f
    have hq_ex : ∀ q : qC.pt, ∃ (i : I.Idx) (x : D.obj i), c.inj i x = ofQ q := by
      intro q
      induction q using Quot.ind with
      | _ a => exact ⟨a.1, a.2, rfl⟩
    obtain ⟨i, x, hx⟩ := hq_ex (toQ (f PUnit.unit))
    refine ⟨i, fun _ => x, funext fun u => ?_⟩
    cases u
    exact hx.trans (hofTo (f PUnit.unit))
  · intro i g₁ g₂ hEq
    have h1 : toQ (c.inj i (g₁ PUnit.unit)) = toQ (c.inj i (g₂ PUnit.unit)) :=
      congrArg toQ (congrFun hEq PUnit.unit)
    have h2 : Quot.mk (ColimRel D) ⟨i, g₁ PUnit.unit⟩ =
        Quot.mk (ColimRel D) ⟨i, g₂ PUnit.unit⟩ :=
      (htoFac i (g₁ PUnit.unit)).symm.trans (h1.trans (htoFac i (g₂ PUnit.unit)))
    obtain ⟨j, h₁, _, hmap⟩ := quot_mk_eq_imp_colimRel D h2
    refine ⟨j, h₁, funext fun u => ?_⟩
    cases u
    exact hmap

private lemma punit_bool_compact : IsCompact TypeCat (PUnit × Bool) := by
  intro I D c hc
  obtain ⟨hfac1, huniq1⟩ := punit_compact hc
  constructor
  · intro f
    obtain ⟨i₀, g₀, hg₀⟩ := hfac1 (fun _ => f (PUnit.unit, false))
    obtain ⟨i₁, g₁, hg₁⟩ := hfac1 (fun _ => f (PUnit.unit, true))
    obtain ⟨k, hk₀, hk₁⟩ := I.directed i₀ i₁
    refine ⟨k, fun p => if p.2 then D.map hk₁ (g₁ PUnit.unit) else D.map hk₀ (g₀ PUnit.unit),
      funext fun p => ?_⟩
    cases p with
    | mk u b =>
      cases u
      cases b
      · exact (congrFun (c.compat hk₀) (g₀ PUnit.unit)).trans (congrFun hg₀ PUnit.unit)
      · exact (congrFun (c.compat hk₁) (g₁ PUnit.unit)).trans (congrFun hg₁ PUnit.unit)
  · intro i g₁ g₂ hEq
    have hF : TypeCat.comp (c.inj i) (fun (_ : PUnit) => g₁ (PUnit.unit, false)) =
        TypeCat.comp (c.inj i) (fun (_ : PUnit) => g₂ (PUnit.unit, false)) :=
      funext fun _ => congrFun hEq (PUnit.unit, false)
    have hT : TypeCat.comp (c.inj i) (fun (_ : PUnit) => g₁ (PUnit.unit, true)) =
        TypeCat.comp (c.inj i) (fun (_ : PUnit) => g₂ (PUnit.unit, true)) :=
      funext fun _ => congrFun hEq (PUnit.unit, true)
    obtain ⟨j₀, hj₀, hEq₀⟩ := huniq1 i _ _ hF
    obtain ⟨j₁, hj₁, hEq₁⟩ := huniq1 i _ _ hT
    obtain ⟨k, hk₀, hk₁⟩ := I.directed j₀ j₁
    refine ⟨k, I.trans hj₀ hk₀, funext fun p => ?_⟩
    cases p with
    | mk u b =>
      cases u
      cases b
      · change D.map (I.trans hj₀ hk₀) (g₁ (PUnit.unit, false)) =
          D.map (I.trans hj₀ hk₀) (g₂ (PUnit.unit, false))
        rw [D.map_trans hj₀ hk₀]
        exact congrArg (D.map hk₀) (congrFun hEq₀ PUnit.unit)
      · change D.map (I.trans hj₀ hk₀) (g₁ (PUnit.unit, true)) =
          D.map (I.trans hj₀ hk₀) (g₂ (PUnit.unit, true))
        have hle : I.trans hj₀ hk₀ = I.trans hj₁ hk₁ := rfl
        rw [hle, D.map_trans hj₁ hk₁]
        exact congrArg (D.map hk₁) (congrFun hEq₁ PUnit.unit)

private abbrev natPoset : DirectedPoset.{0} where
  Idx := Nat
  le := Nat.le
  base := 0
  refl := Nat.le_refl
  trans := Nat.le_trans
  directed i j := ⟨i + j, Nat.le_add_right i j, Nat.le_add_left j i⟩

private abbrev finDiagram : Diagram natPoset TypeCat where
  obj n := Fin n
  map h x := ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩
  map_refl _ := rfl
  map_trans _ _ := rfl

private abbrev natCocone : Cocone finDiagram where
  pt := Nat
  inj _ x := x.val
  compat _ := rfl

private def natIsColimit : IsColimit finDiagram natCocone where
  desc c' k := c'.inj (k + 1) ⟨k, Nat.lt_succ_self k⟩
  fac c' _ := funext fun x =>
    (congrFun (c'.compat (Nat.succ_le_of_lt x.isLt)) ⟨x.val, Nat.lt_succ_self x.val⟩).symm
  uniq _ _ hu := funext fun k =>
    congrFun (hu (k + 1)) ⟨k, Nat.lt_succ_self k⟩

private lemma punit_nat_not_compact : ¬ IsCompact TypeCat (PUnit × Nat) := by
  intro hC
  obtain ⟨hfac, _⟩ := hC (D := finDiagram) (c := natCocone) ⟨natIsColimit⟩
  obtain ⟨n, g, hg⟩ := hfac (fun p => p.2)
  have hn : (g (PUnit.unit, n)).val = n := congrFun hg (PUnit.unit, n)
  have hlt : (g (PUnit.unit, n)).val < n := (g (PUnit.unit, n)).isLt
  rw [hn] at hlt
  exact Nat.lt_irrefl n hlt

theorem OMA.solution : type_of% @OMA.S_mo_323123.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro C A
      exact ⟨fun α => adjTo A α, fun f => adjInv A f,
        fun α => adj_left_inv A α, fun f => adj_right_inv A f,
        fun k α => adj_nat_right A k α⟩
    · intro C A I D c ⟨hc⟩
      exact ⟨forget_preserves_colimit A hc⟩
  · intro C A hA
    refine ⟨?_, ?_, ?_⟩
    · intro I D c ⟨hc⟩
      exact cofree_preserves_colimit A hA hc
    · intro I D c ⟨hc⟩
      exact forget_creates_colimit A D c hc
    · intro M
      exact compact_comod_iff_carrier A hA M
  · intro C A hA hAc X hX
    exact (compact_comod_iff_carrier A hA (cofreeComod A X)).mpr (hAc X hX)
  · have hBool : PreservesDirectedColimits (prodComonad Bool) :=
      prodComonad_preserves_directed_colimits Bool
    have hNat : PreservesDirectedColimits (prodComonad Nat) :=
      prodComonad_preserves_directed_colimits Nat
    refine ⟨hBool, hNat, punit_compact, ?_, ?_⟩
    · exact (compact_comod_iff_carrier (prodComonad Bool) hBool
        (cofreeComod (prodComonad Bool) PUnit)).mpr punit_bool_compact
    · intro h
      exact punit_nat_not_compact
        ((compact_comod_iff_carrier (prodComonad Nat) hNat
          (cofreeComod (prodComonad Nat) PUnit)).mp h)
