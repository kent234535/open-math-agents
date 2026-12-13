import OMAStatements.S_mo_501360

namespace OMA.S_mo_501360

private def pshId {C : SiteData} (F : PSh C) : PShHom F F where
  app s := s
  nat _ _ := rfl

private lemma sep_of_comp {C : SiteData} {F G H : PSh C}
    (f : PShHom F G) (g : PShHom G H)
    (h : IsSeparated (pshComp f g)) : IsSeparated f := by
  intro T s
  let s' : (fiberProd (pshComp f g) (pshComp f g)).sec T :=
    ⟨s.1, congrArg g.app s.2⟩
  rcases h T s' with ⟨S, p, hp, lift, hlift, huniq⟩
  have hlift' : (diagonal f).app lift = (fiberProd f f).res p s := by
    apply Subtype.ext
    exact congrArg (fun t => t.1) hlift
  refine ⟨S, p, hp, lift, hlift', fun U u x hx => ?_⟩
  have hx' : (diagonal (pshComp f g)).app x =
      (fiberProd (pshComp f g) (pshComp f g)).res u s' := by
    apply Subtype.ext
    exact congrArg (fun t => t.1) hx
  exact huniq U u x hx'

private lemma sep_of_sep_terminal {C : SiteData} {F G : PSh C}
    (f : PShHom F G) (h : IsSeparated (toTerminal F)) : IsSeparated f :=
  sep_of_comp f (toTerminal G) h

private lemma locSep_of_sep_cover {C : SiteData} {F G : PSh C}
    (f : PShHom F G)
    (h : ∃ cov : OpenCover F, ∀ i : cov.Idx, IsSeparated (toTerminal (cov.U i))) :
    IsLocallySeparated f := by
  rcases h with ⟨cov, hcov⟩
  exact ⟨cov, fun i => sep_of_sep_terminal (pshComp (cov.map i) f) (hcov i)⟩

private lemma locSep_of_sep {C : SiteData} {F G : PSh C}
    (f : PShHom F G) (hf : IsSeparated f) : IsLocallySeparated f := by
  let cov : OpenCover F :=
    { Idx := Unit
      U := fun _ => F
      map := fun _ => pshId F
      rep_open := fun _ T s =>
        ⟨T, C.id T, C.open_id T, s, (F.res_id s).symm, fun U u x hx =>
          ⟨u, ⟨C.comp_id u, hx.symm⟩, fun a' ha' _ => by
            rw [← C.comp_id a', ha']⟩⟩
      covers := fun T s =>
        ⟨Unit, fun _ => ⟨T, C.id T⟩, C.cover_id T, fun _ => ⟨(), s, (F.res_id s).symm⟩⟩ }
  exact ⟨cov, fun _ => hf⟩

private lemma sep_baseChange {C : SiteData} {F G G' : PSh C}
    (f : PShHom F G) (g : PShHom G' G) (hf : IsSeparated f) :
    IsSeparated (fiberProdSnd f g) := by
  intro T s
  rcases s with ⟨⟨⟨⟨x₁, y₁⟩, hxy₁⟩, ⟨⟨x₂, y₂⟩, hxy₂⟩⟩, hy⟩
  change y₁ = y₂ at hy
  have hfx : f.app x₁ = f.app x₂ := by
    rw [hxy₁, hy, ← hxy₂]
  let sF : (fiberProd f f).sec T := ⟨(x₁, x₂), hfx⟩
  rcases hf T sF with ⟨S, p, hp, liftF, hliftF, huniqF⟩
  have hliftF1 : liftF = F.res p x₁ := congrArg (fun t => t.1.1) hliftF
  have hliftF2 : liftF = F.res p x₂ := congrArg (fun t => t.1.2) hliftF
  have hliftFG : f.app liftF = g.app (G'.res p y₁) := by
    rw [hliftF1, f.nat p x₁, hxy₁, ← g.nat p y₁]
  let lift : (fiberProd f g).sec S := ⟨(liftF, G'.res p y₁), hliftFG⟩
  have hlift : (diagonal (fiberProdSnd f g)).app lift =
      (fiberProd (fiberProdSnd f g) (fiberProdSnd f g)).res p
        ⟨(⟨(x₁, y₁), hxy₁⟩, ⟨(x₂, y₂), hxy₂⟩), hy⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext hliftF1 rfl
    · apply Subtype.ext
      exact Prod.ext hliftF2 (congrArg (G'.res p) hy)
  refine ⟨S, p, hp, lift, hlift, fun U u q hq => ?_⟩
  rcases q with ⟨⟨x, y⟩, hxy⟩
  have hx1 : x = F.res u x₁ := congrArg (fun t => t.1.1.1.1) hq
  have hx2 : x = F.res u x₂ := congrArg (fun t => t.1.2.1.1) hq
  have hy1 : y = G'.res u y₁ := congrArg (fun t => t.1.1.1.2) hq
  have hxF : (diagonal f).app x = (fiberProd f f).res u sF := by
    apply Subtype.ext
    exact Prod.ext hx1 hx2
  rcases huniqF U u x hxF with ⟨a, ⟨hap, halift⟩, hauniq⟩
  refine ⟨a, ⟨hap, ?_⟩, fun a' ha'p ha'lift => ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact halift
    · change G'.res a (G'.res p y₁) = y
      rw [← G'.res_comp a p y₁, hap, hy1]
  · exact hauniq a' ha'p (congrArg (fun t => t.1.1) ha'lift)

private lemma locSep_baseChange {C : SiteData} {F G G' : PSh C}
    (f : PShHom F G) (g : PShHom G' G) (hf : IsLocallySeparated f) :
    IsLocallySeparated (fiberProdSnd f g) := by
  rcases hf with ⟨cov, hcov⟩
  let cov' : OpenCover (fiberProd f g) :=
    { Idx := cov.Idx
      U := fun i => fiberProd (pshComp (cov.map i) f) g
      map := fun i =>
        { app := fun q => ⟨((cov.map i).app q.1.1, q.1.2), q.2⟩
          nat := fun u q => by
            apply Subtype.ext
            exact Prod.ext ((cov.map i).nat u q.1.1) rfl }
      rep_open := fun i T q => by
        rcases q with ⟨⟨x, y⟩, hxy⟩
        rcases cov.rep_open i T x with ⟨S, p, hp, liftU, hliftU, huniqU⟩
        have hliftUG : (pshComp (cov.map i) f).app liftU = g.app (G'.res p y) := by
          change f.app ((cov.map i).app liftU) = g.app (G'.res p y)
          rw [hliftU, f.nat p x, hxy, ← g.nat p y]
        let lift : (fiberProd (pshComp (cov.map i) f) g).sec S :=
          ⟨(liftU, G'.res p y), hliftUG⟩
        have hlift : (⟨((cov.map i).app liftU, G'.res p y), hliftUG⟩ : (fiberProd f g).sec S) =
            (fiberProd f g).res p ⟨(x, y), hxy⟩ := by
          apply Subtype.ext
          exact Prod.ext hliftU rfl
        refine ⟨S, p, hp, lift, hlift, fun U u r hr => ?_⟩
        rcases r with ⟨⟨w, y'⟩, hwy'⟩
        have hw : (cov.map i).app w = F.res u x := congrArg (fun t => t.1.1) hr
        have hy' : y' = G'.res u y := congrArg (fun t => t.1.2) hr
        rcases huniqU U u w hw with ⟨a, ⟨hap, halift⟩, hauniq⟩
        refine ⟨a, ⟨hap, ?_⟩, fun a' ha'p ha'lift => ?_⟩
        · apply Subtype.ext
          apply Prod.ext
          · exact halift
          · change G'.res a (G'.res p y) = y'
            rw [← G'.res_comp a p y, hap, hy']
        · exact hauniq a' ha'p (congrArg (fun t => t.1.1) ha'lift)
      covers := fun T q => by
        rcases q with ⟨⟨x, y⟩, hxy⟩
        rcases cov.covers T x with ⟨ι, c, hc, hlift⟩
        refine ⟨ι, c, hc, fun α => ?_⟩
        rcases hlift α with ⟨i, w, hw⟩
        have hwy : (pshComp (cov.map i) f).app w = g.app (G'.res (c α).2 y) := by
          change f.app ((cov.map i).app w) = g.app (G'.res (c α).2 y)
          rw [hw, f.nat (c α).2 x, hxy, ← g.nat (c α).2 y]
        refine ⟨i, ⟨(w, G'.res (c α).2 y), hwy⟩, ?_⟩
        apply Subtype.ext
        exact Prod.ext hw rfl }
  refine ⟨cov', fun i => sep_baseChange (pshComp (cov.map i) f) g (hcov i)⟩

private lemma sep_comp {C : SiteData} {F G H : PSh C}
    (f : PShHom F G) (g : PShHom G H)
    (hf : IsSeparated f) (hg : IsSeparated g) :
    IsSeparated (pshComp f g) := by
  intro T s
  rcases s with ⟨⟨x₁, x₂⟩, hgfx⟩
  let sG : (fiberProd g g).sec T := ⟨(f.app x₁, f.app x₂), hgfx⟩
  rcases hg T sG with ⟨S₁, p₁, hp₁, liftG, hliftG, huniqG⟩
  have hliftG1 : liftG = G.res p₁ (f.app x₁) := congrArg (fun t => t.1.1) hliftG
  have hliftG2 : liftG = G.res p₁ (f.app x₂) := congrArg (fun t => t.1.2) hliftG
  have hf12 : f.app (F.res p₁ x₁) = f.app (F.res p₁ x₂) := by
    rw [f.nat p₁ x₁, f.nat p₁ x₂, ← hliftG1, hliftG2]
  let sF : (fiberProd f f).sec S₁ := ⟨(F.res p₁ x₁, F.res p₁ x₂), hf12⟩
  rcases hf S₁ sF with ⟨S₂, p₂, hp₂, liftF, hliftF, huniqF⟩
  have hliftF1 : liftF = F.res p₂ (F.res p₁ x₁) := congrArg (fun t => t.1.1) hliftF
  have hliftF2 : liftF = F.res p₂ (F.res p₁ x₂) := congrArg (fun t => t.1.2) hliftF
  have hlift : (diagonal (pshComp f g)).app liftF =
      (fiberProd (pshComp f g) (pshComp f g)).res (C.comp p₂ p₁) ⟨(x₁, x₂), hgfx⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · change liftF = F.res (C.comp p₂ p₁) x₁
      rw [F.res_comp p₂ p₁ x₁]
      exact hliftF1
    · change liftF = F.res (C.comp p₂ p₁) x₂
      rw [F.res_comp p₂ p₁ x₂]
      exact hliftF2
  refine ⟨S₂, C.comp p₂ p₁, C.closed_comp hp₂ hp₁, liftF, hlift, fun U u x hx => ?_⟩
  have hx1 : x = F.res u x₁ := congrArg (fun t => t.1.1) hx
  have hx2 : x = F.res u x₂ := congrArg (fun t => t.1.2) hx
  have hfxG : (diagonal g).app (f.app x) = (fiberProd g g).res u sG := by
    apply Subtype.ext
    apply Prod.ext
    · change f.app x = G.res u (f.app x₁)
      rw [hx1, f.nat u x₁]
    · change f.app x = G.res u (f.app x₂)
      rw [hx2, f.nat u x₂]
  rcases huniqG U u (f.app x) hfxG with ⟨a₁, ⟨ha₁p, ha₁lift⟩, ha₁uniq⟩
  have hxF : (diagonal f).app x = (fiberProd f f).res a₁ sF := by
    apply Subtype.ext
    apply Prod.ext
    · change x = F.res a₁ (F.res p₁ x₁)
      rw [← F.res_comp a₁ p₁ x₁, ha₁p, hx1]
    · change x = F.res a₁ (F.res p₁ x₂)
      rw [← F.res_comp a₁ p₁ x₂, ha₁p, hx2]
  rcases huniqF U a₁ x hxF with ⟨a₂, ⟨ha₂p, ha₂lift⟩, ha₂uniq⟩
  refine ⟨a₂, ⟨?_, ha₂lift⟩, fun a₂' ha₂'p ha₂'lift => ?_⟩
  · rw [← C.comp_assoc a₂ p₂ p₁, ha₂p, ha₁p]
  · have ha₁' : C.comp a₂' p₂ = a₁ := by
      apply ha₁uniq (C.comp a₂' p₂)
      · rw [C.comp_assoc a₂' p₂ p₁]
        exact ha₂'p
      · rw [hliftG1, ← G.res_comp (C.comp a₂' p₂) p₁ (f.app x₁),
          C.comp_assoc a₂' p₂ p₁, ha₂'p, ← f.nat u x₁, ← hx1]
    exact ha₂uniq a₂' ha₁' ha₂'lift

private lemma locSep_of_comp {C : SiteData} {F G H : PSh C}
    (f : PShHom F G) (g : PShHom G H)
    (h : IsLocallySeparated (pshComp f g)) : IsLocallySeparated f := by
  rcases h with ⟨cov, hcov⟩
  refine ⟨cov, fun i => sep_of_comp (pshComp (cov.map i) f) g ?_⟩
  exact hcov i

/-- Three-object poset site representing ∅ ⊂ U₁₂ ⊂ 𝔸¹ (for the line with two origins). -/
private inductive LineObj : Type
  | empty
  | punct
  | line

private def lineLe : LineObj → LineObj → Prop
  | LineObj.empty, _ => True
  | LineObj.punct, LineObj.punct => True
  | LineObj.punct, LineObj.line => True
  | LineObj.line, LineObj.line => True
  | _, _ => False

private lemma lineLe_refl (a : LineObj) : lineLe a a := by
  cases a <;> exact trivial

private lemma lineLe_trans {a b c : LineObj} (h1 : lineLe a b) (h2 : lineLe b c) : lineLe a c := by
  cases a <;> cases b <;> cases c <;>
    first | exact trivial | exact False.elim h1 | exact False.elim h2

private def lineSite : SiteData where
  Obj := LineObj
  Hom a b := PLift (lineLe a b)
  id a := ⟨lineLe_refl a⟩
  comp f g := ⟨lineLe_trans f.down g.down⟩
  id_comp f := by
    cases f
    rfl
  comp_id f := by
    cases f
    rfl
  comp_assoc _ _ _ := rfl
  IsOpenImm _ := True
  IsClosedImm {a b} _ := a = b ∨ a = LineObj.empty
  open_id _ := trivial
  closed_comp {a b c} {_ _} h1 h2 := by
    cases h1 with
    | inl hab =>
      subst hab
      exact h2
    | inr ha0 =>
      exact Or.inr ha0
  IsCover {T} {_} cov := T = LineObj.empty ∨ ∃ α, (cov α).1 = T
  cover_id T := Or.inr ⟨(), rfl⟩

/-- The line with two origins as a presheaf on lineSite: two copies of 𝔸¹ glued along U₁₂. -/
private def doubleOriginLine : PSh lineSite where
  sec
    | LineObj.empty => Unit
    | LineObj.punct => Unit
    | LineObj.line => Bool
  res {X Y} f s :=
    match X, Y, f, s with
    | LineObj.empty, _, _, _ => ()
    | LineObj.punct, _, _, _ => ()
    | LineObj.line, LineObj.line, _, b => b
    | LineObj.line, LineObj.empty, f, _ => False.elim f.down
    | LineObj.line, LineObj.punct, f, _ => False.elim f.down
  res_id {X} s := by
    match X, s with
    | LineObj.empty, () => rfl
    | LineObj.punct, () => rfl
    | LineObj.line, _ => rfl
  res_comp {X Y Z} f g s := by
    match X, Y, Z, f, g, s with
    | LineObj.empty, _, _, _, _, _ => rfl
    | LineObj.punct, _, _, _, _, _ => rfl
    | LineObj.line, LineObj.line, LineObj.line, _, _, _ => rfl
    | LineObj.line, LineObj.empty, _, f, _, _ => exact False.elim f.down
    | LineObj.line, LineObj.punct, _, f, _, _ => exact False.elim f.down
    | LineObj.line, LineObj.line, LineObj.empty, _, g, _ => exact False.elim g.down
    | LineObj.line, LineObj.line, LineObj.punct, _, g, _ => exact False.elim g.down

/-- Representable affine line h_line on lineSite. -/
private def affineLine : PSh lineSite where
  sec _ := Unit
  res _ _ := ()
  res_id _ := rfl
  res_comp _ _ _ := rfl

private lemma affineLine_sep : IsSeparated (toTerminal affineLine) := by
  intro T s
  rcases s with ⟨⟨⟨⟩, ⟨⟩⟩, _⟩
  refine ⟨T, lineSite.id T, ?_, (), ?_, fun U u ⟨⟩ _ => ?_⟩
  · change T = T ∨ T = LineObj.empty
    exact Or.inl rfl
  · apply Subtype.ext
    exact Prod.ext rfl rfl
  · refine ⟨u, ⟨?_, rfl⟩, fun a' _ _ => ?_⟩
    · cases u
      rfl
    · cases a'
      cases u
      rfl

private def openChart (b : Bool) : PShHom affineLine doubleOriginLine where
  app {X} _ :=
    match X with
    | LineObj.empty => ()
    | LineObj.punct => ()
    | LineObj.line => b
  nat {X Y} u _ := by
    match X, Y, u with
    | LineObj.empty, _, _ => rfl
    | LineObj.punct, _, _ => rfl
    | LineObj.line, LineObj.line, _ => rfl
    | LineObj.line, LineObj.empty, u => exact False.elim u.down
    | LineObj.line, LineObj.punct, u => exact False.elim u.down

private lemma openChart_rep (b : Bool) : RepIn (@lineSite.IsOpenImm) (openChart b) := by
  intro T s
  match T, s with
  | LineObj.empty, () =>
    refine ⟨LineObj.empty, ⟨trivial⟩, trivial, (), rfl, fun U u ⟨⟩ _ => ?_⟩
    exact ⟨u, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; cases u; rfl⟩
  | LineObj.punct, () =>
    refine ⟨LineObj.punct, ⟨trivial⟩, trivial, (), rfl, fun U u ⟨⟩ _ => ?_⟩
    exact ⟨u, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; cases u; rfl⟩
  | LineObj.line, s =>
    cases b <;> cases s
    · refine ⟨LineObj.line, ⟨trivial⟩, trivial, (), rfl, fun U u ⟨⟩ _ => ?_⟩
      exact ⟨u, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; cases u; rfl⟩
    · refine ⟨LineObj.punct, ⟨trivial⟩, trivial, (), rfl, fun U u ⟨⟩ hx => ?_⟩
      match U with
      | LineObj.empty =>
        exact ⟨⟨trivial⟩, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; rfl⟩
      | LineObj.punct =>
        exact ⟨⟨trivial⟩, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; rfl⟩
      | LineObj.line => cases hx
    · refine ⟨LineObj.punct, ⟨trivial⟩, trivial, (), rfl, fun U u ⟨⟩ hx => ?_⟩
      match U with
      | LineObj.empty =>
        exact ⟨⟨trivial⟩, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; rfl⟩
      | LineObj.punct =>
        exact ⟨⟨trivial⟩, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; rfl⟩
      | LineObj.line => cases hx
    · refine ⟨LineObj.line, ⟨trivial⟩, trivial, (), rfl, fun U u ⟨⟩ _ => ?_⟩
      exact ⟨u, ⟨by cases u; rfl, rfl⟩, fun a' _ _ => by cases a'; cases u; rfl⟩

private lemma doubleOrigin_locSep_not_sep :
    ∃ (C : SiteData) (L : PSh C),
      IsLocallySeparated (toTerminal L) ∧ ¬ IsSeparated (toTerminal L) := by
  refine ⟨lineSite, doubleOriginLine, ?_, ?_⟩
  · let cov : OpenCover doubleOriginLine :=
      { Idx := Bool
        U := fun _ => affineLine
        map := openChart
        rep_open := openChart_rep
        covers := fun T s =>
          ⟨Unit, fun _ => ⟨T, lineSite.id T⟩, lineSite.cover_id T, fun _ => by
            match T, s with
            | LineObj.empty, () => exact ⟨false, (), rfl⟩
            | LineObj.punct, () => exact ⟨false, (), rfl⟩
            | LineObj.line, b => exact ⟨b, (), rfl⟩⟩ }
    exact locSep_of_sep_cover (toTerminal doubleOriginLine) ⟨cov, fun _ => affineLine_sep⟩
  · intro hsep
    let T : lineSite.Obj := LineObj.line
    let s : (fiberProd (toTerminal doubleOriginLine) (toTerminal doubleOriginLine)).sec T :=
      ⟨(false, true), rfl⟩
    rcases hsep T s with ⟨S, p, hp, lift, hlift, huniq⟩
    change S = LineObj.line ∨ S = LineObj.empty at hp
    cases hp with
    | inl hS2 =>
      subst hS2
      have h1 : lift = false := congrArg (fun t => t.1.1) hlift
      have h2 : lift = true := congrArg (fun t => t.1.2) hlift
      exact Bool.false_ne_true (h1.symm.trans h2)
    | inr hS0 =>
      subst hS0
      rcases huniq LineObj.punct ⟨trivial⟩ () (Subtype.ext (Prod.ext rfl rfl)) with ⟨a, _, _⟩
      exact a.down

end OMA.S_mo_501360

theorem OMA.solution : type_of% @OMA.S_mo_501360.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, OMA.S_mo_501360.doubleOrigin_locSep_not_sep⟩
  · intro C F G H f g; exact OMA.S_mo_501360.sep_of_comp f g
  · intro C F G f; exact OMA.S_mo_501360.sep_of_sep_terminal f
  · intro C F G f; exact OMA.S_mo_501360.locSep_of_sep_cover f
  · intro C F G f; exact OMA.S_mo_501360.locSep_of_sep f
  · intro C F G G' f g; exact OMA.S_mo_501360.sep_baseChange f g
  · intro C F G G' f g; exact OMA.S_mo_501360.locSep_baseChange f g
  · intro C F G H f g; exact OMA.S_mo_501360.sep_comp f g
  · intro C F G H f g; exact OMA.S_mo_501360.locSep_of_comp f g
