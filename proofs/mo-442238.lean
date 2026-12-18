import OMAStatements.S_mo_442238

open OMA.S_mo_442238

/-!
# Proof of `mo-442238` (*Presenting geometric morphisms by geometric morphisms*)

Constructive, zero-`Classical.choice` proof (`[propext, Quot.sound]` only) of all four
pillars in `OMA.S_mo_442238.main`.
-/

-- ============================================================================
-- Section 1: Cofiltered comma characterization of coend equality
-- ============================================================================

private def SameCoend {A B : SmallCat} (u : Functor A B) (X : PSh A) (b : B.Obj)
    (e₁ e₂ : CoendElem u X b) : Prop :=
  ∃ (a₀ : A.Obj) (α₀ : B.Hom b (u.obj a₀)) (g₁ : A.Hom a₀ e₁.obj) (g₂ : A.Hom a₀ e₂.obj),
    B.comp α₀ (u.map g₁) = e₁.mor ∧
    B.comp α₀ (u.map g₂) = e₂.mor ∧
    X.map g₁ e₁.val = X.map g₂ e₂.val

private theorem sameCoend_refl {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    (e : CoendElem u X b) : SameCoend u X b e e := by
  refine ⟨e.obj, e.mor, A.id e.obj, A.id e.obj, ?_, ?_, rfl⟩
  · rw [u.map_id, B.comp_id]
  · rw [u.map_id, B.comp_id]

private theorem sameCoend_symm {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {e₁ e₂ : CoendElem u X b} (h : SameCoend u X b e₁ e₂) : SameCoend u X b e₂ e₁ := by
  rcases h with ⟨a₀, α₀, g₁, g₂, h₁, h₂, hv⟩
  exact ⟨a₀, α₀, g₂, g₁, h₂, h₁, hv.symm⟩

private theorem sameCoend_trans {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    (hc : CofilteredComma u b) {e₁ e₂ e₃ : CoendElem u X b}
    (h₁₂ : SameCoend u X b e₁ e₂) (h₂₃ : SameCoend u X b e₂ e₃) :
    SameCoend u X b e₁ e₃ := by
  rcases h₁₂ with ⟨c₁, γ₁, g₁, g₂, hg₁, hg₂, hv₁₂⟩
  rcases h₂₃ with ⟨c₂, γ₂, k₂, k₃, hk₂, hk₃, hv₂₃⟩
  rcases hc.2.1 c₁ c₂ γ₁ γ₂ with ⟨d, δ, p, q, hp, hq⟩
  have hpar : B.comp δ (u.map (A.comp p g₂)) = B.comp δ (u.map (A.comp q k₂)) := by
    rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hp, hq, hg₂, hk₂]
  rcases hc.2.2 d e₂.obj δ (A.comp p g₂) (A.comp q k₂) hpar with ⟨d', δ', r, hreq, hrmor⟩
  refine ⟨d', δ', A.comp r (A.comp p g₁), A.comp r (A.comp q k₃), ?_, ?_, ?_⟩
  · rw [u.map_comp, u.map_comp, ← B.assoc, hrmor, ← B.assoc, hp, hg₁]
  · rw [u.map_comp, u.map_comp, ← B.assoc, hrmor, ← B.assoc, hq, hk₃]
  · calc X.map (A.comp r (A.comp p g₁)) e₁.val
        _ = X.map r (X.map p (X.map g₁ e₁.val)) := by rw [X.map_comp, X.map_comp]
        _ = X.map r (X.map p (X.map g₂ e₂.val)) := by rw [hv₁₂]
        _ = X.map (A.comp r (A.comp p g₂)) e₂.val := by rw [← X.map_comp, ← X.map_comp, A.assoc]
        _ = X.map (A.comp r (A.comp q k₂)) e₂.val := by rw [hreq]
        _ = X.map r (X.map q (X.map k₂ e₂.val)) := by rw [X.map_comp, X.map_comp]
        _ = X.map r (X.map q (X.map k₃ e₃.val)) := by rw [hv₂₃]
        _ = X.map (A.comp r (A.comp q k₃)) e₃.val := by rw [← X.map_comp, ← X.map_comp, A.assoc]

private theorem sameCoend_of_rel {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {e₁ e₂ : CoendElem u X b} (h : CoendRel u X b e₁ e₂) : SameCoend u X b e₁ e₂ := by
  cases h with
  | step g x α =>
    refine ⟨_, α, g, A.id _, rfl, ?_, ?_⟩
    · rw [u.map_id, B.comp_id]
    · rw [X.map_id]

private theorem quot_mk_step {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {a a₀ : A.Obj} {x : X.obj a} {α : B.Hom b (u.obj a)} {α₀ : B.Hom b (u.obj a₀)}
    (g : A.Hom a₀ a) (hmor : B.comp α₀ (u.map g) = α) :
    Quot.mk (CoendRel u X b) ⟨a, x, α⟩ = Quot.mk (CoendRel u X b) ⟨a₀, X.map g x, α₀⟩ := by
  subst hmor
  exact Quot.sound (CoendRel.step g x α₀)

private theorem quot_mk_eq_of_sameCoend {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    {e₁ e₂ : CoendElem u X b} (h : SameCoend u X b e₁ e₂) :
    Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) e₂ := by
  rcases h with ⟨a₀, α₀, g₁, g₂, h₁, h₂, hv⟩
  rw [quot_mk_step g₁ h₁, quot_mk_step g₂ h₂, hv]

private theorem sameCoend_of_quot_eq {A B : SmallCat} {u : Functor A B} {X : PSh A} {b : B.Obj}
    (hc : CofilteredComma u b) {e₁ e₂ : CoendElem u X b}
    (heq : Quot.mk (CoendRel u X b) e₁ = Quot.mk (CoendRel u X b) e₂) :
    SameCoend u X b e₁ e₂ := by
  let P : lanObj u X b → Prop :=
    Quot.lift (fun e => SameCoend u X b e₁ e) (by
      intro x y hxy
      exact propext
        ⟨fun hx => sameCoend_trans hc hx (sameCoend_of_rel hxy),
         fun hy => sameCoend_trans hc hy (sameCoend_symm (sameCoend_of_rel hxy))⟩)
  have h1 : P (Quot.mk (CoendRel u X b) e₁) := sameCoend_refl e₁
  rw [heq] at h1
  exact h1

-- ============================================================================
-- Section 2: Pillar 1 (Forward) — Cofiltered comma implies 1-geometric + monos
-- ============================================================================

private theorem cofiltered_preservesTerminal {A B : SmallCat} (u : Functor A B)
    (hc : ∀ b : B.Obj, CofilteredComma u b) : PreservesTerminal u := by
  intro b
  constructor
  · rcases (hc b).1 with ⟨a, ⟨α⟩⟩
    exact ⟨Quot.mk (CoendRel u (termPSh A) b) ⟨a, PUnit.unit, α⟩⟩
  · intro q₁ q₂
    induction q₁ using Quot.ind with
    | _ e₁ =>
      induction q₂ using Quot.ind with
      | _ e₂ =>
        rcases (hc b).2.1 e₁.obj e₂.obj e₁.mor e₂.mor with ⟨a₃, α₃, g₁, g₂, h₁, h₂⟩
        exact quot_mk_eq_of_sameCoend ⟨a₃, α₃, g₁, g₂, h₁, h₂, rfl⟩

private theorem cofiltered_preservesPullbacks {A B : SmallCat} (u : Functor A B)
    (hc : ∀ b : B.Obj, CofilteredComma u b) : PreservesPullbacks u := by
  intro X Y Z f k b
  constructor
  · -- Injectivity of comparison map
    intro q₁ q₂ hcmp
    induction q₁ using Quot.ind with
    | _ e₁ =>
      induction q₂ using Quot.ind with
      | _ e₂ =>
        have hpair : ((lanMap u (pbFst f k)).app b (Quot.mk _ e₁),
            (lanMap u (pbSnd f k)).app b (Quot.mk _ e₁)) =
          ((lanMap u (pbFst f k)).app b (Quot.mk _ e₂),
            (lanMap u (pbSnd f k)).app b (Quot.mk _ e₂)) := congrArg Subtype.val hcmp
        have hfst : Quot.mk (CoendRel u X b) ⟨e₁.obj, e₁.val.val.1, e₁.mor⟩ =
            Quot.mk (CoendRel u X b) ⟨e₂.obj, e₂.val.val.1, e₂.mor⟩ := congrArg Prod.fst hpair
        have hsnd : Quot.mk (CoendRel u Y b) ⟨e₁.obj, e₁.val.val.2, e₁.mor⟩ =
            Quot.mk (CoendRel u Y b) ⟨e₂.obj, e₂.val.val.2, e₂.mor⟩ := congrArg Prod.snd hpair
        rcases sameCoend_of_quot_eq (hc b) hfst with ⟨c₁, γ₁, p₁, p₂, hp₁, hp₂, hpx⟩
        rcases sameCoend_of_quot_eq (hc b) hsnd with ⟨c₂, γ₂, r₁, r₂, hr₁, hr₂, hry⟩
        rcases (hc b).2.1 c₁ c₂ γ₁ γ₂ with ⟨d, δ, s₁, s₂, hs₁, hs₂⟩
        have hpar₁ : B.comp δ (u.map (A.comp s₁ p₁)) = B.comp δ (u.map (A.comp s₂ r₁)) := by
          rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hs₁, hs₂, hp₁, hr₁]
        rcases (hc b).2.2 d e₁.obj δ (A.comp s₁ p₁) (A.comp s₂ r₁) hpar₁ with
          ⟨d₁, δ₁, t₁, ht₁eq, ht₁mor⟩
        have hpar₂ : B.comp δ₁ (u.map (A.comp t₁ (A.comp s₁ p₂))) =
            B.comp δ₁ (u.map (A.comp t₁ (A.comp s₂ r₂))) := by
          calc B.comp δ₁ (u.map (A.comp t₁ (A.comp s₁ p₂)))
            _ = B.comp (B.comp δ₁ (u.map t₁)) (u.map (A.comp s₁ p₂)) := by rw [u.map_comp, B.assoc]
            _ = B.comp (B.comp δ (u.map s₁)) (u.map p₂) := by rw [ht₁mor, u.map_comp, B.assoc]
            _ = e₂.mor := by rw [hs₁, hp₂]
            _ = B.comp (B.comp δ (u.map s₂)) (u.map r₂) := by rw [hs₂, hr₂]
            _ = B.comp (B.comp δ₁ (u.map t₁)) (u.map (A.comp s₂ r₂)) := by rw [ht₁mor, u.map_comp, B.assoc]
            _ = B.comp δ₁ (u.map (A.comp t₁ (A.comp s₂ r₂))) := by
                  simp only [u.map_comp, B.assoc]
        rcases (hc b).2.2 d₁ e₂.obj δ₁ (A.comp t₁ (A.comp s₁ p₂)) (A.comp t₁ (A.comp s₂ r₂)) hpar₂ with
          ⟨d₂, δ₂, t₂, ht₂eq, ht₂mor⟩
        let g₁ : A.Hom d₂ e₁.obj := A.comp t₂ (A.comp t₁ (A.comp s₁ p₁))
        let g₂ : A.Hom d₂ e₂.obj := A.comp t₂ (A.comp t₁ (A.comp s₁ p₂))
        have hg₁_alt : g₁ = A.comp t₂ (A.comp t₁ (A.comp s₂ r₁)) := by
          dsimp [g₁]; rw [ht₁eq]
        have hg₂_alt : g₂ = A.comp t₂ (A.comp t₁ (A.comp s₂ r₂)) := by
          dsimp [g₂]; rw [ht₂eq]
        have hmor₁ : B.comp δ₂ (u.map g₁) = e₁.mor := by
          dsimp [g₁]
          rw [u.map_comp, ← B.assoc, ht₂mor, u.map_comp, ← B.assoc, ht₁mor,
            u.map_comp, ← B.assoc, hs₁, hp₁]
        have hmor₂ : B.comp δ₂ (u.map g₂) = e₂.mor := by
          dsimp [g₂]
          rw [u.map_comp, ← B.assoc, ht₂mor, u.map_comp, ← B.assoc, ht₁mor,
            u.map_comp, ← B.assoc, hs₁, hp₂]
        have hx_eq : X.map g₁ e₁.val.val.1 = X.map g₂ e₂.val.val.1 := by
          dsimp [g₁, g₂]
          simp only [X.map_comp]
          exact congrArg (X.map t₂) (congrArg (X.map t₁) (congrArg (X.map s₁) hpx))
        have hy_eq : Y.map g₁ e₁.val.val.2 = Y.map g₂ e₂.val.val.2 := by
          rw [hg₁_alt, hg₂_alt]
          simp only [Y.map_comp]
          exact congrArg (Y.map t₂) (congrArg (Y.map t₁) (congrArg (Y.map s₂) hry))
        apply quot_mk_eq_of_sameCoend
        refine ⟨d₂, δ₂, g₁, g₂, hmor₁, hmor₂, ?_⟩
        apply Subtype.ext
        exact Prod.ext hx_eq hy_eq
  · -- Surjectivity of comparison map
    rintro ⟨⟨q₁, q₂⟩, hEq⟩
    induction q₁ using Quot.ind with
    | _ e₁ =>
      induction q₂ using Quot.ind with
      | _ e₂ =>
        change Quot.mk (CoendRel u Z b) ⟨e₁.obj, f.app e₁.obj e₁.val, e₁.mor⟩ =
          Quot.mk (CoendRel u Z b) ⟨e₂.obj, k.app e₂.obj e₂.val, e₂.mor⟩ at hEq
        rcases sameCoend_of_quot_eq (hc b) hEq with ⟨a₀, α₀, g₁, g₂, h₁, h₂, hv⟩
        dsimp at h₁ h₂ hv
        have hprop : f.app a₀ (X.map g₁ e₁.val) = k.app a₀ (Y.map g₂ e₂.val) := by
          rw [f.naturality, k.naturality, hv]
        let elem : CoendElem u (pullbackPSh f k) b :=
          ⟨a₀, ⟨(X.map g₁ e₁.val, Y.map g₂ e₂.val), hprop⟩, α₀⟩
        refine ⟨Quot.mk (CoendRel u (pullbackPSh f k) b) elem, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change Quot.mk (CoendRel u X b) ⟨a₀, X.map g₁ e₁.val, α₀⟩ = Quot.mk (CoendRel u X b) e₁
          exact quot_mk_eq_of_sameCoend ⟨a₀, α₀, A.id a₀, g₁, by rw [u.map_id, B.comp_id], h₁,
            by rw [X.map_id]⟩
        · change Quot.mk (CoendRel u Y b) ⟨a₀, Y.map g₂ e₂.val, α₀⟩ = Quot.mk (CoendRel u Y b) e₂
          exact quot_mk_eq_of_sameCoend ⟨a₀, α₀, A.id a₀, g₂, by rw [u.map_id, B.comp_id], h₂,
            by rw [Y.map_id]⟩

private theorem cofiltered_preservesMonos {A B : SmallCat} (u : Functor A B)
    (hc : ∀ b : B.Obj, CofilteredComma u b) : PreservesMonos u := by
  intro X Y m hm b q₁ q₂ hmq
  induction q₁ using Quot.ind with
  | _ e₁ =>
    induction q₂ using Quot.ind with
    | _ e₂ =>
      change Quot.mk (CoendRel u Y b) ⟨e₁.obj, m.app e₁.obj e₁.val, e₁.mor⟩ =
        Quot.mk (CoendRel u Y b) ⟨e₂.obj, m.app e₂.obj e₂.val, e₂.mor⟩ at hmq
      rcases sameCoend_of_quot_eq (hc b) hmq with ⟨a₀, α₀, g₁, g₂, h₁, h₂, hv⟩
      dsimp at h₁ h₂ hv
      have hmx : m.app a₀ (X.map g₁ e₁.val) = m.app a₀ (X.map g₂ e₂.val) := by
        rw [m.naturality, m.naturality, hv]
      exact quot_mk_eq_of_sameCoend ⟨a₀, α₀, g₁, g₂, h₁, h₂, hm a₀ _ _ hmx⟩

-- ============================================================================
-- Section 3: Pillar 1 (Converse) — 1-geometric implies cofiltered comma
-- ============================================================================

private def yonedaPSh (A : SmallCat) (a : A.Obj) : PSh A where
  obj x := A.Hom x a
  map g h := A.comp g h
  map_id _ h := A.id_comp h
  map_comp f g h := A.assoc f g h

private def yonedaMap {A : SmallCat} {a₁ a₂ : A.Obj} (g : A.Hom a₁ a₂) :
    PShHom (yonedaPSh A a₁) (yonedaPSh A a₂) where
  app _ h := A.comp h g
  naturality f h := A.assoc f h g

private def toTermPSh {A : SmallCat} (X : PSh A) : PShHom X (termPSh A) where
  app _ _ := PUnit.unit
  naturality _ _ := rfl

private def lanYonedaTo {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj) :
    (lanPSh u (yonedaPSh A a)).obj b → B.Hom b (u.obj a) :=
  Quot.lift (fun e => B.comp e.mor (u.map e.val)) (by
    intro e₁ e₂ h
    cases h with
    | step g x α =>
      let x' : A.Hom _ a := x
      change B.comp (B.comp α (u.map g)) (u.map x') = B.comp α (u.map (A.comp g x'))
      rw [u.map_comp, B.assoc])

private def lanYonedaFrom {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (α : B.Hom b (u.obj a)) : (lanPSh u (yonedaPSh A a)).obj b :=
  Quot.mk (CoendRel u (yonedaPSh A a) b) ⟨a, A.id a, α⟩

private theorem lanYonedaTo_from {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (α : B.Hom b (u.obj a)) :
    lanYonedaTo u a b (lanYonedaFrom u a b α) = α := by
  change B.comp α (u.map (A.id a)) = α
  rw [u.map_id, B.comp_id]

private theorem lanYonedaFrom_to {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    (q : (lanPSh u (yonedaPSh A a)).obj b) :
    lanYonedaFrom u a b (lanYonedaTo u a b q) = q := by
  induction q using Quot.ind with
  | _ e =>
    change Quot.mk (CoendRel u (yonedaPSh A a) b) ⟨a, A.id a, B.comp e.mor (u.map e.val)⟩ =
      Quot.mk (CoendRel u (yonedaPSh A a) b) e
    have hs := Quot.sound (CoendRel.step (u := u) (X := yonedaPSh A a) (b := b)
      e.val (A.id a) e.mor)
    have hid : A.comp e.val (A.id a) = e.val := A.comp_id e.val
    exact hs.trans (congrArg
      (fun v : (yonedaPSh A a).obj e.obj => Quot.mk (CoendRel u (yonedaPSh A a) b) ⟨e.obj, v, e.mor⟩)
      hid)

private theorem lanYonedaTo_inj {A B : SmallCat} (u : Functor A B) (a : A.Obj) (b : B.Obj)
    {q₁ q₂ : (lanPSh u (yonedaPSh A a)).obj b}
    (h : lanYonedaTo u a b q₁ = lanYonedaTo u a b q₂) : q₁ = q₂ := by
  rw [← lanYonedaFrom_to u a b q₁, ← lanYonedaFrom_to u a b q₂, h]

private theorem lanYoneda_nat {A B : SmallCat} (u : Functor A B) {a₁ a₂ : A.Obj}
    (g : A.Hom a₁ a₂) (b : B.Obj) (α : B.Hom b (u.obj a₁)) :
    (lanMap u (yonedaMap g)).app b (lanYonedaFrom u a₁ b α) =
      lanYonedaFrom u a₂ b (B.comp α (u.map g)) := by
  apply lanYonedaTo_inj u a₂ b
  rw [lanYonedaTo_from]
  change B.comp α (u.map (A.comp (A.id a₁) g)) = B.comp α (u.map g)
  rw [A.id_comp]

private theorem preservesFinite_cofiltered {A B : SmallCat} (u : Functor A B)
    (hTerm : PreservesTerminal u) (hPb : PreservesPullbacks u) :
    ∀ b : B.Obj, CofilteredComma u b := by
  intro b
  refine ⟨?_, ?_, ?_⟩
  · -- Nonempty
    rcases (hTerm b).1 with ⟨q⟩
    exact Quot.lift (fun e => (⟨e.obj, ⟨e.mor⟩⟩ : ∃ a, Nonempty (B.Hom b (u.obj a))))
      (fun _ _ _ => rfl) q
  · -- Lower bound for pairs
    intro a₁ a₂ α₁ α₂
    let X := yonedaPSh A a₁
    let Y := yonedaPSh A a₂
    let f := toTermPSh X
    let k := toTermPSh Y
    have hsurj := (hPb X Y (termPSh A) f k b).2
    have hEq : (lanMap u f).app b (lanYonedaFrom u a₁ b α₁) =
        (lanMap u k).app b (lanYonedaFrom u a₂ b α₂) := (hTerm b).2 _ _
    rcases hsurj ⟨(lanYonedaFrom u a₁ b α₁, lanYonedaFrom u a₂ b α₂), hEq⟩ with ⟨q, hq⟩
    induction q using Quot.ind with
    | _ e =>
      have hpair := congrArg Subtype.val hq
      have h1 : (lanMap u (pbFst f k)).app b (Quot.mk _ e) = lanYonedaFrom u a₁ b α₁ :=
        congrArg Prod.fst hpair
      have h2 : (lanMap u (pbSnd f k)).app b (Quot.mk _ e) = lanYonedaFrom u a₂ b α₂ :=
        congrArg Prod.snd hpair
      have hm1 := congrArg (lanYonedaTo u a₁ b) h1
      have hm2 := congrArg (lanYonedaTo u a₂ b) h2
      rw [lanYonedaTo_from] at hm1 hm2
      exact ⟨e.obj, e.mor, e.val.val.1, e.val.val.2, hm1, hm2⟩
  · -- Equalizer of parallel arrows
    intro a₁ a₂ α₁ g₁ g₂ hpar
    let Y₁ := yonedaPSh A a₁
    let Y₂ := yonedaPSh A a₂
    let t₂ := toTermPSh Y₂
    let ProdY₂ := pullbackPSh t₂ t₂
    let pairG : PShHom Y₁ ProdY₂ :=
      { app := fun x h => ⟨(A.comp h g₁, A.comp h g₂), rfl⟩
        naturality := fun f h => by
          apply Subtype.ext
          apply Prod.ext
          · exact A.assoc f h g₁
          · exact A.assoc f h g₂ }
    let diagY₂ : PShHom Y₂ ProdY₂ :=
      { app := fun _ h => ⟨(h, h), rfl⟩
        naturality := fun _ _ => rfl }
    have hMatch : (lanMap u pairG).app b (lanYonedaFrom u a₁ b α₁) =
        (lanMap u diagY₂).app b (lanYonedaFrom u a₂ b (B.comp α₁ (u.map g₁))) := by
      apply (hPb Y₂ Y₂ (termPSh A) t₂ t₂ b).1
      apply Subtype.ext
      apply Prod.ext
      · change (lanMap u (yonedaMap g₁)).app b (lanYonedaFrom u a₁ b α₁) =
          lanYonedaFrom u a₂ b (B.comp α₁ (u.map g₁))
        exact lanYoneda_nat u g₁ b α₁
      · change (lanMap u (yonedaMap g₂)).app b (lanYonedaFrom u a₁ b α₁) =
          lanYonedaFrom u a₂ b (B.comp α₁ (u.map g₁))
        rw [lanYoneda_nat u g₂ b α₁, hpar]
    rcases (hPb Y₁ Y₂ ProdY₂ pairG diagY₂ b).2
      ⟨(lanYonedaFrom u a₁ b α₁, lanYonedaFrom u a₂ b (B.comp α₁ (u.map g₁))), hMatch⟩ with
      ⟨q, hq⟩
    induction q using Quot.ind with
    | _ e =>
      have hpair := congrArg Subtype.val hq
      have h1 : (lanMap u (pbFst pairG diagY₂)).app b (Quot.mk _ e) = lanYonedaFrom u a₁ b α₁ :=
        congrArg Prod.fst hpair
      have hm1 := congrArg (lanYonedaTo u a₁ b) h1
      rw [lanYonedaTo_from] at hm1
      have hprop := congrArg Subtype.val e.val.property
      have heq1 : A.comp e.val.val.1 g₁ = e.val.val.2 := congrArg Prod.fst hprop
      have heq2 : A.comp e.val.val.1 g₂ = e.val.val.2 := congrArg Prod.snd hprop
      exact ⟨e.obj, e.mor, e.val.val.1, heq1.trans heq2.symm, hm1⟩

private theorem pillar1_diaconescu (A B : SmallCat) (u : Functor A B) :
    ((PreservesTerminal u ∧ PreservesPullbacks u) ↔ (∀ b : B.Obj, CofilteredComma u b)) ∧
    ((∀ b : B.Obj, CofilteredComma u b) → PreservesMonos u) := by
  refine ⟨⟨fun ⟨hT, hP⟩ => preservesFinite_cofiltered u hT hP,
    fun hc => ⟨cofiltered_preservesTerminal u hc, cofiltered_preservesPullbacks u hc⟩⟩,
    fun hc => cofiltered_preservesMonos u hc⟩

-- ============================================================================
-- Section 4: Pillar 2 — Weakly 1-localic finite-limit sufficient condition
-- ============================================================================

private theorem pillar2_weakly_localic (A B : SmallCat) (hA : HasFiniteLimits A)
    (u : Functor A B) (hPres : PreservesFiniteLimits hA u) :
    (∀ b : B.Obj, CofilteredComma u b) ∧
    PreservesTerminal u ∧ PreservesPullbacks u ∧ PreservesMonos u := by
  have hc : ∀ b : B.Obj, CofilteredComma u b := by
    intro b
    refine ⟨?_, ?_, ?_⟩
    · rcases (hPres.1 b).1 with ⟨f⟩
      exact ⟨hA.term, ⟨f⟩⟩
    · intro a₁ a₂ α₁ α₂
      rcases hPres.2.1 b a₁ a₂ α₁ α₂ with ⟨β, h1, h2⟩
      exact ⟨hA.prod a₁ a₂, β, hA.fst a₁ a₂, hA.snd a₁ a₂, h1, h2⟩
    · intro a₁ a₂ α₁ g₁ g₂ heq
      rcases hPres.2.2 b a₁ a₂ g₁ g₂ α₁ heq with ⟨β, hβ⟩
      exact ⟨hA.eqObj g₁ g₂, β, hA.eqMor g₁ g₂, hA.eqCond g₁ g₂, hβ⟩
  exact ⟨hc, cofiltered_preservesTerminal u hc,
    cofiltered_preservesPullbacks u hc, cofiltered_preservesMonos u hc⟩

-- ============================================================================
-- Section 5: Pillar 3 — Simplicial lift, injective cofibrations, Bousfield descent
-- ============================================================================

private def constSimpPSh {A : SmallCat} (X : PSh A) : SimpPSh A where
  level _ := X
  smap _ := pshId X
  smap_id _ _ _ := rfl
  smap_comp _ _ _ _ := rfl

private def constSimpHom {A : SmallCat} {X Y : PSh A} (f : PShHom X Y) :
    SimpPShHom (constSimpPSh X) (constSimpPSh Y) where
  lvl _ := f
  comm _ _ _ := rfl

private theorem pillar3a_simplicial_lift (A B : SmallCat) (u : Functor A B) :
    ((PreservesSimpTerminal u ∧ PreservesSimpPullbacks u) ↔
      (∀ b : B.Obj, CofilteredComma u b)) ∧
    ((∀ b : B.Obj, CofilteredComma u b) → PreservesSimpMonos u) := by
  constructor
  · constructor
    · rintro ⟨hST, hSP⟩
      have hT : PreservesTerminal u := fun b => hST 0 b
      have hP : PreservesPullbacks u := fun X Y Z f k b =>
        hSP (constSimpPSh X) (constSimpPSh Y) (constSimpPSh Z)
          (constSimpHom f) (constSimpHom k) 0 b
      exact preservesFinite_cofiltered u hT hP
    · intro hc
      refine ⟨fun _ b => cofiltered_preservesTerminal u hc b,
        fun X Y Z f k n b => cofiltered_preservesPullbacks u hc (X.level n) (Y.level n)
          (Z.level n) (f.lvl n) (k.lvl n) b⟩
  · intro hc X Y m hm n
    exact cofiltered_preservesMonos u hc (X.level n) (Y.level n) (m.lvl n) (hm n)

private theorem pillar3b_pullback_preserves_monos (C D : SmallCat) (F : Functor C D)
    (hPb : PreservesCatPullbacks F) : PreservesCatMonos F := by
  intro x y m hm
  have hsq : IsCatPullback (C.id x) (C.id x) m m := by
    refine ⟨rfl, fun h₁ h₂ hcomp => ?_⟩
    have h12 : h₁ = h₂ := hm h₁ h₂ hcomp
    refine ⟨h₁, C.comp_id h₁, ?_, fun v hv₁ _ => ?_⟩
    · rw [C.comp_id, h12]
    · rw [C.comp_id] at hv₁
      exact hv₁
  have hFsq := hPb (C.id x) (C.id x) m m hsq
  rw [F.map_id] at hFsq
  intro w f g hfg
  rcases hFsq.2 f g hfg with ⟨u, hu₁, hu₂, _⟩
  rw [D.comp_id] at hu₁ hu₂
  exact hu₁.symm.trans hu₂

private theorem adj_precomp_bij_iff (M : BousfieldAdjunctionData)
    {x y : M.C.Obj} (f : M.C.Hom x y) (z : M.D.Obj) :
    IsBijective (fun h : M.D.Hom (M.L.obj y) z => M.D.comp (M.L.map f) h) ↔
    IsBijective (fun k : M.C.Hom y (M.R.obj z) => M.C.comp f k) := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro k₁ k₂ hk
      dsimp at hk
      have h1 : M.D.comp (M.L.map f) (M.adjFrom k₁) = M.D.comp (M.L.map f) (M.adjFrom k₂) := by
        rw [← M.left_inv (M.D.comp (M.L.map f) (M.adjFrom k₁)),
          ← M.left_inv (M.D.comp (M.L.map f) (M.adjFrom k₂)),
          M.nat_left, M.nat_left, M.right_inv, M.right_inv, hk]
      have h2 := hinj _ _ h1
      have h3 := congrArg M.adjTo h2
      rw [M.right_inv, M.right_inv] at h3
      exact h3
    · intro a
      rcases hsurj (M.adjFrom a) with ⟨h, hh⟩
      dsimp at hh ⊢
      refine ⟨M.adjTo h, ?_⟩
      rw [← M.nat_left, hh, M.right_inv]
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro h₁ h₂ hh
      dsimp at hh
      have h1 : M.C.comp f (M.adjTo h₁) = M.C.comp f (M.adjTo h₂) := by
        rw [← M.nat_left, ← M.nat_left, hh]
      have h2 := hinj _ _ h1
      have h3 := congrArg M.adjFrom h2
      rw [M.left_inv, M.left_inv] at h3
      exact h3
    · intro b
      rcases hsurj (M.adjTo b) with ⟨k, hk⟩
      dsimp at hk ⊢
      refine ⟨M.adjFrom k, ?_⟩
      rw [← M.left_inv (M.D.comp (M.L.map f) (M.adjFrom k)), M.nat_left, M.right_inv, hk, M.left_inv]

private theorem pillar3c_bousfield_descent (M : BousfieldAdjunctionData) :
    ((∀ {x y : M.C.Obj} (f : M.C.Hom x y),
        IsLocalEquiv (@M.S₁) f → IsLocalEquiv (@M.S₂) (M.L.map f)) ↔
      (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s))) ∧
    ((∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
      (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z))) := by
  have h23 :
      (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) ↔
      (∀ z : M.D.Obj, IsLocalObj (@M.S₂) z → IsLocalObj (@M.S₁) (M.R.obj z)) := by
    constructor
    · intro hL z hz x y s hs
      exact (adj_precomp_bij_iff M s z).mp (hL s hs z hz)
    · intro hR x y s hs z hz
      exact (adj_precomp_bij_iff M s z).mpr (hR z hz s hs)
  have h12 :
      (∀ {x y : M.C.Obj} (f : M.C.Hom x y),
        IsLocalEquiv (@M.S₁) f → IsLocalEquiv (@M.S₂) (M.L.map f)) ↔
      (∀ {x y : M.C.Obj} (s : M.C.Hom x y),
        M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s)) := by
    constructor
    · intro hAll x y s hs
      exact hAll s (fun z hz => hz s hs)
    · intro hGen x y f hf z hz
      have hRz : IsLocalObj (@M.S₁) (M.R.obj z) := h23.mp hGen z hz
      exact (adj_precomp_bij_iff M f z).mpr (hf (M.R.obj z) hRz)
  exact ⟨h12, h23⟩

-- ============================================================================
-- Section 6: Pillar 4 — Concrete positive and negative benchmarks
-- ============================================================================

private def walkArrowHasFiniteLimits : HasFiniteLimits walkArrowCat where
  term := true
  toTerm _ := ⟨Or.inr rfl⟩
  toTerm_uniq _ _ := rfl
  prod x y := x && y
  fst x y := ⟨by cases x <;> cases y <;> simp⟩
  snd x y := ⟨by cases x <;> cases y <;> simp⟩
  pair {w x y} f g := ⟨by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    cases w <;> cases x <;> cases y <;> simp_all⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_uniq _ := rfl
  eqObj {x _} _ _ := x
  eqMor {x _} _ _ := walkArrowCat.id x
  eqCond _ _ := rfl
  eqLift h _ := h
  eqLift_fac _ _ := rfl
  eqLift_uniq _ _ _ hk := hk

private theorem walkArrow_preservesFiniteLimits :
    PreservesFiniteLimits walkArrowHasFiniteLimits walkArrowToTerm := by
  refine ⟨fun _ => ⟨⟨PUnit.unit⟩, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => ⟨PUnit.unit, rfl, rfl⟩,
    fun _ _ _ _ _ _ _ => ⟨PUnit.unit, rfl⟩⟩

private theorem discTwo_not_cofiltered : ¬ CofilteredComma discTwoToTerm PUnit.unit := by
  intro hc
  rcases hc.2.1 false true PUnit.unit PUnit.unit with ⟨a₃, _, g₁, g₂, _, _⟩
  have hft : false = true := g₁.down.symm.trans g₂.down
  cases hft

private def discTwoTag :
    (lanPSh discTwoToTerm (termPSh discTwoCat)).obj PUnit.unit → Bool :=
  Quot.lift (fun e => e.obj) (by
    intro e₁ e₂ h
    cases h with
    | step g _ _ => exact g.down.symm)

private theorem discTwo_not_preservesTerminal : ¬ PreservesTerminal discTwoToTerm := by
  intro hT
  have heq :
      Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit)
        ⟨false, PUnit.unit, PUnit.unit⟩ =
      Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit)
        ⟨true, PUnit.unit, PUnit.unit⟩ :=
    (hT PUnit.unit).2 _ _
  have htag := congrArg discTwoTag heq
  cases htag

private theorem discTwo_not_preservesSimpTerminal : ¬ PreservesSimpTerminal discTwoToTerm := by
  intro hST
  exact discTwo_not_preservesTerminal (fun b => hST 0 b)

-- ============================================================================
-- Section 7: Final assembly of OMA.solution
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_442238.main := by
  refine ⟨pillar1_diaconescu, pillar2_weakly_localic,
    ⟨pillar3a_simplicial_lift, pillar3b_pullback_preserves_monos, pillar3c_bousfield_descent⟩,
    ⟨?_, discTwo_not_cofiltered, discTwo_not_preservesTerminal, discTwo_not_preservesSimpTerminal⟩⟩
  have hcW : ∀ b : termCat.Obj, CofilteredComma walkArrowToTerm b :=
    (pillar2_weakly_localic walkArrowCat termCat walkArrowHasFiniteLimits
      walkArrowToTerm walkArrow_preservesFiniteLimits).1
  have hSimp := pillar3a_simplicial_lift walkArrowCat termCat walkArrowToTerm
  have hSTSP := hSimp.1.mpr hcW
  exact ⟨walkArrowHasFiniteLimits, walkArrow_preservesFiniteLimits,
    hSTSP.1, hSTSP.2, hSimp.2 hcW⟩
