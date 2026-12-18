import OMAStatements.S_mo_421886

/-!
# Proof of MathOverflow 421886: Unifying the n-Truncation Factorization System
# in a Topos with the n-Truncation Factorization System of a t-Structure

We prove all four parts of the main theorem from first principles:
1. General orthogonal factorization system (OFS) theory: `L ∩ R = Iso`, closure of `L` and `R`
   under composition, uniqueness of factorizations up to unique isomorphism, and universal
   reflective truncation relative to any terminal object.
2. Topos `(-1)`-truncation instance `(IsSurj, IsInj)` on `SetCat`.
3. Stable `t`-structure `n`-truncation instance `(CochL n, CochR n)` on `CochCat` for all `n : Int`.
4. Collapse of categorical `n`-truncation to zero objects in `CochCat`, separating it from the
   `t`-structure `0`-truncation witnessed by the heart complex `intAtZero`.
-/

open OMA.S_mo_421886

namespace OMA.P_mo_421886

/-! ## 1. General Orthogonal Factorization System Unification -/

private theorem ofs_iso_iff (C : Cat)
    (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (F : IsOrthFactSys C L R) {X Y : C.Obj} (f : C.Hom X Y) :
    IsIso C f ↔ (L f ∧ R f) := by
  constructor
  · intro hf
    rcases hf with ⟨g, hgf, hfg⟩
    rcases F.factor f with ⟨M, l, r, hl, hr, hrl⟩
    let h : C.Hom Y M := C.comp l g
    have hrh : C.comp r h = C.id Y := by
      dsimp only [h]
      rw [← C.assoc, hrl, hfg]
    have hhr : C.comp h r = C.id M := by
      have hsq : C.comp r l = C.comp r l := rfl
      rcases F.lift l r l r hl hr hsq with ⟨_, _, hd_uniq⟩
      have h1 : C.comp (C.comp h r) l = l := by
        dsimp only [h]
        rw [C.assoc, hrl, C.assoc, hgf, C.comp_id]
      have h2 : C.comp r (C.comp h r) = r := by
        rw [← C.assoc, hrh, C.id_comp]
      have h3 : C.comp (C.id M) l = l := C.id_comp l
      have h4 : C.comp r (C.id M) = r := C.comp_id r
      exact (hd_uniq (C.comp h r) h1 h2).trans (hd_uniq (C.id M) h3 h4).symm
    have hr_iso : IsIso C r := ⟨h, hhr, hrh⟩
    have hl_iso : IsIso C l := by
      refine ⟨C.comp g r, ?_, ?_⟩
      · rw [C.assoc, hrl, hgf]
      · rw [← C.assoc]
        exact hhr
    constructor
    · rw [← hrl]
      exact F.L_comp_iso r l hr_iso hl
    · rw [← hrl]
      exact F.R_iso_comp r l hr hl_iso
  · intro ⟨hl, hr⟩
    have hsq : C.comp f (C.id X) = C.comp (C.id Y) f := by
      rw [C.comp_id, C.id_comp]
    rcases F.lift f f (C.id X) (C.id Y) hl hr hsq with ⟨d, ⟨hd1, hd2⟩, _⟩
    exact ⟨d, hd1, hd2⟩

private theorem ofs_L_comp (C : Cat)
    (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (F : IsOrthFactSys C L R) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) (hf : L f) (hg : L g) :
    L (C.comp g f) := by
  rcases F.factor (C.comp g f) with ⟨M, l, r, hl, hr, hrl⟩
  rcases F.lift f r l g hf hr hrl with ⟨d₁, ⟨hd₁f, hrd₁⟩, _⟩
  have hsq2 : C.comp r d₁ = C.comp (C.id Z) g := by
    rw [hrd₁, C.id_comp]
  rcases F.lift g r d₁ (C.id Z) hg hr hsq2 with ⟨d₂, ⟨hd₂g, hrd₂⟩, _⟩
  have hd₂r : C.comp d₂ r = C.id M := by
    rcases F.lift l r l r hl hr rfl with ⟨_, _, hd_uniq⟩
    have h1 : C.comp (C.comp d₂ r) l = l := by
      rw [C.assoc, hrl, ← C.assoc, hd₂g, hd₁f]
    have h2 : C.comp r (C.comp d₂ r) = r := by
      rw [← C.assoc, hrd₂, C.id_comp]
    have h3 : C.comp (C.id M) l = l := C.id_comp l
    have h4 : C.comp r (C.id M) = r := C.comp_id r
    exact (hd_uniq (C.comp d₂ r) h1 h2).trans (hd_uniq (C.id M) h3 h4).symm
  have hr_iso : IsIso C r := ⟨d₂, hd₂r, hrd₂⟩
  rw [← hrl]
  exact F.L_comp_iso r l hr_iso hl

private theorem ofs_R_comp (C : Cat)
    (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (F : IsOrthFactSys C L R) {X Y Z : C.Obj}
    (g : C.Hom Y Z) (f : C.Hom X Y) (hf : R f) (hg : R g) :
    R (C.comp g f) := by
  rcases F.factor (C.comp g f) with ⟨M, l, r, hl, hr, hrl⟩
  rcases F.lift l g f r hl hg hrl.symm with ⟨d₁, ⟨hd₁l, hgd₁⟩, _⟩
  have hsq2 : C.comp f (C.id X) = C.comp d₁ l := by
    rw [C.comp_id, hd₁l]
  rcases F.lift l f (C.id X) d₁ hl hf hsq2 with ⟨d₂, ⟨hd₂l, hfd₂⟩, _⟩
  have hld₂ : C.comp l d₂ = C.id M := by
    rcases F.lift l r l r hl hr rfl with ⟨_, _, hd_uniq⟩
    have h1 : C.comp (C.comp l d₂) l = l := by
      rw [C.assoc, hd₂l, C.comp_id]
    have h2 : C.comp r (C.comp l d₂) = r := by
      rw [← C.assoc, hrl, C.assoc, hfd₂, hgd₁]
    have h3 : C.comp (C.id M) l = l := C.id_comp l
    have h4 : C.comp r (C.id M) = r := C.comp_id r
    exact (hd_uniq (C.comp l d₂) h1 h2).trans (hd_uniq (C.id M) h3 h4).symm
  have hl_iso : IsIso C l := ⟨d₂, hd₂l, hld₂⟩
  rw [← hrl]
  exact F.R_iso_comp r l hr hl_iso

private theorem ofs_factor_unique (C : Cat)
    (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (F : IsOrthFactSys C L R) {X Y M₁ M₂ : C.Obj}
    (l₁ : C.Hom X M₁) (r₁ : C.Hom M₁ Y)
    (l₂ : C.Hom X M₂) (r₂ : C.Hom M₂ Y)
    (hl₁ : L l₁) (hr₁ : R r₁) (hl₂ : L l₂) (hr₂ : R r₂)
    (heq : C.comp r₁ l₁ = C.comp r₂ l₂) :
    ∃ u : C.Hom M₁ M₂,
      IsIso C u ∧ C.comp u l₁ = l₂ ∧ C.comp r₂ u = r₁ ∧
      ∀ u' : C.Hom M₁ M₂, C.comp u' l₁ = l₂ → C.comp r₂ u' = r₁ → u' = u := by
  rcases F.lift l₁ r₂ l₂ r₁ hl₁ hr₂ heq.symm with ⟨u, ⟨hul, hru⟩, hu_uniq⟩
  rcases F.lift l₂ r₁ l₁ r₂ hl₂ hr₁ heq with ⟨v, ⟨hvl, hrv⟩, _⟩
  have hvu : C.comp v u = C.id M₁ := by
    rcases F.lift l₁ r₁ l₁ r₁ hl₁ hr₁ rfl with ⟨_, _, hd_uniq⟩
    have h1 : C.comp (C.comp v u) l₁ = l₁ := by rw [C.assoc, hul, hvl]
    have h2 : C.comp r₁ (C.comp v u) = r₁ := by rw [← C.assoc, hrv, hru]
    exact (hd_uniq (C.comp v u) h1 h2).trans (hd_uniq (C.id M₁) (C.id_comp l₁) (C.comp_id r₁)).symm
  have huv : C.comp u v = C.id M₂ := by
    rcases F.lift l₂ r₂ l₂ r₂ hl₂ hr₂ rfl with ⟨_, _, hd_uniq⟩
    have h1 : C.comp (C.comp u v) l₂ = l₂ := by rw [C.assoc, hvl, hul]
    have h2 : C.comp r₂ (C.comp u v) = r₂ := by rw [← C.assoc, hru, hrv]
    exact (hd_uniq (C.comp u v) h1 h2).trans (hd_uniq (C.id M₂) (C.id_comp l₂) (C.comp_id r₂)).symm
  exact ⟨u, ⟨v, hvu, huv⟩, hul, hru, hu_uniq⟩

private theorem ofs_reflective (C : Cat)
    (L R : ∀ {X Y : C.Obj}, C.Hom X Y → Prop)
    (F : IsOrthFactSys C L R) (T : Terminal C) (X : C.Obj) :
    ∃ (τX : C.Obj) (η : C.Hom X τX),
      R (T.toTerm τX) ∧
      ∀ (Y : C.Obj), R (T.toTerm Y) →
        ∀ (f : C.Hom X Y),
          ∃ g : C.Hom τX Y,
            C.comp g η = f ∧ ∀ g' : C.Hom τX Y, C.comp g' η = f → g' = g := by
  rcases F.factor (T.toTerm X) with ⟨τX, η, ρ, hη, hρ, _⟩
  have hρ_eq : ρ = T.toTerm τX := T.toTerm_unique τX ρ
  subst hρ_eq
  refine ⟨τX, η, hρ, ?_⟩
  intro Y hY f
  have hsq : C.comp (T.toTerm Y) f = C.comp (T.toTerm τX) η :=
    (T.toTerm_unique X (C.comp (T.toTerm Y) f)).trans
      (T.toTerm_unique X (C.comp (T.toTerm τX) η)).symm
  rcases F.lift η (T.toTerm Y) f (T.toTerm τX) hη hY hsq with ⟨g, ⟨hgη, _⟩, hg_uniq⟩
  refine ⟨g, hgη, ?_⟩
  intro g' hg'η
  exact hg_uniq g' hg'η (T.toTerm_unique τX (C.comp (T.toTerm Y) g'))

/-! ## 2. Topos Instance: Epi-Mono / (-1)-Truncation OFS on `SetCat` -/

private theorem set_ofs : IsOrthFactSys SetCat IsSurj IsInj where
  factor := fun {A B} f => by
    let M : Type := { y : B // ∃ x : A, f x = y }
    let l : A → M := fun x => ⟨f x, ⟨x, rfl⟩⟩
    let r : M → B := fun m => m.val
    refine ⟨M, l, r, ?_, ?_, rfl⟩
    · intro ⟨y, x, hfx⟩
      exact ⟨x, Subtype.ext hfx⟩
    · intro m₁ m₂ h
      exact Subtype.ext h
  lift := fun {A B X Y} l r u v hl hr hsq => by
    let d : B → X := fun b => u (Classical.choose (hl b))
    have hdl : ∀ a : A, d (l a) = u a := by
      intro a
      dsimp only [d]
      apply hr
      have h1 : r (u (Classical.choose (hl (l a)))) = v (l (Classical.choose (hl (l a)))) :=
        congrFun hsq (Classical.choose (hl (l a)))
      have h2 : l (Classical.choose (hl (l a))) = l a := Classical.choose_spec (hl (l a))
      have h3 : r (u a) = v (l a) := congrFun hsq a
      rw [h1, h2, h3]
    have hrd : ∀ b : B, r (d b) = v b := by
      intro b
      dsimp only [d]
      have h1 : r (u (Classical.choose (hl b))) = v (l (Classical.choose (hl b))) :=
        congrFun hsq (Classical.choose (hl b))
      have h2 : l (Classical.choose (hl b)) = b := Classical.choose_spec (hl b)
      rw [h1, h2]
    refine ⟨d, ⟨funext hdl, funext hrd⟩, ?_⟩
    intro d' hd'l _
    funext b
    rcases hl b with ⟨a, rfl⟩
    exact (congrFun hd'l a).trans (hdl a).symm
  L_comp_iso := fun {X Y Z} e l he hl => by
    rcases he with ⟨einv, _, hee⟩
    intro z
    rcases hl (einv z) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change e (l x) = z
    rw [hx]
    exact congrFun hee z
  R_iso_comp := fun {X Y Z} r e hr he => by
    rcases he with ⟨einv, hee, _⟩
    intro x₁ x₂ h
    have heq : e x₁ = e x₂ := hr (e x₁) (e x₂) h
    have h1 : einv (e x₁) = x₁ := congrFun hee x₁
    have h2 : einv (e x₂) = x₂ := congrFun hee x₂
    rw [← h1, ← h2, heq]

private theorem set_trunc_iff (X : Type) :
    IsInj (setTerminal.toTerm X) ↔ ∀ x y : X, x = y := by
  constructor
  · intro h x y
    exact h x y rfl
  · intro h x y _
    exact h x y

/-! ## 3. Stable Instance: t-Structure n-Truncation OFS on `CochCat` -/

private theorem abCast_symm_apply {A B : AbGrp} (h : A = B) (x : A.Carrier) :
    (abCast h.symm).toFun ((abCast h).toFun x) = x := by
  subst h; rfl

private theorem abCast_apply_symm {A B : AbGrp} (h : A = B) (y : B.Carrier) :
    (abCast h).toFun ((abCast h.symm).toFun y) = y := by
  subst h; rfl

private theorem abCast_zero {A B : AbGrp} (h : A = B) :
    (abCast h).toFun A.zero = B.zero := by
  subst h; rfl

private theorem abHom_ext {A B : AbGrp} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  rcases f with ⟨ff, _, _, _⟩
  rcases g with ⟨gf, _, _, _⟩
  have hfun : ff = gf := funext h
  subst hfun
  rfl

private theorem cochMap_ext {A B : CochZ} {f g : CochMap A B}
    (h : ∀ k x, (f.fn k).toFun x = (g.fn k).toFun x) : f = g := by
  rcases f with ⟨ff, _⟩
  rcases g with ⟨gf, _⟩
  have hfn : ff = gf := funext (fun k => abHom_ext (h k))
  subst hfn
  rfl

private theorem isAbIso_comp {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbIso g) (hf : IsAbIso f) : IsAbIso (AbHom.comp g f) := by
  rcases hg with ⟨ginv, hgl, hgr⟩
  rcases hf with ⟨finv, hfl, hfr⟩
  refine ⟨AbHom.comp finv ginv, ?_, ?_⟩
  · intro x
    change finv.toFun (ginv.toFun (g.toFun (f.toFun x))) = x
    rw [hgl, hfl]
  · intro z
    change g.toFun (f.toFun (finv.toFun (ginv.toFun z))) = z
    rw [hfr, hgr]

private def cochFactObj (n : Int) {X Y : CochZ} (f : CochMap X Y) : CochZ where
  obj := fun k => if k ≤ n then X.obj k else Y.obj k
  d := fun k =>
    if hk : k ≤ n then
      if hk1 : k + 1 ≤ n then
        AbHom.comp (abCast (if_pos hk1).symm) (AbHom.comp (X.d k) (abCast (if_pos hk)))
      else
        AbHom.comp (abCast (if_neg hk1).symm)
          (AbHom.comp (f.fn (k + 1)) (AbHom.comp (X.d k) (abCast (if_pos hk))))
    else
      have hk1 : ¬ (k + 1 ≤ n) := by omega
      AbHom.comp (abCast (if_neg hk1).symm) (AbHom.comp (Y.d k) (abCast (if_neg hk)))
  d_sq := fun k x => by
    by_cases hk : k ≤ n
    · by_cases hk1 : k + 1 ≤ n
      · by_cases hk2 : k + 1 + 1 ≤ n
        · simp only [hk, hk1, hk2, ↓reduceDIte, AbHom.comp]
          rw [abCast_apply_symm, X.d_sq, abCast_zero]
        · simp only [hk, hk1, hk2, ↓reduceDIte, AbHom.comp]
          rw [abCast_apply_symm, X.d_sq, (f.fn (k + 1 + 1)).map_zero, abCast_zero]
      · have hk2 : ¬ (k + 1 + 1 ≤ n) := by omega
        simp only [hk, hk1, ↓reduceDIte, AbHom.comp]
        rw [abCast_apply_symm, f.comm, Y.d_sq, abCast_zero]
    · have hk1 : ¬ (k + 1 ≤ n) := by omega
      simp only [hk, hk1, ↓reduceDIte, AbHom.comp]
      rw [abCast_apply_symm, Y.d_sq, abCast_zero]

private def cochFactL (n : Int) {X Y : CochZ} (f : CochMap X Y) :
    CochMap X (cochFactObj n f) where
  fn := fun k =>
    if hk : k ≤ n then
      abCast (if_pos hk).symm
    else
      AbHom.comp (abCast (if_neg hk).symm) (f.fn k)
  comm := fun k x => by
    by_cases hk : k ≤ n
    · by_cases hk1 : k + 1 ≤ n
      · simp only [cochFactObj, hk, hk1, ↓reduceDIte, AbHom.comp]
        rw [abCast_apply_symm]
      · simp only [cochFactObj, hk, hk1, ↓reduceDIte, AbHom.comp]
        rw [abCast_apply_symm]
    · have hk1 : ¬ (k + 1 ≤ n) := by omega
      simp only [cochFactObj, hk, hk1, ↓reduceDIte, AbHom.comp]
      rw [abCast_apply_symm, f.comm]

private def cochFactR (n : Int) {X Y : CochZ} (f : CochMap X Y) :
    CochMap (cochFactObj n f) Y where
  fn := fun k =>
    if hk : k ≤ n then
      AbHom.comp (f.fn k) (abCast (if_pos hk))
    else
      abCast (if_neg hk)
  comm := fun k x => by
    by_cases hk : k ≤ n
    · by_cases hk1 : k + 1 ≤ n
      · simp only [cochFactObj, hk, hk1, ↓reduceDIte, AbHom.comp]
        rw [abCast_apply_symm, f.comm]
      · simp only [cochFactObj, hk, hk1, ↓reduceDIte, AbHom.comp]
        rw [abCast_apply_symm, f.comm]
    · have hk1 : ¬ (k + 1 ≤ n) := by omega
      simp only [cochFactObj, hk, hk1, ↓reduceDIte, AbHom.comp]
      rw [abCast_apply_symm]

private theorem coch_ofs (n : Int) : IsOrthFactSys CochCat (CochL n) (CochR n) where
  factor := fun {X Y : CochZ} (f : CochMap X Y) => by
    refine ⟨cochFactObj n f, cochFactL n f, cochFactR n f, ?_, ?_, ?_⟩
    · intro k hk
      simp only [cochFactL, hk, ↓reduceDIte]
      refine ⟨abCast (if_pos hk), fun x => abCast_apply_symm _ x, fun y => abCast_symm_apply _ y⟩
    · intro k hk
      have hnk : ¬ (k ≤ n) := by omega
      simp only [cochFactR, hnk, ↓reduceDIte]
      refine ⟨abCast (if_neg hnk).symm, fun x => abCast_symm_apply _ x, fun y => abCast_apply_symm _ y⟩
    · refine cochMap_ext (fun k x => ?_)
      by_cases hk : k ≤ n
      · simp only [CochCat, CochMap.comp, AbHom.comp, cochFactObj, cochFactL, cochFactR, hk, ↓reduceDIte]
        rw [abCast_apply_symm]
      · simp only [CochCat, CochMap.comp, AbHom.comp, cochFactObj, cochFactL, cochFactR, hk, ↓reduceDIte]
        rw [abCast_apply_symm]
  lift := fun {A B X Y} l r u v hl hr hsq => by
    let dfn : ∀ k : Int, AbHom (B.obj k) (X.obj k) := fun k =>
      if hk : k ≤ n then
        AbHom.comp (u.fn k) (Classical.choose (hl k hk))
      else
        AbHom.comp (Classical.choose (hr k (by omega))) (v.fn k)
    have hsq_at : ∀ (k : Int) (a : (A.obj k).Carrier),
        (r.fn k).toFun ((u.fn k).toFun a) = (v.fn k).toFun ((l.fn k).toFun a) := by
      intro k a
      exact congrArg (fun (m : CochMap A Y) => (m.fn k).toFun a) hsq
    let d : CochMap B X :=
      { fn := dfn
        comm := fun k b => by
          by_cases hk : k ≤ n
          · have hlspec := Classical.choose_spec (hl k hk)
            by_cases hk1 : k + 1 ≤ n
            · have hl1spec := Classical.choose_spec (hl (k + 1) hk1)
              simp only [dfn, hk, hk1, ↓reduceDIte, AbHom.comp]
              let a := (Classical.choose (hl k hk)).toFun b
              have ha : (l.fn k).toFun a = b := hlspec.2 b
              have hcomm_l : (l.fn (k + 1)).toFun ((A.d k).toFun a) = (B.d k).toFun b := by
                rw [l.comm k a, ha]
              rw [← hcomm_l, hl1spec.1 ((A.d k).toFun a), u.comm k a]
            · have hr1spec := Classical.choose_spec (hr (k + 1) (by omega))
              simp only [dfn, hk, hk1, ↓reduceDIte, AbHom.comp]
              let a := (Classical.choose (hl k hk)).toFun b
              have ha : (l.fn k).toFun a = b := hlspec.2 b
              have hcomm_l : (l.fn (k + 1)).toFun ((A.d k).toFun a) = (B.d k).toFun b := by
                rw [l.comm k a, ha]
              rw [← hcomm_l, ← hsq_at (k + 1) ((A.d k).toFun a), hr1spec.1, u.comm k a]
          · have hk1 : ¬ (k + 1 ≤ n) := by omega
            have hrspec := Classical.choose_spec (hr k (by omega))
            have hr1spec := Classical.choose_spec (hr (k + 1) (by omega))
            simp only [dfn, hk, hk1, ↓reduceDIte, AbHom.comp]
            let x := (Classical.choose (hr k (by omega))).toFun ((v.fn k).toFun b)
            have hx : (r.fn k).toFun x = (v.fn k).toFun b := hrspec.2 ((v.fn k).toFun b)
            have hcomm_r : (r.fn (k + 1)).toFun ((X.d k).toFun x) = (v.fn (k + 1)).toFun ((B.d k).toFun b) := by
              rw [r.comm k x, hx, ← v.comm k b]
            rw [← hcomm_r, hr1spec.1 ((X.d k).toFun x)] }
    have hdl : CochMap.comp d l = u := by
      refine cochMap_ext (fun k a => ?_)
      by_cases hk : k ≤ n
      · have hlspec := Classical.choose_spec (hl k hk)
        simp only [CochMap.comp, AbHom.comp, d, dfn, hk, ↓reduceDIte]
        rw [hlspec.1 a]
      · have hrspec := Classical.choose_spec (hr k (by omega))
        simp only [CochMap.comp, AbHom.comp, d, dfn, hk, ↓reduceDIte]
        rw [← hsq_at k a, hrspec.1 ((u.fn k).toFun a)]
    have hrd : CochMap.comp r d = v := by
      refine cochMap_ext (fun k b => ?_)
      by_cases hk : k ≤ n
      · have hlspec := Classical.choose_spec (hl k hk)
        simp only [CochMap.comp, AbHom.comp, d, dfn, hk, ↓reduceDIte]
        rw [hsq_at k ((Classical.choose (hl k hk)).toFun b), hlspec.2 b]
      · have hrspec := Classical.choose_spec (hr k (by omega))
        simp only [CochMap.comp, AbHom.comp, d, dfn, hk, ↓reduceDIte]
        exact hrspec.2 ((v.fn k).toFun b)
    refine ⟨d, ⟨hdl, hrd⟩, ?_⟩
    intro d' hd'l hrd'
    refine cochMap_ext (fun k b => ?_)
    by_cases hk : k ≤ n
    · have hlspec := Classical.choose_spec (hl k hk)
      let a := (Classical.choose (hl k hk)).toFun b
      have ha : (l.fn k).toFun a = b := hlspec.2 b
      have h1 : (d'.fn k).toFun ((l.fn k).toFun a) = (u.fn k).toFun a :=
        congrArg (fun (m : CochMap A X) => (m.fn k).toFun a) hd'l
      have h2 : (d.fn k).toFun ((l.fn k).toFun a) = (u.fn k).toFun a :=
        congrArg (fun (m : CochMap A X) => (m.fn k).toFun a) hdl
      rw [← ha, h1, ← h2]
    · have hrspec := Classical.choose_spec (hr k (by omega))
      have h1 : (r.fn k).toFun ((d'.fn k).toFun b) = (v.fn k).toFun b :=
        congrArg (fun (m : CochMap B Y) => (m.fn k).toFun b) hrd'
      have h2 : (r.fn k).toFun ((d.fn k).toFun b) = (v.fn k).toFun b :=
        congrArg (fun (m : CochMap B Y) => (m.fn k).toFun b) hrd
      calc
        (d'.fn k).toFun b = (Classical.choose (hr k (by omega))).toFun ((r.fn k).toFun ((d'.fn k).toFun b)) :=
          (hrspec.1 _).symm
        _ = (Classical.choose (hr k (by omega))).toFun ((r.fn k).toFun ((d.fn k).toFun b)) := by rw [h1, h2]
        _ = (d.fn k).toFun b := hrspec.1 _
  L_comp_iso := fun {X Y Z} e l he hl => by
    rcases he with ⟨einv, hel, her⟩
    intro k hk
    have hek : IsAbIso (e.fn k) := by
      refine ⟨einv.fn k, ?_, ?_⟩
      · intro y
        exact congrArg (fun (m : CochMap Y Y) => (m.fn k).toFun y) hel
      · intro z
        exact congrArg (fun (m : CochMap Z Z) => (m.fn k).toFun z) her
    exact isAbIso_comp hek (hl k hk)
  R_iso_comp := fun {X Y Z} r e hr he => by
    rcases he with ⟨einv, hel, her⟩
    intro k hk
    have hek : IsAbIso (e.fn k) := by
      refine ⟨einv.fn k, ?_, ?_⟩
      · intro x
        exact congrArg (fun (m : CochMap X X) => (m.fn k).toFun x) hel
      · intro y
        exact congrArg (fun (m : CochMap Y Y) => (m.fn k).toFun y) her
    exact isAbIso_comp (hr k hk) hek

private theorem coch_trunc_iff (n : Int) (K : CochZ) :
    CochR n (cochTerminal.toTerm K) ↔
      ∀ k : Int, k > n → ∀ x : (K.obj k).Carrier, x = (K.obj k).zero := by
  constructor
  · intro h k hk x
    rcases h k hk with ⟨g, hgl, _⟩
    have h1 : g.toFun PUnit.unit = x := hgl x
    rw [← h1]
    exact g.map_zero
  · intro h k hk
    refine ⟨AbHom.zero zeroAb (K.obj k), ?_, fun _ => rfl⟩
    intro x
    exact (h k hk x).symm

/-! ## 4. Collapse of Categorical n-Truncation in Stable Categories -/

private def shiftCancelMap (k : Int) (X : CochZ) :
    CochMap (shiftCoch k (shiftCoch (-k) X)) X where
  fn := fun m => abCast (congrArg X.obj (by omega : (m + k) + (-k) = m))
  comm := fun m x => by
    have hstep : ∀ (a b c e : Int)
        (hab : a + 1 = b) (hbc : b = c) (hce : c = e + 1) (hae : a = e)
        (y : (X.obj a).Carrier),
        (abCast (congrArg X.obj hce)).toFun
          ((abCast (congrArg X.obj hbc)).toFun
            ((abCast (congrArg X.obj hab)).toFun ((X.d a).toFun y))) =
        (X.d e).toFun ((abCast (congrArg X.obj hae)).toFun y) := by
      intro a b c e hab hbc hce hae y
      subst hae; subst hbc; subst hab
      rfl
    exact hstep ((m + k) + (-k)) (((m + k) + 1) + (-k)) (((m + 1) + k) + (-k)) m
      (by omega) (by omega) (by omega) (by omega) x

private theorem cat_trunc_is_zero (n : Int) (X : CochZ) (hT : IsCatTruncated n X) :
    IsZeroCoch X := by
  let k : Int := n + 1
  have hk : k > n := by omega
  have hzero : shiftCancelMap k X = CochMap.zero (shiftCoch k (shiftCoch (-k) X)) X :=
    hT (shiftCoch (-k) X) k hk (shiftCancelMap k X)
  intro m x
  have hm : (m + k) + (-k) = m := by omega
  let x' : (X.obj ((m + k) + (-k))).Carrier := (abCast (congrArg X.obj hm.symm)).toFun x
  have h1 : ((shiftCancelMap k X).fn m).toFun x' = (X.obj m).zero :=
    congrArg (fun (f : CochMap (shiftCoch k (shiftCoch (-k) X)) X) => (f.fn m).toFun x') hzero
  have h2 : ((shiftCancelMap k X).fn m).toFun x' = x := abCast_apply_symm (congrArg X.obj hm) x
  rw [← h2, h1]

private theorem intAtZero_is_t_trunc : CochR 0 (cochTerminal.toTerm intAtZero) := by
  refine (coch_trunc_iff 0 intAtZero).mpr (fun k hk x => ?_)
  have hne : k ≠ 0 := by omega
  have hobj : intAtZero.obj k = zeroAb := if_neg hne
  have haux : ∀ (A : AbGrp), A = zeroAb → ∀ y : A.Carrier, y = A.zero := by
    intro A hA y
    subst hA
    rfl
  exact haux (intAtZero.obj k) hobj x

private theorem intAtZero_not_cat_trunc (n : Int) : ¬ IsCatTruncated n intAtZero := by
  intro h
  have hz : IsZeroCoch intAtZero := cat_trunc_is_zero n intAtZero h
  have h10 : (1 : Int) = (0 : Int) := hz 0 (1 : Int)
  omega

end OMA.P_mo_421886

theorem OMA.solution : type_of% @OMA.S_mo_421886.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C L R F
    exact ⟨OMA.P_mo_421886.ofs_iso_iff C L R F,
      OMA.P_mo_421886.ofs_L_comp C L R F,
      OMA.P_mo_421886.ofs_R_comp C L R F,
      OMA.P_mo_421886.ofs_factor_unique C L R F,
      OMA.P_mo_421886.ofs_reflective C L R F⟩
  · exact ⟨OMA.P_mo_421886.set_ofs, OMA.P_mo_421886.set_trunc_iff⟩
  · intro n
    exact ⟨OMA.P_mo_421886.coch_ofs n, OMA.P_mo_421886.coch_trunc_iff n⟩
  · exact ⟨OMA.P_mo_421886.cat_trunc_is_zero,
      OMA.P_mo_421886.intAtZero_is_t_trunc,
      OMA.P_mo_421886.intAtZero_not_cat_trunc⟩
