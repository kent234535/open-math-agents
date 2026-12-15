import OMAStatements.S_mo_142126

namespace OMA.P_mo_142126

open OMA.S_mo_142126

/-! ## 1. Extensionality Helpers -/

private theorem contMap_ext {X Y : TopSpace} {f g : ContMap X Y}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private theorem frameHom_ext {L₁ L₂ : Frame} {f g : FrameHom L₁ L₂}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private theorem ssetHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ {n} (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f with | mk fa fn =>
  cases g with | mk ga gn =>
  have hf : @fa = @ga := funext fun n => funext fun x => h x
  cases hf
  rfl

private theorem compatOpen_ext {Y : CosimplicialTop} {X : SSet} {U V : CompatOpen Y X}
    (h : ∀ n x y, (U.openAt n x).1 y ↔ (V.openAt n x).1 y) : U = V := by
  cases U; cases V
  have hu : _ = _ := funext fun n => funext fun x => Subtype.ext (funext fun y => propext (h n x y))
  cases hu
  rfl

/-! ## 2. Hands-On Frame Characterization `Ω(|X|_Y) ≃ realFrame Y X` -/

private def inclPt (Y : CosimplicialTop) (X : SSet) (n : Nat) (x : X.obj n) :
    ContMap (Y.obj n) (geomReal Y X) where
  toFun y := Quot.mk (RealRel Y X) ⟨n, x, y⟩
  isOpen_preimage hW := hW n x

private def realFrameToHom (Y : CosimplicialTop) (X : SSet) :
    FrameHom (openFrame (geomReal Y X)) (realFrame Y X) where
  toFun W := {
    openAt := fun n x => ⟨fun y => W.1 (Quot.mk (RealRel Y X) ⟨n, x, y⟩), W.2 n x⟩
    compat := fun α x y => by
      have hq : Quot.mk (RealRel Y X) ⟨_, X.map α x, y⟩ =
          Quot.mk (RealRel Y X) ⟨_, x, (Y.map α).toFun y⟩ :=
        Quot.sound (RealRel.step α x y)
      change W.1 (Quot.mk (RealRel Y X) ⟨_, x, (Y.map α).toFun y⟩) ↔
        W.1 (Quot.mk (RealRel Y X) ⟨_, X.map α x, y⟩)
      rw [hq]
  }
  map_top := compatOpen_ext fun _ _ _ => Iff.rfl
  map_inf _ _ := compatOpen_ext fun _ _ _ => Iff.rfl
  map_sSup S := compatOpen_ext fun n x y => by
    constructor
    · rintro ⟨W, hSW, hWy⟩
      exact ⟨⟨fun z => W.1 (Quot.mk (RealRel Y X) ⟨n, x, z⟩), W.2 n x⟩,
        ⟨_, ⟨W, hSW, rfl⟩, rfl⟩, hWy⟩
    · rintro ⟨V, ⟨U, ⟨W, hSW, rfl⟩, rfl⟩, hVy⟩
      exact ⟨W, hSW, hVy⟩

private def realFrameInvHom (Y : CosimplicialTop) (X : SSet) :
    FrameHom (realFrame Y X) (openFrame (geomReal Y X)) where
  toFun U := ⟨Quot.lift (fun p => (U.openAt p.deg p.simplex).1 p.pt) (by
    intro a b h
    cases h with | step α x y =>
    exact propext (U.compat α x y).symm), fun n x => (U.openAt n x).2⟩
  map_top := by apply Subtype.ext; funext q; induction q using Quot.ind with | _ _ => rfl
  map_inf _ _ := by apply Subtype.ext; funext q; induction q using Quot.ind with | _ _ => rfl
  map_sSup S := by
    apply Subtype.ext
    funext q
    induction q using Quot.ind with | _ p =>
    apply propext
    constructor
    · rintro ⟨V, ⟨U, hSU, rfl⟩, hVp⟩
      exact ⟨_, ⟨U, hSU, rfl⟩, hVp⟩
    · rintro ⟨W, ⟨U, hSU, rfl⟩, hWp⟩
      exact ⟨U.openAt p.deg p.simplex, ⟨U, hSU, rfl⟩, hWp⟩

private def realFrameIso (Y : CosimplicialTop) (X : SSet) :
    FrameIso (openFrame (geomReal Y X)) (realFrame Y X) where
  toHom := realFrameToHom Y X
  invHom := realFrameInvHom Y X
  left_inv W := by apply Subtype.ext; funext q; induction q using Quot.ind with | _ _ => rfl
  right_inv U := compatOpen_ext fun _ _ _ => by dsimp only [realFrameToHom, realFrameInvHom]; exact Iff.rfl

/-! ## 3. Localic Nerve Adjunction `Lan_y δ ⊣ N_δ` -/

private def toNerve (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (φ : FrameHom L (openFrame (geomReal Y X))) : SSetHom X (locNerve Y L) where
  app {n} x := FrameHom.comp (openFrameMap (inclPt Y X n x)) φ
  natural {m n} α x := by
    apply frameHom_ext
    intro a
    apply Subtype.ext
    funext y
    change (φ.toFun a).1 (Quot.mk (RealRel Y X) ⟨m, X.map α x, y⟩) =
      (φ.toFun a).1 (Quot.mk (RealRel Y X) ⟨n, x, (Y.map α).toFun y⟩)
    rw [Quot.sound (RealRel.step α x y)]

private def toRealFrame (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (ψ : SSetHom X (locNerve Y L)) : FrameHom L (realFrame Y X) where
  toFun a := {
    openAt := fun n x => (ψ.app x).toFun a
    compat := fun α x y => by
      have hn := congrArg (fun (h : FrameHom L (openFrame (Y.obj _))) => (h.toFun a).1 y) (ψ.natural α x)
      exact Eq.to_iff hn.symm
  }
  map_top := compatOpen_ext fun n x y => by
    have ht := congrArg (fun (U : (openFrame (Y.obj n)).Carrier) => U.1 y) (ψ.app x).map_top
    exact Eq.to_iff ht
  map_inf a b := compatOpen_ext fun n x y => by
    have hi := congrArg (fun (U : (openFrame (Y.obj n)).Carrier) => U.1 y) ((ψ.app x).map_inf a b)
    exact Eq.to_iff hi
  map_sSup S := compatOpen_ext fun n x y => by
    have hs := congrArg (fun (U : (openFrame (Y.obj n)).Carrier) => U.1 y) ((ψ.app x).map_sSup S)
    dsimp only [realFrame]
    rw [hs]
    constructor
    · rintro ⟨W, ⟨a, hSa, rfl⟩, hWy⟩
      exact ⟨(ψ.app x).toFun a, ⟨_, ⟨a, hSa, rfl⟩, rfl⟩, hWy⟩
    · rintro ⟨W, ⟨U, ⟨a, hSa, rfl⟩, rfl⟩, hWy⟩
      exact ⟨(ψ.app x).toFun a, ⟨a, hSa, rfl⟩, hWy⟩

private def fromNerve (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (ψ : SSetHom X (locNerve Y L)) : FrameHom L (openFrame (geomReal Y X)) :=
  FrameHom.comp (realFrameInvHom Y X) (toRealFrame Y X L ψ)

private theorem fromNerve_toNerve (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (φ : FrameHom L (openFrame (geomReal Y X))) :
    fromNerve Y X L (toNerve Y X L φ) = φ := by
  apply frameHom_ext
  intro a
  apply Subtype.ext
  funext q
  induction q using Quot.ind with | _ p =>
  dsimp only [fromNerve, toNerve, realFrameInvHom, toRealFrame, inclPt, FrameHom.comp, openFrameMap]

private theorem toNerve_fromNerve (Y : CosimplicialTop) (X : SSet) (L : Frame)
    (ψ : SSetHom X (locNerve Y L)) :
    toNerve Y X L (fromNerve Y X L ψ) = ψ := by
  apply ssetHom_ext
  intro n x
  apply frameHom_ext
  intro a
  apply Subtype.ext
  funext y
  dsimp only [toNerve, fromNerve, realFrameInvHom, toRealFrame, inclPt, FrameHom.comp, openFrameMap]

private theorem toNerve_natural_X (Y : CosimplicialTop) {X₁ X₂ : SSet} (f : SSetHom X₁ X₂)
    (L : Frame) (φ : FrameHom L (openFrame (geomReal Y X₂))) :
    toNerve Y X₁ L (FrameHom.comp (openFrameMap (geomRealMap Y f)) φ) =
      SSetHom.comp (toNerve Y X₂ L φ) f := by
  apply ssetHom_ext
  intro n x
  apply frameHom_ext
  intro a
  apply Subtype.ext
  funext y
  rfl

private theorem toNerve_natural_L (Y : CosimplicialTop) (X : SSet) {L₁ L₂ : Frame}
    (g : FrameHom L₁ L₂) (φ : FrameHom L₂ (openFrame (geomReal Y X))) :
    toNerve Y X L₁ (FrameHom.comp φ g) =
      SSetHom.comp (locNerveMap Y g) (toNerve Y X L₂ φ) := by
  apply ssetHom_ext
  intro n x
  apply frameHom_ext
  intro a
  apply Subtype.ext
  funext y
  rfl

/-! ## 4. Classical Realization-Singular Adjunction `|-|_Y ⊣ Sing_Y` -/

private def toSing (Y : CosimplicialTop) (X : SSet) (Z : TopSpace)
    (f : ContMap (geomReal Y X) Z) : SSetHom X (singSSet Y Z) where
  app {n} x := ContMap.comp f (inclPt Y X n x)
  natural {m n} α x := by
    apply contMap_ext
    intro y
    change f.toFun (Quot.mk (RealRel Y X) ⟨m, X.map α x, y⟩) =
      f.toFun (Quot.mk (RealRel Y X) ⟨n, x, (Y.map α).toFun y⟩)
    rw [Quot.sound (RealRel.step α x y)]

private def fromSing (Y : CosimplicialTop) (X : SSet) (Z : TopSpace)
    (g : SSetHom X (singSSet Y Z)) : ContMap (geomReal Y X) Z where
  toFun := Quot.lift (fun p => (g.app p.simplex).toFun p.pt) (by
    intro a b h
    cases h with | step α x y =>
    have hn := congrArg (fun (h : ContMap (Y.obj _) Z) => h.toFun y) (g.natural α x)
    exact hn)
  isOpen_preimage hU n x := (g.app x).isOpen_preimage hU

private theorem fromSing_toSing (Y : CosimplicialTop) (X : SSet) (Z : TopSpace)
    (f : ContMap (geomReal Y X) Z) : fromSing Y X Z (toSing Y X Z f) = f := by
  apply contMap_ext
  intro q
  induction q using Quot.ind with | _ p =>
  rfl

private theorem toSing_fromSing (Y : CosimplicialTop) (X : SSet) (Z : TopSpace)
    (g : SSetHom X (singSSet Y Z)) : toSing Y X Z (fromSing Y X Z g) = g := by
  apply ssetHom_ext
  intro n x
  apply contMap_ext
  intro y
  rfl

/-! ## 5. Yoneda Compatibility `|Δ[k]|_Y ≃ Y^k` and `Ω(|Δ[k]|_Y) ≃ Ω(Y^k)` -/

private def representableHomeo (Y : CosimplicialTop) (k : Nat) :
    Homeo (geomReal Y (representableSSet k)) (Y.obj k) where
  toMap := {
    toFun := Quot.lift (fun p => (Y.map p.simplex).toFun p.pt) (by
      intro a b h
      cases h with | step α x y =>
      exact Y.map_comp x α y)
    isOpen_preimage := fun hU n α => (Y.map α).isOpen_preimage hU
  }
  invMap := inclPt Y (representableSSet k) k (simplexId k)
  left_inv q := by
    induction q using Quot.ind with | _ p =>
    exact (Quot.sound (RealRel.step (X := representableSSet k) p.simplex (simplexId k) p.pt)).symm
  right_inv y := Y.map_id k y

private def representableFrameIso (Y : CosimplicialTop) (k : Nat) :
    FrameIso (openFrame (geomReal Y (representableSSet k))) (openFrame (Y.obj k)) where
  toHom := openFrameMap (representableHomeo Y k).invMap
  invHom := openFrameMap (representableHomeo Y k).toMap
  left_inv W := Subtype.ext (funext fun q => by
    change W.1 ((representableHomeo Y k).invMap.toFun ((representableHomeo Y k).toMap.toFun q)) = W.1 q
    rw [(representableHomeo Y k).left_inv q])
  right_inv U := Subtype.ext (funext fun y => by
    change U.1 ((representableHomeo Y k).toMap.toFun ((representableHomeo Y k).invMap.toFun y)) = U.1 y
    rw [(representableHomeo Y k).right_inv y])

/-! ## 6. Sober Comparison: `Sing_Y(Z) ≃ N_δ(Ω(Z))` for Sober `Z` -/

private def evalPt (X : TopSpace) (x : X.Carrier) : FrameHom (openFrame X) propFrame where
  toFun U := U.1 x
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := propext
    ⟨fun ⟨U, hSU, hUx⟩ => ⟨U.1 x, ⟨U, hSU, rfl⟩, hUx⟩,
     by rintro ⟨p, ⟨U, hSU, rfl⟩, hUx⟩; exact ⟨U, hSU, hUx⟩⟩

private theorem thickening_inj_of_sober (Y : CosimplicialTop) (Z : TopSpace) (hZ : IsSober Z)
    (n : Nat) (f₁ f₂ : (singSSet Y Z).obj n)
    (heq : (thickeningMap Y Z).app f₁ = (thickeningMap Y Z).app f₂) : f₁ = f₂ := by
  apply contMap_ext
  intro y
  let φ : FrameHom (openFrame Z) propFrame :=
    FrameHom.comp (evalPt (Y.obj n) y) (openFrameMap f₁)
  obtain ⟨z, _, huniq⟩ := hZ φ
  have h1 : f₁.toFun y = z := huniq (f₁.toFun y) (fun _ => Iff.rfl)
  have h2 : f₂.toFun y = z := huniq (f₂.toFun y) (fun U => by
    have hU := congrArg (fun (h : FrameHom (openFrame Z) (openFrame (Y.obj n))) => (h.toFun U).1 y) heq
    exact Eq.to_iff hU)
  exact h1.trans h2.symm

private theorem thickening_surj_of_sober (Y : CosimplicialTop) (Z : TopSpace) (hZ : IsSober Z)
    (n : Nat) (φ : (locNerve Y (openFrame Z)).obj n) :
    ∃ f : (singSSet Y Z).obj n, (thickeningMap Y Z).app f = φ := by
  let choosePt : (Y.obj n).Carrier → Z.Carrier := fun y =>
    Classical.choose (hZ (FrameHom.comp (evalPt (Y.obj n) y) φ))
  have hspec : ∀ y U, (φ.toFun U).1 y ↔ U.1 (choosePt y) := fun y =>
    (Classical.choose_spec (hZ (FrameHom.comp (evalPt (Y.obj n) y) φ))).1
  let f : ContMap (Y.obj n) Z := {
    toFun := choosePt
    isOpen_preimage := fun {U} hU => by
      have heq : (fun y => U (choosePt y)) = (φ.toFun ⟨U, hU⟩).1 :=
        funext fun y => propext (hspec y ⟨U, hU⟩).symm
      rw [heq]
      exact (φ.toFun ⟨U, hU⟩).2
  }
  refine ⟨f, ?_⟩
  apply frameHom_ext
  intro U
  apply Subtype.ext
  funext y
  exact propext (hspec y U).symm

/-! ## 7. Concrete Witnesses: Sierpiński Space (Sober) vs. Indiscrete Bool (Non-Sober) -/

private theorem frameHom_map_bot {L₁ L₂ : Frame} (φ : FrameHom L₁ L₂) :
    φ.toFun (L₁.sSup (fun _ => False)) = L₂.sSup (fun _ => False) := by
  rw [φ.map_sSup]
  apply L₂.le_antisymm
  · apply L₂.sSup_le
    intro y hy
    rcases hy with ⟨_, hF, _⟩
    exact False.elim hF
  · apply L₂.sSup_le
    intro _ hF
    exact False.elim hF

private theorem sierpinski_sober : IsSober (alexandrovSimplex 1) := by
  intro φ
  let pt0 : Fin 2 := ⟨0, by decide⟩
  let pt1 : Fin 2 := ⟨1, by decide⟩
  let U1 : (openFrame (alexandrovSimplex 1)).Carrier :=
    ⟨fun i => i = pt1, fun i j hij hi => by
      subst hi
      cases j with | mk jv hj =>
      change 1 ≤ jv at hij
      have h1 : jv = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) hij
      cases h1; rfl⟩
  have hbot : ∀ (U : (openFrame (alexandrovSimplex 1)).Carrier),
      ¬ U.1 pt0 → ¬ U.1 pt1 → U = (openFrame (alexandrovSimplex 1)).sSup (fun _ => False) := by
    intro U h0 h1
    apply Subtype.ext
    funext i
    apply propext
    constructor
    · intro hi
      cases i with | mk iv hiv =>
      match iv, hiv with
      | 0, _ => exact False.elim (h0 hi)
      | 1, _ => exact False.elim (h1 hi)
    · rintro ⟨_, hF, _⟩; exact False.elim hF
  have htop : ∀ (U : (openFrame (alexandrovSimplex 1)).Carrier),
      U.1 pt0 → U = (openFrame (alexandrovSimplex 1)).top := by
    intro U h0
    apply Subtype.ext
    funext i
    apply propext
    constructor
    · intro _; trivial
    · intro _
      exact U.2 pt0 i (Nat.zero_le _) h0
  have heqU1 : ∀ (U : (openFrame (alexandrovSimplex 1)).Carrier),
      ¬ U.1 pt0 → U.1 pt1 → U = U1 := by
    intro U h0 h1
    apply Subtype.ext
    funext i
    apply propext
    constructor
    · intro hi
      cases i with | mk iv hiv =>
      match iv, hiv with
      | 0, _ => exact False.elim (h0 hi)
      | 1, _ => rfl
    · intro hi
      subst hi
      exact h1
  have hbot_false : ¬ φ.toFun ((openFrame (alexandrovSimplex 1)).sSup (fun _ => False)) := by
    rw [frameHom_map_bot φ]
    rintro ⟨_, hF, _⟩
    exact hF
  cases Classical.em (φ.toFun U1) with
  | inl hφ1 =>
    refine ⟨pt1, ?_, ?_⟩
    · intro U
      constructor
      · intro hφU
        cases Classical.em (U.1 pt1) with
        | inl h1 => exact h1
        | inr h1 =>
          have h0 : ¬ U.1 pt0 := fun h0 => h1 (U.2 pt0 pt1 (by decide) h0)
          rw [hbot U h0 h1] at hφU
          exact False.elim (hbot_false hφU)
      · intro h1
        cases Classical.em (U.1 pt0) with
        | inl h0 => rw [htop U h0, φ.map_top]; trivial
        | inr h0 => rw [heqU1 U h0 h1]; exact hφ1
    · intro z' hz'
      cases z' with | mk zv hzv =>
      match zv, hzv with
      | 0, _ =>
        have h0 : U1.1 pt0 := (hz' U1).1 hφ1
        exact absurd h0 (fun h => by injection h with hv; exact Nat.zero_ne_one hv)
      | 1, _ => rfl
  | inr hφ1 =>
    refine ⟨pt0, ?_, ?_⟩
    · intro U
      constructor
      · intro hφU
        cases Classical.em (U.1 pt0) with
        | inl h0 => exact h0
        | inr h0 =>
          cases Classical.em (U.1 pt1) with
          | inl h1 =>
            rw [heqU1 U h0 h1] at hφU
            exact False.elim (hφ1 hφU)
          | inr h1 =>
            rw [hbot U h0 h1] at hφU
            exact False.elim (hbot_false hφU)
      · intro h0
        rw [htop U h0, φ.map_top]
        trivial
    · intro z' hz'
      cases z' with | mk zv hzv =>
      match zv, hzv with
      | 0, _ => rfl
      | 1, _ =>
        have h1 : φ.toFun U1 := (hz' U1).2 rfl
        exact False.elim (hφ1 h1)

private theorem indiscreteBool_not_sober : ¬ IsSober indiscreteBool := by
  intro hS
  obtain ⟨z, _, huniq⟩ := hS (evalPt indiscreteBool false)
  have hf : false = z := huniq false (fun _ => Iff.rfl)
  have ht : true = z := huniq true (fun U => U.2)
  exact Bool.noConfusion (hf.trans ht.symm)

private theorem indiscreteBool_thickening_not_inj :
    ∃ f₁ f₂ : (singSSet stdOrderCosimp indiscreteBool).obj 0,
      f₁ ≠ f₂ ∧
      (thickeningMap stdOrderCosimp indiscreteBool).app f₁ =
        (thickeningMap stdOrderCosimp indiscreteBool).app f₂ := by
  let f₁ : ContMap (alexandrovSimplex 0) indiscreteBool :=
    { toFun := fun _ => false, isOpen_preimage := fun _ _ _ _ h => h }
  let f₂ : ContMap (alexandrovSimplex 0) indiscreteBool :=
    { toFun := fun _ => true, isOpen_preimage := fun _ _ _ _ h => h }
  refine ⟨f₁, f₂, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun (f : ContMap (alexandrovSimplex 0) indiscreteBool) => f.toFun ⟨0, by decide⟩) heq
    exact Bool.noConfusion h0
  · apply frameHom_ext
    intro U
    apply Subtype.ext
    funext _
    exact propext U.2

end OMA.P_mo_142126

theorem OMA.solution : type_of% @OMA.S_mo_142126.main :=
  ⟨fun Y X => ⟨OMA.P_mo_142126.realFrameIso Y X⟩,
   fun Y => ⟨OMA.P_mo_142126.toNerve Y, OMA.P_mo_142126.fromNerve Y,
     OMA.P_mo_142126.fromNerve_toNerve Y, OMA.P_mo_142126.toNerve_fromNerve Y,
     fun {_ _} f L φ => OMA.P_mo_142126.toNerve_natural_X Y f L φ,
     fun X {_ _} g φ => OMA.P_mo_142126.toNerve_natural_L Y X g φ⟩,
   fun Y X Z => ⟨OMA.P_mo_142126.toSing Y X Z, OMA.P_mo_142126.fromSing Y X Z,
     OMA.P_mo_142126.fromSing_toSing Y X Z, OMA.P_mo_142126.toSing_fromSing Y X Z⟩,
   fun Y k => ⟨⟨OMA.P_mo_142126.representableHomeo Y k⟩, ⟨OMA.P_mo_142126.representableFrameIso Y k⟩⟩,
   fun Y Z hZ n => ⟨OMA.P_mo_142126.thickening_inj_of_sober Y Z hZ n,
     OMA.P_mo_142126.thickening_surj_of_sober Y Z hZ n⟩,
   ⟨OMA.P_mo_142126.sierpinski_sober, OMA.P_mo_142126.indiscreteBool_not_sober,
     OMA.P_mo_142126.indiscreteBool_thickening_not_inj⟩⟩
