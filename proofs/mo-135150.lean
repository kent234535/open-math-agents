import OMAStatements.S_mo_135150

open OMA.S_mo_135150

/-!
# Proof of MO-135150: Where does the "hyper" go?

Constructive (zero `Classical.choice`, zero `Quot.sound`) proof of all three parts of
`OMA.S_mo_135150.main`:
1. `IsCechStack S G ↔ IsHyperStack S G` for every pullback Grothendieck site `S` and
   every presheaf of groupoids `G : GrpdPresheaf S.C`.
2. `Is2Coskeletal3 (nerve3 G)` for every small groupoid `G`.
3. `¬ Is2Coskeletal3 sphere2Bdry`.
-/

/-! ### Section 1: Groupoid transport and presheaf functoriality helpers -/

private lemma castHom_rfl (G : Grpd) {a b : G.Obj} (f : G.Hom a b) :
    G.castHom rfl rfl f = f := rfl

private lemma castHom_castHom (G : Grpd) {a a' a'' b b' b'' : G.Obj}
    (ha : a = a') (ha' : a' = a'') (hb : b = b') (hb' : b' = b'') (f : G.Hom a b) :
    G.castHom ha' hb' (G.castHom ha hb f) = G.castHom (ha.trans ha') (hb.trans hb') f := by
  subst ha; subst ha'; subst hb; subst hb'; rfl

private lemma castHom_eq_iff (G : Grpd) {a a' b b' : G.Obj}
    (ha : a = a') (hb : b = b') (f : G.Hom a b) (g : G.Hom a' b') :
    G.castHom ha hb f = g ↔ f = G.castHom ha.symm hb.symm g := by
  subst ha; subst hb; exact Iff.rfl

private lemma castHom_comp (G : Grpd) {a a' b b' c c' : G.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : G.Hom b c) (f : G.Hom a b) :
    G.castHom ha hc (G.comp g f) = G.comp (G.castHom hb hc g) (G.castHom ha hb f) := by
  subst ha; subst hb; subst hc; rfl

private lemma castHom_id (G : Grpd) {a b : G.Obj} (h : a = b) :
    G.castHom h h (G.id a) = G.id b := by
  subst h; rfl

private lemma map_castHom {G H : Grpd} (F : GrpdFunctor G H) {a a' b b' : G.Obj}
    (ha : a = a') (hb : b = b') (f : G.Hom a b) :
    F.map (G.castHom ha hb f) = H.castHom (congrArg F.obj ha) (congrArg F.obj hb) (F.map f) := by
  subst ha; subst hb; rfl

private lemma res_eq_map {C : Cat} (G : GrpdPresheaf C) {U V : C.Obj}
    {f g : C.Hom U V} (h : f = g) {x y : (G.val V).Obj} (u : (G.val V).Hom x y) :
    (G.val U).castHom (congrArg (fun k => (G.res k).obj x) h)
      (congrArg (fun k => (G.res k).obj y) h) ((G.res f).map u) =
    (G.res g).map u := by
  subst h; rfl

private lemma res_pair_map {C : Cat} (G : GrpdPresheaf C) {W U₁ U₂ V : C.Obj}
    {g₁ : C.Hom W U₁} {f₁ : C.Hom U₁ V} {g₂ : C.Hom W U₂} {f₂ : C.Hom U₂ V}
    (h : C.comp f₁ g₁ = C.comp f₂ g₂) {x y : (G.val V).Obj} (u : (G.val V).Hom x y)
    (hx : (G.res g₁).obj ((G.res f₁).obj x) = (G.res g₂).obj ((G.res f₂).obj x))
    (hy : (G.res g₁).obj ((G.res f₁).obj y) = (G.res g₂).obj ((G.res f₂).obj y)) :
    (G.val W).castHom hx hy ((G.res g₁).map ((G.res f₁).map u)) =
    (G.res g₂).map ((G.res f₂).map u) := by
  rw [← G.res_comp_map g₁ f₁ u, ← G.res_comp_map g₂ f₂ u]
  rw [castHom_castHom]
  have h1 := res_eq_map G h u
  rw [← h1, castHom_castHom]

private lemma grpd_idempotent_eq_id (G : Grpd) {x : G.Obj} (f : G.Hom x x)
    (h : f = G.comp f f) : f = G.id x := by
  have h1 := congrArg (fun t => G.comp t (G.inv f)) h
  rw [G.comp_inv, G.comp_assoc, G.comp_inv, G.comp_id] at h1
  exact h1.symm

/-! ### Section 2: Cover faithfulness and morphism descent from `IsCechStack` -/

private lemma cover_faithful {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {U X : S.C.Obj} {f : S.C.Hom U X} (hf : S.isCover f)
    {x y : (G.val X).Obj} {a b : (G.val X).Hom x y}
    (h : (G.res f).map a = (G.res f).map b) : a = b := by
  have hff := (hStack f hf).1 a b
  apply hff
  dsimp only [hyperRestrict]
  congr 1

private lemma cover_descend_hom {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {U X : S.C.Obj} {f : S.C.Hom U X} (hf : S.isCover f)
    {x y : (G.val X).Obj} (u : (G.val U).Hom ((G.res f).obj x) ((G.res f).obj y))
    (hx : (G.res (S.pb f f).p1).obj ((G.res f).obj x) = (G.res (S.pb f f).p2).obj ((G.res f).obj x))
    (hy : (G.res (S.pb f f).p1).obj ((G.res f).obj y) = (G.res (S.pb f f).p2).obj ((G.res f).obj y))
    (hcompat : (G.val (S.pb f f).P).castHom hx hy ((G.res (S.pb f f).p1).map u) =
      (G.res (S.pb f f).p2).map u) :
    ∃ v : (G.val X).Hom x y, (G.res f).map v = u := by
  let C := cechHypercover S f hf
  have hcomp :
      (G.val C.U1).comp ((G.res C.d0).map u) ((hyperRestrict G C).obj x).phi =
      (G.val C.U1).comp ((hyperRestrict G C).obj y).phi ((G.res C.d1).map u) := by
    have hstep : ∀ {a b a' b' : (G.val C.U1).Obj} (ha : a = a') (hb : b = b')
        (p : (G.val C.U1).Hom a b) (q : (G.val C.U1).Hom a' b'),
        (G.val C.U1).castHom ha hb p = q →
        (G.val C.U1).comp p ((G.val C.U1).castHom rfl ha.symm ((G.val C.U1).id a')) =
        (G.val C.U1).comp ((G.val C.U1).castHom rfl hb.symm ((G.val C.U1).id b')) q := by
      intro a b a' b' ha hb p q hpq
      subst ha; subst hb; subst hpq
      simp only [Grpd.castHom]
      rw [(G.val C.U1).comp_id, (G.val C.U1).id_comp]
    exact hstep hx hy ((G.res (S.pb f f).p1).map u) ((G.res (S.pb f f).p2).map u) hcompat
  let hmor : (HyperDesc G C).Hom ((hyperRestrict G C).obj x) ((hyperRestrict G C).obj y) :=
    ⟨u, hcomp⟩
  rcases (hStack f hf).2.1 hmor with ⟨v, hv⟩
  exact ⟨v, congrArg HyperDescHom.mor hv⟩

/-! ### Section 3: Main Equivalence `IsCechStack S G ↔ IsHyperStack S G` -/

private lemma hyper_faithful {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {X : S.C.Obj} (H : Hypercover S X)
    {x y : (G.val X).Obj} (a b : (G.val X).Hom x y)
    (h : (hyperRestrict G H).map a = (hyperRestrict G H).map b) : a = b :=
  cover_faithful hStack H.aug_cover (congrArg HyperDescHom.mor h)

private lemma hyper_full {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {X : S.C.Obj} (H : Hypercover S X)
    {x y : (G.val X).Obj}
    (u : (HyperDesc G H).Hom ((hyperRestrict G H).obj x) ((hyperRestrict G H).obj y)) :
    ∃ v : (G.val X).Hom x y, (hyperRestrict G H).map v = u := by
  let P := S.pb H.aug H.aug
  let p : S.C.Hom H.U1 P.P := P.lift H.d0 H.d1 H.aug_comm
  have hp1 : S.C.comp P.p1 p = H.d0 := P.lift_p1 H.d0 H.d1 H.aug_comm
  have hp2 : S.C.comp P.p2 p = H.d1 := P.lift_p2 H.d0 H.d1 H.aug_comm
  have hxP : (G.res P.p1).obj ((G.res H.aug).obj x) = (G.res P.p2).obj ((G.res H.aug).obj x) :=
    (G.res_comp_obj P.p1 H.aug x).symm.trans
      ((congrArg (fun k => (G.res k).obj x) P.comm).trans (G.res_comp_obj P.p2 H.aug x))
  have hyP : (G.res P.p1).obj ((G.res H.aug).obj y) = (G.res P.p2).obj ((G.res H.aug).obj y) :=
    (G.res_comp_obj P.p1 H.aug y).symm.trans
      ((congrArg (fun k => (G.res k).obj y) P.comm).trans (G.res_comp_obj P.p2 H.aug y))
  have hPcompat : (G.val P.P).castHom hxP hyP ((G.res P.p1).map u.mor) = (G.res P.p2).map u.mor := by
    apply cover_faithful hStack H.pair_cover
    rw [map_castHom]
    have hU1_eq : (G.val H.U1).castHom
        ((G.res_comp_obj H.d0 H.aug x).symm.trans
          ((congrArg (fun k => (G.res k).obj x) H.aug_comm).trans (G.res_comp_obj H.d1 H.aug x)))
        ((G.res_comp_obj H.d0 H.aug y).symm.trans
          ((congrArg (fun k => (G.res k).obj y) H.aug_comm).trans (G.res_comp_obj H.d1 H.aug y)))
        ((G.res H.d0).map u.mor) = (G.res H.d1).map u.mor := by
      have hstep : ∀ {a b a' b' : (G.val H.U1).Obj} (ha : a = a') (hb : b = b')
          (f0 : (G.val H.U1).Hom a b) (f1 : (G.val H.U1).Hom a' b'),
          (G.val H.U1).comp f0 ((G.val H.U1).castHom rfl ha.symm ((G.val H.U1).id a')) =
          (G.val H.U1).comp ((G.val H.U1).castHom rfl hb.symm ((G.val H.U1).id b')) f1 →
          (G.val H.U1).castHom ha hb f0 = f1 := by
        intro a b a' b' ha hb f0 f1 hc
        subst ha; subst hb
        simp only [Grpd.castHom] at hc ⊢
        rw [(G.val H.U1).comp_id, (G.val H.U1).id_comp] at hc
        exact hc
      exact hstep _ _ _ _ u.compat
    have hR : (G.res p).map ((G.res P.p2).map u.mor) =
        (G.val H.U1).castHom
          ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2)).symm
          ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2)).symm
          ((G.res H.d1).map u.mor) := by
      rw [← G.res_comp_map p P.p2 u.mor, ← res_eq_map G hp2 u.mor, castHom_castHom]
    have hL' : (G.res p).map ((G.res P.p1).map u.mor) =
        (G.val H.U1).castHom
          ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1)).symm
          ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1)).symm
          ((G.res H.d0).map u.mor) := by
      rw [← G.res_comp_map p P.p1 u.mor, ← res_eq_map G hp1 u.mor, castHom_castHom]
    refine (congrArg ((G.val H.U1).castHom _ _) hL').trans ?_
    refine (castHom_castHom (G.val H.U1) _ _ _ _ _).trans ?_
    refine Eq.trans ?_ hR.symm
    exact (castHom_castHom (G.val H.U1) _ _ _ _ _).symm.trans
      (congrArg ((G.val H.U1).castHom _ _) hU1_eq)
  rcases cover_descend_hom hStack H.aug_cover u.mor hxP hyP hPcompat with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  cases u
  dsimp only [hyperRestrict]
  congr 1

/-- Step 3a: For any hypercover descent object `a`, `s0^* a.phi = id`. -/
private lemma s0_phi_eq_id {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {X : S.C.Obj} {H : Hypercover S X}
    (a : HyperDescObj G H) :
    (G.val H.U0).castHom
      ((G.res_comp_obj H.s0 H.d1 a.obj).symm.trans
        ((congrArg (fun k => (G.res k).obj a.obj) H.d1_s0).trans (G.res_id_obj a.obj)))
      ((G.res_comp_obj H.s0 H.d0 a.obj).symm.trans
        ((congrArg (fun k => (G.res k).obj a.obj) H.d0_s0).trans (G.res_id_obj a.obj)))
      ((G.res H.s0).map a.phi) =
    (G.val H.U0).id a.obj := by
  have h01 : S.C.comp H.d0 H.s0 = S.C.comp H.d0 H.s0 := rfl
  have h12 : S.C.comp H.d1 H.s0 = S.C.comp H.d1 H.s0 := rfl
  have h20 : S.C.comp H.d0 H.s0 = S.C.comp H.d1 H.s0 := H.d0_s0.trans H.d1_s0.symm
  rcases H.level2 H.s0 H.s0 H.s0 h01 h12 h20 with ⟨W, w, h, hw, hδ0, hδ1, hδ2⟩
  let psi : (G.val H.U0).Hom a.obj a.obj :=
    (G.val H.U0).castHom
      ((G.res_comp_obj H.s0 H.d1 a.obj).symm.trans
        ((congrArg (fun k => (G.res k).obj a.obj) H.d1_s0).trans (G.res_id_obj a.obj)))
      ((G.res_comp_obj H.s0 H.d0 a.obj).symm.trans
        ((congrArg (fun k => (G.res k).obj a.obj) H.d0_s0).trans (G.res_id_obj a.obj)))
      ((G.res H.s0).map a.phi)
  change psi = (G.val H.U0).id a.obj
  apply cover_faithful hStack hw
  rw [(G.res w).map_id]
  apply grpd_idempotent_eq_id
  have hcocW := congrArg (G.res h).map a.cocycle
  rw [map_castHom, (G.res h).map_comp, map_castHom] at hcocW
  have hpull : ∀ (δ : S.C.Hom H.U2 H.U1) (hδ : S.C.comp δ h = S.C.comp H.s0 w)
      (h1 : (G.res h).obj ((G.res δ).obj ((G.res H.d1).obj a.obj)) = (G.res w).obj a.obj)
      (h0 : (G.res h).obj ((G.res δ).obj ((G.res H.d0).obj a.obj)) = (G.res w).obj a.obj),
      (G.val W).castHom h1 h0 ((G.res h).map ((G.res δ).map a.phi)) = (G.res w).map psi := by
    intro δ hδ h1 h0
    have hp := res_pair_map G hδ a.phi
      ((G.res_comp_obj h δ _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ).trans (G.res_comp_obj w H.s0 _)))
      ((G.res_comp_obj h δ _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ).trans (G.res_comp_obj w H.s0 _)))
    dsimp only [psi]
    rw [map_castHom, ← hp, castHom_castHom]
  have hW1 : (G.res h).obj ((G.res H.δ2).obj ((G.res H.d1).obj a.obj)) = (G.res w).obj a.obj := by
    rw [← G.res_comp_obj h H.δ2, hδ2, G.res_comp_obj w H.s0, ← G.res_comp_obj H.s0 H.d1,
      H.d1_s0, G.res_id_obj]
  have hW0 : (G.res h).obj ((G.res H.δ0).obj ((G.res H.d0).obj a.obj)) = (G.res w).obj a.obj := by
    rw [← G.res_comp_obj h H.δ0, hδ0, G.res_comp_obj w H.s0, ← G.res_comp_obj H.s0 H.d0,
      H.d0_s0, G.res_id_obj]
  have hWm : (G.res h).obj ((G.res H.δ0).obj ((G.res H.d1).obj a.obj)) = (G.res w).obj a.obj := by
    rw [← G.res_comp_obj h H.δ0, hδ0, G.res_comp_obj w H.s0, ← G.res_comp_obj H.s0 H.d1,
      H.d1_s0, G.res_id_obj]
  have hstep := congrArg ((G.val W).castHom hW1 hW0) hcocW
  rw [castHom_castHom, castHom_comp (G.val W) hW1 hWm hW0, castHom_castHom] at hstep
  rw [hpull H.δ1 hδ1 _ _, hpull H.δ0 hδ0 _ _, hpull H.δ2 hδ2 _ _] at hstep
  exact hstep

/-- Step 3b: `a.phi` descends along `p = ⟨d0, d1⟩ : U1 → U0 ×_X U0` to a morphism `phiBar`. -/
private lemma phi_descends_to_pair {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {X : S.C.Obj} {H : Hypercover S X}
    (a : HyperDescObj G H) :
    ∃ phiBar : (G.val (S.pb H.aug H.aug).P).Hom
        ((G.res (S.pb H.aug H.aug).p2).obj a.obj)
        ((G.res (S.pb H.aug H.aug).p1).obj a.obj),
      (G.val H.U1).castHom
        ((G.res_comp_obj ((S.pb H.aug H.aug).lift H.d0 H.d1 H.aug_comm) (S.pb H.aug H.aug).p2 a.obj).symm.trans
          (congrArg (fun k => (G.res k).obj a.obj) ((S.pb H.aug H.aug).lift_p2 H.d0 H.d1 H.aug_comm)))
        ((G.res_comp_obj ((S.pb H.aug H.aug).lift H.d0 H.d1 H.aug_comm) (S.pb H.aug H.aug).p1 a.obj).symm.trans
          (congrArg (fun k => (G.res k).obj a.obj) ((S.pb H.aug H.aug).lift_p1 H.d0 H.d1 H.aug_comm)))
        ((G.res ((S.pb H.aug H.aug).lift H.d0 H.d1 H.aug_comm)).map phiBar) =
      a.phi := by
  let P := S.pb H.aug H.aug
  let p : S.C.Hom H.U1 P.P := P.lift H.d0 H.d1 H.aug_comm
  have hp1 : S.C.comp P.p1 p = H.d0 := P.lift_p1 H.d0 H.d1 H.aug_comm
  have hp2 : S.C.comp P.p2 p = H.d1 := P.lift_p2 H.d0 H.d1 H.aug_comm
  let Q := S.pb p p
  have hd0q : S.C.comp H.d0 Q.p1 = S.C.comp H.d0 Q.p2 := by
    rw [← hp1, S.C.comp_assoc, Q.comm, ← S.C.comp_assoc]
  have hd1q : S.C.comp H.d1 Q.p1 = S.C.comp H.d1 Q.p2 := by
    rw [← hp2, S.C.comp_assoc, Q.comm, ← S.C.comp_assoc]
  let u0 : S.C.Hom Q.P H.U1 := S.C.comp H.s0 (S.C.comp H.d0 Q.p1)
  have hu01 : S.C.comp H.d0 u0 = S.C.comp H.d0 Q.p1 := by
    dsimp only [u0]; rw [← S.C.comp_assoc, H.d0_s0, S.C.id_comp]
  have hu20 : S.C.comp H.d0 Q.p2 = S.C.comp H.d1 u0 := by
    dsimp only [u0]; rw [← S.C.comp_assoc, H.d1_s0, S.C.id_comp, hd0q]
  rcases H.level2 u0 Q.p1 Q.p2 hu01 hd1q hu20 with ⟨W, w, h, hw, hδ0, hδ1, hδ2⟩
  let uPhi : (G.val H.U1).Hom ((G.res p).obj ((G.res P.p2).obj a.obj))
      ((G.res p).obj ((G.res P.p1).obj a.obj)) :=
    (G.val H.U1).castHom
      ((G.res_comp_obj p P.p2 a.obj).symm.trans (congrArg (fun k => (G.res k).obj a.obj) hp2)).symm
      ((G.res_comp_obj p P.p1 a.obj).symm.trans (congrArg (fun k => (G.res k).obj a.obj) hp1)).symm
      a.phi
  have hQeq : (G.val Q.P).castHom
      ((G.res_comp_obj Q.p1 p _).symm.trans ((congrArg (fun k => (G.res k).obj _) Q.comm).trans (G.res_comp_obj Q.p2 p _)))
      ((G.res_comp_obj Q.p1 p _).symm.trans ((congrArg (fun k => (G.res k).obj _) Q.comm).trans (G.res_comp_obj Q.p2 p _)))
      ((G.res Q.p1).map uPhi) = (G.res Q.p2).map uPhi := by
    apply cover_faithful hStack hw
    rw [map_castHom]
    have hcocW := congrArg (G.res h).map a.cocycle
    rw [map_castHom, (G.res h).map_comp, map_castHom] at hcocW
    have hs0 := s0_phi_eq_id hStack a
    have h0id : (G.val W).castHom
        ((G.res_comp_obj h H.δ0 _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hδ0).trans
            ((G.res_comp_obj w u0 _).trans
              (congrArg (G.res w).obj
                ((G.res_comp_obj (S.C.comp H.d0 Q.p1) H.s0 _).trans
                  (congrArg (G.res (S.C.comp H.d0 Q.p1)).obj
                    ((G.res_comp_obj H.s0 H.d1 a.obj).symm.trans
                      ((congrArg (fun k => (G.res k).obj a.obj) H.d1_s0).trans (G.res_id_obj a.obj)))))))))
        ((G.res_comp_obj h H.δ0 _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hδ0).trans
            ((G.res_comp_obj w u0 _).trans
              (congrArg (G.res w).obj
                ((G.res_comp_obj (S.C.comp H.d0 Q.p1) H.s0 _).trans
                  (congrArg (G.res (S.C.comp H.d0 Q.p1)).obj
                    ((G.res_comp_obj H.s0 H.d0 a.obj).symm.trans
                      ((congrArg (fun k => (G.res k).obj a.obj) H.d0_s0).trans (G.res_id_obj a.obj)))))))))
        ((G.res h).map ((G.res H.δ0).map a.phi)) =
      (G.val W).id ((G.res w).obj ((G.res (S.C.comp H.d0 Q.p1)).obj a.obj)) := by
      have hp0 := res_pair_map G hδ0 a.phi
        ((G.res_comp_obj h H.δ0 _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ0).trans (G.res_comp_obj w u0 _)))
        ((G.res_comp_obj h H.δ0 _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ0).trans (G.res_comp_obj w u0 _)))
      have hsub := congrArg (G.res (S.C.comp H.d0 Q.p1)).map hs0
      rw [map_castHom, (G.res (S.C.comp H.d0 Q.p1)).map_id] at hsub
      have hsub2 := congrArg (G.res w).map hsub
      rw [map_castHom, (G.res w).map_id] at hsub2
      rw [← hsub2]
      have hcompu : (G.res u0).map a.phi =
          (G.val Q.P).castHom (G.res_comp_obj (S.C.comp H.d0 Q.p1) H.s0 _).symm
            (G.res_comp_obj (S.C.comp H.d0 Q.p1) H.s0 _).symm
            ((G.res (S.C.comp H.d0 Q.p1)).map ((G.res H.s0).map a.phi)) := by
        dsimp only [u0]
        rw [← G.res_comp_map (S.C.comp H.d0 Q.p1) H.s0 a.phi, castHom_castHom, castHom_rfl]
      have hcompuW := congrArg (G.res w).map hcompu
      rw [map_castHom, ← hp0] at hcompuW
      rw [castHom_eq_iff, castHom_castHom] at hcompuW
      rw [hcompuW, castHom_castHom]
    have hq1_pull : (G.val W).castHom
        ((G.res_comp_obj h H.δ1 _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hδ1).trans
            ((G.res_comp_obj w Q.p1 _).trans
              (congrArg (G.res w).obj (congrArg (G.res Q.p1).obj
                ((G.res_comp_obj p P.p2 a.obj).symm.trans (congrArg (fun k => (G.res k).obj a.obj) hp2)).symm)))))
        ((G.res_comp_obj h H.δ1 _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hδ1).trans
            ((G.res_comp_obj w Q.p1 _).trans
              (congrArg (G.res w).obj (congrArg (G.res Q.p1).obj
                ((G.res_comp_obj p P.p1 a.obj).symm.trans (congrArg (fun k => (G.res k).obj a.obj) hp1)).symm)))))
        ((G.res h).map ((G.res H.δ1).map a.phi)) =
      (G.res w).map ((G.res Q.p1).map uPhi) := by
      have hp1m := res_pair_map G hδ1 a.phi
        ((G.res_comp_obj h H.δ1 _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ1).trans (G.res_comp_obj w Q.p1 _)))
        ((G.res_comp_obj h H.δ1 _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ1).trans (G.res_comp_obj w Q.p1 _)))
      dsimp only [uPhi]
      rw [map_castHom, map_castHom, ← hp1m, castHom_castHom]
    have hq2_pull : (G.val W).castHom
        ((G.res_comp_obj h H.δ2 _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hδ2).trans
            ((G.res_comp_obj w Q.p2 _).trans
              (congrArg (G.res w).obj (congrArg (G.res Q.p2).obj
                ((G.res_comp_obj p P.p2 a.obj).symm.trans (congrArg (fun k => (G.res k).obj a.obj) hp2)).symm)))))
        ((G.res_comp_obj h H.δ2 _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hδ2).trans
            ((G.res_comp_obj w Q.p2 _).trans
              (congrArg (G.res w).obj (congrArg (G.res Q.p2).obj
                ((G.res_comp_obj p P.p1 a.obj).symm.trans (congrArg (fun k => (G.res k).obj a.obj) hp1)).symm)))))
        ((G.res h).map ((G.res H.δ2).map a.phi)) =
      (G.res w).map ((G.res Q.p2).map uPhi) := by
      have hp2m := res_pair_map G hδ2 a.phi
        ((G.res_comp_obj h H.δ2 _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ2).trans (G.res_comp_obj w Q.p2 _)))
        ((G.res_comp_obj h H.δ2 _).symm.trans ((congrArg (fun k => (G.res k).obj _) hδ2).trans (G.res_comp_obj w Q.p2 _)))
      dsimp only [uPhi]
      rw [map_castHom, map_castHom, ← hp2m, castHom_castHom]
    have hW1 : (G.res h).obj ((G.res H.δ2).obj ((G.res H.d1).obj a.obj)) =
        (G.res w).obj ((G.res Q.p2).obj ((G.res p).obj ((G.res P.p2).obj a.obj))) := by
      rw [← G.res_comp_obj h H.δ2, hδ2, G.res_comp_obj w Q.p2, ← G.res_comp_obj p P.p2, hp2]
    have hW0 : (G.res h).obj ((G.res H.δ0).obj ((G.res H.d0).obj a.obj)) =
        (G.res w).obj ((G.res Q.p2).obj ((G.res p).obj ((G.res P.p1).obj a.obj))) := by
      have hm : S.C.comp H.d0 (S.C.comp H.δ0 h) = S.C.comp (S.C.comp H.d0 Q.p2) w := by
        rw [hδ0, ← S.C.comp_assoc H.d0 u0 w]
        dsimp only [u0]
        rw [← S.C.comp_assoc H.d0 H.s0 (S.C.comp H.d0 Q.p1), H.d0_s0, S.C.id_comp, hd0q]
      rw [← G.res_comp_obj h H.δ0, ← G.res_comp_obj (S.C.comp H.δ0 h) H.d0, hm,
        G.res_comp_obj w (S.C.comp H.d0 Q.p2), G.res_comp_obj Q.p2 H.d0, ← G.res_comp_obj p P.p1, hp1]
    have hWm : (G.res h).obj ((G.res H.δ0).obj ((G.res H.d1).obj a.obj)) =
        (G.res w).obj ((G.res Q.p2).obj ((G.res p).obj ((G.res P.p1).obj a.obj))) := by
      have hm : S.C.comp H.d1 (S.C.comp H.δ0 h) = S.C.comp (S.C.comp H.d0 Q.p2) w := by
        rw [hδ0, ← S.C.comp_assoc H.d1 u0 w]
        dsimp only [u0]
        rw [← S.C.comp_assoc H.d1 H.s0 (S.C.comp H.d0 Q.p1), H.d1_s0, S.C.id_comp, hd0q]
      rw [← G.res_comp_obj h H.δ0, ← G.res_comp_obj (S.C.comp H.δ0 h) H.d1, hm,
        G.res_comp_obj w (S.C.comp H.d0 Q.p2), G.res_comp_obj Q.p2 H.d0, ← G.res_comp_obj p P.p1, hp1]
    have hmid : (G.res w).obj ((G.res (S.C.comp H.d0 Q.p1)).obj a.obj) =
        (G.res w).obj ((G.res Q.p2).obj ((G.res p).obj ((G.res P.p1).obj a.obj))) := by
      rw [hd0q, G.res_comp_obj Q.p2 H.d0, ← G.res_comp_obj p P.p1, hp1]
    have hstep := congrArg ((G.val W).castHom hW1 hW0) hcocW
    refine Eq.trans ?_ (hstep.trans ?_)
    · rw [← hq1_pull, castHom_castHom, castHom_castHom]
    · rw [castHom_comp (G.val W) hW1 hWm hW0, castHom_castHom, hq2_pull]
      have h0' : (G.val W).castHom hWm hW0 ((G.res h).map ((G.res H.δ0).map a.phi)) =
          (G.val W).id _ := by
        have hst := congrArg ((G.val W).castHom hmid hmid) h0id
        rw [castHom_castHom, castHom_id] at hst
        exact hst
      rw [h0', (G.val W).id_comp]
  rcases cover_descend_hom hStack H.pair_cover uPhi _ _ hQeq with ⟨phiBar, hphiBar⟩
  refine ⟨phiBar, ?_⟩
  rw [hphiBar]
  dsimp only [uPhi]
  rw [castHom_castHom, castHom_rfl]

/-- Step 3c–3d: Essential surjectivity of `hyperRestrict G H` for any hypercover `H`. -/
private lemma hyper_essSurj {S : PullbackSite} {G : GrpdPresheaf S.C}
    (hStack : IsCechStack S G) {X : S.C.Obj} (H : Hypercover S X)
    (a : HyperDescObj G H) :
    ∃ y : (G.val X).Obj, Nonempty ((HyperDesc G H).Hom ((hyperRestrict G H).obj y) a) := by
  let P := S.pb H.aug H.aug
  let p : S.C.Hom H.U1 P.P := P.lift H.d0 H.d1 H.aug_comm
  have hp1 : S.C.comp P.p1 p = H.d0 := P.lift_p1 H.d0 H.d1 H.aug_comm
  have hp2 : S.C.comp P.p2 p = H.d1 := P.lift_p2 H.d0 H.d1 H.aug_comm
  rcases phi_descends_to_pair hStack a with ⟨phiBar, hphiBar⟩
  let C := cechHypercover S H.aug H.aug_cover
  let dC0 : S.C.Hom C.U2 P.P := C.δ0
  let dC1 : S.C.Hom C.U2 P.P := C.δ1
  let dC2 : S.C.Hom C.U2 P.P := C.δ2
  -- Iterated pullback of the cover p : U1 → P along dC0, dC1, dC2
  let PB0 := S.pb p dC0
  let r0 : S.C.Hom PB0.P C.U2 := PB0.p2
  have hr0 : S.isCover r0 := S.base_change_cover p dC0 H.pair_cover
  let PB1 := S.pb p (S.C.comp dC1 r0)
  let r1 : S.C.Hom PB1.P PB0.P := PB1.p2
  have hr1 : S.isCover r1 := S.base_change_cover p (S.C.comp dC1 r0) H.pair_cover
  let PB2 := S.pb p (S.C.comp dC2 (S.C.comp r0 r1))
  let r2 : S.C.Hom PB2.P PB1.P := PB2.p2
  have hr2 : S.isCover r2 := S.base_change_cover p (S.C.comp dC2 (S.C.comp r0 r1)) H.pair_cover
  let r : S.C.Hom PB2.P C.U2 := S.C.comp r0 (S.C.comp r1 r2)
  have hr : S.isCover r := S.comp_cover (S.comp_cover hr2 hr1) hr0
  let u0 : S.C.Hom PB2.P H.U1 := S.C.comp PB0.p1 (S.C.comp r1 r2)
  let u1 : S.C.Hom PB2.P H.U1 := S.C.comp PB1.p1 r2
  let u2 : S.C.Hom PB2.P H.U1 := PB2.p1
  have hpu0 : S.C.comp p u0 = S.C.comp dC0 r :=
    (S.C.comp_assoc p PB0.p1 (S.C.comp r1 r2)).symm.trans
      ((congrArg (fun k => S.C.comp k (S.C.comp r1 r2)) PB0.comm).trans
        (S.C.comp_assoc dC0 r0 (S.C.comp r1 r2)))
  have hpu1 : S.C.comp p u1 = S.C.comp dC1 r :=
    (S.C.comp_assoc p PB1.p1 r2).symm.trans
      ((congrArg (fun k => S.C.comp k r2) PB1.comm).trans
        ((S.C.comp_assoc (S.C.comp dC1 r0) r1 r2).trans
          (S.C.comp_assoc dC1 r0 (S.C.comp r1 r2))))
  have hpu2 : S.C.comp p u2 = S.C.comp dC2 r :=
    PB2.comm.trans ((S.C.comp_assoc dC2 (S.C.comp r0 r1) r2).trans
      (congrArg (S.C.comp dC2) (S.C.comp_assoc r0 r1 r2)))
  have hu01 : S.C.comp H.d0 u0 = S.C.comp H.d0 u1 := by
    rw [← hp1, S.C.comp_assoc, hpu0, S.C.comp_assoc, hpu1]
    exact (S.C.comp_assoc P.p1 dC0 r).symm.trans
      ((congrArg (fun k => S.C.comp k r) C.face01).trans (S.C.comp_assoc P.p1 dC1 r))
  have hu12 : S.C.comp H.d1 u1 = S.C.comp H.d1 u2 := by
    rw [← hp2, S.C.comp_assoc, hpu1, S.C.comp_assoc, hpu2]
    exact (S.C.comp_assoc P.p2 dC1 r).symm.trans
      ((congrArg (fun k => S.C.comp k r) C.face12).trans (S.C.comp_assoc P.p2 dC2 r))
  have hu20 : S.C.comp H.d0 u2 = S.C.comp H.d1 u0 := by
    rw [← hp1, ← hp2, S.C.comp_assoc, hpu2, S.C.comp_assoc, hpu0]
    exact (S.C.comp_assoc P.p1 dC2 r).symm.trans
      ((congrArg (fun k => S.C.comp k r) C.face20).trans (S.C.comp_assoc P.p2 dC0 r))
  rcases H.level2 u0 u1 u2 hu01 hu12 hu20 with ⟨W, w, h, hw, hδ0, hδ1, hδ2⟩
  have hrw : S.isCover (S.C.comp r w) := S.comp_cover hw hr
  have hphiBar_cocycle :
      (G.val C.U2).castHom
        ((G.res_comp_obj C.δ1 C.d1 a.obj).symm.trans
          ((congrArg (fun k => (G.res k).obj a.obj) C.face12).trans (G.res_comp_obj C.δ2 C.d1 a.obj)))
        ((G.res_comp_obj C.δ1 C.d0 a.obj).symm.trans
          ((congrArg (fun k => (G.res k).obj a.obj) C.face01.symm).trans (G.res_comp_obj C.δ0 C.d0 a.obj)))
        ((G.res C.δ1).map phiBar) =
      (G.val C.U2).comp
        ((G.res C.δ0).map phiBar)
        ((G.val C.U2).castHom rfl
          ((G.res_comp_obj C.δ2 C.d0 a.obj).symm.trans
            ((congrArg (fun k => (G.res k).obj a.obj) C.face20).trans (G.res_comp_obj C.δ0 C.d1 a.obj)))
          ((G.res C.δ2).map phiBar)) := by
    apply cover_faithful hStack hrw
    refine (map_castHom (G.res (S.C.comp r w)) _ _ _).trans ?_
    refine Eq.trans ?_ ((G.res (S.C.comp r w)).map_comp _ _).symm
    refine Eq.trans ?_ (congrArg ((G.val W).comp _) (map_castHom (G.res (S.C.comp r w)) _ _ _).symm)
    have hpull_i : ∀ (δC : S.C.Hom C.U2 P.P) (δH : S.C.Hom H.U2 H.U1) (ui : S.C.Hom PB2.P H.U1),
        S.C.comp p ui = S.C.comp δC r →
        S.C.comp δH h = S.C.comp ui w →
        ∀ (h1 : (G.res h).obj ((G.res δH).obj ((G.res H.d1).obj a.obj)) =
            (G.res (S.C.comp r w)).obj ((G.res δC).obj ((G.res P.p2).obj a.obj)))
          (h0 : (G.res h).obj ((G.res δH).obj ((G.res H.d0).obj a.obj)) =
            (G.res (S.C.comp r w)).obj ((G.res δC).obj ((G.res P.p1).obj a.obj))),
        (G.val W).castHom h1 h0 ((G.res h).map ((G.res δH).map a.phi)) =
        (G.res (S.C.comp r w)).map ((G.res δC).map phiBar) := by
      intro δC δH ui hpui hδH h1 h0
      have hcomp_eq : S.C.comp p (S.C.comp δH h) = S.C.comp δC (S.C.comp r w) := by
        rw [hδH, ← S.C.comp_assoc, hpui, S.C.comp_assoc]
      have h1a := res_pair_map G hcomp_eq phiBar
        ((G.res_comp_obj (S.C.comp δH h) p _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hcomp_eq).trans (G.res_comp_obj (S.C.comp r w) δC _)))
        ((G.res_comp_obj (S.C.comp δH h) p _).symm.trans
          ((congrArg (fun k => (G.res k).obj _) hcomp_eq).trans (G.res_comp_obj (S.C.comp r w) δC _)))
      rw [← h1a]
      have h2a : (G.res (S.C.comp δH h)).map ((G.res p).map phiBar) =
          (G.val W).castHom (G.res_comp_obj h δH _).symm (G.res_comp_obj h δH _).symm
            ((G.res h).map ((G.res δH).map ((G.res p).map phiBar))) := by
        rw [← G.res_comp_map h δH ((G.res p).map phiBar), castHom_castHom, castHom_rfl]
      rw [h2a, castHom_castHom]
      have h3a := congrArg (G.res h).map (congrArg (G.res δH).map hphiBar)
      rw [map_castHom, map_castHom] at h3a
      rw [← h3a, castHom_castHom]
    have hcocW := congrArg (G.res h).map a.cocycle
    rw [map_castHom, (G.res h).map_comp, map_castHom] at hcocW
    have hW21 : (G.res h).obj ((G.res H.δ2).obj ((G.res H.d1).obj a.obj)) =
        (G.res (S.C.comp r w)).obj ((G.res dC2).obj ((G.res P.p2).obj a.obj)) := by
      have hm : S.C.comp H.d1 (S.C.comp H.δ2 h) = S.C.comp P.p2 (S.C.comp dC2 (S.C.comp r w)) := by
        rw [← hp2, hδ2, S.C.comp_assoc, ← S.C.comp_assoc p u2 w, hpu2, S.C.comp_assoc]
      rw [← G.res_comp_obj h H.δ2, ← G.res_comp_obj (S.C.comp H.δ2 h) H.d1, hm,
        G.res_comp_obj (S.C.comp dC2 (S.C.comp r w)) P.p2, G.res_comp_obj (S.C.comp r w) dC2]
    have hW00 : (G.res h).obj ((G.res H.δ0).obj ((G.res H.d0).obj a.obj)) =
        (G.res (S.C.comp r w)).obj ((G.res dC0).obj ((G.res P.p1).obj a.obj)) := by
      have hm : S.C.comp H.d0 (S.C.comp H.δ0 h) = S.C.comp P.p1 (S.C.comp dC0 (S.C.comp r w)) := by
        rw [← hp1, hδ0, S.C.comp_assoc, ← S.C.comp_assoc p u0 w, hpu0, S.C.comp_assoc]
      rw [← G.res_comp_obj h H.δ0, ← G.res_comp_obj (S.C.comp H.δ0 h) H.d0, hm,
        G.res_comp_obj (S.C.comp dC0 (S.C.comp r w)) P.p1, G.res_comp_obj (S.C.comp r w) dC0]
    have hW01 : (G.res h).obj ((G.res H.δ0).obj ((G.res H.d1).obj a.obj)) =
        (G.res (S.C.comp r w)).obj ((G.res dC0).obj ((G.res P.p2).obj a.obj)) := by
      have hm : S.C.comp H.d1 (S.C.comp H.δ0 h) = S.C.comp P.p2 (S.C.comp dC0 (S.C.comp r w)) := by
        rw [← hp2, hδ0, S.C.comp_assoc, ← S.C.comp_assoc p u0 w, hpu0, S.C.comp_assoc]
      rw [← G.res_comp_obj h H.δ0, ← G.res_comp_obj (S.C.comp H.δ0 h) H.d1, hm,
        G.res_comp_obj (S.C.comp dC0 (S.C.comp r w)) P.p2, G.res_comp_obj (S.C.comp r w) dC0]
    have hW11 : (G.res h).obj ((G.res H.δ1).obj ((G.res H.d1).obj a.obj)) =
        (G.res (S.C.comp r w)).obj ((G.res dC1).obj ((G.res P.p2).obj a.obj)) := by
      have hm : S.C.comp H.d1 (S.C.comp H.δ1 h) = S.C.comp P.p2 (S.C.comp dC1 (S.C.comp r w)) := by
        rw [← hp2, hδ1, S.C.comp_assoc, ← S.C.comp_assoc p u1 w, hpu1, S.C.comp_assoc]
      rw [← G.res_comp_obj h H.δ1, ← G.res_comp_obj (S.C.comp H.δ1 h) H.d1, hm,
        G.res_comp_obj (S.C.comp dC1 (S.C.comp r w)) P.p2, G.res_comp_obj (S.C.comp r w) dC1]
    have hW10 : (G.res h).obj ((G.res H.δ1).obj ((G.res H.d0).obj a.obj)) =
        (G.res (S.C.comp r w)).obj ((G.res dC1).obj ((G.res P.p1).obj a.obj)) := by
      have hm : S.C.comp H.d0 (S.C.comp H.δ1 h) = S.C.comp P.p1 (S.C.comp dC1 (S.C.comp r w)) := by
        rw [← hp1, hδ1, S.C.comp_assoc, ← S.C.comp_assoc p u1 w, hpu1, S.C.comp_assoc]
      rw [← G.res_comp_obj h H.δ1, ← G.res_comp_obj (S.C.comp H.δ1 h) H.d0, hm,
        G.res_comp_obj (S.C.comp dC1 (S.C.comp r w)) P.p1, G.res_comp_obj (S.C.comp r w) dC1]
    have hW20 : (G.res h).obj ((G.res H.δ2).obj ((G.res H.d0).obj a.obj)) =
        (G.res (S.C.comp r w)).obj ((G.res dC2).obj ((G.res P.p1).obj a.obj)) := by
      have hm : S.C.comp H.d0 (S.C.comp H.δ2 h) = S.C.comp P.p1 (S.C.comp dC2 (S.C.comp r w)) := by
        rw [← hp1, hδ2, S.C.comp_assoc, ← S.C.comp_assoc p u2 w, hpu2, S.C.comp_assoc]
      rw [← G.res_comp_obj h H.δ2, ← G.res_comp_obj (S.C.comp H.δ2 h) H.d0, hm,
        G.res_comp_obj (S.C.comp dC2 (S.C.comp r w)) P.p1, G.res_comp_obj (S.C.comp r w) dC2]
    have hstep := congrArg ((G.val W).castHom hW21 hW00) hcocW
    refine Eq.trans ?_ (hstep.trans ?_)
    · refine (congrArg ((G.val W).castHom _ _) (hpull_i dC1 H.δ1 u1 hpu1 hδ1 hW11 hW10).symm).trans ?_
      exact (castHom_castHom (G.val W) _ _ _ _ _).trans (castHom_castHom (G.val W) _ _ _ _ _).symm
    · refine (castHom_comp (G.val W) hW21 hW01 hW00 _ _).trans ?_
      refine (congrArg (fun k => (G.val W).comp k _) (hpull_i dC0 H.δ0 u0 hpu0 hδ0 hW01 hW00)).trans ?_
      refine congrArg ((G.val W).comp _) ?_
      exact (castHom_castHom (G.val W) _ _ _ _ _).trans
        ((castHom_castHom (G.val W) _ _ _ _ _).symm.trans
          (congrArg ((G.val W).castHom _ _) (hpull_i dC2 H.δ2 u2 hpu2 hδ2 hW21 hW20)))
  let aCech : HyperDescObj G C := ⟨a.obj, phiBar, hphiBar_cocycle⟩
  rcases (hStack H.aug H.aug_cover).2.2 aCech with ⟨y, ⟨u⟩⟩
  refine ⟨y, ⟨⟨u.mor, ?_⟩⟩⟩
  have hu : (G.val H.U1).comp ((G.res p).map ((G.res P.p1).map u.mor))
        ((G.res p).map ((hyperRestrict G C).obj y).phi) =
      (G.val H.U1).comp ((G.res p).map phiBar) ((G.res p).map ((G.res P.p2).map u.mor)) :=
    ((G.res p).map_comp _ _).symm.trans ((congrArg (G.res p).map u.compat).trans ((G.res p).map_comp _ _))
  have h1 : (G.res p).map ((G.res P.p1).map u.mor) =
      (G.val H.U1).castHom
        ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1)).symm
        ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1)).symm
        ((G.res H.d0).map u.mor) := by
    rw [← G.res_comp_map p P.p1 u.mor, ← res_eq_map G hp1 u.mor, castHom_castHom]
  have h2 : (G.res p).map ((G.res P.p2).map u.mor) =
      (G.val H.U1).castHom
        ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2)).symm
        ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2)).symm
        ((G.res H.d1).map u.mor) := by
    rw [← G.res_comp_map p P.p2 u.mor, ← res_eq_map G hp2 u.mor, castHom_castHom]
  have hid : (G.val H.U1).castHom
      ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2))
      ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1))
      ((G.res p).map ((hyperRestrict G C).obj y).phi) =
      ((hyperRestrict G H).obj y).phi := by
    dsimp only [hyperRestrict]
    refine (congrArg _ (map_castHom (G.res p) _ _ _)).trans ?_
    refine (castHom_castHom (G.val H.U1) _ _ _ _ _).trans ?_
    refine (congrArg _ ((G.res p).map_id _)).trans ?_
    have htrId : ∀ {a0 a1 b1 : (G.val H.U1).Obj} (ha : a0 = a1) (hb : a0 = b1) (h0 : a1 = b1),
        (G.val H.U1).castHom ha hb ((G.val H.U1).id a0) =
        (G.val H.U1).castHom rfl h0 ((G.val H.U1).id a1) := by
      intro a0 a1 b1 ha hb h0; subst ha; subst hb; rfl
    exact htrId _ _ _
  have hL : (G.val H.U1).castHom
      ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2))
      ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1))
      ((G.val H.U1).comp ((G.res p).map ((G.res P.p1).map u.mor))
        ((G.res p).map ((hyperRestrict G C).obj y).phi)) =
      (G.val H.U1).comp ((G.res H.d0).map u.mor) ((hyperRestrict G H).obj y).phi := by
    refine (castHom_comp (G.val H.U1) _
      ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1)) _ _ _).trans ?_
    rw [h1, castHom_castHom, castHom_rfl, hid]
    rfl
  have hR : (G.val H.U1).castHom
      ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2))
      ((G.res_comp_obj p P.p1 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp1))
      ((G.val H.U1).comp ((G.res p).map phiBar) ((G.res p).map ((G.res P.p2).map u.mor))) =
      (G.val H.U1).comp a.phi ((G.res H.d1).map u.mor) := by
    refine (castHom_comp (G.val H.U1) _
      ((G.res_comp_obj p P.p2 _).symm.trans (congrArg (fun k => (G.res k).obj _) hp2)) _ _ _).trans ?_
    rw [h2, castHom_castHom, castHom_rfl, hphiBar]
  exact hL.symm.trans ((congrArg ((G.val H.U1).castHom _ _) hu).trans hR)

private theorem cech_iff_hyper (S : PullbackSite) (G : GrpdPresheaf S.C) :
    IsCechStack S G ↔ IsHyperStack S G :=
  ⟨fun hStack _ H => ⟨hyper_faithful hStack H, hyper_full hStack H, hyper_essSurj hStack H⟩,
   fun hHyper _ _ f hf => hHyper (cechHypercover S f hf)⟩

/-! ### Section 4: 2-Coskeletality of Groupoid Nerves -/

private lemma nerve3_ext (G : Grpd) {s t : Nerve3 G}
    (h0 : (nerve3 G).d30 s = (nerve3 G).d30 t)
    (h1 : (nerve3 G).d31 s = (nerve3 G).d31 t)
    (h2 : (nerve3 G).d32 s = (nerve3 G).d32 t)
    (h3 : (nerve3 G).d33 s = (nerve3 G).d33 t) : s = t := by
  cases s; cases t
  simp only [nerve3, Nerve2.mk.injEq] at h0 h1 h2 h3
  rcases h0 with ⟨hv1, hv2, hv3, he12, he23, he13⟩
  rcases h1 with ⟨hv0, _, _, he02, _, he03⟩
  rcases h2 with ⟨_, _, _, he01, _, _⟩
  subst hv0; subst hv1; subst hv2; subst hv3
  simp only [heq_eq_eq] at he01 he12 he23 he02 he13 he03
  subst he01; subst he12; subst he23; subst he02; subst he13; subst he03
  rfl

private theorem nerve3_is2Coskeletal3 (G : Grpd) : Is2Coskeletal3 (nerve3 G) := by
  intro b
  rcases b with ⟨f0, f1, f2, f3, c01, c02, c03, c12, c13, c23⟩
  rcases f0 with ⟨a1, a2, a3, g12, g23, g13, h123⟩
  rcases f1 with ⟨b0, b2, b3, h02, h23, h03, h023⟩
  rcases f2 with ⟨c0, c1, c3, k01, k13, k03, h013⟩
  rcases f3 with ⟨d0, d1, d2, m01, m12, m02, h012⟩
  simp only [nerve3, Nerve1.mk.injEq] at c01 c02 c03 c12 c13 c23
  rcases c01 with ⟨h2b, h3b, he23⟩
  rcases c02 with ⟨h1c, h3c, he13⟩
  rcases c03 with ⟨h1d, h2d, he12⟩
  rcases c12 with ⟨h0c, _, he03⟩
  rcases c13 with ⟨h0d, _, he02⟩
  rcases c23 with ⟨_, _, he01⟩
  subst h2b; subst h3b; subst h1c; subst h3c; subst h1d; subst h2d; subst h0c; subst h0d
  simp only [heq_eq_eq] at he23 he13 he12 he03 he02 he01
  subst he23; subst he13; subst he12; subst he03; subst he02; subst he01
  let s : Nerve3 G := ⟨b0, a1, a2, a3, k01, g12, g23, h02, g13, h03, h012, h123, h023, h013⟩
  refine ⟨s, ⟨rfl, rfl, rfl, rfl⟩, fun s' hs0 hs1 hs2 hs3 => nerve3_ext G hs0 hs1 hs2 hs3⟩

/-! ### Section 5: Failure of 2-Coskeletality in General Simplicial Sets -/

private theorem sphere2Bdry_not_2Coskeletal3 : ¬ Is2Coskeletal3 sphere2Bdry := by
  intro hcosk
  let b : Bdry3 sphere2Bdry :=
    { f0 := ⟨(⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), ⟨by decide, by decide⟩⟩
      f1 := ⟨(⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), ⟨by decide, by decide⟩⟩
      f2 := ⟨(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), ⟨by decide, by decide⟩⟩
      f3 := ⟨(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), ⟨by decide, by decide⟩⟩
      c01 := rfl
      c02 := rfl
      c03 := rfl
      c12 := rfl
      c13 := rfl
      c23 := rfl }
  rcases hcosk b with ⟨s, _, _⟩
  exact Empty.elim s

/-! ### Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_135150.main :=
  ⟨cech_iff_hyper, nerve3_is2Coskeletal3, sphere2Bdry_not_2Coskeletal3⟩
