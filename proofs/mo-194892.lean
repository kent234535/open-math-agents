import OMAStatements.S_mo_194892

/-!
# Proof of MathOverflow 194892: A morphism of elliptic schemes that preserves the identity is a homomorphism

We prove `OMA.S_mo_194892.main` completely constructively (zero `Classical.choice`, axioms
`[propext, Quot.sound]`):
1. Categorical product utilities and $T$-point group algebra (`gmul`, `gone`, `ginv`) for any
   `SGroupScheme C`.
2. Affine factorization from `HasTrivialPushforward` + `IsAffine`, and the full proof of the
   Rigidity Lemma (Mumford GIT, Proposition 6.1) over an arbitrary base scheme $S$ using properness,
   affine open coverings, schematic density on flat geometrically-integral families, separatedness,
   and Zariski locality.
3. Application of the Rigidity Lemma to $\varphi(x, y) = f(x + y) - f(y) - f(x)$ yielding that $f$
   is a homomorphism of $S$-group schemes, preserves inversion, and commutes with translations.
4. Non-circular derivation of the scheme-theoretic fiber equality $f^{-1}(f(P)) = P + f^{-1}(0)$
   and the Katz–Mazur p. 80 Cartier divisor ideal-sheaf identity
   $f^*(I(f(P))) = I(P + f^{-1}(0))$.
-/

namespace OMA.P_mo_194892

open OMA.S_mo_194892

universe u

/-! ## Section 1: Categorical, Product, and RingMap Helpers -/

private theorem toBase_comp (C : SSchemeCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.toBase Y) f = C.toBase X :=
  C.toBase_unique _ _

private theorem toBase_base (C : SSchemeCat.{u}) :
    C.toBase C.base = C.id C.base :=
  C.toBase_unique _ _

private theorem comp_pair (C : SSchemeCat.{u}) {W T X Y : C.Obj}
    (f : C.Hom T X) (g : C.Hom T Y) (h : C.Hom W T) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  apply C.pair_unique
  · rw [← C.comp_assoc, C.fst_pair, C.fst_pair]
  · rw [← C.comp_assoc, C.snd_pair, C.snd_pair]

private theorem prodMap_pair (C : SSchemeCat.{u}) {T X₁ X₂ Y₁ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (a : C.Hom T X₁) (b : C.Hom T X₂) :
    C.comp (prodMap C f g) (C.pair a b) = C.pair (C.comp f a) (C.comp g b) := by
  unfold prodMap
  rw [comp_pair, C.comp_assoc, C.fst_pair, C.comp_assoc, C.snd_pair]

private theorem fst_prodMap (C : SSchemeCat.{u}) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.comp (C.fst Y₁ Y₂) (prodMap C f g) = C.comp f (C.fst X₁ X₂) :=
  C.fst_pair _ _

private theorem snd_prodMap (C : SSchemeCat.{u}) {X₁ X₂ Y₁ Y₂ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.comp (C.snd Y₁ Y₂) (prodMap C f g) = C.comp g (C.snd X₁ X₂) :=
  C.snd_pair _ _

private theorem ringMap_ext {R S : RingData.{u}} {f g : RingMap R S}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private theorem ringMap_comp_assoc {R S T U : RingData.{u}}
    (h : RingMap T U) (g : RingMap S T) (f : RingMap R S) :
    RingMap.comp (RingMap.comp h g) f = RingMap.comp h (RingMap.comp g f) :=
  ringMap_ext (fun _ => rfl)

private theorem ringMap_id_comp {R S : RingData.{u}} (f : RingMap R S) :
    RingMap.comp (RingMap.id S) f = f :=
  ringMap_ext (fun _ => rfl)

/-! ## Section 2: $T$-Point Group Algebra for `SGroupScheme` -/

private def gmul {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a b : C.Hom T G.carrier) : C.Hom T G.carrier :=
  C.comp G.mul (C.pair a b)

private def gone {C : SSchemeCat.{u}} (G : SGroupScheme C) (T : C.Obj) :
    C.Hom T G.carrier :=
  C.comp G.one (C.toBase T)

private def ginv {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a : C.Hom T G.carrier) : C.Hom T G.carrier :=
  C.comp G.inv a

private theorem comp_gmul {C : SSchemeCat.{u}} (G : SGroupScheme C) {W T : C.Obj}
    (a b : C.Hom T G.carrier) (h : C.Hom W T) :
    C.comp (gmul G a b) h = gmul G (C.comp a h) (C.comp b h) := by
  unfold gmul
  rw [C.comp_assoc, comp_pair]

private theorem comp_gone {C : SSchemeCat.{u}} (G : SGroupScheme C) {W T : C.Obj}
    (h : C.Hom W T) :
    C.comp (gone G T) h = gone G W := by
  unfold gone
  rw [C.comp_assoc, toBase_comp]

private theorem comp_ginv {C : SSchemeCat.{u}} (G : SGroupScheme C) {W T : C.Obj}
    (a : C.Hom T G.carrier) (h : C.Hom W T) :
    C.comp (ginv G a) h = ginv G (C.comp a h) := by
  unfold ginv
  rw [C.comp_assoc]

private theorem gmul_assoc {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a b c : C.Hom T G.carrier) :
    gmul G (gmul G a b) c = gmul G a (gmul G b c) := by
  have h := congrArg (fun k => C.comp k (C.pair (C.pair a b) c)) G.mul_assoc
  rw [C.comp_assoc, prodMap_pair, C.id_comp] at h
  rw [C.comp_assoc, comp_pair, C.comp_assoc, C.fst_pair, C.fst_pair] at h
  rw [C.comp_assoc, comp_pair, C.comp_assoc, C.fst_pair, C.snd_pair, C.snd_pair] at h
  exact h

private theorem gone_mul {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a : C.Hom T G.carrier) :
    gmul G (gone G T) a = a := by
  have h := congrArg (fun k => C.comp k a) G.one_mul
  rw [C.comp_assoc, comp_pair, C.comp_assoc, toBase_comp, C.id_comp] at h
  exact h

private theorem gmul_one {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a : C.Hom T G.carrier) :
    gmul G a (gone G T) = a := by
  have h := congrArg (fun k => C.comp k a) G.mul_one
  rw [C.comp_assoc, comp_pair, C.id_comp, C.comp_assoc, toBase_comp] at h
  exact h

private theorem gmul_left_inv {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a : C.Hom T G.carrier) :
    gmul G (ginv G a) a = gone G T := by
  have h := congrArg (fun k => C.comp k a) G.mul_left_inv
  rw [C.comp_assoc, comp_pair, C.id_comp, C.comp_assoc, toBase_comp] at h
  exact h

private theorem gmul_right_inv {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    (a : C.Hom T G.carrier) :
    gmul G a (ginv G a) = gone G T := by
  have h := congrArg (fun k => C.comp k a) G.mul_right_inv
  rw [C.comp_assoc, comp_pair, C.id_comp, C.comp_assoc, toBase_comp] at h
  exact h

private theorem ginv_one {C : SSchemeCat.{u}} (G : SGroupScheme C) (T : C.Obj) :
    ginv G (gone G T) = gone G T := by
  have h1 := gmul_one G (ginv G (gone G T))
  have h2 := gmul_left_inv G (gone G T)
  exact Eq.trans h1.symm h2

private theorem gmul_eq_one_imp {C : SSchemeCat.{u}} (G : SGroupScheme C) {T : C.Obj}
    {a b c : C.Hom T G.carrier}
    (h : gmul G (gmul G a (ginv G b)) (ginv G c) = gone G T) :
    a = gmul G c b := by
  have h1 : gmul G a (ginv G b) = c := by
    calc gmul G a (ginv G b)
      _ = gmul G (gmul G a (ginv G b)) (gone G T) := (gmul_one G _).symm
      _ = gmul G (gmul G a (ginv G b)) (gmul G (ginv G c) c) := by rw [gmul_left_inv]
      _ = gmul G (gmul G (gmul G a (ginv G b)) (ginv G c)) c := (gmul_assoc G _ _ _).symm
      _ = gmul G (gone G T) c := by rw [h]
      _ = c := gone_mul G c
  calc a
    _ = gmul G a (gone G T) := (gmul_one G a).symm
    _ = gmul G a (gmul G (ginv G b) b) := by rw [gmul_left_inv]
    _ = gmul G (gmul G a (ginv G b)) b := (gmul_assoc G _ _ _).symm
    _ = gmul G c b := by rw [h1]

private theorem ghom_gmul {C : SSchemeCat.{u}} {G₁ G₂ : SGroupScheme C}
    {f : C.Hom G₁.carrier G₂.carrier} (hf : IsGroupHom C G₁ G₂ f)
    {T : C.Obj} (a b : C.Hom T G₁.carrier) :
    C.comp f (gmul G₁ a b) = gmul G₂ (C.comp f a) (C.comp f b) := by
  unfold gmul
  rw [← C.comp_assoc, hf, C.comp_assoc, prodMap_pair]

private theorem ghom_inv {C : SSchemeCat.{u}} {G₁ G₂ : SGroupScheme C}
    {f : C.Hom G₁.carrier G₂.carrier}
    (hf_one : C.comp f G₁.one = G₂.one) (hf_hom : IsGroupHom C G₁ G₂ f) :
    C.comp f G₁.inv = C.comp G₂.inv f := by
  have h1 : gmul G₂ f (C.comp f G₁.inv) = gone G₂ G₁.carrier := by
    have hmul := ghom_gmul hf_hom (C.id G₁.carrier) G₁.inv
    rw [C.comp_id] at hmul
    rw [← hmul]
    have hri : gmul G₁ (C.id G₁.carrier) G₁.inv = gone G₁ G₁.carrier := G₁.mul_right_inv
    rw [hri]
    unfold gone
    rw [← C.comp_assoc, hf_one]
  calc C.comp f G₁.inv
    _ = gmul G₂ (gone G₂ G₁.carrier) (C.comp f G₁.inv) := (gone_mul G₂ _).symm
    _ = gmul G₂ (gmul G₂ (ginv G₂ f) f) (C.comp f G₁.inv) := by rw [gmul_left_inv]
    _ = gmul G₂ (ginv G₂ f) (gmul G₂ f (C.comp f G₁.inv)) := gmul_assoc G₂ _ _ _
    _ = gmul G₂ (ginv G₂ f) (gone G₂ G₁.carrier) := by rw [h1]
    _ = ginv G₂ f := gmul_one G₂ _

private theorem ghom_translate {C : SSchemeCat.{u}} {G₁ G₂ : SGroupScheme C}
    {f : C.Hom G₁.carrier G₂.carrier} (hf_hom : IsGroupHom C G₁ G₂ f)
    (P : C.Hom C.base G₁.carrier) :
    C.comp f (translate C G₁ P) = C.comp (translate C G₂ (C.comp f P)) f := by
  unfold translate
  rw [← C.comp_assoc, hf_hom, C.comp_assoc, prodMap_pair, C.comp_id]
  rw [C.comp_assoc, comp_pair, C.comp_assoc, toBase_comp, C.id_comp, C.comp_assoc]

/-! ## Section 3: Affine Factorization and the Rigidity Lemma over Arbitrary Base $S$ -/

private theorem affine_factor_snd {C : SSchemeCat.{u}} {X V U : C.Obj}
    (hX_push : HasTrivialPushforward C X) (hU_aff : C.IsAffine U)
    (h : C.Hom (C.prod X V) U) :
    ∃ k : C.Hom V U, C.comp k (C.snd X V) = h := by
  rcases hX_push V with ⟨ψ, _, hψ_right⟩
  let r : RingMap (C.globalSec U) (C.globalSec V) := RingMap.comp ψ (C.pullSec h)
  rcases C.affine_spec hU_aff V r with ⟨k, hk_pull, _⟩
  refine ⟨k, ?_⟩
  have hk_snd : C.pullSec (C.comp k (C.snd X V)) = C.pullSec h := by
    rw [C.pullSec_comp, hk_pull]
    dsimp only [r]
    rw [← ringMap_comp_assoc, hψ_right, ringMap_id_comp]
  rcases C.affine_spec hU_aff (C.prod X V) (C.pullSec h) with ⟨h₀, _, hh₀_uniq⟩
  exact Eq.trans (hh₀_uniq (C.comp k (C.snd X V)) hk_snd) (hh₀_uniq h rfl).symm

/-- **Rigidity Lemma (Mumford GIT, Proposition 6.1) over an arbitrary base scheme $S$:**
    Let $X, Y, Z$ be $S$-schemes with $X \to S$ proper, flat with geometrically integral fibers,
    and $p_* \mathcal{O}_X = \mathcal{O}_S$ universally, $Y \to S$ flat with geometrically integral
    fibers, and $Z \to S$ separated, with sections $x_0, y_0, z_0$. If $\varphi : X \times_S Y \to Z$
    is constant ($= z_0$) on $X \times_S \{y_0\}$, then $\varphi$ factors through
    $\mathrm{pr}_2 : X \times_S Y \to Y$ via $g(y) := \varphi(x_0, y)$. -/
private theorem rigidity_lemma {C : SSchemeCat.{u}} {X Y Z : C.Obj}
    (hX_prop : IsProper C X)
    (hX_push : HasTrivialPushforward C X)
    (hX_fgi : C.IsFlatGeomIntegral X)
    (hY_fgi : C.IsFlatGeomIntegral Y)
    (hZ_sep : C.IsSeparated Z)
    (x₀ : C.Hom C.base X) (y₀ : C.Hom C.base Y) (z₀ : C.Hom C.base Z)
    (φ : C.Hom (C.prod X Y) Z)
    (h_const_fiber :
      C.comp φ (C.pair (C.id X) (C.comp y₀ (C.toBase X))) = C.comp z₀ (C.toBase X)) :
    let g : C.Hom Y Z := C.comp φ (C.pair (C.comp x₀ (C.toBase Y)) (C.id Y))
    φ = C.comp g (C.snd X Y) := by
  intro g
  apply C.zariski_local
  intro p₀
  let s₀ : C.Pt C.base := C.mapPt (C.toBase (C.prod X Y)) p₀
  -- Step 1: Pick an affine open neighborhood U ⊆ Z of z₀(s₀).
  rcases C.exists_affine_open Z (C.mapPt z₀ s₀) with ⟨U, hU, hUz, hU_aff⟩
  let Uobj : C.Obj := C.openObj Z U hU
  let ιU : C.Hom Uobj Z := C.openIncl Z U hU
  -- Step 2: By properness of X → S, V := {y ∈ Y | φ(X × {y}) ⊆ U} is open in Y.
  let O : C.Pt (C.prod X Y) → Prop := fun p => U (C.mapPt φ p)
  have hO : C.IsOpen (C.prod X Y) O := C.isOpen_preimage φ hU
  let V : C.Pt Y → Prop := fun y => ∀ p : C.Pt (C.prod X Y), C.mapPt (C.snd X Y) p = y → O p
  have hV : C.IsOpen Y V := hX_prop Y O hO
  -- Step 3: Check y₀(s₀) ∈ V, using that φ is constantly z₀ on X × {y₀}.
  have hVy₀ : V (C.mapPt y₀ s₀) := by
    intro p hp
    have hp_eq : p = C.mapPt (C.pair (C.id X) (C.comp y₀ (C.toBase X))) (C.mapPt (C.fst X Y) p) :=
      C.prod_section_fiber y₀ p s₀ hp
    change U (C.mapPt φ p)
    rw [hp_eq, ← C.mapPt_comp, h_const_fiber, ← C.mapPt_comp, C.comp_assoc]
    have hto : C.comp (C.toBase X) (C.fst X Y) = C.comp (C.toBase Y) (C.snd X Y) :=
      C.toBase_unique _ _
    rw [hto, C.mapPt_comp, C.mapPt_comp, hp, ← C.mapPt_comp (C.toBase Y) y₀ s₀, toBase_comp, toBase_base, C.mapPt_id]
    exact hUz
  -- Step 4: Let W₀ := y₀⁻¹(V) ⊆ S (open neighborhood of s₀) and W := π⁻¹(W₀) ⊆ X × Y.
  let W₀ : C.Pt C.base → Prop := fun s => V (C.mapPt y₀ s)
  have hW₀ : C.IsOpen C.base W₀ := C.isOpen_preimage y₀ hV
  let W : C.Pt (C.prod X Y) → Prop := fun p => W₀ (C.mapPt (C.toBase (C.prod X Y)) p)
  have hW : C.IsOpen (C.prod X Y) W := C.isOpen_preimage (C.toBase (C.prod X Y)) hW₀
  refine ⟨W, hW, hVy₀, ?_⟩
  -- Step 5: By schematic density on the flat geometrically-integral family over W₀,
  -- it suffices to show φ and g ∘ pr₂ agree on OV := {p | pr₂(p) ∈ V ∧ p ∈ W}.
  apply C.flat_geom_integral_dense hX_fgi hY_fgi hZ_sep W₀ hW₀ V hV
  · intro s hs
    refine ⟨C.mapPt y₀ s, ?_, hs⟩
    rw [← C.mapPt_comp, toBase_comp, toBase_base, C.mapPt_id]
  -- Step 6: Prove φ and g ∘ pr₂ agree on X × V using IsAffine U and HasTrivialPushforward X.
  let Vobj : C.Obj := C.openObj Y V hV
  let ιV : C.Hom Vobj Y := C.openIncl Y V hV
  let h : C.Hom (C.prod X Vobj) Z := C.comp φ (prodMap C (C.id X) ιV)
  have hh_in_U : ∀ q : C.Pt (C.prod X Vobj), U (C.mapPt h q) := by
    intro q
    have hVmem : V (C.mapPt ιV (C.mapPt (C.snd X Vobj) q)) := C.openIncl_mem Y V hV _
    have hsnd : C.mapPt (C.snd X Y) (C.mapPt (prodMap C (C.id X) ιV) q) =
        C.mapPt ιV (C.mapPt (C.snd X Vobj) q) := by
      rw [← C.mapPt_comp, snd_prodMap, C.mapPt_comp]
    have hOmem := hVmem (C.mapPt (prodMap C (C.id X) ιV) q) hsnd
    change U (C.mapPt (C.comp φ (prodMap C (C.id X) ιV)) q)
    rw [C.mapPt_comp]
    exact hOmem
  rcases C.open_factor U hU h hh_in_U with ⟨hU', hhU'⟩
  rcases affine_factor_snd hX_push hU_aff hU' with ⟨k, hk⟩
  let gV : C.Hom Vobj Z := C.comp ιU k
  have hgV_eq : C.comp gV (C.snd X Vobj) = h := by
    dsimp only [gV]
    rw [C.comp_assoc, hk, hhU']
  -- Step 7: Evaluate at x = x₀ to identify gV = g ∘ ιV.
  have hgV_id : gV = C.comp g ιV := by
    let sec : C.Hom Vobj (C.prod X Vobj) := C.pair (C.comp x₀ (C.toBase Vobj)) (C.id Vobj)
    have h1 : C.comp (C.comp gV (C.snd X Vobj)) sec = gV := by
      rw [C.comp_assoc, C.snd_pair, C.comp_id]
    have h2 : C.comp h sec = C.comp g ιV := by
      dsimp only [h, g, sec]
      rw [C.comp_assoc, prodMap_pair, C.id_comp, C.comp_id]
      rw [C.comp_assoc, comp_pair, C.comp_assoc, toBase_comp, C.id_comp]
    exact Eq.trans h1.symm (Eq.trans (congrArg (fun m => C.comp m sec) hgV_eq) h2)
  have h_prod : C.comp φ (prodMap C (C.id X) ιV) =
      C.comp (C.comp g (C.snd X Y)) (prodMap C (C.id X) ιV) := by
    calc C.comp φ (prodMap C (C.id X) ιV)
      _ = h := rfl
      _ = C.comp gV (C.snd X Vobj) := hgV_eq.symm
      _ = C.comp (C.comp g ιV) (C.snd X Vobj) := by rw [hgV_id]
      _ = C.comp g (C.comp ιV (C.snd X Vobj)) := C.comp_assoc _ _ _
      _ = C.comp g (C.comp (C.snd X Y) (prodMap C (C.id X) ιV)) := by rw [snd_prodMap]
      _ = C.comp (C.comp g (C.snd X Y)) (prodMap C (C.id X) ιV) := (C.comp_assoc _ _ _).symm
  -- Step 8: Factor the open immersion ιOV : OV ↪ X × Y through id_X × ιV : X × V → X × Y.
  let OV : C.Pt (C.prod X Y) → Prop := fun p => V (C.mapPt (C.snd X Y) p) ∧ W p
  let hOV : C.IsOpen (C.prod X Y) OV :=
    C.isOpen_inter (C.isOpen_preimage (C.snd X Y) hV) hW
  let ιOV : C.Hom (C.openObj (C.prod X Y) OV hOV) (C.prod X Y) :=
    C.openIncl (C.prod X Y) OV hOV
  have hsnd_in_V : ∀ t : C.Pt (C.openObj (C.prod X Y) OV hOV),
      V (C.mapPt (C.comp (C.snd X Y) ιOV) t) := by
    intro t
    rw [C.mapPt_comp]
    exact (C.openIncl_mem (C.prod X Y) OV hOV t).1
  rcases C.open_factor V hV (C.comp (C.snd X Y) ιOV) hsnd_in_V with ⟨b, hb⟩
  let liftOV : C.Hom (C.openObj (C.prod X Y) OV hOV) (C.prod X Vobj) :=
    C.pair (C.comp (C.fst X Y) ιOV) b
  have hlift : C.comp (prodMap C (C.id X) ιV) liftOV = ιOV := by
    apply C.pair_unique
    · rw [← C.comp_assoc, fst_prodMap, C.id_comp, C.fst_pair]
    · rw [← C.comp_assoc, snd_prodMap, C.comp_assoc, C.snd_pair, hb]
  calc C.comp φ ιOV
    _ = C.comp φ (C.comp (prodMap C (C.id X) ιV) liftOV) := by rw [hlift]
    _ = C.comp (C.comp φ (prodMap C (C.id X) ιV)) liftOV := (C.comp_assoc _ _ _).symm
    _ = C.comp (C.comp (C.comp g (C.snd X Y)) (prodMap C (C.id X) ιV)) liftOV := by rw [h_prod]
    _ = C.comp (C.comp g (C.snd X Y)) (C.comp (prodMap C (C.id X) ιV) liftOV) := C.comp_assoc _ _ _
    _ = C.comp (C.comp g (C.snd X Y)) ιOV := by rw [hlift]

/-! ## Section 4: Identity-Preserving Morphism is a Homomorphism & Katz–Mazur p. 80 Identity -/

private theorem elliptic_isGroupHom {C : SSchemeCat.{u}} (E₁ E₂ : EllipticCurve C)
    (f : C.Hom E₁.grp.carrier E₂.grp.carrier)
    (hf_one : C.comp f E₁.grp.one = E₂.grp.one) :
    IsGroupHom C E₁.grp E₂.grp f := by
  let X := E₁.grp.carrier
  let Y := E₂.grp.carrier
  -- Define φ(x, y) := f(x + y) - f(y) - f(x) : E₁ × E₁ → E₂.
  let φ : C.Hom (C.prod X X) Y :=
    gmul E₂.grp
      (gmul E₂.grp (C.comp f E₁.grp.mul) (ginv E₂.grp (C.comp f (C.snd X X))))
      (ginv E₂.grp (C.comp f (C.fst X X)))
  -- Step 1: Verify φ(x, 0) = 0 on E₁ × {0}.
  have h_fiber : C.comp φ (C.pair (C.id X) (C.comp E₁.grp.one (C.toBase X))) =
      gone E₂.grp X := by
    dsimp only [φ]
    rw [comp_gmul, comp_gmul, comp_ginv, comp_ginv]
    rw [C.comp_assoc, E₁.grp.mul_one, C.comp_id]
    rw [C.comp_assoc, C.snd_pair, ← C.comp_assoc, hf_one]
    rw [C.comp_assoc, C.fst_pair, C.comp_id]
    change gmul E₂.grp (gmul E₂.grp f (ginv E₂.grp (gone E₂.grp X))) (ginv E₂.grp f) =
      gone E₂.grp X
    rw [ginv_one, gmul_one, gmul_right_inv]
  -- Step 2: Apply the Rigidity Lemma to conclude φ(x, y) = g(y) where g(y) = φ(0, y).
  have h_rig := rigidity_lemma E₁.proper E₁.trivial_pushforward E₁.flat_geom_integral
    E₁.flat_geom_integral E₂.separated E₁.grp.one E₁.grp.one E₂.grp.one φ h_fiber
  -- Step 3: Verify g(y) = φ(0, y) = 0.
  have hg_zero : C.comp φ (C.pair (C.comp E₁.grp.one (C.toBase X)) (C.id X)) =
      gone E₂.grp X := by
    dsimp only [φ]
    rw [comp_gmul, comp_gmul, comp_ginv, comp_ginv]
    rw [C.comp_assoc, E₁.grp.one_mul, C.comp_id]
    rw [C.comp_assoc, C.snd_pair, C.comp_id]
    rw [C.comp_assoc, C.fst_pair, ← C.comp_assoc, hf_one]
    change gmul E₂.grp (gmul E₂.grp f (ginv E₂.grp f)) (ginv E₂.grp (gone E₂.grp X)) =
      gone E₂.grp X
    rw [gmul_right_inv, ginv_one, gmul_one]
  -- Step 4: Therefore φ = 0 globally on E₁ × E₁.
  have hφ_zero : φ = gone E₂.grp (C.prod X X) := by
    dsimp only at h_rig
    rw [h_rig, hg_zero, comp_gone]
  -- Step 5: Solve f(x + y) - f(y) - f(x) = 0 in E₂(E₁ × E₁) to obtain f(x + y) = f(x) + f(y).
  have h_hom := gmul_eq_one_imp E₂.grp hφ_zero
  exact h_hom

private theorem fiber_eq_translated_kernel {C : SSchemeCat.{u}}
    {G₁ G₂ : SGroupScheme C} {f : C.Hom G₁.carrier G₂.carrier}
    (hf_one : C.comp f G₁.one = G₂.one) (hf_hom : IsGroupHom C G₁ G₂ f)
    (P : C.Hom C.base G₁.carrier) (T : C.Obj) (x : C.Hom T G₁.carrier) :
    preimageSubfunctor C f (sectionSubfunctor C (C.comp f P)) T x ↔
    translatedKernelSubfunctor C G₁ G₂ f P T x := by
  have hf_inv : C.comp f G₁.inv = C.comp G₂.inv f := ghom_inv hf_one hf_hom
  have h_eval : C.comp f (C.comp (translate C G₁ (C.comp G₁.inv P)) x) =
      gmul G₂ (ginv G₂ (C.comp (C.comp f P) (C.toBase T))) (C.comp f x) := by
    rw [← C.comp_assoc, ghom_translate hf_hom, C.comp_assoc]
    unfold translate gmul ginv
    rw [C.comp_assoc, comp_pair, C.comp_assoc, toBase_comp, C.id_comp]
    rw [← C.comp_assoc, hf_inv, C.comp_assoc, C.comp_assoc, C.comp_assoc]
  unfold preimageSubfunctor sectionSubfunctor translatedKernelSubfunctor
  rw [h_eval]
  constructor
  · intro hx
    rw [hx]
    exact gmul_left_inv G₂ _
  · intro hx
    calc C.comp f x
      _ = gmul G₂ (gone G₂ T) (C.comp f x) := (gone_mul G₂ _).symm
      _ = gmul G₂ (gmul G₂ (C.comp (C.comp f P) (C.toBase T))
            (ginv G₂ (C.comp (C.comp f P) (C.toBase T)))) (C.comp f x) := by
          rw [gmul_right_inv]
      _ = gmul G₂ (C.comp (C.comp f P) (C.toBase T))
            (gmul G₂ (ginv G₂ (C.comp (C.comp f P) (C.toBase T))) (C.comp f x)) :=
          gmul_assoc G₂ _ _ _
      _ = gmul G₂ (C.comp (C.comp f P) (C.toBase T)) (gone G₂ T) := by rw [hx]; rfl
      _ = C.comp (C.comp f P) (C.toBase T) := gmul_one G₂ _

private theorem katz_mazur_ideal_eq {C : SSchemeCat.{u}}
    {G₁ G₂ : SGroupScheme C} {f : C.Hom G₁.carrier G₂.carrier}
    (hf_one : C.comp f G₁.one = G₂.one) (hf_hom : IsGroupHom C G₁ G₂ f)
    (I : CartierIdealData C f) (P : C.Hom C.base G₁.carrier) :
    I.pullIdeal (I.divIdeal (sectionSubfunctor C (C.comp f P))) =
    I.divIdeal (translatedKernelSubfunctor C G₁ G₂ f P) := by
  rw [I.pull_divIdeal]
  apply congrArg I.divIdeal
  funext T x
  exact propext (fiber_eq_translated_kernel hf_one hf_hom P T x)

end OMA.P_mo_194892

theorem OMA.solution : type_of% @OMA.S_mo_194892.main := by
  intro C E₁ E₂ f hf_one
  have hf_hom := OMA.P_mo_194892.elliptic_isGroupHom E₁ E₂ f hf_one
  refine ⟨hf_hom, OMA.P_mo_194892.ghom_inv hf_one hf_hom, ?_, ?_, ?_⟩
  · intro P
    exact OMA.P_mo_194892.ghom_translate hf_hom P
  · intro P T x
    exact OMA.P_mo_194892.fiber_eq_translated_kernel hf_one hf_hom P T x
  · intro I P
    exact OMA.P_mo_194892.katz_mazur_ideal_eq hf_one hf_hom I P
