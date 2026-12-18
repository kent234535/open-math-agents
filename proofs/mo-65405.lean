import OMAStatements.S_mo_65405

/-!
# Proof of `mo-65405` (*Induced pretopologies on sSet*)

All helper declarations are `private` and reachable from `OMA.solution`.
-/

namespace OMA.S_mo_65405

universe u

/-! ### Part 0: Extensionality and categorical pullback isomorphism lemmas -/

private lemma contMap_ext {X Y : TopSpace.{u}} {f g : ContMap X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private lemma ssetHom_ext {X Y : SSet.{u}} {f g : SSetHom X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f with
  | mk af nf =>
    cases g with
    | mk ag ng =>
      have happ : af = ag := funext fun n => funext fun x => h n x
      cases happ
      rfl

private lemma functor_preserves_iso {C D : Cat.{u}} (R : Functor C D)
    {X Y : C.Obj} {f : C.Hom X Y} (hf : IsIso C f) : IsIso D (R.map f) := by
  obtain ⟨g, hgf, hfg⟩ := hf
  refine ⟨R.map g, ?_, ?_⟩
  · rw [← R.map_comp, hgf, R.map_id]
  · rw [← R.map_comp, hfg, R.map_id]

private lemma pullback_iso {C : Cat.{u}} {X Y Z P Q : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Z Y}
    {p₁ : C.Hom P X} {p₂ : C.Hom P Z}
    {q₁ : C.Hom Q X} {q₂ : C.Hom Q Z}
    (hP : IsPullback C f g p₁ p₂) (hQ : IsPullback C f g q₁ q₂) :
    ∃ φ : C.Hom P Q, IsIso C φ ∧ C.comp q₁ φ = p₁ ∧ C.comp q₂ φ = p₂ := by
  obtain ⟨hPcomm, hPuniv⟩ := hP
  obtain ⟨hQcomm, hQuniv⟩ := hQ
  obtain ⟨φ, ⟨hφ1, hφ2⟩, hφu⟩ := hQuniv p₁ p₂ hPcomm
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψu⟩ := hPuniv q₁ q₂ hQcomm
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, hφ1, hφ2⟩
  · have h1 : C.comp p₁ (C.comp ψ φ) = p₁ := by
      rw [← C.comp_assoc, hψ1, hφ1]
    have h2 : C.comp p₂ (C.comp ψ φ) = p₂ := by
      rw [← C.comp_assoc, hψ2, hφ2]
    have hid1 : C.comp p₁ (C.id P) = p₁ := C.comp_id p₁
    have hid2 : C.comp p₂ (C.id P) = p₂ := C.comp_id p₂
    obtain ⟨u, _, hu⟩ := hPuniv p₁ p₂ hPcomm
    exact (hu (C.comp ψ φ) ⟨h1, h2⟩).trans (hu (C.id P) ⟨hid1, hid2⟩).symm
  · have h1 : C.comp q₁ (C.comp φ ψ) = q₁ := by
      rw [← C.comp_assoc, hφ1, hψ1]
    have h2 : C.comp q₂ (C.comp φ ψ) = q₂ := by
      rw [← C.comp_assoc, hφ2, hψ2]
    have hid1 : C.comp q₁ (C.id Q) = q₁ := C.comp_id q₁
    have hid2 : C.comp q₂ (C.id Q) = q₂ := C.comp_id q₂
    obtain ⟨u, _, hu⟩ := hQuniv q₁ q₂ hQcomm
    exact (hu (C.comp φ ψ) ⟨h1, h2⟩).trans (hu (C.id Q) ⟨hid1, hid2⟩).symm

private lemma product_iso {C : Cat.{u}} {X Y P Q : C.Obj}
    {p₁ : C.Hom P X} {p₂ : C.Hom P Y}
    {q₁ : C.Hom Q X} {q₂ : C.Hom Q Y}
    (hP : IsProduct C p₁ p₂) (hQ : IsProduct C q₁ q₂) :
    ∃ φ : C.Hom P Q, IsIso C φ ∧ C.comp q₁ φ = p₁ ∧ C.comp q₂ φ = p₂ := by
  obtain ⟨φ, ⟨hφ1, hφ2⟩, _⟩ := hQ p₁ p₂
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, _⟩ := hP q₁ q₂
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, hφ1, hφ2⟩
  · have h1 : C.comp p₁ (C.comp ψ φ) = p₁ := by
      rw [← C.comp_assoc, hψ1, hφ1]
    have h2 : C.comp p₂ (C.comp ψ φ) = p₂ := by
      rw [← C.comp_assoc, hψ2, hφ2]
    obtain ⟨u, _, hu⟩ := hP p₁ p₂
    exact (hu (C.comp ψ φ) ⟨h1, h2⟩).trans (hu (C.id P) ⟨C.comp_id p₁, C.comp_id p₂⟩).symm
  · have h1 : C.comp q₁ (C.comp φ ψ) = q₁ := by
      rw [← C.comp_assoc, hφ1, hψ1]
    have h2 : C.comp q₂ (C.comp φ ψ) = q₂ := by
      rw [← C.comp_assoc, hφ2, hψ2]
    obtain ⟨u, _, hu⟩ := hQ q₁ q₂
    exact (hu (C.comp φ ψ) ⟨h1, h2⟩).trans (hu (C.id Q) ⟨C.comp_id q₁, C.comp_id q₂⟩).symm

/-! ### Part 1: General pullback of a singleton Grothendieck pretopology -/

private def pullbackPretop {C D : Cat.{u}} (R : Functor C D) (hR : PreservesPullbacks R)
    (J : SingletonPretop D) : SingletonPretop C where
  Cov f := pullbackCov R J f
  iso_mem f hf := J.iso_mem (R.map f) (functor_preserves_iso R hf)
  comp_mem {X Y Z} {f} {g} hf hg := by
    change J.Cov (R.map (C.comp g f))
    rw [R.map_comp]
    exact J.comp_mem hf hg
  pullback_mem {X Y Z P} {f} {g} {p₁} {p₂} hf hpb :=
    J.pullback_mem hf (hR hpb)

/-! ### Part 2: Topological spaces, products, pullbacks, and pretopologies -/

private lemma top_isOpen_ext {X : TopSpace.{u}} {U V : X.Carrier → Prop}
    (h : ∀ x, U x ↔ V x) (hU : X.IsOpen U) : X.IsOpen V := by
  have heq : U = V := funext fun x => propext (h x)
  rw [← heq]
  exact hU

private lemma top_isOpen_iff_nbhd {X : TopSpace.{u}} (U : X.Carrier → Prop)
    (h : ∀ x, U x → ∃ W, X.IsOpen W ∧ W x ∧ ∀ x', W x' → U x') : X.IsOpen U := by
  have hS : X.IsOpen (fun x => ∃ W, (X.IsOpen W ∧ ∀ x', W x' → U x') ∧ W x) :=
    X.isOpen_sUnion (fun W => X.IsOpen W ∧ ∀ x', W x' → U x') (fun _ hW => hW.1)
  refine top_isOpen_ext (fun x => ?_) hS
  constructor
  · rintro ⟨W, ⟨_, hWU⟩, hWx⟩
    exact hWU x hWx
  · intro hUx
    obtain ⟨W, hW, hWx, hWU⟩ := h x hUx
    exact ⟨W, ⟨hW, hWU⟩, hWx⟩

private abbrev prodTop (X Y : TopSpace.{u}) : TopSpace.{u} where
  Carrier := X.Carrier × Y.Carrier
  IsOpen W := ∀ p : X.Carrier × Y.Carrier, W p →
    ∃ (U : X.Carrier → Prop) (V : Y.Carrier → Prop),
      X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q, U q.1 → V q.2 → W q
  isOpen_univ _ _ := ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ,
    trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter _ _ hW₁ hW₂ p hp := by
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨U₁, V₁, hU₁, hV₁, hpU₁, hpV₁, h1⟩ := hW₁ p hp1
    obtain ⟨U₂, V₂, hU₂, hV₂, hpU₂, hpV₂, h2⟩ := hW₂ p hp2
    exact ⟨fun x => U₁ x ∧ U₂ x, fun y => V₁ y ∧ V₂ y,
      X.isOpen_inter U₁ U₂ hU₁ hU₂, Y.isOpen_inter V₁ V₂ hV₁ hV₂,
      ⟨hpU₁, hpU₂⟩, ⟨hpV₁, hpV₂⟩,
      fun q ⟨hqU1, hqU2⟩ ⟨hqV1, hqV2⟩ => ⟨h1 q hqU1 hqV1, h2 q hqU2 hqV2⟩⟩
  isOpen_sUnion S hS p hp := by
    obtain ⟨W, hSW, hpW⟩ := hp
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := hS W hSW p hpW
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hSW, hUV q hqU hqV⟩⟩

private def prodFst (X Y : TopSpace.{u}) : ContMap (prodTop X Y) X where
  toFun p := p.1
  continuous U hU _ hp := ⟨U, fun _ => True, hU, Y.isOpen_univ, hp, trivial, fun _ hq _ => hq⟩

private def prodSnd (X Y : TopSpace.{u}) : ContMap (prodTop X Y) Y where
  toFun p := p.2
  continuous V hV _ hp := ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hq => hq⟩

private lemma prodTop_isProduct (X Y : TopSpace.{u}) :
    IsProduct TopCat (prodFst X Y) (prodSnd X Y) := by
  intro W q₁ q₂
  let u : ContMap W (prodTop X Y) :=
    { toFun := fun w => (q₁.toFun w, q₂.toFun w)
      continuous := fun O hO => top_isOpen_iff_nbhd _ (fun w hw => by
        obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := hO (q₁.toFun w, q₂.toFun w) hw
        exact ⟨fun w' => U (q₁.toFun w') ∧ V (q₂.toFun w'),
          W.isOpen_inter _ _ (q₁.continuous U hU) (q₂.continuous V hV),
          ⟨hwU, hwV⟩, fun w' ⟨h1, h2⟩ => hUV (q₁.toFun w', q₂.toFun w') h1 h2⟩) }
  refine ⟨u, ⟨rfl, rfl⟩, fun u' ⟨hu1, hu2⟩ => contMap_ext (funext fun w => ?_)⟩
  have h1 : (u'.toFun w).1 = q₁.toFun w := congrFun (congrArg ContMap.toFun hu1) w
  have h2 : (u'.toFun w).2 = q₂.toFun w := congrFun (congrArg ContMap.toFun hu2) w
  cases h : u'.toFun w
  rw [h] at h1 h2
  exact Prod.ext h1 h2

private abbrev topPullbackObj {X Y Z : TopSpace.{u}}
    (f : ContMap X Y) (g : ContMap Z Y) : TopSpace.{u} :=
  subspaceTop (prodTop X Z) (fun p => f.toFun p.1 = g.toFun p.2)

private def topPullbackP1 {X Y Z : TopSpace.{u}}
    (f : ContMap X Y) (g : ContMap Z Y) : ContMap (topPullbackObj f g) X where
  toFun p := p.1.1
  continuous U hU :=
    ⟨fun q => U q.1, (prodFst X Z).continuous U hU, fun _ => Iff.rfl⟩

private def topPullbackP2 {X Y Z : TopSpace.{u}}
    (f : ContMap X Y) (g : ContMap Z Y) : ContMap (topPullbackObj f g) Z where
  toFun p := p.1.2
  continuous V hV :=
    ⟨fun q => V q.2, (prodSnd X Z).continuous V hV, fun _ => Iff.rfl⟩

private lemma topPullback_isPullback {X Y Z : TopSpace.{u}}
    (f : ContMap X Y) (g : ContMap Z Y) :
    IsPullback TopCat f g (topPullbackP1 f g) (topPullbackP2 f g) := by
  refine ⟨contMap_ext (funext fun p => p.2), fun {W} q₁ q₂ hcomm => ?_⟩
  have hpt : ∀ w, f.toFun (q₁.toFun w) = g.toFun (q₂.toFun w) :=
    fun w => congrFun (congrArg ContMap.toFun hcomm) w
  let u : ContMap W (topPullbackObj f g) :=
    { toFun := fun w => ⟨(q₁.toFun w, q₂.toFun w), hpt w⟩
      continuous := fun O ⟨O', hO', hOO'⟩ => top_isOpen_iff_nbhd _ (fun w hw => by
        have hw' : O' (q₁.toFun w, q₂.toFun w) := (hOO' ⟨(q₁.toFun w, q₂.toFun w), hpt w⟩).mp hw
        obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := hO' (q₁.toFun w, q₂.toFun w) hw'
        exact ⟨fun w' => U (q₁.toFun w') ∧ V (q₂.toFun w'),
          W.isOpen_inter _ _ (q₁.continuous U hU) (q₂.continuous V hV),
          ⟨hwU, hwV⟩,
          fun w' ⟨h1, h2⟩ =>
            (hOO' ⟨(q₁.toFun w', q₂.toFun w'), hpt w'⟩).mpr
              (hUV (q₁.toFun w', q₂.toFun w') h1 h2)⟩) }
  refine ⟨u, ⟨rfl, rfl⟩, fun u' ⟨hu1, hu2⟩ => contMap_ext (funext fun w => Subtype.ext ?_)⟩
  have h1 : (u'.toFun w).1.1 = q₁.toFun w := congrFun (congrArg ContMap.toFun hu1) w
  have h2 : (u'.toFun w).1.2 = q₂.toFun w := congrFun (congrArg ContMap.toFun hu2) w
  cases h : (u'.toFun w).1
  rw [h] at h1 h2
  exact Prod.ext h1 h2

/-! #### 2a. `IsOpenSurj` is a singleton Grothendieck pretopology -/

private lemma openSurj_of_iso {X Y : TopSpace.{u}} (f : ContMap X Y) (hf : IsIso TopCat f) :
    IsOpenSurj f := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have hgf' : ∀ x, g.toFun (f.toFun x) = x := fun x => congrFun (congrArg ContMap.toFun hgf) x
  have hfg' : ∀ y, f.toFun (g.toFun y) = y := fun y => congrFun (congrArg ContMap.toFun hfg) y
  refine ⟨fun y => ⟨g.toFun y, hfg' y⟩, fun U hU => ?_⟩
  refine top_isOpen_ext (fun y => ?_) (g.continuous U hU)
  constructor
  · intro hgy
    exact ⟨g.toFun y, hgy, hfg' y⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hgf' x]
    exact hx

private lemma openSurj_comp {X Y Z : TopSpace.{u}} {f : ContMap X Y} {g : ContMap Y Z}
    (hf : IsOpenSurj f) (hg : IsOpenSurj g) : IsOpenSurj (TopCat.comp g f) := by
  refine ⟨fun z => ?_, fun U hU => ?_⟩
  · obtain ⟨y, rfl⟩ := hg.1 z
    obtain ⟨x, rfl⟩ := hf.1 y
    exact ⟨x, rfl⟩
  · refine top_isOpen_ext (fun z => ?_) (hg.2 _ (hf.2 U hU))
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f.toFun x, ⟨x, hx, rfl⟩, rfl⟩

private lemma openSurj_canonical_pullback {X Y Z : TopSpace.{u}}
    {f : ContMap X Y} (g : ContMap Z Y) (hf : IsOpenSurj f) :
    IsOpenSurj (topPullbackP2 f g) := by
  refine ⟨fun z => ?_, fun W ⟨O, hO, hWO⟩ => top_isOpen_iff_nbhd _ (fun z ⟨p, hWp, hpz⟩ => ?_)⟩
  · obtain ⟨x, hx⟩ := hf.1 (g.toFun z)
    exact ⟨⟨(x, z), hx⟩, rfl⟩
  · have hOp : O p.1 := (hWO p).mp hWp
    obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := hO p.1 hOp
    refine ⟨fun z' => V z' ∧ ∃ x', U x' ∧ f.toFun x' = g.toFun z',
      Z.isOpen_inter V _ hV (g.continuous _ (hf.2 U hU)), ?_, ?_⟩
    · refine ⟨?_, p.1.1, hpU, ?_⟩
      · rw [← hpz]; exact hpV
      · rw [← hpz]; exact p.2
    · rintro z' ⟨hVz', x', hUx', hfg'⟩
      refine ⟨⟨(x', z'), hfg'⟩, (hWO ⟨(x', z'), hfg'⟩).mpr (hUV (x', z') hUx' hVz'), rfl⟩

private def openSurjPretop : SingletonPretop TopCat.{u} where
  Cov f := IsOpenSurj f
  iso_mem := openSurj_of_iso
  comp_mem := openSurj_comp
  pullback_mem {X Y Z P} {f} {g} {p₁} {p₂} hf hpb := by
    obtain ⟨φ, hφiso, _, hφ2⟩ := pullback_iso hpb (topPullback_isPullback f g)
    rw [← hφ2]
    exact openSurj_comp (openSurj_of_iso φ hφiso) (openSurj_canonical_pullback g hf)

/-! #### 2b. `IsLocallySplit` is a singleton Grothendieck pretopology -/

private lemma locallySplit_of_iso {X Y : TopSpace.{u}} (f : ContMap X Y) (hf : IsIso TopCat f) :
    IsLocallySplit f := by
  obtain ⟨g, _, hfg⟩ := hf
  have hfg' : ∀ y, f.toFun (g.toFun y) = y := fun y => congrFun (congrArg ContMap.toFun hfg) y
  intro y
  refine ⟨fun _ => True, Y.isOpen_univ, trivial,
    ⟨fun v => g.toFun v.1, fun U hU => ⟨fun y' => U (g.toFun y'), g.continuous U hU, fun _ => Iff.rfl⟩⟩,
    fun v => hfg' v.1⟩

private lemma locallySplit_comp {X Y Z : TopSpace.{u}} {f : ContMap X Y} {g : ContMap Y Z}
    (hf : IsLocallySplit f) (hg : IsLocallySplit g) : IsLocallySplit (TopCat.comp g f) := by
  intro z
  obtain ⟨V, hV, hVz, s, hs⟩ := hg z
  obtain ⟨U, hU, hUsz, t, ht⟩ := hf (s.toFun ⟨z, hVz⟩)
  obtain ⟨W, hW, hWs⟩ := s.continuous U hU
  let V' : Z.Carrier → Prop := fun z' => V z' ∧ W z'
  have hV' : Z.IsOpen V' := Z.isOpen_inter V W hV hW
  have hV'z : V' z := ⟨hVz, (hWs ⟨z, hVz⟩).mp hUsz⟩
  have hV'U : ∀ z' (h : V' z'), U (s.toFun ⟨z', h.1⟩) :=
    fun z' h => (hWs ⟨z', h.1⟩).mpr h.2
  let sec : ContMap (subspaceTop Z V') X :=
    { toFun := fun v => t.toFun ⟨s.toFun ⟨v.1, v.2.1⟩, hV'U v.1 v.2⟩
      continuous := fun O hO => by
        obtain ⟨O₁, hO₁, hOO₁⟩ := t.continuous O hO
        obtain ⟨O₂, hO₂, hO₁O₂⟩ := s.continuous O₁ hO₁
        refine ⟨O₂, hO₂, fun v => ?_⟩
        exact (hOO₁ ⟨s.toFun ⟨v.1, v.2.1⟩, hV'U v.1 v.2⟩).trans (hO₁O₂ ⟨v.1, v.2.1⟩) }
  refine ⟨V', hV', hV'z, sec, fun v => ?_⟩
  change g.toFun (f.toFun (t.toFun ⟨s.toFun ⟨v.1, v.2.1⟩, hV'U v.1 v.2⟩)) = v.1
  rw [ht ⟨s.toFun ⟨v.1, v.2.1⟩, hV'U v.1 v.2⟩, hs ⟨v.1, v.2.1⟩]

private def pullbackSection {X Y Z : TopSpace.{u}}
    (f : ContMap X Y) (g : ContMap Z Y)
    (V : Y.Carrier → Prop) (s : ContMap (subspaceTop Y V) X)
    (hs : ∀ v : {y : Y.Carrier // V y}, f.toFun (s.toFun v) = v.1) :
    ContMap (subspaceTop Z (fun z' => V (g.toFun z'))) (topPullbackObj f g) where
  toFun v := ⟨(s.toFun ⟨g.toFun v.1, v.2⟩, v.1), hs ⟨g.toFun v.1, v.2⟩⟩
  continuous W hW := by
    obtain ⟨O, hO, hWO⟩ := hW
    let Q : Z.Carrier → Prop := fun z' =>
      ∃ (U : X.Carrier → Prop) (U' : Z.Carrier → Prop) (W₀ : Y.Carrier → Prop),
        X.IsOpen U ∧ Z.IsOpen U' ∧ Y.IsOpen W₀ ∧
        (∀ v : {y : Y.Carrier // V y}, U (s.toFun v) ↔ W₀ v.1) ∧
        (∀ q : X.Carrier × Z.Carrier, U q.1 → U' q.2 → O q) ∧
        U' z' ∧ W₀ (g.toFun z')
    have hQ : Z.IsOpen Q := top_isOpen_iff_nbhd Q (fun z' ⟨U, U', W₀, hU, hU', hW₀, hsU, hUV, hzU', hzW₀⟩ =>
      ⟨fun z'' => U' z'' ∧ W₀ (g.toFun z''),
        Z.isOpen_inter U' _ hU' (g.continuous W₀ hW₀),
        ⟨hzU', hzW₀⟩,
        fun z'' ⟨h1, h2⟩ => ⟨U, U', W₀, hU, hU', hW₀, hsU, hUV, h1, h2⟩⟩)
    refine ⟨Q, hQ, fun v => ?_⟩
    constructor
    · intro hWv
      have hOv : O (s.toFun ⟨g.toFun v.1, v.2⟩, v.1) := (hWO _).mp hWv
      obtain ⟨U, U', hU, hU', hUs, hU'v, hUV⟩ := hO _ hOv
      obtain ⟨W₀, hW₀, hsU⟩ := s.continuous U hU
      exact ⟨U, U', W₀, hU, hU', hW₀, hsU, hUV, hU'v, (hsU ⟨g.toFun v.1, v.2⟩).mp hUs⟩
    · rintro ⟨U, U', W₀, _, _, _, hsU, hUV, hvU', hvW₀⟩
      exact (hWO _).mpr (hUV _ ((hsU ⟨g.toFun v.1, v.2⟩).mpr hvW₀) hvU')

private lemma locallySplit_canonical_pullback {X Y Z : TopSpace.{u}}
    {f : ContMap X Y} (g : ContMap Z Y) (hf : IsLocallySplit f) :
    IsLocallySplit (topPullbackP2 f g) := by
  intro z
  obtain ⟨V, hV, hVgz, s, hs⟩ := hf (g.toFun z)
  exact ⟨fun z' => V (g.toFun z'), g.continuous V hV, hVgz,
    pullbackSection f g V s hs, fun _ => rfl⟩

private def locallySplitPretop : SingletonPretop TopCat.{u} where
  Cov f := IsLocallySplit f
  iso_mem := locallySplit_of_iso
  comp_mem := locallySplit_comp
  pullback_mem {X Y Z P} {f} {g} {p₁} {p₂} hf hpb := by
    obtain ⟨φ, hφiso, _, hφ2⟩ := pullback_iso hpb (topPullback_isPullback f g)
    rw [← hφ2]
    exact locallySplit_comp (locallySplit_of_iso φ hφiso) (locallySplit_canonical_pullback g hf)

/-! #### 2c. `IsLocalHomeoSurj` is a singleton pretopology inside `IsOpenSurj ∩ IsLocallySplit` -/

private lemma localHomeoSurj_of_iso {X Y : TopSpace.{u}} (f : ContMap X Y) (hf : IsIso TopCat f) :
    IsLocalHomeoSurj f := by
  obtain ⟨g, hgf, hfg⟩ := hf
  have hgf' : ∀ x, g.toFun (f.toFun x) = x := fun x => congrFun (congrArg ContMap.toFun hgf) x
  have hfg' : ∀ y, f.toFun (g.toFun y) = y := fun y => congrFun (congrArg ContMap.toFun hfg) y
  refine ⟨fun y => ⟨g.toFun y, hfg' y⟩, fun _ => ?_⟩
  refine ⟨fun _ => True, fun _ => True, X.isOpen_univ, trivial, Y.isOpen_univ,
    fun _ _ => trivial,
    ⟨fun v => g.toFun v.1, fun U hU => ⟨fun y' => U (g.toFun y'), g.continuous U hU, fun _ => Iff.rfl⟩⟩,
    fun _ => trivial, fun v => hfg' v.1, fun x' _ _ => hgf' x'⟩

private lemma localHomeoSurj_comp {X Y Z : TopSpace.{u}} {f : ContMap X Y} {g : ContMap Y Z}
    (hf : IsLocalHomeoSurj f) (hg : IsLocalHomeoSurj g) : IsLocalHomeoSurj (TopCat.comp g f) := by
  refine ⟨fun z => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := hg.1 z
    obtain ⟨x, rfl⟩ := hf.1 y
    exact ⟨x, rfl⟩
  · obtain ⟨U₁, V₁, hU₁, hxU₁, hV₁, hfU₁, s₁, hs₁U, hfs₁, hs₁f⟩ := hf.2 x
    obtain ⟨U₂, V₂, hU₂, hfxU₂, hV₂, hgU₂, s₂, hs₂U, hgs₂, hs₂g⟩ := hg.2 (f.toFun x)
    let U : X.Carrier → Prop := fun x' => U₁ x' ∧ U₂ (f.toFun x')
    have hU : X.IsOpen U := X.isOpen_inter U₁ _ hU₁ (f.continuous U₂ hU₂)
    obtain ⟨W, hW, hWs₂⟩ := s₂.continuous V₁ hV₁
    let V : Z.Carrier → Prop := fun z' => V₂ z' ∧ W z'
    have hV : Z.IsOpen V := Z.isOpen_inter V₂ W hV₂ hW
    have hVs₂ : ∀ z' (h : V z'), V₁ (s₂.toFun ⟨z', h.1⟩) :=
      fun z' h => (hWs₂ ⟨z', h.1⟩).mpr h.2
    have hgfU : ∀ x', U x' → V (g.toFun (f.toFun x')) := by
      intro x' ⟨hx1, hx2⟩
      have hv2 : V₂ (g.toFun (f.toFun x')) := hgU₂ (f.toFun x') hx2
      refine ⟨hv2, (hWs₂ ⟨g.toFun (f.toFun x'), hv2⟩).mp ?_⟩
      dsimp only
      rw [hs₂g (f.toFun x') hx2 hv2]
      exact hfU₁ x' hx1
    let sec : ContMap (subspaceTop Z V) X :=
      { toFun := fun v => s₁.toFun ⟨s₂.toFun ⟨v.1, v.2.1⟩, hVs₂ v.1 v.2⟩
        continuous := fun O hO => by
          obtain ⟨O₁, hO₁, hOO₁⟩ := s₁.continuous O hO
          obtain ⟨O₂, hO₂, hO₁O₂⟩ := s₂.continuous O₁ hO₁
          exact ⟨O₂, hO₂, fun v =>
            (hOO₁ ⟨s₂.toFun ⟨v.1, v.2.1⟩, hVs₂ v.1 v.2⟩).trans (hO₁O₂ ⟨v.1, v.2.1⟩)⟩ }
    refine ⟨U, V, hU, ⟨hxU₁, hfxU₂⟩, hV, hgfU, sec, ?_, ?_, ?_⟩
    · intro v
      refine ⟨hs₁U _, ?_⟩
      change U₂ (f.toFun (s₁.toFun ⟨s₂.toFun ⟨v.1, v.2.1⟩, hVs₂ v.1 v.2⟩))
      rw [hfs₁]
      exact hs₂U ⟨v.1, v.2.1⟩
    · intro v
      change g.toFun (f.toFun (s₁.toFun ⟨s₂.toFun ⟨v.1, v.2.1⟩, hVs₂ v.1 v.2⟩)) = v.1
      rw [hfs₁, hgs₂]
    · intro x' ⟨hx1, hx2⟩ hv
      change s₁.toFun ⟨s₂.toFun ⟨g.toFun (f.toFun x'), hv.1⟩, hVs₂ _ hv⟩ = x'
      have hs2eq : s₂.toFun ⟨g.toFun (f.toFun x'), hv.1⟩ = f.toFun x' := hs₂g (f.toFun x') hx2 hv.1
      have hsub : (⟨s₂.toFun ⟨g.toFun (f.toFun x'), hv.1⟩, hVs₂ _ hv⟩ : {y // V₁ y}) =
          ⟨f.toFun x', hfU₁ x' hx1⟩ := Subtype.ext hs2eq
      rw [hsub]
      exact hs₁f x' hx1 (hfU₁ x' hx1)

private lemma localHomeoSurj_canonical_pullback {X Y Z : TopSpace.{u}}
    {f : ContMap X Y} (g : ContMap Z Y) (hf : IsLocalHomeoSurj f) :
    IsLocalHomeoSurj (topPullbackP2 f g) := by
  refine ⟨fun z => ?_, fun p => ?_⟩
  · obtain ⟨x, hx⟩ := hf.1 (g.toFun z)
    exact ⟨⟨(x, z), hx⟩, rfl⟩
  · obtain ⟨U, V, hU, hpU, hV, hfU, s, hsU, hfs, hsf⟩ := hf.2 p.1.1
    let UP : (topPullbackObj f g).Carrier → Prop := fun q => U q.1.1
    have hUP : (topPullbackObj f g).IsOpen UP := (topPullbackP1 f g).continuous U hU
    let VZ : Z.Carrier → Prop := fun z' => V (g.toFun z')
    have hVZ : Z.IsOpen VZ := g.continuous V hV
    have hUVZ : ∀ q, UP q → VZ ((topPullbackP2 f g).toFun q) := by
      intro q hq
      change V (g.toFun q.1.2)
      rw [← q.2]
      exact hfU q.1.1 hq
    refine ⟨UP, VZ, hUP, hpU, hVZ, hUVZ, pullbackSection f g V s hfs,
      fun v => hsU ⟨g.toFun v.1, v.2⟩, fun _ => rfl, ?_⟩
    intro q hq hv
    apply Subtype.ext
    apply Prod.ext
    · change s.toFun ⟨g.toFun q.1.2, hv⟩ = q.1.1
      have hsub : (⟨g.toFun q.1.2, hv⟩ : {y // V y}) = ⟨f.toFun q.1.1, hfU q.1.1 hq⟩ :=
        Subtype.ext q.2.symm
      rw [hsub]
      exact hsf q.1.1 hq (hfU q.1.1 hq)
    · rfl

private def localHomeoSurjPretop : SingletonPretop TopCat.{u} where
  Cov f := IsLocalHomeoSurj f
  iso_mem := localHomeoSurj_of_iso
  comp_mem := localHomeoSurj_comp
  pullback_mem {X Y Z P} {f} {g} {p₁} {p₂} hf hpb := by
    obtain ⟨φ, hφiso, _, hφ2⟩ := pullback_iso hpb (topPullback_isPullback f g)
    rw [← hφ2]
    exact localHomeoSurj_comp (localHomeoSurj_of_iso φ hφiso)
      (localHomeoSurj_canonical_pullback g hf)

private lemma localHomeoSurj_imp_openSurj_and_locallySplit {X Y : TopSpace.{u}}
    (f : ContMap X Y) (hf : IsLocalHomeoSurj f) :
    IsOpenSurj f ∧ IsLocallySplit f := by
  constructor
  · refine ⟨hf.1, fun W hW => top_isOpen_iff_nbhd _ (fun y ⟨x, hxW, hfx⟩ => ?_)⟩
    obtain ⟨U, V, hU, hxU, hV, hfU, s, hsU, hfs, hsf⟩ := hf.2 x
    obtain ⟨W', hW', hWW'⟩ := s.continuous W hW
    refine ⟨fun y' => V y' ∧ W' y', Y.isOpen_inter V W' hV hW', ?_, ?_⟩
    · have hv : V y := hfx ▸ hfU x hxU
      refine ⟨hv, (hWW' ⟨y, hv⟩).mp ?_⟩
      have hsub : (⟨y, hv⟩ : {y' // V y'}) = ⟨f.toFun x, hfU x hxU⟩ := Subtype.ext hfx.symm
      dsimp only
      rw [hsub, hsf x hxU (hfU x hxU)]
      exact hxW
    · rintro y' ⟨hVy', hW'y'⟩
      exact ⟨s.toFun ⟨y', hVy'⟩, (hWW' ⟨y', hVy'⟩).mpr hW'y', hfs ⟨y', hVy'⟩⟩
  · intro y
    obtain ⟨x, hfx⟩ := hf.1 y
    obtain ⟨U, V, _, hxU, hV, hfU, s, _, hfs, _⟩ := hf.2 x
    exact ⟨V, hV, hfx ▸ hfU x hxU, s, hfs⟩

/-! #### 2d. Strict incomparability of `IsLocallySplit` and `IsOpenSurj` -/

private abbrev sierpinskiTop : TopSpace.{0} where
  Carrier := Bool
  IsOpen U := U false → U true
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ hS := fun ⟨U, hSU, hUf⟩ => ⟨U, hSU, hS U hSU hUf⟩

private abbrev retractDomainTop : TopSpace.{0} where
  Carrier := Bool ⊕ PUnit
  IsOpen U := U (Sum.inl false) → U (Sum.inl true)
  isOpen_univ _ := trivial
  isOpen_inter _ _ hU hV h := ⟨hU h.1, hV h.2⟩
  isOpen_sUnion _ hS := fun ⟨U, hSU, hUf⟩ => ⟨U, hSU, hS U hSU hUf⟩

private def retractMap : ContMap retractDomainTop sierpinskiTop where
  toFun
    | Sum.inl b => b
    | Sum.inr _ => false
  continuous _ hV h := hV h

private lemma locallySplit_not_openSurj :
    ∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsLocallySplit f ∧ ¬ IsOpenSurj f := by
  refine ⟨retractDomainTop, sierpinskiTop, retractMap, ?_, ?_⟩
  · intro _
    exact ⟨fun _ => True, sierpinskiTop.isOpen_univ, trivial,
      ⟨fun v => Sum.inl v.1, fun U hU => ⟨fun b => U (Sum.inl b), hU, fun _ => Iff.rfl⟩⟩,
      fun _ => rfl⟩
  · intro hopen
    have hU : retractDomainTop.IsOpen (fun x => x = Sum.inr PUnit.unit) :=
      fun h => nomatch h
    have himg : sierpinskiTop.IsOpen (fun y => ∃ x, x = Sum.inr PUnit.unit ∧ retractMap.toFun x = y) :=
      hopen.2 _ hU
    obtain ⟨x, rfl, hx⟩ := himg ⟨Sum.inr PUnit.unit, rfl, rfl⟩
    exact Bool.noConfusion hx

private abbrev indiscreteBoolTop : TopSpace.{0} where
  Carrier := Bool
  IsOpen U := U false ↔ U true
  isOpen_univ := Iff.rfl
  isOpen_inter _ _ hU hV :=
    ⟨fun ⟨h1, h2⟩ => ⟨hU.mp h1, hV.mp h2⟩, fun ⟨h1, h2⟩ => ⟨hU.mpr h1, hV.mpr h2⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hSU, hUf⟩ => ⟨U, hSU, (hS U hSU).mp hUf⟩,
     fun ⟨U, hSU, hUt⟩ => ⟨U, hSU, (hS U hSU).mpr hUt⟩⟩

private abbrev cofiniteNatTop : TopSpace.{0} where
  Carrier := Nat
  IsOpen U := ∀ m, U m → ∃ N, ∀ n, N ≤ n → U n
  isOpen_univ _ _ := ⟨0, fun _ _ => trivial⟩
  isOpen_inter _ _ hU hV m hm := by
    obtain ⟨hUm, hVm⟩ := hm
    obtain ⟨N₁, hN₁⟩ := hU m hUm
    obtain ⟨N₂, hN₂⟩ := hV m hVm
    exact ⟨N₁ + N₂, fun n hn =>
      ⟨hN₁ n (Nat.le_trans (Nat.le_add_right N₁ N₂) hn),
       hN₂ n (Nat.le_trans (Nat.le_add_left N₂ N₁) hn)⟩⟩
  isOpen_sUnion _ hS m hm := by
    obtain ⟨U, hSU, hUm⟩ := hm
    obtain ⟨N, hN⟩ := hS U hSU m hUm
    exact ⟨N, fun n hn => ⟨U, hSU, hN n hn⟩⟩

private def parityMap : ContMap cofiniteNatTop indiscreteBoolTop where
  toFun n := n % 2 == 0
  continuous V hV m hVm := by
    refine ⟨0, fun n _ => ?_⟩
    dsimp only at hVm
    cases hm : (m % 2 == 0) <;> cases hn : (n % 2 == 0)
    · rw [hm] at hVm; exact hVm
    · rw [hm] at hVm; exact hV.mp hVm
    · rw [hm] at hVm; exact hV.mpr hVm
    · rw [hm] at hVm; exact hVm

private lemma openSurj_not_locallySplit :
    ∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsOpenSurj f ∧ ¬ IsLocallySplit f := by
  refine ⟨cofiniteNatTop, indiscreteBoolTop, parityMap, ?_, ?_⟩
  · refine ⟨fun b => ?_, fun U hU => ?_⟩
    · cases b
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · constructor
      · rintro ⟨m, hUm, _⟩
        obtain ⟨N, hN⟩ := hU m hUm
        refine ⟨2 * N, hN (2 * N) (by omega), ?_⟩
        change ((2 * N) % 2 == 0) = true
        have : (2 * N) % 2 = 0 := by omega
        rw [this]; rfl
      · rintro ⟨m, hUm, _⟩
        obtain ⟨N, hN⟩ := hU m hUm
        refine ⟨2 * N + 1, hN (2 * N + 1) (by omega), ?_⟩
        change ((2 * N + 1) % 2 == 0) = false
        have : (2 * N + 1) % 2 = 1 := by omega
        rw [this]; rfl
  · intro hsplit
    obtain ⟨V, hV, hVt, s, hs⟩ := hsplit true
    have hVf : V false := hV.mpr hVt
    let m : Nat := s.toFun ⟨false, hVf⟩
    have hU : cofiniteNatTop.IsOpen (fun n => n ≠ m) :=
      fun _ _ => ⟨m + 1, fun n hn hnm => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hn) hnm⟩
    obtain ⟨W, hW, hWs⟩ := s.continuous (fun n => n ≠ m) hU
    have hWfalse : ¬ W false := fun hwf => ((hWs ⟨false, hVf⟩).mpr hwf) rfl
    have hst_ne : s.toFun ⟨true, hVt⟩ ≠ m := by
      intro heq
      have h1 := hs ⟨true, hVt⟩
      have h2 := hs ⟨false, hVf⟩
      rw [heq] at h1
      have htf : true = false := h1.symm.trans h2
      exact Bool.noConfusion htf
    have hWtrue : W true := (hWs ⟨true, hVt⟩).mp hst_ne
    exact hWfalse (hW.mpr hWtrue)

/-! ### Part 3: Simplicial sets, epimorphisms, and subcanonicity -/

private def sieveSSet : SSet.{u} where
  obj n := ULift.{u} (∀ m : Nat, MonoMap m n → Prop)
  map α s := ULift.up (fun k β => s.down k (MonoMap.comp α β))
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

private lemma sset_epi_iff_surj {X Y : SSet.{u}} (f : SSetHom X Y) :
    IsEpi SSetCat f ↔ ∀ (n : Nat) (y : Y.obj n), ∃ x : X.obj n, f.app n x = y := by
  constructor
  · intro hf n y
    let g₁ : SSetHom Y sieveSSet.{u} :=
      { app := fun _ _ => ULift.up (fun _ _ => True)
        natural := fun _ _ => rfl }
    let g₂ : SSetHom Y sieveSSet.{u} :=
      { app := fun k z => ULift.up (fun m α => ∃ x : X.obj m, f.app m x = Y.map α z)
        natural := fun {k l} γ z => by
          apply congrArg ULift.up
          funext m β
          exact propext ⟨fun ⟨x, hx⟩ => ⟨x, hx.trans (Y.map_comp γ β z).symm⟩,
                         fun ⟨x, hx⟩ => ⟨x, hx.trans (Y.map_comp γ β z)⟩⟩ }
    have hcomp : SSetCat.comp g₁ f = SSetCat.comp g₂ f := by
      apply ssetHom_ext
      intro k x
      apply congrArg ULift.up
      funext m α
      exact propext ⟨fun _ => ⟨X.map α x, f.natural α x⟩, fun _ => trivial⟩
    have h12 : g₁ = g₂ := hf g₁ g₂ hcomp
    have hpt := congrFun (congrFun (congrArg ULift.down (congrFun (congrArg (fun φ : SSetHom Y sieveSSet.{u} => φ.app n) h12) y)) n) (MonoMap.id n)
    change True = (∃ x : X.obj n, f.app n x = Y.map (MonoMap.id n) y) at hpt
    have hex : ∃ x : X.obj n, f.app n x = Y.map (MonoMap.id n) y := hpt ▸ trivial
    obtain ⟨x, hx⟩ := hex
    rw [Y.map_id] at hx
    exact ⟨x, hx⟩
  · intro hsurj Z g₁ g₂ hcomp
    apply ssetHom_ext
    intro n y
    obtain ⟨x, rfl⟩ := hsurj n y
    exact congrFun (congrArg (fun φ : SSetHom X Z => φ.app n) hcomp) x

private abbrev ssetPullbackObj {X Y Z : SSet.{u}}
    (f : SSetHom X Y) (g : SSetHom Z Y) : SSet.{u} where
  obj n := {p : X.obj n × Z.obj n // f.app n p.1 = g.app n p.2}
  map α p := ⟨(X.map α p.1.1, Z.map α p.1.2), by
    rw [f.natural, g.natural, p.2]⟩
  map_id n p := by
    cases p with
    | mk q hq =>
      cases q
      apply Subtype.ext
      simp [X.map_id, Z.map_id]
  map_comp g' f' p := by
    cases p with
    | mk q hq =>
      cases q
      apply Subtype.ext
      simp [X.map_comp, Z.map_comp]

private def ssetPullbackP1 {X Y Z : SSet.{u}}
    (f : SSetHom X Y) (g : SSetHom Z Y) : SSetHom (ssetPullbackObj f g) X where
  app _ p := p.1.1
  natural _ _ := rfl

private def ssetPullbackP2 {X Y Z : SSet.{u}}
    (f : SSetHom X Y) (g : SSetHom Z Y) : SSetHom (ssetPullbackObj f g) Z where
  app _ p := p.1.2
  natural _ _ := rfl

private lemma ssetPullback_isPullback {X Y Z : SSet.{u}}
    (f : SSetHom X Y) (g : SSetHom Z Y) :
    IsPullback SSetCat f g (ssetPullbackP1 f g) (ssetPullbackP2 f g) := by
  refine ⟨ssetHom_ext fun _ p => p.2, fun {W} q₁ q₂ hcomm => ?_⟩
  have hpt : ∀ n w, f.app n (q₁.app n w) = g.app n (q₂.app n w) :=
    fun n w => congrFun (congrArg (fun φ : SSetHom W Y => φ.app n) hcomm) w
  let u : SSetHom W (ssetPullbackObj f g) :=
    { app := fun n w => ⟨(q₁.app n w, q₂.app n w), hpt n w⟩
      natural := fun α w => Subtype.ext (Prod.ext (q₁.natural α w) (q₂.natural α w)) }
  refine ⟨u, ⟨rfl, rfl⟩, fun u' ⟨hu1, hu2⟩ => ssetHom_ext fun n w => Subtype.ext ?_⟩
  have h1 : (u'.app n w).1.1 = q₁.app n w :=
    congrFun (congrArg (fun φ : SSetHom W X => φ.app n) hu1) w
  have h2 : (u'.app n w).1.2 = q₂.app n w :=
    congrFun (congrArg (fun φ : SSetHom W Z => φ.app n) hu2) w
  cases h : (u'.app n w).1
  rw [h] at h1 h2
  exact Prod.ext h1 h2

private def epiPretop : SingletonPretop SSetCat.{u} where
  Cov f := IsEpi SSetCat f
  iso_mem f hf := by
    obtain ⟨g, _, hfg⟩ := hf
    intro Z u₁ u₂ hu
    have h1 := congrArg (fun φ => SSetCat.comp φ g) hu
    change SSetCat.comp (SSetCat.comp u₁ f) g = SSetCat.comp (SSetCat.comp u₂ f) g at h1
    rw [SSetCat.comp_assoc, hfg, SSetCat.comp_id, SSetCat.comp_assoc, hfg, SSetCat.comp_id] at h1
    exact h1
  comp_mem {X Y Z} {f} {g} hf hg W u₁ u₂ hu :=
    hg u₁ u₂ (hf _ _ (by rw [← SSetCat.comp_assoc, ← SSetCat.comp_assoc]; exact hu))
  pullback_mem {X Y Z P} {f} {g} {p₁} {p₂} hf hpb := by
    obtain ⟨φ, ⟨ψ, _, hφψ⟩, _, hφ2⟩ := pullback_iso hpb (ssetPullback_isPullback f g)
    rw [sset_epi_iff_surj] at hf ⊢
    intro n z
    obtain ⟨x, hx⟩ := hf n (g.app n z)
    refine ⟨ψ.app n ⟨(x, z), hx⟩, ?_⟩
    have h2 : p₂.app n (ψ.app n ⟨(x, z), hx⟩) =
        (ssetPullbackP2 f g).app n (φ.app n (ψ.app n ⟨(x, z), hx⟩)) := by
      rw [← hφ2]
    rw [h2]
    have hφψ' : φ.app n (ψ.app n ⟨(x, z), hx⟩) = ⟨(x, z), hx⟩ :=
      congrFun (congrArg (fun χ : SSetHom (ssetPullbackObj f g) (ssetPullbackObj f g) => χ.app n) hφψ) _
    rw [hφψ']
    rfl

private lemma subcanonical_iff_epi (P : SingletonPretop SSetCat.{u}) :
    IsSubcanonical P ↔ ∀ {X Y : SSet.{u}} (f : SSetHom X Y), P.Cov f → IsEpi SSetCat f := by
  constructor
  · intro hsub X Y f hf Z g₁ g₂ hg
    let h := SSetCat.comp g₁ f
    have hker : SSetCat.comp h (ssetKernelP1 f) = SSetCat.comp h (ssetKernelP2 f) := by
      apply ssetHom_ext
      intro n p
      change g₁.app n (f.app n p.1.1) = g₁.app n (f.app n p.1.2)
      rw [p.2]
    obtain ⟨g, _, huniq⟩ := hsub f hf h hker
    exact (huniq g₁ rfl).trans (huniq g₂ hg.symm).symm
  · intro hepi X Y Z f hf h hker
    have hfepi : IsEpi SSetCat f := hepi f hf
    have hsurj := (sset_epi_iff_surj f).mp hfepi
    have hkerpt : ∀ n x₁ x₂, f.app n x₁ = f.app n x₂ → h.app n x₁ = h.app n x₂ := by
      intro n x₁ x₂ hx
      exact congrFun (congrArg (fun φ : SSetHom (ssetKernelObj f) Z => φ.app n) hker) ⟨(x₁, x₂), hx⟩
    let g : SSetHom Y Z :=
      { app := fun n y => h.app n (Classical.choose (hsurj n y))
        natural := fun {m n} α y => by
          have hx : f.app n (Classical.choose (hsurj n y)) = y :=
            Classical.choose_spec (hsurj n y)
          have hxm : f.app m (Classical.choose (hsurj m (Y.map α y))) = Y.map α y :=
            Classical.choose_spec (hsurj m (Y.map α y))
          have hfx : f.app m (X.map α (Classical.choose (hsurj n y))) =
              f.app m (Classical.choose (hsurj m (Y.map α y))) := by
            rw [f.natural, hx, hxm]
          rw [← h.natural α (Classical.choose (hsurj n y))]
          exact (hkerpt m _ _ hfx).symm }
    have hgf : SSetCat.comp g f = h := by
      apply ssetHom_ext
      intro n x
      exact hkerpt n (Classical.choose (hsurj n (f.app n x))) x
        (Classical.choose_spec (hsurj n (f.app n x)))
    exact ⟨g, hgf, fun g' hg' => hfepi g' g (hg'.trans hgf.symm)⟩

/-! ### Part 4: Induced pretopologies on `SSetCat` along `R : SSetCat → TopCat` -/

private lemma ssetProd_isProduct (B F : SSet.{u}) :
    IsProduct SSetCat (ssetFst B F)
      { app := fun _ p => p.2, natural := fun _ _ => rfl } := by
  intro W q₁ q₂
  let u : SSetHom W (ssetProd B F) :=
    { app := fun n w => (q₁.app n w, q₂.app n w)
      natural := fun α w => Prod.ext (q₁.natural α w) (q₂.natural α w) }
  refine ⟨u, ⟨rfl, rfl⟩, fun u' ⟨hu1, hu2⟩ => ssetHom_ext fun n w => ?_⟩
  have h1 : (u'.app n w).1 = q₁.app n w :=
    congrFun (congrArg (fun φ : SSetHom W B => φ.app n) hu1) w
  have h2 : (u'.app n w).2 = q₂.app n w :=
    congrFun (congrArg (fun φ : SSetHom W F => φ.app n) hu2) w
  cases h : u'.app n w
  rw [h] at h1 h2
  exact Prod.ext h1 h2

private lemma prodFst_openSurj_and_locallySplit {X Y : TopSpace.{u}} (hY : Nonempty Y.Carrier) :
    IsOpenSurj (prodFst X Y) ∧ IsLocallySplit (prodFst X Y) := by
  obtain ⟨y₀⟩ := hY
  refine ⟨⟨fun x => ⟨(x, y₀), rfl⟩, fun W hW => top_isOpen_iff_nbhd _ (fun x ⟨p, hWp, hpx⟩ => ?_)⟩, ?_⟩
  · obtain ⟨U, V, hU, _, hpU, hpV, hUV⟩ := hW p hWp
    refine ⟨U, hU, hpx ▸ hpU, fun x' hx' => ⟨(x', p.2), hUV (x', p.2) hx' hpV, rfl⟩⟩
  · intro _
    refine ⟨fun _ => True, X.isOpen_univ, trivial,
      ⟨fun v => (v.1, y₀), fun O hO => ?_⟩, fun _ => rfl⟩
    refine ⟨fun x => O (x, y₀), top_isOpen_iff_nbhd _ (fun x hOx => ?_), fun _ => Iff.rfl⟩
    obtain ⟨U, V, hU, _, hxU, hyV, hUV⟩ := hO (x, y₀) hOx
    exact ⟨U, hU, hxU, fun x' hx' => hUV (x', y₀) hx' hyV⟩

private lemma splitEpi_locallySplit {X Y : TopSpace.{u}} (f : ContMap X Y)
    (hf : IsSplitEpi TopCat f) : IsLocallySplit f := by
  obtain ⟨s, hfs⟩ := hf
  have hfs' : ∀ y, f.toFun (s.toFun y) = y := fun y => congrFun (congrArg ContMap.toFun hfs) y
  intro _
  exact ⟨fun _ => True, Y.isOpen_univ, trivial,
    ⟨fun v => s.toFun v.1, fun U hU => ⟨fun y' => U (s.toFun y'), s.continuous U hU, fun _ => Iff.rfl⟩⟩,
    fun v => hfs' v.1⟩

private lemma locallySplit_surj {X Y : TopSpace.{u}} {f : ContMap X Y} (hf : IsLocallySplit f) :
    ∀ y, ∃ x, f.toFun x = y := by
  intro y
  obtain ⟨V, _, hVy, s, hs⟩ := hf y
  exact ⟨s.toFun ⟨y, hVy⟩, hs ⟨y, hVy⟩⟩


end OMA.S_mo_65405

open OMA.S_mo_65405 in
theorem OMA.solution : type_of% @OMA.S_mo_65405.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) General pullback pretopology theorem
    intro C D R hR J
    exact ⟨pullbackPretop R hR J, fun _ => Iff.rfl⟩
  · -- (2) Topological singleton pretopologies and strict incomparability
    exact ⟨⟨openSurjPretop, fun _ => Iff.rfl⟩,
           ⟨locallySplitPretop, fun _ => Iff.rfl⟩,
           ⟨localHomeoSurjPretop, fun _ => Iff.rfl⟩,
           fun f hf => localHomeoSurj_imp_openSurj_and_locallySplit f hf,
           locallySplit_not_openSurj,
           openSurj_not_locallySplit⟩
  · -- (3) Simplicial epimorphisms and exact characterization of subcanonicity
    exact ⟨fun f => sset_epi_iff_surj f,
           ⟨epiPretop, fun _ => Iff.rfl⟩,
           fun P => subcanonical_iff_epi P⟩
  · -- (4) Induced pretopologies on sSet along pullback-preserving R : SSetCat → TopCat
    intro R hR
    let P_open := pullbackPretop R hR openSurjPretop
    let P_split := pullbackPretop R hR locallySplitPretop
    let P_lh := pullbackPretop R hR localHomeoSurjPretop
    refine ⟨P_open, P_split, P_lh,
      fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
    · -- Split epimorphisms lie in P_split
      intro X Y f ⟨s, hfs⟩
      apply splitEpi_locallySplit (R.map f)
      refine ⟨R.map s, ?_⟩
      rw [← R.map_comp, hfs, R.map_id]
    · -- Trivial simplicial bundle projections B × F → B lie in P_open ∩ P_split
      intro hProd hNonempty B F hF0
      have hRProd : IsProduct TopCat (R.map (ssetFst B F)) (R.map { app := fun _ p => p.2, natural := fun _ _ => rfl }) :=
        hProd (ssetProd_isProduct B F)
      obtain ⟨φ, hφiso, hφ1, _⟩ := product_iso hRProd (prodTop_isProduct (R.obj B) (R.obj F))
      have hFtop : Nonempty (R.obj F).Carrier := hNonempty F hF0
      obtain ⟨hOpen, hSplit⟩ := prodFst_openSurj_and_locallySplit (X := R.obj B) hFtop
      change IsOpenSurj (R.map (ssetFst B F)) ∧ IsLocallySplit (R.map (ssetFst B F))
      rw [← hφ1]
      exact ⟨openSurj_comp (openSurj_of_iso φ hφiso) hOpen,
             locallySplit_comp (locallySplit_of_iso φ hφiso) hSplit⟩
    · -- Subcanonicity when R reflects surjectivity on simplices
      intro hRefl
      constructor
      · rw [subcanonical_iff_epi]
        intro X Y f hf
        rw [sset_epi_iff_surj]
        exact hRefl f hf.1
      · rw [subcanonical_iff_epi]
        intro X Y f hf
        rw [sset_epi_iff_surj]
        exact hRefl f (locallySplit_surj hf)

