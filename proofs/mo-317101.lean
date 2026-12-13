import OMAStatements.S_mo_317101

namespace MO317101Proof
open OMA.S_mo_317101

/-! ### Section 0: Extensionality and Basic Helpers -/

private theorem LocalSection.ext {X : TopSpace} {E : TopSpace} {pi : E.Carrier → X.Carrier}
    {U : OpenSet X} {s₁ s₂ : LocalSection E pi U}
    (h : ∀ x hx, s₁.toFun x hx = s₂.toFun x hx) : s₁ = s₂ := by
  cases s₁; cases s₂
  congr 1
  funext x hx
  exact h x hx

private theorem EtHom.ext {X : TopSpace} {E₁ E₂ : EtSpace X} {f g : EtHom E₁ E₂}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

private theorem PresheafHom.ext {X : TopSpace} {C : Cat.{0}} {F G : Presheaf X C}
    {f g : PresheafHom F G} (h : ∀ U, f.app U = g.app U) : f = g := by
  cases f; cases g
  congr 1
  funext U
  exact h U

private theorem RepEtHom.ext {X : TopSpace} {C : Cat.{0}} {Φ Ψ : RepEtObj X C}
    {f g : RepEtHom Φ Ψ} (h : ∀ T, f.app T = g.app T) : f = g := by
  cases f; cases g
  congr 1
  funext T
  exact h T

private theorem AbHom.ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  congr 1
  funext x
  exact h x

private theorem isOpen_of_local {X : TopSpace} {P : X.Carrier → Prop}
    (hloc : ∀ x, P x → ∃ O : OpenSet X, O.mem x ∧ ∀ y, O.mem y → P y) : X.IsOpen P := by
  let Idx := { x : X.Carrier // P x }
  let O : Idx → OpenSet X := fun q => Classical.choose (hloc q.1 q.2)
  have hO : ∀ q : Idx, (O q).mem q.1 ∧ ∀ y, (O q).mem y → P y :=
    fun q => Classical.choose_spec (hloc q.1 q.2)
  have hU : X.IsOpen (fun y => ∃ q : Idx, (O q).mem y) :=
    X.isOpen_sUnion (fun q => (O q).mem) (fun q => (O q).isOpen)
  have heq : (fun y => ∃ q : Idx, (O q).mem y) = P := by
    funext y
    exact propext ⟨fun ⟨q, hqy⟩ => (hO q).2 y hqy, fun hy => ⟨⟨y, hy⟩, (hO ⟨y, hy⟩).1⟩⟩
  exact heq ▸ hU

private theorem openSubset_refl {X : TopSpace} (U : OpenSet X) : OpenSubset U U :=
  fun _ h => h

private theorem openSubset_trans {X : TopSpace} {W V U : OpenSet X}
    (h₁ : OpenSubset W V) (h₂ : OpenSubset V U) : OpenSubset W U :=
  fun x hx => h₂ x (h₁ x hx)

private theorem openInter_left {X : TopSpace} (U V : OpenSet X) : OpenSubset (openInter U V) U :=
  fun _ h => h.1

private theorem openInter_right {X : TopSpace} (U V : OpenSet X) : OpenSubset (openInter U V) V :=
  fun _ h => h.2

private theorem sigma_snd_eq {α : Type 0} {P : α → Type 0} {x : α} {a b : P x}
    (h : (⟨x, a⟩ : Sigma P) = ⟨x, b⟩) : a = b := by
  cases h; rfl

private theorem psh_res_comp_app {X : TopSpace} (F : Presheaf X SetCat)
    {U V W : OpenSet X} (hVW : OpenSubset W V) (hUV : OpenSubset V U) (s : F.obj U) :
    F.res (openSubset_trans hVW hUV) s = F.res hVW (F.res hUV s) :=
  congrFun (F.res_comp hVW hUV) s

private theorem psh_res_id_app {X : TopSpace} (F : Presheaf X SetCat)
    (U : OpenSet X) (s : F.obj U) : F.res (openSubset_refl U) s = s :=
  congrFun (F.res_id U) s

private theorem pshHom_nat_app {X : TopSpace} {F G : Presheaf X SetCat}
    (f : PresheafHom F G) {U V : OpenSet X} (h : OpenSubset V U) (s : F.obj U) :
    G.res h (f.app U s) = f.app V (F.res h s) :=
  congrFun (f.nat h) s

private theorem sheaf_set_sep {X : TopSpace} (H : Sheaf X SetCat)
    {U : OpenSet X} (cov : OpenCover U) {s₁ s₂ : H.psh.obj U}
    (h : ∀ i : cov.Idx, H.psh.res (cov.sub i) s₁ = H.psh.res (cov.sub i) s₂) :
    s₁ = s₂ := by
  let g : (i : cov.Idx) → SetCat.Hom PUnit (H.psh.obj (cov.sets i)) :=
    fun i _ => H.psh.res (cov.sub i) s₁
  have hmatch : IsMatchingFamily H.psh cov PUnit g := by
    intro i j
    funext _
    exact (psh_res_comp_app H.psh (openInter_left _ _) (cov.sub i) s₁).symm.trans
      (psh_res_comp_app H.psh (openInter_right _ _) (cov.sub j) s₁)
  rcases H.isSheaf U cov PUnit g hmatch with ⟨s, _, huniq⟩
  have hs1 : (fun _ : PUnit => s₁) = s := huniq (fun _ => s₁) (fun _ => rfl)
  have hs2 : (fun _ : PUnit => s₂) = s := huniq (fun _ => s₂) (fun i => funext fun _ => (h i).symm)
  exact congrFun (hs1.trans hs2.symm) PUnit.unit

private theorem sheaf_set_glue {X : TopSpace} (H : Sheaf X SetCat)
    {U : OpenSet X} (cov : OpenCover U)
    (g : (i : cov.Idx) → H.psh.obj (cov.sets i))
    (hmatch : ∀ i j,
      H.psh.res (U := cov.sets i) (V := openInter (cov.sets i) (cov.sets j)) (openInter_left _ _) (g i) =
      H.psh.res (U := cov.sets j) (V := openInter (cov.sets i) (cov.sets j)) (openInter_right _ _) (g j)) :
    ∃ s : H.psh.obj U, ∀ i : cov.Idx, H.psh.res (cov.sub i) s = g i := by
  have hm : IsMatchingFamily H.psh cov PUnit (fun i _ => g i) :=
    fun i j => funext fun _ => hmatch i j
  rcases H.isSheaf U cov PUnit (fun i _ => g i) hm with ⟨s, hs, _⟩
  exact ⟨s PUnit.unit, fun i => congrFun (hs i) PUnit.unit⟩

/-! ### Section 1: Classical Set-Valued Lazard–Godement Equivalence & Sheafification -/

private def GermRaw {X : TopSpace} (F : Presheaf X SetCat) (p : X.Carrier) : Type 0 :=
  Σ (U : OpenSet X), PLift (U.mem p) × F.obj U

private def germRawMk {X : TopSpace} {F : Presheaf X SetCat} {p : X.Carrier}
    (U : OpenSet X) (hp : U.mem p) (val : F.obj U) : GermRaw F p :=
  ⟨U, ⟨hp⟩, val⟩

private def GermRel {X : TopSpace} (F : Presheaf X SetCat) (p : X.Carrier)
    (g₁ g₂ : GermRaw F p) : Prop :=
  ∃ (W : OpenSet X) (_hW : W.mem p) (h₁ : OpenSubset W g₁.1) (h₂ : OpenSubset W g₂.1),
    F.res h₁ g₁.2.2 = F.res h₂ g₂.2.2

private def germSetoid {X : TopSpace} (F : Presheaf X SetCat) (p : X.Carrier) :
    Setoid (GermRaw F p) where
  r := GermRel F p
  iseqv :=
    { refl := fun g => ⟨g.1, g.2.1.down, openSubset_refl g.1, openSubset_refl g.1, rfl⟩
      symm := fun ⟨W, hW, h₁, h₂, heq⟩ => ⟨W, hW, h₂, h₁, heq.symm⟩
      trans := fun {g₁ g₂ g₃} ⟨W₁, hW₁, h₁₂, h₂₁, eq₁⟩ ⟨W₂, hW₂, h₂₃, h₃₂, eq₂⟩ => by
        let W := openInter W₁ W₂
        have hW : W.mem p := ⟨hW₁, hW₂⟩
        have sub₁ : OpenSubset W W₁ := openInter_left _ _
        have sub₂ : OpenSubset W W₂ := openInter_right _ _
        refine ⟨W, hW, openSubset_trans sub₁ h₁₂, openSubset_trans sub₂ h₃₂, ?_⟩
        rw [psh_res_comp_app F sub₁ h₁₂, eq₁, ← psh_res_comp_app F sub₁ h₂₁]
        rw [psh_res_comp_app F sub₂ h₃₂, ← eq₂, ← psh_res_comp_app F sub₂ h₂₃] }

private def Stalk {X : TopSpace} (F : Presheaf X SetCat) (p : X.Carrier) : Type 0 :=
  Quotient (germSetoid F p)

private def germMk {X : TopSpace} (F : Presheaf X SetCat) (p : X.Carrier)
    (U : OpenSet X) (hp : U.mem p) (s : F.obj U) : Stalk F p :=
  Quotient.mk (germSetoid F p) (germRawMk U hp s)

private theorem germMk_res {X : TopSpace} (F : Presheaf X SetCat) {U V : OpenSet X}
    (h : OpenSubset V U) (p : X.Carrier) (hp : V.mem p) (s : F.obj U) :
    germMk F p V hp (F.res h s) = germMk F p U (h p hp) s :=
  Quotient.sound ⟨V, hp, openSubset_refl V, h, psh_res_id_app F V (F.res h s)⟩

private def basicOpen {X : TopSpace} (F : Presheaf X SetCat) (U : OpenSet X) (s : F.obj U)
    (e : Sigma (Stalk F)) : Prop :=
  ∃ hx : U.mem e.1, e.2 = germMk F e.1 U hx s

private def etTop {X : TopSpace} (F : Presheaf X SetCat) : TopSpace where
  Carrier := Sigma (Stalk F)
  IsOpen V := ∀ e, V e →
    ∃ (U : OpenSet X) (s : F.obj U) (hx : U.mem e.1),
      e.2 = germMk F e.1 U hx s ∧ ∀ y, basicOpen F U s y → V y
  isOpen_univ := fun ⟨_, g⟩ _ =>
    Quotient.inductionOn g (fun ⟨U, ⟨hp⟩, s⟩ => ⟨U, s, hp, rfl, fun _ _ => trivial⟩)
  isOpen_inter := fun {V₁ V₂} hV₁ hV₂ e ⟨he₁, he₂⟩ => by
    rcases hV₁ e he₁ with ⟨U₁, s₁, hx₁, eq₁, sub₁⟩
    rcases hV₂ e he₂ with ⟨U₂, s₂, hx₂, eq₂, sub₂⟩
    rcases Quotient.exact (eq₁.symm.trans eq₂) with ⟨W, hW, h₁, h₂, hEq⟩
    refine ⟨W, F.res h₁ s₁, hW, eq₁.trans (germMk_res F h₁ e.1 hW s₁).symm, ?_⟩
    intro y ⟨hy, heqy⟩
    refine ⟨sub₁ y ⟨h₁ y.1 hy, heqy.trans (germMk_res F h₁ y.1 hy s₁)⟩, ?_⟩
    refine sub₂ y ⟨h₂ y.1 hy, ?_⟩
    dsimp only [germRawMk] at hEq
    erw [heqy, hEq, germMk_res F h₂ y.1 hy s₂]; rfl
  isOpen_sUnion := fun _ hS e ⟨i, hei⟩ => by
    rcases hS i e hei with ⟨U, s, hx, eq, sub⟩
    exact ⟨U, s, hx, eq, fun y hy => ⟨i, sub y hy⟩⟩

private theorem basicOpen_isOpen {X : TopSpace} (F : Presheaf X SetCat)
    (U : OpenSet X) (s : F.obj U) : (etTop F).IsOpen (basicOpen F U s) :=
  fun _ ⟨hx, heq⟩ => ⟨U, s, hx, heq, fun _ hy => hy⟩

private def germSection {X : TopSpace} (F : Presheaf X SetCat) (U : OpenSet X) (s : F.obj U) :
    LocalSection (etTop F) Sigma.fst U where
  toFun x hx := ⟨x, germMk F x U hx s⟩
  is_sect _ _ := rfl
  cont V := isOpen_of_local fun x ⟨hx, hVx⟩ => by
    rcases V.isOpen ⟨x, germMk F x U hx s⟩ hVx with ⟨U', s', hx', hEq, hSub⟩
    rcases Quotient.exact hEq with ⟨W, hW, hWU, hWU', hRes⟩
    refine ⟨W, hW, fun y hy => ⟨hWU y hy, hSub ⟨y, germMk F y U (hWU y hy) s⟩ ⟨hWU' y hy, ?_⟩⟩⟩
    dsimp only [germRawMk] at hRes
    erw [← germMk_res F hWU y hy s, hRes, germMk_res F hWU' y hy s']; rfl

private def etSpaceOf {X : TopSpace} (F : Presheaf X SetCat) : EtSpace X where
  space := etTop F
  pi := Sigma.fst
  pi_cont U := fun ⟨p, g⟩ hp => by
    refine Quotient.inductionOn g (fun ⟨V, ⟨hVp⟩, s⟩ => ?_)
    let W := openInter U V
    have hW : W.mem p := ⟨hp, hVp⟩
    refine ⟨W, F.res (openInter_right _ _) s, hW,
      (germMk_res F (openInter_right _ _) p hW s).symm, fun y ⟨hy, _⟩ => hy.1⟩
  local_homeo e := by
    rcases e with ⟨p, g⟩
    refine Quotient.inductionOn g (fun ⟨U, ⟨hp⟩, s⟩ => ?_)
    refine ⟨U, germSection F U s, hp, rfl, ?_⟩
    have heq : (fun y : Sigma (Stalk F) => ∃ hy : U.mem y.1,
        (germSection F U s).toFun y.1 hy = y) = basicOpen F U s := by
      funext ⟨q, h⟩
      refine propext ⟨fun ⟨hq, hEq⟩ => ⟨hq, (sigma_snd_eq hEq).symm⟩,
        fun ⟨hq, hEq⟩ => ⟨hq, congrArg (Sigma.mk q) hEq.symm⟩⟩
    exact heq ▸ basicOpen_isOpen F U s

private def etMapOf {X : TopSpace} {F G : Presheaf X SetCat} (f : PresheafHom F G) :
    EtHom (etSpaceOf F) (etSpaceOf G) where
  toFun e := ⟨e.1, Quotient.lift (s := germSetoid F e.1)
    (fun g => germMk G e.1 g.1 g.2.1.down (f.app g.1 g.2.2))
    (fun _ _ ⟨W, hW, h₁, h₂, hEq⟩ => by
      refine Quotient.sound ⟨W, hW, h₁, h₂, ?_⟩
      dsimp only [germRawMk]
      erw [pshHom_nat_app f h₁, pshHom_nat_app f h₂, hEq]) e.2⟩
  over _ := rfl
  cont V := by
    intro ⟨p, g⟩ hV
    refine Quotient.inductionOn g (fun ⟨U, ⟨hp⟩, s⟩ hV => ?_) hV
    rcases V.isOpen ⟨p, germMk G p U hp (f.app U s)⟩ hV with ⟨U', t', hp', hEq, hSub⟩
    rcases Quotient.exact hEq with ⟨W, hW, hWU, hWU', hRes⟩
    refine ⟨W, F.res hWU s, hW, (germMk_res F hWU p hW s).symm, ?_⟩
    intro ⟨q, _⟩ ⟨hqW, heq⟩
    rw [heq]
    refine hSub ⟨q, germMk G q W hqW (f.app W (F.res hWU s))⟩ ⟨hWU' q hqW, ?_⟩
    dsimp only [germRawMk] at hRes
    erw [← pshHom_nat_app f hWU s, hRes, germMk_res G hWU' q hqW t']; rfl

private def etFunctor (X : TopSpace) : Functor (PshCat X SetCat) (EtCat X) where
  obj F := etSpaceOf F
  map f := etMapOf f
  map_id _ := EtHom.ext (funext fun ⟨_, g⟩ => Quotient.inductionOn g (fun ⟨_, ⟨_⟩, _⟩ => rfl))
  map_comp _ _ := EtHom.ext (funext fun ⟨_, h⟩ => Quotient.inductionOn h (fun ⟨_, ⟨_⟩, _⟩ => rfl))

private theorem sectPresheaf_isSheaf {X : TopSpace} (E : EtSpace X) :
    IsSheaf (sectPresheaf E) := by
  intro U cov T g hmatch
  have hcompat : ∀ (t : T) (i j : cov.Idx) (x : X.Carrier)
      (hi : (cov.sets i).mem x) (hj : (cov.sets j).mem x),
      (g i t).toFun x hi = (g j t).toFun x hj := by
    intro t i j x hi hj
    exact congrFun (congrFun (congrArg LocalSection.toFun (congrFun (hmatch i j) t)) x) ⟨hi, hj⟩
  let glueSec : T → LocalSection E.space E.pi U := fun t =>
    { toFun := fun x hx =>
        let i := Classical.choose (cov.cover x hx)
        (g i t).toFun x (Classical.choose_spec (cov.cover x hx))
      is_sect := fun x hx =>
        (g (Classical.choose (cov.cover x hx)) t).is_sect x
          (Classical.choose_spec (cov.cover x hx))
      cont := fun V => by
        have hU : X.IsOpen (fun x => ∃ i : cov.Idx,
            ∃ hi : (cov.sets i).mem x, V.mem ((g i t).toFun x hi)) :=
          X.isOpen_sUnion (fun i x => ∃ hi : (cov.sets i).mem x, V.mem ((g i t).toFun x hi))
            (fun i => (g i t).cont V)
        have heq : (fun x => ∃ i : cov.Idx,
            ∃ hi : (cov.sets i).mem x, V.mem ((g i t).toFun x hi)) =
            (fun x => ∃ hx : U.mem x,
              V.mem ((g (Classical.choose (cov.cover x hx)) t).toFun x
                (Classical.choose_spec (cov.cover x hx)))) := by
          funext x
          refine propext ⟨fun ⟨i, hi, hV⟩ => ⟨cov.sub i x hi, ?_⟩, fun ⟨hx, hV⟩ => ?_⟩
          · rw [hcompat t (Classical.choose (cov.cover x (cov.sub i x hi))) i x
              (Classical.choose_spec (cov.cover x (cov.sub i x hi))) hi]
            exact hV
          · exact ⟨Classical.choose (cov.cover x hx),
              Classical.choose_spec (cov.cover x hx), hV⟩
        exact heq ▸ hU }
  refine ⟨glueSec, fun i => funext fun t => LocalSection.ext fun x hi => ?_, ?_⟩
  · exact hcompat t (Classical.choose (cov.cover x (cov.sub i x hi))) i x
      (Classical.choose_spec (cov.cover x (cov.sub i x hi))) hi
  · intro s' hs'
    funext t
    apply LocalSection.ext
    intro x hx
    let i := Classical.choose (cov.cover x hx)
    have hi : (cov.sets i).mem x := Classical.choose_spec (cov.cover x hx)
    exact congrFun (congrFun (congrArg LocalSection.toFun (congrFun (hs' i) t)) x) hi

private def gammaFunctor (X : TopSpace) : Functor (EtCat X) (ShCat X SetCat) where
  obj E := ⟨sectPresheaf E, sectPresheaf_isSheaf E⟩
  map f := (sectFunctor X).map f
  map_id _ := rfl
  map_comp _ _ := rfl

private def etUnit {X : TopSpace} (F : Presheaf X SetCat) :
    PresheafHom F (sectPresheaf (etSpaceOf F)) where
  app U s := germSection F U s
  nat h := funext fun s => LocalSection.ext fun x hx => congrArg (Sigma.mk x) (germMk_res F h x hx s).symm

private theorem section_local_germ {X : TopSpace} (F : Presheaf X SetCat)
    {U : OpenSet X} (σ : LocalSection (etSpaceOf F).space (etSpaceOf F).pi U)
    (x : X.Carrier) (hx : U.mem x) :
    ∃ (W : OpenSet X) (_hW : W.mem x) (hWU : OpenSubset W U) (s : F.obj W),
      ∀ y (hy : W.mem y), σ.toFun y (hWU y hy) = ⟨y, germMk F y W hy s⟩ := by
  have hpi : (σ.toFun x hx).1 = x := σ.is_sect x hx
  rcases hσ : σ.toFun x hx with ⟨p, g⟩
  have hp : p = x := by rw [← hpi, hσ]
  subst hp
  refine Quotient.inductionOn g (fun ⟨V, ⟨hVp⟩, t⟩ hσ => ?_) hσ
  let B : OpenSet (etSpaceOf F).space := ⟨basicOpen F V t, basicOpen_isOpen F V t⟩
  let W : OpenSet X := openInter V ⟨fun y => ∃ hy : U.mem y, B.mem (σ.toFun y hy), σ.cont B⟩
  have hWx : W.mem p := ⟨hVp, hx, by rw [hσ]; exact ⟨hVp, rfl⟩⟩
  have hWU : OpenSubset W U := fun _ hy => hy.2.1
  have hWV : OpenSubset W V := fun _ hy => hy.1
  refine ⟨W, hWx, hWU, F.res hWV t, fun y hy => ?_⟩
  have hB : basicOpen F V t (σ.toFun y (hWU y hy)) := hy.2.2
  have hpiy : (σ.toFun y (hWU y hy)).1 = y := σ.is_sect y (hWU y hy)
  rcases hσy : σ.toFun y (hWU y hy) with ⟨q, gq⟩
  have hq : q = y := by rw [← hpiy, hσy]
  subst hq
  rw [hσy] at hB
  exact congrArg (Sigma.mk q) (hB.2.trans (germMk_res F hWV q hy t).symm)

private theorem etUnit_isSheafification {X : TopSpace} (F : Presheaf X SetCat) :
    IsSheafification F ((gammaFunctor X).obj (etSpaceOf F)) (etUnit F) := by
  intro H f
  have hloc_glue : ∀ (U : OpenSet X) (σ : LocalSection (etSpaceOf F).space (etSpaceOf F).pi U),
      ∃ h : H.psh.obj U,
        ∀ (W : OpenSet X) (hWU : OpenSubset W U) (s : F.obj W),
          (∀ y (hy : W.mem y), σ.toFun y (hWU y hy) = ⟨y, germMk F y W hy s⟩) →
            H.psh.res hWU h = f.app W s := by
    intro U σ
    let Idx := { x : X.Carrier // U.mem x }
    let covW : Idx → OpenSet X := fun q => Classical.choose (section_local_germ F σ q.1 q.2)
    have hcovSpec : ∀ q : Idx,
        ∃ (_hW : (covW q).mem q.1) (hWU : OpenSubset (covW q) U) (s : F.obj (covW q)),
          ∀ y (hy : (covW q).mem y), σ.toFun y (hWU y hy) = ⟨y, germMk F y (covW q) hy s⟩ :=
      fun q => Classical.choose_spec (section_local_germ F σ q.1 q.2)
    let hWmem : ∀ q : Idx, (covW q).mem q.1 := fun q => Classical.choose (hcovSpec q)
    let hWU : ∀ q : Idx, OpenSubset (covW q) U :=
      fun q => Classical.choose (Classical.choose_spec (hcovSpec q))
    let sLoc : ∀ q : Idx, F.obj (covW q) :=
      fun q => Classical.choose (Classical.choose_spec (Classical.choose_spec (hcovSpec q)))
    have hsLoc : ∀ (q : Idx) (y : X.Carrier) (hy : (covW q).mem y),
        σ.toFun y (hWU q y hy) = ⟨y, germMk F y (covW q) hy (sLoc q)⟩ :=
      fun q => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcovSpec q)))
    let cov : OpenCover U :=
      { Idx := Idx
        sets := covW
        sub := hWU
        cover := fun x hx => ⟨⟨x, hx⟩, hWmem ⟨x, hx⟩⟩ }
    have hpair : ∀ (W₁ W₂ : OpenSet X) (h₁ : OpenSubset W₁ U) (h₂ : OpenSubset W₂ U)
        (s₁ : F.obj W₁) (s₂ : F.obj W₂),
        (∀ y (hy : W₁.mem y), σ.toFun y (h₁ y hy) = ⟨y, germMk F y W₁ hy s₁⟩) →
        (∀ y (hy : W₂.mem y), σ.toFun y (h₂ y hy) = ⟨y, germMk F y W₂ hy s₂⟩) →
        H.psh.res (U := W₁) (V := openInter W₁ W₂) (openInter_left _ _) (f.app W₁ s₁) =
        H.psh.res (U := W₂) (V := openInter W₁ W₂) (openInter_right _ _) (f.app W₂ s₂) := by
      intro W₁ W₂ h₁ h₂ s₁ s₂ hs₁ hs₂
      have hagree : ∀ z, (openInter W₁ W₂).mem z →
          ∃ (Z : OpenSet X) (_hZ : Z.mem z) (hZsub : OpenSubset Z (openInter W₁ W₂)),
            F.res (openSubset_trans hZsub (openInter_left _ _)) s₁ =
            F.res (openSubset_trans hZsub (openInter_right _ _)) s₂ := by
        intro z ⟨hz₁, hz₂⟩
        have heq : germMk F z W₁ hz₁ s₁ = germMk F z W₂ hz₂ s₂ :=
          sigma_snd_eq ((hs₁ z hz₁).symm.trans (hs₂ z hz₂))
        rcases Quotient.exact heq with ⟨Z, hZ, hZ₁, hZ₂, hRes⟩
        exact ⟨Z, hZ, fun w hw => ⟨hZ₁ w hw, hZ₂ w hw⟩, hRes⟩
      let ZIdx := { z : X.Carrier // (openInter W₁ W₂).mem z }
      let Zset : ZIdx → OpenSet X := fun q => Classical.choose (hagree q.1 q.2)
      have hZspec : ∀ q : ZIdx, ∃ (_hZ : (Zset q).mem q.1)
          (hZsub : OpenSubset (Zset q) (openInter W₁ W₂)),
            F.res (openSubset_trans hZsub (openInter_left _ _)) s₁ =
            F.res (openSubset_trans hZsub (openInter_right _ _)) s₂ :=
        fun q => Classical.choose_spec (hagree q.1 q.2)
      let Zcov : OpenCover (openInter W₁ W₂) :=
        { Idx := ZIdx
          sets := Zset
          sub := fun q => Classical.choose (Classical.choose_spec (hZspec q))
          cover := fun z hz => ⟨⟨z, hz⟩, Classical.choose (hZspec ⟨z, hz⟩)⟩ }
      apply sheaf_set_sep H Zcov
      intro q
      rw [← psh_res_comp_app H.psh, ← psh_res_comp_app H.psh,
        pshHom_nat_app f, pshHom_nat_app f]
      exact congrArg (f.app (Zset q)) (Classical.choose_spec (Classical.choose_spec (hZspec q)))
    have hmatch : ∀ i j : cov.Idx,
        H.psh.res (U := cov.sets i) (V := openInter (cov.sets i) (cov.sets j)) (openInter_left _ _)
          (f.app (covW i) (sLoc i)) =
        H.psh.res (U := cov.sets j) (V := openInter (cov.sets i) (cov.sets j)) (openInter_right _ _)
          (f.app (covW j) (sLoc j)) :=
      fun i j => hpair (covW i) (covW j) (hWU i) (hWU j) (sLoc i) (sLoc j) (hsLoc i) (hsLoc j)
    rcases sheaf_set_glue H cov (fun i => f.app (covW i) (sLoc i)) hmatch with ⟨h, hh⟩
    refine ⟨h, fun W hWsub s hs => ?_⟩
    let Wcov : OpenCover W :=
      { Idx := cov.Idx
        sets := fun i => openInter W (covW i)
        sub := fun _ _ hx => hx.1
        cover := fun x hx => ⟨⟨x, hWsub x hx⟩, hx, hWmem ⟨x, hWsub x hx⟩⟩ }
    apply sheaf_set_sep H Wcov
    intro i
    rw [← psh_res_comp_app H.psh (Wcov.sub i) hWsub h]
    have h1 : H.psh.res (openSubset_trans (Wcov.sub i) hWsub) h =
        H.psh.res (U := covW i) (V := openInter W (covW i)) (openInter_right _ _)
          (H.psh.res (cov.sub i) h) :=
      psh_res_comp_app H.psh (openInter_right _ _) (cov.sub i) h
    rw [h1, hh i]
    exact (hpair W (covW i) hWsub (hWU i) s (sLoc i) hs (hsLoc i)).symm
  let uApp : (U : OpenSet X) → LocalSection (etSpaceOf F).space (etSpaceOf F).pi U → H.psh.obj U :=
    fun U σ => Classical.choose (hloc_glue U σ)
  have huSpec : ∀ (U : OpenSet X) (σ : LocalSection (etSpaceOf F).space (etSpaceOf F).pi U)
      (W : OpenSet X) (hWU : OpenSubset W U) (s : F.obj W),
      (∀ y (hy : W.mem y), σ.toFun y (hWU y hy) = ⟨y, germMk F y W hy s⟩) →
        H.psh.res hWU (uApp U σ) = f.app W s :=
    fun U σ => Classical.choose_spec (hloc_glue U σ)
  have huNat : ∀ {U V : OpenSet X} (h : OpenSubset V U)
      (σ : LocalSection (etSpaceOf F).space (etSpaceOf F).pi U),
      H.psh.res h (uApp U σ) = uApp V ((sectPresheaf (etSpaceOf F)).res h σ) := by
    intro U V h σ
    let Idx := { x : X.Carrier // V.mem x }
    let covW : Idx → OpenSet X := fun q =>
      Classical.choose (section_local_germ F ((sectPresheaf (etSpaceOf F)).res h σ) q.1 q.2)
    have hspec : ∀ q : Idx, ∃ (_hW : (covW q).mem q.1) (hWV : OpenSubset (covW q) V)
        (s : F.obj (covW q)),
        ∀ y (hy : (covW q).mem y),
          ((sectPresheaf (etSpaceOf F)).res h σ).toFun y (hWV y hy) =
            ⟨y, germMk F y (covW q) hy s⟩ :=
      fun q => Classical.choose_spec
        (section_local_germ F ((sectPresheaf (etSpaceOf F)).res h σ) q.1 q.2)
    let cov : OpenCover V :=
      { Idx := Idx
        sets := covW
        sub := fun q => Classical.choose (Classical.choose_spec (hspec q))
        cover := fun x hx => ⟨⟨x, hx⟩, Classical.choose (hspec ⟨x, hx⟩)⟩ }
    apply sheaf_set_sep H cov
    intro q
    let s := Classical.choose (Classical.choose_spec (Classical.choose_spec (hspec q)))
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hspec q)))
    rw [← psh_res_comp_app H.psh (cov.sub q) h (uApp U σ)]
    rw [huSpec U σ (covW q) (openSubset_trans (cov.sub q) h) s hs]
    rw [huSpec V ((sectPresheaf (etSpaceOf F)).res h σ) (covW q) (cov.sub q) s hs]
  let u : PresheafHom (sectPresheaf (etSpaceOf F)) H.psh :=
    { app := uApp
      nat := fun h => funext fun σ => huNat h σ }
  refine ⟨u, ?_, ?_⟩
  · intro U
    funext s
    have h1 := huSpec U (germSection F U s) U (openSubset_refl U) s (fun _ _ => rfl)
    rw [psh_res_id_app H.psh U] at h1
    exact h1
  · intro u' hu'
    apply PresheafHom.ext
    intro U
    funext σ
    let Idx := { x : X.Carrier // U.mem x }
    let covW : Idx → OpenSet X := fun q => Classical.choose (section_local_germ F σ q.1 q.2)
    have hspec : ∀ q : Idx, ∃ (_hW : (covW q).mem q.1) (hWU : OpenSubset (covW q) U)
        (s : F.obj (covW q)),
        ∀ y (hy : (covW q).mem y), σ.toFun y (hWU y hy) = ⟨y, germMk F y (covW q) hy s⟩ :=
      fun q => Classical.choose_spec (section_local_germ F σ q.1 q.2)
    let cov : OpenCover U :=
      { Idx := Idx
        sets := covW
        sub := fun q => Classical.choose (Classical.choose_spec (hspec q))
        cover := fun x hx => ⟨⟨x, hx⟩, Classical.choose (hspec ⟨x, hx⟩)⟩ }
    apply sheaf_set_sep H cov
    intro q
    let s := Classical.choose (Classical.choose_spec (Classical.choose_spec (hspec q)))
    have hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hspec q)))
    have hresEq : (sectPresheaf (etSpaceOf F)).res (cov.sub q) σ = germSection F (covW q) s :=
      LocalSection.ext (fun y hy => hs y hy)
    have hnat' := pshHom_nat_app u' (cov.sub q) σ
    have huq := congrFun (hu' (covW q)) s
    erw [hnat', hresEq]
    exact huq.trans (huSpec U σ (covW q) (cov.sub q) s hs).symm

private noncomputable def etUnitInv {X : TopSpace} (S : Sheaf X SetCat) :
    PresheafHom (sectPresheaf (etSpaceOf S.psh)) S.psh :=
  Classical.choose (etUnit_isSheafification S.psh S ((PshCat X SetCat).id S.psh))

private theorem etUnitInv_comp_etUnit {X : TopSpace} (S : Sheaf X SetCat) :
    (PshCat X SetCat).comp (etUnitInv S) (etUnit S.psh) = (PshCat X SetCat).id S.psh := by
  apply PresheafHom.ext
  intro U
  exact (Classical.choose_spec (etUnit_isSheafification S.psh S ((PshCat X SetCat).id S.psh))).1 U

private theorem etUnit_comp_etUnitInv {X : TopSpace} (S : Sheaf X SetCat) :
    (PshCat X SetCat).comp (etUnit S.psh) (etUnitInv S) =
      (PshCat X SetCat).id (sectPresheaf (etSpaceOf S.psh)) := by
  rcases etUnit_isSheafification S.psh ((gammaFunctor X).obj (etSpaceOf S.psh)) (etUnit S.psh) with
    ⟨u, _, huniq⟩
  have h1 : (PshCat X SetCat).comp (etUnit S.psh) (etUnitInv S) = u := by
    apply huniq
    intro U
    funext s
    exact congrArg ((etUnit S.psh).app U)
      (congrFun (congrArg (fun k => k.app U) (etUnitInv_comp_etUnit S)) s)
  have h2 : (PshCat X SetCat).id (sectPresheaf (etSpaceOf S.psh)) = u :=
    huniq _ (fun _ => rfl)
  exact h1.trans h2.symm

private def etCounit {X : TopSpace} (E : EtSpace X) :
    EtHom (etSpaceOf (sectPresheaf E)) E where
  toFun e := Quotient.lift (s := germSetoid (sectPresheaf E) e.1)
    (fun g => g.2.2.toFun e.1 g.2.1.down)
    (fun _ _ ⟨W, hW, _, _, hEq⟩ => congrFun (congrFun (congrArg LocalSection.toFun hEq) e.1) hW) e.2
  over e := Quotient.inductionOn e.2 (fun g => g.2.2.is_sect e.1 g.2.1.down)
  cont V := by
    intro ⟨p, g⟩ hV
    refine Quotient.inductionOn g (fun ⟨U, ⟨hp⟩, s⟩ hV => ?_) hV
    let W : OpenSet X := ⟨fun x => ∃ hx : U.mem x, V.mem (s.toFun x hx), s.cont V⟩
    have hWp : W.mem p := ⟨hp, hV⟩
    have hWU : OpenSubset W U := fun _ h => h.1
    refine ⟨W, (sectPresheaf E).res hWU s, hWp, (germMk_res (sectPresheaf E) hWU p hWp s).symm, ?_⟩
    intro ⟨_, _⟩ ⟨hqW, heq⟩
    rw [heq]
    exact hqW.2

private theorem etCounit_inj {X : TopSpace} (E : EtSpace X)
    {e₁ e₂ : (etSpaceOf (sectPresheaf E)).space.Carrier}
    (h : (etCounit E).toFun e₁ = (etCounit E).toFun e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨p₁, g₁⟩
  rcases e₂ with ⟨p₂, g₂⟩
  have hp : p₁ = p₂ := ((etCounit E).over ⟨p₁, g₁⟩).symm.trans
    ((congrArg E.pi h).trans ((etCounit E).over ⟨p₂, g₂⟩))
  subst hp
  refine Quotient.inductionOn₂ g₁ g₂ (fun ⟨U₁, ⟨h₁⟩, s₁⟩ ⟨U₂, ⟨h₂⟩, s₂⟩ h => ?_) h
  dsimp only [etCounit] at h
  let e := s₁.toFun p₁ h₁
  rcases E.local_homeo e with ⟨U, s, hU, hse, hOpen⟩
  have hpi : E.pi e = p₁ := s₁.is_sect p₁ h₁
  let V : OpenSet E.space := ⟨fun y => ∃ hy : U.mem (E.pi y), s.toFun (E.pi y) hy = y, hOpen⟩
  let W₁ : OpenSet X := ⟨fun x => ∃ hx : U₁.mem x, V.mem (s₁.toFun x hx), s₁.cont V⟩
  let W₂ : OpenSet X := ⟨fun x => ∃ hx : U₂.mem x, V.mem (s₂.toFun x hx), s₂.cont V⟩
  let W : OpenSet X := openInter W₁ W₂
  have h' : s₁.toFun p₁ h₁ = s₂.toFun p₁ h₂ := h
  have hV1 : V.mem (s₁.toFun p₁ h₁) := ⟨hU, hse⟩
  have hV2 : V.mem (s₂.toFun p₁ h₂) := h' ▸ hV1
  have hWp : W.mem p₁ := ⟨⟨h₁, hV1⟩, ⟨h₂, hV2⟩⟩
  have hWU₁ : OpenSubset W U₁ := fun _ hq => hq.1.1
  have hWU₂ : OpenSubset W U₂ := fun _ hq => hq.2.1
  refine congrArg (Sigma.mk p₁) (Quotient.sound ⟨W, hWp, hWU₁, hWU₂, ?_⟩)
  apply LocalSection.ext
  intro q hq
  rcases hq.1.2 with ⟨hq1U, hEq1⟩
  rcases hq.2.2 with ⟨hq2U, hEq2⟩
  have hp1 : E.pi (s₁.toFun q (hWU₁ q hq)) = q := s₁.is_sect q (hWU₁ q hq)
  have hp2 : E.pi (s₂.toFun q (hWU₂ q hq)) = q := s₂.is_sect q (hWU₂ q hq)
  have h1s : s₁.toFun q (hWU₁ q hq) = s.toFun q (hp1 ▸ hq1U) := by
    generalize E.pi (s₁.toFun q (hWU₁ q hq)) = r at hq1U hEq1 hp1
    subst hp1
    exact hEq1.symm
  have h2s : s₂.toFun q (hWU₂ q hq) = s.toFun q (hp2 ▸ hq2U) := by
    generalize E.pi (s₂.toFun q (hWU₂ q hq)) = r at hq2U hEq2 hp2
    subst hp2
    exact hEq2.symm
  exact h1s.trans h2s.symm

private noncomputable def etCounitInvRaw {X : TopSpace} (E : EtSpace X) (e : E.space.Carrier) :
    (etSpaceOf (sectPresheaf E)).space.Carrier :=
  let U := Classical.choose (E.local_homeo e)
  let h1 := Classical.choose_spec (E.local_homeo e)
  let s := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let hx := Classical.choose h2
  ⟨E.pi e, germMk (sectPresheaf E) (E.pi e) U hx s⟩

private theorem etCounit_etCounitInvRaw {X : TopSpace} (E : EtSpace X) (e : E.space.Carrier) :
    (etCounit E).toFun (etCounitInvRaw E e) = e :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (E.local_homeo e)))).1

private noncomputable def etCounitInv {X : TopSpace} (E : EtSpace X) :
    EtHom E (etSpaceOf (sectPresheaf E)) where
  toFun := etCounitInvRaw E
  over _ := rfl
  cont V := isOpen_of_local fun z hVz => by
    let Uz := Classical.choose (E.local_homeo z)
    let h1z := Classical.choose_spec (E.local_homeo z)
    let sz := Classical.choose h1z
    let h2z := Classical.choose_spec h1z
    let hxz := Classical.choose h2z
    have hsz : sz.toFun (E.pi z) hxz = z := (Classical.choose_spec h2z).1
    have hOpenz : E.space.IsOpen (fun y => ∃ hy : Uz.mem (E.pi y), sz.toFun (E.pi y) hy = y) :=
      (Classical.choose_spec h2z).2
    rcases V.isOpen ⟨E.pi z, germMk (sectPresheaf E) (E.pi z) Uz hxz sz⟩ hVz with
      ⟨Uz', sz', hpz', hEqz, hSubz⟩
    rcases Quotient.exact hEqz with ⟨Wz, hWz, hWUz, hWUz', hResz⟩
    refine ⟨⟨fun y => Wz.mem (E.pi y) ∧ ∃ hy : Uz.mem (E.pi y), sz.toFun (E.pi y) hy = y,
      E.space.isOpen_inter (E.pi_cont Wz) hOpenz⟩, ⟨hWz, hxz, hsz⟩, ?_⟩
    intro y ⟨hyW, hyU, hsy⟩
    have hEqy : etCounitInvRaw E y = ⟨E.pi y, germMk (sectPresheaf E) (E.pi y) Uz hyU sz⟩ := by
      apply etCounit_inj E
      exact (etCounit_etCounitInvRaw E y).trans hsy.symm
    rw [hEqy]
    refine hSubz ⟨E.pi y, germMk (sectPresheaf E) (E.pi y) Uz hyU sz⟩ ⟨hWUz' (E.pi y) hyW, ?_⟩
    dsimp only [germRawMk] at hResz
    erw [← germMk_res (sectPresheaf E) hWUz (E.pi y) hyW sz, hResz,
      germMk_res (sectPresheaf E) hWUz' (E.pi y) hyW sz']; rfl

private theorem etCounit_comp_inv {X : TopSpace} (E : EtSpace X) :
    (EtCat X).comp (etCounit E) (etCounitInv E) = (EtCat X).id E :=
  EtHom.ext (funext (etCounit_etCounitInvRaw E))

private theorem etCounitInv_comp {X : TopSpace} (E : EtSpace X) :
    (EtCat X).comp (etCounitInv E) (etCounit E) = (EtCat X).id (etSpaceOf (sectPresheaf E)) :=
  EtHom.ext (funext fun e => etCounit_inj E (etCounit_etCounitInvRaw E ((etCounit E).toFun e)))

private theorem etCounit_nat {X : TopSpace} {E₁ E₂ : EtSpace X} (f : EtHom E₁ E₂) :
    (EtCat X).comp (etCounit E₂) ((etFunctor X).map ((sectFunctor X).map f)) =
      (EtCat X).comp f (etCounit E₁) :=
  EtHom.ext (funext fun ⟨_, g⟩ => Quotient.inductionOn g (fun _ => rfl))

private theorem etUnit_nat {X : TopSpace} {F G : Presheaf X SetCat} (f : PresheafHom F G) :
    (PshCat X SetCat).comp ((sectFunctor X).map ((etFunctor X).map f)) (etUnit F) =
      (PshCat X SetCat).comp (etUnit G) f :=
  PresheafHom.ext fun _ => funext fun _ => LocalSection.ext fun _ _ => rfl

private theorem part1_lazard_godement (X : TopSpace) :
    ∃ (Et : Functor (PshCat X SetCat) (EtCat X))
      (Gamma : Functor (EtCat X) (ShCat X SetCat)),
      compFunctor Gamma (shInclusion X SetCat) = sectFunctor X ∧
      Nonempty (IsEquiv Gamma) ∧
      ∀ F : Presheaf X SetCat,
        ∃ eta : PresheafHom F (Gamma.obj (Et.obj F)).psh,
          IsSheafification F (Gamma.obj (Et.obj F)) eta := by
  refine ⟨etFunctor X, gammaFunctor X, rfl, ?_, fun F => ⟨etUnit F, etUnit_isSheafification F⟩⟩
  let invF : Functor (ShCat X SetCat) (EtCat X) := compFunctor (shInclusion X SetCat) (etFunctor X)
  let unitIso : NatIso (idFunctor (EtCat X)) (compFunctor (gammaFunctor X) invF) :=
    { hom :=
        { app := fun E => etCounitInv E
          nat := fun {E₁ E₂} f => by
            apply EtHom.ext
            funext e
            apply etCounit_inj E₂
            have h1 := etCounit_etCounitInvRaw E₂ (f.toFun e)
            have h2 := congrFun (congrArg EtHom.toFun (etCounit_nat f)) (etCounitInv E₁ |>.toFun e)
            exact h1.trans ((congrArg f.toFun (etCounit_etCounitInvRaw E₁ e).symm).trans h2.symm) }
      inv :=
        { app := fun E => etCounit E
          nat := fun f => etCounit_nat f }
      hom_inv := fun E => etCounit_comp_inv E
      inv_hom := fun E => etCounitInv_comp E }
  let counitIso : NatIso (compFunctor invF (gammaFunctor X)) (idFunctor (ShCat X SetCat)) :=
    { hom :=
        { app := fun S => etUnitInv S
          nat := fun {S₁ S₂} f => by
            rcases etUnit_isSheafification S₁.psh S₂ f with ⟨u, _, huniq⟩
            have h1 : (PshCat X SetCat).comp (etUnitInv S₂)
                ((sectFunctor X).map ((etFunctor X).map f)) = u := by
              apply huniq
              intro U
              have hn := congrArg (fun k => k.app U) (etUnit_nat f)
              have hi := congrArg (fun k => k.app U) (etUnitInv_comp_etUnit S₂)
              funext s
              change (etUnitInv S₂).app U (((sectFunctor X).map ((etFunctor X).map f)).app U
                ((etUnit S₁.psh).app U s)) = f.app U s
              have hns := congrFun hn s
              erw [hns]
              exact congrFun hi (f.app U s)
            have h2 : (PshCat X SetCat).comp f (etUnitInv S₁) = u := by
              apply huniq
              intro U
              have hi := congrArg (fun k => k.app U) (etUnitInv_comp_etUnit S₁)
              funext s
              exact congrArg (f.app U) (congrFun hi s)
            exact h1.trans h2.symm }
      inv :=
        { app := fun S => etUnit S.psh
          nat := fun f => etUnit_nat f }
      hom_inv := fun S => etUnit_comp_etUnitInv S
      inv_hom := fun S => etUnitInv_comp_etUnit S }
  exact ⟨⟨invF, unitIso, counitIso⟩⟩

/-! ### Section 2: Arbitrary-Category Representable Étalé Space Equivalence -/

private def repPresheaf {X : TopSpace} {C : Cat.{0}} (F : Presheaf X C) (T : C.Obj) :
    Presheaf X SetCat where
  obj U := C.Hom T (F.obj U)
  res h f := C.comp (F.res h) f
  res_id U := funext fun f => by change C.comp (F.res (openSubset_refl U)) f = f; rw [F.res_id U, C.id_comp]
  res_comp hVW hUV := funext fun f => by
    change C.comp (F.res (openSubset_trans hVW hUV)) f = C.comp (F.res hVW) (C.comp (F.res hUV) f)
    rw [F.res_comp hVW hUV, C.comp_assoc]

private theorem repPresheaf_isSheaf {X : TopSpace} {C : Cat.{0}} (S : Sheaf X C) (T : C.Obj) :
    IsSheaf (repPresheaf S.psh T) := by
  intro U cov A g hmatch
  have hpt : ∀ a : A, ∃ s : C.Hom T (S.psh.obj U),
      (∀ i : cov.Idx, C.comp (S.psh.res (cov.sub i)) s = g i a) ∧
      (∀ s' : C.Hom T (S.psh.obj U),
        (∀ i : cov.Idx, C.comp (S.psh.res (cov.sub i)) s' = g i a) → s' = s) :=
    fun a => S.isSheaf U cov T (fun i => g i a) (fun i j => congrFun (hmatch i j) a)
  refine ⟨fun a => Classical.choose (hpt a),
    fun i => funext fun a => (Classical.choose_spec (hpt a)).1 i,
    fun s' hs' => funext fun a =>
      (Classical.choose_spec (hpt a)).2 (s' a) (fun i => congrFun (hs' i) a)⟩

private def repSheaf {X : TopSpace} {C : Cat.{0}} (S : Sheaf X C) (T : C.Obj) :
    Sheaf X SetCat :=
  ⟨repPresheaf S.psh T, repPresheaf_isSheaf S T⟩

private def repPrecomp {X : TopSpace} {C : Cat.{0}} (F : Presheaf X C)
    {T₁ T₂ : C.Obj} (g : C.Hom T₂ T₁) :
    PresheafHom (repPresheaf F T₁) (repPresheaf F T₂) where
  app _ f := C.comp f g
  nat _ := funext fun _ => (C.comp_assoc _ _ _).symm

private def repPostcomp {X : TopSpace} {C : Cat.{0}} {F G : Presheaf X C}
    (α : PresheafHom F G) (T : C.Obj) :
    PresheafHom (repPresheaf F T) (repPresheaf G T) where
  app U f := C.comp (α.app U) f
  nat h := funext fun f => by
    change C.comp (G.res h) (C.comp (α.app _) f) = C.comp (α.app _) (C.comp (F.res h) f)
    erw [← C.comp_assoc, α.nat h, C.comp_assoc]

private noncomputable def shToRepEt (X : TopSpace) (C : Cat.{0}) :
    Functor (ShCat X C) (RepEtCat X C) where
  obj S :=
    { etObj := fun T => etSpaceOf (repPresheaf S.psh T)
      etMap := fun g => etMapOf (repPrecomp S.psh g)
      etMap_id := fun T => EtHom.ext (funext fun ⟨p, g⟩ =>
        Quotient.inductionOn g (fun ⟨U, ⟨hp⟩, s⟩ =>
          congrArg (Sigma.mk p) (congrArg (germMk (repPresheaf S.psh T) p U hp) (C.comp_id s))))
      etMap_comp := fun f g => EtHom.ext (funext fun ⟨p, h⟩ =>
        Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, s⟩ =>
          congrArg (Sigma.mk p) (congrArg (germMk (repPresheaf S.psh _) p U hp)
            (C.comp_assoc s f g).symm)))
      repObj := S.psh.obj
      repToSect := fun U T f => (etUnit (repPresheaf S.psh T)).app U f
      sectToRep := fun U T s => (etUnitInv (repSheaf S T)).app U s
      left_inv := fun U T f =>
        congrFun (congrArg (fun k => k.app U) (etUnitInv_comp_etUnit (repSheaf S T))) f
      right_inv := fun U T s =>
        congrFun (congrArg (fun k => k.app U) (etUnit_comp_etUnitInv (repSheaf S T))) s
      nat_T := fun _ _ _ _ _ _ _ => rfl }
  map α :=
    { app := fun T => etMapOf (repPostcomp α T)
      nat := fun g => EtHom.ext (funext fun ⟨p, h⟩ =>
        Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, s⟩ =>
          congrArg (Sigma.mk p) (congrArg (germMk (repPresheaf _ _) p U hp)
            (C.comp_assoc _ s g)))) }
  map_id S := RepEtHom.ext fun T => EtHom.ext (funext fun ⟨p, h⟩ =>
    Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, s⟩ =>
      congrArg (Sigma.mk p) (congrArg (germMk (repPresheaf S.psh T) p U hp) (C.id_comp s))))
  map_comp _ _ := RepEtHom.ext fun T => EtHom.ext (funext fun ⟨p, h⟩ =>
    Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, s⟩ =>
      congrArg (Sigma.mk p) (congrArg (germMk (repPresheaf _ T) p U hp) (C.comp_assoc _ _ s))))

private def repEtRes {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C)
    {U V : OpenSet X} (h : OpenSubset V U) : C.Hom (Φ.repObj U) (Φ.repObj V) :=
  Φ.sectToRep V (Φ.repObj U)
    ((sectPresheaf (Φ.etObj (Φ.repObj U))).res h (Φ.repToSect U (Φ.repObj U) (C.id (Φ.repObj U))))

private theorem repEtRes_sect {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C)
    {U V : OpenSet X} (h : OpenSubset V U) {T : C.Obj} (f : C.Hom T (Φ.repObj U)) :
    Φ.repToSect V T (C.comp (repEtRes Φ h) f) =
      (sectPresheaf (Φ.etObj T)).res h (Φ.repToSect U T f) := by
  apply LocalSection.ext
  intro x hx
  erw [← Φ.nat_T V f (repEtRes Φ h) x hx, Φ.right_inv V (Φ.repObj U)]
  change (Φ.etMap f).toFun ((Φ.repToSect U (Φ.repObj U) (C.id (Φ.repObj U))).toFun x (h x hx)) =
    (Φ.repToSect U T f).toFun x (h x hx)
  rw [Φ.nat_T U f (C.id (Φ.repObj U)) x (h x hx), C.id_comp]

private def repEtToPsh {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) : Presheaf X C where
  obj := Φ.repObj
  res := repEtRes Φ
  res_id U := by
    rw [← Φ.left_inv U (Φ.repObj U) (repEtRes Φ (openSubset_refl U)),
      ← Φ.left_inv U (Φ.repObj U) (C.id (Φ.repObj U))]
    apply congrArg (Φ.sectToRep U (Φ.repObj U))
    have h1 := repEtRes_sect Φ (openSubset_refl U) (C.id (Φ.repObj U))
    rw [C.comp_id] at h1
    exact h1
  res_comp hVW hUV := by
    rw [← Φ.left_inv _ (Φ.repObj _) (repEtRes Φ (openSubset_trans hVW hUV)),
      ← Φ.left_inv _ (Φ.repObj _) (C.comp (repEtRes Φ hVW) (repEtRes Φ hUV))]
    apply congrArg (Φ.sectToRep _ (Φ.repObj _))
    have h1 := repEtRes_sect Φ (openSubset_trans hVW hUV) (C.id (Φ.repObj _))
    have h2 := repEtRes_sect Φ hVW (repEtRes Φ hUV)
    have h3 := repEtRes_sect Φ hUV (C.id (Φ.repObj _))
    rw [C.comp_id] at h1 h3
    rw [h1, h2, h3]
    rfl

private theorem repEtToPsh_isSheaf {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) :
    IsSheaf (repEtToPsh Φ) := by
  intro U cov T g hmatch
  let gSec : (i : cov.Idx) → PUnit → LocalSection (Φ.etObj T).space (Φ.etObj T).pi (cov.sets i) :=
    fun i _ => Φ.repToSect (cov.sets i) T (g i)
  have hmSec : IsMatchingFamily (sectPresheaf (Φ.etObj T)) cov PUnit gSec := by
    intro i j
    funext _
    change (sectPresheaf (Φ.etObj T)).res (openInter_left _ _) (Φ.repToSect (cov.sets i) T (g i)) =
      (sectPresheaf (Φ.etObj T)).res (openInter_right _ _) (Φ.repToSect (cov.sets j) T (g j))
    rw [← repEtRes_sect Φ (openInter_left _ _) (g i), ← repEtRes_sect Φ (openInter_right _ _) (g j)]
    exact congrArg (Φ.repToSect (openInter (cov.sets i) (cov.sets j)) T) (hmatch i j)
  rcases sectPresheaf_isSheaf (Φ.etObj T) U cov PUnit gSec hmSec with ⟨σ, hσ, huniq⟩
  refine ⟨Φ.sectToRep U T (σ PUnit.unit), ?_, ?_⟩
  · intro i
    erw [← Φ.left_inv (cov.sets i) T (C.comp (repEtRes Φ (cov.sub i)) (Φ.sectToRep U T (σ PUnit.unit))),
      ← Φ.left_inv (cov.sets i) T (g i)]
    apply congrArg (Φ.sectToRep (cov.sets i) T)
    erw [repEtRes_sect Φ (cov.sub i), Φ.right_inv U T]
    exact congrFun (hσ i) PUnit.unit
  · intro s' hs'
    rw [← Φ.left_inv U T s']
    apply congrArg (Φ.sectToRep U T)
    have hEq : (fun _ : PUnit => Φ.repToSect U T s') = σ := by
      apply huniq
      intro i
      funext _
      change (sectPresheaf (Φ.etObj T)).res (cov.sub i) (Φ.repToSect U T s') =
        Φ.repToSect (cov.sets i) T (g i)
      rw [← repEtRes_sect Φ (cov.sub i) s']
      exact congrArg (Φ.repToSect (cov.sets i) T) (hs' i)
    exact congrFun hEq PUnit.unit

private def repEtMapApp {X : TopSpace} {C : Cat.{0}} {Φ Ψ : RepEtObj X C}
    (m : RepEtHom Φ Ψ) (U : OpenSet X) : C.Hom (Φ.repObj U) (Ψ.repObj U) :=
  Ψ.sectToRep U (Φ.repObj U)
    (((sectFunctor X).map (m.app (Φ.repObj U))).app U (Φ.repToSect U (Φ.repObj U) (C.id (Φ.repObj U))))

private theorem repEtMapApp_sect {X : TopSpace} {C : Cat.{0}} {Φ Ψ : RepEtObj X C}
    (m : RepEtHom Φ Ψ) (U : OpenSet X) {T : C.Obj} (f : C.Hom T (Φ.repObj U)) :
    Ψ.repToSect U T (C.comp (repEtMapApp m U) f) =
      ((sectFunctor X).map (m.app T)).app U (Φ.repToSect U T f) := by
  apply LocalSection.ext
  intro x hx
  erw [← Ψ.nat_T U f (repEtMapApp m U) x hx, Ψ.right_inv U (Φ.repObj U)]
  change (Ψ.etMap f).toFun ((m.app (Φ.repObj U)).toFun
    ((Φ.repToSect U (Φ.repObj U) (C.id (Φ.repObj U))).toFun x hx)) =
    (m.app T).toFun ((Φ.repToSect U T f).toFun x hx)
  have hnat := congrFun (congrArg EtHom.toFun (m.nat f))
    ((Φ.repToSect U (Φ.repObj U) (C.id (Φ.repObj U))).toFun x hx)
  dsimp only [EtCat] at hnat
  rw [hnat, Φ.nat_T U f (C.id (Φ.repObj U)) x hx, C.id_comp]

private def repEtToSh (X : TopSpace) (C : Cat.{0}) :
    Functor (RepEtCat X C) (ShCat X C) where
  obj Φ := ⟨repEtToPsh Φ, repEtToPsh_isSheaf Φ⟩
  map {Φ Ψ} m :=
    { app := repEtMapApp m
      nat := fun {U V} h => by
        erw [← Ψ.left_inv V (Φ.repObj U) (C.comp (repEtRes Ψ h) (repEtMapApp m U)),
          ← Ψ.left_inv V (Φ.repObj U) (C.comp (repEtMapApp m V) (repEtRes Φ h))]
        apply congrArg (Ψ.sectToRep V (Φ.repObj U))
        rw [repEtRes_sect Ψ h (repEtMapApp m U), repEtMapApp_sect m V (repEtRes Φ h)]
        have h1 := repEtMapApp_sect m U (C.id (Φ.repObj U))
        have h2 := repEtRes_sect Φ h (C.id (Φ.repObj U))
        rw [C.comp_id] at h1 h2
        rw [h1, h2]
        rfl }
  map_id Φ := PresheafHom.ext fun U => by
    change repEtMapApp ((RepEtCat X C).id Φ) U = C.id (Φ.repObj U)
    rw [← Φ.left_inv U (Φ.repObj U) (repEtMapApp ((RepEtCat X C).id Φ) U),
      ← Φ.left_inv U (Φ.repObj U) (C.id (Φ.repObj U))]
    apply congrArg (Φ.sectToRep U (Φ.repObj U))
    have h1 := repEtMapApp_sect ((RepEtCat X C).id Φ) U (C.id (Φ.repObj U))
    rw [C.comp_id] at h1
    exact h1
  map_comp {Φ Ψ Θ} m n := PresheafHom.ext fun U => by
    change repEtMapApp ((RepEtCat X C).comp m n) U = C.comp (repEtMapApp m U) (repEtMapApp n U)
    rw [← Θ.left_inv U (Φ.repObj U) (repEtMapApp ((RepEtCat X C).comp m n) U),
      ← Θ.left_inv U (Φ.repObj U) (C.comp (repEtMapApp m U) (repEtMapApp n U))]
    apply congrArg (Θ.sectToRep U (Φ.repObj U))
    have h1 := repEtMapApp_sect ((RepEtCat X C).comp m n) U (C.id (Φ.repObj U))
    have h2 := repEtMapApp_sect m U (repEtMapApp n U)
    have h3 := repEtMapApp_sect n U (C.id (Φ.repObj U))
    rw [C.comp_id] at h1 h3
    rw [h1, h2, h3]
    rfl

private def repToSectPshHom {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) (T : C.Obj) :
    PresheafHom (repPresheaf (repEtToPsh Φ) T) (sectPresheaf (Φ.etObj T)) where
  app U f := Φ.repToSect U T f
  nat h := funext fun f => (repEtRes_sect Φ h f).symm

private def sectToRepPshHom {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) (T : C.Obj) :
    PresheafHom (sectPresheaf (Φ.etObj T)) (repPresheaf (repEtToPsh Φ) T) where
  app U s := Φ.sectToRep U T s
  nat h := funext fun s => by
    change C.comp (repEtRes Φ h) (Φ.sectToRep _ T s) =
      Φ.sectToRep _ T ((sectPresheaf (Φ.etObj T)).res h s)
    rw [← Φ.left_inv _ T (C.comp (repEtRes Φ h) (Φ.sectToRep _ T s))]
    apply congrArg (Φ.sectToRep _ T)
    erw [repEtRes_sect Φ h, Φ.right_inv]

private noncomputable def repEtCounitApp {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) :
    RepEtHom ((shToRepEt X C).obj ((repEtToSh X C).obj Φ)) Φ where
  app T := (EtCat X).comp (etCounit (Φ.etObj T)) (etMapOf (repToSectPshHom Φ T))
  nat g := EtHom.ext (funext fun ⟨p, h⟩ =>
    Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, f⟩ => Φ.nat_T U g f p hp))

private noncomputable def repEtCounitInvFun {X : TopSpace} {C : Cat.{0}}
    (Φ : RepEtObj X C) (T : C.Obj) :
    EtHom (Φ.etObj T) (((shToRepEt X C).obj ((repEtToSh X C).obj Φ)).etObj T) :=
  (EtCat X).comp (etMapOf (sectToRepPshHom Φ T)) (etCounitInv (Φ.etObj T))

private theorem repEtCounit_right {X : TopSpace} {C : Cat.{0}}
    (Φ : RepEtObj X C) (T : C.Obj) :
    (EtCat X).comp ((repEtCounitApp Φ).app T) (repEtCounitInvFun Φ T) =
      (EtCat X).id (Φ.etObj T) := by
  apply EtHom.ext
  funext x
  have h1 := etCounit_etCounitInvRaw (Φ.etObj T) x
  change (etCounit (Φ.etObj T)).toFun ((etMapOf (repToSectPshHom Φ T)).toFun
    ((etMapOf (sectToRepPshHom Φ T)).toFun (etCounitInvRaw (Φ.etObj T) x))) = x
  have h2 : (etMapOf (repToSectPshHom Φ T)).toFun
      ((etMapOf (sectToRepPshHom Φ T)).toFun (etCounitInvRaw (Φ.etObj T) x)) =
      etCounitInvRaw (Φ.etObj T) x := by
    rcases etCounitInvRaw (Φ.etObj T) x with ⟨q, hq⟩
    exact Quotient.inductionOn hq (fun ⟨U, ⟨hUq⟩, s⟩ =>
      congrArg (Sigma.mk q) (congrArg (germMk (sectPresheaf (Φ.etObj T)) q U hUq)
        (Φ.right_inv U T s)))
  rw [h2, h1]

private theorem repEtCounit_inj {X : TopSpace} {C : Cat.{0}}
    (Φ : RepEtObj X C) (T : C.Obj)
    {a b : (((shToRepEt X C).obj ((repEtToSh X C).obj Φ)).etObj T).space.Carrier}
    (hab : ((repEtCounitApp Φ).app T).toFun a = ((repEtCounitApp Φ).app T).toFun b) :
    a = b := by
  have h1 := etCounit_inj (Φ.etObj T) hab
  have h2 := congrArg (etMapOf (sectToRepPshHom Φ T)).toFun h1
  have hcancel : ∀ z : (((shToRepEt X C).obj ((repEtToSh X C).obj Φ)).etObj T).space.Carrier,
      (etMapOf (sectToRepPshHom Φ T)).toFun ((etMapOf (repToSectPshHom Φ T)).toFun z) = z := by
    intro ⟨q, hq⟩
    exact Quotient.inductionOn hq (fun ⟨U, ⟨hUq⟩, f⟩ =>
      congrArg (Sigma.mk q) (congrArg (germMk (repPresheaf (repEtToPsh Φ) T) q U hUq)
        (Φ.left_inv U T f)))
  exact (hcancel a).symm.trans (h2.trans (hcancel b))

private noncomputable def repEtCounitInvApp {X : TopSpace} {C : Cat.{0}}
    (Φ : RepEtObj X C) : RepEtHom Φ ((shToRepEt X C).obj ((repEtToSh X C).obj Φ)) where
  app := repEtCounitInvFun Φ
  nat {T₁ T₂} g := by
    apply EtHom.ext
    funext e
    apply repEtCounit_inj Φ T₂
    have hn := congrFun (congrArg EtHom.toFun ((repEtCounitApp Φ).nat g))
      ((repEtCounitInvFun Φ T₁).toFun e)
    have hr1 := congrFun (congrArg EtHom.toFun (repEtCounit_right Φ T₁)) e
    have hr2 := congrFun (congrArg EtHom.toFun (repEtCounit_right Φ T₂)) ((Φ.etMap g).toFun e)
    exact hn.symm.trans ((congrArg (Φ.etMap g).toFun hr1).trans hr2.symm)

private theorem repEtCounit_hom_inv {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) :
    (RepEtCat X C).comp (repEtCounitInvApp Φ) (repEtCounitApp Φ) =
      (RepEtCat X C).id ((shToRepEt X C).obj ((repEtToSh X C).obj Φ)) := by
  apply RepEtHom.ext
  intro T
  apply EtHom.ext
  funext ⟨p, h⟩
  refine Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, f⟩ => ?_)
  have h1 : etCounitInvRaw (Φ.etObj T) ((Φ.repToSect U T f).toFun p hp) =
      ⟨p, germMk (sectPresheaf (Φ.etObj T)) p U hp (Φ.repToSect U T f)⟩ := by
    apply etCounit_inj (Φ.etObj T)
    exact etCounit_etCounitInvRaw (Φ.etObj T) ((Φ.repToSect U T f).toFun p hp)
  change (etMapOf (sectToRepPshHom Φ T)).toFun
    (etCounitInvRaw (Φ.etObj T) ((Φ.repToSect U T f).toFun p hp)) =
    ⟨p, germMk (repPresheaf (repEtToPsh Φ) T) p U hp f⟩
  rw [h1]
  exact congrArg (Sigma.mk p) (congrArg (germMk (repPresheaf (repEtToPsh Φ) T) p U hp)
    (Φ.left_inv U T f))

private theorem repEtCounit_inv_hom {X : TopSpace} {C : Cat.{0}} (Φ : RepEtObj X C) :
    (RepEtCat X C).comp (repEtCounitApp Φ) (repEtCounitInvApp Φ) =
      (RepEtCat X C).id Φ :=
  RepEtHom.ext fun T => repEtCounit_right Φ T

private theorem repEtCounit_nat {X : TopSpace} {C : Cat.{0}}
    {Φ Ψ : RepEtObj X C} (m : RepEtHom Φ Ψ) :
    (RepEtCat X C).comp (repEtCounitApp Ψ) ((shToRepEt X C).map ((repEtToSh X C).map m)) =
      (RepEtCat X C).comp m (repEtCounitApp Φ) := by
  apply RepEtHom.ext
  intro T
  apply EtHom.ext
  funext ⟨p, h⟩
  refine Quotient.inductionOn h (fun ⟨U, ⟨hp⟩, f⟩ => ?_)
  change (Ψ.repToSect U T (C.comp (repEtMapApp m U) f)).toFun p hp =
    (m.app T).toFun ((Φ.repToSect U T f).toFun p hp)
  rw [repEtMapApp_sect m U f]
  rfl

private theorem repEtCounitInv_nat {X : TopSpace} {C : Cat.{0}}
    {Φ Ψ : RepEtObj X C} (m : RepEtHom Φ Ψ) :
    (RepEtCat X C).comp (repEtCounitInvApp Ψ) m =
      (RepEtCat X C).comp ((shToRepEt X C).map ((repEtToSh X C).map m)) (repEtCounitInvApp Φ) := by
  apply RepEtHom.ext
  intro T
  apply EtHom.ext
  funext e
  apply repEtCounit_inj Ψ T
  have hn := congrFun (congrArg EtHom.toFun (congrArg (fun k => k.app T) (repEtCounit_nat m)))
    ((repEtCounitInvFun Φ T).toFun e)
  have hr1 := congrFun (congrArg EtHom.toFun (repEtCounit_right Φ T)) e
  have hr2 := congrFun (congrArg EtHom.toFun (repEtCounit_right Ψ T)) ((m.app T).toFun e)
  exact hr2.trans ((congrArg (m.app T).toFun hr1.symm).trans hn.symm)

private theorem part2_arbitrary_cat_etale (X : TopSpace) (C : Cat.{0}) :
    ∃ F : Functor (ShCat X C) (RepEtCat X C),
      Nonempty (IsEquiv F) ∧
      ∀ (S : Sheaf X C) (U : OpenSet X), (F.obj S).repObj U = S.psh.obj U := by
  let F := shToRepEt X C
  let G := repEtToSh X C
  refine ⟨F, ?_, fun _ _ => rfl⟩
  have hGF_res : ∀ (S : Sheaf X C) {U V : OpenSet X} (h : OpenSubset V U),
      repEtRes (F.obj S) h = S.psh.res h := by
    intro S U V h
    have h1 := repEtRes_sect (F.obj S) h (C.id (S.psh.obj U))
    erw [C.comp_id] at h1
    have h2 : (F.obj S).repToSect V (S.psh.obj U) (S.psh.res h) =
        (sectPresheaf ((F.obj S).etObj (S.psh.obj U))).res h
          ((F.obj S).repToSect U (S.psh.obj U) (C.id (S.psh.obj U))) := by
      apply LocalSection.ext
      intro x hx
      change (⟨x, germMk (repPresheaf S.psh (S.psh.obj U)) x V hx (S.psh.res h)⟩ :
        Sigma (Stalk (repPresheaf S.psh (S.psh.obj U)))) =
        ⟨x, germMk (repPresheaf S.psh (S.psh.obj U)) x U (h x hx) (C.id (S.psh.obj U))⟩
      have hres := germMk_res (repPresheaf S.psh (S.psh.obj U)) h x hx (C.id (S.psh.obj U))
      dsimp only [repPresheaf] at hres
      rw [C.comp_id] at hres
      exact congrArg (Sigma.mk x) hres
    erw [← (F.obj S).left_inv V (S.psh.obj U) (repEtRes (F.obj S) h),
      ← (F.obj S).left_inv V (S.psh.obj U) (S.psh.res h)]
    exact congrArg ((F.obj S).sectToRep V (S.psh.obj U)) (h1.trans h2.symm)
  have hGF_map : ∀ {S₁ S₂ : Sheaf X C} (α : PresheafHom S₁.psh S₂.psh) (U : OpenSet X),
      repEtMapApp (F.map α) U = α.app U := by
    intro S₁ S₂ α U
    have h1 := repEtMapApp_sect (F.map α) U (C.id (S₁.psh.obj U))
    erw [C.comp_id] at h1
    have h2 : (F.obj S₂).repToSect U (S₁.psh.obj U) (α.app U) =
        ((sectFunctor X).map ((F.map α).app (S₁.psh.obj U))).app U
          ((F.obj S₁).repToSect U (S₁.psh.obj U) (C.id (S₁.psh.obj U))) := by
      apply LocalSection.ext
      intro x hx
      change (⟨x, germMk (repPresheaf S₂.psh (S₁.psh.obj U)) x U hx (α.app U)⟩ :
        Sigma (Stalk (repPresheaf S₂.psh (S₁.psh.obj U)))) =
        ⟨x, germMk (repPresheaf S₂.psh (S₁.psh.obj U)) x U hx (C.comp (α.app U) (C.id (S₁.psh.obj U)))⟩
      rw [C.comp_id]
    erw [← (F.obj S₂).left_inv U (S₁.psh.obj U) (repEtMapApp (F.map α) U),
      ← (F.obj S₂).left_inv U (S₁.psh.obj U) (α.app U)]
    exact congrArg ((F.obj S₂).sectToRep U (S₁.psh.obj U)) (h1.trans h2.symm)
  let unitIso : NatIso (idFunctor (ShCat X C)) (compFunctor F G) :=
    { hom :=
        { app := fun S =>
            { app := fun U => C.id (S.psh.obj U)
              nat := fun h => by
                change C.comp (repEtRes (F.obj S) h) (C.id _) = C.comp (C.id _) (S.psh.res h)
                erw [hGF_res S h, C.comp_id, C.id_comp] }
          nat := fun α => PresheafHom.ext fun U => by
            change C.comp (C.id _) (α.app U) = C.comp (repEtMapApp (F.map α) U) (C.id _)
            erw [hGF_map α U, C.id_comp, C.comp_id] }
      inv :=
        { app := fun S =>
            { app := fun U => C.id (S.psh.obj U)
              nat := fun h => by
                change C.comp (S.psh.res h) (C.id _) = C.comp (C.id _) (repEtRes (F.obj S) h)
                erw [hGF_res S h, C.comp_id, C.id_comp] }
          nat := fun α => PresheafHom.ext fun U => by
            change C.comp (C.id _) (repEtMapApp (F.map α) U) = C.comp (α.app U) (C.id _)
            erw [hGF_map α U, C.id_comp, C.comp_id] }
      hom_inv := fun S => PresheafHom.ext fun U => C.id_comp (C.id (S.psh.obj U))
      inv_hom := fun S => PresheafHom.ext fun U => C.id_comp (C.id (S.psh.obj U)) }
  let counitIso : NatIso (compFunctor G F) (idFunctor (RepEtCat X C)) :=
    { hom :=
        { app := repEtCounitApp
          nat := fun m => repEtCounit_nat m }
      inv :=
        { app := repEtCounitInvApp
          nat := fun m => repEtCounitInv_nat m }
      hom_inv := repEtCounit_hom_inv
      inv_hom := repEtCounit_inv_hom }
  exact ⟨⟨G, unitIso, counitIso⟩⟩

/-! ### Section 3: Concrete Algebraic Lifting (`AbCat`) -/

private theorem abHom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h2 := congrArg (B.add (B.neg (f.toFun A.zero))) h1
  rw [← B.add_assoc, B.neg_add, B.zero_add] at h2
  exact h2

private theorem abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.neg_add, abHom_map_zero f]
  have h2 := congrArg (fun y => B.add y (B.neg (f.toFun x))) h1
  rw [B.add_assoc, B.add_comm (f.toFun x), B.neg_add, B.add_comm _ B.zero, B.zero_add,
    B.zero_add] at h2
  exact h2

private def stalkAdd {X : TopSpace} (F : Presheaf X AbCat) (p : X.Carrier) :
    Stalk (compPresheaf abForget F) p → Stalk (compPresheaf abForget F) p →
    Stalk (compPresheaf abForget F) p :=
  Quotient.lift₂
    (fun g₁ g₂ =>
      let W := openInter g₁.1 g₂.1
      let hW : W.mem p := ⟨g₁.2.1.down, g₂.2.1.down⟩
      germMk (compPresheaf abForget F) p W hW
        ((F.obj W).add ((F.res (openInter_left _ _)).toFun g₁.2.2)
          ((F.res (openInter_right _ _)).toFun g₂.2.2)))
    (fun a₁ b₁ a₂ b₂ ⟨W₁, hW₁, h₁a, h₂a, hEqa⟩ ⟨W₂, hW₂, h₁b, h₂b, hEqb⟩ => by
      let W := openInter W₁ W₂
      have hW : W.mem p := ⟨hW₁, hW₂⟩
      have sub₁ : OpenSubset W (openInter a₁.1 b₁.1) := fun x hx => ⟨h₁a x hx.1, h₁b x hx.2⟩
      have sub₂ : OpenSubset W (openInter a₂.1 b₂.1) := fun x hx => ⟨h₂a x hx.1, h₂b x hx.2⟩
      refine Quotient.sound ⟨W, hW, sub₁, sub₂, ?_⟩
      change (F.res sub₁).toFun ((F.obj _).add ((F.res (openInter_left _ _)).toFun a₁.2.2)
          ((F.res (openInter_right _ _)).toFun b₁.2.2)) =
        (F.res sub₂).toFun ((F.obj _).add ((F.res (openInter_left _ _)).toFun a₂.2.2)
          ((F.res (openInter_right _ _)).toFun b₂.2.2))
      rw [(F.res sub₁).map_add, (F.res sub₂).map_add]
      have ha1 := psh_res_comp_app (compPresheaf abForget F) sub₁ (openInter_left _ _) a₁.2.2
      have ha2 := psh_res_comp_app (compPresheaf abForget F) sub₂ (openInter_left _ _) a₂.2.2
      have hb1 := psh_res_comp_app (compPresheaf abForget F) sub₁ (openInter_right _ _) b₁.2.2
      have hb2 := psh_res_comp_app (compPresheaf abForget F) sub₂ (openInter_right _ _) b₂.2.2
      have ha : (F.res (openSubset_trans sub₁ (openInter_left _ _))).toFun a₁.2.2 =
          (F.res (openSubset_trans sub₂ (openInter_left _ _))).toFun a₂.2.2 := by
        have r1 := psh_res_comp_app (compPresheaf abForget F) (openInter_left W₁ W₂) h₁a a₁.2.2
        have r2 := psh_res_comp_app (compPresheaf abForget F) (openInter_left W₁ W₂) h₂a a₂.2.2
        exact r1.trans ((congrArg (F.res (openInter_left W₁ W₂)).toFun hEqa).trans r2.symm)
      have hb : (F.res (openSubset_trans sub₁ (openInter_right _ _))).toFun b₁.2.2 =
          (F.res (openSubset_trans sub₂ (openInter_right _ _))).toFun b₂.2.2 := by
        have r1 := psh_res_comp_app (compPresheaf abForget F) (openInter_right W₁ W₂) h₁b b₁.2.2
        have r2 := psh_res_comp_app (compPresheaf abForget F) (openInter_right W₁ W₂) h₂b b₂.2.2
        exact r1.trans ((congrArg (F.res (openInter_right W₁ W₂)).toFun hEqb).trans r2.symm)
      exact congrArg₂ (F.obj W).add (ha1.symm.trans (ha.trans ha2)) (hb1.symm.trans (hb.trans hb2)))

private theorem stalkAdd_germ {X : TopSpace} (F : Presheaf X AbCat) (p : X.Carrier)
    (U : OpenSet X) (hp : U.mem p) (a b : (F.obj U).Carrier) :
    stalkAdd F p (germMk (compPresheaf abForget F) p U hp a)
      (germMk (compPresheaf abForget F) p U hp b) =
      germMk (compPresheaf abForget F) p U hp ((F.obj U).add a b) := by
  have hsub : OpenSubset U (openInter U U) := fun _ hx => ⟨hx, hx⟩
  refine Quotient.sound ⟨U, hp, hsub, openSubset_refl U, ?_⟩
  change (F.res hsub).toFun ((F.obj (openInter U U)).add
      ((F.res (openInter_left _ _)).toFun a) ((F.res (openInter_right _ _)).toFun b)) =
    (F.res (openSubset_refl U)).toFun ((F.obj U).add a b)
  rw [(F.res hsub).map_add, (F.res (openSubset_refl U)).map_add]
  have ha := psh_res_comp_app (compPresheaf abForget F) hsub (openInter_left _ _) a
  have hb := psh_res_comp_app (compPresheaf abForget F) hsub (openInter_right _ _) b
  exact congrArg₂ (F.obj U).add ha.symm hb.symm

private def stalkNeg {X : TopSpace} (F : Presheaf X AbCat) (p : X.Carrier) :
    Stalk (compPresheaf abForget F) p → Stalk (compPresheaf abForget F) p :=
  Quotient.lift (fun g => germMk (compPresheaf abForget F) p g.1 g.2.1.down ((F.obj g.1).neg g.2.2))
    (fun a b ⟨W, hW, h₁, h₂, hEq⟩ => by
      refine Quotient.sound ⟨W, hW, h₁, h₂, ?_⟩
      change (F.res h₁).toFun ((F.obj a.1).neg a.2.2) = (F.res h₂).toFun ((F.obj b.1).neg b.2.2)
      erw [abHom_map_neg (F.res h₁), abHom_map_neg (F.res h₂)]
      exact congrArg (F.obj W).neg hEq)

private theorem sigma_cast_snd_eq {α : Type} {β : α → Type} {x : α} {g : β x}
    (e : Sigma β) (hpi : e.1 = x) (h : e = ⟨x, g⟩) :
    (hpi ▸ e.2) = g := by
  rcases e with ⟨p, ge⟩
  dsimp only at hpi ⊢
  subst hpi
  exact sigma_snd_eq h

private def sectAdd {X : TopSpace} (F : Presheaf X AbCat) (U : OpenSet X)
    (s t : LocalSection (etSpaceOf (compPresheaf abForget F)).space
      (etSpaceOf (compPresheaf abForget F)).pi U) :
    LocalSection (etSpaceOf (compPresheaf abForget F)).space
      (etSpaceOf (compPresheaf abForget F)).pi U where
  toFun x hx := ⟨x, stalkAdd F x (s.is_sect x hx ▸ (s.toFun x hx).2)
    (t.is_sect x hx ▸ (t.toFun x hx).2)⟩
  is_sect _ _ := rfl
  cont V := isOpen_of_local fun x ⟨hx, hVx⟩ => by
    rcases section_local_germ (compPresheaf abForget F) s x hx with ⟨W₁, hW₁, hWU₁, a, ha⟩
    rcases section_local_germ (compPresheaf abForget F) t x hx with ⟨W₂, hW₂, hWU₂, b, hb⟩
    let W := openInter W₁ W₂
    have hWx : W.mem x := ⟨hW₁, hW₂⟩
    have hWU : OpenSubset W U := fun y hy => hWU₁ y hy.1
    let a' := (F.res (U := W₁) (V := W) (openInter_left _ _)).toFun a
    let b' := (F.res (U := W₂) (V := W) (openInter_right _ _)).toFun b
    have hEqW : ∀ y (hy : W.mem y),
        (⟨y, stalkAdd F y (s.is_sect y (hWU y hy) ▸ (s.toFun y (hWU y hy)).2)
          (t.is_sect y (hWU y hy) ▸ (t.toFun y (hWU y hy)).2)⟩ :
          Sigma (Stalk (compPresheaf abForget F))) =
        ⟨y, germMk (compPresheaf abForget F) y W hy ((F.obj W).add a' b')⟩ := by
      intro y hy
      have hs' : s.toFun y (hWU y hy) = ⟨y, germMk (compPresheaf abForget F) y W hy a'⟩ :=
        (ha y hy.1).trans (congrArg (Sigma.mk y)
          (germMk_res (compPresheaf abForget F) (openInter_left _ _) y hy a).symm)
      have ht' : t.toFun y (hWU y hy) = ⟨y, germMk (compPresheaf abForget F) y W hy b'⟩ :=
        (hb y hy.2).trans (congrArg (Sigma.mk y)
          (germMk_res (compPresheaf abForget F) (openInter_right _ _) y hy b).symm)
      have hgs := sigma_cast_snd_eq (s.toFun y (hWU y hy)) (s.is_sect y (hWU y hy)) hs'
      have hgt := sigma_cast_snd_eq (t.toFun y (hWU y hy)) (t.is_sect y (hWU y hy)) ht'
      exact congrArg (Sigma.mk y) ((congrArg₂ (stalkAdd F y) hgs hgt).trans (stalkAdd_germ F y W hy a' b'))
    have hVx' : V.mem ⟨x, germMk (compPresheaf abForget F) x W hWx ((F.obj W).add a' b')⟩ := by
      rw [← hEqW x hWx]; exact hVx
    rcases V.isOpen _ hVx' with ⟨U', c', hx', hEqc, hSub⟩
    rcases Quotient.exact hEqc with ⟨Z, hZ, hZW, hZU', hRes⟩
    refine ⟨Z, hZ, fun y hy => ⟨hWU y (hZW y hy), ?_⟩⟩
    rw [hEqW y (hZW y hy)]
    refine hSub _ ⟨hZU' y hy, ?_⟩
    dsimp only [germRawMk] at hRes
    erw [← germMk_res (compPresheaf abForget F) hZW y hy ((F.obj W).add a' b'),
      hRes, germMk_res (compPresheaf abForget F) hZU' y hy c']; rfl

private def sectNeg {X : TopSpace} (F : Presheaf X AbCat) (U : OpenSet X)
    (s : LocalSection (etSpaceOf (compPresheaf abForget F)).space
      (etSpaceOf (compPresheaf abForget F)).pi U) :
    LocalSection (etSpaceOf (compPresheaf abForget F)).space
      (etSpaceOf (compPresheaf abForget F)).pi U where
  toFun x hx := ⟨x, stalkNeg F x (s.is_sect x hx ▸ (s.toFun x hx).2)⟩
  is_sect _ _ := rfl
  cont V := isOpen_of_local fun x ⟨hx, hVx⟩ => by
    rcases section_local_germ (compPresheaf abForget F) s x hx with ⟨W, hWx, hWU, a, ha⟩
    have hEqW : ∀ y (hy : W.mem y),
        (⟨y, stalkNeg F y (s.is_sect y (hWU y hy) ▸ (s.toFun y (hWU y hy)).2)⟩ :
          Sigma (Stalk (compPresheaf abForget F))) =
        ⟨y, germMk (compPresheaf abForget F) y W hy ((F.obj W).neg a)⟩ := by
      intro y hy
      have hgs := sigma_cast_snd_eq (s.toFun y (hWU y hy)) (s.is_sect y (hWU y hy)) (ha y hy)
      exact congrArg (Sigma.mk y) (congrArg (stalkNeg F y) hgs)
    have hVx' : V.mem ⟨x, germMk (compPresheaf abForget F) x W hWx ((F.obj W).neg a)⟩ := by
      rw [← hEqW x hWx]; exact hVx
    rcases V.isOpen _ hVx' with ⟨U', c', hx', hEqc, hSub⟩
    rcases Quotient.exact hEqc with ⟨Z, hZ, hZW, hZU', hRes⟩
    refine ⟨Z, hZ, fun y hy => ⟨hWU y (hZW y hy), ?_⟩⟩
    rw [hEqW y (hZW y hy)]
    refine hSub _ ⟨hZU' y hy, ?_⟩
    dsimp only [germRawMk] at hRes
    erw [← germMk_res (compPresheaf abForget F) hZW y hy ((F.obj W).neg a),
      hRes, germMk_res (compPresheaf abForget F) hZU' y hy c']; rfl

private def sectAbGrp {X : TopSpace} (F : Presheaf X AbCat) (U : OpenSet X) : AbGrp where
  Carrier := LocalSection (etSpaceOf (compPresheaf abForget F)).space
    (etSpaceOf (compPresheaf abForget F)).pi U
  zero := germSection (compPresheaf abForget F) U (F.obj U).zero
  add := sectAdd F U
  neg := sectNeg F U
  add_assoc s₁ s₂ s₃ := LocalSection.ext fun x hx => by
    rcases section_local_germ (compPresheaf abForget F) s₁ x hx with ⟨W₁, hW₁, hWU₁, a₁, ha₁⟩
    rcases section_local_germ (compPresheaf abForget F) s₂ x hx with ⟨W₂, hW₂, hWU₂, a₂, ha₂⟩
    rcases section_local_germ (compPresheaf abForget F) s₃ x hx with ⟨W₃, hW₃, hWU₃, a₃, ha₃⟩
    let W := openInter (openInter W₁ W₂) W₃
    have hWx : W.mem x := ⟨⟨hW₁, hW₂⟩, hW₃⟩
    have hW1 : OpenSubset W W₁ := fun _ h => h.1.1
    have hW2 : OpenSubset W W₂ := fun _ h => h.1.2
    have hW3 : OpenSubset W W₃ := fun _ h => h.2
    let b₁ := (F.res hW1).toFun a₁
    let b₂ := (F.res hW2).toFun a₂
    let b₃ := (F.res hW3).toFun a₃
    have hg1 := sigma_cast_snd_eq (s₁.toFun x hx) (s₁.is_sect x hx)
      ((ha₁ x hW₁).trans (congrArg (Sigma.mk x) (germMk_res (compPresheaf abForget F) hW1 x hWx a₁).symm))
    have hg2 := sigma_cast_snd_eq (s₂.toFun x hx) (s₂.is_sect x hx)
      ((ha₂ x hW₂).trans (congrArg (Sigma.mk x) (germMk_res (compPresheaf abForget F) hW2 x hWx a₂).symm))
    have hg3 := sigma_cast_snd_eq (s₃.toFun x hx) (s₃.is_sect x hx)
      ((ha₃ x hW₃).trans (congrArg (Sigma.mk x) (germMk_res (compPresheaf abForget F) hW3 x hWx a₃).symm))
    apply congrArg (Sigma.mk x)
    have hL : stalkAdd F x (stalkAdd F x (s₁.is_sect x hx ▸ (s₁.toFun x hx).2)
        (s₂.is_sect x hx ▸ (s₂.toFun x hx).2)) (s₃.is_sect x hx ▸ (s₃.toFun x hx).2) =
        germMk (compPresheaf abForget F) x W hWx ((F.obj W).add ((F.obj W).add b₁ b₂) b₃) :=
      (congrArg₂ (stalkAdd F x)
        ((congrArg₂ (stalkAdd F x) hg1 hg2).trans (stalkAdd_germ F x W hWx b₁ b₂)) hg3).trans
        (stalkAdd_germ F x W hWx ((F.obj W).add b₁ b₂) b₃)
    have hR : stalkAdd F x (s₁.is_sect x hx ▸ (s₁.toFun x hx).2)
        (stalkAdd F x (s₂.is_sect x hx ▸ (s₂.toFun x hx).2) (s₃.is_sect x hx ▸ (s₃.toFun x hx).2)) =
        germMk (compPresheaf abForget F) x W hWx ((F.obj W).add b₁ ((F.obj W).add b₂ b₃)) :=
      (congrArg₂ (stalkAdd F x) hg1
        ((congrArg₂ (stalkAdd F x) hg2 hg3).trans (stalkAdd_germ F x W hWx b₂ b₃))).trans
        (stalkAdd_germ F x W hWx b₁ ((F.obj W).add b₂ b₃))
    exact hL.trans ((congrArg (germMk (compPresheaf abForget F) x W hWx)
      ((F.obj W).add_assoc b₁ b₂ b₃)).trans hR.symm)
  zero_add s := LocalSection.ext fun x hx => by
    rcases section_local_germ (compPresheaf abForget F) s x hx with ⟨W, hWx, hWU, a, ha⟩
    have hg := sigma_cast_snd_eq (s.toFun x hx) (s.is_sect x hx) (ha x hWx)
    have h0 : germMk (compPresheaf abForget F) x U hx (F.obj U).zero =
        germMk (compPresheaf abForget F) x W hWx (F.obj W).zero :=
      (germMk_res (compPresheaf abForget F) hWU x hWx (F.obj U).zero).symm.trans
        (congrArg (germMk (compPresheaf abForget F) x W hWx) (abHom_map_zero (F.res hWU)))
    have hstep : stalkAdd F x (germMk (compPresheaf abForget F) x U hx (F.obj U).zero)
        (s.is_sect x hx ▸ (s.toFun x hx).2) = germMk (compPresheaf abForget F) x W hWx a :=
      (congrArg₂ (stalkAdd F x) h0 hg).trans ((stalkAdd_germ F x W hWx (F.obj W).zero a).trans
        (congrArg (germMk (compPresheaf abForget F) x W hWx) ((F.obj W).zero_add a)))
    exact (congrArg (Sigma.mk x) hstep).trans (ha x hWx).symm
  add_comm s₁ s₂ := LocalSection.ext fun x hx => by
    rcases section_local_germ (compPresheaf abForget F) s₁ x hx with ⟨W₁, hW₁, hWU₁, a₁, ha₁⟩
    rcases section_local_germ (compPresheaf abForget F) s₂ x hx with ⟨W₂, hW₂, hWU₂, a₂, ha₂⟩
    let W := openInter W₁ W₂
    have hWx : W.mem x := ⟨hW₁, hW₂⟩
    let b₁ := (F.res (U := W₁) (V := W) (openInter_left _ _)).toFun a₁
    let b₂ := (F.res (U := W₂) (V := W) (openInter_right _ _)).toFun a₂
    have hg1 := sigma_cast_snd_eq (s₁.toFun x hx) (s₁.is_sect x hx)
      ((ha₁ x hW₁).trans (congrArg (Sigma.mk x) (germMk_res (compPresheaf abForget F) (openInter_left _ _) x hWx a₁).symm))
    have hg2 := sigma_cast_snd_eq (s₂.toFun x hx) (s₂.is_sect x hx)
      ((ha₂ x hW₂).trans (congrArg (Sigma.mk x) (germMk_res (compPresheaf abForget F) (openInter_right _ _) x hWx a₂).symm))
    apply congrArg (Sigma.mk x)
    have hL : stalkAdd F x (s₁.is_sect x hx ▸ (s₁.toFun x hx).2) (s₂.is_sect x hx ▸ (s₂.toFun x hx).2) =
        germMk (compPresheaf abForget F) x W hWx ((F.obj W).add b₁ b₂) :=
      (congrArg₂ (stalkAdd F x) hg1 hg2).trans (stalkAdd_germ F x W hWx b₁ b₂)
    have hR : stalkAdd F x (s₂.is_sect x hx ▸ (s₂.toFun x hx).2) (s₁.is_sect x hx ▸ (s₁.toFun x hx).2) =
        germMk (compPresheaf abForget F) x W hWx ((F.obj W).add b₂ b₁) :=
      (congrArg₂ (stalkAdd F x) hg2 hg1).trans (stalkAdd_germ F x W hWx b₂ b₁)
    exact hL.trans ((congrArg (germMk (compPresheaf abForget F) x W hWx)
      ((F.obj W).add_comm b₁ b₂)).trans hR.symm)
  neg_add s := LocalSection.ext fun x hx => by
    rcases section_local_germ (compPresheaf abForget F) s x hx with ⟨W, hWx, hWU, a, ha⟩
    have hg := sigma_cast_snd_eq (s.toFun x hx) (s.is_sect x hx) (ha x hWx)
    have h0 : germMk (compPresheaf abForget F) x W hWx (F.obj W).zero =
        germMk (compPresheaf abForget F) x U hx (F.obj U).zero :=
      (congrArg (germMk (compPresheaf abForget F) x W hWx) (abHom_map_zero (F.res hWU)).symm).trans
        (germMk_res (compPresheaf abForget F) hWU x hWx (F.obj U).zero)
    apply congrArg (Sigma.mk x)
    exact (congrArg₂ (stalkAdd F x) (congrArg (stalkNeg F x) hg) hg).trans
      ((stalkAdd_germ F x W hWx ((F.obj W).neg a) a).trans
        ((congrArg (germMk (compPresheaf abForget F) x W hWx) ((F.obj W).neg_add a)).trans h0))

private def abSectPsh {X : TopSpace} (F : Presheaf X AbCat) : Presheaf X AbCat where
  obj U := sectAbGrp F U
  res h :=
    { toFun := (sectPresheaf (etSpaceOf (compPresheaf abForget F))).res h
      map_add := fun _ _ => LocalSection.ext fun _ _ => rfl }
  res_id _ := AbHom.ext fun _ => rfl
  res_comp _ _ := AbHom.ext fun _ => rfl

private theorem abSectPsh_isSheaf {X : TopSpace} (F : Presheaf X AbCat) :
    IsSheaf (abSectPsh F) := by
  intro U cov T g hmatch
  let E := etSpaceOf (compPresheaf abForget F)
  have hmSet : IsMatchingFamily (sectPresheaf E) cov T.Carrier (fun i => (g i).toFun) :=
    fun i j => congrArg AbHom.toFun (hmatch i j)
  rcases sectPresheaf_isSheaf E U cov T.Carrier (fun i => (g i).toFun) hmSet with
    ⟨sFun, hsFun, huniq⟩
  have hsAdd : ∀ a b : T.Carrier,
      sFun (T.add a b) = (sectAbGrp F U).add (sFun a) (sFun b) := by
    intro a b
    apply sheaf_set_sep ((gammaFunctor X).obj E) cov
    intro i
    have h1 := congrFun (hsFun i) (T.add a b)
    have h2 := congrFun (hsFun i) a
    have h3 := congrFun (hsFun i) b
    exact h1.trans (((g i).map_add a b).trans
      (congrArg₂ (sectAbGrp F (cov.sets i)).add h2.symm h3.symm))
  let sHom : AbHom T (sectAbGrp F U) := ⟨sFun, hsAdd⟩
  refine ⟨sHom, fun i => AbHom.ext fun a => congrFun (hsFun i) a, ?_⟩
  intro s' hs'
  apply AbHom.ext
  intro a
  exact congrFun (huniq s'.toFun (fun i => congrArg AbHom.toFun (hs' i))) a

private def abSheafOf {X : TopSpace} (F : Presheaf X AbCat) : Sheaf X AbCat :=
  ⟨abSectPsh F, abSectPsh_isSheaf F⟩

private def abEta {X : TopSpace} (F : Presheaf X AbCat) :
    PresheafHom F (abSheafOf F).psh where
  app U :=
    { toFun := (etUnit (compPresheaf abForget F)).app U
      map_add := fun a b => LocalSection.ext fun x hx =>
        congrArg (Sigma.mk x) (stalkAdd_germ F x U hx a b).symm }
  nat h := AbHom.ext fun s => LocalSection.ext fun x hx => congrArg (Sigma.mk x) (germMk_res (compPresheaf abForget F) h x hx s).symm

private def abPosMul (B : AbGrp) (b : B.Carrier) : Nat → B.Carrier
  | 0 => B.zero
  | n + 1 => B.add (abPosMul B b n) b

private theorem abPosMul_add (B : AbGrp) (b : B.Carrier) (m n : Nat) :
    abPosMul B b (m + n) = B.add (abPosMul B b m) (abPosMul B b n) := by
  induction n with
  | zero => rw [Nat.add_zero]; change abPosMul B b m = B.add (abPosMul B b m) B.zero; rw [B.add_comm, B.zero_add]
  | succ n ih =>
    rw [Nat.add_succ]
    change B.add (abPosMul B b (m + n)) b = B.add (abPosMul B b m) (B.add (abPosMul B b n) b)
    rw [ih, B.add_assoc]

private theorem abPosMul_sub (B : AbGrp) (b : B.Carrier) (m n : Nat) :
    B.add (abPosMul B b m) (B.neg (abPosMul B b n)) =
      if _ : n ≤ m then abPosMul B b (m - n) else B.neg (abPosMul B b (n - m)) := by
  by_cases h : n ≤ m
  · rw [dif_pos h]
    have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    calc B.add (abPosMul B b m) (B.neg (abPosMul B b n))
        = B.add (abPosMul B b ((m - n) + n)) (B.neg (abPosMul B b n)) := by rw [← hm]
      _ = B.add (B.add (abPosMul B b (m - n)) (abPosMul B b n)) (B.neg (abPosMul B b n)) := by
          rw [abPosMul_add]
      _ = B.add (abPosMul B b (m - n)) (B.add (abPosMul B b n) (B.neg (abPosMul B b n))) :=
          B.add_assoc _ _ _
      _ = B.add (abPosMul B b (m - n)) B.zero := by rw [B.add_comm (abPosMul B b n), B.neg_add]
      _ = abPosMul B b (m - n) := by rw [B.add_comm, B.zero_add]
  · rw [dif_neg h]
    have hle : m ≤ n := Nat.le_of_not_le h
    have hn : n = (n - m) + m := (Nat.sub_add_cancel hle).symm
    have hcancel : ∀ x y : B.Carrier, B.add x (B.neg (B.add y x)) = B.neg y := by
      intro x y
      have h1 : B.add (B.add x (B.neg (B.add y x))) (B.add y x) = B.add (B.neg y) (B.add y x) := by
        rw [B.add_assoc, B.neg_add, B.add_comm _ B.zero, B.zero_add,
          ← B.add_assoc, B.neg_add, B.zero_add]
      have h2 := congrArg (fun z => B.add z (B.neg (B.add y x))) h1
      rw [B.add_assoc, B.add_comm (B.add y x), B.neg_add, B.add_comm _ B.zero, B.zero_add,
        B.add_assoc, B.add_comm (B.add y x), B.neg_add, B.add_comm _ B.zero, B.zero_add] at h2
      exact h2
    calc B.add (abPosMul B b m) (B.neg (abPosMul B b n))
        = B.add (abPosMul B b m) (B.neg (abPosMul B b ((n - m) + m))) := by rw [← hn]
      _ = B.add (abPosMul B b m) (B.neg (B.add (abPosMul B b (n - m)) (abPosMul B b m))) := by
          rw [abPosMul_add]
      _ = B.neg (abPosMul B b (n - m)) := hcancel _ _

private theorem abSheaf_forget_isSheaf {X : TopSpace} (H : Sheaf X AbCat) :
    IsSheaf (compPresheaf abForget H.psh) := by
  intro U cov A g hmatch
  let ZGrp : AbGrp :=
    { Carrier := Int
      zero := 0
      add := Int.add
      neg := Int.neg
      add_assoc := Int.add_assoc
      zero_add := Int.zero_add
      add_comm := Int.add_comm
      neg_add := Int.add_left_neg }
  let zMul : ∀ (B : AbGrp) (b : B.Carrier), AbHom ZGrp B := fun B b =>
    let fZ : Int → B.Carrier
      | Int.ofNat n => abPosMul B b n
      | Int.negSucc n => B.neg (abPosMul B b (n + 1))
    { toFun := fZ
      map_add := fun x y => by
        cases x with
        | ofNat m =>
          cases y with
          | ofNat n => exact abPosMul_add B b m n
          | negSucc n =>
            change fZ (Int.subNatNat m (n + 1)) = B.add (abPosMul B b m) (B.neg (abPosMul B b (n + 1)))
            rw [abPosMul_sub B b m (n + 1)]
            by_cases h : n + 1 ≤ m
            · rw [dif_pos h]
              have hsub : Int.subNatNat m (n + 1) = Int.ofNat (m - (n + 1)) := by
                dsimp only [Int.subNatNat]
                have h0 : n + 1 - m = 0 := Nat.sub_eq_zero_of_le h
                rw [h0]
              rw [hsub]
            · rw [dif_neg h]
              have hlt : m < n + 1 := Nat.lt_of_not_le h
              have hsub : Int.subNatNat m (n + 1) = Int.negSucc (n - m) := by
                dsimp only [Int.subNatNat]
                have hpos : n + 1 - m = (n - m) + 1 := Nat.sub_add_comm (Nat.le_of_lt_succ hlt)
                rw [hpos]
              rw [hsub]
              change B.neg (abPosMul B b ((n - m) + 1)) = B.neg (abPosMul B b (n + 1 - m))
              rw [Nat.sub_add_comm (Nat.le_of_lt_succ hlt)]
        | negSucc m =>
          cases y with
          | ofNat n =>
            change fZ (Int.subNatNat n (m + 1)) = B.add (B.neg (abPosMul B b (m + 1))) (abPosMul B b n)
            rw [B.add_comm, abPosMul_sub B b n (m + 1)]
            by_cases h : m + 1 ≤ n
            · rw [dif_pos h]
              have hsub : Int.subNatNat n (m + 1) = Int.ofNat (n - (m + 1)) := by
                dsimp only [Int.subNatNat]
                rw [Nat.sub_eq_zero_of_le h]
              rw [hsub]
            · rw [dif_neg h]
              have hlt : n < m + 1 := Nat.lt_of_not_le h
              have hsub : Int.subNatNat n (m + 1) = Int.negSucc (m - n) := by
                dsimp only [Int.subNatNat]
                rw [Nat.sub_add_comm (Nat.le_of_lt_succ hlt)]
              rw [hsub]
              change B.neg (abPosMul B b ((m - n) + 1)) = B.neg (abPosMul B b (m + 1 - n))
              rw [Nat.sub_add_comm (Nat.le_of_lt_succ hlt)]
          | negSucc n =>
            change B.neg (abPosMul B b ((m + n + 1) + 1)) =
              B.add (B.neg (abPosMul B b (m + 1))) (B.neg (abPosMul B b (n + 1)))
            have hmn : (m + n + 1) + 1 = (m + 1) + (n + 1) := by
              rw [Nat.add_right_comm m n 1, Nat.add_assoc]
            rw [hmn, abPosMul_add]
            have hneg_add : ∀ u v : B.Carrier, B.neg (B.add u v) = B.add (B.neg u) (B.neg v) := by
              intro u v
              have h1 : B.add (B.add (B.neg u) (B.neg v)) (B.add u v) = B.zero := by
                rw [B.add_assoc, ← B.add_assoc (B.neg v), B.add_comm (B.neg v) u,
                  B.add_assoc u, B.neg_add, B.add_comm _ B.zero, B.zero_add, B.neg_add]
              have h2 := congrArg (fun z => B.add z (B.neg (B.add u v))) h1
              rw [B.add_assoc, B.add_comm (B.add u v), B.neg_add, B.add_comm _ B.zero, B.zero_add,
                B.zero_add] at h2
              exact h2.symm
            exact hneg_add _ _ }
  have hzMul_one : ∀ (B : AbGrp) (b : B.Carrier), (zMul B b).toFun 1 = b := by
    intro B b
    change B.add B.zero b = b
    exact B.zero_add b
  have hzMul_comp : ∀ {B C : AbGrp} (f : AbHom B C) (b : B.Carrier),
      AbCat.comp f (zMul B b) = zMul C (f.toFun b) := by
    intro B C f b
    apply AbHom.ext
    intro n
    have hpos : ∀ k : Nat, f.toFun ((zMul B b).toFun (Int.ofNat k)) =
        (zMul C (f.toFun b)).toFun (Int.ofNat k) := by
      intro k
      induction k with
      | zero => exact abHom_map_zero f
      | succ k ih =>
        change f.toFun (B.add ((zMul B b).toFun (Int.ofNat k)) b) =
          C.add ((zMul C (f.toFun b)).toFun (Int.ofNat k)) (f.toFun b)
        rw [f.map_add, ih]
    cases n with
    | ofNat k => exact hpos k
    | negSucc k =>
      change f.toFun (B.neg ((zMul B b).toFun (Int.ofNat (k + 1)))) =
        C.neg ((zMul C (f.toFun b)).toFun (Int.ofNat (k + 1)))
      rw [abHom_map_neg f, hpos (k + 1)]
  have hzMul_uniq : ∀ {B : AbGrp} (φ : AbHom ZGrp B), φ = zMul B (φ.toFun 1) := by
    intro B φ
    have h1 := hzMul_comp φ 1
    have hid : zMul ZGrp 1 = AbCat.id ZGrp := by
      apply AbHom.ext
      intro n
      have hpos : ∀ k : Nat, (zMul ZGrp 1).toFun (Int.ofNat k) = Int.ofNat k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change (zMul ZGrp 1).toFun (Int.ofNat k) + 1 = Int.ofNat (k + 1)
          rw [ih]; rfl
      cases n with
      | ofNat k => exact hpos k
      | negSucc k =>
        change -((zMul ZGrp 1).toFun (Int.ofNat (k + 1))) = Int.negSucc k
        rw [hpos (k + 1)]; rfl
    rw [hid] at h1
    exact h1
  have hpt : ∀ a : A, ∃ s : (H.psh.obj U).Carrier,
      (∀ i : cov.Idx, (H.psh.res (cov.sub i)).toFun s = g i a) ∧
      (∀ s' : (H.psh.obj U).Carrier,
        (∀ i : cov.Idx, (H.psh.res (cov.sub i)).toFun s' = g i a) → s' = s) := by
    intro a
    have hmZ : IsMatchingFamily H.psh cov ZGrp (fun i => zMul (H.psh.obj (cov.sets i)) (g i a)) :=
      fun i j => (hzMul_comp (H.psh.res (openInter_left _ _)) (g i a)).trans
        ((congrArg (zMul _) (congrFun (hmatch i j) a)).trans
          (hzMul_comp (H.psh.res (openInter_right _ _)) (g j a)).symm)
    rcases H.isSheaf U cov ZGrp (fun i => zMul _ (g i a)) hmZ with ⟨φ, hφ, huniq⟩
    refine ⟨φ.toFun 1, fun i => by
      have hi := congrArg (fun k => k.toFun 1) (hφ i)
      exact hi.trans (hzMul_one _ _), fun s' hs' => ?_⟩
    have hφ' : zMul (H.psh.obj U) s' = φ :=
      huniq (zMul (H.psh.obj U) s') fun i =>
        (hzMul_comp (H.psh.res (cov.sub i)) s').trans (congrArg (zMul _) (hs' i))
    exact (hzMul_one _ s').symm.trans (congrArg (fun k => k.toFun 1) hφ')
  refine ⟨fun a => Classical.choose (hpt a),
    fun i => funext fun a => (Classical.choose_spec (hpt a)).1 i,
    fun s' hs' => funext fun a =>
      (Classical.choose_spec (hpt a)).2 (s' a) (fun i => congrFun (hs' i) a)⟩

private theorem part3_ab_lifting (X : TopSpace) (F : Presheaf X AbCat) :
    ∃ (G : Sheaf X AbCat) (eta : PresheafHom F G.psh) (E : EtSpace X),
      IsSheafification F G eta ∧
      (∃ etaSet : PresheafHom (compPresheaf abForget F) (sectPresheaf E),
        (∀ (H : Sheaf X SetCat) (f : PresheafHom (compPresheaf abForget F) H.psh),
          ∃ u : PresheafHom (sectPresheaf E) H.psh,
            (∀ U : OpenSet X, SetCat.comp (u.app U) (etaSet.app U) = f.app U) ∧
            (∀ u' : PresheafHom (sectPresheaf E) H.psh,
              (∀ U : OpenSet X, SetCat.comp (u'.app U) (etaSet.app U) = f.app U) → u' = u)) ∧
        ∃ (toS : PresheafHom (compPresheaf abForget G.psh) (sectPresheaf E))
          (ofS : PresheafHom (sectPresheaf E) (compPresheaf abForget G.psh)),
          (PshCat X SetCat).comp ofS toS = (PshCat X SetCat).id (compPresheaf abForget G.psh) ∧
          (PshCat X SetCat).comp toS ofS = (PshCat X SetCat).id (sectPresheaf E) ∧
          ∀ U : OpenSet X, SetCat.comp (toS.app U) ((eta.app U).toFun) = etaSet.app U) := by
  let FSet := compPresheaf abForget F
  let E := etSpaceOf FSet
  let G := abSheafOf F
  let eta := abEta F
  refine ⟨G, eta, E, ?_, etUnit FSet, etUnit_isSheafification FSet,
    { app := fun _ x => x, nat := fun _ => rfl },
    { app := fun _ x => x, nat := fun _ => rfl },
    rfl, rfl, fun _ => funext fun _ => rfl⟩
  intro H f
  let HSet : Sheaf X SetCat := ⟨compPresheaf abForget H.psh, abSheaf_forget_isSheaf H⟩
  let fSet : PresheafHom FSet HSet.psh :=
    { app := fun U => (f.app U).toFun
      nat := fun h => congrArg AbHom.toFun (f.nat h) }
  rcases etUnit_isSheafification FSet HSet fSet with ⟨uSet, huSet, huUniq⟩
  have huAdd : ∀ (U : OpenSet X) (s t : (sectAbGrp F U).Carrier),
      uSet.app U ((sectAbGrp F U).add s t) = (H.psh.obj U).add (uSet.app U s) (uSet.app U t) := by
    intro U s t
    let Idx := { x : X.Carrier // U.mem x }
    have hloc : ∀ q : Idx, ∃ (W : OpenSet X) (_hW : W.mem q.1) (hWU : OpenSubset W U)
        (a b : (F.obj W).Carrier),
        (sectPresheaf E).res hWU s = germSection FSet W a ∧
        (sectPresheaf E).res hWU t = germSection FSet W b := by
      intro q
      rcases section_local_germ FSet s q.1 q.2 with ⟨W₁, hW₁, hWU₁, a, ha⟩
      rcases section_local_germ FSet t q.1 q.2 with ⟨W₂, hW₂, hWU₂, b, hb⟩
      let W := openInter W₁ W₂
      refine ⟨W, ⟨hW₁, hW₂⟩, fun y hy => hWU₁ y hy.1,
        (F.res (U := W₁) (V := W) (openInter_left _ _)).toFun a,
        (F.res (U := W₂) (V := W) (openInter_right _ _)).toFun b, ?_, ?_⟩
      · exact LocalSection.ext fun y hy =>
          (ha y hy.1).trans (congrArg (Sigma.mk y) (germMk_res FSet (openInter_left W₁ W₂) y hy a).symm)
      · exact LocalSection.ext fun y hy =>
          (hb y hy.2).trans (congrArg (Sigma.mk y) (germMk_res FSet (openInter_right W₁ W₂) y hy b).symm)
    let covW : Idx → OpenSet X := fun q => Classical.choose (hloc q)
    have hspec : ∀ q : Idx, ∃ (_hW : (covW q).mem q.1) (hWU : OpenSubset (covW q) U)
        (a b : (F.obj (covW q)).Carrier),
        (sectPresheaf E).res hWU s = germSection FSet (covW q) a ∧
        (sectPresheaf E).res hWU t = germSection FSet (covW q) b :=
      fun q => Classical.choose_spec (hloc q)
    let cov : OpenCover U :=
      { Idx := Idx
        sets := covW
        sub := fun q => Classical.choose (Classical.choose_spec (hspec q))
        cover := fun x hx => ⟨⟨x, hx⟩, Classical.choose (hspec ⟨x, hx⟩)⟩ }
    apply sheaf_set_sep HSet cov
    intro q
    let a := Classical.choose (Classical.choose_spec (Classical.choose_spec (hspec q)))
    let b := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hspec q))))
    have hab := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hspec q))))
    have hn1 : (H.psh.res (cov.sub q)).toFun (uSet.app U ((sectAbGrp F U).add s t)) =
        uSet.app (covW q) ((sectPresheaf E).res (cov.sub q) ((sectAbGrp F U).add s t)) :=
      pshHom_nat_app uSet (cov.sub q) ((sectAbGrp F U).add s t)
    have hn2 : (H.psh.res (cov.sub q)).toFun (uSet.app U s) =
        uSet.app (covW q) ((sectPresheaf E).res (cov.sub q) s) :=
      pshHom_nat_app uSet (cov.sub q) s
    have hn3 : (H.psh.res (cov.sub q)).toFun (uSet.app U t) =
        uSet.app (covW q) ((sectPresheaf E).res (cov.sub q) t) :=
      pshHom_nat_app uSet (cov.sub q) t
    have hgerms : (sectAbGrp F (covW q)).add (germSection FSet (covW q) a)
        (germSection FSet (covW q) b) = germSection FSet (covW q) ((F.obj (covW q)).add a b) :=
      LocalSection.ext fun y hy =>
        congrArg (Sigma.mk y) (stalkAdd_germ F y (covW q) hy a b)
    have hsec : (sectPresheaf E).res (cov.sub q) ((sectAbGrp F U).add s t) =
        germSection FSet (covW q) ((F.obj (covW q)).add a b) :=
      (congrArg₂ (sectAbGrp F (covW q)).add hab.1 hab.2).trans hgerms
    have h0 : uSet.app (covW q) (germSection FSet (covW q) ((F.obj (covW q)).add a b)) =
        (f.app (covW q)).toFun ((F.obj (covW q)).add a b) :=
      congrFun (huSet (covW q)) ((F.obj (covW q)).add a b)
    have h1 : uSet.app (covW q) (germSection FSet (covW q) a) = (f.app (covW q)).toFun a :=
      congrFun (huSet (covW q)) a
    have h2 : uSet.app (covW q) (germSection FSet (covW q) b) = (f.app (covW q)).toFun b :=
      congrFun (huSet (covW q)) b
    have hL : (H.psh.res (cov.sub q)).toFun (uSet.app U ((sectAbGrp F U).add s t)) =
        (H.psh.obj (covW q)).add ((f.app (covW q)).toFun a) ((f.app (covW q)).toFun b) :=
      hn1.trans ((congrArg (uSet.app (covW q)) hsec).trans (h0.trans ((f.app (covW q)).map_add a b)))
    have hR : (H.psh.res (cov.sub q)).toFun ((H.psh.obj U).add (uSet.app U s) (uSet.app U t)) =
        (H.psh.obj (covW q)).add ((f.app (covW q)).toFun a) ((f.app (covW q)).toFun b) :=
      ((H.psh.res (cov.sub q)).map_add (uSet.app U s) (uSet.app U t)).trans
        (congrArg₂ (H.psh.obj (covW q)).add
          (hn2.trans ((congrArg (uSet.app (covW q)) hab.1).trans h1))
          (hn3.trans ((congrArg (uSet.app (covW q)) hab.2).trans h2)))
    exact hL.trans hR.symm
  let u : PresheafHom G.psh H.psh :=
    { app := fun U => ⟨uSet.app U, huAdd U⟩
      nat := fun h => AbHom.ext fun s => pshHom_nat_app uSet h s }
  refine ⟨u, fun U => AbHom.ext fun s => congrFun (huSet U) s, ?_⟩
  intro u' hu'
  have hSetEq : (⟨fun U => (u'.app U).toFun, fun h => congrArg AbHom.toFun (u'.nat h)⟩ :
      PresheafHom (sectPresheaf E) HSet.psh) = uSet :=
    huUniq _ (fun U => congrArg AbHom.toFun (hu' U))
  apply PresheafHom.ext
  intro U
  apply AbHom.ext
  intro s
  exact congrFun (congrArg (fun k => k.app U) hSetEq) s

/-! ### Section 4: Concrete Obstruction in `FinSetCat` on Discrete `ℕ` -/

private def finUnit : FinSetObj where
  Carrier := PUnit
  size := 1
  toFin _ := ⟨0, by decide⟩
  ofFin _ := PUnit.unit
  left_inv _ := rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => rfl
    | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hv))

private theorem not_inj_fin_succ :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), (∀ i j, f i = f j → i = j) → False := by
  intro n
  induction n with
  | zero =>
    intro f _
    exact Nat.not_lt_zero _ (f ⟨0, by decide⟩).isLt
  | succ n ih =>
    intro f hinj
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self _⟩
    let g : Fin (n + 1) → Fin n := fun i =>
      let j : Fin (n + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
      if h : (f j).val < n then
        ⟨(f j).val, h⟩
      else
        have hne : f last ≠ f j := fun heq => by
          have := hinj last j heq
          have hval : n + 1 = i.val := congrArg Fin.val this
          exact Nat.ne_of_lt i.isLt hval.symm
        have hfl_lt : (f last).val < n := by
          have hfj_eq : (f j).val = n :=
            Nat.le_antisymm (Nat.le_of_lt_succ (f j).isLt) (Nat.le_of_not_lt h)
          have hfl_ne : (f last).val ≠ n := fun heq => hne (Fin.ext (heq.trans hfj_eq.symm))
          exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f last).isLt) hfl_ne
        ⟨(f last).val, hfl_lt⟩
    apply ih g
    intro i₁ i₂ hEq
    dsimp only [g] at hEq
    let j₁ : Fin (n + 2) := ⟨i₁.val, Nat.lt_trans i₁.isLt (Nat.lt_succ_self _)⟩
    let j₂ : Fin (n + 2) := ⟨i₂.val, Nat.lt_trans i₂.isLt (Nat.lt_succ_self _)⟩
    by_cases h₁ : (f j₁).val < n <;> by_cases h₂ : (f j₂).val < n
    · erw [dif_pos h₁, dif_pos h₂] at hEq
      have hj := hinj j₁ j₂ (Fin.ext (congrArg (Fin.val : Fin n → Nat) hEq))
      exact Fin.ext (congrArg (Fin.val : Fin (n + 2) → Nat) hj)
    · erw [dif_pos h₁, dif_neg h₂] at hEq
      have hj := hinj j₁ last (Fin.ext (congrArg (Fin.val : Fin n → Nat) hEq))
      exact False.elim (Nat.ne_of_lt i₁.isLt (congrArg (Fin.val : Fin (n + 2) → Nat) hj))
    · erw [dif_neg h₁, dif_pos h₂] at hEq
      have hj := hinj last j₂ (Fin.ext (congrArg (Fin.val : Fin n → Nat) hEq))
      exact False.elim (Nat.ne_of_lt i₂.isLt (congrArg (Fin.val : Fin (n + 2) → Nat) hj).symm)
    · have h1eq : (f j₁).val = n :=
        Nat.le_antisymm (Nat.le_of_lt_succ (f j₁).isLt) (Nat.le_of_not_lt h₁)
      have h2eq : (f j₂).val = n :=
        Nat.le_antisymm (Nat.le_of_lt_succ (f j₂).isLt) (Nat.le_of_not_lt h₂)
      have hj := hinj j₁ j₂ (Fin.ext (h1eq.trans h2eq.symm))
      exact Fin.ext (congrArg (Fin.val : Fin (n + 2) → Nat) hj)

private def singOpen (n : Nat) : OpenSet discreteNatTop :=
  ⟨fun k => k = n, trivial⟩

private def univOpen : OpenSet discreteNatTop :=
  ⟨fun _ => True, trivial⟩

private theorem finSheaf_empty_subsingleton (G : Sheaf discreteNatTop FinSetCat)
    (U : OpenSet discreteNatTop) (hU : ∀ k, ¬ U.mem k) :
    ∀ x y : (G.psh.obj U).Carrier, x = y := by
  intro x y
  let cov : OpenCover U :=
    { Idx := Empty
      sets := fun e => Empty.elim e
      sub := fun e => Empty.elim e
      cover := fun k hk => False.elim (hU k hk) }
  rcases G.isSheaf U cov finUnit (fun e => Empty.elim e) (fun e => Empty.elim e) with ⟨s, _, huniq⟩
  have hx : (fun _ : PUnit => x) = s := huniq (fun _ => x) (fun e => Empty.elim e)
  have hy : (fun _ : PUnit => y) = s := huniq (fun _ => y) (fun e => Empty.elim e)
  exact congrFun (hx.trans hy.symm) PUnit.unit

private noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private theorem propBool_true {P : Prop} (h : P) : propBool P = true := by
  unfold propBool
  exact @decide_eq_true P (Classical.propDecidable P) h

private theorem propBool_false {P : Prop} (h : ¬ P) : propBool P = false := by
  unfold propBool
  exact @decide_eq_false P (Classical.propDecidable P) h

private def finCond (b : Bool) : FinSetObj :=
  match b with
  | true => finBool
  | false => finUnit

private def skyResRaw (b₁ b₂ : Bool) (h : b₂ = true → b₁ = true) :
    (finCond b₁).Carrier → (finCond b₂).Carrier :=
  match b₁, b₂, h with
  | true, true, _ => fun x => x
  | false, true, h => False.elim (Bool.noConfusion (h rfl))
  | _, false, _ => fun _ => PUnit.unit

private theorem skyResRaw_id (b : Bool) (h : b = true → b = true) (x : (finCond b).Carrier) :
    skyResRaw b b h x = x := by
  cases b with
  | true => rfl
  | false => cases x; rfl

private theorem skyResRaw_comp (b₁ b₂ b₃ : Bool)
    (h12 : b₂ = true → b₁ = true) (h23 : b₃ = true → b₂ = true) (h13 : b₃ = true → b₁ = true)
    (x : (finCond b₁).Carrier) :
    skyResRaw b₁ b₃ h13 x = skyResRaw b₂ b₃ h23 (skyResRaw b₁ b₂ h12 x) := by
  cases b₁ <;> cases b₂ <;> cases b₃
  · rfl
  · exact False.elim (Bool.noConfusion (h13 rfl))
  · rfl
  · exact False.elim (Bool.noConfusion (h13 rfl))
  · rfl
  · exact False.elim (Bool.noConfusion (h23 rfl))
  · rfl
  · rfl

private theorem skyResRaw_false_eq (b₁ b₂ : Bool) (h2 : b₂ = false)
    (h : b₂ = true → b₁ = true) (x : (finCond b₁).Carrier) (y : (finCond b₂).Carrier) :
    skyResRaw b₁ b₂ h x = y := by
  subst h2
  cases y
  cases b₁ <;> rfl

private theorem skyResRaw_true_cast (b₁ b₂ : Bool) (h1 : b₁ = true) (h2 : b₂ = true)
    (h : b₂ = true → b₁ = true) (x : (finCond b₁).Carrier) :
    skyResRaw b₁ b₂ h x = cast (congrArg (fun b => (finCond b).Carrier) (h1.trans h2.symm)) x := by
  subst h1; subst h2; rfl

private theorem skyResRaw_true_eq_cast {b₁ b₂ : Bool} (h1 : b₁ = true) (h2 : b₂ = true)
    (h : b₂ = true → b₁ = true) {x : (finCond b₁).Carrier} {y : (finCond b₂).Carrier}
    (hEq : skyResRaw b₁ b₂ h x = y) :
    x = cast (congrArg (fun b => (finCond b).Carrier) (h2.trans h1.symm)) y := by
  subst h1; subst h2; exact hEq

private theorem skyResRaw_true_pair {b₁ b₂ b₃ : Bool}
    (h1 : b₁ = true) (h2 : b₂ = true) (h3 : b₃ = true)
    (h13 : b₃ = true → b₁ = true) (h23 : b₃ = true → b₂ = true)
    {x : (finCond b₁).Carrier} {y : (finCond b₂).Carrier}
    (hEq : skyResRaw b₁ b₃ h13 x = skyResRaw b₂ b₃ h23 y) :
    cast (congrArg (fun b => (finCond b).Carrier) (h1.trans h2.symm)) x = y := by
  subst h1; subst h2; subst h3; exact hEq

private theorem skyResRaw_true_inj {b : Bool} (hb : b = true) (x y : Bool)
    (h : skyResRaw true b (fun _ => rfl) x = skyResRaw true b (fun _ => rfl) y) : x = y := by
  subst hb; exact h

private noncomputable def skyPsh (n₀ : Nat) : Presheaf discreteNatTop FinSetCat where
  obj U := finCond (propBool (U.mem n₀))
  res {U V} h :=
    skyResRaw (propBool (U.mem n₀)) (propBool (V.mem n₀)) (fun hv =>
      propBool_true (h n₀ (Classical.byContradiction fun hnv =>
        Bool.noConfusion ((propBool_false hnv).symm.trans hv))))
  res_id _ := funext fun x => skyResRaw_id _ _ x
  res_comp _ _ := funext fun x => skyResRaw_comp _ _ _ _ _ _ x

private theorem skyPsh_isSheaf (n₀ : Nat) : IsSheaf (skyPsh n₀) := by
  intro U cov T g hmatch
  by_cases hU : U.mem n₀
  · rcases cov.cover n₀ hU with ⟨i₀, hi₀⟩
    have hbu : propBool (U.mem n₀) = true := propBool_true hU
    have hbi0 : propBool ((cov.sets i₀).mem n₀) = true := propBool_true hi₀
    let s : T.Carrier → (skyPsh n₀ |>.obj U).Carrier := fun t =>
      cast (congrArg (fun b => (finCond b).Carrier) (hbi0.trans hbu.symm)) (g i₀ t)
    refine ⟨s, fun i => funext fun t => ?_, fun s' hs' => funext fun t => ?_⟩
    · by_cases hi : (cov.sets i).mem n₀
      · have hm := congrFun (hmatch i₀ i) t
        have hint : (openInter (cov.sets i₀) (cov.sets i)).mem n₀ := ⟨hi₀, hi⟩
        have hbi : propBool ((cov.sets i).mem n₀) = true := propBool_true hi
        have hbint : propBool ((openInter (cov.sets i₀) (cov.sets i)).mem n₀) = true :=
          propBool_true hint
        have hpair := skyResRaw_true_pair hbi0 hbi hbint _ _ hm
        have hcast : ∀ (b₁ b₂ b₃ : Bool) (p₁ : b₁ = b₂) (p₂ : b₂ = b₃) (z : (finCond b₁).Carrier),
            cast (congrArg (fun b => (finCond b).Carrier) p₂)
              (cast (congrArg (fun b => (finCond b).Carrier) p₁) z) =
              cast (congrArg (fun b => (finCond b).Carrier) (p₁.trans p₂)) z := by
          intro b₁ b₂ b₃ p₁ p₂ z; subst p₁; subst p₂; rfl
        exact (skyResRaw_true_cast _ _ hbu hbi _ (s t)).trans
          ((hcast _ _ _ (hbi0.trans hbu.symm) (hbu.trans hbi.symm) (g i₀ t)).trans hpair)
      · exact skyResRaw_false_eq _ _ (propBool_false hi) _ _ _
    · have hi := congrFun (hs' i₀) t
      exact skyResRaw_true_eq_cast hbu hbi0 _ hi
  · have hbu : propBool (U.mem n₀) = false := propBool_false hU
    let s : T.Carrier → (skyPsh n₀ |>.obj U).Carrier := fun _ =>
      cast (congrArg (fun b => (finCond b).Carrier) hbu.symm) PUnit.unit
    refine ⟨s, fun i => funext fun t => ?_, fun s' _ => funext fun t => ?_⟩
    · have hi : ¬ (cov.sets i).mem n₀ := fun h => hU (cov.sub i n₀ h)
      exact skyResRaw_false_eq _ _ (propBool_false hi) _ _ _
    · have hsub : ∀ (b : Bool) (hb : b = false) (x y : (finCond b).Carrier), x = y := by
        intro b hb x y; subst hb; cases x; cases y; rfl
      exact hsub _ hbu (s' t) (s t)

private theorem part4_finset_obstruction :
    ¬ ∃ (G : Sheaf discreteNatTop FinSetCat) (eta : PresheafHom constBoolFinPsh G.psh),
        IsSheafification constBoolFinPsh G eta := by
  rintro ⟨G, eta, hsh⟩
  have hex_sub : ∃ n₀ : Nat, ∀ x y : (G.psh.obj (singOpen n₀)).Carrier, x = y := by
    refine Classical.byContradiction fun hall => ?_
    have htwo : ∀ n : Nat, ∃ a b : (G.psh.obj (singOpen n)).Carrier, a ≠ b := by
      intro n
      refine Classical.byContradiction fun h => hall ⟨n, fun x y => ?_⟩
      exact Classical.byContradiction fun hne => h ⟨x, y, hne⟩
    let a₀ : ∀ n : Nat, (G.psh.obj (singOpen n)).Carrier := fun n => Classical.choose (htwo n)
    let a₁ : ∀ n : Nat, (G.psh.obj (singOpen n)).Carrier :=
      fun n => Classical.choose (Classical.choose_spec (htwo n))
    have hne : ∀ n : Nat, a₀ n ≠ a₁ n :=
      fun n => Classical.choose_spec (Classical.choose_spec (htwo n))
    let N := (G.psh.obj univOpen).size
    let cov : OpenCover univOpen :=
      { Idx := Nat
        sets := singOpen
        sub := fun _ _ _ => trivial
        cover := fun n _ => ⟨n, rfl⟩ }
    have hglue : ∀ k : Fin (N + 1), ∃ x : (G.psh.obj univOpen).Carrier,
        ∀ n : Nat, G.psh.res (cov.sub n) x = (if n = k.val then a₁ n else a₀ n) := by
      intro k
      let g : ∀ n : Nat, FinSetCat.Hom finUnit (G.psh.obj (singOpen n)) :=
        fun n _ => if n = k.val then a₁ n else a₀ n
      have hmatch : IsMatchingFamily G.psh cov finUnit g := by
        intro i j
        funext _
        by_cases hij : i = j
        · subst hij; rfl
        · exact finSheaf_empty_subsingleton G (openInter (singOpen i) (singOpen j))
            (fun m ⟨hm1, hm2⟩ => hij (hm1.symm.trans hm2)) _ _
      rcases G.isSheaf univOpen cov finUnit g hmatch with ⟨s, hs, _⟩
      exact ⟨s PUnit.unit, fun n => congrFun (hs n) PUnit.unit⟩
    let emb : Fin (N + 1) → Fin N := fun k => (G.psh.obj univOpen).toFin (Classical.choose (hglue k))
    apply not_inj_fin_succ N emb
    intro k₁ k₂ hEq
    have hxEq : Classical.choose (hglue k₁) = Classical.choose (hglue k₂) := by
      have h1 := congrArg (G.psh.obj univOpen).ofFin hEq
      rw [(G.psh.obj univOpen).left_inv, (G.psh.obj univOpen).left_inv] at h1
      exact h1
    refine Classical.byContradiction fun hkne => ?_
    have hvalne : k₁.val ≠ k₂.val := fun h => hkne (Fin.ext h)
    have hr1 := (Classical.choose_spec (hglue k₁)) k₁.val
    have hr2 := (Classical.choose_spec (hglue k₂)) k₁.val
    rw [if_pos rfl] at hr1
    rw [if_neg hvalne] at hr2
    rw [hxEq] at hr1
    exact hne k₁.val (hr2.symm.trans hr1)
  rcases hex_sub with ⟨n₀, hsub⟩
  let H : Sheaf discreteNatTop FinSetCat := ⟨skyPsh n₀, skyPsh_isSheaf n₀⟩
  let α : PresheafHom constBoolFinPsh H.psh :=
    { app := fun U b => skyResRaw true (propBool (U.mem n₀)) (fun _ => rfl) b
      nat := fun {U V} _ => funext fun b =>
        (skyResRaw_comp true (propBool (U.mem n₀)) (propBool (V.mem n₀)) _ _ _ b).symm }
  rcases hsh H α with ⟨u, hu, _⟩
  have htf := hsub (eta.app (singOpen n₀) true) (eta.app (singOpen n₀) false)
  have h1 := congrFun (hu (singOpen n₀)) true
  have h2 := congrFun (hu (singOpen n₀)) false
  have hαEq : α.app (singOpen n₀) true = α.app (singOpen n₀) false :=
    h1.symm.trans ((congrArg (u.app (singOpen n₀)) htf).trans h2)
  exact Bool.noConfusion (skyResRaw_true_inj (propBool_true (rfl : (singOpen n₀).mem n₀)) true false hαEq)

end MO317101Proof

/-- Complete proof of the four-part étalé space theorem. -/
theorem OMA.solution : type_of% @OMA.S_mo_317101.main :=
  ⟨MO317101Proof.part1_lazard_godement,
   MO317101Proof.part2_arbitrary_cat_etale,
   MO317101Proof.part3_ab_lifting,
   MO317101Proof.part4_finset_obstruction⟩
