import OMAStatements.S_mo_348531

open OMA.S_mo_348531 CategoryTheory CategoryTheory.Limits

private lemma eqToHom_map_reidx_comp {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {I J K : B} (f : I ⟶ J) (g : J ⟶ K) {X Y : F K} (φ : X ⟶ Y) :
    (E.reidx (f ≫ g)).map φ =
      eqToHom (by rw [E.reidx_comp]; rfl) ≫
      (E.reidx f).map ((E.reidx g).map φ) ≫
      eqToHom (by rw [E.reidx_comp]; rfl) :=
  CategoryTheory.Functor.congr_hom (E.reidx_comp f g) φ

private lemma eqToHom_map_reidx_eq {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {I J : B} {f g : I ⟶ J} (h : f = g) {X Y : F J} (φ : X ⟶ Y) :
    (E.reidx f).map φ =
      eqToHom (by rw [h]) ≫ (E.reidx g).map φ ≫ eqToHom (by rw [h]) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private lemma eqToHom_map_reidx_id {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {I : B} {X Y : F I} (φ : X ⟶ Y) :
    (E.reidx (𝟙 I)).map φ =
      eqToHom (by rw [E.reidx_id]; rfl) ≫
      φ ≫
      eqToHom (by rw [E.reidx_id]; rfl) :=
  CategoryTheory.Functor.congr_hom (E.reidx_id I) φ

private lemma reidx_eqToHom_natural {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {I J₁ J₂ K : B}
    {f₁ : I ⟶ J₁} {g₁ : J₁ ⟶ K} {f₂ : I ⟶ J₂} {g₂ : J₂ ⟶ K}
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) {X Y : F K} (φ : X ⟶ Y) :
    (E.reidx f₁).map ((E.reidx g₁).map φ) ≫
      eqToHom (by
        change (E.reidx g₁ ⋙ E.reidx f₁).obj Y = (E.reidx g₂ ⋙ E.reidx f₂).obj Y
        rw [← E.reidx_comp, h, E.reidx_comp]) =
    eqToHom (by
      change (E.reidx g₁ ⋙ E.reidx f₁).obj X = (E.reidx g₂ ⋙ E.reidx f₂).obj X
      rw [← E.reidx_comp, h, E.reidx_comp]) ≫
      (E.reidx f₂).map ((E.reidx g₂).map φ) := by
  have hf : E.reidx g₁ ⋙ E.reidx f₁ = E.reidx g₂ ⋙ E.reidx f₂ := by
    rw [← E.reidx_comp, h, E.reidx_comp]
  have hc := CategoryTheory.Functor.congr_hom hf φ
  simp only [Functor.comp_map] at hc
  rw [hc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma reidx_id_natural {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {I J : B} {f : I ⟶ J} {g : J ⟶ I}
    (h : f ≫ g = 𝟙 I) {X Y : F I} (φ : X ⟶ Y) :
    (E.reidx f).map ((E.reidx g).map φ) ≫
      eqToHom (by
        change (E.reidx g ⋙ E.reidx f).obj Y = Y
        rw [← E.reidx_comp, h, E.reidx_id]
        rfl) =
    eqToHom (by
      change (E.reidx g ⋙ E.reidx f).obj X = X
      rw [← E.reidx_comp, h, E.reidx_id]
      rfl) ≫ φ := by
  have hf : E.reidx g ⋙ E.reidx f = 𝟭 (F I) := by
    rw [← E.reidx_comp, h, E.reidx_id]
  have hc := CategoryTheory.Functor.congr_hom hf φ
  simp only [Functor.comp_map, Functor.id_map] at hc
  rw [hc, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma reidx_id_natural_rev {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {I J : B} {f : I ⟶ J} {g : J ⟶ I}
    (h : f ≫ g = 𝟙 I) {X Y : F I} (φ : X ⟶ Y) :
    φ ≫
      eqToHom (by
        change Y = (E.reidx g ⋙ E.reidx f).obj Y
        rw [← E.reidx_comp, h, E.reidx_id]
        rfl) =
    eqToHom (by
      change X = (E.reidx g ⋙ E.reidx f).obj X
      rw [← E.reidx_comp, h, E.reidx_id]
      rfl) ≫
      (E.reidx f).map ((E.reidx g).map φ) := by
  have hf : 𝟭 (F I) = E.reidx g ⋙ E.reidx f := by
    rw [← E.reidx_comp, h, E.reidx_id]
  have hc := CategoryTheory.Functor.congr_hom hf φ
  simp only [Functor.comp_map, Functor.id_map] at hc
  conv_lhs => rw [hc]
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma bcMateApp_homEquiv {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {P A B' C : B} {f : P ⟶ A} {g : P ⟶ B'} {h : A ⟶ C} {k : B' ⟶ C}
    (sq : f ≫ h = g ≫ k) (X : F A) :
    (E.adj g).homEquiv ((E.reidx f).obj X) ((E.reidx k).obj ((E.sigma h).obj X))
      (bcMateApp E.reidx E.reidx_comp E.sigma E.adj sq X) =
    (E.reidx f).map ((E.adj h).unit.app X) ≫
      eqToHom (by
        change (E.reidx h ⋙ E.reidx f).obj ((E.sigma h).obj X) =
          (E.reidx k ⋙ E.reidx g).obj ((E.sigma h).obj X)
        rw [← E.reidx_comp, sq, E.reidx_comp]) := by
  unfold bcMateApp
  exact ((E.adj g).homEquiv _ _).apply_symm_apply _

private lemma bcMateApp_naturality {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (E : SplitFibration B F) {P A B' C : B} {f : P ⟶ A} {g : P ⟶ B'} {h : A ⟶ C} {k : B' ⟶ C}
    (sq : f ≫ h = g ≫ k) {X Y : F A} (φ : X ⟶ Y) :
    bcMateApp E.reidx E.reidx_comp E.sigma E.adj sq X ≫
      (E.reidx k).map ((E.sigma h).map φ) =
    (E.sigma g).map ((E.reidx f).map φ) ≫
      bcMateApp E.reidx E.reidx_comp E.sigma E.adj sq Y := by
  apply ((E.adj g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      bcMateApp_homEquiv, bcMateApp_homEquiv, Category.assoc,
      ← reidx_eqToHom_natural E sq ((E.sigma h).map φ), ← Category.assoc,
      ← CategoryTheory.Functor.map_comp]
  have hnat : φ ≫ (E.adj h).unit.app Y =
      (E.adj h).unit.app X ≫ (E.reidx h).map ((E.sigma h).map φ) :=
    (E.adj h).unit.naturality φ
  rw [← hnat, CategoryTheory.Functor.map_comp, Category.assoc]

private abbrev T_fun {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) : F C.C₀ ⥤ F C.C₀ :=
  E.reidx C.d₀ ⋙ E.sigma C.d₁

private abbrev u_map {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    (E.reidx C.d₀).obj X ⟶ (E.reidx C.d₁).obj ((T_fun C E).obj X) :=
  (E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)

private def etaApp {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    X ⟶ (T_fun C E).obj X :=
  eqToHom (by
    change X = (E.reidx C.d₀ ⋙ E.reidx C.idM).obj X
    rw [← E.reidx_comp, C.idM_d₀, E.reidx_id]
    rfl) ≫
  (E.reidx C.idM).map (u_map C E X) ≫
  eqToHom (by
    change (E.reidx C.d₁ ⋙ E.reidx C.idM).obj ((T_fun C E).obj X) = (T_fun C E).obj X
    rw [← E.reidx_comp, C.idM_d₁, E.reidx_id]
    rfl)

private def etaNat {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) :
    𝟭 (F C.C₀) ⟶ T_fun C E where
  app := etaApp C E
  naturality {X Y} φ := by
    simp only [Functor.id_map, etaApp, Category.assoc]
    have h1 := reidx_id_natural_rev E C.idM_d₀ φ
    have h2 := reidx_id_natural E C.idM_d₁ ((T_fun C E).map φ)
    have hnat : (E.reidx C.d₀).map φ ≫ u_map C E Y =
        u_map C E X ≫ (E.reidx C.d₁).map ((T_fun C E).map φ) :=
      (E.adj C.d₁).unit.naturality ((E.reidx C.d₀).map φ)
    rw [← Category.assoc φ, h1, Category.assoc, ← Category.assoc ((E.reidx C.idM).map _),
        ← CategoryTheory.Functor.map_comp, hnat, CategoryTheory.Functor.map_comp,
        Category.assoc, h2]

private noncomputable def muTilde {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    (E.reidx C.d₀).obj ((T_fun C E).obj X) ⟶ (E.reidx C.d₁).obj ((T_fun C E).obj X) :=
  @CategoryStruct.comp _ _ _ _ _
    (@inv _ _ _ _
      (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
        (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X))
      (E.bc (IsPullback.of_hasPullback C.d₁ C.d₀) ((E.reidx C.d₀).obj X)))
    (((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv
      ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X))
      ((E.reidx C.d₁).obj ((T_fun C E).obj X))).symm
      (eqToHom (by
        change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj X =
          (E.reidx C.d₀ ⋙ E.reidx C.comp).obj X
        rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
       (E.reidx C.comp).map (u_map C E X) ≫
       eqToHom (by
         change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X) =
           (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj ((T_fun C E).obj X)
         rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁])))

private lemma bcMate_comp_muTilde {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    bcMateApp E.reidx E.reidx_comp E.sigma E.adj
      (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X) ≫
    muTilde C E X =
    ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv
      ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X))
      ((E.reidx C.d₁).obj ((T_fun C E).obj X))).symm
      (eqToHom (by
        change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj X =
          (E.reidx C.d₀ ⋙ E.reidx C.comp).obj X
        rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
       (E.reidx C.comp).map (u_map C E X) ≫
       eqToHom (by
         change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X) =
           (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj ((T_fun C E).obj X)
         rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁])) := by
  have : IsIso (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
      (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X)) :=
    E.bc (IsPullback.of_hasPullback C.d₁ C.d₀) ((E.reidx C.d₀).obj X)
  unfold muTilde
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

private lemma reidx_p0_u_comp_p1_muTilde {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    (E.reidx (pullback.fst C.d₁ C.d₀)).map (u_map C E X) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj ((T_fun C E).obj X) =
        (E.reidx C.d₀ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, pullback.condition, E.reidx_comp]) ≫
    (E.reidx (pullback.snd C.d₁ C.d₀)).map (muTilde C E X) =
    eqToHom (by
      change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj X =
        (E.reidx C.d₀ ⋙ E.reidx C.comp).obj X
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
    (E.reidx C.comp).map (u_map C E X) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X) =
        (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁]) := by
  have h := congrArg ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _) (bcMate_comp_muTilde C E X)
  rw [Adjunction.homEquiv_naturality_right, bcMateApp_homEquiv, Equiv.apply_symm_apply,
      Category.assoc] at h
  exact h

private lemma key_master_lemma {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀)
    {Z : B} (g' f' : Z ⟶ C.C₁) (sq : g' ≫ C.d₁ = f' ≫ C.d₀) :
    (E.reidx g').map (u_map C E X) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx g').obj ((T_fun C E).obj X) =
        (E.reidx C.d₀ ⋙ E.reidx f').obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, sq, E.reidx_comp]) ≫
    (E.reidx f').map (muTilde C E X) =
    eqToHom (by
      change (E.reidx C.d₀ ⋙ E.reidx g').obj X =
        (E.reidx C.d₀ ⋙ E.reidx (pullback.lift g' f' sq ≫ C.comp)).obj X
      rw [← E.reidx_comp, ← E.reidx_comp, Category.assoc, C.comp_d₀,
          ← Category.assoc, pullback.lift_fst]) ≫
    (E.reidx (pullback.lift g' f' sq ≫ C.comp)).map (u_map C E X) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx (pullback.lift g' f' sq ≫ C.comp)).obj ((T_fun C E).obj X) =
        (E.reidx C.d₁ ⋙ E.reidx f').obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, ← E.reidx_comp, Category.assoc, C.comp_d₁,
          ← Category.assoc, pullback.lift_snd]) := by
  let l : Z ⟶ pullback C.d₁ C.d₀ := pullback.lift g' f' sq
  have hl0 : l ≫ pullback.fst C.d₁ C.d₀ = g' := pullback.lift_fst _ _ _
  have hl1 : l ≫ pullback.snd C.d₁ C.d₀ = f' := pullback.lift_snd _ _ _
  have hbase := congrArg (E.reidx l).map (reidx_p0_u_comp_p1_muTilde C E X)
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hbase
  rw [eqToHom_map_reidx_eq E hl0.symm, eqToHom_map_reidx_comp E l (pullback.fst C.d₁ C.d₀),
      eqToHom_map_reidx_eq E hl1.symm, eqToHom_map_reidx_comp E l (pullback.snd C.d₁ C.d₀),
      eqToHom_map_reidx_comp E l C.comp]
  have hmid := congrArg (fun k =>
    eqToHom (show (E.reidx g').obj ((E.reidx C.d₀).obj X) =
        (E.reidx l).obj ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X)) by
      rw [← hl0, E.reidx_comp]; rfl) ≫ k ≫
    eqToHom (show (E.reidx l).obj ((E.reidx (pullback.snd C.d₁ C.d₀)).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X))) =
        (E.reidx f').obj ((E.reidx C.d₁).obj ((T_fun C E).obj X)) by
      rw [← hl1, E.reidx_comp]; rfl)) hbase
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp] using hmid

private noncomputable def muApp {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    (T_fun C E).obj ((T_fun C E).obj X) ⟶ (T_fun C E).obj X :=
  ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((T_fun C E).obj X)) ((T_fun C E).obj X)).symm
    (muTilde C E X)

private noncomputable def muNat {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) :
    T_fun C E ⋙ T_fun C E ⟶ T_fun C E where
  app := muApp C E
  naturality {X Y} φ := by
    apply ((E.adj C.d₁).homEquiv _ _).injective
    dsimp only [Functor.comp_map]
    rw [muApp, muApp, Adjunction.homEquiv_naturality_left,
        Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have : IsIso (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
        (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X)) :=
      E.bc (IsPullback.of_hasPullback C.d₁ C.d₀) ((E.reidx C.d₀).obj X)
    apply (cancel_epi (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
        (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X))).mp
    rw [← Category.assoc, ← Category.assoc,
        bcMateApp_naturality E (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).map φ),
        Category.assoc, bcMate_comp_muTilde, bcMate_comp_muTilde]
    apply ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Category.assoc]
    have hnat : (E.reidx C.d₀).map φ ≫ u_map C E Y =
        u_map C E X ≫ (E.reidx C.d₁).map ((T_fun C E).map φ) :=
      (E.adj C.d₁).unit.naturality ((E.reidx C.d₀).map φ)
    have h1' := reidx_eqToHom_natural E C.comp_d₀.symm φ
    have h2 := reidx_eqToHom_natural E C.comp_d₁ ((T_fun C E).map φ)
    rw [← Category.assoc ((E.reidx (pullback.fst C.d₁ C.d₀)).map _), h1', Category.assoc,
        ← Category.assoc ((E.reidx C.comp).map _), ← CategoryTheory.Functor.map_comp,
        hnat, CategoryTheory.Functor.map_comp, Category.assoc, h2]
    rfl

private lemma etaApp_comp_eq {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) {X Y : F C.C₀} (a : (T_fun C E).obj X ⟶ Y) :
    etaApp C E X ≫ a =
      eqToHom (by
        change X = (E.reidx C.d₀ ⋙ E.reidx C.idM).obj X
        rw [← E.reidx_comp, C.idM_d₀, E.reidx_id]
        rfl) ≫
      (E.reidx C.idM).map ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) Y a) ≫
      eqToHom (by
        change (E.reidx C.d₁ ⋙ E.reidx C.idM).obj Y = Y
        rw [← E.reidx_comp, C.idM_d₁, E.reidx_id]
        rfl) := by
  unfold etaApp
  rw [Category.assoc, Category.assoc, ← reidx_id_natural E C.idM_d₁ a,
      ← Category.assoc ((E.reidx C.idM).map _), ← CategoryTheory.Functor.map_comp]
  rfl

private lemma muApp_comp_transpose {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) {X Y : F C.C₀} (a : (T_fun C E).obj X ⟶ Y) :
    (E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _
      (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
        (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X) ≫
       (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((T_fun C E).obj X)) Y (muApp C E X ≫ a)) =
    eqToHom (by
      change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj X =
        (E.reidx C.d₀ ⋙ E.reidx C.comp).obj X
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
    (E.reidx C.comp).map ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) Y a) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj Y =
        (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj Y
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁]) := by
  rw [Adjunction.homEquiv_naturality_right (E.adj C.d₁), muApp, Equiv.apply_symm_apply,
      ← Category.assoc, bcMate_comp_muTilde, Adjunction.homEquiv_naturality_right]
  rw [((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _).apply_symm_apply,
      Category.assoc, Category.assoc,
      ← reidx_eqToHom_natural E C.comp_d₁ a, ← Category.assoc ((E.reidx C.comp).map _),
      ← CategoryTheory.Functor.map_comp]
  rfl

private lemma T_map_comp_transpose {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) {X Y Z : F C.C₀}
    (a : (T_fun C E).obj X ⟶ Y) (b : (T_fun C E).obj Y ⟶ Z) :
    (E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _
      (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
        (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X) ≫
       (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((T_fun C E).obj X)) Z ((T_fun C E).map a ≫ b)) =
    (E.reidx (pullback.fst C.d₁ C.d₀)).map ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj X) Y a) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj Y =
        (E.reidx C.d₀ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj Y
      rw [← E.reidx_comp, pullback.condition, E.reidx_comp]) ≫
    (E.reidx (pullback.snd C.d₁ C.d₀)).map ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj Y) Z b) := by
  dsimp only [T_fun, Functor.comp_map]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      CategoryTheory.Functor.map_comp, ← Category.assoc, bcMateApp_homEquiv,
      Category.assoc, Category.assoc,
      ← Category.assoc (eqToHom _), ← reidx_eqToHom_natural E pullback.condition a]
  simp only [Category.assoc]
  rw [← Category.assoc ((E.reidx (pullback.fst C.d₁ C.d₀)).map ((E.adj C.d₁).unit.app _)),
      ← CategoryTheory.Functor.map_comp]
  rfl

private lemma monad_left_unit {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    etaApp C E ((T_fun C E).obj X) ≫ muApp C E X = 𝟙 ((T_fun C E).obj X) := by
  rw [etaApp_comp_eq, muApp, Equiv.apply_symm_apply]
  apply ((E.adj C.d₁).homEquiv _ _).injective
  dsimp only [T_fun, Functor.comp_obj]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_id]
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  let sq : 𝟙 C.C₁ ≫ C.d₁ = (C.d₁ ≫ C.idM) ≫ C.d₀ := by
    rw [Category.id_comp, Category.assoc, C.idM_d₀, Category.comp_id]
  have hkm := key_master_lemma C E X (𝟙 C.C₁) (C.d₁ ≫ C.idM) sq
  have hru : pullback.lift (𝟙 C.C₁) (C.d₁ ≫ C.idM) sq ≫ C.comp = 𝟙 C.C₁ := C.right_unit
  rw [eqToHom_map_reidx_eq E hru, eqToHom_map_reidx_id E,
      eqToHom_map_reidx_comp E C.d₁ C.idM] at hkm
  have hkm' := congrArg (fun k =>
    eqToHom (show (E.reidx C.d₀).obj X = (E.reidx (𝟙 C.C₁)).obj ((E.reidx C.d₀).obj X) by
      rw [E.reidx_id]; rfl) ≫ k ≫
    eqToHom (show (E.reidx (C.d₁ ≫ C.idM)).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X)) =
        (E.reidx C.d₁).obj ((T_fun C E).obj X) by
      change (E.reidx C.d₁ ⋙ E.reidx (C.d₁ ≫ C.idM)).obj ((T_fun C E).obj X) = _
      rw [← E.reidx_comp, Category.assoc, C.idM_d₁, Category.comp_id])) hkm
  dsimp only [u_map, T_fun, Functor.comp_obj] at hkm'
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp] using hkm'

private lemma monad_right_unit {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    (T_fun C E).map (etaApp C E X) ≫ muApp C E X = 𝟙 ((T_fun C E).obj X) := by
  apply ((E.adj C.d₁).homEquiv _ _).injective
  dsimp only [T_fun, Functor.comp_map]
  rw [Adjunction.homEquiv_naturality_left, muApp, Equiv.apply_symm_apply]
  dsimp only [T_fun, Functor.comp_obj]
  rw [Adjunction.homEquiv_id]
  unfold etaApp
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
  let sq : (C.d₀ ≫ C.idM) ≫ C.d₁ = 𝟙 C.C₁ ≫ C.d₀ := by
    rw [Category.assoc, C.idM_d₁, Category.comp_id, Category.id_comp]
  have hkm := key_master_lemma C E X (C.d₀ ≫ C.idM) (𝟙 C.C₁) sq
  have hlu : pullback.lift (C.d₀ ≫ C.idM) (𝟙 C.C₁) sq ≫ C.comp = 𝟙 C.C₁ := C.left_unit
  rw [eqToHom_map_reidx_eq E hlu, eqToHom_map_reidx_id E, eqToHom_map_reidx_id E,
      eqToHom_map_reidx_comp E C.d₀ C.idM] at hkm
  have hkm' := congrArg (fun k =>
    eqToHom (show (E.reidx C.d₀).obj X = (E.reidx (C.d₀ ≫ C.idM)).obj ((E.reidx C.d₀).obj X) by
      change _ = (E.reidx C.d₀ ⋙ E.reidx (C.d₀ ≫ C.idM)).obj X
      rw [← E.reidx_comp, Category.assoc, C.idM_d₀, Category.comp_id]) ≫ k ≫
    eqToHom (show (E.reidx (𝟙 C.C₁)).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X)) =
        (E.reidx C.d₁).obj ((T_fun C E).obj X) by
      rw [E.reidx_id]; rfl)) hkm
  dsimp only [u_map, T_fun, Functor.comp_obj] at hkm'
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp] using hkm'

private lemma muTilde_comp_law {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    eqToHom (by
      change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj ((T_fun C E).obj X) =
        (E.reidx C.d₀ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
    (E.reidx C.comp).map (muTilde C E X) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X) =
        (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁]) =
    (E.reidx (pullback.fst C.d₁ C.d₀)).map (muTilde C E X) ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj ((T_fun C E).obj X) =
        (E.reidx C.d₀ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj ((T_fun C E).obj X)
      rw [← E.reidx_comp, pullback.condition, E.reidx_comp]) ≫
    (E.reidx (pullback.snd C.d₁ C.d₀)).map (muTilde C E X) := by
  let p₀ : pullback C.d₁ C.d₀ ⟶ C.C₁ := pullback.fst C.d₁ C.d₀
  let p₁ : pullback C.d₁ C.d₀ ⟶ C.C₁ := pullback.snd C.d₁ C.d₀
  let q₀ : pullback p₁ p₀ ⟶ pullback C.d₁ C.d₀ := pullback.fst p₁ p₀
  let q₁ : pullback p₁ p₀ ⟶ pullback C.d₁ C.d₀ := pullback.snd p₁ p₀
  have hp_pb : IsPullback (q₀ ≫ p₀) q₁ C.d₁ (p₀ ≫ C.d₀) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback p₁ p₀) (IsPullback.of_hasPullback C.d₁ C.d₀)
  have : IsIso (bcMateApp E.reidx E.reidx_comp E.sigma E.adj hp_pb.w ((E.reidx C.d₀).obj X)) :=
    E.bc hp_pb ((E.reidx C.d₀).obj X)
  have hbc_eq :
      bcMateApp E.reidx E.reidx_comp E.sigma E.adj hp_pb.w ((E.reidx C.d₀).obj X) ≫
      eqToHom (by
        change (E.reidx (p₀ ≫ C.d₀)).obj ((T_fun C E).obj X) =
          (E.reidx p₀).obj ((E.reidx C.d₀).obj ((T_fun C E).obj X))
        rw [E.reidx_comp]
        rfl) ≫
      (eqToHom (by
        change (E.reidx C.d₀ ⋙ E.reidx p₀).obj ((T_fun C E).obj X) =
          (E.reidx C.d₀ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X)
        rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
       (E.reidx C.comp).map (muTilde C E X) ≫
       eqToHom (by
         change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X) =
           (E.reidx C.d₁ ⋙ E.reidx p₁).obj ((T_fun C E).obj X)
         rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁])) =
      bcMateApp E.reidx E.reidx_comp E.sigma E.adj hp_pb.w ((E.reidx C.d₀).obj X) ≫
      eqToHom (by
        change (E.reidx (p₀ ≫ C.d₀)).obj ((T_fun C E).obj X) =
          (E.reidx p₀).obj ((E.reidx C.d₀).obj ((T_fun C E).obj X))
        rw [E.reidx_comp]
        rfl) ≫
      ((E.reidx p₀).map (muTilde C E X) ≫
       eqToHom (by
         change (E.reidx C.d₁ ⋙ E.reidx p₀).obj ((T_fun C E).obj X) =
           (E.reidx C.d₀ ⋙ E.reidx p₁).obj ((T_fun C E).obj X)
         rw [← E.reidx_comp, pullback.condition, E.reidx_comp]) ≫
       (E.reidx p₁).map (muTilde C E X)) := by
    apply ((E.adj q₁).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
        bcMateApp_homEquiv]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
    have hsqL : (q₀ ≫ p₀) ≫ C.d₁ = (q₁ ≫ C.comp) ≫ C.d₀ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, Category.assoc, C.comp_d₀]
    have hsqR1 : (q₀ ≫ p₀) ≫ C.d₁ = (q₁ ≫ p₀) ≫ C.d₀ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
    have hsqR2 : (q₀ ≫ C.comp) ≫ C.d₁ = (q₁ ≫ p₁) ≫ C.d₀ := by
      rw [Category.assoc, C.comp_d₁, ← Category.assoc, pullback.condition,
          Category.assoc, pullback.condition, Category.assoc]
    have hL := key_master_lemma C E X (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL
    have hR1 := key_master_lemma C E X (q₀ ≫ p₀) (q₁ ≫ p₀) hsqR1
    have hR2 := key_master_lemma C E X (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2
    have hlift_q0 : pullback.lift (q₀ ≫ p₀) (q₁ ≫ p₀) hsqR1 ≫ C.comp = q₀ ≫ C.comp := by
      congr 1
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · rw [pullback.lift_snd, pullback.condition]
    rw [eqToHom_map_reidx_eq E hlift_q0] at hR1
    rw [eqToHom_map_reidx_comp E q₁ C.comp] at hL
    rw [eqToHom_map_reidx_comp E q₁ p₀] at hR1
    rw [eqToHom_map_reidx_comp E q₁ p₁] at hR2
    simp only [Category.assoc, eqToHom_trans] at hL hR1 hR2
    have hL_d0 : (q₀ ≫ p₀) ≫ C.d₀ = (pullback.lift (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL ≫ C.comp) ≫ C.d₀ := by
      rw [Category.assoc _ C.comp C.d₀, C.comp_d₀, ← Category.assoc, pullback.lift_fst]
    have hL_d1 : (pullback.lift (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL ≫ C.comp) ≫ C.d₁ =
        q₁ ≫ (p₁ ≫ C.d₁) := by
      rw [Category.assoc _ C.comp C.d₁, C.comp_d₁, ← Category.assoc, pullback.lift_snd,
          Category.assoc, C.comp_d₁]
    have hR_d0 : (q₀ ≫ p₀) ≫ C.d₀ = (pullback.lift (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2 ≫ C.comp) ≫ C.d₀ := by
      rw [Category.assoc _ C.comp C.d₀, C.comp_d₀, ← Category.assoc, pullback.lift_fst,
          Category.assoc _ C.comp C.d₀, C.comp_d₀, ← Category.assoc]
    have hR_d1 : (pullback.lift (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2 ≫ C.comp) ≫ C.d₁ =
        q₁ ≫ (p₁ ≫ C.d₁) := by
      rw [Category.assoc _ C.comp C.d₁, C.comp_d₁, ← Category.assoc, pullback.lift_snd, Category.assoc]
    have hq0_d0 : (q₀ ≫ p₀) ≫ C.d₀ = (q₀ ≫ C.comp) ≫ C.d₀ := by
      rw [Category.assoc q₀ C.comp C.d₀, C.comp_d₀, ← Category.assoc]
    have hL' :
        (E.reidx (q₀ ≫ p₀)).map (u_map C E X) ≫
        eqToHom (by
          change (E.reidx C.d₁ ⋙ E.reidx (q₀ ≫ p₀)).obj ((T_fun C E).obj X) =
            ((E.reidx C.d₀ ⋙ E.reidx C.comp) ⋙ E.reidx q₁).obj ((T_fun C E).obj X)
          rw [← E.reidx_comp, ← E.reidx_comp, ← E.reidx_comp, ← Category.assoc, hsqL]) ≫
        (E.reidx q₁).map ((E.reidx C.comp).map (muTilde C E X)) ≫
        eqToHom (show (E.reidx q₁).obj ((E.reidx C.comp).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X))) =
            (E.reidx q₁).obj ((E.reidx p₁).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X))) by
          congr 1
          change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((T_fun C E).obj X) =
            (E.reidx C.d₁ ⋙ E.reidx p₁).obj ((T_fun C E).obj X)
          rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁]) =
        eqToHom (by
          change (E.reidx C.d₀ ⋙ E.reidx (q₀ ≫ p₀)).obj X =
            (E.reidx C.d₀ ⋙ E.reidx (pullback.lift (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL ≫ C.comp)).obj X
          rw [← E.reidx_comp, ← E.reidx_comp, hL_d0]) ≫
        (E.reidx (pullback.lift (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL ≫ C.comp)).map (u_map C E X) ≫
        eqToHom (by
          change (E.reidx C.d₁ ⋙ E.reidx (pullback.lift (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL ≫ C.comp)).obj ((T_fun C E).obj X) =
            ((E.reidx C.d₁ ⋙ E.reidx p₁) ⋙ E.reidx q₁).obj ((T_fun C E).obj X)
          rw [← E.reidx_comp, ← E.reidx_comp, ← E.reidx_comp, hL_d1]) := by
      have := congrArg (fun k => k ≫ eqToHom (by
        change (E.reidx C.d₁ ⋙ E.reidx (q₁ ≫ C.comp)).obj ((T_fun C E).obj X) =
          ((E.reidx C.d₁ ⋙ E.reidx p₁) ⋙ E.reidx q₁).obj ((T_fun C E).obj X)
        rw [← E.reidx_comp, ← E.reidx_comp, ← E.reidx_comp, Category.assoc, C.comp_d₁])) hL
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id] using this
    have hR' :
        (E.reidx (q₀ ≫ p₀)).map (u_map C E X) ≫
        eqToHom (by
          change (E.reidx C.d₁ ⋙ E.reidx (q₀ ≫ p₀)).obj ((T_fun C E).obj X) =
            ((E.reidx C.d₀ ⋙ E.reidx p₀) ⋙ E.reidx q₁).obj ((T_fun C E).obj X)
          rw [← E.reidx_comp, ← E.reidx_comp, ← E.reidx_comp, ← Category.assoc, hsqR1]) ≫
        (E.reidx q₁).map ((E.reidx p₀).map (muTilde C E X)) ≫
        eqToHom (show (E.reidx q₁).obj ((E.reidx p₀).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X))) =
            (E.reidx q₁).obj ((E.reidx p₁).obj ((E.reidx C.d₀).obj ((T_fun C E).obj X))) by
          congr 1
          change (E.reidx C.d₁ ⋙ E.reidx p₀).obj ((T_fun C E).obj X) =
            (E.reidx C.d₀ ⋙ E.reidx p₁).obj ((T_fun C E).obj X)
          rw [← E.reidx_comp, pullback.condition, E.reidx_comp]) ≫
        (E.reidx q₁).map ((E.reidx p₁).map (muTilde C E X)) =
        eqToHom (by
          change (E.reidx C.d₀ ⋙ E.reidx (q₀ ≫ p₀)).obj X =
            (E.reidx C.d₀ ⋙ E.reidx (pullback.lift (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2 ≫ C.comp)).obj X
          rw [← E.reidx_comp, ← E.reidx_comp, hR_d0]) ≫
        (E.reidx (pullback.lift (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2 ≫ C.comp)).map (u_map C E X) ≫
        eqToHom (by
          change (E.reidx C.d₁ ⋙ E.reidx (pullback.lift (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2 ≫ C.comp)).obj ((T_fun C E).obj X) =
            ((E.reidx C.d₁ ⋙ E.reidx p₁) ⋙ E.reidx q₁).obj ((T_fun C E).obj X)
          rw [← E.reidx_comp, ← E.reidx_comp, ← E.reidx_comp, hR_d1]) := by
      have hR1_ext := congrArg (fun k => k ≫ eqToHom (by
        change (E.reidx C.d₁ ⋙ E.reidx (q₁ ≫ p₀)).obj ((T_fun C E).obj X) =
          ((E.reidx C.d₀ ⋙ E.reidx p₁) ⋙ E.reidx q₁).obj ((T_fun C E).obj X)
        rw [← E.reidx_comp, ← E.reidx_comp, ← E.reidx_comp, Category.assoc, pullback.condition]) ≫
        (E.reidx q₁).map ((E.reidx p₁).map (muTilde C E X))) hR1
      have hR2_ext := congrArg (fun k => eqToHom (by
        change (E.reidx C.d₀ ⋙ E.reidx (q₀ ≫ p₀)).obj X =
          (E.reidx C.d₀ ⋙ E.reidx (q₀ ≫ C.comp)).obj X
        rw [← E.reidx_comp, ← E.reidx_comp, hq0_d0]) ≫ k ≫
        eqToHom (show (E.reidx (q₁ ≫ p₁)).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X)) =
            (E.reidx q₁).obj ((E.reidx p₁).obj ((E.reidx C.d₁).obj ((T_fun C E).obj X))) by
          rw [E.reidx_comp]
          rfl)) hR2
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id] at hR1_ext hR2_ext
      exact hR1_ext.trans hR2_ext
    have hassoc :
        pullback.lift (q₀ ≫ C.comp) (q₁ ≫ p₁) hsqR2 ≫ C.comp =
        pullback.lift (q₀ ≫ p₀) (q₁ ≫ C.comp) hsqL ≫ C.comp := C.assoc
    simp only [eqToHom_trans_assoc]
    refine (hL'.trans ?_).trans hR'.symm
    rw [eqToHom_map_reidx_eq E hassoc.symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hcancel := (cancel_epi (bcMateApp E.reidx E.reidx_comp E.sigma E.adj hp_pb.w
      ((E.reidx C.d₀).obj X))).mp hbc_eq
  exact (cancel_epi (eqToHom (by
    change (E.reidx (p₀ ≫ C.d₀)).obj ((T_fun C E).obj X) =
      (E.reidx p₀).obj ((E.reidx C.d₀).obj ((T_fun C E).obj X))
    rw [E.reidx_comp]
    rfl))).mp hcancel

private lemma monad_assoc {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) (X : F C.C₀) :
    (T_fun C E).map (muApp C E X) ≫ muApp C E X =
      muApp C E ((T_fun C E).obj X) ≫ muApp C E X := by
  apply ((E.adj C.d₁).homEquiv _ _).injective
  have : IsIso (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
      (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj ((T_fun C E).obj X))) :=
    E.bc (IsPullback.of_hasPullback C.d₁ C.d₀) ((E.reidx C.d₀).obj ((T_fun C E).obj X))
  apply (cancel_epi (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
      (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj ((T_fun C E).obj X)))).mp
  apply ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _).injective
  rw [T_map_comp_transpose, muApp_comp_transpose, muApp, Equiv.apply_symm_apply]
  exact (muTilde_comp_law C E X).symm

private noncomputable def diagramMonad {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) : Monad (F C.C₀) where
  toFunctor := T_fun C E
  η := etaNat C E
  μ := muNat C E
  assoc := monad_assoc C E
  left_unit := monad_left_unit C E
  right_unit := monad_right_unit C E

private noncomputable def toAlgebra {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) :
    InternalDiagram C E ⥤ Monad.Algebra (diagramMonad C E) where
  obj D :=
    { A := D.obj
      a := ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj D.obj) D.obj).symm D.act
      unit := by
        change etaApp C E D.obj ≫ _ = 𝟙 D.obj
        rw [etaApp_comp_eq, Equiv.apply_symm_apply]
        exact D.unit_law
      assoc := by
        change muApp C E D.obj ≫ _ = (T_fun C E).map _ ≫ _
        apply ((E.adj C.d₁).homEquiv _ _).injective
        have : IsIso (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
            (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj D.obj)) :=
          E.bc (IsPullback.of_hasPullback C.d₁ C.d₀) ((E.reidx C.d₀).obj D.obj)
        apply (cancel_epi (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
            (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj D.obj))).mp
        apply ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _).injective
        rw [muApp_comp_transpose, T_map_comp_transpose, Equiv.apply_symm_apply]
        exact D.comp_law }
  map {D₁ D₂} α :=
    { f := α.hom
      h := by
        change (T_fun C E).map α.hom ≫ _ = _ ≫ α.hom
        apply ((E.adj C.d₁).homEquiv _ _).injective
        dsimp only [T_fun, Functor.comp_map]
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact α.naturality.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def ofAlgebra {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) :
    Monad.Algebra (diagramMonad C E) ⥤ InternalDiagram C E where
  obj A :=
    { obj := A.A
      act := (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A A.a
      unit_law := by
        let a : (T_fun C E).obj A.A ⟶ A.A := A.a
        have h : etaApp C E A.A ≫ a = 𝟙 A.A := A.unit
        rwa [etaApp_comp_eq] at h
      comp_law := by
        let a : (T_fun C E).obj A.A ⟶ A.A := A.a
        have h : muApp C E A.A ≫ a = (T_fun C E).map a ≫ a := A.assoc
        have h1 := congrArg (fun k =>
          (E.adj (pullback.snd C.d₁ C.d₀)).homEquiv _ _
            (bcMateApp E.reidx E.reidx_comp E.sigma E.adj
              (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj A.A) ≫
             (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((T_fun C E).obj A.A)) A.A k)) h
        rw [muApp_comp_transpose, T_map_comp_transpose] at h1
        exact h1 }
  map {A₁ A₂} φ :=
    { hom := φ.f
      naturality := by
        let a₁ : (T_fun C E).obj A₁.A ⟶ A₁.A := A₁.a
        let a₂ : (T_fun C E).obj A₂.A ⟶ A₂.A := A₂.a
        have h : (T_fun C E).map φ.f ≫ a₂ = a₁ ≫ φ.f := φ.h
        have h1 := congrArg ((E.adj C.d₁).homEquiv _ _) h
        dsimp only [T_fun, Functor.comp_map] at h1
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h1
        exact h1.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma internalNatTrans_ext {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    {C : InternalCat B} {E : SplitFibration B F}
    {D₁ D₂ : InternalDiagram C E} {α β : D₁ ⟶ D₂} (h : α.hom = β.hom) : α = β := by
  cases α
  cases β
  cases h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_348531.main := by
  intro B _ _ F _ C E
  refine ⟨diagramMonad C E, rfl, ?_, ?_, ?_⟩
  · intro X
    rfl
  · intro X
    change bcMateApp E.reidx E.reidx_comp E.sigma E.adj
        (IsPullback.of_hasPullback C.d₁ C.d₀).w ((E.reidx C.d₀).obj X) ≫
      (E.adj C.d₁).homEquiv _ _ (eqToHom rfl ≫ muApp C E X ≫ eqToHom rfl) = _
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id, muApp]
    dsimp only [T_fun, Functor.comp_obj]
    rw [Equiv.apply_symm_apply]
    exact bcMate_comp_muTilde C E X
  · refine ⟨{
      functor := toAlgebra C E
      inverse := ofAlgebra C E
      unitIso := NatIso.ofComponents (fun D => {
        hom := {
          hom := 𝟙 D.obj
          naturality := by
            dsimp only [Functor.id_obj, Functor.comp_obj, toAlgebra, ofAlgebra]
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.comp_id, Category.id_comp, Equiv.apply_symm_apply] }
        inv := {
          hom := 𝟙 D.obj
          naturality := by
            dsimp only [Functor.id_obj, Functor.comp_obj, toAlgebra, ofAlgebra]
            rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.comp_id, Category.id_comp, Equiv.apply_symm_apply] }
        hom_inv_id := internalNatTrans_ext (Category.comp_id _)
        inv_hom_id := internalNatTrans_ext (Category.comp_id _) })
        (fun α => internalNatTrans_ext ((Category.comp_id α.hom).trans (Category.id_comp α.hom).symm))
      counitIso := NatIso.ofComponents (fun A => {
        hom := {
          f := 𝟙 A.A
          h := by
            change (diagramMonad C E).map (𝟙 A.A) ≫ A.a =
              ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A).symm
                (((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A) A.a) ≫ 𝟙 A.A
            rw [(diagramMonad C E).map_id, Category.id_comp, Category.comp_id]
            exact (((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A).symm_apply_apply A.a).symm }
        inv := {
          f := 𝟙 A.A
          h := by
            let a' : (E.sigma C.d₁).obj ((E.reidx C.d₀).obj A.A) ⟶ A.A := A.a
            change (E.sigma C.d₁).map ((E.reidx C.d₀).map (𝟙 A.A)) ≫
              ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A).symm
                (((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A) a') = a' ≫ 𝟙 A.A
            rw [(E.reidx C.d₀).map_id, (E.sigma C.d₁).map_id, Category.id_comp, Category.comp_id]
            exact ((E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj A.A) A.A).symm_apply_apply a' }
        hom_inv_id := by
          ext
          exact Category.comp_id _
        inv_hom_id := by
          ext
          exact Category.comp_id _ })
        (fun φ => by
          ext
          exact (Category.comp_id φ.f).trans (Category.id_comp φ.f).symm)
      functor_unitIso_comp := fun D => by
        ext
        exact Category.comp_id _ }, rfl⟩
