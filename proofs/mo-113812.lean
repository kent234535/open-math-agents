import OMAStatements.S_mo_113812
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.Skyscraper

/-!
# First-Principles Proof of MathOverflow 113812: Eilenberg–Steenrod Axioms for Sheaf Cohomology and Extraordinary Sheaf Cohomology

Proves `OMA.S_mo_113812.main` from first principles in Lean 4 using only the standard kernel axioms.
-/

open CategoryTheory Limits ZeroObject TopologicalSpace OMA.S_mo_113812

/-! ## 1. Grothendieck's Tohoku Universality Theorem for Effaceable `δ`-Functors -/

private lemma deltaFunctorMorphism_ext {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {T S : CohomologicalDeltaFunctor A B} {η₁ η₂ : DeltaFunctorMorphism T S}
    (h : ∀ n, η₁.app n = η₂.app n) : η₁ = η₂ := by
  cases η₁
  cases η₂
  have happ : _ = _ := funext h
  congr

private lemma deltaFunctorIso_ext {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {T S : CohomologicalDeltaFunctor A B} {e₁ e₂ : DeltaFunctorIso T S}
    (h1 : e₁.hom = e₂.hom) (h2 : e₁.inv = e₂.inv) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr

private noncomputable abbrev cokerSeq {A : Type 1} [Category.{0} A] [Abelian A]
    {X M : A} (i : X ⟶ M) : ShortComplex A :=
  ShortComplex.cokernelSequence i

private lemma cokerSeq_shortExact {A : Type 1} [Category.{0} A] [Abelian A]
    {X M : A} (i : X ⟶ M) [Mono i] : (cokerSeq i).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i) ‹Mono i› inferInstance

private lemma efface_step_unique {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {T S : CohomologicalDeltaFunctor A B} (hT : IsEffaceable T)
    (n : ℕ) (η_n : T.obj n ⟶ S.obj n)
    (α β : T.obj (n + 1) ⟶ S.obj (n + 1))
    (hα : ∀ (E : ShortComplex A) (hE : E.ShortExact),
      η_n.app E.X₃ ≫ S.δ n E hE = T.δ n E hE ≫ α.app E.X₁)
    (hβ : ∀ (E : ShortComplex A) (hE : E.ShortExact),
      η_n.app E.X₃ ≫ S.δ n E hE = T.δ n E hE ≫ β.app E.X₁) :
    α = β := by
  ext X
  obtain ⟨M, i, hi_mono, hi_zero⟩ := hT n X
  have : Mono i := hi_mono
  let E := cokerSeq i
  have hE : E.ShortExact := cokerSeq_shortExact i
  have : Epi (T.δ n E hE) := (T.exact_right n E hE).epi_f hi_zero
  apply (cancel_epi (T.δ n E hE)).mp
  exact (hα E hE).symm.trans (hβ E hE)

private lemma efface_desc_exists {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T S : CohomologicalDeltaFunctor A B)
    (n : ℕ) (η_n : T.obj n ⟶ S.obj n)
    {X M : A} (i : X ⟶ M) [Mono i] (hi : (T.obj (n + 1)).map i = 0) :
    ∃ φ : (T.obj (n + 1)).obj X ⟶ (S.obj (n + 1)).obj X,
      T.δ n (cokerSeq i) (cokerSeq_shortExact i) ≫ φ =
        η_n.app (cokernel i) ≫ S.δ n (cokerSeq i) (cokerSeq_shortExact i) := by
  let E := cokerSeq i
  have hE : E.ShortExact := cokerSeq_shortExact i
  have : Epi (T.δ n E hE) := (T.exact_right n E hE).epi_f hi
  have hzero : (T.obj n).map E.g ≫ (η_n.app E.X₃ ≫ S.δ n E hE) = 0 := by
    rw [← Category.assoc, η_n.naturality, Category.assoc, S.zero_left n E hE, comp_zero]
  exact (T.exact_left n E hE).desc' (η_n.app E.X₃ ≫ S.δ n E hE) hzero

private lemma efface_compare {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T S : CohomologicalDeltaFunctor A B)
    (n : ℕ) (η_n : T.obj n ⟶ S.obj n)
    {X Y M N : A} (f : X ⟶ Y)
    (i : X ⟶ M) [Mono i] (hi : (T.obj (n + 1)).map i = 0)
    (j : Y ⟶ N) [Mono j] (hj : (T.obj (n + 1)).map j = 0)
    (φ : (T.obj (n + 1)).obj X ⟶ (S.obj (n + 1)).obj X)
    (hφ : T.δ n (cokerSeq i) (cokerSeq_shortExact i) ≫ φ =
      η_n.app (cokernel i) ≫ S.δ n (cokerSeq i) (cokerSeq_shortExact i))
    (ψ : (T.obj (n + 1)).obj Y ⟶ (S.obj (n + 1)).obj Y)
    (hψ : T.δ n (cokerSeq j) (cokerSeq_shortExact j) ≫ ψ =
      η_n.app (cokernel j) ≫ S.δ n (cokerSeq j) (cokerSeq_shortExact j)) :
    (T.obj (n + 1)).map f ≫ ψ = φ ≫ (S.obj (n + 1)).map f := by
  let k : X ⟶ M ⊞ N := biprod.lift i (f ≫ j)
  have hk_fst : k ≫ biprod.fst = i := biprod.lift_fst i (f ≫ j)
  have hk_snd : k ≫ biprod.snd = f ≫ j := biprod.lift_snd i (f ≫ j)
  have : Mono k := mono_of_mono_fac hk_fst
  have : (T.obj (n + 1)).Additive := T.additive (n + 1)
  have hk_zero : (T.obj (n + 1)).map k = 0 := by
    have hk_decomp : k = i ≫ biprod.inl + (f ≫ j) ≫ biprod.inr := by
      calc
        k = k ≫ 𝟙 (M ⊞ N) := (Category.comp_id k).symm
        _ = k ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by rw [biprod.total]
        _ = (k ≫ biprod.fst) ≫ biprod.inl + (k ≫ biprod.snd) ≫ biprod.inr := by
          rw [Preadditive.comp_add, Category.assoc, Category.assoc]
        _ = i ≫ biprod.inl + (f ≫ j) ≫ biprod.inr := by rw [hk_fst, hk_snd]
    rw [hk_decomp, CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      hi, hj, zero_comp, comp_zero, zero_comp, add_zero]
  let Ek := cokerSeq k
  let Ei := cokerSeq i
  let Ej := cokerSeq j
  have hEk : Ek.ShortExact := cokerSeq_shortExact k
  have hEi : Ei.ShortExact := cokerSeq_shortExact i
  have hEj : Ej.ShortExact := cokerSeq_shortExact j
  have : Epi (T.δ n Ek hEk) := (T.exact_right n Ek hEk).epi_f hk_zero
  let q₁ : cokernel k ⟶ cokernel i :=
    cokernel.desc k (biprod.fst ≫ cokernel.π i) (by rw [← Category.assoc, hk_fst, cokernel.condition])
  let q₂ : cokernel k ⟶ cokernel j :=
    cokernel.desc k (biprod.snd ≫ cokernel.π j)
      (by rw [← Category.assoc, hk_snd, Category.assoc, cokernel.condition, comp_zero])
  let α₁ : Ek ⟶ Ei :=
    { τ₁ := 𝟙 X
      τ₂ := biprod.fst
      τ₃ := q₁
      comm₁₂ := by
        change 𝟙 X ≫ i = k ≫ biprod.fst
        rw [Category.id_comp, hk_fst]
      comm₂₃ := by
        change biprod.fst ≫ cokernel.π i = cokernel.π k ≫ q₁
        exact (cokernel.π_desc _ _ _).symm }
  let α₂ : Ek ⟶ Ej :=
    { τ₁ := f
      τ₂ := biprod.snd
      τ₃ := q₂
      comm₁₂ := by
        change f ≫ j = k ≫ biprod.snd
        exact hk_snd.symm
      comm₂₃ := by
        change biprod.snd ≫ cokernel.π j = cokernel.π k ≫ q₂
        exact (cokernel.π_desc _ _ _).symm }
  have hT1 : (T.obj n).map q₁ ≫ T.δ n Ei hEi = T.δ n Ek hEk :=
    (T.δ_natural n hEk hEi α₁).trans <|
      (congrArg (T.δ n Ek hEk ≫ ·) ((T.obj (n + 1)).map_id Ek.X₁)).trans (Category.comp_id _)
  have hS1 : (S.obj n).map q₁ ≫ S.δ n Ei hEi = S.δ n Ek hEk :=
    (S.δ_natural n hEk hEi α₁).trans <|
      (congrArg (S.δ n Ek hEk ≫ ·) ((S.obj (n + 1)).map_id Ek.X₁)).trans (Category.comp_id _)
  have hT2 : (T.obj n).map q₂ ≫ T.δ n Ej hEj = T.δ n Ek hEk ≫ (T.obj (n + 1)).map f :=
    T.δ_natural n hEk hEj α₂
  have hS2 : (S.obj n).map q₂ ≫ S.δ n Ej hEj = S.δ n Ek hEk ≫ (S.obj (n + 1)).map f :=
    S.δ_natural n hEk hEj α₂
  have hφ' : T.δ n Ei hEi ≫ φ = η_n.app (cokernel i) ≫ S.δ n Ei hEi := hφ
  have hψ' : T.δ n Ej hEj ≫ ψ = η_n.app (cokernel j) ≫ S.δ n Ej hEj := hψ
  have h1 : T.δ n Ek hEk ≫ φ = η_n.app (cokernel k) ≫ S.δ n Ek hEk :=
    (congrArg (· ≫ φ) hT1.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((T.obj n).map q₁ ≫ ·) hφ').trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ S.δ n Ei hEi) (η_n.naturality q₁)).trans <|
      (Category.assoc _ _ _).trans <|
      congrArg (η_n.app (cokernel k) ≫ ·) hS1
  apply (cancel_epi (T.δ n Ek hEk)).mp
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ ψ) hT2.symm).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg ((T.obj n).map q₂ ≫ ·) hψ').trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ S.δ n Ej hEj) (η_n.naturality q₂)).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (η_n.app (cokernel k) ≫ ·) hS2).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ (S.obj (n + 1)).map f) h1.symm).trans <|
    Category.assoc _ _ _

private lemma efface_extend_step {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {T S : CohomologicalDeltaFunctor A B} (hT : IsEffaceable T)
    (n : ℕ) (η_n : T.obj n ⟶ S.obj n) :
    ∃ η_next : T.obj (n + 1) ⟶ S.obj (n + 1),
      ∀ (E : ShortComplex A) (hE : E.ShortExact),
        η_n.app E.X₃ ≫ S.δ n E hE = T.δ n E hE ≫ η_next.app E.X₁ := by
  have hchoice : ∀ X : A, ∃ (M : A) (i : X ⟶ M) (_ : Mono i)
      (_ : (T.obj (n + 1)).map i = 0)
      (φ : (T.obj (n + 1)).obj X ⟶ (S.obj (n + 1)).obj X),
      T.δ n (cokerSeq i) (cokerSeq_shortExact i) ≫ φ =
        η_n.app (cokernel i) ≫ S.δ n (cokerSeq i) (cokerSeq_shortExact i) := by
    intro X
    obtain ⟨M, i, hi_mono, hi_zero⟩ := hT n X
    have : Mono i := hi_mono
    obtain ⟨φ, hφ⟩ := efface_desc_exists T S n η_n i hi_zero
    exact ⟨M, i, hi_mono, hi_zero, φ, hφ⟩
  choose M i hi_mono hi_zero φ hφ using hchoice
  have hnat : ∀ {X Y : A} (f : X ⟶ Y),
      (T.obj (n + 1)).map f ≫ φ Y = φ X ≫ (S.obj (n + 1)).map f := by
    intro X Y f
    have : Mono (i X) := hi_mono X
    have : Mono (i Y) := hi_mono Y
    exact efface_compare T S n η_n f (i X) (hi_zero X) (i Y) (hi_zero Y) (φ X) (hφ X) (φ Y) (hφ Y)
  let η_next : T.obj (n + 1) ⟶ S.obj (n + 1) :=
    { app := φ
      naturality := fun _ _ f => hnat f }
  refine ⟨η_next, ?_⟩
  intro E hE
  obtain ⟨N, k, hk_mono, hk_zero⟩ := hT n E.X₂
  have : Mono E.f := hE.mono_f
  have : Epi E.g := hE.epi_g
  have : Mono k := hk_mono
  let j : E.X₁ ⟶ N := E.f ≫ k
  have : Mono j := mono_comp E.f k
  have hj_zero : (T.obj (n + 1)).map j = 0 := by
    dsimp [j]
    rw [CategoryTheory.Functor.map_comp, hk_zero, comp_zero]
  obtain ⟨ψ, hψ⟩ := efface_desc_exists T S n η_n j hj_zero
  have hφψ : φ E.X₁ = ψ := by
    have : Mono (i E.X₁) := hi_mono E.X₁
    have hc := efface_compare T S n η_n (𝟙 E.X₁) (i E.X₁) (hi_zero E.X₁) j hj_zero
      (φ E.X₁) (hφ E.X₁) ψ hψ
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id] at hc
    exact hc.symm
  have hcomp_zero : E.f ≫ (k ≫ cokernel.π j) = 0 := by
    rw [← Category.assoc]
    exact cokernel.condition j
  obtain ⟨w, hw⟩ := hE.exact.desc' (k ≫ cokernel.π j) hcomp_zero
  let α : E ⟶ cokerSeq j :=
    { τ₁ := 𝟙 E.X₁
      τ₂ := k
      τ₃ := w
      comm₁₂ := by
        change 𝟙 E.X₁ ≫ j = E.f ≫ k
        rw [Category.id_comp]
      comm₂₃ := by
        change k ≫ cokernel.π j = E.g ≫ w
        exact hw.symm }
  have hEj : (cokerSeq j).ShortExact := cokerSeq_shortExact j
  have hTα : (T.obj n).map w ≫ T.δ n (cokerSeq j) hEj = T.δ n E hE := by
    have h := T.δ_natural n hE hEj α
    change (T.obj n).map w ≫ T.δ n (cokerSeq j) hEj = T.δ n E hE ≫ (T.obj (n + 1)).map (𝟙 E.X₁) at h
    exact h.trans (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  have hSα : (S.obj n).map w ≫ S.δ n (cokerSeq j) hEj = S.δ n E hE := by
    have h := S.δ_natural n hE hEj α
    change (S.obj n).map w ≫ S.δ n (cokerSeq j) hEj = S.δ n E hE ≫ (S.obj (n + 1)).map (𝟙 E.X₁) at h
    exact h.trans (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  exact (congrArg (η_n.app E.X₃ ≫ ·) hSα.symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ S.δ n (cokerSeq j) hEj) (η_n.naturality w).symm).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg ((T.obj n).map w ≫ ·) hψ.symm).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ ψ) hTα).trans <|
    congrArg (T.δ n E hE ≫ ·) hφψ.symm

private noncomputable def tohokuBuild {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {T S : CohomologicalDeltaFunctor A B} (hT : IsEffaceable T)
    (η₀ : T.obj 0 ⟶ S.obj 0) : (n : ℕ) → T.obj n ⟶ S.obj n
  | 0 => η₀
  | n + 1 => Classical.choose (efface_extend_step hT n (tohokuBuild hT η₀ n))

private theorem tohoku_universal {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T S : CohomologicalDeltaFunctor A B) (hT : IsEffaceable T)
    (η₀ : T.obj 0 ⟶ S.obj 0) :
    ∃! (η : DeltaFunctorMorphism T S), η.app 0 = η₀ := by
  have hbuild_comm : ∀ (n : ℕ) (E : ShortComplex A) (hE : E.ShortExact),
      (tohokuBuild hT η₀ n).app E.X₃ ≫ S.δ n E hE =
        T.δ n E hE ≫ (tohokuBuild hT η₀ (n + 1)).app E.X₁ :=
    fun n => Classical.choose_spec (efface_extend_step hT n (tohokuBuild hT η₀ n))
  refine ⟨⟨tohokuBuild hT η₀, hbuild_comm⟩, rfl, ?_⟩
  intro η' hη'0
  apply deltaFunctorMorphism_ext
  intro n
  induction n with
  | zero => exact hη'0
  | succ k ih =>
    apply efface_step_unique hT k (tohokuBuild hT η₀ k) (η'.app (k + 1))
      (tohokuBuild hT η₀ (k + 1))
    · intro E hE
      have hik : (tohokuBuild hT η₀ k).app E.X₃ = (η'.app k).app E.X₃ :=
        congrArg (fun t => t.app E.X₃) ih.symm
      rw [hik]
      exact η'.comm_δ k E hE
    · exact hbuild_comm k

/-! ## 2. Relative Sections Functor Properties on Sheaf Pairs -/

private lemma relSections_additive (X : TopCat.{0}) (U : Opens X) :
    (relSections X U).Additive where
  map_add {F G} φ ψ := by
    apply equalizer.hom_ext
    have hsum : (relSections X U).map (φ + ψ) ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
        kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ (φ + ψ).hom.app (Opposite.op ⊤) :=
      kernel.lift_ι _ _ _
    have h1 : (relSections X U).map φ ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
        kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ φ.hom.app (Opposite.op ⊤) :=
      kernel.lift_ι _ _ _
    have h2 : (relSections X U).map ψ ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
        kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ ψ.hom.app (Opposite.op ⊤) :=
      kernel.lift_ι _ _ _
    exact hsum.trans <|
      (Preadditive.comp_add _ _ _ _ _ _).trans <|
      (congrArg₂ (· + ·) h1.symm h2.symm).trans <|
      (Preadditive.add_comp _ _ _ _ _ _).symm

private lemma relSections_preserves_mono (X : TopCat.{0}) (U : Opens X)
    {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (i : F ⟶ G) (hi : Mono i) :
    Mono ((relSections X U).map i) := by
  have : Mono i := hi
  have : Mono ((TopCat.Sheaf.forget AddCommGrpCat.{0} X).map i) :=
    Functor.map_mono (TopCat.Sheaf.forget AddCommGrpCat.{0} X) i
  have : Mono (i.hom.app (Opposite.op ⊤)) :=
    Functor.map_mono ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op ⊤))
      ((TopCat.Sheaf.forget AddCommGrpCat.{0} X).map i)
  refine ⟨fun {Z} u v huv => ?_⟩
  apply (cancel_mono (kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op))).mp
  apply (cancel_mono (i.hom.app (Opposite.op ⊤))).mp
  have hli : (relSections X U).map i ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
      kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ i.hom.app (Opposite.op ⊤) :=
    kernel.lift_ι _ _ _
  calc
    (u ≫ kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) ≫ i.hom.app (Opposite.op ⊤)
      = u ≫ (kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ i.hom.app (Opposite.op ⊤)) :=
        Category.assoc _ _ _
    _ = u ≫ ((relSections X U).map i ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) :=
        congrArg (u ≫ ·) hli.symm
    _ = (u ≫ (relSections X U).map i) ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) :=
        (Category.assoc _ _ _).symm
    _ = (v ≫ (relSections X U).map i) ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op) :=
        congrArg (· ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) huv
    _ = v ≫ ((relSections X U).map i ≫ kernel.ι (G.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) :=
        Category.assoc _ _ _
    _ = v ≫ (kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ i.hom.app (Opposite.op ⊤)) :=
        congrArg (v ≫ ·) hli
    _ = (v ≫ kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op)) ≫ i.hom.app (Opposite.op ⊤) :=
        (Category.assoc _ _ _).symm

private lemma relSections_bot_iso (X : TopCat.{0}) :
    Nonempty (relSections X ⊥ ≅ globalSections X) := by
  have hzero_map : ∀ F : TopCat.Sheaf AddCommGrpCat.{0} X,
      F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op = 0 := by
    intro F
    have hterm : IsTerminal (F.obj.obj (Opposite.op ⊥)) := F.isTerminalOfEmpty
    exact hterm.hom_ext _ 0
  refine ⟨NatIso.ofComponents (fun F =>
    { hom := kernel.ι (F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op)
      inv := kernel.lift (F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op)
        (𝟙 (F.obj.obj (Opposite.op ⊤))) ((Category.id_comp _).trans (hzero_map F))
      hom_inv_id := by
        apply equalizer.hom_ext
        have hli : kernel.lift (F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op)
            (𝟙 (F.obj.obj (Opposite.op ⊤))) ((Category.id_comp _).trans (hzero_map F)) ≫
            kernel.ι (F.obj.map (homOfLE (le_top : (⊥ : Opens X) ≤ ⊤)).op) =
            𝟙 (F.obj.obj (Opposite.op ⊤)) := kernel.lift_ι _ _ _
        exact (Category.assoc _ _ _).trans <|
          (congrArg (kernel.ι _ ≫ ·) hli).trans <|
          (Category.comp_id _).trans (Category.id_comp _).symm
      inv_hom_id := kernel.lift_ι _ _ _ }) ?_⟩
  intro F G φ
  exact kernel.lift_ι _ _ _

private lemma relSectionsMap_id (X : TopCat.{0}) (U : Opens X)
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) :
    relSectionsMap (𝟙 X) (le_refl U) (𝟙 F) = 𝟙 ((relSections X U).obj F) := by
  apply equalizer.hom_ext
  simp only [relSectionsMap, kernel.lift_ι]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private lemma relSectionsMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : Opens X} {V : Opens Y} {W : Opens Z}
    (hUV : U ≤ (Opens.map f).obj V) (hVW : V ≤ (Opens.map g).obj W)
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {H : TopCat.Sheaf AddCommGrpCat.{0} Z}
    (φ : G ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).obj F)
    (ψ : H ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).obj G) :
    relSectionsMap g hVW ψ ≫ relSectionsMap f hUV φ =
      relSectionsMap (f ≫ g) (hUV.trans ((Opens.map f).monotone hVW))
        (ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map φ) := by
  apply equalizer.hom_ext
  have h1 : relSectionsMap f hUV φ ≫ kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
      kernel.ι (G.obj.map (homOfLE (le_top : V ≤ ⊤)).op) ≫ φ.hom.app (Opposite.op ⊤) :=
    kernel.lift_ι _ _ _
  have h2 : relSectionsMap g hVW ψ ≫ kernel.ι (G.obj.map (homOfLE (le_top : V ≤ ⊤)).op) =
      kernel.ι (H.obj.map (homOfLE (le_top : W ≤ ⊤)).op) ≫ ψ.hom.app (Opposite.op ⊤) :=
    kernel.lift_ι _ _ _
  have h3 : relSectionsMap (f ≫ g) (hUV.trans ((Opens.map f).monotone hVW))
        (ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map φ) ≫
      kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
      kernel.ι (H.obj.map (homOfLE (le_top : W ≤ ⊤)).op) ≫
        (ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map φ).hom.app (Opposite.op ⊤) :=
    kernel.lift_ι _ _ _
  change (relSectionsMap g hVW ψ ≫ relSectionsMap f hUV φ) ≫
      kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op) =
    relSectionsMap (f ≫ g) (hUV.trans ((Opens.map f).monotone hVW))
      (ψ ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map φ) ≫
      kernel.ι (F.obj.map (homOfLE (le_top : U ≤ ⊤)).op)
  exact (Category.assoc _ _ _).trans <|
    (congrArg (relSectionsMap g hVW ψ ≫ ·) h1).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ φ.hom.app (Opposite.op ⊤)) h2).trans <|
    (Category.assoc _ _ _).trans <|
    h3.symm

/-! ## 3. Axiomatic Uniqueness of Effaceable Sheaf Cohomology -/

private def deltaMorphismComp {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {R T S : CohomologicalDeltaFunctor A B}
    (α : DeltaFunctorMorphism R T) (β : DeltaFunctorMorphism T S) :
    DeltaFunctorMorphism R S where
  app n := α.app n ≫ β.app n
  comm_δ n E hE := by
    simp only [NatTrans.comp_app, Category.assoc]
    rw [β.comm_δ n E hE, ← Category.assoc, α.comm_δ n E hE, Category.assoc]

private def deltaMorphismId {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T : CohomologicalDeltaFunctor A B) : DeltaFunctorMorphism T T where
  app n := 𝟙 (T.obj n)
  comm_δ n E hE := by simp

private theorem sheaf_cohomology_unique (X : TopCat.{0}) (U : Opens X)
    (T S : CohomologicalDeltaFunctor (TopCat.Sheaf AddCommGrpCat.{0} X) AddCommGrpCat.{0})
    (hT : IsEffaceable T) (hS : IsEffaceable S)
    (eT : T.obj 0 ≅ relSections X U) (eS : S.obj 0 ≅ relSections X U) :
    ∃! (e : DeltaFunctorIso T S),
      e.hom.app 0 = eT.hom ≫ eS.inv ∧ e.inv.app 0 = eS.hom ≫ eT.inv := by
  obtain ⟨η, hη0, hη_uniq⟩ := tohoku_universal T S hT (eT.hom ≫ eS.inv)
  obtain ⟨ξ, hξ0, hξ_uniq⟩ := tohoku_universal S T hS (eS.hom ≫ eT.inv)
  have hηξ : deltaMorphismComp η ξ = deltaMorphismId T := by
    obtain ⟨u, _, hu_uniq⟩ := tohoku_universal T T hT (𝟙 (T.obj 0))
    have h1 : deltaMorphismComp η ξ = u := hu_uniq _ (by
      dsimp [deltaMorphismComp]
      rw [hη0, hξ0, Category.assoc, ← Category.assoc eS.inv, eS.inv_hom_id,
        Category.id_comp, eT.hom_inv_id])
    have h2 : deltaMorphismId T = u := hu_uniq _ rfl
    exact h1.trans h2.symm
  have hξη : deltaMorphismComp ξ η = deltaMorphismId S := by
    obtain ⟨u, _, hu_uniq⟩ := tohoku_universal S S hS (𝟙 (S.obj 0))
    have h1 : deltaMorphismComp ξ η = u := hu_uniq _ (by
      dsimp [deltaMorphismComp]
      rw [hξ0, hη0, Category.assoc, ← Category.assoc eT.inv, eT.inv_hom_id,
        Category.id_comp, eS.hom_inv_id])
    have h2 : deltaMorphismId S = u := hu_uniq _ rfl
    exact h1.trans h2.symm
  refine ⟨⟨η, ξ, fun n => congrFun (congrArg DeltaFunctorMorphism.app hηξ) n,
    fun n => congrFun (congrArg DeltaFunctorMorphism.app hξη) n⟩, ⟨hη0, hξ0⟩, ?_⟩
  intro e' ⟨he'1, he'2⟩
  exact deltaFunctorIso_ext (hη_uniq e'.hom he'1) (hξ_uniq e'.inv he'2)

/-! ## 4. General Construction of Extraordinary `δ`-Functors via 2-Periodic Direct Sum -/

private noncomputable def biprodFunctor {A : Type 1} [Category.{0} A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (F G : A ⥤ B) : A ⥤ B where
  obj X := F.obj X ⊞ G.obj X
  map f := biprod.map (F.map f) (G.map f)
  map_id X := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp
  map_comp f g := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp

private lemma biprodFunctor_additive {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (F G : A ⥤ B) [F.Additive] [G.Additive] : (biprodFunctor F G).Additive where
  map_add {X Y} f g := by
    change biprod.map (F.map (f + g)) (G.map (f + g)) =
      biprod.map (F.map f) (G.map f) + biprod.map (F.map g) (G.map g)
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp

private lemma epi_biprod_map {B : Type 1} [Category.{0} B] [Abelian B]
    {X₁ Y₁ X₂ Y₂ : B} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [Epi f] [Epi g] :
    Epi (biprod.map f g) := by
  refine ⟨fun {Z} u v huv => ?_⟩
  apply biprod.hom_ext'
  · apply (cancel_epi f).mp
    have h := congrArg (biprod.inl ≫ ·) huv
    simpa only [← Category.assoc, biprod.inl_map] using h
  · apply (cancel_epi g).mp
    have h := congrArg (biprod.inr ≫ ·) huv
    simpa only [← Category.assoc, biprod.inr_map] using h

private lemma biprod_map_comp_eq {B : Type 1} [Category.{0} B] [Abelian B]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : B}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    biprod.map f₁ f₂ ≫ biprod.map g₁ g₂ = biprod.map (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp

private lemma exact_biprod {B : Type 1} [Category.{0} B] [Abelian B]
    (S₁ S₂ : ShortComplex B) (h₁ : S₁.Exact) (h₂ : S₂.Exact) :
    (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      (by rw [biprod_map_comp_eq, S₁.zero, S₂.zero]; apply biprod.hom_ext <;> simp)).Exact := by
  let S := ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
    (by rw [biprod_map_comp_eq, S₁.zero, S₂.zero]; apply biprod.hom_ext <;> simp)
  change S.Exact
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have : Epi (kernel.lift S₁.g S₁.f S₁.zero) := h₁.epi_kernelLift
  have : Epi (kernel.lift S₂.g S₂.f S₂.zero) := h₂.epi_kernelLift
  let e : kernel S₁.g ⊞ kernel S₂.g ≅ kernel S.g :=
    { hom := kernel.lift S.g (biprod.map (kernel.ι S₁.g) (kernel.ι S₂.g)) (by
        dsimp [S]
        rw [biprod_map_comp_eq, kernel.condition, kernel.condition]
        apply biprod.hom_ext <;> simp)
      inv := biprod.lift
        (kernel.lift S₁.g (kernel.ι S.g ≫ biprod.fst) (by
          rw [Category.assoc, ← biprod.map_fst S₁.g S₂.g, ← Category.assoc,
            kernel.condition, zero_comp]))
        (kernel.lift S₂.g (kernel.ι S.g ≫ biprod.snd) (by
          rw [Category.assoc, ← biprod.map_snd S₁.g S₂.g, ← Category.assoc,
            kernel.condition, zero_comp]))
      hom_inv_id := by
        apply biprod.hom_ext <;> apply equalizer.hom_ext <;> simp
      inv_hom_id := by
        apply equalizer.hom_ext
        apply biprod.hom_ext <;> simp }
  have hfac : biprod.map (kernel.lift S₁.g S₁.f S₁.zero) (kernel.lift S₂.g S₂.f S₂.zero) ≫ e.hom =
      kernel.lift S.g S.f S.zero := by
    apply equalizer.hom_ext
    apply biprod.hom_ext' <;> simp [S, e]
  have : Epi (biprod.map (kernel.lift S₁.g S₁.f S₁.zero) (kernel.lift S₂.g S₂.f S₂.zero)) :=
    epi_biprod_map _ _
  have : IsIso e.hom := e.isIso_hom
  rw [← hfac]
  exact epi_comp _ _

private lemma exact_inl_biprod_mono {B : Type 1} [Category.{0} B] [Abelian B]
    {X Y Z W U : B} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact)
    (m : W ⟶ U) [Mono m] :
    (ShortComplex.mk (f ≫ biprod.inl) (biprod.map g m)
      (by rw [Category.assoc, biprod.inl_map, ← Category.assoc, hfg, zero_comp])).Exact := by
  let S := ShortComplex.mk (f ≫ biprod.inl) (biprod.map g m)
    (by rw [Category.assoc, biprod.inl_map, ← Category.assoc, hfg, zero_comp])
  change S.Exact
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have : Epi (kernel.lift g f hfg) := hex.epi_kernelLift
  have hsnd_zero : kernel.ι S.g ≫ biprod.snd = 0 := by
    apply (cancel_mono m).mp
    rw [Category.assoc, ← biprod.map_snd g m, ← Category.assoc, kernel.condition, zero_comp,
      zero_comp]
  let e : kernel g ≅ kernel S.g :=
    { hom := kernel.lift S.g (kernel.ι g ≫ biprod.inl) (by
        dsimp [S]
        rw [Category.assoc, biprod.inl_map, ← Category.assoc, kernel.condition, zero_comp])
      inv := kernel.lift g (kernel.ι S.g ≫ biprod.fst) (by
        rw [Category.assoc, ← biprod.map_fst g m, ← Category.assoc, kernel.condition, zero_comp])
      hom_inv_id := by
        apply equalizer.hom_ext
        simp
      inv_hom_id := by
        apply equalizer.hom_ext
        apply biprod.hom_ext
        · simp
        · simp [hsnd_zero] }
  have hfac : kernel.lift g f hfg ≫ e.hom = kernel.lift S.g S.f S.zero := by
    apply equalizer.hom_ext
    simp [S, e]
  have : IsIso e.hom := e.isIso_hom
  rw [← hfac]
  exact epi_comp _ _

private noncomputable def shiftAdd2 {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T : CohomologicalDeltaFunctor A B)
    (hMono0 : ∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i)) :
    CohomologicalDeltaFunctor A B where
  obj
    | 0 => T.obj 0
    | 1 => T.obj 1
    | n + 2 => biprodFunctor (T.obj (n + 2)) (T.obj n)
  additive n := by
    match n with
    | 0 => exact T.additive 0
    | 1 => exact T.additive 1
    | n + 2 =>
      have := T.additive (n + 2)
      have := T.additive n
      exact biprodFunctor_additive (T.obj (n + 2)) (T.obj n)
  δ n S hS :=
    match n with
    | 0 => T.δ 0 S hS
    | 1 => T.δ 1 S hS ≫ biprod.inl
    | n + 2 => biprod.map (T.δ (n + 2) S hS) (T.δ n S hS)
  δ_natural n S₁ S₂ h₁ h₂ φ := by
    match n with
    | 0 => exact T.δ_natural 0 h₁ h₂ φ
    | 1 =>
      dsimp [biprodFunctor]
      rw [← Category.assoc, T.δ_natural 1 h₁ h₂ φ, Category.assoc, Category.assoc, biprod.inl_map]
    | n + 2 =>
      dsimp [biprodFunctor]
      rw [biprod_map_comp_eq, biprod_map_comp_eq, T.δ_natural (n + 2) h₁ h₂ φ, T.δ_natural n h₁ h₂ φ]
  exact_mid n S hS := by
    match n with
    | 0 => exact T.exact_mid 0 S hS
    | 1 => exact T.exact_mid 1 S hS
    | n + 2 =>
      have := T.additive (n + 2)
      have := T.additive n
      exact exact_biprod (S.map (T.obj (n + 2))) (S.map (T.obj n))
        (T.exact_mid (n + 2) S hS) (T.exact_mid n S hS)
  zero_left n S hS := by
    match n with
    | 0 => exact T.zero_left 0 S hS
    | 1 =>
      change (T.obj 1).map S.g ≫ (T.δ 1 S hS ≫ biprod.inl) = 0
      rw [← Category.assoc, T.zero_left 1 S hS, zero_comp]
    | n + 2 =>
      change biprod.map ((T.obj (n + 2)).map S.g) ((T.obj n).map S.g) ≫
          biprod.map (T.δ (n + 2) S hS) (T.δ n S hS) = 0
      rw [biprod_map_comp_eq, T.zero_left (n + 2) S hS, T.zero_left n S hS]
      apply biprod.hom_ext <;> simp
  exact_left n S hS := by
    match n with
    | 0 => exact T.exact_left 0 S hS
    | 1 =>
      have hex := T.exact_left 1 S hS
      let e : ShortComplex.mk ((T.obj 1).map S.g) (T.δ 1 S hS) (T.zero_left 1 S hS) ⟶
          ShortComplex.mk ((T.obj 1).map S.g) (T.δ 1 S hS ≫ biprod.inl)
            (by rw [← Category.assoc, T.zero_left 1 S hS, zero_comp]) :=
        { τ₁ := 𝟙 _
          τ₂ := 𝟙 _
          τ₃ := (biprod.inl : (T.obj 2).obj S.X₁ ⟶ (T.obj 2).obj S.X₁ ⊞ (T.obj 0).obj S.X₁)
          comm₁₂ := by simp
          comm₂₃ := by simp }
      have : Epi e.τ₁ := inferInstance
      have : IsIso e.τ₂ := inferInstance
      have : Mono e.τ₃ := inferInstance
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono e).mp hex
    | n + 2 =>
      exact exact_biprod
        (ShortComplex.mk ((T.obj (n + 2)).map S.g) (T.δ (n + 2) S hS) (T.zero_left (n + 2) S hS))
        (ShortComplex.mk ((T.obj n).map S.g) (T.δ n S hS) (T.zero_left n S hS))
        (T.exact_left (n + 2) S hS) (T.exact_left n S hS)
  zero_right n S hS := by
    match n with
    | 0 => exact T.zero_right 0 S hS
    | 1 =>
      change (T.δ 1 S hS ≫ biprod.inl) ≫ biprod.map ((T.obj 2).map S.f) ((T.obj 0).map S.f) = 0
      rw [Category.assoc, biprod.inl_map, ← Category.assoc, T.zero_right 1 S hS, zero_comp]
    | n + 2 =>
      change biprod.map (T.δ (n + 2) S hS) (T.δ n S hS) ≫
          biprod.map ((T.obj (n + 3)).map S.f) ((T.obj (n + 1)).map S.f) = 0
      rw [biprod_map_comp_eq, T.zero_right (n + 2) S hS, T.zero_right n S hS]
      apply biprod.hom_ext <;> simp
  exact_right n S hS := by
    match n with
    | 0 => exact T.exact_right 0 S hS
    | 1 =>
      have : Mono ((T.obj 0).map S.f) := hMono0 S.f hS.mono_f
      exact exact_inl_biprod_mono (T.δ 1 S hS) ((T.obj 2).map S.f) (T.zero_right 1 S hS)
        (T.exact_right 1 S hS) ((T.obj 0).map S.f)
    | n + 2 =>
      exact exact_biprod
        (ShortComplex.mk (T.δ (n + 2) S hS) ((T.obj (n + 3)).map S.f) (T.zero_right (n + 2) S hS))
        (ShortComplex.mk (T.δ n S hS) ((T.obj (n + 1)).map S.f) (T.zero_right n S hS))
        (T.exact_right (n + 2) S hS) (T.exact_right n S hS)

private lemma isEffaceable_of_iso {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    {T S : CohomologicalDeltaFunctor A B} (e : DeltaFunctorIso T S) (hS : IsEffaceable S) :
    IsEffaceable T := by
  intro n X
  obtain ⟨M, i, hi_mono, hi_zero⟩ := hS n X
  refine ⟨M, i, hi_mono, ?_⟩
  have h1 : (T.obj (n + 1)).map i =
      (e.hom.app (n + 1)).app X ≫ (S.obj (n + 1)).map i ≫ (e.inv.app (n + 1)).app M := by
    rw [← Category.assoc, ← (e.hom.app (n + 1)).naturality i, Category.assoc]
    have hcancel : (e.hom.app (n + 1)).app M ≫ (e.inv.app (n + 1)).app M = 𝟙 _ := by
      simpa using congrArg (fun t => t.app M) (e.hom_inv_id (n + 1))
    rw [hcancel, Category.comp_id]
  rw [h1, hi_zero, zero_comp, comp_zero]

private lemma shiftAdd2_not_effaceable {A : Type 1} [Category.{0} A] [Abelian A]
    {B : Type 1} [Category.{0} B] [Abelian B]
    (T : CohomologicalDeltaFunctor A B)
    (hMono0 : ∀ {X Y : A} (i : X ⟶ Y), Mono i → Mono ((T.obj 0).map i))
    {X : A} (hX : ¬ IsZero ((T.obj 0).obj X)) :
    ¬ IsEffaceable (shiftAdd2 T hMono0) := by
  intro heff
  obtain ⟨M, i, hi_mono, hi_zero⟩ := heff 1 X
  have : Mono ((T.obj 0).map i) := hMono0 i hi_mono
  have h0 : (T.obj 0).map i = 0 := by
    have hi_zero' : biprod.map ((T.obj 2).map i) ((T.obj 0).map i) =
        (0 : ((T.obj 2).obj X ⊞ (T.obj 0).obj X) ⟶ ((T.obj 2).obj M ⊞ (T.obj 0).obj M)) := hi_zero
    have h := congrArg (fun t => biprod.inr ≫ t ≫ biprod.snd) hi_zero'
    simp only [zero_comp, comp_zero, biprod.inr_map_assoc, biprod.inr_snd, Category.comp_id] at h
    exact h
  apply hX
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono ((T.obj 0).map i)).mp
  rw [Category.id_comp, zero_comp, h0]

/-! ## 5. Concrete Ordinary vs. Extraordinary Sheaf Cohomology on `TopCat.of PUnit` -/

private lemma globalSections_additive (X : TopCat.{0}) : (globalSections X).Additive where
  map_add {_ _} _ _ := rfl

private lemma exact_of_epi_zero {B : Type 1} [Category.{0} B] [Abelian B]
    {X Y Z : B} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.mk f (0 : Y ⟶ Z) comp_zero).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have : IsIso (kernel.ι (0 : Y ⟶ Z)) :=
    ⟨⟨kernel.lift (0 : Y ⟶ Z) (𝟙 Y) comp_zero, by apply equalizer.hom_ext; simp,
      kernel.lift_ι _ _ _⟩⟩
  have hfac : f ≫ inv (kernel.ι (0 : Y ⟶ Z)) = kernel.lift (0 : Y ⟶ Z) f comp_zero := by
    apply (cancel_mono (kernel.ι (0 : Y ⟶ Z))).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, kernel.lift_ι]
  rw [← hfac]
  exact epi_comp _ _

private noncomputable def ptGlobalSectionsIsoStalk :
    globalSections (TopCat.of PUnit.{1}) ≅
      TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of PUnit.{1}) ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
          (PUnit.unit : (TopCat.of PUnit.{1} : Type 0)) := by
  let pt : TopCat.{0} := TopCat.of PUnit.{1}
  let p : pt := PUnit.unit
  have htop_eq : ∀ U : OpenNhds p, U = ⊤ := by
    intro U
    apply Subtype.ext
    ext x
    cases x
    exact ⟨fun _ => trivial, fun _ => U.2⟩
  refine NatIso.ofComponents (fun F =>
    let J := (OpenNhds.inclusion p).op ⋙ F.obj
    let c : Cocone J :=
      { pt := F.obj.obj (Opposite.op ⊤)
        ι :=
          { app := fun U => F.obj.map (homOfLE (by rw [htop_eq U.unop]; exact le_rfl)).op
            naturality := fun U V f =>
              (F.obj.map_comp _ _).symm.trans (Category.comp_id _).symm } }
    { hom := colimit.ι J (Opposite.op ⊤)
      inv := colimit.desc J c
      hom_inv_id := (colimit.ι_desc c (Opposite.op ⊤)).trans (F.obj.map_id (Opposite.op ⊤))
      inv_hom_id := by
        apply colimit.hom_ext
        intro U
        have hU : U = Opposite.op ⊤ := Opposite.unop_injective (htop_eq U.unop)
        subst hU
        exact (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ colimit.ι J (Opposite.op ⊤)) (colimit.ι_desc c (Opposite.op ⊤))).trans <|
          (congrArg (· ≫ colimit.ι J (Opposite.op ⊤)) (F.obj.map_id (Opposite.op ⊤))).trans <|
          (Category.id_comp _).trans (Category.comp_id _).symm }) ?_
  intro F G φ
  exact (colimit.ι_map (Functor.whiskerLeft (OpenNhds.inclusion p).op φ.hom) (Opposite.op (⊤ : OpenNhds p))).symm

private lemma ptGlobalSections_preserves_shortExact
    (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1})))
    (hS : S.ShortExact) :
    have := globalSections_additive (TopCat.of PUnit.{1})
    (S.map (globalSections (TopCat.of PUnit.{1}))).ShortExact := by
  let pt : TopCat.{0} := TopCat.of PUnit.{1}
  let p : pt := PUnit.unit
  let stalkF := TopCat.Sheaf.forget AddCommGrpCat.{0} pt ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p
  have hS_stalk : (S.map stalkF).ShortExact := by
    have : PreservesFiniteColimits stalkF := inferInstance
    have : PreservesFiniteLimits stalkF := inferInstance
    exact hS.map_of_exact stalkF
  have : (globalSections pt).Additive := globalSections_additive pt
  have hiso : S.map (globalSections pt) ≅ S.map stalkF :=
    ShortComplex.mapNatIso S ptGlobalSectionsIsoStalk
  exact ShortComplex.shortExact_of_iso hiso.symm hS_stalk

private noncomputable def ptZeroFunctor :
    TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}) ⥤ AddCommGrpCat.{0} :=
  (Functor.const _).obj (0 : AddCommGrpCat.{0})

private lemma ptZeroFunctor_additive : ptZeroFunctor.Additive where
  map_add {_ _} _ _ := by
    dsimp [ptZeroFunctor]
    exact (isZero_zero AddCommGrpCat.{0}).eq_of_src _ _

private noncomputable def ptOrdinaryCohomology :
    CohomologicalDeltaFunctor (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}))
      AddCommGrpCat.{0} where
  obj
    | 0 => globalSections (TopCat.of PUnit.{1})
    | _ + 1 => ptZeroFunctor
  additive n := by
    match n with
    | 0 => exact globalSections_additive (TopCat.of PUnit.{1})
    | _ + 1 => exact ptZeroFunctor_additive
  δ _ _ _ := 0
  δ_natural _ _ _ _ := by simp
  exact_mid n S hS := by
    match n with
    | 0 =>
      have := globalSections_additive (TopCat.of PUnit.{1})
      exact (ptGlobalSections_preserves_shortExact S hS).exact
    | _ + 1 =>
      exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero AddCommGrpCat.{0})
  zero_left _ _ _ := comp_zero
  exact_left n S hS := by
    match n with
    | 0 =>
      have := globalSections_additive (TopCat.of PUnit.{1})
      have : Epi ((globalSections (TopCat.of PUnit.{1})).map S.g) :=
        (ptGlobalSections_preserves_shortExact S hS).epi_g
      exact exact_of_epi_zero ((globalSections (TopCat.of PUnit.{1})).map S.g)
    | _ + 1 =>
      exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero AddCommGrpCat.{0})
  zero_right _ _ _ := zero_comp
  exact_right _ _ _ := ShortComplex.exact_of_isZero_X₂ _ (isZero_zero AddCommGrpCat.{0})

private lemma ptOrdinaryCohomology_effaceable : IsEffaceable ptOrdinaryCohomology := by
  intro n X
  refine ⟨X, 𝟙 X, inferInstance, ?_⟩
  exact (isZero_zero AddCommGrpCat.{0}).eq_of_src _ _

private lemma pt_has_nonzero_sheaf :
    ∃ F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1}),
      ¬ IsZero ((globalSections (TopCat.of PUnit.{1})).obj F) := by
  classical
  let pt : TopCat.{0} := TopCat.of PUnit.{1}
  let p : pt := PUnit.unit
  let Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  refine ⟨skyscraperSheaf p Z, ?_⟩
  intro hz
  have h1 : (1 : ℤ) = (0 : ℤ) := by
    have hmem : p ∈ (⊤ : Opens pt) := trivial
    have hobj : (globalSections pt).obj (skyscraperSheaf p Z) = Z := by
      dsimp [globalSections, skyscraperSheaf, skyscraperPresheaf]
      rw [if_pos hmem]
    have hz' : IsZero Z := hz.of_iso (eqToIso hobj.symm)
    have h0 : (𝟙 Z : Z ⟶ Z) = 0 := IsZero.eq_of_src hz' _ _
    exact congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) h0
  omega

/-- Main theorem `OMA.solution` proving `OMA.S_mo_113812.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_113812.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ B _ _ T S hT η₀
    exact tohoku_universal T S hT η₀
  · intro X U
    exact ⟨relSections_additive X U, fun i hi => relSections_preserves_mono X U i hi⟩
  · intro X
    exact relSections_bot_iso X
  · refine ⟨relSectionsMap_id, ?_⟩
    intro X Y Z f g U V W hUV hVW F G H φ ψ
    exact relSectionsMap_comp f g hUV hVW φ ψ
  · intro X U T S hT hS eT eS
    exact sheaf_cohomology_unique X U T S hT hS eT eS
  · intro A _ _ B _ _ T hMono0
    refine ⟨shiftAdd2 T hMono0, ⟨Iso.refl (T.obj 0)⟩, ?_⟩
    intro ⟨X, hX⟩
    have hnot : ¬ IsEffaceable (shiftAdd2 T hMono0) := shiftAdd2_not_effaceable T hMono0 hX
    refine ⟨hnot, fun hT => ⟨fun e => hnot (isEffaceable_of_iso e hT)⟩⟩
  · have hMono0 : ∀ {F G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of PUnit.{1})}
        (i : F ⟶ G), Mono i → Mono ((ptOrdinaryCohomology.obj 0).map i) := by
      intro F G i hi
      have : Mono i := hi
      have : Mono ((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of PUnit.{1})).map i) :=
        Functor.map_mono _ i
      exact Functor.map_mono
        ((evaluation (Opens (TopCat.of PUnit.{1}))ᵒᵖ AddCommGrpCat.{0}).obj (Opposite.op ⊤))
        ((TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of PUnit.{1})).map i)
    let H_ext := shiftAdd2 ptOrdinaryCohomology hMono0
    obtain ⟨F, hF⟩ := pt_has_nonzero_sheaf
    have hnot : ¬ IsEffaceable H_ext := shiftAdd2_not_effaceable ptOrdinaryCohomology hMono0 hF
    refine ⟨ptOrdinaryCohomology, H_ext, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩,
      ptOrdinaryCohomology_effaceable, hnot, ?_⟩
    exact ⟨fun e => hnot (isEffaceable_of_iso
      ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩ ptOrdinaryCohomology_effaceable)⟩
