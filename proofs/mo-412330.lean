import OMAStatements.S_mo_412330

open TopologicalSpace

private lemma stalk_vanishing_finset
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : I → Type*) [∀ i, Zero (M i)]
    (ψ : ∀ {i j : I}, i ≤ j → M i → M j)
    (hcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (v : M i),
      ψ (hij.trans hjk) v = ψ hjk (ψ hij v))
    (hzero : ∀ {i j : I} (hij : i ≤ j), ψ hij 0 = 0)
    (i : I) (G : Finset (M i))
    (hG : ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, ψ hij g = 0) → ∀ v : M i, ψ hij v = 0)
    (hcolim : ∀ v : M i, ∃ j : I, ∃ hij : i ≤ j, ψ hij v = 0) :
    ∃ j : I, ∃ hij : i ≤ j, ∀ v : M i, ψ hij v = 0 := by
  classical
  have hfin : ∀ S : Finset (M i), ∃ j : I, ∃ hij : i ≤ j, ∀ g ∈ S, ψ hij g = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        exact ⟨i, le_refl i, fun _ hg => (Finset.notMem_empty _ hg).elim⟩
    | @insert a s _ ih =>
        rcases ih with ⟨j₁, hj₁, hs⟩
        rcases hcolim a with ⟨j₂, hj₂, ha⟩
        rcases directed_of (· ≤ ·) j₁ j₂ with ⟨j, hj₁j, hj₂j⟩
        refine ⟨j, hj₁.trans hj₁j, fun g hg => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hgs
        · rw [show hj₁.trans hj₁j = hj₂.trans hj₂j from Subsingleton.elim _ _,
            hcomp hj₂ hj₂j g, ha, hzero hj₂j]
        · rw [hcomp hj₁ hj₁j g, hs g hgs, hzero hj₁j]
  rcases hfin G with ⟨j, hij, hGj⟩
  exact ⟨j, hij, hG hij hGj⟩

private lemma noetherian_stalk_conservativity
    {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (F : I → X → Type*) [∀ i x, Zero (F i x)]
    (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x)
    (hsober : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z)
    (hcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
      φ (hij.trans hjk) x v = φ hjk x (φ hij x v))
    (hzero : ∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0)
    (hfin : ∀ (i : I) (x : X), ∃ G : Finset (F i x),
      ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0)
    (hspread : ∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
      IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
      (∀ v : F i η, φ hij η v = 0) →
      ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0)
    (hcolim : ∀ (x : X) (i : I) (v : F i x), ∃ j : I, ∃ hij : i ≤ j, φ hij x v = 0) :
    ∀ i : I, ∃ j : I, ∃ hij : i ≤ j, ∀ (x : X) (v : F i x), φ hij x v = 0 := by
  have hwfLT : WellFoundedLT (Closeds X) :=
    ((noetherianSpace_TFAE X).out 0 1).mp ‹NoetherianSpace X›
  have hwf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := hwfLT.wf
  have hclosed : ∀ (Z : Closeds X) (i : I),
      ∃ j : I, ∃ hij : i ≤ j, ∀ x ∈ (Z : Set X), ∀ v : F i x, φ hij x v = 0 := by
    intro Z
    induction Z using hwf.induction with
    | h Z ih =>
      intro i
      by_cases hne : (Z : Set X).Nonempty
      · by_cases hirr : IsIrreducible (Z : Set X)
        · rcases hsober Z Z.isClosed hirr with ⟨η, hηZ, hηcl⟩
          rcases hfin i η with ⟨G, hG⟩
          rcases stalk_vanishing_finset (fun k => F k η) (fun h => φ h η)
            (fun hij hjk v => hcomp hij hjk η v) (fun hij => hzero hij η)
            i G hG (hcolim η i) with ⟨j₀, hj₀, hvanη⟩
          rcases hspread hj₀ Z η Z.isClosed hirr hηZ hηcl hvanη with
            ⟨U, hUopen, hηU, hvanU⟩
          let Z' : Closeds X := ⟨(Z : Set X) \ U, Z.isClosed.sdiff hUopen⟩
          have hZ'lt : Z' < Z := by
            refine lt_of_le_of_ne Set.sdiff_subset ?_
            intro heq
            have hηZ' : η ∈ (Z' : Set X) := heq.symm ▸ hηZ
            exact hηZ'.2 hηU
          rcases ih Z' hZ'lt j₀ with ⟨j, hj, hvanZ'⟩
          refine ⟨j, hj₀.trans hj, fun x hxZ v => ?_⟩
          rw [hcomp hj₀ hj x v]
          by_cases hxU : x ∈ U
          · rw [hvanU x ⟨hxZ, hxU⟩ v, hzero hj x]
          · exact hvanZ' x ⟨hxZ, hxU⟩ (φ hj₀ x v)
        · have hnotpre : ¬ IsPreirreducible (Z : Set X) := fun hpre => hirr ⟨hne, hpre⟩
          unfold IsPreirreducible at hnotpre
          simp only [not_forall] at hnotpre
          rcases hnotpre with ⟨U, V, hUopen, hVopen, hZU, hZV, hZUV⟩
          let Z₁ : Closeds X := ⟨(Z : Set X) \ U, Z.isClosed.sdiff hUopen⟩
          let Z₂ : Closeds X := ⟨(Z : Set X) \ V, Z.isClosed.sdiff hVopen⟩
          have hZ₁lt : Z₁ < Z := by
            refine lt_of_le_of_ne Set.sdiff_subset ?_
            intro heq
            rcases hZU with ⟨x, hxZ, hxU⟩
            have hxZ₁ : x ∈ (Z₁ : Set X) := heq.symm ▸ hxZ
            exact hxZ₁.2 hxU
          have hZ₂lt : Z₂ < Z := by
            refine lt_of_le_of_ne Set.sdiff_subset ?_
            intro heq
            rcases hZV with ⟨x, hxZ, hxV⟩
            have hxZ₂ : x ∈ (Z₂ : Set X) := heq.symm ▸ hxZ
            exact hxZ₂.2 hxV
          rcases ih Z₁ hZ₁lt i with ⟨j₁, hj₁, hvan₁⟩
          rcases ih Z₂ hZ₂lt j₁ with ⟨j₂, hj₂, hvan₂⟩
          refine ⟨j₂, hj₁.trans hj₂, fun x hxZ v => ?_⟩
          rw [hcomp hj₁ hj₂ x v]
          by_cases hxU : x ∈ U
          · have hxV : x ∉ V := fun hxV => hZUV ⟨x, hxZ, hxU, hxV⟩
            exact hvan₂ x ⟨hxZ, hxV⟩ (φ hj₁ x v)
          · rw [hvan₁ x ⟨hxZ, hxU⟩ v, hzero hj₂ x]
      · refine ⟨i, le_refl i, fun x hxZ _ => (hne ⟨x, hxZ⟩).elim⟩
  intro i
  rcases hclosed ⊤ i with ⟨j, hij, hvan⟩
  exact ⟨j, hij, fun x v => hvan x trivial v⟩

private lemma closed_points_counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : NoetherianSpace X)
      (I : Type) (_ : Preorder I) (_ : IsDirected I (· ≤ ·))
      (F : I → X → Type) (_ : ∀ i x, Zero (F i x))
      (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x),
      (∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z) ∧
      (∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
        φ (hij.trans hjk) x v = φ hjk x (φ hij x v)) ∧
      (∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0) ∧
      (∀ (i : I) (x : X), ∃ G : Finset (F i x),
        ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0) ∧
      (∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
        IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
        (∀ v : F i η, φ hij η v = 0) →
        ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0) ∧
      (∀ x : X, IsClosed ({x} : Set X) → ∀ (i : I) (v : F i x), v = 0) ∧
      (∃ (η : X) (i : I) (v : F i η), ∀ (j : I) (hij : i ≤ j), φ hij η v ≠ 0) := by
  let instTop : TopologicalSpace Bool :=
    { IsOpen := fun s => s = ∅ ∨ false ∈ s
      isOpen_univ := Or.inr trivial
      isOpen_inter := fun s t hs ht => by
        rcases hs with rfl | hfs
        · exact Or.inl (Set.empty_inter t)
        · rcases ht with rfl | hft
          · exact Or.inl (Set.inter_empty s)
          · exact Or.inr ⟨hfs, hft⟩
      isOpen_sUnion := fun S hS => by
        by_cases h : ∃ s ∈ S, false ∈ s
        · rcases h with ⟨s, hsS, hfs⟩
          exact Or.inr ⟨s, hsS, hfs⟩
        · left
          ext b
          simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro s hsS hbs
          rcases hS s hsS with rfl | hfs
          · exact hbs
          · exact h ⟨s, hsS, hfs⟩ }
  have instNoeth : @NoetherianSpace Bool instTop :=
    (@noetherianSpace_iff_isCompact Bool instTop).mpr fun s => s.toFinite.isCompact
  let F : Unit → Bool → Type := fun _ b => if b then Unit else Bool
  let instZero : ∀ i x, Zero (F i x) := fun _ b =>
    match b with
    | true => ⟨()⟩
    | false => ⟨false⟩
  let φ : ∀ {i j : Unit}, i ≤ j → ∀ x : Bool, F i x → F j x := fun _ _ v => v
  refine ⟨Bool, instTop, instNoeth, Unit, inferInstance, inferInstance, F, instZero, φ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZcl hZirr
    have hZopenC : Zᶜ = ∅ ∨ false ∈ Zᶜ := hZcl.isOpen_compl
    rcases hZopenC with hcompl | hfnot
    · refine ⟨false, ?_, ?_⟩
      · by_contra hf
        have : false ∈ Zᶜ := hf
        rw [hcompl] at this
        exact this
      · have hZuniv : Z = Set.univ := Set.compl_empty_iff.mp hcompl
        rw [hZuniv]
        apply Set.Subset.antisymm (Set.subset_univ _)
        intro b _
        rw [@mem_closure_iff Bool instTop]
        intro o ho _
        rcases ho with rfl | hfo
        · contradiction
        · exact ⟨false, hfo, rfl⟩
    · refine ⟨true, ?_, ?_⟩
      · rcases hZirr.1 with ⟨b, hbZ⟩
        cases b with
        | false => exact (hfnot hbZ).elim
        | true => exact hbZ
      · have hZeq : Z = {true} := by
          ext b
          cases b with
          | false =>
              simp only [Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
              exact hfnot
          | true =>
              simp only [Set.mem_singleton_iff, iff_true]
              rcases hZirr.1 with ⟨c, hcZ⟩
              cases c with
              | false => exact (hfnot hcZ).elim
              | true => exact hcZ
        rw [hZeq]
        exact IsClosed.closure_eq (hZeq ▸ hZcl)
  · intro _ _ _ _ _ _ _
    rfl
  · intro _ _ _ _
    rfl
  · intro _ x
    cases x with
    | true =>
        refine ⟨({()} : Finset Unit), fun _ _ v => ?_⟩
        cases v
        rfl
    | false =>
        refine ⟨({false, true} : Finset Bool), fun _ hG v => ?_⟩
        cases v with
        | false => exact hG false (by simp)
        | true => exact hG true (by simp)
  · intro i j hij Z η _ _ _ hηcl hvan
    cases η with
    | false =>
        have hbad : (true : Bool) = false := hvan true
        cases hbad
    | true =>
        refine ⟨Set.univ, @isOpen_univ Bool instTop, trivial, fun x hx v => ?_⟩
        have hZtrue : Z = {true} := by
          rw [← hηcl]
          apply IsClosed.closure_eq
          exact ⟨Or.inr (by simp)⟩
        have hxtrue : x = true := by
          have : x ∈ ({true} : Set Bool) := hZtrue ▸ hx.1
          exact this
        subst hxtrue
        cases v
        rfl
  · intro x hxcl _ v
    cases x with
    | false =>
        have hopen : ({false} : Set Bool)ᶜ = ∅ ∨ false ∈ ({false} : Set Bool)ᶜ := hxcl.isOpen_compl
        rcases hopen with hemp | hmem
        · have : true ∈ ({false} : Set Bool)ᶜ := by simp
          rw [hemp] at this
          exact this.elim
        · exact (hmem rfl).elim
    | true =>
        cases v
        rfl
  · refine ⟨false, (), true, fun _ _ h => ?_⟩
    cases h

theorem OMA.solution : type_of% @OMA.S_mo_412330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I _ _ M _ ψ hcomp hzero i G hG hcolim
    exact stalk_vanishing_finset M ψ hcomp hzero i G hG hcolim
  · intro X _ _ I _ _ F _ φ hsober hcomp hzero hfin hspread hcolim
    exact noetherian_stalk_conservativity F φ hsober hcomp hzero hfin hspread hcolim
  · exact closed_points_counterexample
