import OMAStatements.S_mo_512862

open OMA.S_mo_512862

namespace OMA.P_mo_512862

/-! ### Part 1: Stalk-to-Fibre Reduction for Condensed Functors -/

private theorem natIso_inv_naturality.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    {F G : Functor C D} (η : NatIso F G) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (η.inv Y) (G.map f) = D.comp (F.map f) (η.inv X) := by
  calc
    D.comp (η.inv Y) (G.map f)
      = D.comp (D.comp (η.inv Y) (G.map f)) (D.id (G.obj X)) := (D.comp_id _).symm
    _ = D.comp (D.comp (η.inv Y) (G.map f)) (D.comp (η.hom X) (η.inv X)) := by rw [η.right_inv X]
    _ = D.comp (η.inv Y) (D.comp (D.comp (G.map f) (η.hom X)) (η.inv X)) := by
          rw [D.assoc, D.assoc]
    _ = D.comp (η.inv Y) (D.comp (D.comp (η.hom Y) (F.map f)) (η.inv X)) := by
          rw [η.naturality f]
    _ = D.comp (D.comp (η.inv Y) (η.hom Y)) (D.comp (F.map f) (η.inv X)) := by
          rw [D.assoc, ← D.assoc (η.inv Y)]
    _ = D.comp (D.id (F.obj Y)) (D.comp (F.map f) (η.inv X)) := by rw [η.left_inv Y]
    _ = D.comp (F.map f) (η.inv X) := D.id_comp _

private theorem isDirectedColimit_of_iso.{u} {C : Cat.{u}} {I : DirectedPoset}
    {X : DirectedDiagram C I} {c₁ c₂ : DirectedCocone X}
    (hc₁ : IsDirectedColimit c₁) (θ : C.Hom c₁.pt c₂.pt) (hIso : IsIso C θ)
    (hθ : ∀ i : I.Carrier, C.comp θ (c₁.leg i) = c₂.leg i) : IsDirectedColimit c₂ := by
  rcases hIso with ⟨θinv, hL, hR⟩
  intro d
  rcases hc₁ d with ⟨m₁, hm₁, huniq₁⟩
  refine ⟨C.comp m₁ θinv, ?_, ?_⟩
  · intro i
    rw [← hθ i, C.assoc, ← C.assoc θinv θ (c₁.leg i), hL, C.id_comp, hm₁ i]
  · intro m' hm'
    have hEq : C.comp m' θ = m₁ := by
      apply huniq₁
      intro i
      rw [C.assoc, hθ i, hm' i]
    calc
      m' = C.comp m' (C.id c₂.pt) := (C.comp_id m').symm
      _ = C.comp m' (C.comp θ θinv) := by rw [hR]
      _ = C.comp (C.comp m' θ) θinv := (C.assoc m' θ θinv).symm
      _ = C.comp m₁ θinv := by rw [hEq]

private theorem isIso_of_colimit_comparison.{u} {C : Cat.{u}} {I : DirectedPoset}
    {X : DirectedDiagram C I} {c₁ c₂ : DirectedCocone X}
    (hc₁ : IsDirectedColimit c₁) (hc₂ : IsDirectedColimit c₂)
    (θ : C.Hom c₁.pt c₂.pt) (hθ : ∀ i : I.Carrier, C.comp θ (c₁.leg i) = c₂.leg i) :
    IsIso C θ := by
  rcases hc₂ c₁ with ⟨ψ, hψ, _⟩
  refine ⟨ψ, ?_, ?_⟩
  · rcases hc₁ c₁ with ⟨m, _, huniq⟩
    have h1 : C.comp ψ θ = m := by
      apply huniq
      intro i
      rw [C.assoc, hθ i, hψ i]
    have h2 : C.id c₁.pt = m := by
      apply huniq
      intro i
      exact C.id_comp (c₁.leg i)
    exact h1.trans h2.symm
  · rcases hc₂ c₂ with ⟨m, _, huniq⟩
    have h1 : C.comp θ ψ = m := by
      apply huniq
      intro i
      rw [C.assoc, hψ i, hθ i]
    have h2 : C.id c₂.pt = m := by
      apply huniq
      intro i
      exact C.id_comp (c₂.leg i)
    exact h1.trans h2.symm

private theorem isDirectedColimit_of_natIso.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    {F G : Functor C D} (η : NatIso F G) {I : DirectedPoset}
    {X : DirectedDiagram C I} {c : DirectedCocone X}
    (hG : IsDirectedColimit (mapDirectedCocone G c)) :
    IsDirectedColimit (mapDirectedCocone F c) := by
  intro d
  let dleg : ∀ i : I.Carrier, D.Hom (F.obj (X.obj i)) d.pt := fun i => d.leg i
  let d' : DirectedCocone (mapDirectedDiagram G X) := {
    pt := d.pt
    leg := fun i => D.comp (dleg i) (η.inv (X.obj i))
    comm := fun {i j} h => by
      change D.comp (D.comp (dleg j) (η.inv (X.obj j))) (G.map (X.map h)) =
        D.comp (dleg i) (η.inv (X.obj i))
      rw [D.assoc, natIso_inv_naturality η (X.map h), ← D.assoc]
      have hd : D.comp (dleg j) (F.map (X.map h)) = dleg i := d.comm h
      rw [hd]
  }
  rcases hG d' with ⟨m', hm', huniq'⟩
  let m'₀ : D.Hom (G.obj c.pt) d.pt := m'
  refine ⟨D.comp m'₀ (η.hom c.pt), ?_, ?_⟩
  · intro i
    change D.comp (D.comp m'₀ (η.hom c.pt)) (F.map (c.leg i)) = dleg i
    rw [D.assoc, ← η.naturality (c.leg i), ← D.assoc]
    have hmi : D.comp m'₀ (G.map (c.leg i)) = D.comp (dleg i) (η.inv (X.obj i)) := hm' i
    rw [hmi, D.assoc, η.left_inv (X.obj i), D.comp_id]
  · intro m₁ hm₁
    let m₁₀ : D.Hom (F.obj c.pt) d.pt := m₁
    have hEq : D.comp m₁₀ (η.inv c.pt) = m'₀ := by
      apply huniq'
      intro i
      change D.comp (D.comp m₁₀ (η.inv c.pt)) (G.map (c.leg i)) =
        D.comp (dleg i) (η.inv (X.obj i))
      rw [D.assoc, natIso_inv_naturality η (c.leg i), ← D.assoc]
      have h1 : D.comp m₁₀ (F.map (c.leg i)) = dleg i := hm₁ i
      rw [h1]
    change m₁₀ = D.comp m'₀ (η.hom c.pt)
    calc
      m₁₀ = D.comp m₁₀ (D.id (F.obj c.pt)) := (D.comp_id m₁₀).symm
      _ = D.comp m₁₀ (D.comp (η.inv c.pt) (η.hom c.pt)) := by rw [η.left_inv c.pt]
      _ = D.comp (D.comp m₁₀ (η.inv c.pt)) (η.hom c.pt) := (D.assoc _ _ _).symm
      _ = D.comp m'₀ (η.hom c.pt) := by rw [hEq]

private theorem isDirectedColimit_mapComp.{u₁, u₂, u₃}
    {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u₃}}
    (G : Functor D E) (F : Functor C D)
    {I : DirectedPoset} {X : DirectedDiagram C I} {c : DirectedCocone X}
    (h : IsDirectedColimit (mapDirectedCocone G (mapDirectedCocone F c))) :
    IsDirectedColimit (mapDirectedCocone (Functor.comp G F) c) :=
  h

private theorem stalk_reduction
    (M_S M_pt S_cat Target : Cat.{1}) (P : Type)
    (stalk : P → Functor S_cat Target) (pull : P → Functor M_S M_pt)
    (G_S : Functor M_S S_cat) (G_pt : Functor M_pt Target)
    (hHas : HasDirectedColimits S_cat)
    (hCons : JointlyConservative stalk)
    (hStalk : ∀ x : P, PreservesDirectedColimits (stalk x))
    (hPull : ∀ x : P, PreservesDirectedColimits (pull x))
    (hNat : ∀ x : P, Nonempty (NatIso (Functor.comp (stalk x) G_S) (Functor.comp G_pt (pull x))))
    (hGpt : PreservesDirectedColimits G_pt) :
    PreservesDirectedColimits G_S := by
  intro I X c hc
  rcases hHas I (mapDirectedDiagram G_S X) with ⟨cS, hcS⟩
  rcases hcS (mapDirectedCocone G_S c) with ⟨θ, hθ, _⟩
  have hθIso : IsIso S_cat θ := by
    apply hCons θ
    intro x
    rcases hNat x with ⟨η⟩
    have hc₁ : IsDirectedColimit (mapDirectedCocone (stalk x) cS) :=
      hStalk x I (mapDirectedDiagram G_S X) cS hcS
    have hc₂' : IsDirectedColimit (mapDirectedCocone (Functor.comp G_pt (pull x)) c) :=
      isDirectedColimit_mapComp G_pt (pull x) (hGpt I _ _ (hPull x I X c hc))
    have hc₂ : IsDirectedColimit (mapDirectedCocone (Functor.comp (stalk x) G_S) c) :=
      isDirectedColimit_of_natIso η hc₂'
    have hc₂'' : IsDirectedColimit (mapDirectedCocone (stalk x) (mapDirectedCocone G_S c)) :=
      hc₂
    apply isIso_of_colimit_comparison hc₁ hc₂'' ((stalk x).map θ)
    intro i
    change Target.comp ((stalk x).map θ) ((stalk x).map (cS.leg i)) =
      (stalk x).map (G_S.map (c.leg i))
    rw [← (stalk x).map_comp, hθ i]
    rfl
  exact isDirectedColimit_of_iso hcS θ hθIso hθ

/-! ### Part 2: Cofinal Ultrafilter Existence and Lurie's Left Ultrafunctor Theorem -/

private def IsCofinalFilter (I : DirectedPoset) (ℱ : Set (I.Carrier → Prop)) : Prop :=
  (fun _ => True) ∈ ℱ ∧
  (fun _ => False) ∉ ℱ ∧
  (∀ A B : I.Carrier → Prop, A ∈ ℱ → (∀ x : I.Carrier, A x → B x) → B ∈ ℱ) ∧
  (∀ A B : I.Carrier → Prop, A ∈ ℱ → B ∈ ℱ → (fun x => A x ∧ B x) ∈ ℱ) ∧
  (∀ i : I.Carrier, (fun j => I.le i j) ∈ ℱ)

private theorem exists_cofinal_ultrafilter (I : DirectedPoset) :
    ∃ μ : MyUltrafilter I.Carrier, CofinalUltrafilter I μ := by
  let s : Set (Set (I.Carrier → Prop)) := { ℱ | IsCofinalFilter I ℱ }
  let ℱ₀ : Set (I.Carrier → Prop) := { A | ∃ i : I.Carrier, ∀ j : I.Carrier, I.le i j → A j }
  have hℱ₀ : ℱ₀ ∈ s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases I.nonempty with ⟨i₀⟩
      exact ⟨i₀, fun _ _ => trivial⟩
    · rintro ⟨i, hi⟩
      exact hi i (I.le_refl i)
    · rintro A B ⟨i, hi⟩ hAB
      exact ⟨i, fun j hj => hAB j (hi j hj)⟩
    · rintro A B ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
      rcases I.directed i₁ i₂ with ⟨k, hk₁, hk₂⟩
      exact ⟨k, fun j hj => ⟨hi₁ j (I.le_trans hk₁ hj), hi₂ j (I.le_trans hk₂ hj)⟩⟩
    · intro i
      exact ⟨i, fun _ h => h⟩
  have hChain : ∀ c ⊆ s, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ s, ∀ ℱ ∈ c, ℱ ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ?_, fun ℱ hℱ => Set.subset_sUnion_of_mem hℱ⟩
    rcases hne with ⟨ℱ₁, hℱ₁⟩
    have hF1 : IsCofinalFilter I ℱ₁ := hc hℱ₁
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Set.mem_sUnion.mpr ⟨ℱ₁, hℱ₁, hF1.1⟩
    · rintro ⟨ℱ, hℱ, hFalse⟩
      exact (hc hℱ).2.1 hFalse
    · rintro A B ⟨ℱ, hℱ, hA⟩ hAB
      exact Set.mem_sUnion.mpr ⟨ℱ, hℱ, (hc hℱ).2.2.1 A B hA hAB⟩
    · rintro A B ⟨ℱa, hℱa, hA⟩ ⟨ℱb, hℱb, hB⟩
      rcases hch.total hℱa hℱb with hsub | hsub
      · exact Set.mem_sUnion.mpr ⟨ℱb, hℱb, (hc hℱb).2.2.2.1 A B (hsub hA) hB⟩
      · exact Set.mem_sUnion.mpr ⟨ℱa, hℱa, (hc hℱa).2.2.2.1 A B hA (hsub hB)⟩
    · intro i
      exact Set.mem_sUnion.mpr ⟨ℱ₁, hℱ₁, hF1.2.2.2.2 i⟩
  rcases zorn_subset_nonempty s hChain ℱ₀ hℱ₀ with ⟨ℳ, _, hMax⟩
  have hℳ : IsCofinalFilter I ℳ := hMax.prop
  have hCompl : ∀ A : I.Carrier → Prop, A ∈ ℳ ∨ (fun x => ¬ A x) ∈ ℳ := by
    intro A
    by_cases hA : A ∈ ℳ
    · exact Or.inl hA
    · by_cases hDisj : ∃ B ∈ ℳ, ∀ x : I.Carrier, B x → ¬ A x
      · rcases hDisj with ⟨B, hB, hBA⟩
        exact Or.inr (hℳ.2.2.1 B (fun x => ¬ A x) hB hBA)
      · exfalso
        let ℳ' : Set (I.Carrier → Prop) :=
          { C | ∃ B ∈ ℳ, ∀ x : I.Carrier, B x ∧ A x → C x }
        have hSub : ℳ ⊆ ℳ' := fun B hB => ⟨B, hB, fun _ h => h.1⟩
        have hℳ' : ℳ' ∈ s := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · exact hSub hℳ.1
          · rintro ⟨B, hB, hBA⟩
            exact hDisj ⟨B, hB, fun x hx hAx => hBA x ⟨hx, hAx⟩⟩
          · rintro C₁ C₂ ⟨B, hB, hBC⟩ hC
            exact ⟨B, hB, fun x hx => hC x (hBC x hx)⟩
          · rintro C₁ C₂ ⟨B₁, hB₁, h1⟩ ⟨B₂, hB₂, h2⟩
            exact ⟨fun x => B₁ x ∧ B₂ x, hℳ.2.2.2.1 B₁ B₂ hB₁ hB₂,
              fun x ⟨⟨hb1, hb2⟩, ha⟩ => ⟨h1 x ⟨hb1, ha⟩, h2 x ⟨hb2, ha⟩⟩⟩
          · intro i
            exact hSub (hℳ.2.2.2.2 i)
        have hEq : ℳ' ⊆ ℳ := hMax.le_of_ge hℳ' hSub
        have hAin : A ∈ ℳ' := ⟨fun _ => True, hℳ.1, fun _ h => h.2⟩
        exact hA (hEq hAin)
  refine ⟨{
    sets := fun A => A ∈ ℳ
    univ_mem := hℳ.1
    empty_not_mem := hℳ.2.1
    upward := fun hA hAB => hℳ.2.2.1 _ _ hA hAB
    inter_mem := fun hA hB => hℳ.2.2.2.1 _ _ hA hB
    compl_or := hCompl
  }, hℳ.2.2.2.2⟩

private theorem ultra_nonempty {X : Type} (μ : MyUltrafilter X) {P : X → Prop}
    (hP : μ.sets P) : ∃ x : X, P x := by
  by_contra h
  apply μ.empty_not_mem
  exact μ.upward hP (fun x hx => h ⟨x, hx⟩)

private theorem leftUltrafunctor_preservesDirectedColimits
    {M : Cat.{1}} (UM : LeftUltracategory M) (F : Functor M setCat)
    (UF : LeftUltrafunctor UM F) : PreservesDirectedColimits F := by
  intro I D c hc
  rcases exists_cofinal_ultrafilter I with ⟨μ, hμ⟩
  let uCocone : DirectedCocone D := {
    pt := UM.uprod μ D.obj
    leg := UM.coconeMap μ hμ D
    comm := fun h => UM.coconeMap_comm μ hμ D h
  }
  rcases hc uCocone with ⟨γ, hγ, _⟩
  have hDiag : M.comp (UM.umap μ c.leg) γ = UM.diag μ c.pt := by
    let diagCocone : DirectedCocone D := {
      pt := UM.uprod μ (fun _ => c.pt)
      leg := fun i => M.comp (UM.diag μ c.pt) (c.leg i)
      comm := fun {i j} h => by
        rw [M.assoc, c.comm h]
    }
    rcases hc diagCocone with ⟨m, _, huniq⟩
    have h1 : M.comp (UM.umap μ c.leg) γ = m := by
      apply huniq
      intro i
      rw [M.assoc, hγ i, UM.umap_coconeMap μ hμ D c i]
    have h2 : UM.diag μ c.pt = m := by
      apply huniq
      intro i
      rfl
    exact h1.trans h2.symm
  -- Surjectivity of the legs `F.map (c.leg i)` onto `F.obj c.pt`
  have hSurj : ∀ y : F.obj c.pt, ∃ i : I.Carrier, ∃ x : F.obj (D.obj i), F.map (c.leg i) x = y := by
    intro y
    rcases Quotient.exists_rep (UF.sigma μ D.obj (F.map γ y)) with ⟨g, hg⟩
    have hMapEq :
        setUltraMap μ (fun j => F.map (c.leg j)) (Quotient.mk (ultraSetoid μ (fun j => F.obj (D.obj j))) g) =
          setUltraDiag μ y := by
      rw [hg, ← UF.sigma_nat μ c.leg (F.map γ y)]
      have hComp : F.map (UM.umap μ c.leg) (F.map γ y) = F.map (M.comp (UM.umap μ c.leg) γ) y :=
        (congrFun (F.map_comp (UM.umap μ c.leg) γ) y).symm
      rw [hComp, hDiag, UF.sigma_diag μ c.pt y]
    have hRel : ultraGermRel μ (fun _ => F.obj c.pt)
        { dom := g.dom, dom_mem := g.dom_mem, val := fun j hj => F.map (c.leg j) (g.val j hj) }
        { dom := fun _ => True, dom_mem := μ.univ_mem, val := fun _ _ => y } :=
      Quotient.exact hMapEq
    rcases ultra_nonempty μ hRel with ⟨j, hj, _, heq⟩
    exact ⟨j, g.val j hj, heq⟩
  -- Injectivity (eventual equalization) of the legs `F.map (c.leg i)`
  have hInj : ∀ (i₁ i₂ : I.Carrier) (x₁ : F.obj (D.obj i₁)) (x₂ : F.obj (D.obj i₂)),
      F.map (c.leg i₁) x₁ = F.map (c.leg i₂) x₂ →
      ∃ (k : I.Carrier) (h₁ : I.le i₁ k) (h₂ : I.le i₂ k),
        F.map (D.map h₁) x₁ = F.map (D.map h₂) x₂ := by
    intro i₁ i₂ x₁ x₂ hEq
    rcases I.directed i₁ i₂ with ⟨i₀, hi₁, hi₂⟩
    let z₁ : F.obj (D.obj i₀) := F.map (D.map hi₁) x₁
    let z₂ : F.obj (D.obj i₀) := F.map (D.map hi₂) x₂
    have hz : F.map (c.leg i₀) z₁ = F.map (c.leg i₀) z₂ := by
      have h1 : F.map (c.leg i₀) (F.map (D.map hi₁) x₁) = F.map (c.leg i₁) x₁ := by
        have hc1 := congrFun (F.map_comp (c.leg i₀) (D.map hi₁)) x₁
        rw [c.comm hi₁] at hc1
        exact hc1.symm
      have h2 : F.map (c.leg i₀) (F.map (D.map hi₂) x₂) = F.map (c.leg i₂) x₂ := by
        have hc2 := congrFun (F.map_comp (c.leg i₀) (D.map hi₂)) x₂
        rw [c.comm hi₂] at hc2
        exact hc2.symm
      exact h1.trans (hEq.trans h2.symm)
    have hγi : M.comp γ (c.leg i₀) = UM.coconeMap μ hμ D i₀ := hγ i₀
    have hSig :
        UF.sigma μ D.obj (F.map (UM.coconeMap μ hμ D i₀) z₁) =
          UF.sigma μ D.obj (F.map (UM.coconeMap μ hμ D i₀) z₂) := by
      have h1 : F.map (UM.coconeMap μ hμ D i₀) z₁ = F.map γ (F.map (c.leg i₀) z₁) := by
        rw [← hγi]
        exact congrFun (F.map_comp γ (c.leg i₀)) z₁
      have h2 : F.map (UM.coconeMap μ hμ D i₀) z₂ = F.map γ (F.map (c.leg i₀) z₂) := by
        rw [← hγi]
        exact congrFun (F.map_comp γ (c.leg i₀)) z₂
      rw [h1, h2, hz]
    rw [UF.sigma_coconeMap μ hμ D i₀ z₁, UF.sigma_coconeMap μ hμ D i₀ z₂] at hSig
    have hRel := Quotient.exact hSig
    rcases ultra_nonempty μ hRel with ⟨k, hk₁, hk₂, hkeq⟩
    refine ⟨k, I.le_trans hi₁ hk₁, I.le_trans hi₂ hk₂, ?_⟩
    have hL : F.map (D.map (I.le_trans hi₁ hk₁)) x₁ = F.map (D.map hk₁) z₁ := by
      rw [D.map_trans hi₁ hk₁]
      exact congrFun (F.map_comp (D.map hk₁) (D.map hi₁)) x₁
    have hR : F.map (D.map (I.le_trans hi₂ hk₂)) x₂ = F.map (D.map hk₂) z₂ := by
      rw [D.map_trans hi₂ hk₂]
      exact congrFun (F.map_comp (D.map hk₂) (D.map hi₂)) x₂
    exact hL.trans (hkeq.trans hR.symm)
  -- Universal property of the colimit cocone in `setCat`
  intro d
  let m : F.obj c.pt → d.pt := fun y =>
    let i := Classical.choose (hSurj y)
    let x := Classical.choose (Classical.choose_spec (hSurj y))
    d.leg i x
  have hm : ∀ i : I.Carrier, setCat.comp m (F.map (c.leg i)) = d.leg i := by
    intro i
    funext x
    let y := F.map (c.leg i) x
    let i' := Classical.choose (hSurj y)
    let x' := Classical.choose (Classical.choose_spec (hSurj y))
    have hx' : F.map (c.leg i') x' = y := Classical.choose_spec (Classical.choose_spec (hSurj y))
    rcases hInj i' i x' x hx' with ⟨k, hk₁, hk₂, hkeq⟩
    have h1 : d.leg k (F.map (D.map hk₁) x') = d.leg i' x' := congrFun (d.comm hk₁) x'
    have h2 : d.leg k (F.map (D.map hk₂) x) = d.leg i x := congrFun (d.comm hk₂) x
    change d.leg i' x' = d.leg i x
    rw [← h1, hkeq, h2]
  refine ⟨m, hm, ?_⟩
  intro m' hm'
  funext y
  rcases hSurj y with ⟨i, x, rfl⟩
  have h1 := congrFun (hm' i) x
  have h2 := congrFun (hm i) x
  exact h1.trans h2.symm

/-! ### Part 4: Positive Witness and Non-Degenerate Separation Benchmark -/

private def idLeftUltrafunctor : LeftUltrafunctor setUltracategory (Functor.id setCat) where
  sigma _ _ z := z
  sigma_nat := fun {_} _ {_ _} _ _ => rfl
  sigma_diag _ _ _ := rfl
  sigma_coconeMap _ _ _ _ _ := rfl

private def natPoset : DirectedPoset where
  Carrier := Nat
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  nonempty := ⟨0⟩
  directed i j := ⟨Nat.max i j, Nat.le_max_left i j, Nat.le_max_right i j⟩

private def initSegDiagram : DirectedDiagram setCat natPoset where
  obj k := { n : Nat // n < k }
  map h x := ⟨x.1, Nat.lt_of_lt_of_le x.2 h⟩
  map_refl _ := rfl
  map_trans _ _ := rfl

private def natColimitCocone : DirectedCocone initSegDiagram where
  pt := Nat
  leg _ x := x.1
  comm _ := rfl

private theorem natColimitCocone_isColimit : IsDirectedColimit natColimitCocone := by
  intro d
  let m : Nat → d.pt := fun n => d.leg (n + 1) ⟨n, Nat.lt_succ_self n⟩
  have hm : ∀ k : Nat, setCat.comp m (natColimitCocone.leg k) = d.leg k := by
    intro k
    funext x
    have hle : natPoset.le (x.1 + 1) k := Nat.succ_le_of_lt x.2
    have hcomm := congrFun (d.comm hle) ⟨x.1, Nat.lt_succ_self x.1⟩
    exact hcomm.symm
  refine ⟨m, hm, ?_⟩
  intro m' hm'
  funext (n : Nat)
  have h1 := congrFun (hm' (n + 1)) ⟨n, Nat.lt_succ_self n⟩
  have h2 := congrFun (hm (n + 1)) ⟨n, Nat.lt_succ_self n⟩
  exact h1.trans h2.symm

private theorem natHomFunctor_not_preserves : ¬ PreservesDirectedColimits natHomFunctor := by
  intro hPres
  have hColim : IsDirectedColimit (mapDirectedCocone natHomFunctor natColimitCocone) :=
    hPres natPoset initSegDiagram natColimitCocone natColimitCocone_isColimit
  let boolCocone : DirectedCocone (mapDirectedDiagram natHomFunctor initSegDiagram) := {
    pt := Bool
    leg := fun _ _ => true
    comm := fun _ => rfl
  }
  rcases hColim boolCocone with ⟨m, _, huniq⟩
  let m₁ : (Nat → Nat) → Bool := fun _ => true
  let m₂ : (Nat → Nat) → Bool := fun s =>
    @ite Bool (∃ k : Nat, ∀ n : Nat, s n < k) (Classical.propDecidable _) true false
  have hm₁ : ∀ k : Nat,
      setCat.comp m₁ ((mapDirectedCocone natHomFunctor natColimitCocone).leg k) =
        boolCocone.leg k := fun _ => rfl
  have hm₂ : ∀ k : Nat,
      setCat.comp m₂ ((mapDirectedCocone natHomFunctor natColimitCocone).leg k) =
        boolCocone.leg k := by
    intro k
    funext t
    have hBdd : ∃ b : Nat, ∀ n : Nat, (t n).1 < b := ⟨k, fun n => (t n).2⟩
    change @ite Bool (∃ b : Nat, ∀ n : Nat, (t n).1 < b) (Classical.propDecidable _) true false = true
    exact if_pos hBdd
  have hEq : m₁ = m₂ := (huniq m₁ hm₁).trans (huniq m₂ hm₂).symm
  have hId := congrFun hEq (fun n : Nat => n)
  have hUnbdd : ¬ ∃ k : Nat, ∀ n : Nat, n < k := by
    rintro ⟨k, hk⟩
    exact Nat.lt_irrefl k (hk k)
  change true = @ite Bool (∃ k : Nat, ∀ n : Nat, n < k) (Classical.propDecidable _) true false at hId
  rw [if_neg hUnbdd] at hId
  exact Bool.noConfusion hId

end OMA.P_mo_512862

theorem OMA.solution : type_of% @OMA.S_mo_512862.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · exact OMA.P_mo_512862.stalk_reduction
  · exact OMA.P_mo_512862.exists_cofinal_ultrafilter
  · intro M UM F hUF
    rcases hUF with ⟨UF⟩
    exact OMA.P_mo_512862.leftUltrafunctor_preservesDirectedColimits UM F UF
  · intro M_S M_pt S_cat P UM stalk pull G_S G_pt hHas hCons hStalk hPull hNat hUF
    rcases hUF with ⟨UF⟩
    exact OMA.P_mo_512862.stalk_reduction M_S M_pt S_cat setCat P stalk pull G_S G_pt
      hHas hCons hStalk hPull hNat
      (OMA.P_mo_512862.leftUltrafunctor_preservesDirectedColimits UM G_pt UF)
  · exact ⟨OMA.P_mo_512862.idLeftUltrafunctor⟩
  · exact OMA.P_mo_512862.natHomFunctor_not_preserves
  · rintro ⟨UF⟩
    exact OMA.P_mo_512862.natHomFunctor_not_preserves
      (OMA.P_mo_512862.leftUltrafunctor_preservesDirectedColimits setUltracategory natHomFunctor UF)
