import OMAStatements.S_mo_253704

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open OMA.S_mo_253704

namespace OMA.P_mo_253704

universe u v

private lemma id_ne_zero_of_endEquiv {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X : C} (e : (X ⟶ X) ≃ₗ[k] k) :
    𝟙 X ≠ 0 := by
  intro h
  have h1 : e.symm 1 = 0 := by
    calc e.symm 1 = e.symm 1 ≫ 𝟙 X := (Category.comp_id _).symm
      _ = e.symm 1 ≫ 0 := by rw [h]
      _ = 0 := Limits.comp_zero
  have h2 : (1 : k) = 0 := by
    calc (1 : k) = e (e.symm 1) := (e.apply_symm_apply 1).symm
      _ = e 0 := by rw [h1]
      _ = 0 := e.map_zero
  exact one_ne_zero h2

private lemma end_eq_smul_id {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X : C} (e : (X ⟶ X) ≃ₗ[k] k) (f : X ⟶ X) :
    ∃ c : k, f = c • 𝟙 X := by
  have hid : e (𝟙 X) ≠ 0 := by
    intro h0
    exact id_ne_zero_of_endEquiv e (e.injective (h0.trans e.map_zero.symm))
  refine ⟨e f / e (𝟙 X), e.injective ?_⟩
  rw [e.map_smul, smul_eq_mul, div_mul_cancel₀ _ hid]

private lemma smul_ne_zero_of_ne_zero {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X Y : C} {c : k} {f : X ⟶ Y}
    (hf : f ≠ 0) (hcf : c • f = 0) : c = 0 := by
  by_contra hc
  apply hf
  calc f = c⁻¹ • (c • f) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • 0 := by rw [hcf]
    _ = 0 := smul_zero _

private lemma endEquiv_of_forall_smul_id {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X : C}
    (h0 : 𝟙 X ≠ 0) (h : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    Nonempty ((X ⟶ X) ≃ₗ[k] k) := by
  have hinj : ∀ a b : k, a • 𝟙 X = b • 𝟙 X → a = b := by
    intro a b hab
    have hsub : (a - b) • 𝟙 X = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    exact sub_eq_zero.mp (smul_ne_zero_of_ne_zero h0 hsub)
  refine ⟨LinearEquiv.symm
    { toFun := fun c => c • 𝟙 X
      invFun := fun f => Classical.choose (h f)
      map_add' := fun a b => add_smul a b (𝟙 X)
      map_smul' := fun a b => by simp [smul_smul]
      left_inv := fun c => hinj _ _ (Classical.choose_spec (h (c • 𝟙 X))).symm
      right_inv := fun f => (Classical.choose_spec (h f)).symm }⟩

private lemma shift_hom_eq_zero_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    {X Y : C} (m : ℤ) :
    (∀ f : X ⟶ Y, f = 0) ↔ (∀ g : X⟦m⟧ ⟶ Y⟦m⟧, g = 0) := by
  let ff := (shiftEquiv C m).fullyFaithfulFunctor
  constructor
  · intro h g
    rw [← ff.map_preimage g, h (ff.preimage g)]
    exact (shiftFunctor C m).map_zero _ _
  · intro h f
    have hf : (shiftFunctor C m).map f = 0 := h _
    exact (shiftFunctor C m).map_injective (by rw [hf, Functor.map_zero])

private def shiftEndEquiv {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (P : C) (m : ℤ) : (P ⟶ P) ≃ₗ[k] (P⟦m⟧ ⟶ P⟦m⟧) :=
  let ff := (shiftEquiv C m).fullyFaithfulFunctor
  { toFun := fun f => (shiftFunctor C m).map f
    invFun := fun g => ff.preimage g
    map_add' := fun _ _ => (shiftFunctor C m).map_add
    map_smul' := fun c f => (shiftFunctor C m).map_smul c f
    left_inv := fun f => ff.preimage_map f
    right_inv := fun g => ff.map_preimage g }

lemma pointLike_iff_of_calabiYau {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasShift C ℤ] (S : C ⥤ C) (g : ℤ)
    (hS : Nonempty (S ≅ shiftFunctor C g)) (P : C) :
    IsPointLike k S P ↔
      (∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0) ∧ Nonempty ((P ⟶ P) ≃ₗ[k] k) := by
  obtain ⟨eS⟩ := hS
  constructor
  · intro ⟨_, hneg, hend⟩
    exact ⟨hneg, hend⟩
  · intro ⟨hneg, hend⟩
    exact ⟨⟨g, ⟨eS.app P⟩⟩, hneg, hend⟩

lemma pointLike_shift_iff {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    (S : C ⥤ C) (g : ℤ) (hS : Nonempty (S ≅ shiftFunctor C g)) (P : C) (m : ℤ) :
    IsPointLike k S P ↔ IsPointLike k S (P⟦m⟧) := by
  rw [pointLike_iff_of_calabiYau S g hS P, pointLike_iff_of_calabiYau S g hS (P⟦m⟧)]
  constructor
  · intro ⟨hneg, ⟨hend⟩⟩
    refine ⟨?_, ⟨(shiftEndEquiv P m).symm.trans hend⟩⟩
    intro i hi f
    let iso : (P⟦m⟧)⟦i⟧ ≅ (P⟦i⟧)⟦m⟧ :=
      (shiftFunctorAdd' C m i (m + i) rfl).symm.app P ≪≫
        (shiftFunctorAdd' C i m (m + i) (add_comm i m)).app P
    have hzero : ∀ g : P⟦m⟧ ⟶ (P⟦i⟧)⟦m⟧, g = 0 :=
      (shift_hom_eq_zero_iff (X := P) (Y := P⟦i⟧) m).mp (hneg i hi)
    have hcomp : f ≫ iso.hom = 0 := hzero (f ≫ iso.hom)
    calc f = (f ≫ iso.hom) ≫ iso.inv := by simp
      _ = 0 ≫ iso.inv := by rw [hcomp]
      _ = 0 := Limits.zero_comp
  · intro ⟨hneg, ⟨hend⟩⟩
    refine ⟨?_, ⟨(shiftEndEquiv P m).trans hend⟩⟩
    intro i hi f
    let iso : (P⟦i⟧)⟦m⟧ ≅ (P⟦m⟧)⟦i⟧ :=
      (shiftFunctorAdd' C i m (m + i) (add_comm i m)).symm.app P ≪≫
        (shiftFunctorAdd' C m i (m + i) rfl).app P
    have hzero : ∀ g : P⟦m⟧ ⟶ (P⟦i⟧)⟦m⟧, g = 0 := fun g => by
      have hcomp : g ≫ iso.hom = 0 := hneg i hi (g ≫ iso.hom)
      calc g = (g ≫ iso.hom) ≫ iso.inv := by simp
        _ = 0 ≫ iso.inv := by rw [hcomp]
        _ = 0 := Limits.zero_comp
    exact (shift_hom_eq_zero_iff (X := P) (Y := P⟦i⟧) m).mpr hzero f

lemma pointLike_shifted_simple_heart {k : Type v} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    [Pretriangulated C] (S : C ⥤ C) (g : ℤ) (t : TStructure C)
    (hS : Nonempty (S ≅ shiftFunctor C g)) (L : C) (m : ℤ)
    (hLE : t.IsLE L 0) (hGE : t.IsGE L 0) (hEnd : Nonempty ((L ⟶ L) ≃ₗ[k] k)) :
    IsPointLike k S (L⟦m⟧) := by
  rw [← pointLike_shift_iff S g hS L m, pointLike_iff_of_calabiYau S g hS L]
  refine ⟨?_, hEnd⟩
  intro i hi f
  have hGEi : t.IsGE (L⟦i⟧) (-i) := t.isGE_shift L 0 i (-i) (by lia)
  exact t.zero_of_isLE_of_isGE f 0 (-i) (by lia) hLE hGEi

lemma exists_non_shifted_heart_pointLike {k : Type v} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    [Pretriangulated C] (S : C ⥤ C) (g : ℤ) (t : TStructure C)
    (hS : Nonempty (S ≅ shiftFunctor C g)) (A B : C)
    (hALE : t.IsLE A 0) (hAGE : t.IsGE A 0) (hBLE : t.IsLE B 0) (hBGE : t.IsGE B 0)
    (hEndA : Nonempty ((A ⟶ A) ≃ₗ[k] k)) (hEndB : Nonempty ((B ⟶ B) ≃ₗ[k] k))
    (hAB0 : ∀ f : A ⟶ B, f = 0) (hAB1 : ∀ f : A ⟶ B⟦(1 : ℤ)⟧, f = 0)
    (e : A ⟶ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) (he : e ≠ 0) :
    ∃ P : C,
      IsPointLike k S P ∧
      ∀ (L : C) (m : ℤ), t.IsLE L 0 → t.IsGE L 0 → IsEmpty (P ≅ L⟦m⟧) := by
  obtain ⟨eA⟩ := hEndA
  obtain ⟨eB⟩ := hEndB
  obtain ⟨P, u, v, hT⟩ := distinguished_cocone_triangle₂ e
  have hB1LE : t.IsLE (B⟦(1 : ℤ)⟧) (-1) := t.isLE_shift B 0 1 (-1) (by lia)
  have hB1GE : t.IsGE (B⟦(1 : ℤ)⟧) (-1) := t.isGE_shift B 0 1 (-1) (by lia)
  have hB1End : (B⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧) ≃ₗ[k] k :=
    (shiftEndEquiv B 1).symm.trans eB
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hcomp : 𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) ≫ u⟦(1 : ℤ)⟧' = 0 := by
      rw [Category.id_comp, hu0, Functor.map_zero]
    obtain ⟨(q : (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ A), (hq : 𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) = q ≫ e)⟩ :=
      (Triangle.mk u v e).coyoneda_exact₁ hT (𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧)) hcomp
    have hB2LE : t.IsLE ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) (-2) :=
      t.isLE_shift (B⟦(1 : ℤ)⟧) (-1) 1 (-2) (by lia)
    have hq0 : q = 0 := t.zero_of_isLE_of_isGE q (-2) 0 (by lia) hB2LE hAGE
    have hid0 : 𝟙 ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) = 0 := by
      rw [hq, hq0, Limits.zero_comp]
    exact id_ne_zero_of_endEquiv ((shiftEndEquiv (B⟦(1 : ℤ)⟧) 1).symm.trans hB1End) hid0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcomp : v ≫ 𝟙 A = 0 := by rw [hv0, Limits.zero_comp]
    obtain ⟨(q : (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ A), (hq : 𝟙 A = e ≫ q)⟩ :=
      (Triangle.mk u v e).yoneda_exact₃ hT (𝟙 A) hcomp
    have hB2LE : t.IsLE ((B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) (-2) :=
      t.isLE_shift (B⟦(1 : ℤ)⟧) (-1) 1 (-2) (by lia)
    have hq0 : q = 0 := t.zero_of_isLE_of_isGE q (-2) 0 (by lia) hB2LE hAGE
    have hid0 : 𝟙 A = 0 := by
      rw [hq, hq0, Limits.comp_zero]
    exact id_ne_zero_of_endEquiv eA hid0
  refine ⟨P, ?_, ?_⟩
  · rw [pointLike_iff_of_calabiYau S g hS P]
    refine ⟨?_, ?_⟩
    · intro i hi f
      let Ti : Triangle C := (CategoryTheory.shiftFunctor (Triangle C) i).obj (Triangle.mk u v e)
      have hTi : Ti ∈ distTriang C := (Triangle.mk u v e).shift_distinguished hT i
      have hAiGE : t.IsGE (A⟦i⟧) (-i) := t.isGE_shift A 0 i (-i) (by lia)
      have hB1iGE : t.IsGE ((B⟦(1 : ℤ)⟧)⟦i⟧) (-1 - i) :=
        t.isGE_shift (B⟦(1 : ℤ)⟧) (-1) i (-1 - i) (by lia)
      have huf : u ≫ f = 0 := by
        have hcomp : (u ≫ f) ≫ Ti.mor₂ = 0 :=
          t.zero_of_isLE_of_isGE ((u ≫ f) ≫ Ti.mor₂) (-1) (-i) (by lia) hB1LE hAiGE
        obtain ⟨(q : B⟦(1 : ℤ)⟧ ⟶ (B⟦(1 : ℤ)⟧)⟦i⟧), hq⟩ :=
          Triangle.coyoneda_exact₂ Ti hTi (u ≫ f) hcomp
        have hq0 : q = 0 := t.zero_of_isLE_of_isGE q (-1) (-1 - i) (by lia) hB1LE hB1iGE
        exact hq.trans (by rw [hq0]; exact Limits.zero_comp)
      obtain ⟨(h : A ⟶ P⟦i⟧), (hh : f = v ≫ h)⟩ := (Triangle.mk u v e).yoneda_exact₂ hT f huf
      have hvcomp : h ≫ Ti.mor₂ = 0 :=
        t.zero_of_isLE_of_isGE (h ≫ Ti.mor₂) 0 (-i) (by lia) hALE hAiGE
      obtain ⟨(q : A ⟶ (B⟦(1 : ℤ)⟧)⟦i⟧), hq⟩ :=
        Triangle.coyoneda_exact₂ Ti hTi h hvcomp
      have hq0 : q = 0 := by
        by_cases hi1 : i = -1
        · subst hi1
          let iso : (B⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅ B :=
            (shiftFunctorCompIsoId C (1 : ℤ) (-1 : ℤ) (by lia)).app B
          have hcomp0 : q ≫ iso.hom = 0 := hAB0 (q ≫ iso.hom)
          calc q = (q ≫ iso.hom) ≫ iso.inv := by
                rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = 0 ≫ iso.inv := by rw [hcomp0]
            _ = 0 := Limits.zero_comp
        · exact t.zero_of_isLE_of_isGE q 0 (-1 - i) (by lia) hALE hB1iGE
      have hh0 : h = 0 := hq.trans (by rw [hq0]; exact Limits.zero_comp)
      rw [hh, hh0, Limits.comp_zero]
    · apply endEquiv_of_forall_smul_id
      · intro hP0
        apply hu_ne
        calc u = u ≫ 𝟙 P := (Category.comp_id u).symm
          _ = u ≫ 0 := by rw [hP0]
          _ = 0 := Limits.comp_zero
      · intro f
        have huv : (u ≫ f) ≫ v = 0 :=
          t.zero_of_isLE_of_isGE ((u ≫ f) ≫ v) (-1) 0 (by lia) hB1LE hAGE
        obtain ⟨(g0 : B⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧), (hg0 : u ≫ f = g0 ≫ u)⟩ :=
          (Triangle.mk u v e).coyoneda_exact₂ hT (u ≫ f) huv
        obtain ⟨c, hc⟩ := end_eq_smul_id hB1End g0
        refine ⟨c, ?_⟩
        have huf' : u ≫ (f - c • 𝟙 P) = 0 := by
          rw [Preadditive.comp_sub, hg0, hc, Linear.comp_smul, Linear.smul_comp,
            Category.id_comp, Category.comp_id, sub_self]
        obtain ⟨(h : A ⟶ P), (hh : f - c • 𝟙 P = v ≫ h)⟩ :=
          (Triangle.mk u v e).yoneda_exact₂ hT (f - c • 𝟙 P) huf'
        obtain ⟨lam, hlam⟩ := end_eq_smul_id eA (h ≫ v)
        have hlam0 : lam = 0 := by
          have hve : v ≫ e = 0 := comp_distTriang_mor_zero₂₃ (Triangle.mk u v e) hT
          have hle : lam • e = 0 := by
            calc lam • e = (lam • 𝟙 A) ≫ e := by rw [Linear.smul_comp, Category.id_comp]
              _ = (h ≫ v) ≫ e := by rw [← hlam]
              _ = h ≫ (v ≫ e) := Category.assoc _ _ _
              _ = h ≫ 0 := by rw [hve]
              _ = 0 := Limits.comp_zero
          exact smul_ne_zero_of_ne_zero he hle
        have hhv : h ≫ v = 0 := by
          rw [hlam, hlam0, zero_smul]
        obtain ⟨(q : A ⟶ B⟦(1 : ℤ)⟧), (hq : h = q ≫ u)⟩ :=
          (Triangle.mk u v e).coyoneda_exact₂ hT h hhv
        have hq0 : q = 0 := hAB1 q
        have hsub0 : f - c • 𝟙 P = 0 := by
          rw [hh, hq, hq0, Limits.zero_comp, Limits.comp_zero]
        exact sub_eq_zero.mp hsub0
  · intro L m hLLE hLGE
    refine ⟨fun iso => ?_⟩
    have hLmLE : t.IsLE (L⟦m⟧) (-m) := t.isLE_shift L 0 m (-m) (by lia)
    have hLmGE : t.IsGE (L⟦m⟧) (-m) := t.isGE_shift L 0 m (-m) (by lia)
    have hPLE : t.IsLE P (-m) := t.isLE_of_iso iso.symm (-m)
    have hPGE : t.IsGE P (-m) := t.isGE_of_iso iso.symm (-m)
    by_cases hm : -m ≥ 0
    · exact hu_ne (t.zero_of_isLE_of_isGE u (-1) (-m) (by lia) hB1LE hPGE)
    · exact hv_ne (t.zero_of_isLE_of_isGE v (-m) 0 (by lia) hPLE hAGE)

end OMA.P_mo_253704

theorem OMA.solution : type_of% @OMA.S_mo_253704.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ C _ _ _ _ S g hS P
    exact OMA.P_mo_253704.pointLike_iff_of_calabiYau S g hS P
  · intro k _ C _ _ _ _ _ _ S g hS P m
    exact OMA.P_mo_253704.pointLike_shift_iff S g hS P m
  · intro k _ C _ _ _ _ _ _ _ _ S g t hS L m hLE hGE hEnd
    exact OMA.P_mo_253704.pointLike_shifted_simple_heart S g t hS L m hLE hGE hEnd
  · intro k _ C _ _ _ _ _ _ _ _ S g t hS A B hALE hAGE hBLE hBGE hEndA hEndB hAB0 hAB1 e he
    exact OMA.P_mo_253704.exists_non_shifted_heart_pointLike S g t hS A B hALE hAGE hBLE hBGE
      hEndA hEndB hAB0 hAB1 e he
