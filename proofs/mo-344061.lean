import OMAStatements.S_mo_344061

/-!
# Complete Proof for MO 344061: Internal Flat Continuous Presheaves & Diaconescu's Theorem for Sites

This file proves `OMA.S_mo_344061.main` from first principles (relying only on
`OMAStatements.S_mo_344061` / `Mathlib.Init`), structured into five parts:
1. `flat_tensor_eq_iff`: exact characterization of equality in the Diaconescu
   tensor product `P ⊗_C F` for any internally flat diagram `F`.
2. Left-exactness of `(-) ⊗_C F` (Yoneda evaluation isomorphism, terminal
   presheaf, binary products, equalizers).
3. Automatic injectivity of the sieve colimit map `sieveColimMap R F` for flat `F`.
4. Four-way equivalence of internal $J$-continuity (`IsContinuous J F`),
   colimiting cocones (`IsColimitingOverSieve R F`), sheaf localization
   (`IsBijective (tensorMap (sieveIncl R) F)`), and bijectivity of
   `sieveColimMap R F`.
5. Nontrivial separation witness on the 2-object poset category `{0 ≤ 1}` with
   the atomic/dense topology where `0` covers `1`.
-/

namespace OMA_mo_344061_Proof

open OMA.S_mo_344061

/-! ## §1. Equality in `Tensor P F` for Flat Diagrams -/

private abbrev TensorElem {C : SmallCat} (P : Presheaf C) (F : Diagram C) : Type 0 :=
  Σ c : C.Obj, P.obj c × F.obj c

private def FlatRel {C : SmallCat} (P : Presheaf C) (F : Diagram C)
    (a b : TensorElem P F) : Prop :=
  ∃ (d : C.Obj) (z : F.obj d) (f₁ : C.Hom d a.1) (f₂ : C.Hom d b.1),
    F.map f₁ z = a.2.2 ∧ F.map f₂ z = b.2.2 ∧ P.map f₁ a.2.1 = P.map f₂ b.2.1

private theorem flatRel_refl {C : SmallCat} (P : Presheaf C) (F : Diagram C)
    (a : TensorElem P F) : FlatRel P F a a :=
  ⟨a.1, a.2.2, C.id a.1, C.id a.1, F.map_id a.2.2, F.map_id a.2.2, rfl⟩

private theorem flatRel_symm {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    {a b : TensorElem P F} (h : FlatRel P F a b) : FlatRel P F b a := by
  rcases h with ⟨d, z, f₁, f₂, hf₁, hf₂, hp⟩
  exact ⟨d, z, f₂, f₁, hf₂, hf₁, hp.symm⟩

private theorem flatRel_trans {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    (hF : IsFlat F) {a b c : TensorElem P F}
    (hab : FlatRel P F a b) (hbc : FlatRel P F b c) : FlatRel P F a c := by
  rcases hab with ⟨d₁, z₁, f₁, g₁, hf₁, hg₁, hp₁⟩
  rcases hbc with ⟨d₂, z₂, g₂, f₂, hg₂, hf₂, hp₂⟩
  rcases hF.span z₁ z₂ with ⟨e, w, u₁, u₂, hu₁, hu₂⟩
  have hge : F.map (C.comp g₁ u₁) w = F.map (C.comp g₂ u₂) w := by
    rw [F.map_comp, F.map_comp, hu₁, hu₂, hg₁, hg₂]
  rcases hF.equalizer w (C.comp g₁ u₁) (C.comp g₂ u₂) hge with ⟨d, z, h, hh, hcomm⟩
  refine ⟨d, z, C.comp f₁ (C.comp u₁ h), C.comp f₂ (C.comp u₂ h), ?_, ?_, ?_⟩
  · rw [F.map_comp, F.map_comp, hh, hu₁, hf₁]
  · rw [F.map_comp, F.map_comp, hh, hu₂, hf₂]
  · calc
      P.map (C.comp f₁ (C.comp u₁ h)) a.2.1
          = P.map (C.comp u₁ h) (P.map f₁ a.2.1) := P.map_comp _ _ _
      _ = P.map (C.comp u₁ h) (P.map g₁ b.2.1) := by rw [hp₁]
      _ = P.map (C.comp g₁ (C.comp u₁ h)) b.2.1 := (P.map_comp _ _ _).symm
      _ = P.map (C.comp (C.comp g₁ u₁) h) b.2.1 := by rw [C.comp_assoc]
      _ = P.map (C.comp (C.comp g₂ u₂) h) b.2.1 := by rw [hcomm]
      _ = P.map (C.comp g₂ (C.comp u₂ h)) b.2.1 := by rw [C.comp_assoc]
      _ = P.map (C.comp u₂ h) (P.map g₂ b.2.1) := P.map_comp _ _ _
      _ = P.map (C.comp u₂ h) (P.map f₂ c.2.1) := by rw [hp₂]
      _ = P.map (C.comp f₂ (C.comp u₂ h)) c.2.1 := (P.map_comp _ _ _).symm

private def flatSetoid {C : SmallCat} (P : Presheaf C) (F : Diagram C)
    (hF : IsFlat F) : Setoid (TensorElem P F) where
  r := FlatRel P F
  iseqv := ⟨flatRel_refl P F, fun h => flatRel_symm h, fun h₁ h₂ => flatRel_trans hF h₁ h₂⟩

private theorem tensorStep_implies_flatRel {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    {a b : TensorElem P F} (h : TensorStep P F a b) : FlatRel P F a b := by
  cases h with
  | mk f p x =>
    exact ⟨_, x, C.id _, f, F.map_id x, rfl, P.map_id (P.map f p)⟩

private theorem tensor_eq_of_flatRel {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    {a b : TensorElem P F} (h : FlatRel P F a b) :
    Quot.mk (TensorStep P F) a = Quot.mk (TensorStep P F) b := by
  rcases a with ⟨c₁, p₁, x₁⟩
  rcases b with ⟨c₂, p₂, x₂⟩
  rcases h with ⟨d, z, f₁, f₂, hf₁, hf₂, hp⟩
  dsimp only at hf₁ hf₂ hp
  have h1 : Quot.mk (TensorStep P F) ⟨d, (P.map f₁ p₁, z)⟩ =
            Quot.mk (TensorStep P F) ⟨c₁, (p₁, x₁)⟩ := by
    rw [← hf₁]
    exact Quot.sound (TensorStep.mk f₁ p₁ z)
  have h2 : Quot.mk (TensorStep P F) ⟨d, (P.map f₂ p₂, z)⟩ =
            Quot.mk (TensorStep P F) ⟨c₂, (p₂, x₂)⟩ := by
    rw [← hf₂]
    exact Quot.sound (TensorStep.mk f₂ p₂ z)
  rw [← h1, ← h2]
  exact congrArg (fun p => Quot.mk (TensorStep P F) ⟨d, (p, z)⟩) hp

private theorem flatRel_of_tensor_eq {C : SmallCat} {P : Presheaf C} {F : Diagram C}
    (hF : IsFlat F) {a b : TensorElem P F}
    (h : Quot.mk (TensorStep P F) a = Quot.mk (TensorStep P F) b) :
    FlatRel P F a b := by
  let s := flatSetoid P F hF
  let toQ : Tensor P F → Quotient s :=
    Quot.lift (Quotient.mk s) (fun _ _ hstep => Quotient.sound (tensorStep_implies_flatRel hstep))
  have hq : toQ (Quot.mk (TensorStep P F) a) = toQ (Quot.mk (TensorStep P F) b) :=
    congrArg toQ h
  exact Quotient.exact hq

/-! ## §2. Part 1: Yoneda Evaluation & Left-Exactness of `(-) ⊗_C F` -/

private theorem yonedaEval_bijective {C : SmallCat} (c : C.Obj) (F : Diagram C) :
    IsBijective (yonedaEval c F) := by
  constructor
  · intro q₁ q₂ h
    refine Quot.inductionOn q₁ (fun a => Quot.inductionOn q₂ (fun b h => ?_)) h
    rcases a with ⟨d₁, f₁, x₁⟩
    rcases b with ⟨d₂, f₂, x₂⟩
    have h1 : Quot.mk (TensorStep (yoneda C c) F) ⟨d₁, (f₁, x₁)⟩ =
              Quot.mk (TensorStep (yoneda C c) F) ⟨c, (C.id c, F.map f₁ x₁)⟩ := by
      have hf₁ : (yoneda C c).map f₁ (C.id c) = f₁ := C.id_comp f₁
      exact (congrArg (fun g => Quot.mk (TensorStep (yoneda C c) F) ⟨d₁, (g, x₁)⟩) hf₁.symm).trans
        (Quot.sound (TensorStep.mk (P := yoneda C c) (F := F) f₁ (C.id c) x₁))
    have h2 : Quot.mk (TensorStep (yoneda C c) F) ⟨d₂, (f₂, x₂)⟩ =
              Quot.mk (TensorStep (yoneda C c) F) ⟨c, (C.id c, F.map f₂ x₂)⟩ := by
      have hf₂ : (yoneda C c).map f₂ (C.id c) = f₂ := C.id_comp f₂
      exact (congrArg (fun g => Quot.mk (TensorStep (yoneda C c) F) ⟨d₂, (g, x₂)⟩) hf₂.symm).trans
        (Quot.sound (TensorStep.mk (P := yoneda C c) (F := F) f₂ (C.id c) x₂))
    rw [h1, h2]
    exact congrArg (fun y => Quot.mk (TensorStep (yoneda C c) F) ⟨c, (C.id c, y)⟩) h
  · intro y
    refine ⟨Quot.mk (TensorStep (yoneda C c) F) ⟨c, (C.id c, y)⟩, ?_⟩
    exact F.map_id y

private theorem tensor_terminal_unique {C : SmallCat} {F : Diagram C} (hF : IsFlat F) :
    ∃ u : Tensor (terminalPresheaf C) F, ∀ v : Tensor (terminalPresheaf C) F, v = u := by
  rcases hF.inhabited with ⟨c₀, x₀, _⟩
  refine ⟨Quot.mk (TensorStep (terminalPresheaf C) F) ⟨c₀, (PUnit.unit, x₀)⟩, fun v => ?_⟩
  refine Quot.inductionOn v (fun a => ?_)
  rcases a with ⟨c, u, x⟩
  rcases hF.span x x₀ with ⟨d, z, f₁, f₂, hf₁, hf₂⟩
  exact tensor_eq_of_flatRel ⟨d, z, f₁, f₂, hf₁, hf₂, rfl⟩

private theorem prodComparison_bijective {C : SmallCat} {F : Diagram C} (hF : IsFlat F)
    (P Q : Presheaf C) : IsBijective (prodComparison P Q F) := by
  constructor
  · intro q₁ q₂ h
    refine Quot.inductionOn q₁ (fun a => Quot.inductionOn q₂ (fun b h => ?_)) h
    rcases a with ⟨c₁, ⟨p₁, q₁'⟩, x₁⟩
    rcases b with ⟨c₂, ⟨p₂, q₂'⟩, x₂⟩
    have hp_eq : Quot.mk (TensorStep P F) ⟨c₁, (p₁, x₁)⟩ =
                 Quot.mk (TensorStep P F) ⟨c₂, (p₂, x₂)⟩ :=
      congrArg Prod.fst h
    have hq_eq : Quot.mk (TensorStep Q F) ⟨c₁, (q₁', x₁)⟩ =
                 Quot.mk (TensorStep Q F) ⟨c₂, (q₂', x₂)⟩ :=
      congrArg Prod.snd h
    rcases flatRel_of_tensor_eq hF hp_eq with ⟨d₁, z₁, f₁, g₁, hf₁, hg₁, hp⟩
    rcases flatRel_of_tensor_eq hF hq_eq with ⟨d₂, z₂, f₂, g₂, hf₂, hg₂, hq⟩
    rcases hF.span z₁ z₂ with ⟨e, w, u₁, u₂, hu₁, hu₂⟩
    have hfe : F.map (C.comp f₁ u₁) w = F.map (C.comp f₂ u₂) w := by
      rw [F.map_comp, F.map_comp, hu₁, hu₂, hf₁, hf₂]
    rcases hF.equalizer w (C.comp f₁ u₁) (C.comp f₂ u₂) hfe with ⟨e', w', h₁, hh₁, hcomm1⟩
    have hge : F.map (C.comp (C.comp g₁ u₁) h₁) w' = F.map (C.comp (C.comp g₂ u₂) h₁) w' := by
      simp only [F.map_comp, hh₁, hu₁, hu₂, hg₁, hg₂]
    rcases hF.equalizer w' (C.comp (C.comp g₁ u₁) h₁) (C.comp (C.comp g₂ u₂) h₁) hge with
      ⟨d, z, h₂, hh₂, hcomm2⟩
    let k₁ : C.Hom d c₁ := C.comp f₁ (C.comp u₁ (C.comp h₁ h₂))
    let k₂ : C.Hom d c₂ := C.comp g₁ (C.comp u₁ (C.comp h₁ h₂))
    have hk₁_alt : k₁ = C.comp f₂ (C.comp u₂ (C.comp h₁ h₂)) := by
      change C.comp f₁ (C.comp u₁ (C.comp h₁ h₂)) = C.comp f₂ (C.comp u₂ (C.comp h₁ h₂))
      rw [← C.comp_assoc u₁ h₁ h₂, ← C.comp_assoc f₁ (C.comp u₁ h₁) h₂,
          ← C.comp_assoc f₁ u₁ h₁, hcomm1,
          C.comp_assoc f₂ u₂ h₁, C.comp_assoc f₂ (C.comp u₂ h₁) h₂,
          C.comp_assoc u₂ h₁ h₂]
    have hk₂_alt : k₂ = C.comp g₂ (C.comp u₂ (C.comp h₁ h₂)) := by
      change C.comp g₁ (C.comp u₁ (C.comp h₁ h₂)) = C.comp g₂ (C.comp u₂ (C.comp h₁ h₂))
      rw [← C.comp_assoc u₁ h₁ h₂, ← C.comp_assoc g₁ (C.comp u₁ h₁) h₂,
          ← C.comp_assoc g₁ u₁ h₁, hcomm2,
          C.comp_assoc g₂ u₂ h₁, C.comp_assoc g₂ (C.comp u₂ h₁) h₂,
          C.comp_assoc u₂ h₁ h₂]
    apply tensor_eq_of_flatRel
    refine ⟨d, z, k₁, k₂, ?_, ?_, ?_⟩
    · change F.map (C.comp f₁ (C.comp u₁ (C.comp h₁ h₂))) z = x₁
      rw [F.map_comp, F.map_comp, F.map_comp, hh₂, hh₁, hu₁, hf₁]
    · change F.map (C.comp g₁ (C.comp u₁ (C.comp h₁ h₂))) z = x₂
      rw [F.map_comp, F.map_comp, F.map_comp, hh₂, hh₁, hu₁, hg₁]
    · apply Prod.ext
      · change P.map (C.comp f₁ (C.comp u₁ (C.comp h₁ h₂))) p₁ =
               P.map (C.comp g₁ (C.comp u₁ (C.comp h₁ h₂))) p₂
        rw [P.map_comp f₁, P.map_comp g₁]
        exact congrArg (P.map (C.comp u₁ (C.comp h₁ h₂))) hp
      · change Q.map k₁ q₁' = Q.map k₂ q₂'
        rw [hk₁_alt, hk₂_alt, Q.map_comp f₂, Q.map_comp g₂]
        exact congrArg (Q.map (C.comp u₂ (C.comp h₁ h₂))) hq
  · intro pq
    rcases pq with ⟨qp, qq⟩
    refine Quot.inductionOn qp (fun a => Quot.inductionOn qq (fun b => ?_))
    rcases a with ⟨c₁, p, x₁⟩
    rcases b with ⟨c₂, q, x₂⟩
    rcases hF.span x₁ x₂ with ⟨d, z, f₁, f₂, hf₁, hf₂⟩
    refine ⟨Quot.mk (TensorStep (prodPresheaf P Q) F) ⟨d, ((P.map f₁ p, Q.map f₂ q), z)⟩, ?_⟩
    apply Prod.ext
    · change Quot.mk (TensorStep P F) ⟨d, (P.map f₁ p, z)⟩ =
             Quot.mk (TensorStep P F) ⟨c₁, (p, x₁)⟩
      rw [← hf₁]
      exact Quot.sound (TensorStep.mk f₁ p z)
    · change Quot.mk (TensorStep Q F) ⟨d, (Q.map f₂ q, z)⟩ =
             Quot.mk (TensorStep Q F) ⟨c₂, (q, x₂)⟩
      rw [← hf₂]
      exact Quot.sound (TensorStep.mk f₂ q z)

private theorem tensor_equalizer {C : SmallCat} {F : Diagram C} (hF : IsFlat F)
    (P Q : Presheaf C) (α β : PShHom P Q) :
    IsInjective (tensorMap (eqIncl α β) F) ∧
    ∀ q : Tensor P F,
      tensorMap α F q = tensorMap β F q ↔
      ∃ r : Tensor (eqPresheaf α β) F, tensorMap (eqIncl α β) F r = q := by
  constructor
  · intro r₁ r₂ h
    refine Quot.inductionOn r₁ (fun a => Quot.inductionOn r₂ (fun b h => ?_)) h
    rcases a with ⟨c₁, ⟨p₁, hp₁⟩, x₁⟩
    rcases b with ⟨c₂, ⟨p₂, hp₂⟩, x₂⟩
    rcases flatRel_of_tensor_eq hF h with ⟨d, z, f₁, f₂, hf₁, hf₂, hp⟩
    apply tensor_eq_of_flatRel
    exact ⟨d, z, f₁, f₂, hf₁, hf₂, Subtype.ext hp⟩
  · intro q
    refine Quot.inductionOn q (fun a => ?_)
    rcases a with ⟨c, p, x⟩
    constructor
    · intro h
      rcases flatRel_of_tensor_eq hF h with ⟨d₁, z₁, f₁, f₂, hf₁, hf₂, hq⟩
      have hfeq : F.map f₁ z₁ = F.map f₂ z₁ := hf₁.trans hf₂.symm
      rcases hF.equalizer z₁ f₁ f₂ hfeq with ⟨d, z, h', hh', hcomm⟩
      let k : C.Hom d c := C.comp f₁ h'
      have heq_p : α.app d (P.map k p) = β.app d (P.map k p) := by
        rw [α.nat, β.nat]
        calc
          Q.map k (α.app c p)
              = Q.map h' (Q.map f₁ (α.app c p)) := Q.map_comp f₁ h' _
          _ = Q.map h' (Q.map f₂ (β.app c p)) := by rw [hq]
          _ = Q.map (C.comp f₂ h') (β.app c p) := (Q.map_comp f₂ h' _).symm
          _ = Q.map k (β.app c p) := by rw [← hcomm]
      refine ⟨Quot.mk (TensorStep (eqPresheaf α β) F) ⟨d, (⟨P.map k p, heq_p⟩, z)⟩, ?_⟩
      change Quot.mk (TensorStep P F) ⟨d, (P.map k p, z)⟩ =
             Quot.mk (TensorStep P F) ⟨c, (p, x)⟩
      have hkx : F.map k z = x := by
        change F.map (C.comp f₁ h') z = x
        rw [F.map_comp, hh', hf₁]
      rw [← hkx]
      exact Quot.sound (TensorStep.mk k p z)
    · rintro ⟨r, hr⟩
      rw [← hr]
      refine Quot.inductionOn r (fun b => ?_)
      rcases b with ⟨d, ⟨p', hp'⟩, z⟩
      change Quot.mk (TensorStep Q F) ⟨d, (α.app d p', z)⟩ =
             Quot.mk (TensorStep Q F) ⟨d, (β.app d p', z)⟩
      exact congrArg (fun y => Quot.mk (TensorStep Q F) ⟨d, (y, z)⟩) hp'

/-! ## §3. Part 2: Automatic Injectivity of `sieveColimMap R F` -/

private theorem sieveColimMap_injective {C : SmallCat} {F : Diagram C} (hF : IsFlat F)
    (c : C.Obj) (R : Sieve C c) : IsInjective (sieveColimMap R F) := by
  intro q₁ q₂ h
  refine Quot.inductionOn q₁ (fun a => Quot.inductionOn q₂ (fun b h => ?_)) h
  rcases a with ⟨d₁, ⟨f₁, hf₁⟩, x₁⟩
  rcases b with ⟨d₂, ⟨f₂, hf₂⟩, x₂⟩
  have hfx : F.map f₁ x₁ = F.map f₂ x₂ := h
  rcases hF.span x₁ x₂ with ⟨e, w, u₁, u₂, hu₁, hu₂⟩
  have hfe : F.map (C.comp f₁ u₁) w = F.map (C.comp f₂ u₂) w := by
    rw [F.map_comp, F.map_comp, hu₁, hu₂, hfx]
  rcases hF.equalizer w (C.comp f₁ u₁) (C.comp f₂ u₂) hfe with ⟨d, z, h', hh', hcomm⟩
  apply tensor_eq_of_flatRel
  refine ⟨d, z, C.comp u₁ h', C.comp u₂ h', ?_, ?_, ?_⟩
  · rw [F.map_comp, hh', hu₁]
  · rw [F.map_comp, hh', hu₂]
  · apply Subtype.ext
    change C.comp f₁ (C.comp u₁ h') = C.comp f₂ (C.comp u₂ h')
    rw [← C.comp_assoc, hcomm, C.comp_assoc]

/-! ## §4. Part 3: Four-Way Characterization of Internal Flat Continuity -/

private theorem isBijective_comp_left {A B D : Type 0} {g : B → D} {f : A → B}
    (hg : IsBijective g) : IsBijective (fun a => g (f a)) ↔ IsBijective f := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun a₁ a₂ h => hinj a₁ a₂ (congrArg g h), fun b => ?_⟩
    rcases hsurj (g b) with ⟨a, ha⟩
    exact ⟨a, hg.1 (f a) b ha⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun a₁ a₂ h => hinj a₁ a₂ (hg.1 (f a₁) (f a₂) h), fun d => ?_⟩
    rcases hg.2 d with ⟨b, hb⟩
    rcases hsurj b with ⟨a, ha⟩
    exact ⟨a, by dsimp only; rw [ha, hb]⟩

private theorem sieveColimMap_surjective_iff {C : SmallCat} (F : Diagram C)
    (c : C.Obj) (R : Sieve C c) :
    (∀ y : F.obj c, ∃ q : Tensor (sievePresheaf R) F, sieveColimMap R F q = y) ↔
    (∀ y : F.obj c, ∃ (d : C.Obj) (f : C.Hom d c), R.mem f ∧ ∃ x : F.obj d, F.map f x = y) := by
  constructor
  · intro h y
    rcases h y with ⟨q, hq⟩
    refine Quot.inductionOn q (fun a hq => ?_) hq
    rcases a with ⟨d, ⟨f, hf⟩, x⟩
    exact ⟨d, f, hf, x, hq⟩
  · intro h y
    rcases h y with ⟨d, f, hf, x, hfx⟩
    exact ⟨Quot.mk (TensorStep (sievePresheaf R) F) ⟨d, (⟨f, hf⟩, x)⟩, hfx⟩

private theorem continuous_iff_sieveColimMap_bijective {C : SmallCat}
    (J : GrothendieckTopology C) {F : Diagram C} (hF : IsFlat F) :
    IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsBijective (sieveColimMap R F) := by
  constructor
  · intro hcont c R hcov
    exact ⟨sieveColimMap_injective hF c R,
      (sieveColimMap_surjective_iff F c R).mpr (hcont c R hcov)⟩
  · intro hbij c R hcov
    exact (sieveColimMap_surjective_iff F c R).mp (hbij c R hcov).2

private theorem continuous_iff_sieveIncl_bijective {C : SmallCat}
    (J : GrothendieckTopology C) {F : Diagram C} (hF : IsFlat F) :
    IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
        IsBijective (tensorMap (sieveIncl R) F) := by
  rw [continuous_iff_sieveColimMap_bijective J hF]
  constructor
  · intro h c R hcov
    exact (isBijective_comp_left (yonedaEval_bijective c F)).mp (h c R hcov)
  · intro h c R hcov
    exact (isBijective_comp_left (yonedaEval_bijective c F)).mpr (h c R hcov)

private theorem continuous_iff_colimiting {C : SmallCat}
    (J : GrothendieckTopology C) {F : Diagram C} (hF : IsFlat F) :
    IsContinuous J F ↔
      ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsColimitingOverSieve R F := by
  constructor
  · intro hcont c R hcov Z φ hφ
    have hbij : IsBijective (sieveColimMap R F) :=
      (continuous_iff_sieveColimMap_bijective J hF).mp hcont c R hcov
    let Φ : Tensor (sievePresheaf R) F → Z :=
      Quot.lift
        (fun a => φ a.2.1.1 a.2.1.2 a.2.2)
        (fun _ _ hstep => by
          cases hstep with
          | mk g f x =>
            exact hφ f.1 f.2 g x)
    let ψ : F.obj c → Z := fun y => Φ (Classical.choose (hbij.2 y))
    refine ⟨ψ, ?_, ?_⟩
    · intro d f hf x
      let q₀ : Tensor (sievePresheaf R) F :=
        Quot.mk (TensorStep (sievePresheaf R) F) ⟨d, (⟨f, hf⟩, x)⟩
      have hq : Classical.choose (hbij.2 (F.map f x)) = q₀ :=
        hbij.1 _ _ (Classical.choose_spec (hbij.2 (F.map f x)))
      change Φ (Classical.choose (hbij.2 (F.map f x))) = φ f hf x
      rw [hq]
    · intro ψ' hψ'
      funext y
      rcases hcont c R hcov y with ⟨d, f, hf, x, hfx⟩
      rw [← hfx, hψ' f hf x]
      let q₀ : Tensor (sievePresheaf R) F :=
        Quot.mk (TensorStep (sievePresheaf R) F) ⟨d, (⟨f, hf⟩, x)⟩
      have hq : Classical.choose (hbij.2 (F.map f x)) = q₀ :=
        hbij.1 _ _ (Classical.choose_spec (hbij.2 (F.map f x)))
      change φ f hf x = Φ (Classical.choose (hbij.2 (F.map f x)))
      rw [hq]
  · intro hcolim c R hcov y₀
    apply Classical.byContradiction
    intro hno
    let φ : ∀ {d : C.Obj} (f : C.Hom d c), R.mem f → F.obj d → Bool :=
      fun _ _ _ => true
    have hφ : ∀ {d e : C.Obj} (f : C.Hom d c) (hf : R.mem f) (g : C.Hom e d) (x : F.obj e),
        φ (C.comp f g) (R.closed f g hf) x = φ f hf (F.map g x) :=
      fun _ _ _ _ => rfl
    rcases hcolim c R hcov Bool φ hφ with ⟨ψ, _, huniq⟩
    have h1 : (fun _ : F.obj c => true) = ψ := huniq (fun _ => true) (fun _ _ _ => rfl)
    let _ : DecidablePred (fun y : F.obj c => y = y₀) := fun y => Classical.propDecidable (y = y₀)
    let ψ₂ : F.obj c → Bool := fun y => if y = y₀ then false else true
    have h2 : ψ₂ = ψ := huniq ψ₂ (fun {d} f hf x => by
      change (if F.map f x = y₀ then false else true) = true
      have hne : F.map f x ≠ y₀ := fun heq => hno ⟨d, f, hf, x, heq⟩
      exact if_neg hne)
    have h12 : ψ₂ y₀ = true := by
      have heq := congrFun (h2.trans h1.symm) y₀
      exact heq
    have hfalse : ψ₂ y₀ = false := by
      change (if y₀ = y₀ then false else true) = false
      exact if_pos rfl
    rw [hfalse] at h12
    cases h12

/-! ## §5. Part 4: Nontrivial Separation Witness on `{0 ≤ 1}` -/

private inductive TwoHom : Bool → Bool → Type 0
  | id (b : Bool) : TwoHom b b
  | step : TwoHom false true

private def twoComp {X Y Z : Bool} (g : TwoHom Y Z) (f : TwoHom X Y) : TwoHom X Z :=
  match g, f with
  | TwoHom.id _, f => f
  | TwoHom.step, TwoHom.id false => TwoHom.step

private theorem twoHom_subsingleton {X Y : Bool} (f g : TwoHom X Y) : f = g := by
  cases f <;> cases g <;> rfl

private def twoCat : SmallCat where
  Obj := Bool
  Hom := TwoHom
  id := TwoHom.id
  comp := twoComp
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

private def twoTop : GrothendieckTopology twoCat where
  covers := fun c R =>
    match c with
    | false => R.mem (TwoHom.id false)
    | true => R.mem TwoHom.step
  max_cover := fun c => by cases c <;> trivial
  pullback_stable := fun {c d} R g hR => by
    cases g with
    | id _ => cases c <;> exact hR
    | step => exact hR
  transitive := fun {c} R S hR htrans => by
    cases c with
    | false => exact htrans (TwoHom.id false) hR
    | true => exact htrans TwoHom.step hR

private def twoConstDiag : Diagram twoCat where
  obj := fun _ => PUnit
  map := fun _ _ => PUnit.unit
  map_id := fun x => by cases x; rfl
  map_comp := fun _ _ _ => rfl

private def fromFalse (b : Bool) : TwoHom false b :=
  match b with
  | false => TwoHom.id false
  | true => TwoHom.step

private theorem twoConstDiag_flat : IsFlat twoConstDiag where
  inhabited := ⟨false, PUnit.unit, trivial⟩
  span := fun {c₁ c₂} x₁ x₂ => by
    cases x₁; cases x₂
    exact ⟨false, PUnit.unit, fromFalse c₁, fromFalse c₂, rfl, rfl⟩
  equalizer := fun {c₁ _} x f g _ =>
    ⟨c₁, x, TwoHom.id c₁, rfl, by rw [twoHom_subsingleton f g]⟩

private theorem twoConstDiag_continuous : IsContinuous twoTop twoConstDiag := by
  intro c R hcov y
  cases y
  cases c with
  | false => exact ⟨false, TwoHom.id false, hcov, PUnit.unit, rfl⟩
  | true => exact ⟨false, TwoHom.step, hcov, PUnit.unit, rfl⟩

private def twoUpperObj (b : Bool) : Type 0 :=
  match b with
  | false => PEmpty
  | true => PUnit

private def twoUpperMap {X Y : Bool} (f : TwoHom X Y) (x : twoUpperObj X) : twoUpperObj Y :=
  match f, x with
  | TwoHom.id _, x => x
  | TwoHom.step, x => PEmpty.elim x

private def twoUpperDiag : Diagram twoCat where
  obj := twoUpperObj
  map := twoUpperMap
  map_id := fun {X} x => by cases X <;> rfl
  map_comp := fun {X Y Z} g f x => by
    cases g <;> cases f
    · rfl
    · cases x
    · cases x

private theorem twoUpperDiag_flat : IsFlat twoUpperDiag where
  inhabited := ⟨true, PUnit.unit, trivial⟩
  span := fun {c₁ c₂} x₁ x₂ => by
    cases c₁
    · exact PEmpty.elim x₁
    · cases c₂
      · exact PEmpty.elim x₂
      · cases x₁; cases x₂
        exact ⟨true, PUnit.unit, TwoHom.id true, TwoHom.id true, rfl, rfl⟩
  equalizer := fun {c₁ _} x f g _ =>
    ⟨c₁, x, TwoHom.id c₁, twoUpperDiag.map_id x, by rw [twoHom_subsingleton f g]⟩

private def stepSieve : Sieve twoCat true where
  mem := fun f =>
    match f with
    | TwoHom.id true => False
    | TwoHom.step => True
  closed := fun {d e} f g hf => by
    cases f
    · exact False.elim hf
    · cases g
      trivial

private theorem twoUpperDiag_not_continuous : ¬ IsContinuous twoTop twoUpperDiag := by
  intro hcont
  rcases hcont true stepSieve trivial PUnit.unit with ⟨d, f, hf, x, _⟩
  cases f with
  | id _ => exact hf
  | step => exact PEmpty.elim x

/-! ## §6. Assembly of the Main Theorem -/

private theorem main_proved :
    (∀ (C : SmallCat) (F : Diagram C), IsFlat F →
      (∀ c : C.Obj, IsBijective (yonedaEval c F)) ∧
      (∃ u : Tensor (terminalPresheaf C) F, ∀ v : Tensor (terminalPresheaf C) F, v = u) ∧
      (∀ P Q : Presheaf C, IsBijective (prodComparison P Q F)) ∧
      (∀ (P Q : Presheaf C) (α β : PShHom P Q),
        IsInjective (tensorMap (eqIncl α β) F) ∧
        ∀ q : Tensor P F,
          tensorMap α F q = tensorMap β F q ↔
          ∃ r : Tensor (eqPresheaf α β) F, tensorMap (eqIncl α β) F r = q)) ∧
    (∀ (C : SmallCat) (F : Diagram C), IsFlat F →
      ∀ (c : C.Obj) (R : Sieve C c), IsInjective (sieveColimMap R F)) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C) (F : Diagram C), IsFlat F →
      (IsContinuous J F ↔
        ∀ (c : C.Obj) (R : Sieve C c), J.covers c R → IsColimitingOverSieve R F) ∧
      (IsContinuous J F ↔
        ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
          IsBijective (tensorMap (sieveIncl R) F)) ∧
      (IsContinuous J F ↔
        ∀ (c : C.Obj) (R : Sieve C c), J.covers c R →
          IsBijective (sieveColimMap R F))) ∧
    (∃ (C : SmallCat) (J : GrothendieckTopology C) (F₁ F₂ : Diagram C),
      IsFlat F₁ ∧ IsContinuous J F₁ ∧ IsFlat F₂ ∧ ¬ IsContinuous J F₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F hF
    exact ⟨fun c => yonedaEval_bijective c F,
      tensor_terminal_unique hF,
      fun P Q => prodComparison_bijective hF P Q,
      fun P Q α β => tensor_equalizer hF P Q α β⟩
  · intro C F hF c R
    exact sieveColimMap_injective hF c R
  · intro C J F hF
    exact ⟨continuous_iff_colimiting J hF,
      continuous_iff_sieveIncl_bijective J hF,
      continuous_iff_sieveColimMap_bijective J hF⟩
  · exact ⟨twoCat, twoTop, twoConstDiag, twoUpperDiag,
      twoConstDiag_flat, twoConstDiag_continuous,
      twoUpperDiag_flat, twoUpperDiag_not_continuous⟩

end OMA_mo_344061_Proof

theorem OMA.solution : type_of% @OMA.S_mo_344061.main :=
  OMA_mo_344061_Proof.main_proved
